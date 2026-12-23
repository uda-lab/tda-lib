import TDA.Persistence.SublevelDiagramOrderFree
import TDA.Persistence.SublevelDiagramVertexMap

set_option autoImplicit false
set_option maxHeartbeats 800000

universe u v w u' r

namespace TDA.Persistence

open TDA.Simplicial TDA.Filtration

noncomputable section

variable {V : Type u} {α : Type w} [LinearOrder α]
variable {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]

private noncomputable def supportUnlabel {V : Type u} (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] (hV : Nonempty V) :
    ULift.{r} (WithBot (Fin (Fintype.card (usedVertexType K)))) → V
  | ⟨none⟩ => Classical.choice hV
  | ⟨some i⟩ => (Fintype.equivFin (usedVertexType K)).symm i

private theorem mem_usedVertices_of_face {V : Type u} {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] {s : Finset V} (hs : s ∈ K) {x : V} (hx : x ∈ s) :
    x ∈ usedVertices K := by
  unfold usedVertices
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨⟨s, hs⟩, hx⟩

private theorem supportUnlabel_supportLabel {V : Type u} (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] (hV : Nonempty V) {x : V} (hx : x ∈ usedVertices K) :
    supportUnlabel.{u, v} K hV (supportLabel.{u, v} K x) = x := by
  simp only [supportLabel, dite_eq_left hx, supportUnlabel]
  exact congrArg Subtype.val
    ((Fintype.equivFin (usedVertexType K)).symm_apply_apply ⟨x, hx⟩)

private noncomputable def supportVertexMap {V : Type u} {W : Type u'}
    (K : PreAbstractSimplicialComplex V) [Fintype (TotalFace K)]
    (L : PreAbstractSimplicialComplex W) [Fintype (TotalFace L)]
    (hV : Nonempty V) (φ : V → W) :
    ULift.{v} (WithBot (Fin (Fintype.card (usedVertexType K)))) →
      ULift.{v} (WithBot (Fin (Fintype.card (usedVertexType L)))) :=
  fun x => supportLabel.{u', v} L (φ (supportUnlabel.{u, v} K hV x))

private theorem supportVertexMap_supportLabel {V : Type u} {W : Type u'}
    (K : PreAbstractSimplicialComplex V) [Fintype (TotalFace K)]
    (L : PreAbstractSimplicialComplex W) [Fintype (TotalFace L)]
    (hV : Nonempty V) (φ : V → W) {x : V} (hx : x ∈ usedVertices K) :
    supportVertexMap.{u, v, u'} K L hV φ (supportLabel.{u, v} K x) =
      supportLabel.{u', v} L (φ x) := by
  simp only [supportVertexMap]
  rw [supportUnlabel_supportLabel K hV hx]

/-- With an ordered original carrier, the support relabelling leaves its diagram unchanged. -/
theorem dgmOrderFree_eq_dgm (k : Type u) [Field k] [LinearOrder V]
    (f : FilterFunction K ℝ) (n : ℕ) : dgmOrderFree k f n = dgm k f n := by
  by_cases hV : Nonempty V
  · letI : DecidableEq V := LinearOrder.toDecidableEq
    letI : DecidableEq (ULift.{u} (WithBot (Fin (Fintype.card (usedVertexType K))))) :=
      LinearOrder.toDecidableEq
    let φ : V → ULift.{u} (WithBot (Fin (Fintype.card (usedVertexType K)))) :=
      supportLabel.{u, u} K
    let ψ := supportUnlabel.{u, u} K hV
    have hφ : ∀ r s, s ∈ f.sublevel r → s.image φ ∈ f.toSupport.sublevel r := by
      intro r s hs
      let fs : TotalFace K := ⟨s, (f.sublevel_le r) hs⟩
      have himage : s.image φ = (totalFaceRelabelEquiv.{u, u} K fs).val := by
        apply Finset.ext
        intro y
        rw [totalFaceRelabelEquiv_val]
        simp only [φ, fs]
        simp only [Finset.mem_image]
      rw [himage]
      exact (FilterFunction.toSupport_mem_sublevel_iff.{u, u, 0} f r fs).2 hs
    have hψ : ∀ r t, t ∈ f.toSupport.sublevel r → t.image ψ ∈ f.sublevel r := by
      intro r t ht
      obtain ⟨htK, htval⟩ := (FilterFunction.mem_sublevel_iff f.toSupport r t).1 ht
      let ts : TotalFace (supportComplex.{u, u} K) := ⟨t, htK⟩
      let s : TotalFace K := (totalFaceRelabelEquiv.{u, u} K).symm ts
      have hes : totalFaceRelabelEquiv.{u, u} K s = ts :=
        (totalFaceRelabelEquiv.{u, u} K).apply_symm_apply ts
      have hsval : f.value s ≤ r := by
        calc
          f.value s = f.toSupport.value (totalFaceRelabelEquiv.{u, u} K s) :=
            (FilterFunction.toSupport_value f s).symm
          _ = f.toSupport.value ts := by rw [hes]
          _ ≤ r := htval
      have himage : t.image ψ = s.val := by
        calc
          t.image ψ = (totalFaceRelabelEquiv.{u, u} K s).val.image ψ :=
            congrArg (fun q : TotalFace (supportComplex.{u, u} K) => q.val.image ψ) hes.symm
          _ = (s.val.image φ).image ψ := by
            rw [totalFaceRelabelEquiv_val]
            apply Finset.ext
            intro y
            simp only [Finset.mem_image, φ]
          _ = s.val := by
            rw [Finset.image_image]
            calc
              s.val.image (ψ ∘ φ) = s.val.image id := by
                apply Finset.image_congr
                intro x hx
                exact supportUnlabel_supportLabel K hV
                  (mem_usedVertices_of_face s.property hx)
              _ = s.val := by simp
      rw [himage]
      exact (FilterFunction.mem_sublevel_iff_of_mem f r s).2 hsval
    have hψφ : ∀ s ∈ K, ∀ x ∈ s, ψ (φ x) = x := by
      intro s hs x hx
      exact supportUnlabel_supportLabel K hV (mem_usedVertices_of_face hs hx)
    have hφψ : ∀ t ∈ supportComplex.{u, u} K, ∀ y ∈ t, φ (ψ y) = y := by
      intro t ht y hy
      let ts : TotalFace (supportComplex.{u, u} K) := ⟨t, ht⟩
      let s : TotalFace K := (totalFaceRelabelEquiv.{u, u} K).symm ts
      have he : s.val.image φ = t := by
        calc
          s.val.image φ = (totalFaceRelabelEquiv.{u, u} K s).val := by
            rw [totalFaceRelabelEquiv_val]
            apply Finset.ext
            intro z
            simp only [Finset.mem_image, φ]
          _ = t := congrArg Subtype.val
            ((totalFaceRelabelEquiv.{u, u} K).apply_symm_apply ts)
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp (he ▸ hy)
      rw [← hxy]
      change supportLabel.{u, u} K (supportUnlabel K hV (supportLabel.{u, u} K x)) =
        supportLabel.{u, u} K x
      rw [supportUnlabel_supportLabel K hV (mem_usedVertices_of_face s.property hx)]
    have h := dgm_eq_of_vertexMaps (k := k) (K := K)
      (L := supportComplex.{u, u} K) (f := f) (g := f.toSupport)
      φ ψ hφ hψ hψφ hφψ n
    change dgm k f.toSupport n = dgm k f n
    simpa only [dgmOrderFree] using h.symm
  · have hK : IsEmpty (TotalFace K) := by
      refine ⟨fun s => ?_⟩
      obtain ⟨x, _⟩ := (K.isRelLowerSet_faces s.property).1
      exact hV ⟨x⟩
    letI : IsEmpty (TotalFace K) := hK
    have h₁ := dgm_empty_faces k f n
    have h₂ := dgmOrderFree_empty_faces k f n
    apply Diagram.ext
    simp [h₁, h₂]

/-- Real sublevel diagrams agree under mutually inverse vertex maps that preserve every
sublevel, even when the two original vertex types and the coefficient field lie in different
universes. -/
theorem dgmOrderFree_eq_of_vertexMaps (k : Type v) [Field k]
    {W : Type u'} {L : PreAbstractSimplicialComplex W} [Fintype (TotalFace L)]
    [DecidableEq V] [DecidableEq W]
    (f : FilterFunction K ℝ) (g : FilterFunction L ℝ) (φ : V → W) (ψ : W → V)
    (hφ : ∀ r s, s ∈ f.sublevel r → s.image φ ∈ g.sublevel r)
    (hψ : ∀ r t, t ∈ g.sublevel r → t.image ψ ∈ f.sublevel r)
    (hψφ : ∀ s ∈ K, ∀ x ∈ s, ψ (φ x) = x)
    (hφψ : ∀ t ∈ L, ∀ y ∈ t, φ (ψ y) = y) (n : ℕ) :
    dgmOrderFree k f n = dgmOrderFree k g n := by
  by_cases hK : Nonempty (TotalFace K)
  · obtain ⟨s⟩ := hK
    have hV : Nonempty V := by
      rcases (K.isRelLowerSet_faces s.property).1 with ⟨x, _⟩
      exact ⟨x⟩
    have hs : s.val ∈ f.sublevel (f.value s) :=
      (FilterFunction.mem_sublevel_iff_of_mem f _ s).2 le_rfl
    have hφs := hφ (f.value s) s.val hs
    have hLface : s.val.image φ ∈ L := (g.sublevel_le _) hφs
    have hW : Nonempty W := by
      rcases (L.isRelLowerSet_faces hLface).1 with ⟨y, _⟩
      exact ⟨y⟩
    letI : DecidableEq
        (ULift.{v} (WithBot (Fin (Fintype.card (usedVertexType K))))) :=
      LinearOrder.toDecidableEq
    letI : DecidableEq
        (ULift.{v} (WithBot (Fin (Fintype.card (usedVertexType L))))) :=
      LinearOrder.toDecidableEq
    let eK := totalFaceRelabelEquiv.{u, v} K
    let eL := totalFaceRelabelEquiv.{u', v} L
    let φS := supportVertexMap.{u, v, u'} K L hV φ
    let ψS := supportVertexMap.{u', v, u} L K hW ψ
    have hφS : ∀ r t, t ∈ f.toSupport.sublevel r →
        t.image φS ∈ g.toSupport.sublevel r := by
      intro r t ht
      obtain ⟨htK, htval⟩ := (FilterFunction.mem_sublevel_iff f.toSupport r t).1 ht
      let ts : TotalFace (supportComplex.{u, v} K) := ⟨t, htK⟩
      let s : TotalFace K := eK.symm ts
      have hes : eK s = ts := eK.apply_symm_apply ts
      have hsval : f.value s ≤ r := by
        calc
          f.value s = f.toSupport.value (eK s) :=
            (FilterFunction.toSupport_value f s).symm
          _ = f.toSupport.value ts := by rw [hes]
          _ ≤ r := htval
      have hbase : s.val ∈ f.sublevel r :=
        (FilterFunction.mem_sublevel_iff_of_mem f r s).2 hsval
      have himageBase := hφ r s.val hbase
      let q : TotalFace L := ⟨s.val.image φ, (g.sublevel_le r) himageBase⟩
      have htarget : (eL q).val ∈ g.toSupport.sublevel r :=
        (FilterFunction.toSupport_mem_sublevel_iff.{u', v, 0} g r q).2 himageBase
      have himage : t.image φS = (eL q).val := by
        calc
          t.image φS = (eK s).val.image φS :=
            congrArg (fun z : TotalFace (supportComplex.{u, v} K) => z.val.image φS) hes.symm
          _ = (s.val.image (supportLabel.{u, v} K)).image φS := by
            rw [totalFaceRelabelEquiv_val]
            apply Finset.ext
            intro z
            simp only [Finset.mem_image]
          _ = s.val.image (φS ∘ supportLabel.{u, v} K) := by rw [Finset.image_image]
          _ = s.val.image (supportLabel.{u', v} L ∘ φ) := by
            apply Finset.image_congr
            intro x hx
            exact supportVertexMap_supportLabel K L hV φ
              (mem_usedVertices_of_face s.property hx)
          _ = (s.val.image φ).image (supportLabel.{u', v} L) := by rw [Finset.image_image]
          _ = (eL q).val := by
            rw [totalFaceRelabelEquiv_val]
            apply Finset.ext
            intro z
            simp only [Finset.mem_image, q]
      rw [himage]
      exact htarget
    have hψS : ∀ r t, t ∈ g.toSupport.sublevel r →
        t.image ψS ∈ f.toSupport.sublevel r := by
      intro r t ht
      obtain ⟨htL, htval⟩ := (FilterFunction.mem_sublevel_iff g.toSupport r t).1 ht
      let ts : TotalFace (supportComplex.{u', v} L) := ⟨t, htL⟩
      let s : TotalFace L := eL.symm ts
      have hes : eL s = ts := eL.apply_symm_apply ts
      have hsval : g.value s ≤ r := by
        calc
          g.value s = g.toSupport.value (eL s) :=
            (FilterFunction.toSupport_value g s).symm
          _ = g.toSupport.value ts := by rw [hes]
          _ ≤ r := htval
      have hbase : s.val ∈ g.sublevel r :=
        (FilterFunction.mem_sublevel_iff_of_mem g r s).2 hsval
      have himageBase := hψ r s.val hbase
      let q : TotalFace K := ⟨s.val.image ψ, (f.sublevel_le r) himageBase⟩
      have htarget : (eK q).val ∈ f.toSupport.sublevel r :=
        (FilterFunction.toSupport_mem_sublevel_iff.{u, v, 0} f r q).2 himageBase
      have himage : t.image ψS = (eK q).val := by
        calc
          t.image ψS = (eL s).val.image ψS :=
            congrArg (fun z : TotalFace (supportComplex.{u', v} L) => z.val.image ψS) hes.symm
          _ = (s.val.image (supportLabel.{u', v} L)).image ψS := by
            rw [totalFaceRelabelEquiv_val]
            apply Finset.ext
            intro z
            simp only [Finset.mem_image]
          _ = s.val.image (ψS ∘ supportLabel.{u', v} L) := by rw [Finset.image_image]
          _ = s.val.image (supportLabel.{u, v} K ∘ ψ) := by
            apply Finset.image_congr
            intro y hy
            exact supportVertexMap_supportLabel L K hW ψ
              (mem_usedVertices_of_face s.property hy)
          _ = (s.val.image ψ).image (supportLabel.{u, v} K) := by rw [Finset.image_image]
          _ = (eK q).val := by
            rw [totalFaceRelabelEquiv_val]
            apply Finset.ext
            intro z
            simp only [Finset.mem_image, q]
      rw [himage]
      exact htarget
    have hψφS : ∀ s ∈ supportComplex.{u, v} K, ∀ y ∈ s, ψS (φS y) = y := by
      intro t ht y hy
      let ts : TotalFace (supportComplex.{u, v} K) := ⟨t, ht⟩
      let s : TotalFace K := eK.symm ts
      have he : s.val.image (supportLabel.{u, v} K) = t := by
        calc
          s.val.image (supportLabel.{u, v} K) = (eK s).val := by
            rw [totalFaceRelabelEquiv_val]
            apply Finset.ext
            intro z
            simp only [Finset.mem_image]
          _ = t := congrArg Subtype.val (eK.apply_symm_apply ts)
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp (he ▸ hy)
      have hφxUsed : φ x ∈ usedVertices L := by
        let r := f.value s
        have hsub : s.val ∈ f.sublevel r :=
          (FilterFunction.mem_sublevel_iff_of_mem f r s).2 le_rfl
        have hface := (g.sublevel_le r) (hφ r s.val hsub)
        exact mem_usedVertices_of_face hface (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      change supportVertexMap.{u', v, u} L K hW ψ
        (supportVertexMap.{u, v, u'} K L hV φ y) = y
      rw [← hxy, supportVertexMap_supportLabel K L hV φ
        (mem_usedVertices_of_face s.property hx)]
      rw [supportVertexMap_supportLabel L K hW ψ hφxUsed]
      rw [hψφ s.val s.property x hx]
    have hφψS : ∀ t ∈ supportComplex.{u', v} L, ∀ y ∈ t, φS (ψS y) = y := by
      intro t ht y hy
      let ts : TotalFace (supportComplex.{u', v} L) := ⟨t, ht⟩
      let s : TotalFace L := eL.symm ts
      have he : s.val.image (supportLabel.{u', v} L) = t := by
        calc
          s.val.image (supportLabel.{u', v} L) = (eL s).val := by
            rw [totalFaceRelabelEquiv_val]
            apply Finset.ext
            intro z
            simp only [Finset.mem_image]
          _ = t := congrArg Subtype.val (eL.apply_symm_apply ts)
      obtain ⟨y₀, hy₀, hyy₀⟩ := Finset.mem_image.mp (he ▸ hy)
      have hψyUsed : ψ y₀ ∈ usedVertices K := by
        let r := g.value s
        have hsub : s.val ∈ g.sublevel r :=
          (FilterFunction.mem_sublevel_iff_of_mem g r s).2 le_rfl
        have hface := (f.sublevel_le r) (hψ r s.val hsub)
        exact mem_usedVertices_of_face hface (Finset.mem_image.mpr ⟨y₀, hy₀, rfl⟩)
      change supportVertexMap.{u, v, u'} K L hV φ
        (supportVertexMap.{u', v, u} L K hW ψ y) = y
      rw [← hyy₀, supportVertexMap_supportLabel L K hW ψ
        (mem_usedVertices_of_face s.property hy₀)]
      rw [supportVertexMap_supportLabel K L hV φ hψyUsed]
      rw [hφψ s.val s.property y₀ hy₀]
    have h := dgm_eq_of_vertexMaps (k := k)
      (K := supportComplex.{u, v} K) (L := supportComplex.{u', v} L)
      (f := f.toSupport) (g := g.toSupport)
      φS ψS hφS hψS hψφS hφψS n
    simpa only [dgmOrderFree] using h
  · let hKempty : IsEmpty (TotalFace K) := ⟨fun s => hK ⟨s⟩⟩
    let hLempty : IsEmpty (TotalFace L) := by
      refine ⟨fun t => ?_⟩
      let r := g.value t
      have ht : t.val ∈ g.sublevel r := (FilterFunction.mem_sublevel_iff_of_mem g r t).2 le_rfl
      have hback := hψ r t.val ht
      obtain ⟨hs, _⟩ := (FilterFunction.mem_sublevel_iff f r (t.val.image ψ)).1 hback
      exact hKempty.false ⟨t.val.image ψ, hs⟩
    letI : IsEmpty (TotalFace K) := hKempty
    letI : IsEmpty (TotalFace L) := hLempty
    have h₁ := dgmOrderFree_empty_faces k f n
    have h₂ := dgmOrderFree_empty_faces k g n
    apply Diagram.ext
    simp [h₁, h₂]

/-- A finite filter and its relabelled support complex have the same order-free diagram.
The support-label universe is independent of the coefficient-field universe. -/
theorem dgmOrderFree_eq_toSupport (k : Type v) [Field k]
    (f : FilterFunction K ℝ) (n : ℕ) :
    dgmOrderFree k f n = dgmOrderFree k (f.toSupport.{u, r, 0}) n := by
  classical
  by_cases hV : Nonempty V
  · let φ : V → ULift.{r} (WithBot (Fin (Fintype.card (usedVertexType K)))) :=
      supportLabel.{u, r} K
    let ψ : ULift.{r} (WithBot (Fin (Fintype.card (usedVertexType K)))) → V :=
      supportUnlabel.{u, r} K hV
    have hφ : ∀ a s, s ∈ f.sublevel a →
        s.image φ ∈ (f.toSupport.{u, r, 0}).sublevel a := by
      intro a s hs
      let fs : TotalFace K := ⟨s, (f.sublevel_le a) hs⟩
      have himage : s.image φ = (totalFaceRelabelEquiv.{u, r} K fs).val := by
        apply Finset.ext
        intro y
        rw [totalFaceRelabelEquiv_val]
      rw [himage]
      exact (FilterFunction.toSupport_mem_sublevel_iff.{u, r, 0} f a fs).2 hs
    have hψ : ∀ a t, t ∈ (f.toSupport.{u, r, 0}).sublevel a →
        t.image ψ ∈ f.sublevel a := by
      intro a t ht
      obtain ⟨htK, htval⟩ :=
        (FilterFunction.mem_sublevel_iff (f.toSupport.{u, r, 0}) a t).1 ht
      let ts : TotalFace (supportComplex.{u, r} K) := ⟨t, htK⟩
      let s : TotalFace K := (totalFaceRelabelEquiv.{u, r} K).symm ts
      have hes : totalFaceRelabelEquiv.{u, r} K s = ts :=
        (totalFaceRelabelEquiv.{u, r} K).apply_symm_apply ts
      have hsval : f.value s ≤ a := by
        calc
          f.value s = (f.toSupport.{u, r, 0}).value
              (totalFaceRelabelEquiv.{u, r} K s) :=
            (FilterFunction.toSupport_value.{u, r, 0} f s).symm
          _ = (f.toSupport.{u, r, 0}).value ts := by rw [hes]
          _ ≤ a := htval
      have himage : t.image ψ = s.val := by
        calc
          t.image ψ = (totalFaceRelabelEquiv.{u, r} K s).val.image ψ :=
            congrArg (fun z : TotalFace (supportComplex.{u, r} K) => z.val.image ψ) hes.symm
          _ = (s.val.image φ).image ψ := by
            rw [totalFaceRelabelEquiv_val]
          _ = s.val := by
            calc
              (s.val.image φ).image ψ = s.val.image (ψ ∘ φ) := by rw [Finset.image_image]
              _ = s.val.image id := by
                apply Finset.image_congr
                intro x hx
                exact supportUnlabel_supportLabel K hV
                  (mem_usedVertices_of_face s.property hx)
              _ = s.val := by simp
      rw [himage]
      exact (FilterFunction.mem_sublevel_iff_of_mem f a s).2 hsval
    have hψφ : ∀ s ∈ K, ∀ x ∈ s, ψ (φ x) = x := by
      intro s hs x hx
      exact supportUnlabel_supportLabel K hV (mem_usedVertices_of_face hs hx)
    have hφψ : ∀ t ∈ supportComplex.{u, r} K, ∀ y ∈ t, φ (ψ y) = y := by
      intro t ht y hy
      let ts : TotalFace (supportComplex.{u, r} K) := ⟨t, ht⟩
      let s : TotalFace K := (totalFaceRelabelEquiv.{u, r} K).symm ts
      have he : s.val.image φ = t := by
        calc
          s.val.image φ = (totalFaceRelabelEquiv.{u, r} K s).val := by
            rw [totalFaceRelabelEquiv_val]
          _ = t := congrArg Subtype.val
            ((totalFaceRelabelEquiv.{u, r} K).apply_symm_apply ts)
      have hy' : y ∈ s.val.image φ := by rw [he]; exact hy
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy'
      rw [← hxy]
      exact congrArg φ (supportUnlabel_supportLabel K hV
        (mem_usedVertices_of_face s.property hx))
    exact dgmOrderFree_eq_of_vertexMaps (k := k)
      (K := K) (L := supportComplex.{u, r} K) (f := f)
      (g := f.toSupport.{u, r, 0}) φ ψ hφ hψ hψφ hφψ n
  · have hK : IsEmpty (TotalFace K) := by
      refine ⟨fun s => ?_⟩
      obtain ⟨x, _⟩ := (K.isRelLowerSet_faces s.property).1
      exact hV ⟨x⟩
    letI : IsEmpty (TotalFace K) := hK
    letI : IsEmpty (TotalFace (supportComplex.{u, r} K)) :=
      ⟨fun s => hK.false ((totalFaceRelabelEquiv.{u, r} K).symm s)⟩
    have h₁ := dgmOrderFree_empty_faces k f n
    have h₂ := dgmOrderFree_empty_faces k (f.toSupport.{u, r, 0}) n
    apply Diagram.ext
    simp [h₁, h₂]

end

end TDA.Persistence
