import TDA.Persistence.Reduction.SimplicialAdapterOrderFree
import TDA.Simplicial.HomologyOrderFreeULift

set_option autoImplicit false
set_option maxHeartbeats 800000

universe u v w x

namespace TDA.Persistence.Reduction

open TDA.Simplicial TDA.Filtration CategoryTheory

noncomputable section

local instance (X : Type*) : DecidableEq X := Classical.decEq X
local instance (X : Type*) : LinearOrder X := IsWellOrder.linearOrder WellOrderingRel

variable {V : Type u} {α : Type w} [LinearOrder α]
variable {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]
variable {f : FilterFunction K α}

private def usedVertices (K : PreAbstractSimplicialComplex V) [Fintype (TotalFace K)] :
    Finset V :=
  Finset.univ.biUnion fun s : TotalFace K => s.val

private abbrev usedVertexType (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] :=
  {x : V // x ∈ usedVertices K}

private instance usedVertexFintype (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] : Fintype (usedVertexType K) :=
  Fintype.ofFinset (usedVertices K) (fun _ => Iff.rfl)

private noncomputable def usedVertexOrderIso (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] : usedVertexType K ≃o Fin (Fintype.card (usedVertexType K)) := by
  exact (Fintype.orderIsoFinOfCardEq (usedVertexType K) rfl).symm

private theorem mem_usedVertices_of_face {s : Finset V} (hs : s ∈ K) {x : V}
    (hx : x ∈ s) : x ∈ usedVertices K := by
  unfold usedVertices
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨⟨s, hs⟩, hx⟩

private def supportLabel (K : PreAbstractSimplicialComplex V) [Fintype (TotalFace K)]
    (x : V) : ULift.{v} (Option (Fin (Fintype.card (usedVertexType K)))) :=
  ULift.up <|
    if hx : x ∈ usedVertices K then some (usedVertexOrderIso K ⟨x, hx⟩) else none

private theorem supportLabel_injectiveOn (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] : Set.InjOn (supportLabel K) (↑(usedVertices K)) := by
  intro x hx y hy hxy
  have hx' : x ∈ usedVertices K := by simpa using hx
  have hy' : y ∈ usedVertices K := by simpa using hy
  have hsome : some (usedVertexOrderIso K ⟨x, hx⟩) =
      some (usedVertexOrderIso K ⟨y, hy⟩) := by
    simpa only [supportLabel, dite_eq_left hx', dite_eq_left hy'] using
      congrArg ULift.down hxy
  have hidx := Option.some.inj hsome
  have hsub : (⟨x, hx⟩ : usedVertexType K) = ⟨y, hy⟩ :=
    (usedVertexOrderIso K).injective hidx
  exact congrArg Subtype.val hsub

private noncomputable def supportUnlabel (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] [Nonempty V] :
    ULift.{v} (Option (Fin (Fintype.card (usedVertexType K)))) → V
  | ⟨none⟩ => Classical.choice (inferInstance : Nonempty V)
  | ⟨some i⟩ => (usedVertexOrderIso K).symm i

private theorem supportUnlabel_supportLabel (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] [Nonempty V] {x : V} (hx : x ∈ usedVertices K) :
    supportUnlabel K (supportLabel K x) = x := by
  simp [supportUnlabel, supportLabel, hx]

private theorem supportLabel_supportUnlabel_of_face_mem (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] [Nonempty V] {s : Finset V} (hs : s ∈ K)
    {y : ULift.{v} (Option (Fin (Fintype.card (usedVertexType K))))}
    (hy : y ∈ s.image (supportLabel K)) :
    supportLabel K (supportUnlabel K y) = y := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [supportUnlabel_supportLabel K (mem_usedVertices_of_face hs hx)]

private noncomputable def moduleULiftDownIso (k : Type v) [Ring k]
    (M : ModuleCat.{max u v} k) :
    (ModuleCat.uliftFunctor.{v, max u v} k).obj M ≅ M := by
  let e := ULift.moduleEquiv.{v, max u v, v} (R := k) (M := M)
  exact {
    hom := ModuleCat.ofHom e.toLinearMap
    inv := ModuleCat.ofHom e.symm.toLinearMap
    hom_inv_id := by
      apply ModuleCat.hom_ext
      ext x
      exact e.symm_apply_apply x
    inv_hom_id := by
      apply ModuleCat.hom_ext
      ext x
      exact e.apply_symm_apply x
  }

private theorem moduleULiftDownIso_naturality (k : Type v) [Ring k]
    {M N : ModuleCat.{max u v} k} (f : M ⟶ N) :
    (ModuleCat.uliftFunctor.{v, max u v} k).map f ≫ (moduleULiftDownIso k N).hom =
      (moduleULiftDownIso k M).hom ≫ f := by
  apply ModuleCat.hom_ext
  ext x
  rfl

private def relabelledComplex (K : PreAbstractSimplicialComplex V)
    [Fintype (TotalFace K)] :
    PreAbstractSimplicialComplex (ULift.{v} (Option (Fin (Fintype.card (usedVertexType K))))) :=
  PreAbstractSimplicialComplex.map K (supportLabel K)

private theorem supportLabel_injOn_face (s : TotalFace K) :
    Set.InjOn (supportLabel K) (↑s.val) := by
  intro x hx y hy hxy
  exact supportLabel_injectiveOn K
    (mem_usedVertices_of_face s.property hx)
    (mem_usedVertices_of_face s.property hy) hxy

private theorem supportLabel_image_injective {s t : TotalFace K}
    (h : s.val.image (supportLabel K) = t.val.image (supportLabel K)) : s = t := by
  apply Subtype.ext
  apply Finset.ext
  intro x
  constructor
  · intro hx
    have hxs := mem_usedVertices_of_face s.property hx
    have hmem : supportLabel K x ∈ t.val.image (supportLabel K) := by
      rw [← h]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hmem
    have hxy' := supportLabel_injectiveOn K hxs
      (mem_usedVertices_of_face t.property hy) hxy.symm
    simpa [hxy'] using hy
  · intro hx
    have htx := mem_usedVertices_of_face t.property hx
    have hmem : supportLabel K x ∈ s.val.image (supportLabel K) := by
      rw [h]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hmem
    have hxy' := supportLabel_injectiveOn K
      (mem_usedVertices_of_face s.property hy) htx hxy
    simpa [hxy'] using hy

private noncomputable def totalFaceRelabelEquiv :
    TotalFace K ≃ TotalFace (relabelledComplex K) := by
  let F : TotalFace K → TotalFace (relabelledComplex K) := fun s =>
    ⟨s.val.image (supportLabel K), by
      change s.val.image (supportLabel K) ∈
        (fun t : Finset V => t.image (supportLabel K)) '' K.faces
      exact Set.mem_image_of_mem _ s.property⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro s t h
    apply supportLabel_image_injective
    exact congrArg Subtype.val h
  · intro t
    have ht := t.property
    change t.val ∈ (fun s : Finset V => s.image (supportLabel K)) '' K.faces at ht
    simp only [Set.mem_image] at ht
    rcases ht with ⟨s, hs, hst⟩
    exact ⟨⟨s, hs⟩, Subtype.ext hst⟩

private theorem totalFaceRelabel_card (s : TotalFace K) :
    (totalFaceRelabelEquiv (K := K) s).val.card = s.val.card := by
  change (s.val.image (supportLabel K)).card = s.val.card
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  exact supportLabel_injectiveOn K
    (mem_usedVertices_of_face s.property hx)
    (mem_usedVertices_of_face s.property hy) hxy

private noncomputable instance relabelledTotalFaceFintype :
    Fintype (TotalFace (relabelledComplex K)) :=
  Fintype.ofEquiv (TotalFace K) (totalFaceRelabelEquiv (K := K))

private theorem totalFaceRelabelCard :
    Fintype.card (TotalFace K) = Fintype.card (TotalFace (relabelledComplex K)) :=
  Fintype.card_congr (totalFaceRelabelEquiv (K := K))

private theorem totalFaceRelabel_subset_reflect {s t : TotalFace K}
    (h : (totalFaceRelabelEquiv (K := K) s).val ⊆
      (totalFaceRelabelEquiv (K := K) t).val) : s.val ⊆ t.val := by
  intro x hx
  have hxused := mem_usedVertices_of_face s.property hx
  have hmem : supportLabel K x ∈ (totalFaceRelabelEquiv (K := K) t).val :=
    h (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hmem
  have hxy' := supportLabel_injectiveOn K hxused
    (mem_usedVertices_of_face t.property hy) hxy.symm
  simpa [hxy'] using hy

private noncomputable def relabelledFilter :
    FilterFunction (relabelledComplex K) α where
  value s := f.value ((totalFaceRelabelEquiv (K := K)).symm s)
  mono := by
    intro s t hst
    apply f.mono
    have hst' :
        (totalFaceRelabelEquiv (K := K) ((totalFaceRelabelEquiv (K := K)).symm s)).val ⊆
          (totalFaceRelabelEquiv (K := K) ((totalFaceRelabelEquiv (K := K)).symm t)).val := by
      rw [(totalFaceRelabelEquiv (K := K)).apply_symm_apply s,
        (totalFaceRelabelEquiv (K := K)).apply_symm_apply t]
      exact hst
    exact totalFaceRelabel_subset_reflect (K := K) hst'

private theorem totalFaceRelabel_ssubset_reflect {s t : TotalFace K}
    (h : (totalFaceRelabelEquiv (K := K) s).val ⊂
      (totalFaceRelabelEquiv (K := K) t).val) : s.val ⊂ t.val := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨totalFaceRelabel_subset_reflect (K := K) h.subset, ?_⟩
  intro hst
  apply h.ne
  have hst' : s = t := Subtype.ext hst
  subst t
  rfl

private noncomputable def relabelledCompatibleOrder (e : CompatibleOrder f) :
    CompatibleOrder (relabelledFilter (K := K) (f := f)) := by
  let hcard := totalFaceRelabelCard (K := K)
  refine
    { enum := (finCongr hcard.symm).trans
        (e.enum.trans (totalFaceRelabelEquiv (K := K)))
      face_lt := ?_
      monotone := ?_ }
  · intro i j hface
    let i' : Fin (Fintype.card (TotalFace K)) := finCongr hcard.symm i
    let j' : Fin (Fintype.card (TotalFace K)) := finCongr hcard.symm j
    have hface' :
        (totalFaceRelabelEquiv (K := K) (e.enum i')).val ⊂
          (totalFaceRelabelEquiv (K := K) (e.enum j')).val := hface
    exact e.face_lt i' j' (totalFaceRelabel_ssubset_reflect (K := K) hface')
  · intro i j hij
    let i' : Fin (Fintype.card (TotalFace K)) := finCongr hcard.symm i
    let j' : Fin (Fintype.card (TotalFace K)) := finCongr hcard.symm j
    have hindex : i' ≤ j' := by
      apply Fin.le_iff_val_le_val.mpr
      have hij' := Fin.le_iff_val_le_val.mp hij
      simpa [i', j', finCongr_apply] using hij'
    change f.value ((totalFaceRelabelEquiv (K := K)).symm
      (totalFaceRelabelEquiv (K := K) (e.enum i'))) ≤
      f.value ((totalFaceRelabelEquiv (K := K)).symm
        (totalFaceRelabelEquiv (K := K) (e.enum j')))
    have hmon := e.monotone hindex
    change f.value (e.enum i') ≤ f.value (e.enum j') at hmon
    rw [(totalFaceRelabelEquiv (K := K)).symm_apply_apply,
      (totalFaceRelabelEquiv (K := K)).symm_apply_apply]
    exact hmon

private theorem relabelledCompatibleOrder_enum_map (e : CompatibleOrder f)
    (i : Fin (Fintype.card (TotalFace K))) :
    ((relabelledCompatibleOrder (K := K) (f := f) e).enum)
        (finCongr (totalFaceRelabelCard (K := K)) i) =
      totalFaceRelabelEquiv (K := K) (e.enum i) := by
  simp [relabelledCompatibleOrder]

private theorem relabelledCompatibleOrder_index (e : CompatibleOrder f)
    (s : TotalFace K) :
    ((relabelledCompatibleOrder (K := K) (f := f) e).enum.symm
      (totalFaceRelabelEquiv (K := K) s)).val = (e.enum.symm s).val := by
  have h := congrArg (relabelledCompatibleOrder (K := K) (f := f) e).enum.symm
    (relabelledCompatibleOrder_enum_map (K := K) (f := f) e (e.enum.symm s))
  have hval := congrArg Fin.val h
  rw [Equiv.symm_apply_apply] at hval
  rw [e.enum.apply_symm_apply] at hval
  simpa only [finCongr_apply_coe] using hval.symm

private theorem relabelledPrefix_image_iff (e : CompatibleOrder f) (m : ℕ)
    (t : Finset (ULift.{v} (Option (Fin (Fintype.card (usedVertexType K)))))) :
    t ∈ (relabelledCompatibleOrder (K := K) (f := f) e).prefixComplex m ↔
      ∃ s ∈ e.prefixComplex m, s.image (supportLabel K) = t := by
  constructor
  · intro ht
    obtain ⟨htK, hidx⟩ :=
      ((relabelledCompatibleOrder (K := K) (f := f) e).mem_prefixComplex m t).mp ht
    let t' : TotalFace K := (totalFaceRelabelEquiv (K := K)).symm ⟨t, htK⟩
    have hface : totalFaceRelabelEquiv (K := K) t' = ⟨t, htK⟩ :=
      (totalFaceRelabelEquiv (K := K)).apply_symm_apply ⟨t, htK⟩
    have hval : t'.val.image (supportLabel K) = t := congrArg Subtype.val hface
    have hindex := relabelledCompatibleOrder_index (K := K) (f := f) e t'
    rw [← hface, hindex] at hidx
    have htidx : (e.enum.symm t').val < m := hidx
    exact ⟨t'.val, (e.mem_prefixComplex m t'.val).mpr ⟨t'.property, htidx⟩, hval⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hsK, hidx⟩ := (e.mem_prefixComplex m s).mp hs
    let s' : TotalFace K := ⟨s, hsK⟩
    have hsrel : s.image (supportLabel K) ∈ relabelledComplex K := by
      change s.image (supportLabel K) ∈
        (fun t : Finset V => t.image (supportLabel K)) '' K.faces
      exact ⟨s, s'.property, rfl⟩
    let t' : TotalFace (relabelledComplex K) := ⟨s.image (supportLabel K), hsrel⟩
    have hface : totalFaceRelabelEquiv (K := K) s' = t' := by
      apply Subtype.ext
      rfl
    have hindex := relabelledCompatibleOrder_index (K := K) (f := f) e s'
    apply ((relabelledCompatibleOrder (K := K) (f := f) e).mem_prefixComplex m _).mpr
    refine ⟨t'.property, ?_⟩
    change ((relabelledCompatibleOrder (K := K) (f := f) e).enum.symm t').val < m
    rw [← hface, hindex]
    exact hidx

private noncomputable def liftedSupportForward (e : CompatibleOrder f) (i : ℕ)
    [Nonempty V] :
    VertexMap (simplicialComplexULift.{u, v} (e.prefixComplex i))
      (simplicialComplexULift.{v, u}
        ((relabelledCompatibleOrder (K := K) (f := f) e).prefixComplex i)) where
  toFun x := ULift.up (supportLabel K x.down)
  map_face := by
    intro s hs
    simp only [simplicialComplexULift, PreAbstractSimplicialComplex.map, Set.mem_image] at hs
    rcases hs with ⟨t, ht, rfl⟩
    refine ⟨t.image (supportLabel K), ?_, ?_⟩
    · exact (relabelledPrefix_image_iff (K := K) (f := f) e i _).mpr
        ⟨t, ht, rfl⟩
    · apply Finset.ext
      intro y
      simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨a, ⟨x, hx, hxa⟩, hay⟩
        subst a
        refine ⟨ULift.up x, ⟨x, hx, rfl⟩, ?_⟩
        simpa only [ULift.down_up] using hay
      · rintro ⟨a, ⟨x, hx, hxa⟩, hay⟩
        subst a
        refine ⟨supportLabel K x, ⟨x, hx, rfl⟩, ?_⟩
        simpa only [ULift.down_up] using hay

private noncomputable def liftedSupportBackward (e : CompatibleOrder f) (i : ℕ)
    [Nonempty V] :
    VertexMap (simplicialComplexULift.{v, u}
      ((relabelledCompatibleOrder (K := K) (f := f) e).prefixComplex i))
      (simplicialComplexULift.{u, v} (e.prefixComplex i)) where
  toFun y := ULift.up (supportUnlabel K y.down)
  map_face := by
    intro s hs
    simp only [simplicialComplexULift, PreAbstractSimplicialComplex.map,
      Set.mem_image] at hs
    rcases hs with ⟨t, ht, rfl⟩
    obtain ⟨t₀, ht₀, hlabel⟩ :=
      (relabelledPrefix_image_iff (K := K) (f := f) e i t).mp ht
    refine ⟨t₀, ht₀, ?_⟩
    apply Finset.ext
    intro z
    simp only [Finset.mem_image, Function.comp_apply, ULift.down_up]
    constructor
    · rintro ⟨x, hx, hxz⟩
      refine ⟨ULift.up (supportLabel K x), ?_, ?_⟩
      · refine ⟨supportLabel K x, ?_, rfl⟩
        rw [← hlabel]
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      · simpa only [ULift.down_up,
          supportUnlabel_supportLabel K
            (mem_usedVertices_of_face ((e.mem_prefixComplex i t₀).mp ht₀).1 hx)] using hxz
    · rintro ⟨a, ⟨y, hy, hay⟩, haz⟩
      subst a
      have hy' : y ∈ t₀.image (supportLabel K) := by
        simpa [hlabel] using hy
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy'
      refine ⟨x, hx, ?_⟩
      rw [← hxy, supportUnlabel_supportLabel K
        (mem_usedVertices_of_face ((e.mem_prefixComplex i t₀).mp ht₀).1 hx)] at haz
      exact haz

private theorem liftedSupportBackward_forward_on_face (e : CompatibleOrder f) (i : ℕ)
    [Nonempty V] {s : Finset (ULift.{v} V)}
    (hs : s ∈ simplicialComplexULift.{u, v} (e.prefixComplex i)) {x : ULift.{v} V}
    (hx : x ∈ s) :
    liftedSupportBackward (K := K) (f := f) e i
      (liftedSupportForward (K := K) (f := f) e i x) = x := by
  letI : DecidableEq (ULift.{v} V) := Classical.decEq _
  simp only [simplicialComplexULift, PreAbstractSimplicialComplex.map] at hs
  rcases hs with ⟨t, ht, rfl⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  change ULift.up (supportUnlabel K (supportLabel K a)) = ULift.up a
  exact congrArg ULift.up
    (supportUnlabel_supportLabel K (mem_usedVertices_of_face
      ((e.mem_prefixComplex i t).mp ht).1 ha))

private theorem liftedSupportForward_backward_on_face (e : CompatibleOrder f) (i : ℕ)
    [Nonempty V] {s : Finset (ULift.{u} (ULift.{v}
      (Option (Fin (Fintype.card (usedVertexType K))))))}
    (hs : s ∈ simplicialComplexULift.{v, u}
      ((relabelledCompatibleOrder (K := K) (f := f) e).prefixComplex i))
    {x : ULift.{u} (ULift.{v} (Option (Fin (Fintype.card (usedVertexType K)))))}
    (hx : x ∈ s) :
    liftedSupportForward (K := K) (f := f) e i
      (liftedSupportBackward (K := K) (f := f) e i x) = x := by
  letI : DecidableEq (ULift.{u} (ULift.{v}
      (Option (Fin (Fintype.card (usedVertexType K)))))) := Classical.decEq _
  letI : DecidableEq (ULift.{v} (Option (Fin (Fintype.card (usedVertexType K))))) :=
    Classical.decEq _
  simp only [simplicialComplexULift, PreAbstractSimplicialComplex.map] at hs
  rcases hs with ⟨t, ht, rfl⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨t₀, ht₀, hlabel⟩ :=
    (relabelledPrefix_image_iff (K := K) (f := f) e i t).mp ht
  have hmem := congrArg (fun s : Finset (ULift.{v}
      (Option (Fin (Fintype.card (usedVertexType K))))) => y ∈ s) hlabel.symm
  have hy' : y ∈ t₀.image (supportLabel K) := by
    simpa only [Finset.mem_image] using hmem.mp hy
  obtain ⟨a, ha, hya⟩ := Finset.mem_image.mp hy'
  subst y
  change ULift.up (supportLabel K (supportUnlabel K (supportLabel K a))) =
    ULift.up (supportLabel K a)
  exact congrArg (fun x => ULift.up (supportLabel K x))
    (supportUnlabel_supportLabel K
      (mem_usedVertices_of_face ((e.mem_prefixComplex i t₀).mp ht₀).1 ha))

private noncomputable def liftedPrefixHomologyIso (e : CompatibleOrder f) (i : ℕ)
    [Nonempty V] (k : Type v) [Ring k] (p : ℕ) :
    simplicialHomologyOrderFree
        (simplicialComplexULift.{u, v} (e.prefixComplex i)) k p ≅
      simplicialHomologyOrderFree
        (simplicialComplexULift.{v, u}
          ((relabelledCompatibleOrder (K := K) (f := f) e).prefixComplex i)) k p := by
  letI : LinearOrder (ULift.{v} V) := IsWellOrder.linearOrder WellOrderingRel
  letI : LinearOrder (ULift.{u} (ULift.{v}
      (Option (Fin (Fintype.card (usedVertexType K)))))) :=
    IsWellOrder.linearOrder WellOrderingRel
  let φ := liftedSupportForward (K := K) (f := f) e i
  let ψ := liftedSupportBackward (K := K) (f := f) e i
  have hφ : ∀ s ∈ simplicialComplexULift.{u, v} (e.prefixComplex i),
      ∀ x ∈ s, ψ (φ x) = x := by
    intro s hs x hx
    exact liftedSupportBackward_forward_on_face (K := K) (f := f) e i hs hx
  have hψ : ∀ t ∈ simplicialComplexULift.{v, u}
      ((relabelledCompatibleOrder (K := K) (f := f) e).prefixComplex i),
      ∀ y ∈ t, φ (ψ y) = y := by
    intro t ht y hy
    exact liftedSupportForward_backward_on_face (K := K) (f := f) e i ht hy
  exact {
    hom := simplicialHomologyMapOrderFree k p φ
    inv := simplicialHomologyMapOrderFree k p ψ
    hom_inv_id := by
      change simplicialHomologyMap k φ p ≫ simplicialHomologyMap k ψ p = 𝟙 _
      exact simplicialHomologyMap_comp_eq_id k φ ψ hφ p
    inv_hom_id := by
      change simplicialHomologyMap k ψ p ≫ simplicialHomologyMap k φ p = 𝟙 _
      exact simplicialHomologyMap_comp_eq_id k ψ φ hψ p
  }

private theorem orderFreeHomologyMap_comp
    {A B C : Type (max u v)}
    {X : PreAbstractSimplicialComplex A} {Y : PreAbstractSimplicialComplex B}
    {Z : PreAbstractSimplicialComplex C} (k : Type v) [Ring k] (p : ℕ)
    (f : VertexMap X Y) (g : VertexMap Y Z) :
    simplicialHomologyMapOrderFree k p f ≫ simplicialHomologyMapOrderFree k p g =
      simplicialHomologyMapOrderFree k p (VertexMap.comp f g) := by
  simpa only [simplicialHomologyMapOrderFree, simplicialHomologyOrderFree] using
    (simplicialHomologyMap_comp k f g p).symm

private theorem liftedPrefixHomologyIso_hom (e : CompatibleOrder f) (i : ℕ)
    [Nonempty V] (k : Type v) [Ring k] (p : ℕ) :
    (liftedPrefixHomologyIso (K := K) (f := f) e i k p).hom =
      simplicialHomologyMapOrderFree k p (liftedSupportForward (K := K) (f := f) e i) := rfl

private theorem liftedPrefixHomologyIso_naturality (e : CompatibleOrder f)
    {i j : ℕ} (hij : i ≤ j) [Nonempty V] (k : Type v) [Ring k] (p : ℕ) :
    simplicialHomologyMapOrderFree k p
        (inclusionVertexMap (simplicialComplexULift_mono
          (e.prefixComplex_mono hij))) ≫
      (liftedPrefixHomologyIso (K := K) (f := f) e j k p).hom =
    (liftedPrefixHomologyIso (K := K) (f := f) e i k p).hom ≫
      simplicialHomologyMapOrderFree k p
        (inclusionVertexMap (simplicialComplexULift_mono
          ((relabelledCompatibleOrder (K := K) (f := f) e).prefixComplex_mono hij))) := by
  rw [liftedPrefixHomologyIso_hom, liftedPrefixHomologyIso_hom,
    orderFreeHomologyMap_comp, orderFreeHomologyMap_comp]
  apply congrArg (simplicialHomologyMapOrderFree k p)
  apply VertexMap.ext
  intro x
  rfl

private def relabelledStageMap :
    Fin (faceCount K + 1) →o
      Fin (faceCount (relabelledComplex K) + 1) where
  toFun i := ⟨i.val, by
    change i.val < Fintype.card (TotalFace (relabelledComplex K)) + 1
    rw [← totalFaceRelabelCard (K := K)]
    exact i.isLt⟩
  monotone' := by
    intro i j hij
    exact Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hij)

@[simp] private theorem relabelledStageMap_val (i : Fin (faceCount K + 1)) :
    (relabelledStageMap (K := K) i).val = i.val := rfl

/-- The pivot barcode computed after the internal finite-support relabelling, with all interval
endpoints returned to the original face-prefix index size. -/
noncomputable def facePivotBarcodeOrderFreeCrossUniverse
    (k : Type v) [Field k] [DecidableEq k] (e : CompatibleOrder f) (p : ℕ) :
    Multiset (FiniteInterval (faceCount K + 1)) :=
  reindexBarcode (relabelledStageMap (K := K))
    (facePivotBarcodeOrderFree k
      (relabelledCompatibleOrder (K := K) (f := f) e) p)

/-- The actual order-free homology of the original indexed face prefixes, with coefficients in
an independently sized field. -/
noncomputable def facePrefixModuleOrderFreeCrossUniverse
    (k : Type v) [Field k] (e : CompatibleOrder f) (n : ℕ) :
    PModule.{v, 0, max u v} k (Fin (faceCount K + 1)) := by
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  exact simplicialHomologyPModule k
    (TDA.Filtration.reindex
      (⟨Fin.val, fun _ _ h => h⟩ : Fin (faceCount K + 1) →o ℕ)
      e.prefixFiltration) n

/-- The values of the cross-universe prefix module are the original order-free homology groups. -/
theorem facePrefixModuleOrderFreeCrossUniverse_obj
    (k : Type v) [Field k] (e : CompatibleOrder f) (n : ℕ)
    (i : Fin (faceCount K + 1)) :
    (facePrefixModuleOrderFreeCrossUniverse (K := K) k e n).obj i =
      simplicialHomologyOrderFree (e.prefixComplex i.val) k n := rfl

/-- The structure map of the cross-universe prefix module is the original order-free inclusion
map between the corresponding face prefixes. -/
theorem facePrefixModuleOrderFreeCrossUniverse_map
    (k : Type v) [Field k] (e : CompatibleOrder f) (n : ℕ)
    {i j : Fin (faceCount K + 1)} (hij : i ≤ j) :
    (facePrefixModuleOrderFreeCrossUniverse (K := K) k e n).map (homOfLE hij) =
      simplicialHomologyMapOrderFree k n
        (inclusionVertexMap (e.prefixComplex_mono (Fin.le_iff_val_le_val.mp hij))) := by
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  unfold facePrefixModuleOrderFreeCrossUniverse
  change structureMap
    (simplicialHomologyPModule k
      (TDA.Filtration.reindex
        (⟨Fin.val, fun _ _ h => h⟩ : Fin (faceCount K + 1) →o ℕ)
        e.prefixFiltration) n) hij = _
  rw [simplicialHomologyPModule_structureMap]
  simp only [simplicialHomologyMapOrderFree, simplicialHomologyMap_inclusion]
  apply congrArg (fun h => simplicialHomologyIncl k h n)
  exact Subsingleton.elim _ _

private noncomputable def relabelledPrefixModuleOrderFreeOnOriginalIndex
    (k : Type v) [Field k] (e : CompatibleOrder f) (n : ℕ) :
    PModule.{v, 0, v} k (Fin (faceCount K + 1)) :=
  reindex (relabelledStageMap (K := K))
    (facePrefixModuleOrderFree k (relabelledCompatibleOrder (K := K) (f := f) e) n)

private theorem relabelledPrefixModuleOrderFreeOnOriginalIndex_obj
    (k : Type v) [Field k] (e : CompatibleOrder f) (n : ℕ)
    (i : Fin (faceCount K + 1)) :
    (relabelledPrefixModuleOrderFreeOnOriginalIndex (K := K) (f := f) k e n).obj i =
      simplicialHomologyOrderFree
        ((relabelledCompatibleOrder (K := K) (f := f) e).prefixComplex i.val) k n := by
  simp [relabelledPrefixModuleOrderFreeOnOriginalIndex, facePrefixModuleOrderFree_obj]

private noncomputable def facePrefixHomologyStageIso (e : CompatibleOrder f) (i : ℕ)
    [Nonempty V] (k : Type v) [Field k] (p : ℕ) :
    simplicialHomologyOrderFree (e.prefixComplex i) k p ≅
      (ModuleCat.uliftFunctor.{u, v} k).obj
        (simplicialHomologyOrderFree
          ((relabelledCompatibleOrder (K := K) (f := f) e).prefixComplex i) k p) := by
  let Kᵢ := e.prefixComplex i
  let Lᵢ := (relabelledCompatibleOrder (K := K) (f := f) e).prefixComplex i
  let Kᵢ' := simplicialComplexULift.{u, v} Kᵢ
  let Lᵢ' := simplicialComplexULift.{v, u} Lᵢ
  exact (moduleULiftDownIso k (simplicialHomologyOrderFree Kᵢ k p)).symm ≪≫
    simplicialHomologyOrderFreeULiftIso.{u, v, v} Kᵢ k p ≪≫
    liftedPrefixHomologyIso (K := K) (f := f) e i k p ≪≫
    (simplicialHomologyOrderFreeULiftIso.{v, v, u} Lᵢ k p).symm

private theorem facePrefixHomologyStageIso_hom (e : CompatibleOrder f) (i : ℕ)
    [Nonempty V] (k : Type v) [Field k] (p : ℕ) :
    (facePrefixHomologyStageIso (K := K) (f := f) e i k p).hom =
      (moduleULiftDownIso k (simplicialHomologyOrderFree (e.prefixComplex i) k p)).inv ≫
      (simplicialHomologyOrderFreeULiftIso.{u, v, v} (e.prefixComplex i) k p).hom ≫
      (liftedPrefixHomologyIso (K := K) (f := f) e i k p).hom ≫
      (simplicialHomologyOrderFreeULiftIso.{v, v, u}
        ((relabelledCompatibleOrder (K := K) (f := f) e).prefixComplex i) k p).inv := rfl

private theorem isoSquare_symm {C : Type*} [Category C]
    {X₀ X₁ Y₀ Y₁ : C} (a₀ : X₀ ≅ Y₀) (a₁ : X₁ ≅ Y₁)
    (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁)
    (h : f ≫ a₁.hom = a₀.hom ≫ g) :
    g ≫ a₁.inv = a₀.inv ≫ f := by
  apply (cancel_mono a₁.hom).1
  calc
    (g ≫ a₁.inv) ≫ a₁.hom = g := by simp
    _ = a₀.inv ≫ (a₀.hom ≫ g) := by simp
    _ = a₀.inv ≫ (f ≫ a₁.hom) := by rw [h]
    _ = (a₀.inv ≫ f) ≫ a₁.hom := by simp

private theorem facePrefixHomologyStageIso_naturality (e : CompatibleOrder f)
    {i j : ℕ} (hij : i ≤ j) [Nonempty V] (k : Type v) [Field k] (p : ℕ) :
    simplicialHomologyMapOrderFree k p
        (inclusionVertexMap (e.prefixComplex_mono hij)) ≫
      (facePrefixHomologyStageIso (K := K) (f := f) e j k p).hom =
    (facePrefixHomologyStageIso (K := K) (f := f) e i k p).hom ≫
      (ModuleCat.uliftFunctor.{u, v} k).map
        (simplicialHomologyMapOrderFree k p
          (inclusionVertexMap
            ((relabelledCompatibleOrder (K := K) (f := f) e).prefixComplex_mono hij))) := by
  let L := relabelledCompatibleOrder (K := K) (f := f) e
  let hS := e.prefixComplex_mono hij
  let hL := L.prefixComplex_mono hij
  let f₀ := simplicialHomologyMapOrderFree k p (inclusionVertexMap hS)
  let f₁ := (ModuleCat.uliftFunctor.{v, max u v} k).map f₀
  let f₂ := simplicialHomologyMapOrderFree k p
    (inclusionVertexMap (simplicialComplexULift_mono hS))
  let f₃ := simplicialHomologyMapOrderFree k p
    (inclusionVertexMap (simplicialComplexULift_mono hL))
  let f₄ := (ModuleCat.uliftFunctor.{u, v} k).map
    (simplicialHomologyMapOrderFree k p (inclusionVertexMap hL))
  let dᵢ := moduleULiftDownIso k (simplicialHomologyOrderFree (e.prefixComplex i) k p)
  let dⱼ := moduleULiftDownIso k (simplicialHomologyOrderFree (e.prefixComplex j) k p)
  let aᵢ := simplicialHomologyOrderFreeULiftIso.{u, v, v} (e.prefixComplex i) k p
  let aⱼ := simplicialHomologyOrderFreeULiftIso.{u, v, v} (e.prefixComplex j) k p
  let bᵢ := liftedPrefixHomologyIso (K := K) (f := f) e i k p
  let bⱼ := liftedPrefixHomologyIso (K := K) (f := f) e j k p
  let cᵢ := simplicialHomologyOrderFreeULiftIso.{v, v, u} (L.prefixComplex i) k p
  let cⱼ := simplicialHomologyOrderFreeULiftIso.{v, v, u} (L.prefixComplex j) k p
  have h₀ : f₁ ≫ dⱼ.hom = dᵢ.hom ≫ f₀ :=
    moduleULiftDownIso_naturality k f₀
  have h₁ := simplicialHomologyOrderFreeULiftIso_naturality.{u, v, v} hS k p
  have h₂ := liftedPrefixHomologyIso_naturality (K := K) (f := f) e hij k p
  have h₃ := simplicialHomologyOrderFreeULiftIso_naturality.{v, v, u} hL k p
  have ha : f₀ ≫ dⱼ.symm.hom = dᵢ.symm.hom ≫ f₁ :=
    isoSquare_symm dᵢ dⱼ f₁ f₀ h₀
  have hb : f₁ ≫ aⱼ.hom = aᵢ.hom ≫ f₂ := h₁
  have hc : f₂ ≫ bⱼ.hom = bᵢ.hom ≫ f₃ := h₂
  have hd : f₃ ≫ cⱼ.symm.hom = cᵢ.symm.hom ≫ f₄ :=
    isoSquare_symm cᵢ cⱼ f₄ f₃ h₃
  rw [facePrefixHomologyStageIso_hom, facePrefixHomologyStageIso_hom]
  simp only [Category.assoc]
  calc
    f₀ ≫ dⱼ.symm.hom ≫ aⱼ.hom ≫ bⱼ.hom ≫ cⱼ.symm.hom =
        dᵢ.symm.hom ≫ f₁ ≫ aⱼ.hom ≫ bⱼ.hom ≫ cⱼ.symm.hom := by
      rw [reassoc_of% ha]
    _ = dᵢ.symm.hom ≫ aᵢ.hom ≫ f₂ ≫ bⱼ.hom ≫ cⱼ.symm.hom := by
      rw [reassoc_of% hb]
    _ = dᵢ.symm.hom ≫ aᵢ.hom ≫ bᵢ.hom ≫ f₃ ≫ cⱼ.symm.hom := by
      rw [reassoc_of% hc]
    _ = dᵢ.symm.hom ≫ aᵢ.hom ≫ bᵢ.hom ≫ cᵢ.symm.hom ≫ f₄ := by
      exact congrArg (fun g => dᵢ.symm.hom ≫ aᵢ.hom ≫ bᵢ.hom ≫ g) hd

private noncomputable def facePrefixModuleOrderFreeCrossUniverseRelabelIsoNonempty
    (k : Type v) [Field k] (e : CompatibleOrder f) (p : ℕ) [Nonempty V] :
    facePrefixModuleOrderFreeCrossUniverse (K := K) (f := f) k e p ≅
      relabelledPrefixModuleOrderFreeOnOriginalIndex (K := K) (f := f) k e p ⋙
        ModuleCat.uliftFunctor.{u, v} k := by
  refine NatIso.ofComponents
    (fun i => facePrefixHomologyStageIso (K := K) (f := f) e i.val k p) ?_
  intro i j g
  simpa [facePrefixModuleOrderFreeCrossUniverse,
    relabelledPrefixModuleOrderFreeOnOriginalIndex, facePrefixModuleOrderFree,
    facePrefixModule, simplicialHomologyPModule,
    TDA.Filtration.reindex_apply, CompatibleOrder.prefixFiltration,
    reindex, CategoryTheory.Functor.comp_map, relabelledStageMap,
    simplicialHomologyOrderFree, simplicialHomologyMapOrderFree,
    simplicialHomologyMap_inclusion] using
    (facePrefixHomologyStageIso_naturality (K := K) (f := f) e (leOfHom g) k p)

private theorem bottomHomologySubsingleton {W : Type x} [LinearOrder W]
    (k : Type v) [Ring k] (n : ℕ) :
    Subsingleton (simplicialHomology (⊥ : PreAbstractSimplicialComplex W) k n) := by
  letI : Subsingleton (Chain (⊥ : PreAbstractSimplicialComplex W) k n) :=
    ⟨fun a b => (emptyChain_eq_zero k n a).trans (emptyChain_eq_zero k n b).symm⟩
  letI : Subsingleton (simplicialCycles (⊥ : PreAbstractSimplicialComplex W) k n) :=
    inferInstance
  letI : HasQuotient (simplicialCycles (⊥ : PreAbstractSimplicialComplex W) k n)
      (Submodule k (simplicialCycles (⊥ : PreAbstractSimplicialComplex W) k n)) :=
    Submodule.hasQuotient (R := k)
      (M := simplicialCycles (⊥ : PreAbstractSimplicialComplex W) k n)
  letI : Subsingleton (simplicialCycles (⊥ : PreAbstractSimplicialComplex W) k n ⧸
      simplicialBoundaries (⊥ : PreAbstractSimplicialComplex W) k n) := inferInstance
  letI : Subsingleton
      (↑(ModuleCat.of k (LinearMap.ker
        ((simplicialChainComplex (⊥ : PreAbstractSimplicialComplex W) k).sc n).g.hom ⧸
        LinearMap.range ((simplicialChainComplex
          (⊥ : PreAbstractSimplicialComplex W) k).sc n).moduleCatToCycles))) := by
    change Subsingleton (simplicialCycles (⊥ : PreAbstractSimplicialComplex W) k n ⧸
      simplicialBoundaries (⊥ : PreAbstractSimplicialComplex W) k n)
    infer_instance
  let eqv := (homologyKernelQuotient.{v, x, max x v} k
    (simplicialChainComplex (⊥ : PreAbstractSimplicialComplex W) k) n).toLinearEquiv
  exact ⟨fun a b => eqv.injective (Subsingleton.elim _ _)⟩

private theorem bottomHomologyOrderFreeSubsingleton {W : Type x}
    (k : Type v) [Ring k] (n : ℕ) :
    Subsingleton (simplicialHomologyOrderFree (⊥ : PreAbstractSimplicialComplex W) k n) := by
  letI : LinearOrder W := IsWellOrder.linearOrder WellOrderingRel
  exact bottomHomologySubsingleton k n

private theorem prefixComplex_eq_bot_of_emptyVertices
    (e : CompatibleOrder f) (i : ℕ) [IsEmpty V] : e.prefixComplex i = ⊥ := by
  apply le_antisymm
  · intro s hs
    have hsK := (e.mem_prefixComplex i s).mp hs |>.1
    have hne : s.Nonempty := (K.isRelLowerSet_faces hsK).1
    obtain ⟨x, _⟩ := hne
    exact isEmptyElim x
  · exact bot_le

private theorem prefixComplex_eq_bot_of_base_eq_bot
    {W : Type*} {L : PreAbstractSimplicialComplex W}
    [Fintype (TotalFace L)] {g : FilterFunction L α}
    (e : CompatibleOrder g) (hL : L = ⊥) (i : ℕ) : e.prefixComplex i = ⊥ := by
  apply le_antisymm
  · intro s hs
    have hsL := (e.mem_prefixComplex i s).mp hs |>.1
    rw [hL] at hsL
    exact (TDA.Filtration.mem_bot_iff s).mp hsL
  · exact bot_le

private theorem relabelledComplex_eq_bot_of_emptyVertices [IsEmpty V] :
    relabelledComplex K = ⊥ := by
  have hK : K = ⊥ := by
    apply le_antisymm
    · intro s hs
      have hne : s.Nonempty := (K.isRelLowerSet_faces hs).1
      obtain ⟨x, _⟩ := hne
      exact isEmptyElim x
    · exact bot_le
  subst K
  ext s
  change (∃ t ∈ (⊥ : PreAbstractSimplicialComplex V).faces,
      t.image (supportLabel (⊥ : PreAbstractSimplicialComplex V)) = s) ↔
    s ∈ (⊥ : PreAbstractSimplicialComplex _).faces
  constructor
  · rintro ⟨t, ht, _⟩
    change False at ht
    exact False.elim ht
  · intro hs
    change False at hs
    exact False.elim hs

private theorem facePrefixModuleOrderFreeCrossUniverse_subsingleton_of_emptyVertices
    (k : Type v) [Field k] (e : CompatibleOrder f) (p : ℕ) [IsEmpty V]
    (i : Fin (faceCount K + 1)) :
    Subsingleton ((facePrefixModuleOrderFreeCrossUniverse (K := K) (f := f) k e p).obj i) := by
  rw [facePrefixModuleOrderFreeCrossUniverse_obj,
    prefixComplex_eq_bot_of_emptyVertices (K := K) (f := f) e i.val]
  exact bottomHomologyOrderFreeSubsingleton k p

private theorem relabelledPrefixModuleOrderFreeOnOriginalIndex_subsingleton_of_emptyVertices
    (k : Type v) [Field k] (e : CompatibleOrder f) (p : ℕ) [IsEmpty V]
    (i : Fin (faceCount K + 1)) :
    Subsingleton ((relabelledPrefixModuleOrderFreeOnOriginalIndex
      (K := K) (f := f) k e p ⋙ ModuleCat.uliftFunctor.{u, v} k).obj i) := by
  have hL : relabelledComplex K = ⊥ := relabelledComplex_eq_bot_of_emptyVertices (K := K)
  letI : Subsingleton (simplicialHomologyOrderFree
      ((relabelledCompatibleOrder (K := K) (f := f) e).prefixComplex i.val) k p) := by
    rw [prefixComplex_eq_bot_of_base_eq_bot
      (relabelledCompatibleOrder (K := K) (f := f) e) hL i.val]
    exact bottomHomologyOrderFreeSubsingleton k p
  change Subsingleton (ULift.{u}
    (simplicialHomologyOrderFree
      ((relabelledCompatibleOrder (K := K) (f := f) e).prefixComplex i.val) k p))
  infer_instance

private noncomputable def subsingletonModuleIso {k : Type v} [Ring k]
    {M N : ModuleCat.{max u v} k} [Subsingleton M] [Subsingleton N] : M ≅ N := by
  refine { hom := 0, inv := 0, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply ModuleCat.hom_ext
    ext x
    exact Subsingleton.elim _ _
  · apply ModuleCat.hom_ext
    ext x
    exact Subsingleton.elim _ _

private noncomputable def facePrefixModuleOrderFreeCrossUniverseRelabelIsoEmpty
    (k : Type v) [Field k] (e : CompatibleOrder f) (p : ℕ) [IsEmpty V] :
    facePrefixModuleOrderFreeCrossUniverse (K := K) (f := f) k e p ≅
      relabelledPrefixModuleOrderFreeOnOriginalIndex (K := K) (f := f) k e p ⋙
        ModuleCat.uliftFunctor.{u, v} k := by
  refine NatIso.ofComponents (fun i => ?_) ?_
  · letI := facePrefixModuleOrderFreeCrossUniverse_subsingleton_of_emptyVertices
      (K := K) (f := f) k e p i
    letI := relabelledPrefixModuleOrderFreeOnOriginalIndex_subsingleton_of_emptyVertices
      (K := K) (f := f) k e p i
    exact subsingletonModuleIso
  · intro i j g
    letI := facePrefixModuleOrderFreeCrossUniverse_subsingleton_of_emptyVertices
      (K := K) (f := f) k e p j
    letI := relabelledPrefixModuleOrderFreeOnOriginalIndex_subsingleton_of_emptyVertices
      (K := K) (f := f) k e p j
    apply ModuleCat.hom_ext
    ext x
    exact Subsingleton.elim _ _

private noncomputable def facePrefixModuleOrderFreeCrossUniverseRelabelIso
    (k : Type v) [Field k] (e : CompatibleOrder f) (p : ℕ) :
    facePrefixModuleOrderFreeCrossUniverse (K := K) (f := f) k e p ≅
      relabelledPrefixModuleOrderFreeOnOriginalIndex (K := K) (f := f) k e p ⋙
        ModuleCat.uliftFunctor.{u, v} k := by
  classical
  by_cases hV : Nonempty V
  · letI : Nonempty V := hV
    exact facePrefixModuleOrderFreeCrossUniverseRelabelIsoNonempty
      (K := K) (f := f) k e p
  · letI : IsEmpty V := ⟨fun x => hV ⟨x⟩⟩
    exact facePrefixModuleOrderFreeCrossUniverseRelabelIsoEmpty (K := K) (f := f) k e p

private noncomputable def reindexPModuleIso {L N : ℕ} (k : Type v) [Ring k]
    {M₁ M₂ : PModule.{v, 0, v} k (Fin L)} (s : Fin N →o Fin L)
    (e : M₁ ≅ M₂) : reindex s M₁ ≅ reindex s M₂ := by
  exact Functor.isoWhiskerLeft s.toFunctor e

private noncomputable def postcomposePModuleIso (k : Type v) [Ring k]
    {P : Type} [Preorder P] {M₁ M₂ : PModule.{v, 0, v} k P}
    (F : ModuleCat.{v} k ⥤ ModuleCat.{max u v} k) (e : M₁ ≅ M₂) :
    M₁ ⋙ F ≅ M₂ ⋙ F :=
  Functor.isoWhiskerRight e F

private theorem reindexedBarcodeModuleIso (k : Type v) [Field k] [DecidableEq k]
    (e : CompatibleOrder f) (p : ℕ) :
    Nonempty
      (reindex (relabelledStageMap (K := K))
          (barcodeModule (k := k)
            (facePivotBarcodeOrderFree k
              (relabelledCompatibleOrder (K := K) (f := f) e) p)) ≅
        barcodeModule (k := k) (facePivotBarcodeOrderFreeCrossUniverse (K := K) k e p)) := by
  apply (nonempty_iso_iff_rankBarcode_eq _ _).2
  calc
    rankBarcode
        (reindex (relabelledStageMap (K := K))
          (barcodeModule (k := k)
            (facePivotBarcodeOrderFree k
              (relabelledCompatibleOrder (K := K) (f := f) e) p))) =
        reindexBarcode (relabelledStageMap (K := K))
          (rankBarcode (barcodeModule (k := k)
            (facePivotBarcodeOrderFree k
              (relabelledCompatibleOrder (K := K) (f := f) e) p))) :=
      rankBarcode_reindex
        (barcodeModule (k := k)
          (facePivotBarcodeOrderFree k
            (relabelledCompatibleOrder (K := K) (f := f) e) p))
        (relabelledStageMap (K := K))
    _ = facePivotBarcodeOrderFreeCrossUniverse (K := K) k e p := by
      simp [facePivotBarcodeOrderFreeCrossUniverse, rankBarcode_barcodeModule]
    _ = rankBarcode
        (barcodeModule (k := k)
          (facePivotBarcodeOrderFreeCrossUniverse (K := K) k e p)) :=
      (rankBarcode_barcodeModule _).symm

/-- The actual order-free homology of the original indexed face prefixes is naturally isomorphic
to the interval module of the cross-universe pivot barcode, with its carrier lifted from the
field universe to the homology universe. -/
theorem nonempty_facePrefixModuleOrderFreeCrossUniverseIsoPivotBarcodeOrderFree
    (k : Type v) [Field k] [DecidableEq k] (e : CompatibleOrder f) (p : ℕ) :
    Nonempty
      (facePrefixModuleOrderFreeCrossUniverse (K := K) k e p ≅
        barcodeModule (k := k) (facePivotBarcodeOrderFreeCrossUniverse (K := K) k e p) ⋙
          ModuleCat.uliftFunctor.{u, v} k) := by
  let e' := relabelledCompatibleOrder (K := K) (f := f) e
  let h₁ := facePrefixModuleOrderFreeCrossUniverseRelabelIso (K := K) (f := f) k e p
  let h₂ := reindexPModuleIso (k := k) (relabelledStageMap (K := K))
    (Classical.choice (nonempty_facePrefixModuleOrderFreeIsoPivotBarcodeOrderFree k e' p))
  let h₃ := postcomposePModuleIso (k := k) (ModuleCat.uliftFunctor.{u, v} k) h₂
  obtain ⟨h₄⟩ := reindexedBarcodeModuleIso (K := K) (f := f) k e p
  let h₅ := postcomposePModuleIso (k := k) (ModuleCat.uliftFunctor.{u, v} k) h₄
  exact ⟨h₁ ≪≫ h₃ ≪≫ h₅⟩

private theorem facePivotBarcodeOrderFreeCrossUniverse_unique
    (k : Type v) [Field k] [DecidableEq k] (e : CompatibleOrder f) (p : ℕ)
    (B : Multiset (FiniteInterval (faceCount K + 1)))
    (hB : Nonempty
      (facePrefixModuleOrderFreeCrossUniverse (K := K) k e p ≅
        barcodeModule (k := k) B ⋙ ModuleCat.uliftFunctor.{u, v} k)) :
    facePivotBarcodeOrderFreeCrossUniverse (K := K) k e p = B := by
  let B₀ := facePivotBarcodeOrderFreeCrossUniverse (K := K) k e p
  obtain ⟨h₀⟩ := nonempty_facePrefixModuleOrderFreeCrossUniverseIsoPivotBarcodeOrderFree
    (K := K) (f := f) k e p
  obtain ⟨hB⟩ := hB
  let F := ModuleCat.uliftFunctor.{u, v} k
  let hLift :
      (barcodeModule (k := k) B₀ ⋙ F) ≅ (barcodeModule (k := k) B ⋙ F) :=
    h₀.symm ≪≫ hB
  let hBase := Functor.fullyFaithfulCancelRight F hLift
  exact barcode_decomposition_unique_of_iso (barcodeModule (k := k) B₀) B₀ B
    (Iso.refl _) hBase

private noncomputable def pmoduleUliftDownIso (k : Type u) [Ring k]
    {P : Type} [Preorder P] (M : PModule.{u, 0, u} k P) :
    M ⋙ ModuleCat.uliftFunctor.{u, u} k ≅ M := by
  refine NatIso.ofComponents (fun i => moduleULiftDownIso.{u, u} k (M.obj i)) ?_
  intro i j h
  exact moduleULiftDownIso_naturality.{u, u} k (M.map h)

private theorem facePrefixModuleOrderFree_sameUniverse_map
    (k : Type u) [Field k] (e : CompatibleOrder f) (n : ℕ)
    {i j : Fin (faceCount K + 1)} (hij : i ≤ j) :
    (facePrefixModuleOrderFree k e n).map (homOfLE hij) =
      simplicialHomologyMapOrderFree k n
        (inclusionVertexMap (e.prefixComplex_mono (Fin.le_iff_val_le_val.mp hij))) := by
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  change structureMap (facePrefixModule k e n) hij = _
  unfold facePrefixModule
  rw [simplicialHomologyPModule_structureMap]
  simp only [simplicialHomologyMapOrderFree, simplicialHomologyMap_inclusion]
  apply congrArg (fun h => simplicialHomologyIncl k h n)
  exact Subsingleton.elim _ _

private noncomputable def facePrefixModuleOrderFreeCrossUniverseSameUniverseIso
    (k : Type u) [Field k] (e : CompatibleOrder f) (n : ℕ) :
    facePrefixModuleOrderFreeCrossUniverse (K := K) k e n ≅
      facePrefixModuleOrderFree k e n := by
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  intro i j g
  have hg : g = homOfLE (leOfHom g) := Subsingleton.elim _ _
  rw [hg]
  exact (facePrefixModuleOrderFreeCrossUniverse_map (K := K) k e n (leOfHom g)).trans
    (facePrefixModuleOrderFree_sameUniverse_map (K := K) k e n (leOfHom g)).symm

/-- When the coefficient and vertex universes agree, the cross-universe companion returns the
same pivot barcode as the existing order-free API, for the same compatible order. -/
theorem facePivotBarcodeOrderFreeCrossUniverse_eq_facePivotBarcodeOrderFree
    (k : Type u) [Field k] [DecidableEq k] (e : CompatibleOrder f) (p : ℕ) :
    facePivotBarcodeOrderFreeCrossUniverse (K := K) k e p =
      facePivotBarcodeOrderFree k e p := by
  have hOld : Nonempty
      (facePrefixModuleOrderFreeCrossUniverse (K := K) k e p ≅
        barcodeModule (k := k) (facePivotBarcodeOrderFree k e p) ⋙
          ModuleCat.uliftFunctor.{u, u} k) := by
    obtain ⟨hOld⟩ := nonempty_facePrefixModuleOrderFreeIsoPivotBarcodeOrderFree k e p
    exact ⟨facePrefixModuleOrderFreeCrossUniverseSameUniverseIso (K := K) k e p ≪≫
      hOld ≪≫
        (pmoduleUliftDownIso (k := k) (barcodeModule (k := k)
          (facePivotBarcodeOrderFree k e p))).symm⟩
  exact facePivotBarcodeOrderFreeCrossUniverse_unique (K := K) (f := f) k e p
    (facePivotBarcodeOrderFree k e p) hOld

