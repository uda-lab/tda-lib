import TDA.Sheaf.RealIntervalConstant
import TDA.Sheaf.LocallyClosedConstantMaps

/-!
# Naturality of the locally closed interval comparison

For nested interval sets, relative closedness gives a restriction map from the larger
interval and relative openness gives an extension map from the smaller interval. In
each direction the diagram map is the identity on the smaller interval and zero at
the other vertices. The comparison intertwines these maps with restriction and
extension by zero of locally constant functions.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite TopologicalSpace TDA.Persistence
  TDA.Sheaf.AlternatingDiagram TDA.Sheaf.RealStratification

namespace TDA.Sheaf.RealConstructible

variable (k : Type) [Field k] {m : ℕ} {p : Fin m → ℝ}

local notation "I[" J "]" => intervalSet p J
local notation "M[" J "]" => interval (k := k) (orient m) J
local notation "G[" hp ", " J "]" =>
  locallyClosedConstant k (X := realLine) (intervalSet p J) (isLocallyClosed_intervalSet hp J)

private def diagramToConstantStars (hp : StrictMono p) (J : FiniteInterval (2 * m + 1)) :
    M[J] ≅ (TopologicalSheaf.asSource (sections k p)).obj G[hp, J] :=
  ((extensionSectionsIso k hp).app M[J]).symm ≪≫
    (TopologicalSheaf.asSource (sections k p)).mapIso (extensionIntervalIsoLocallyClosedConstant k hp J)

private theorem diagramToConstantStars_app_apply (hp : StrictMono p)
    (J : FiniteInterval (2 * m + 1))
    (v : Fin (2 * m + 1)) (a : J.fiber (k := k) v)
    (x : locallyClosedConstantDomain I[J] (star p v)) :
    locallyClosedConstantToFunction k (isLocallyClosed_intervalSet hp J) (star p v)
        ((diagramToConstantStars k hp J).hom.app (vtx (orient m) v) a) x = a.val := by
  let e := extensionStarIso k hp M[J] v
  change locallyClosedConstantToFunction k (isLocallyClosed_intervalSet hp J) (star p v)
    ((extensionIntervalIsoLocallyClosedConstant k hp J).hom.hom.app (op (star p v)) (e.inv a)) x = _
  exact (extensionIntervalIsoLocallyClosedConstant_hom_app_star_apply k hp J v (e.inv a) x).trans
    (congrArg Subtype.val (Iso.inv_hom_id_apply e a))

private def constantMapDiagram (hp : StrictMono p) {A B : FiniteInterval (2 * m + 1)}
    (f : G[hp, A] ⟶ G[hp, B]) : M[A] ⟶ M[B] :=
  (diagramToConstantStars k hp A).hom ≫ (TopologicalSheaf.asSource (sections k p)).map f ≫
    (diagramToConstantStars k hp B).inv

private theorem constantMapDiagram_app_val (hp : StrictMono p) {A B : FiniteInterval (2 * m + 1)}
    (f : G[hp, A] ⟶ G[hp, B]) (v : Fin (2 * m + 1)) (a : A.fiber (k := k) v)
    (x : locallyClosedConstantDomain I[B] (star p v)) :
    ((constantMapDiagram k hp f).app (vtx (orient m) v) a : B.fiber (k := k) v).val =
      locallyClosedConstantToFunction k (isLocallyClosed_intervalSet hp B) (star p v)
        (f.hom.app (op (star p v)) ((diagramToConstantStars k hp A).hom.app (vtx (orient m) v) a))
        x := by
  let e := diagramToConstantStars k hp B
  let b : B.fiber (k := k) v := (constantMapDiagram k hp f).app (vtx (orient m) v) a
  have h : constantMapDiagram k hp f ≫ e.hom =
      (diagramToConstantStars k hp A).hom ≫ (TopologicalSheaf.asSource (sections k p)).map f := by
    simp [constantMapDiagram, e, Category.assoc]
  have ha := ConcreteCategory.congr_hom (NatTrans.congr_app h (vtx (orient m) v)) a
  change e.hom.app (vtx (orient m) v) b =
    f.hom.app (op (star p v)) ((diagramToConstantStars k hp A).hom.app (vtx (orient m) v) a) at ha
  rw [← ha]
  exact (diagramToConstantStars_app_apply k hp B v b x).symm

private theorem sections_map_injective_of_constructible (hp : StrictMono p)
    {F G : TopologicalSheaf (ModuleCat.{0} k) realLine}
    (hF : IsConstructible (breakpoints p) F) (hG : IsConstructible (breakpoints p) G)
    {f g : F ⟶ G} (h : (TopologicalSheaf.asSource (sections k p)).map f = (TopologicalSheaf.asSource (sections k p)).map g) : f = g := by
  let E := (equivalence k hp).functor
  let F' : Constructible k p := ⟨F, hF⟩
  let G' : Constructible k p := ⟨G, hG⟩
  let f' : F' ⟶ G' := ObjectProperty.homMk f
  let g' : F' ⟶ G' := ObjectProperty.homMk g
  have he : E.map f' = E.map g' := ObjectProperty.hom_ext _ h
  exact congrArg (fun u : F' ⟶ G' => u.hom) (E.map_injective he)

private theorem extensionIntervalIso_comp_constantMapDiagram (hp : StrictMono p)
    {A B : FiniteInterval (2 * m + 1)} (f : G[hp, A] ⟶ G[hp, B]) :
    (TopologicalSheaf.asTarget (extension k hp)).map (constantMapDiagram k hp f) ≫
        (extensionIntervalIsoLocallyClosedConstant k hp B).hom =
      (extensionIntervalIsoLocallyClosedConstant k hp A).hom ≫ f := by
  let eA := extensionIntervalIsoLocallyClosedConstant k hp A
  let eB := extensionIntervalIsoLocallyClosedConstant k hp B
  let E := TopologicalSheaf.asTarget (extension k hp)
  let S := TopologicalSheaf.asSource (sections k p)
  let η : E ⋙ S ≅ 𝟭 _ := extensionSectionsIso k hp
  let d := constantMapDiagram k hp f
  let a := diagramToConstantStars k hp A
  let b := diagramToConstantStars k hp B
  have hA := isConstructible_extension k hp (M := M[A]) (fun _ => inferInstance)
  have hB := isConstructible_of_iso eB
    (isConstructible_extension k hp (M := M[B]) (fun _ => inferInstance))
  apply sections_map_injective_of_constructible k hp hA hB
  change S.map (E.map d ≫ eB.hom) = S.map (eA.hom ≫ f)
  rw [S.map_comp, S.map_comp]
  have hn : S.map (E.map d) ≫ (η.app M[B]).hom =
      (η.app M[A]).hom ≫ d := η.hom.naturality d
  have h (J : FiniteInterval (2 * m + 1)) :
      (η.app M[J]).hom ≫ (diagramToConstantStars k hp J).hom =
        S.map (extensionIntervalIsoLocallyClosedConstant k hp J).hom := by
    let e := extensionIntervalIsoLocallyClosedConstant k hp J
    let z := η.app M[J]
    change z.hom ≫ z.inv ≫ S.map e.hom = S.map e.hom
    exact z.hom_inv_id_assoc _
  have hd : d ≫ b.hom = a.hom ≫ S.map f := by
    change (a.hom ≫ S.map f ≫ b.inv) ≫ b.hom = a.hom ≫ S.map f
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h B, ← Category.assoc, hn, Category.assoc, hd, ← Category.assoc, h A]

variable {A B : FiniteInterval (2 * m + 1)}

/-- The interval diagram map from a larger interval to a relatively closed smaller interval. -/
def intervalDiagramRestrict (hp : StrictMono p) (hAB : I[A] ⊆ I[B])
    (hclosed : IsClosed ((Subtype.val : I[B] → ℝ) ⁻¹' I[A])) : M[B] ⟶ M[A] :=
  constantMapDiagram k hp (locallyClosedConstantRestrict k (isLocallyClosed_intervalSet hp A)
    (isLocallyClosed_intervalSet hp B) hAB hclosed)

/-- The restriction diagram map is the identity on the smaller interval and zero elsewhere. -/
theorem intervalDiagramRestrict_app_val (hp : StrictMono p) (hAB : I[A] ⊆ I[B])
    (hclosed : IsClosed ((Subtype.val : I[B] → ℝ) ⁻¹' I[A]))
    (v : Fin (2 * m + 1)) (b : B.fiber (k := k) v) :
    ((intervalDiagramRestrict k hp hAB hclosed).app (vtx (orient m) v) b :
      A.fiber (k := k) v).val = if A.alive v then (b : k) else 0 := by
  by_cases hv : A.alive v
  · obtain ⟨x, hx⟩ := stratum_nonempty hp v
    have hxA : x ∈ I[A] := (mem_intervalSet_iff_alive hx).2 hv
    let z : locallyClosedConstantDomain I[A] (star p v) :=
      ⟨⟨x, hxA⟩, stratum_subset_star v hx⟩
    let f := locallyClosedConstantRestrict k (X := realLine) (isLocallyClosed_intervalSet hp A)
      (isLocallyClosed_intervalSet hp B) hAB hclosed
    have h := constantMapDiagram_app_val k hp f v b z
    change _ = if A.alive v then (b : k) else 0
    rw [ite_eq_left hv]
    refine h.trans ?_
    exact (locallyClosedConstantRestrict_app_apply k
      (isLocallyClosed_intervalSet hp A) (isLocallyClosed_intervalSet hp B)
      hAB hclosed (star p v) _ z).trans (diagramToConstantStars_app_apply k hp B v b _)
  · rw [ite_eq_right hv]
    exact fiber_val_eq_zero hv _

/-- The interval comparison intertwines the relative closed restriction maps. -/
theorem extensionIntervalIsoLocallyClosedConstant_restrict (hp : StrictMono p)
    (hAB : I[A] ⊆ I[B]) (hclosed : IsClosed ((Subtype.val : I[B] → ℝ) ⁻¹' I[A])) :
    (TopologicalSheaf.asTarget (extension k hp)).map (intervalDiagramRestrict k hp hAB hclosed) ≫
        (extensionIntervalIsoLocallyClosedConstant k hp A).hom =
      (extensionIntervalIsoLocallyClosedConstant k hp B).hom ≫
        locallyClosedConstantRestrict k (isLocallyClosed_intervalSet hp A)
          (isLocallyClosed_intervalSet hp B) hAB hclosed :=
  extensionIntervalIso_comp_constantMapDiagram k hp _

/-- The interval diagram map from a relatively open smaller interval to a larger interval. -/
def intervalDiagramExtend (hp : StrictMono p) (hAB : I[A] ⊆ I[B])
    (hopen : IsOpen ((Subtype.val : I[B] → ℝ) ⁻¹' I[A])) : M[A] ⟶ M[B] :=
  constantMapDiagram k hp (locallyClosedConstantExtend k (isLocallyClosed_intervalSet hp A)
    (isLocallyClosed_intervalSet hp B) hAB hopen)

/-- Extension on diagrams preserves the scalar. It is zero where the source fibre is zero. -/
theorem intervalDiagramExtend_app_val (hp : StrictMono p) (hAB : I[A] ⊆ I[B])
    (hopen : IsOpen ((Subtype.val : I[B] → ℝ) ⁻¹' I[A]))
    (v : Fin (2 * m + 1)) (a : A.fiber (k := k) v) :
    ((intervalDiagramExtend k hp hAB hopen).app (vtx (orient m) v) a :
      B.fiber (k := k) v).val = a.val := by
  classical
  obtain ⟨x, hx⟩ := stratum_nonempty hp v
  by_cases hv : B.alive v
  · have hxB : x ∈ I[B] := (mem_intervalSet_iff_alive hx).2 hv
    let z : locallyClosedConstantDomain I[B] (star p v) :=
      ⟨⟨x, hxB⟩, stratum_subset_star v hx⟩
    let f := locallyClosedConstantExtend k (X := realLine) (isLocallyClosed_intervalSet hp A)
      (isLocallyClosed_intervalSet hp B) hAB hopen
    refine (constantMapDiagram_app_val k hp f v a z).trans ?_
    refine (locallyClosedConstantExtend_app_apply k (isLocallyClosed_intervalSet hp A)
      (isLocallyClosed_intervalSet hp B) hAB hopen (star p v) _ z).trans ?_
    by_cases hxA : x ∈ I[A]
    · erw [dite_eq_left hxA]
      exact diagramToConstantStars_app_apply k hp A v a _
    · erw [dite_eq_right hxA]
      exact (fiber_val_eq_zero (fun h => hxA ((mem_intervalSet_iff_alive hx).2 h)) a).symm
  · have ha : ¬ A.alive v := fun h => hv ((mem_intervalSet_iff_alive hx).1
      (hAB ((mem_intervalSet_iff_alive hx).2 h)))
    exact (fiber_val_eq_zero hv _).trans (fiber_val_eq_zero ha a).symm

/-- The interval comparison intertwines the relative open extension maps. -/
theorem extensionIntervalIsoLocallyClosedConstant_extend (hp : StrictMono p)
    (hAB : I[A] ⊆ I[B]) (hopen : IsOpen ((Subtype.val : I[B] → ℝ) ⁻¹' I[A])) :
    (TopologicalSheaf.asTarget (extension k hp)).map (intervalDiagramExtend k hp hAB hopen) ≫
        (extensionIntervalIsoLocallyClosedConstant k hp B).hom =
      (extensionIntervalIsoLocallyClosedConstant k hp A).hom ≫
        locallyClosedConstantExtend k (isLocallyClosed_intervalSet hp A)
          (isLocallyClosed_intervalSet hp B) hAB hopen :=
  extensionIntervalIso_comp_constantMapDiagram k hp _

end TDA.Sheaf.RealConstructible
