import TDA.Sheaf.RealIntervalSections
import TDA.Sheaf.LocallyClosedConstant

/-!
# Constant sheaves on intervals of the real line

On a basic open, a section of the locally closed constant sheaf on an interval is a scalar
when the open meets the interval in a nonempty relatively closed set. The section module
is zero otherwise. The star diagram identifies these scalars with the interval fibres.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology TDA.Persistence
  TDA.Sheaf.AlternatingDiagram TDA.Sheaf.RealStratification

namespace TDA.Sheaf.RealConstructible

variable (k : Type) [Field k] {m : ℕ} {p : Fin m → ℝ}

private theorem preconnectedSpace_sectionDomain {I : Set ℝ} {U : Opens realLine}
    (hI : I.OrdConnected) (hU : (U : Set ℝ).OrdConnected) :
    PreconnectedSpace (locallyClosedConstantDomain I U) := by
  let D := locallyClosedConstantDomain I U
  let f : D → ℝ := fun x => x.val.val
  have hf : IsInducing f :=
    (IsInducing.subtypeVal (t := I)).comp (IsInducing.subtypeVal (t := (D : Set I)))
  have hr : Set.range f = I ∩ (U : Set ℝ) := by
    ext x
    exact ⟨fun ⟨z, hz⟩ => hz ▸ ⟨z.val.property, z.property⟩,
      fun ⟨hx, hxU⟩ => ⟨⟨⟨x, hx⟩, hxU⟩, rfl⟩⟩
  constructor
  apply hf.isPreconnected_image.1
  rw [Set.image_univ, hr]
  exact (hI.inter hU).isPreconnected

private def scalarSection {I : Set ℝ} (hI : IsLocallyClosed I) (U : Opens realLine)
    (hcl : closure I ∩ (U : Set ℝ) ⊆ I) (a : k) :
    (locallyClosedConstant k I hI).presheaf.obj (op U) := by
  let f := LocallyConstant.const (locallyClosedConstantDomain I U) a
  have hs : locallyClosedConstantSupport k f ⊆ I := fun _ ⟨hy, _, _⟩ => hy
  exact locallyClosedConstantSection k hI U f
    (fun _ hx => hcl ⟨closure_mono hs hx.1, hx.2⟩)

private theorem scalarSection_apply {I : Set ℝ} (hI : IsLocallyClosed I) (U : Opens realLine)
    (hcl : closure I ∩ (U : Set ℝ) ⊆ I) (a : k) (x : locallyClosedConstantDomain I U) :
    locallyClosedConstantToFunction k hI U (scalarSection k hI U hcl a) x = a :=
  rfl

private def sectionValue {I : Set ℝ} (hI : IsLocallyClosed I) {U : Opens realLine}
    (x : locallyClosedConstantDomain I U) :
    (locallyClosedConstant k I hI).presheaf.obj (op U) →ₗ[k] k :=
  (FunLike.evalLinearMap k (LocallyConstant (locallyClosedConstantDomain I U) k) x).comp
    (locallyClosedConstantToFunction k hI U)

private theorem sectionValue_injective {I : Set ℝ} (hI : IsLocallyClosed I)
    (hc : I.OrdConnected) {U : Opens realLine} (hU : (U : Set ℝ).OrdConnected)
    (x : locallyClosedConstantDomain I U) : Function.Injective (sectionValue k hI x) := by
  let : PreconnectedSpace (locallyClosedConstantDomain I U) := preconnectedSpace_sectionDomain hc hU
  intro s t h
  apply locallyClosedConstantToFunction_injective k hI U
  apply LocallyConstant.ext
  intro y
  exact ((locallyClosedConstantToFunction k hI U s).apply_eq_of_preconnectedSpace y x).trans
    (h.trans ((locallyClosedConstantToFunction k hI U t).apply_eq_of_preconnectedSpace x y))

private theorem section_eq_zero_of_no_scalar {I : Set ℝ} (hI : IsLocallyClosed I)
    (hc : I.OrdConnected) {U : Opens realLine} (hU : (U : Set ℝ).OrdConnected)
    (h : ¬ (closure I ∩ (U : Set ℝ) ⊆ I ∧ ((U : Set ℝ) ∩ I).Nonempty))
    (s : (locallyClosedConstant k I hI).presheaf.obj (op U)) : s = 0 := by
  let : PreconnectedSpace (locallyClosedConstantDomain I U) := preconnectedSpace_sectionDomain hc hU
  let f := locallyClosedConstantToFunction k hI U s
  apply locallyClosedConstantToFunction_injective k hI U
  rw [map_zero]
  apply LocallyConstant.ext
  intro x
  change f x = 0
  by_contra hfx
  apply h
  have hs : locallyClosedConstantSupport k f = I ∩ (U : Set ℝ) := by
    ext y
    exact ⟨fun ⟨hy, hyU, _⟩ => ⟨hy, hyU⟩, fun ⟨hy, hyU⟩ =>
      ⟨hy, hyU, fun hy0 =>
        hfx ((f.apply_eq_of_preconnectedSpace x ⟨⟨y, hy⟩, hyU⟩).trans hy0)⟩⟩
  have hs' := locallyClosedConstantToFunction_supported k hI U s
  change closure (locallyClosedConstantSupport k f) ∩ (U : Set ℝ) ⊆ I at hs'
  rw [hs] at hs'
  exact ⟨fun _ hz => hs' ⟨U.isOpen.closure_inter hz, hz.2⟩,
    ⟨x.val.val, x.property, x.val.property⟩⟩

private abbrev intervalConstant (hp : StrictMono p) (J : FiniteInterval (2 * m + 1)) :=
  locallyClosedConstant k (X := realLine) (intervalSet p J) (isLocallyClosed_intervalSet hp J)

private theorem scalarCondition_iff_alive (hp : StrictMono p) (J : FiniteInterval (2 * m + 1))
    (U : BasicCat (breakpoints p)) :
    (closure (intervalSet p J) ∩ (U.1 : Set ℝ) ⊆ intervalSet p J ∧
      ((U.1 : Set ℝ) ∩ intervalSet p J).Nonempty) ↔ J.alive (tau p U) := by
  classical
  let v := tau p U
  let e := extensionBasicIso ℚ hp (interval (orient m) J) U
  have hr := e.toLinearEquiv.finrank_eq
  by_cases hv : J.alive v
  · refine ⟨fun _ => hv, fun _ => ?_⟩
    by_contra h
    have hz := finrank_sections_extension_interval_eq_zero ℚ hp J U.2.2.1 h
    have et := (LinearEquiv.ofTop (J.fiber (k := ℚ) v)
      (by simp [FiniteInterval.fiber, hv])).finrank_eq
    rw [hz] at hr
    change 0 = Module.finrank ℚ (J.fiber (k := ℚ) v) at hr
    rw [et, Module.finrank_self] at hr
    exact Nat.zero_ne_one hr
  · refine ⟨fun h => (hv ?_).elim, fun h => (hv h).elim⟩
    have ho := finrank_sections_extension_interval_eq_one ℚ hp J U.2.2.1 h.1 h.2
    have hsub : Subsingleton (J.fiber (k := ℚ) v) :=
      ⟨fun a b => Subtype.ext ((fiber_val_eq_zero hv a).trans (fiber_val_eq_zero hv b).symm)⟩
    rw [ho] at hr
    change 1 = Module.finrank ℚ (J.fiber (k := ℚ) v) at hr
    rw [Module.finrank_zero_of_subsingleton] at hr
    exact (Nat.one_ne_zero hr).elim

private theorem scalarCondition_star_iff_alive (hp : StrictMono p) (J : FiniteInterval (2 * m + 1))
    (v : Fin (2 * m + 1)) :
    (closure (intervalSet p J) ∩ (star p v : Set ℝ) ⊆ intervalSet p J ∧
      ((star p v : Set ℝ) ∩ intervalSet p J).Nonempty) ↔ J.alive v := by
  let U : BasicCat (breakpoints p) := ⟨star p v, isBasicOpen_star hp v⟩
  have ht : tau p U = v := tau_star hp v (isBasicOpen_star hp v)
  exact (scalarCondition_iff_alive hp J U).trans (by rw [ht])

private theorem constructible_intervalConstant (hp : StrictMono p)
    (J : FiniteInterval (2 * m + 1)) :
    IsConstructible (breakpoints p) (intervalConstant k hp J) := by
  let I := intervalSet p J
  let hI := isLocallyClosed_intervalSet hp J
  let hc := ordConnected_intervalSet hp J
  let G := intervalConstant k hp J
  let good (U : Opens realLine) :=
    closure I ∩ (U : Set ℝ) ⊆ I ∧ ((U : Set ℝ) ∩ I).Nonempty
  have hz (U : Opens realLine) (hU : (U : Set ℝ).OrdConnected) (h : ¬ good U) :
      IsZero (G.presheaf.obj (op U)) := by
    let : Subsingleton (G.presheaf.obj (op U)) :=
      ⟨fun a b => (section_eq_zero_of_no_scalar k hI hc hU h a).trans
        (section_eq_zero_of_no_scalar k hI hc hU h b).symm⟩
    exact ModuleCat.isZero_of_subsingleton _
  have heval (U : Opens realLine) (hU : (U : Set ℝ).OrdConnected) (h : good U)
      (x : locallyClosedConstantDomain I U) : Function.Bijective (sectionValue k hI x) :=
    ⟨sectionValue_injective k hI hc hU x,
      fun a => ⟨scalarSection k hI U h.1 a, scalarSection_apply k hI U h.1 a x⟩⟩
  refine isConstructible_iff.2 ⟨?_, ?_⟩
  · intro U V h hU hV hS
    have ht := tau_eq_of_le_of_inter_eq hp (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) h hS
    have hh : good U ↔ good V := calc
      good U ↔ J.alive (tau p ⟨U, hU⟩) := scalarCondition_iff_alive hp J ⟨U, hU⟩
      _ ↔ J.alive (tau p ⟨V, hV⟩) := by rw [ht]
      _ ↔ good V := (scalarCondition_iff_alive hp J ⟨V, hV⟩).symm
    by_cases hu : good U
    · obtain ⟨x, hxU, hxI⟩ := hu.2
      let xu : locallyClosedConstantDomain I U := ⟨⟨x, hxI⟩, hxU⟩
      let xv : locallyClosedConstantDomain I V := ⟨⟨x, hxI⟩, h hxU⟩
      let r := G.presheaf.map (homOfLE h).op
      have hr : (sectionValue k hI xu : _ → _) ∘ r = sectionValue k hI xv := funext
        fun s => locallyClosedConstantToFunction_map_apply k hI (homOfLE h) s xu
      apply (ConcreteCategory.isIso_iff_bijective _).2
      apply (Function.Bijective.of_comp_iff' (heval U hU.2.1 hu xu) r).1
      rw [hr]
      exact heval V hV.2.1 (hh.1 hu) xv
    · exact (hz V hV.2.1 (hu ∘ hh.2)).isIso (hz U hU.2.1 hu) _
  · intro U hU
    by_cases hu : good U
    · obtain ⟨x, hxU, hxI⟩ := hu.2
      let x' : locallyClosedConstantDomain I U := ⟨⟨x, hxI⟩, hxU⟩
      exact (LinearEquiv.ofBijective (sectionValue k hI x')
        (heval U hU.2.1 hu x')).symm.finiteDimensional
    · have := ModuleCat.isZero_iff_subsingleton.1 (hz U hU.2.1 hu)
      infer_instance

private def intervalConstantGenerator (hp : StrictMono p) (J : FiniteInterval (2 * m + 1))
    (v : Fin (2 * m + 1)) :
    (intervalConstant k hp J).presheaf.obj (op (star p v)) := by
  classical
  exact if hv : J.alive v then
    scalarSection k (isLocallyClosed_intervalSet hp J) (star p v)
      ((scalarCondition_star_iff_alive hp J v).2 hv).1 1
    else 0

private def intervalConstantDiagramIso (hp : StrictMono p) (J : FiniteInterval (2 * m + 1)) :
    interval (k := k) (orient m) J ≅ (TopologicalSheaf.asSource (sections k p)).obj (intervalConstant k hp J) := by
  classical
  let I := intervalSet p J
  let hI := isLocallyClosed_intervalSet hp J
  let G := intervalConstant k hp J
  let g := intervalConstantGenerator k hp J
  have hn (v : Fin (2 * m + 1)) (hv : J.alive v) :
      ∀ x : locallyClosedConstantDomain I (star p v),
        locallyClosedConstantToFunction k hI (star p v) (g v) x = 1 := by
    intro x
    change locallyClosedConstantToFunction k hI (star p v)
      (intervalConstantGenerator k hp J v) x = 1
    rw [intervalConstantGenerator, dite_eq_left hv]
    rfl
  have hz (v : Fin (2 * m + 1)) (hv : ¬ J.alive v) : g v = 0 := by
    simp [g, intervalConstantGenerator, hv]
  refine intervalIso _ J g (fun v s => ?_) (fun v hv => ?_) hz (fun {v w} h hv hw => ?_)
  · change G.presheaf.obj (op (star p v)) at s
    by_cases hv : J.alive v
    · obtain ⟨x, hx, hxI⟩ := ((scalarCondition_star_iff_alive hp J v).2 hv).2
      let x' : locallyClosedConstantDomain I (star p v) := ⟨⟨x, hxI⟩, hx⟩
      let E := sectionValue k hI x'
      refine ⟨E s, sectionValue_injective k hI
        (ordConnected_intervalSet hp J) (isBasicOpen_star hp v).2.1 x' ?_⟩
      change E s = E (E s • g v)
      rw [E.map_smul, show E (g v) = 1 from hn v hv x', smul_eq_mul, mul_one]
    · refine ⟨0, ?_⟩
      change s = (0 : k) • g v
      rw [zero_smul]
      exact section_eq_zero_of_no_scalar k hI (ordConnected_intervalSet hp J)
        (isBasicOpen_star hp v).2.1 (hv ∘ (scalarCondition_star_iff_alive hp J v).1) s
  · obtain ⟨x, hx, hxI⟩ := ((scalarCondition_star_iff_alive hp J v).2 hv).2
    intro h
    change g v = (0 : G.presheaf.obj (op (star p v))) at h
    let E := sectionValue k hI (U := star p v) ⟨⟨x, hxI⟩, hx⟩
    have h' : E (g v) = 1 := hn v hv ⟨⟨x, hxI⟩, hx⟩
    rw [h, E.map_zero] at h'
    exact zero_ne_one h'
  · change (((TopologicalSheaf.asSource (sections k p)).obj G).map (gen h)) (g v) = g w
    have hmap := sections_map_gen k p G.toMathlib h
    refine (congrArg (fun f => f.hom (g v)) hmap).trans ?_
    let i : star p w ⟶ star p v := homOfLE (star_le_star_of_arrow p h)
    change G.presheaf.map i.op (g v) = g w
    apply locallyClosedConstantToFunction_injective k hI (star p w)
    apply LocallyConstant.ext
    intro x
    exact (locallyClosedConstantToFunction_map_apply k hI i (g v) x).trans
      ((hn v hv _).trans (hn w hw x).symm)

private def intervalConstantComparison (hp : StrictMono p) (J : FiniteInterval (2 * m + 1)) :
    (TopologicalSheaf.asTarget (extension k hp)).obj (interval (orient m) J) ≅ intervalConstant k hp J := by
  let e := equivalence k hp
  let A : Constructible k p := ⟨(TopologicalSheaf.asTarget (extension k hp)).obj (interval (orient m) J),
    isConstructible_extension k hp (fun _ => inferInstance)⟩
  let B : Constructible k p := ⟨intervalConstant k hp J, constructible_intervalConstant k hp J⟩
  let d : (TopologicalSheaf.asSource (sections k p)).obj A.obj ≅ (TopologicalSheaf.asSource (sections k p)).obj B.obj :=
    (extensionSectionsIso k hp).app (interval (orient m) J) ≪≫ intervalConstantDiagramIso k hp J
  let d' : e.functor.obj A ≅ e.functor.obj B :=
    (ObjectProperty.fullyFaithfulι _).preimageIso d
  exact (ObjectProperty.ι _).mapIso (e.functor.preimageIso d')

/-- Extending a strata interval diagram gives the locally closed constant sheaf on its interval
set. The comparison uses the scalar `1` in each nonzero fibre. -/
def extensionIntervalIsoLocallyClosedConstant (hp : StrictMono p) (J : FiniteInterval (2 * m + 1)) :
    (TopologicalSheaf.asTarget (extension k hp)).obj (interval (orient m) J) ≅
      locallyClosedConstant k (intervalSet p J) (isLocallyClosed_intervalSet hp J) :=
  intervalConstantComparison k hp J

private theorem map_intervalConstantComparison_hom
    (hp : StrictMono p) (J : FiniteInterval (2 * m + 1)) :
    (TopologicalSheaf.asSource (sections k p)).map (extensionIntervalIsoLocallyClosedConstant k hp J).hom =
      ((extensionSectionsIso k hp).app (interval (orient m) J) ≪≫
        intervalConstantDiagramIso k hp J).hom := by
  let e := equivalence k hp
  let A : Constructible k p := ⟨(TopologicalSheaf.asTarget (extension k hp)).obj (interval (orient m) J),
    isConstructible_extension k hp (fun _ => inferInstance)⟩
  let B : Constructible k p := ⟨intervalConstant k hp J, constructible_intervalConstant k hp J⟩
  let d : (TopologicalSheaf.asSource (sections k p)).obj A.obj ≅ (TopologicalSheaf.asSource (sections k p)).obj B.obj :=
    (extensionSectionsIso k hp).app (interval (orient m) J) ≪≫ intervalConstantDiagramIso k hp J
  let ι := ObjectProperty.ι (fun M : Diagram k (orient m) => ∀ v, FiniteDimensional k (M.obj v))
  let fι := ObjectProperty.fullyFaithfulι
    (fun M : Diagram k (orient m) => ∀ v, FiniteDimensional k (M.obj v))
  let d' : e.functor.obj A ≅ e.functor.obj B := fι.preimageIso d
  change ι.map (e.functor.map (e.functor.preimage d'.hom)) = d.hom
  rw [e.functor.map_preimage]
  exact fι.map_preimage (X := e.functor.obj A) (Y := e.functor.obj B) d.hom

/-- On a star, the comparison sends a fibre element to the function with that scalar value. -/
theorem extensionIntervalIsoLocallyClosedConstant_hom_app_star_apply
    (hp : StrictMono p) (J : FiniteInterval (2 * m + 1)) (v : Fin (2 * m + 1))
    (s : ((TopologicalSheaf.asTarget (extension k hp)).obj (interval (orient m) J)).presheaf.obj (op (star p v)))
    (x : locallyClosedConstantDomain (intervalSet p J) (star p v)) :
    locallyClosedConstantToFunction k (isLocallyClosed_intervalSet hp J) (star p v)
      ((extensionIntervalIsoLocallyClosedConstant k hp J).hom.hom.app (op (star p v)) s) x =
      ((extensionStarIso k hp (interval (orient m) J) v).hom s : J.fiber (k := k) v).val := by
  classical
  let hI := isLocallyClosed_intervalSet hp J
  let a : J.fiber (k := k) v := (extensionStarIso k hp (interval (orient m) J) v).hom s
  have hm := NatTrans.congr_app (map_intervalConstantComparison_hom k hp J) (vtx (orient m) v)
  have hs := ConcreteCategory.congr_hom hm s
  change ((extensionIntervalIsoLocallyClosedConstant k hp J).hom.hom.app (op (star p v))) s =
    (a : k) • intervalConstantGenerator k hp J v at hs
  rw [hs]
  change sectionValue k hI x ((a : k) • intervalConstantGenerator k hp J v) = a.val
  rw [map_smul]
  by_cases hv : J.alive v
  · unfold intervalConstantGenerator
    rw [dite_eq_left hv]
    change (a : k) • (1 : k) = a.val
    exact mul_one a.val
  · rw [fiber_val_eq_zero hv a, zero_smul]

end TDA.Sheaf.RealConstructible
