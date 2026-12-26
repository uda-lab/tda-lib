import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TDA.Sheaf.IntervalFibration

/-!
# Derived units of compact convex coordinate projections

Let `E` be a Hausdorff topological space with `AddCommMonoid E` and `Module ℝ E`.
The first projection from a compact convex subset of `E × ℝ` onto its image
is an interval fibration with nonempty fibres. Successive coordinate projections
give an invertible derived unit for the projection that forgets finitely many real coordinates.
-/

noncomputable section

open CategoryTheory Set Topology

namespace TDA.Sheaf.CompactConvexProjection

variable {E : Type} [TopologicalSpace E]

/-- The first projection of a subset of a product, with codomain its image. -/
def project {F : Type} [TopologicalSpace F] (C : Set (E × F)) :
    TopCat.of C ⟶ TopCat.of (Prod.fst '' C) :=
  TopCat.ofHom ⟨fun z => ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩, by fun_prop⟩

/-- Projection onto the image keeps the first coordinate. -/
@[simp]
theorem project_val {F : Type} [TopologicalSpace F] (C : Set (E × F)) (x : C) :
    (project C x).val = x.val.1 := rfl

private def fibre (C : Set (E × ℝ)) (y : E) : Set ℝ := (fun t => (y, t)) ⁻¹' C

private theorem fibre_interval [T2Space E] [AddCommMonoid E] [Module ℝ E]
    {C : Set (E × ℝ)} (hc : IsCompact C) (hv : Convex ℝ C) (y : Prod.fst '' C) :
    fibre C y = Icc (sInf (fibre C y)) (sSup (fibre C y)) := by
  have hne : (fibre C y).Nonempty := by
    obtain ⟨⟨_, t⟩, ht, rfl⟩ := y.2
    exact ⟨t, ht⟩
  have hcompact : IsCompact (fibre C y) := by
    have he : (fun t : ℝ => (y.val, t)) '' fibre C y =
        C ∩ Prod.fst ⁻¹' {y.val} := by
      ext ⟨x, t⟩
      simp only [fibre, mem_image, mem_preimage, mem_inter_iff, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨s, hs, rfl, rfl⟩
        exact ⟨hs, rfl⟩
      · rintro ⟨ht, rfl⟩
        exact ⟨t, ht, rfl, rfl⟩
    have hs := (hc.inter_right ((isClosed_singleton (x := y.val)).preimage continuous_fst)).image
      continuous_snd
    rw [← he, image_image] at hs
    simpa using hs
  have hconvex : Convex ℝ (fibre C y) := by
    intro x hx z hz a b ha hb hab
    have h := hv hx hz ha hb hab
    change (a • y.val + b • y.val, a • x + b • z) ∈ C at h
    rw [← add_smul, hab, one_smul] at h
    exact h
  exact eq_Icc_of_connected_compact ⟨hne, hconvex.isPreconnected⟩ hcompact

/-- Let `E` be Hausdorff with `AddCommMonoid E` and `Module ℝ E`. The projection of a compact
convex subset of `E × ℝ` onto its first-coordinate image is an interval fibration. The second
coordinate identifies each fibre with the closed interval between its extrema. -/
def intervalFibration [T2Space E] [AddCommMonoid E] [Module ℝ E]
    {C : Set (E × ℝ)} (hc : IsCompact C) (hv : Convex ℝ C) :
    IntervalFibration (project C) where
  t := ⟨fun z => z.1.2, by fun_prop⟩
  isInducing := by
    apply Topology.IsInducing.of_comp
      (f := fun z : C => (project C z, z.1.2))
      (g := fun z : (Prod.fst '' C : Set E) × ℝ => (z.1.val, z.2))
    · exact (project C).hom.continuous.prodMk (continuous_snd.comp continuous_subtype_val)
    · fun_prop
    · exact Topology.IsInducing.subtypeVal
  isClosedMap := by
    let : CompactSpace C := isCompact_iff_compactSpace.mp hc
    exact (project C).hom.continuous.isClosedMap
  lo y := sInf (fibre C y)
  hi y := sSup (fibre C y)
  e y := TopCat.ofHom ⟨fun t => ⟨(y.val, t.val), by
    change t.val ∈ fibre C y
    exact (Set.ext_iff.mp (fibre_interval hc hv y) t.val).2 t.property⟩, by fun_prop⟩
  isFibreParam y := by
    refine ⟨TopCat.ext (fun _ => Subtype.ext rfl), fun _ => rfl, ?_⟩
    intro z hz
    have hx : z.1.1 = y.val := congrArg Subtype.val hz
    have ht : z.1.2 ∈ fibre C y := by
      rw [← hx]
      exact z.2
    rw [fibre_interval hc hv y] at ht
    exact ⟨⟨z.1.2, ht⟩, Subtype.ext (Prod.ext hx.symm rfl)⟩

/-- The interval over a base point consists of the real coordinates paired with that point in
the original set. -/
theorem mem_fibreInterval_iff [T2Space E] [AddCommMonoid E] [Module ℝ E]
    {C : Set (E × ℝ)} (hc : IsCompact C) (hv : Convex ℝ C) (y : Prod.fst '' C) (t : ℝ) :
    t ∈ Icc ((intervalFibration hc hv).lo y) ((intervalFibration hc hv).hi y) ↔ (y.val, t) ∈ C :=
  (Set.ext_iff.mp (fibre_interval hc hv y) t).symm

/-- Every fibre of the projection onto its image is nonempty. -/
theorem intervalFibration_lo_le_hi [T2Space E] [AddCommMonoid E] [Module ℝ E]
    {C : Set (E × ℝ)} (hc : IsCompact C) (hv : Convex ℝ C) (y : Prod.fst '' C) :
    (intervalFibration hc hv).lo y ≤ (intervalFibration hc hv).hi y := by
  apply nonempty_Icc.mp
  change (Icc (sInf (fibre C y)) (sSup (fibre C y))).Nonempty
  rw [← fibre_interval hc hv y]
  obtain ⟨⟨_, t⟩, ht, rfl⟩ := y.2
  exact ⟨t, ht⟩

private theorem project_surjective {F : Type} [TopologicalSpace F] (C : Set (E × F)) :
    Function.Surjective (project C) := by
  rintro ⟨_, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

variable (k : Type) [Ring k]

private theorem isIso_unit_comp {X Y Z : TopCat.{0}}
    [HasDerivedCategory (TopologicalSheaf (ModuleCat k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat k) Y)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat k) Z)]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso (derivedUnit k f)] [IsIso (derivedUnit k g)] :
    IsIso (derivedUnit k (f ≫ g)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro A
  rw [derivedUnit_comp_app']
  infer_instance

/-- For Hausdorff `E` with `AddCommMonoid E` and `Module ℝ E`, the projection of a compact
convex subset of `E × ℝ` onto its first-coordinate image has invertible derived unit. -/
theorem isIso_derivedUnit_project [T2Space E] [AddCommMonoid E] [Module ℝ E]
    {C : Set (E × ℝ)} (hc : IsCompact C) (hv : Convex ℝ C)
    [HasDerivedCategory (TopologicalSheaf (ModuleCat k) (TopCat.of C))]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat k) (TopCat.of (Prod.fst '' C)))]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat k) pt)]
    [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (TopCat.of (Icc a b)))] :
    IsIso (derivedUnit k (project C)) :=
  (intervalFibration hc hv).isIso_derivedUnit k (intervalFibration_lo_le_hi hc hv)

private def splitOption [AddCommMonoid E] [Module ℝ E] (V : Type) :
    (E × (Option V → ℝ)) ≃L[ℝ] (E × (V → ℝ)) × ℝ :=
  let ev : (Option V → ℝ) ≃L[ℝ] ℝ × (V → ℝ) :=
    { toLinearEquiv := LinearEquiv.piOptionEquivProd ℝ
      continuous_toFun := (continuous_apply none).prodMk
        (continuous_pi fun v => continuous_apply (some v))
      continuous_invFun := continuous_pi fun v => by
        cases v
        · exact continuous_fst
        · change Continuous (fun p : ℝ × (V → ℝ) => p.2 _)
          fun_prop }
  ((ContinuousLinearEquiv.refl ℝ E).prodCongr
    (ev.trans (ContinuousLinearEquiv.prodComm ℝ ℝ (V → ℝ)))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ E (V → ℝ) ℝ).symm

private theorem isIso_unit_project_of_factors
    {V : Type} [TopologicalSpace V] {C : Set (E × V)}
    {X : TopCat.{0}} {S : Set E} (e : X ≅ TopCat.of C) (f : X ⟶ TopCat.of S)
    (hS : Prod.fst '' C = S)
    [HasDerivedCategory (TopologicalSheaf (ModuleCat k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat k) (TopCat.of C))]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat k) (TopCat.of S))]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat k) (TopCat.of (Prod.fst '' C)))]
    [IsIso (derivedUnit k (project C))]
    (hf : ∀ x, (f x).val = (e.hom x).val.1) :
    IsIso (derivedUnit k f) := by
  let i : TopCat.of (Prod.fst '' C) ≅ TopCat.of S :=
    TopCat.isoOfHomeo (Homeomorph.setCongr hS)
  have h : f = e.hom ≫ project C ≫ i.hom :=
    TopCat.ext fun x => Subtype.ext (hf x)
  letI := isIso_derivedUnit k i.hom
  letI := isIso_derivedUnit k e.hom
  rw [h]
  have := isIso_unit_comp k (project C) i.hom
  exact isIso_unit_comp k e.hom (project C ≫ i.hom)

variable [T2Space E] [AddCommMonoid E] [Module ℝ E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat k) pt)]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (TopCat.of (Icc a b)))]

/-- For Hausdorff `E` with `AddCommMonoid E` and `Module ℝ E` and a finite index type `V`,
the projection of a compact convex subset of `E × (V → ℝ)` onto its first-coordinate image
has invertible derived unit. -/
theorem isIso_derivedUnit_project_pi {V : Type} [Finite V] {C : Set (E × (V → ℝ))}
    (hc : IsCompact C) (hv : Convex ℝ C)
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat k) (TopCat.of C))]
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat k) (TopCat.of (Prod.fst '' C)))] :
    IsIso (derivedUnit k (project C)) := by
  let P (V : Type) := ∀ (C : Set (E × (V → ℝ))), IsCompact C → Convex ℝ C →
    ∀ [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat k) (TopCat.of C))]
      [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat k) (TopCat.of (Prod.fst '' C)))],
      IsIso (derivedUnit k (project C))
  suffices h : P V from h C hc hv
  apply Finite.induction_empty_option (P := P) _ _ _ V
  · intro U W e ih C hc hv _ _
    let a := (ContinuousLinearEquiv.refl ℝ E).prodCongr
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : U => ℝ) e.symm)
    let D := a '' C
    let instD : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat k) (TopCat.of D)) := .standard _
    let instS : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat k) (TopCat.of (Prod.fst '' D))) :=
      .standard _
    have := @ih D (hc.image a.continuous) (hv.linear_image a.toLinearMap) instD instS
    let i : TopCat.of C ≅ TopCat.of D := TopCat.isoOfHomeo (a.toHomeomorph.image C)
    apply isIso_unit_project_of_factors k (C := D) i (project C)
    · rw [image_image]
      rfl
    · intro x
      rfl
  · intro C hc _ _ _
    let : CompactSpace C := isCompact_iff_compactSpace.mp hc
    have h : IsHomeomorph (project C) := by
      apply isHomeomorph_iff_continuous_bijective.mpr
      refine ⟨(project C).hom.continuous, ?_, project_surjective C⟩
      intro a b hab
      exact Subtype.ext (Prod.ext (congrArg Subtype.val hab) (Subsingleton.elim _ _))
    have : IsIso (project C) := by
      change IsIso (TopCat.isoOfHomeo h.homeomorph).hom
      infer_instance
    exact isIso_derivedUnit k (project C)
  · intro U _ ih C hc hv _ _
    let a : (E × (Option U → ℝ)) ≃L[ℝ] (E × (U → ℝ)) × ℝ := splitOption U
    let D := a '' C
    let B := Prod.fst '' D
    let S := Prod.fst '' B
    let instD : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat k) (TopCat.of D)) := .standard _
    let instB : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat k) (TopCat.of B)) := .standard _
    let instS : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat k) (TopCat.of S)) := .standard _
    have hd : IsCompact D := hc.image a.continuous
    have hD : Convex ℝ D := hv.linear_image a.toLinearMap
    have := isIso_derivedUnit_project k hd hD
    have := @ih B (hd.image continuous_fst) (hD.linear_image (LinearMap.fst _ _ _)) instB instS
    have hS : S = Prod.fst '' C := by
      change Prod.fst '' (Prod.fst '' (a '' C)) = Prod.fst '' C
      rw [image_image, image_image]
      rfl
    let j : TopCat.of S ≅ TopCat.of (Prod.fst '' C) :=
      TopCat.isoOfHomeo (Homeomorph.setCongr hS)
    let i : TopCat.of C ≅ TopCat.of D := TopCat.isoOfHomeo (a.toHomeomorph.image C)
    have h : project C = i.hom ≫ project D ≫ project B ≫ j.hom :=
      TopCat.ext fun _ => Subtype.ext rfl
    letI := isIso_derivedUnit k j.hom
    letI := isIso_derivedUnit k i.hom
    rw [h]
    have := isIso_unit_comp k (project B) j.hom
    have := isIso_unit_comp k (project D) (project B ≫ j.hom)
    exact isIso_unit_comp k i.hom (project D ≫ project B ≫ j.hom)

end TDA.Sheaf.CompactConvexProjection
