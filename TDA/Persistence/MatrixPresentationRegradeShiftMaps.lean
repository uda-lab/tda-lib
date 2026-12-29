import TDA.Persistence.MatrixPresentation
import TDA.Persistence.RealInterleavingDistance
import Mathlib.Tactic.Linarith

set_option autoImplicit false

universe u v

namespace TDA.Persistence

open CategoryTheory CategoryTheory.Limits
open RealShift
open scoped NNReal ENNReal

variable {k : Type u} [Field k] {P : Type v} [Preorder P] {g r : ℕ}

/-- A graded family indexed by generator or relation occurrences. -/
def gradedFamily (ι : Type) (birth : ι → ℝ) :
    GradedFree.GradedGenerators.{0,0} ℝ where
  Carrier := ι
  grade := birth

/-- The identity-on-occurrences map into an `ε`-shift when target births are no later. -/
noncomputable def gradedFamilyShiftMap {k : Type u} [Field k] {ι : Type}
    (birth₁ birth₂ : ι → ℝ) (ε : ℝ≥0)
    (hbirth : ∀ i, birth₂ i ≤ birth₁ i + (ε : ℝ)) :
    GradedFree.module (R := k) (gradedFamily ι birth₁) ⟶
      (RealShift.shift (R := k) ε).obj
        (GradedFree.module (R := k) (gradedFamily ι birth₂)) where
  app t := ModuleCat.ofHom (Submodule.inclusion (by
    intro x hx i hi
    have h₁ : birth₁ i ≤ t := hx hi
    exact (hbirth i).trans (add_le_add_left h₁ (ε : ℝ))))
  naturality _ _ _ := by apply ModuleCat.hom_ext; rfl

/-- An absolute labelwise height bound implies the corresponding directed shift bound. -/
@[deprecated abs_sub_le_iff (since := "2026-12-23")]
theorem height₂_le_height₁_add {α : Type} (h₁ h₂ : α → ℝ)
    (ε : ℝ≥0) (h : ∀ i, |h₁ i - h₂ i| ≤ (ε : ℝ)) (i : α) :
    h₂ i ≤ h₁ i + (ε : ℝ) := by
  have habs := (abs_le.mp (h i)).1
  linarith

/-- The generator shift map induced by two height regradings of one matrix. -/
noncomputable def matrixGeneratorShiftMap (X : MatrixPresentation k P g r)
    (h₁ h₂ : P →o ℝ) (ε : ℝ≥0)
    (hg : ∀ j, |h₁ (X.generatorGrade j) - h₂ (X.generatorGrade j)| ≤ (ε : ℝ)) :
    GradedFree.module (R := k)
        (X.regrade h₁ h₁.monotone).toPresentation.generators ⟶
      (shift ε).obj
        (GradedFree.module (R := k)
          (X.regrade h₂ h₂.monotone).toPresentation.generators) := by
  change GradedFree.module (R := k)
      (gradedFamily (Fin g) (fun j => h₁ (X.generatorGrade j))) ⟶
    (shift ε).obj (GradedFree.module (R := k)
      (gradedFamily (Fin g) (fun j => h₂ (X.generatorGrade j))))
  exact gradedFamilyShiftMap _ _ ε fun j => by
    have := (abs_sub_le_iff.mp (hg j)).2
    linarith

/-- The relation shift map induced by two height regradings of one matrix. -/
noncomputable def matrixRelationShiftMap (X : MatrixPresentation k P g r)
    (h₁ h₂ : P →o ℝ) (ε : ℝ≥0)
    (hr : ∀ i, |h₁ (X.relationGrade i) - h₂ (X.relationGrade i)| ≤ (ε : ℝ)) :
    GradedFree.module (R := k)
        (X.regrade h₁ h₁.monotone).toPresentation.relations ⟶
      (shift ε).obj
        (GradedFree.module (R := k)
          (X.regrade h₂ h₂.monotone).toPresentation.relations) := by
  change GradedFree.module (R := k)
      (gradedFamily (Fin r) (fun i => h₁ (X.relationGrade i))) ⟶
    (shift ε).obj (GradedFree.module (R := k)
      (gradedFamily (Fin r) (fun i => h₂ (X.relationGrade i))))
  exact gradedFamilyShiftMap _ _ ε fun j => by
    have := (abs_sub_le_iff.mp (hr j)).2
    linarith

/-- The generator and relation shift maps commute with the same coefficient rows. -/
theorem matrixRelationShiftSquare (X : MatrixPresentation k P g r)
    (h₁ h₂ : P →o ℝ) (ε : ℝ≥0)
    (hg : ∀ j, |h₁ (X.generatorGrade j) - h₂ (X.generatorGrade j)| ≤ (ε : ℝ))
    (hr : ∀ i, |h₁ (X.relationGrade i) - h₂ (X.relationGrade i)| ≤ (ε : ℝ)) :
    (X.regrade h₁ h₁.monotone).toPresentation.relationMap ≫
        matrixGeneratorShiftMap X h₁ h₂ ε hg =
      matrixRelationShiftMap X h₁ h₂ ε hr ≫
        (shift ε).map (X.regrade h₂ h₂.monotone).toPresentation.relationMap := by
  classical
  let A := X.regrade h₁ h₁.monotone
  let B := X.regrade h₂ h₂.monotone
  let T := (shift ε).obj (GradedFree.module (R := k) B.generators)
  let left := A.toPresentation.relationMap ≫ matrixGeneratorShiftMap X h₁ h₂ ε hg
  let right := matrixRelationShiftMap X h₁ h₂ ε hr ≫
    (shift ε).map B.toPresentation.relationMap
  let s : ∀ i : Fin r, T.obj (A.relationGrade i) := fun i =>
    left.app (A.relationGrade i) (GradedFree.birth A.relations i)
  have hleft : left = GradedFree.lift (R := k) A.relations T s := by
    apply GradedFree.lift_unique (R := k) A.relations T s
    intro i
    rfl
  have hright : right = GradedFree.lift (R := k) A.relations T s := by
    apply GradedFree.lift_unique (R := k) A.relations T s
    intro i
    let q := A.relationGrade i
    have hε : h₂ (X.relationGrade i) ≤ h₁ (X.relationGrade i) + (ε : ℝ) := by
      have := (abs_sub_le_iff.mp (hr i)).2
      linarith
    have hB : B.relationGrade i ≤ q + (ε : ℝ) := hε
    have hshiftBirth :
        (matrixRelationShiftMap X h₁ h₂ ε hr).app q
          (GradedFree.birth A.relations i) =
        GradedFree.generator (R := k) B.relations i hB := by
      apply Subtype.ext
      rfl
    have hrowA : A.toPresentation.relationMap.app q
        (GradedFree.birth A.relations i) = A.relationVector i := by
      exact GradedFree.Presentation.ofRelations_at_birth (R := k)
        A.generators A.relations (MatrixPresentation.relationVector A) i
    have hrowB : B.toPresentation.relationMap.app (B.relationGrade i)
        (GradedFree.birth B.relations i) = B.relationVector i := by
      exact GradedFree.Presentation.ofRelations_at_birth (R := k)
        B.generators B.relations (MatrixPresentation.relationVector B) i
    have hnat := B.toPresentation.relationMap.naturality (homOfLE hB)
    have hnat' := congrArg
      (fun m : (GradedFree.module (R := k) B.relations).obj (B.relationGrade i) ⟶
          (GradedFree.module (R := k) B.generators).obj (q + (ε : ℝ)) =>
        m (GradedFree.birth B.relations i)) hnat
    change B.toPresentation.relationMap.app (q + (ε : ℝ))
        ((GradedFree.module (R := k) B.relations).map (homOfLE hB)
          (GradedFree.birth B.relations i)) =
      (GradedFree.module (R := k) B.generators).map (homOfLE hB)
        (B.toPresentation.relationMap.app (B.relationGrade i)
          (GradedFree.birth B.relations i)) at hnat'
    have hsource :
        (GradedFree.module (R := k) B.relations).map (homOfLE hB)
            (GradedFree.birth B.relations i) =
          GradedFree.generator (R := k) B.relations i hB := by
      change structureMapLinear (GradedFree.module (R := k) B.relations)
        hB (GradedFree.birth B.relations i) = _
      exact (GradedFree.generator_eq_structureMap (R := k) B.relations i hB).symm
    rw [hsource, hrowB] at hnat'
    have hrightBirth : right.app q (GradedFree.birth A.relations i) =
        structureMapLinear (GradedFree.module (R := k) B.generators) hB
          (B.relationVector i) := by
      change B.toPresentation.relationMap.app (q + (ε : ℝ))
        ((matrixRelationShiftMap X h₁ h₂ ε hr).app q
          (GradedFree.birth A.relations i)) = _
      rw [hshiftBirth]
      exact hnat'
    have hleftBirth : left.app q (GradedFree.birth A.relations i) =
        structureMapLinear (GradedFree.module (R := k) B.generators) hB
          (B.relationVector i) := by
      change (matrixGeneratorShiftMap X h₁ h₂ ε hg).app q
        (A.toPresentation.relationMap.app q (GradedFree.birth A.relations i)) = _
      rw [hrowA]
      apply Subtype.ext
      apply Finsupp.ext
      intro j
      change (Finsupp.equivFunOnFinite.symm (A.coefficients i)) j =
        (Finsupp.equivFunOnFinite.symm (B.coefficients i)) j
      rw [show A.coefficients i = B.coefficients i by rfl]
    change right.app q (GradedFree.birth A.relations i) =
      left.app q (GradedFree.birth A.relations i)
    exact hrightBirth.trans hleftBirth.symm
  exact hleft.trans hright.symm

/-- The two generator shift maps compose to the `2ε` transition. -/
theorem matrixGeneratorShiftInterleaving (X : MatrixPresentation k P g r)
    (h₁ h₂ : P →o ℝ) (ε : ℝ≥0)
    (hg₁ : ∀ j, |h₁ (X.generatorGrade j) - h₂ (X.generatorGrade j)| ≤ (ε : ℝ))
    (hg₂ : ∀ j, |h₂ (X.generatorGrade j) - h₁ (X.generatorGrade j)| ≤ (ε : ℝ)) :
    matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
      (shift ε).map (matrixGeneratorShiftMap X h₂ h₁ ε hg₂) ≫
      (RealShift.compIso ε ε
        (GradedFree.module (R := k)
          (X.regrade h₁ h₁.monotone).toPresentation.generators)).hom =
    RealShift.transition (ε + ε)
      (GradedFree.module (R := k)
        (X.regrade h₁ h₁.monotone).toPresentation.generators) := by
  apply NatTrans.ext
  funext t
  simp only [NatTrans.comp_app, RealShift.shift_map_app,
    RealShift.compIso_hom_app, RealShift.transition_app]
  apply ModuleCat.hom_ext
  rfl

/-- Under the absolute difference bound on each generator height, the forward shift map
followed by the shifted reverse map and the composition isomorphism is the
`2ε` generator transition. -/
theorem matrixGeneratorShiftInterleaving_of_abs_sub_le
    (X : MatrixPresentation k P g r) (h₁ h₂ : P →o ℝ) (ε : ℝ≥0)
    (hg₁ : ∀ j : Fin g,
      |h₁ (X.generatorGrade j) - h₂ (X.generatorGrade j)| ≤ (ε : ℝ)) :
    matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
      (shift ε).map (matrixGeneratorShiftMap X h₂ h₁ ε
        (fun j => (abs_sub_comm _ _).trans_le (hg₁ j))) ≫
      (RealShift.compIso ε ε
        (GradedFree.module (R := k)
          (X.regrade h₁ h₁.monotone).toPresentation.generators)).hom =
    RealShift.transition (ε + ε)
      (GradedFree.module (R := k)
        (X.regrade h₁ h₁.monotone).toPresentation.generators) := by
  exact matrixGeneratorShiftInterleaving X h₁ h₂ ε hg₁
    (fun j => (abs_sub_comm _ _).trans_le (hg₁ j))

end TDA.Persistence
