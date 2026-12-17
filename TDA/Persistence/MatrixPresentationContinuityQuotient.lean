import TDA.Persistence.MatrixPresentationRegradeShiftMaps
import TDA.Persistence.RealInterleavingDistance

set_option autoImplicit false

universe u v

namespace TDA.Persistence

open CategoryTheory CategoryTheory.Limits
open RealShift
open scoped NNReal ENNReal

variable {k : Type u} [Field k] {P : Type v} [Preorder P] {g r : ℕ}

private noncomputable def matrixRegradeQuotientMap (X : MatrixPresentation k P g r)
    (h₁ h₂ : P →o ℝ) (ε : ℝ≥0)
    (hg : ∀ j, |h₁ (X.generatorGrade j) - h₂ (X.generatorGrade j)| ≤ (ε : ℝ))
    (hr : ∀ i, |h₁ (X.relationGrade i) - h₂ (X.relationGrade i)| ≤ (ε : ℝ)) :
    (X.regrade h₁ h₁.monotone).toPresentation.presented ⟶
      (shift ε).obj (X.regrade h₂ h₂.monotone).toPresentation.presented := by
  let A := X.regrade h₁ h₁.monotone
  let B := X.regrade h₂ h₂.monotone
  let f : GradedFree.module (R := k) A.toPresentation.generators ⟶
      (shift ε).obj (GradedFree.module (R := k) B.toPresentation.generators) := by
    simpa only [MatrixPresentation.toPresentation_generators] using
      matrixGeneratorShiftMap X h₁ h₂ ε hg
  let g : GradedFree.module (R := k) A.toPresentation.relations ⟶
      (shift ε).obj (GradedFree.module (R := k) B.toPresentation.relations) := by
    simpa only [MatrixPresentation.toPresentation_relations] using
      matrixRelationShiftMap X h₁ h₂ ε hr
  have hsquare : A.toPresentation.relationMap ≫ f =
      g ≫ (shift ε).map B.toPresentation.relationMap := by
    exact matrixRelationShiftSquare X h₁ h₂ ε hg hr
  have hvanish : A.toPresentation.relationMap ≫ f ≫
      (shift ε).map B.toPresentation.cover = 0 := by
    calc
      _ = (A.toPresentation.relationMap ≫ f) ≫
          (shift ε).map B.toPresentation.cover := rfl
      _ = (g ≫ (shift ε).map B.toPresentation.relationMap) ≫
          (shift ε).map B.toPresentation.cover := by
            exact congrArg (fun q => q ≫ (shift ε).map B.toPresentation.cover) hsquare
      _ = g ≫ ((shift ε).map B.toPresentation.relationMap ≫
          (shift ε).map B.toPresentation.cover) := Category.assoc _ _ _
      _ = g ≫ (shift ε).map
          (B.toPresentation.relationMap ≫ B.toPresentation.cover) := by
            rw [← Functor.map_comp]
      _ = 0 := by
        rw [B.toPresentation.relations_vanish]
        have hz : (shift ε).map
            (0 : GradedFree.module (R := k) B.toPresentation.relations ⟶
              B.toPresentation.presented) = 0 := by
          apply NatTrans.ext
          funext t
          rfl
        calc
          _ = g ≫ (shift ε).map (0 :
              GradedFree.module (R := k) B.toPresentation.relations ⟶
                B.toPresentation.presented) := rfl
          _ = g ≫ 0 := congrArg (fun q => g ≫ q) hz
          _ = 0 := by rw [comp_zero]
  exact A.toPresentation.desc (f ≫ (shift ε).map B.toPresentation.cover) hvanish

private theorem matrixRegradeQuotientMap_cover (X : MatrixPresentation k P g r)
    (h₁ h₂ : P →o ℝ) (ε : ℝ≥0)
    (hg : ∀ j, |h₁ (X.generatorGrade j) - h₂ (X.generatorGrade j)| ≤ (ε : ℝ))
    (hr : ∀ i, |h₁ (X.relationGrade i) - h₂ (X.relationGrade i)| ≤ (ε : ℝ)) :
    (X.regrade h₁ h₁.monotone).toPresentation.cover ≫
      matrixRegradeQuotientMap X h₁ h₂ ε hg hr =
    matrixGeneratorShiftMap X h₁ h₂ ε hg ≫
      (shift ε).map (X.regrade h₂ h₂.monotone).toPresentation.cover :=
  (X.regrade h₁ h₁.monotone).toPresentation.cover_desc _ _

private noncomputable def matrixRegradeInterleaving (X : MatrixPresentation k P g r)
    (h₁ h₂ : P →o ℝ) (ε : ℝ≥0)
    (hg₁ : ∀ j, |h₁ (X.generatorGrade j) - h₂ (X.generatorGrade j)| ≤ (ε : ℝ))
    (hg₂ : ∀ j, |h₂ (X.generatorGrade j) - h₁ (X.generatorGrade j)| ≤ (ε : ℝ))
    (hr₁ : ∀ i, |h₁ (X.relationGrade i) - h₂ (X.relationGrade i)| ≤ (ε : ℝ))
    (hr₂ : ∀ i, |h₂ (X.relationGrade i) - h₁ (X.relationGrade i)| ≤ (ε : ℝ)) :
    RealInterleaving ε
      (X.regrade h₁ h₁.monotone).toPresentation.presented
      (X.regrade h₂ h₂.monotone).toPresentation.presented := by
  let A := X.regrade h₁ h₁.monotone
  let B := X.regrade h₂ h₂.monotone
  let φ := matrixRegradeQuotientMap X h₁ h₂ ε hg₁ hr₁
  let ψ := matrixRegradeQuotientMap X h₂ h₁ ε hg₂ hr₂
  refine ⟨φ, ψ, ?_, ?_⟩
  · have hcover : Epi A.toPresentation.cover := by
      change Epi (cokernel.π A.toPresentation.relationMap)
      infer_instance
    have hcoverA : A.toPresentation.cover ≫
        matrixRegradeQuotientMap X h₁ h₂ ε hg₁ hr₁ =
      matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
        (shift ε).map B.toPresentation.cover := by
      simpa [A, B] using matrixRegradeQuotientMap_cover X h₁ h₂ ε hg₁ hr₁
    have hcoverB : B.toPresentation.cover ≫
        matrixRegradeQuotientMap X h₂ h₁ ε hg₂ hr₂ =
      matrixGeneratorShiftMap X h₂ h₁ ε hg₂ ≫
        (shift ε).map A.toPresentation.cover := by
      simpa [A, B] using matrixRegradeQuotientMap_cover X h₂ h₁ ε hg₂ hr₂
    apply (cancel_epi A.toPresentation.cover).mp
    change A.toPresentation.cover ≫
      matrixRegradeQuotientMap X h₁ h₂ ε hg₁ hr₁ ≫
        (shift ε).map (matrixRegradeQuotientMap X h₂ h₁ ε hg₂ hr₂) ≫
        (RealShift.compIso ε ε A.toPresentation.presented).hom =
      A.toPresentation.cover ≫
        RealShift.transition (ε + ε) A.toPresentation.presented
    calc
      _ = matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
            (shift ε).map (matrixGeneratorShiftMap X h₂ h₁ ε hg₂) ≫
            (RealShift.compIso ε ε
              (GradedFree.module (R := k) A.toPresentation.generators)).hom ≫
            (shift (ε + ε)).map A.toPresentation.cover := by
        calc
          _ = (matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
                (shift ε).map B.toPresentation.cover) ≫
                (shift ε).map (matrixRegradeQuotientMap X h₂ h₁ ε hg₂ hr₂) ≫
                (RealShift.compIso ε ε A.toPresentation.presented).hom := by
              rw [← Category.assoc, hcoverA]
          _ = matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
                ((shift ε).map B.toPresentation.cover ≫
                  (shift ε).map (matrixRegradeQuotientMap X h₂ h₁ ε hg₂ hr₂)) ≫
                (RealShift.compIso ε ε A.toPresentation.presented).hom := by
              exact congrArg (fun q => q ≫
                (RealShift.compIso ε ε A.toPresentation.presented).hom)
                (Category.assoc (matrixGeneratorShiftMap X h₁ h₂ ε hg₁)
                  ((shift ε).map B.toPresentation.cover)
                  ((shift ε).map (matrixRegradeQuotientMap X h₂ h₁ ε hg₂ hr₂)))
          _ = matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
                (shift ε).map (B.toPresentation.cover ≫
                  matrixRegradeQuotientMap X h₂ h₁ ε hg₂ hr₂) ≫
                (RealShift.compIso ε ε A.toPresentation.presented).hom := by
              exact congrArg (fun q => matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
                q ≫ (RealShift.compIso ε ε A.toPresentation.presented).hom)
                (by rw [← Functor.map_comp])
          _ = matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
                (shift ε).map (matrixGeneratorShiftMap X h₂ h₁ ε hg₂ ≫
                  (shift ε).map A.toPresentation.cover) ≫
                (RealShift.compIso ε ε A.toPresentation.presented).hom := by
              rw [hcoverB]
          _ = matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
                ((shift ε).map (matrixGeneratorShiftMap X h₂ h₁ ε hg₂) ≫
                  (shift ε).map ((shift ε).map A.toPresentation.cover)) ≫
                (RealShift.compIso ε ε A.toPresentation.presented).hom := by
              exact congrArg (fun q => matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
                q ≫ (RealShift.compIso ε ε A.toPresentation.presented).hom)
                (Functor.map_comp (shift ε)
                  (matrixGeneratorShiftMap X h₂ h₁ ε hg₂)
                  ((shift ε).map A.toPresentation.cover))
          _ = matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
                (shift ε).map (matrixGeneratorShiftMap X h₂ h₁ ε hg₂) ≫
                ((shift ε).map ((shift ε).map A.toPresentation.cover) ≫
                  (RealShift.compIso ε ε A.toPresentation.presented).hom) := by
              rfl
          _ = matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
                (shift ε).map (matrixGeneratorShiftMap X h₂ h₁ ε hg₂) ≫
                ((RealShift.compIso ε ε
                  (GradedFree.module (R := k) A.toPresentation.generators)).hom ≫
                  (shift (ε + ε)).map A.toPresentation.cover) := by
              exact congrArg (fun q => matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
                (shift ε).map (matrixGeneratorShiftMap X h₂ h₁ ε hg₂) ≫ q)
                (RealShift.compIso_naturality ε ε A.toPresentation.cover)
          _ = _ := by rfl
      _ = RealShift.transition (ε + ε)
            (GradedFree.module (R := k) A.toPresentation.generators) ≫
          (shift (ε + ε)).map A.toPresentation.cover := by
            exact congrArg (fun q => q ≫ (shift (ε + ε)).map A.toPresentation.cover)
              (by simpa [A] using
                matrixGeneratorShiftInterleaving X h₁ h₂ ε hg₁ hg₂)
      _ = A.toPresentation.cover ≫
            RealShift.transition (ε + ε) A.toPresentation.presented :=
          (RealShift.transition_naturality (ε + ε) A.toPresentation.cover).symm
  · have hcover : Epi B.toPresentation.cover := by
      change Epi (cokernel.π B.toPresentation.relationMap)
      infer_instance
    have hcoverB : B.toPresentation.cover ≫
        matrixRegradeQuotientMap X h₂ h₁ ε hg₂ hr₂ =
      matrixGeneratorShiftMap X h₂ h₁ ε hg₂ ≫
        (shift ε).map A.toPresentation.cover := by
      simpa [A, B] using matrixRegradeQuotientMap_cover X h₂ h₁ ε hg₂ hr₂
    have hcoverA : A.toPresentation.cover ≫
        matrixRegradeQuotientMap X h₁ h₂ ε hg₁ hr₁ =
      matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
        (shift ε).map B.toPresentation.cover := by
      simpa [A, B] using matrixRegradeQuotientMap_cover X h₁ h₂ ε hg₁ hr₁
    apply (cancel_epi B.toPresentation.cover).mp
    change B.toPresentation.cover ≫
      matrixRegradeQuotientMap X h₂ h₁ ε hg₂ hr₂ ≫
        (shift ε).map (matrixRegradeQuotientMap X h₁ h₂ ε hg₁ hr₁) ≫
        (RealShift.compIso ε ε B.toPresentation.presented).hom =
      B.toPresentation.cover ≫
        RealShift.transition (ε + ε) B.toPresentation.presented
    calc
      _ = matrixGeneratorShiftMap X h₂ h₁ ε hg₂ ≫
            (shift ε).map (matrixGeneratorShiftMap X h₁ h₂ ε hg₁) ≫
            (RealShift.compIso ε ε
              (GradedFree.module (R := k) B.toPresentation.generators)).hom ≫
            (shift (ε + ε)).map B.toPresentation.cover := by
        calc
          _ = (matrixGeneratorShiftMap X h₂ h₁ ε hg₂ ≫
                (shift ε).map A.toPresentation.cover) ≫
                (shift ε).map (matrixRegradeQuotientMap X h₁ h₂ ε hg₁ hr₁) ≫
                (RealShift.compIso ε ε B.toPresentation.presented).hom := by
              rw [← Category.assoc, hcoverB]
          _ = matrixGeneratorShiftMap X h₂ h₁ ε hg₂ ≫
                ((shift ε).map A.toPresentation.cover ≫
                  (shift ε).map (matrixRegradeQuotientMap X h₁ h₂ ε hg₁ hr₁)) ≫
                (RealShift.compIso ε ε B.toPresentation.presented).hom := by
              exact congrArg (fun q => q ≫
                (RealShift.compIso ε ε B.toPresentation.presented).hom)
                (Category.assoc (matrixGeneratorShiftMap X h₂ h₁ ε hg₂)
                  ((shift ε).map A.toPresentation.cover)
                  ((shift ε).map (matrixRegradeQuotientMap X h₁ h₂ ε hg₁ hr₁)))
          _ = matrixGeneratorShiftMap X h₂ h₁ ε hg₂ ≫
                (shift ε).map (A.toPresentation.cover ≫
                  matrixRegradeQuotientMap X h₁ h₂ ε hg₁ hr₁) ≫
                (RealShift.compIso ε ε B.toPresentation.presented).hom := by
              exact congrArg (fun q => matrixGeneratorShiftMap X h₂ h₁ ε hg₂ ≫
                q ≫ (RealShift.compIso ε ε B.toPresentation.presented).hom)
                (by rw [← Functor.map_comp])
          _ = matrixGeneratorShiftMap X h₂ h₁ ε hg₂ ≫
                (shift ε).map (matrixGeneratorShiftMap X h₁ h₂ ε hg₁ ≫
                  (shift ε).map B.toPresentation.cover) ≫
                (RealShift.compIso ε ε B.toPresentation.presented).hom := by
              rw [hcoverA]
          _ = matrixGeneratorShiftMap X h₂ h₁ ε hg₂ ≫
                ((shift ε).map (matrixGeneratorShiftMap X h₁ h₂ ε hg₁) ≫
                  (shift ε).map ((shift ε).map B.toPresentation.cover)) ≫
                (RealShift.compIso ε ε B.toPresentation.presented).hom := by
              exact congrArg (fun q => matrixGeneratorShiftMap X h₂ h₁ ε hg₂ ≫
                q ≫ (RealShift.compIso ε ε B.toPresentation.presented).hom)
                (Functor.map_comp (shift ε)
                  (matrixGeneratorShiftMap X h₁ h₂ ε hg₁)
                  ((shift ε).map B.toPresentation.cover))
          _ = matrixGeneratorShiftMap X h₂ h₁ ε hg₂ ≫
                (shift ε).map (matrixGeneratorShiftMap X h₁ h₂ ε hg₁) ≫
                ((shift ε).map ((shift ε).map B.toPresentation.cover) ≫
                  (RealShift.compIso ε ε B.toPresentation.presented).hom) := by
              rfl
          _ = matrixGeneratorShiftMap X h₂ h₁ ε hg₂ ≫
                (shift ε).map (matrixGeneratorShiftMap X h₁ h₂ ε hg₁) ≫
                ((RealShift.compIso ε ε
                  (GradedFree.module (R := k) B.toPresentation.generators)).hom ≫
                  (shift (ε + ε)).map B.toPresentation.cover) := by
              exact congrArg (fun q => matrixGeneratorShiftMap X h₂ h₁ ε hg₂ ≫
                (shift ε).map (matrixGeneratorShiftMap X h₁ h₂ ε hg₁) ≫ q)
                (RealShift.compIso_naturality ε ε B.toPresentation.cover)
          _ = _ := by rfl
      _ = RealShift.transition (ε + ε)
            (GradedFree.module (R := k) B.toPresentation.generators) ≫
          (shift (ε + ε)).map B.toPresentation.cover := by
            exact congrArg (fun q => q ≫ (shift (ε + ε)).map B.toPresentation.cover)
              (by simpa [B] using
                matrixGeneratorShiftInterleaving X h₂ h₁ ε hg₂ hg₁)
      _ = B.toPresentation.cover ≫
            RealShift.transition (ε + ε) B.toPresentation.presented :=
          (RealShift.transition_naturality (ε + ε) B.toPresentation.cover).symm

/-- Regrading one coefficient matrix by labelwise radius `ε` gives an actual
real interleaving of the two presented modules. -/
noncomputable def MatrixPresentation.regrade_interleaving
    (X : MatrixPresentation k P g r) (h₁ h₂ : P →o ℝ) (ε : ℝ≥0)
    (hg : ∀ j, |h₁ (X.generatorGrade j) - h₂ (X.generatorGrade j)| ≤ (ε : ℝ))
    (hr : ∀ i, |h₁ (X.relationGrade i) - h₂ (X.relationGrade i)| ≤ (ε : ℝ)) :
    RealInterleaving ε
      (X.regrade h₁ h₁.monotone).toPresentation.presented
      (X.regrade h₂ h₂.monotone).toPresentation.presented :=
  matrixRegradeInterleaving X h₁ h₂ ε hg
    (fun j => (abs_sub_comm _ _).trans_le (hg j))
    hr (fun i => (abs_sub_comm _ _).trans_le (hr i))

end TDA.Persistence
