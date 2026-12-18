import TDA.Persistence.Reduction.PresentationBarcodeOutputRank
import TDA.Persistence.MatrixPresentationBarcode
import TDA.Persistence.RealBarcodeRankUniqueness

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode

open TDA.Persistence.Morse.ReducerDiagram
open TDA.Persistence.Reduction
open TDA.Persistence.Reduction.PresentationBarcode.Internal
open TDA.Persistence

variable {g r : ℕ} {k : Type*} [Field k] [DecidableEq k]
variable {P : Type*} [Preorder P]

private theorem originalMap_rank_eq_presentedMap_rank
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i)
    {a b : ℝ} (hab : a ≤ b)
    (R V W : Matrix (Fin (g + r)) (Fin (g + r)) k)
    (hD2 : blockDifferential X.coefficients hg hr *
        blockDifferential X.coefficients hg hr = 0)
    (hR : R = blockDifferential X.coefficients hg hr * V)
    (hcert : TraceChangeCertificate (eventDegree hg hr) V W)
    (hRdegree : LowersDegree (eventDegree hg hr) R)
    (hpiv : DistinctPivots R) :
    Module.finrank k (LinearMap.range
      (originalHomologyMap (eventDegree hg hr) (blockDifferential X.coefficients hg hr)
        R V W hD2 hR hcert hRdegree hpiv 0 (eventStage hg hr a) (eventStage hg hr b))) =
      rankOfStructureMap (realPresentation X hg hr hsupport).toPresentation.presented hab := by
  let Y := realPresentation X hg hr hsupport
  let ea := prefixFiberEquiv X hg hr hsupport a R V W hD2 hR hcert hRdegree hpiv
  let eb := prefixFiberEquiv X hg hr hsupport b R V W hD2 hR hcert hRdegree hpiv
  let f := originalHomologyMap (eventDegree hg hr)
    (blockDifferential X.coefficients hg hr) R V W hD2 hR hcert hRdegree hpiv
    0 (eventStage hg hr a) (eventStage hg hr b)
  let g := structureMapLinear Y.toPresentation.presented hab
  have hnat : eb.toLinearMap.comp f = g.comp ea.toLinearMap := by
    simpa only [ea, eb, f, g, Y] using prefixFiberEquiv_naturality
      X hg hr hsupport hab R V W hD2 hR hcert hRdegree hpiv
  have hrange := congrArg LinearMap.range hnat
  have hleft : LinearMap.range (eb.toLinearMap.comp f) =
      Submodule.map eb.toLinearMap (LinearMap.range f) := LinearMap.range_comp _ _
  have hsurj : LinearMap.range ea.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr ea.surjective
  rw [hleft, LinearMap.range_comp_of_range_eq_top _ hsurj] at hrange
  calc
    Module.finrank k (LinearMap.range f) =
        Module.finrank k (Submodule.map eb.toLinearMap (LinearMap.range f)) :=
      (LinearEquiv.finrank_map_eq eb _).symm
    _ = Module.finrank k (LinearMap.range g) :=
      congrArg (fun S : Submodule k (Y.toPresentation.presented.obj b) =>
        Module.finrank k S) hrange
    _ = rankOfStructureMap Y.toPresentation.presented hab := rfl

/-- The executable rational-height barcode of a matrix presentation agrees with its
semantic ordinary barcode after regrading the generator and relation labels to `ℝ`. -/
theorem barcodeOutputDiagram_eq_ordinaryBarcode
    (X : MatrixPresentation k P g r) (hg : Fin g → ℚ) (hr : Fin r → ℚ)
    (hsupport : ∀ i j, X.coefficients i j ≠ 0 → hg j ≤ hr i) :
    barcodeOutputDiagram X.coefficients hg hr =
      (X.regradeLabels (fun j => (hg j : ℝ)) (fun i => (hr i : ℝ))
        (fun i j hij => by exact_mod_cast hsupport i j hij)).ordinaryBarcode := by
  classical
  let Y := realPresentation X hg hr hsupport
  have hD2 : blockDifferential X.coefficients hg hr *
      blockDifferential X.coefficients hg hr = 0 :=
    blockDifferential_sq_zero X.coefficients hg hr
  have hDstrict : StrictBoundary (blockDifferential X.coefficients hg hr) :=
    blockDifferential_strictBoundary X.coefficients hg hr hsupport
  have hDdegree : LowersDegree (eventDegree hg hr)
      (blockDifferential X.coefficients hg hr) :=
    blockDifferential_lowersDegree X.coefficients hg hr
  have hOutputPositive : (barcodeOutputDiagram X.coefficients hg hr).IsPositive := by
    intro p hp
    simp only [barcodeOutputDiagram] at hp
    rcases Multiset.mem_add.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
      have hlt := finiteBars_birth_lt_death X.coefficients hg hr q
        (Multiset.mem_coe.mp hq)
      have hreal : (q.1 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hlt
      exact WithTop.coe_lt_coe.mpr hreal
    · obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hp
      simp
  have hSemanticPositive : Y.ordinaryBarcode.IsPositive := by
    exact finitelyPresentedOneDimensionalBarcodeDiagram_isPositive _ _
  apply Diagram.ext
  apply RealBarcode.multiset_eq_of_rankCounts_eq _ _ hOutputPositive hSemanticPositive
  intro a b hab
  let D := blockDifferential X.coefficients hg hr
  let R := reduced D
  let V := traceChange (matrixReductionTrace D)
  let W := traceChangeInv (matrixReductionTrace D)
  let hinput := matrixReductionTrace_normalForm_input
    (eventDegree hg hr) D hD2 hDstrict hDdegree
  have hR : R = D * V := hinput.1
  have hcert := hinput.2.1
  have hRdegree := hinput.2.2.1
  have hpiv := hinput.2.2.2.2.1
  let f := originalHomologyMap (eventDegree hg hr) D R V W hD2
    (matrixReductionTrace_normalForm_input (eventDegree hg hr) D hD2 hDstrict hDdegree).1
    (matrixReductionTrace_normalForm_input (eventDegree hg hr) D hD2 hDstrict hDdegree).2.1
    (matrixReductionTrace_normalForm_input (eventDegree hg hr) D hD2 hDstrict hDdegree).2.2.1
    (matrixReductionTrace_normalForm_input (eventDegree hg hr) D hD2 hDstrict hDdegree).2.2.2.2.1
    0 (eventStage hg hr a) (eventStage hg hr b)
  calc
    (barcodeOutputDiagram X.coefficients hg hr).points.countP
        (fun p => p.1 ≤ a ∧ (b : WithTop ℝ) < p.2) =
      (deathSurvivorFinset (eventDegree hg hr) R 0
          (eventStage hg hr a) (eventStage hg hr b)).card +
        (essentialSurvivorFinset (eventDegree hg hr) R 0
          (eventStage hg hr a)).card := by
        exact barcodeOutputDiagram_countP X.coefficients hg hr hab hD2 hDstrict hDdegree
    _ = Module.finrank k (LinearMap.range f) := by
      have hform := matrixReductionTrace_originalHomologyMap_rank_formula
        (eventDegree hg hr) D hD2 hDstrict hDdegree 0
        (eventStage hg hr a) (eventStage hg hr b)
        (eventStage_mono hg hr hab)
      calc
        _ = Module.finrank k (LinearMap.range
            (originalHomologyMap (eventDegree hg hr) D
              (replay D (matrixReductionTrace D))
              (traceChange (matrixReductionTrace D))
              (traceChangeInv (matrixReductionTrace D)) hD2
              (matrixReductionTrace_normalForm_input
                (eventDegree hg hr) D hD2 hDstrict hDdegree).1
              (matrixReductionTrace_normalForm_input
                (eventDegree hg hr) D hD2 hDstrict hDdegree).2.1
              (matrixReductionTrace_normalForm_input
                (eventDegree hg hr) D hD2 hDstrict hDdegree).2.2.1
              (matrixReductionTrace_normalForm_input
                (eventDegree hg hr) D hD2 hDstrict hDdegree).2.2.2.2.1
              0 (eventStage hg hr a) (eventStage hg hr b))) := hform.symm
        _ = Module.finrank k (LinearMap.range f) := rfl
    _ = rankOfStructureMap Y.toPresentation.presented hab :=
      originalMap_rank_eq_presentedMap_rank X hg hr hsupport hab
        R V W hD2 hR hcert hRdegree hpiv
    _ = rankOfStructureMap
          (RealBarcode.realize (k := k) Y.ordinaryBarcode) hab :=
      rankOfStructureMap_iso hab Y.ordinaryBarcode_realizationIso
    _ = Y.ordinaryBarcode.points.countP
          (fun p => p.1 ≤ a ∧ (b : WithTop ℝ) < p.2) :=
      RealBarcode.rank_realize (k := k) Y.ordinaryBarcode a b hab

end TDA.Persistence.Reduction.PresentationBarcode
