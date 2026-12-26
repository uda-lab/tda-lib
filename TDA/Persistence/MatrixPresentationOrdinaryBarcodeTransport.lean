import TDA.Persistence.MatrixPresentationReindex
import TDA.Persistence.MatrixPresentationSliceTransport
import Mathlib.CategoryTheory.Whiskering

set_option autoImplicit false

universe u

namespace TDA.Persistence

open CategoryTheory

variable {k : Type u} [Field k] {g r : ℕ}

namespace MatrixPresentation

/-- The actual ordinary barcode transports along an order-isomorphism regrading. -/
theorem ordinaryBarcode_regrade_orderIso
    (X : MatrixPresentation k ℝ g r) (φ : ℝ ≃o ℝ) :
    (X.regrade φ.toOrderEmbedding.toOrderHom φ.monotone).ordinaryBarcode =
      X.ordinaryBarcode.map φ.toOrderEmbedding := by
  let X' := X.regrade φ.toOrderEmbedding.toOrderHom φ.monotone
  have hgc : GaloisConnection (φ : ℝ → ℝ) (φ.symm : ℝ → ℝ) :=
    fun a b => (φ.le_symm_apply).symm
  have ePresent : X'.toPresentation.presented ≅
      reindex φ.symm.toOrderEmbedding.toOrderHom X.toPresentation.presented := by
    exact X.presented_regrade_iso φ.toOrderEmbedding.toOrderHom
      φ.symm.toOrderEmbedding.toOrderHom hgc
  have eReal : reindex φ.symm.toOrderEmbedding.toOrderHom
      (RealBarcode.realize (k := k) X.ordinaryBarcode) ≅
        RealBarcode.realize (k := k) X'.ordinaryBarcode := by
    exact Functor.isoWhiskerLeft φ.symm.toOrderEmbedding.toOrderHom.toFunctor
        X.ordinaryBarcode_realizationIso.symm ≪≫
      ePresent.symm ≪≫ X'.ordinaryBarcode_realizationIso
  exact Internal.diagram_eq_map_of_realize_reindex_orderIso
    φ X.ordinaryBarcode X'.ordinaryBarcode
    (finitelyPresentedOneDimensionalBarcodeDiagram_isPositive
      X.toPresentation.presented X.finitelyPresented_fromReal)
    (finitelyPresentedOneDimensionalBarcodeDiagram_isPositive
      X'.toPresentation.presented X'.finitelyPresented_fromReal) eReal

end MatrixPresentation

end TDA.Persistence
