import TDA.Persistence.DiagramMap
import TDA.Persistence.RealBarcodeRankUniqueness

set_option autoImplicit false

universe u

namespace TDA.Persistence.MatrixPresentation.Internal

open CategoryTheory

variable {k : Type u} [Field k]

/-- The rank function of a realized barcode transports along an order isomorphism
by applying the inverse map to the two query parameters. -/
theorem rank_realize_map_orderIso (φ : ℝ ≃o ℝ) (D : Diagram ℝ)
    (s t : ℝ) (hst : s ≤ t) :
    rankOfStructureMap (RealBarcode.realize (k := k) (D.map φ.toOrderEmbedding)) hst =
      rankOfStructureMap (reindex φ.symm.toOrderEmbedding.toOrderHom
        (RealBarcode.realize (k := k) D)) hst := by
  calc
    _ = (D.map φ.toOrderEmbedding).points.countP
        (fun p => p.1 ≤ s ∧ (t : WithTop ℝ) < p.2) :=
      RealBarcode.rank_realize (k := k) (D.map φ.toOrderEmbedding) s t hst
    _ = D.points.countP
        (fun p => p.1 ≤ φ.symm s ∧ (φ.symm t : WithTop ℝ) < p.2) := by
      rw [Diagram.map_points, Multiset.countP_map, Multiset.countP_eq_card_filter]
      change (D.points.filter (fun p => φ p.1 ≤ s ∧
          (t : WithTop ℝ) < WithTop.map φ.toOrderEmbedding p.2)).card =
        (D.points.filter (fun p => p.1 ≤ φ.symm s ∧
          (φ.symm t : WithTop ℝ) < p.2)).card
      congr 1
      apply Multiset.filter_congr
      intro z hz
      rcases z with ⟨b, d⟩
      cases d with
      | top => simp [φ.le_symm_apply]
      | coe d =>
          have hiff : φ (φ.symm t) < φ d ↔ φ.symm t < d :=
            φ.strictMono.lt_iff_lt
          have hlt : t < φ d ↔ φ.symm t < d := by
            simpa using hiff
          simp [φ.le_symm_apply, hlt]
    _ = rankOfStructureMap (RealBarcode.realize (k := k) D)
        (φ.symm.monotone hst) :=
      (RealBarcode.rank_realize (k := k) D (φ.symm s) (φ.symm t)
        (φ.symm.monotone hst)).symm
    _ = rankOfStructureMap (reindex φ.symm.toOrderEmbedding.toOrderHom
        (RealBarcode.realize (k := k) D)) hst := rfl

/-- Positive barcode diagrams whose realizations are related by inverse reindexing
have diagrams related by the corresponding order-isomorphism map. The proof uses
structure-map ranks, retaining every occurrence and both finite and essential deaths. -/
theorem diagram_eq_map_of_realize_reindex_orderIso (φ : ℝ ≃o ℝ)
    (D E : Diagram ℝ) (hD : D.IsPositive) (hE : E.IsPositive)
    (e : reindex φ.symm.toOrderEmbedding.toOrderHom (RealBarcode.realize (k := k) D) ≅
      RealBarcode.realize (k := k) E) :
    E = D.map φ.toOrderEmbedding := by
  apply RealBarcode.diagram_eq_of_rank_eq (k := k) E
    (D.map φ.toOrderEmbedding) hE (hD.map φ.toOrderEmbedding)
  intro s t hst
  calc
    rankOfStructureMap (RealBarcode.realize (k := k) E) hst =
        rankOfStructureMap
          (reindex φ.symm.toOrderEmbedding.toOrderHom (RealBarcode.realize (k := k) D)) hst :=
      rankOfStructureMap_iso hst e.symm
    _ = rankOfStructureMap
        (RealBarcode.realize (k := k) (D.map φ.toOrderEmbedding)) hst :=
      (rank_realize_map_orderIso φ D s t hst).symm

end TDA.Persistence.MatrixPresentation.Internal
