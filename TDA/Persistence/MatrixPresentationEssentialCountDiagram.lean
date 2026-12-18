import TDA.Persistence.MatrixPresentationEndpointSupport
import TDA.Persistence.MatrixPresentationEssentialCountFiber
import TDA.Persistence.FiniteRankProjectiveResolution
import TDA.Persistence.RealBarcodeRank
import TDA.Persistence.DiagramLaws

set_option autoImplicit false

universe u

namespace TDA.Persistence.MatrixPresentation

variable {k : Type u} [Field k] {g r : ℕ}

private noncomputable def gradeSup (X : MatrixPresentation k ℝ g r) : ℝ :=
  (insert 0 ((Finset.univ.image X.generatorGrade) ∪
    (Finset.univ.image X.relationGrade))).max' (by simp)

private theorem generatorGrade_le_gradeSup (X : MatrixPresentation k ℝ g r)
    (j : Fin g) : X.generatorGrade j ≤ gradeSup X := by
  unfold gradeSup
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))

private theorem relationGrade_le_gradeSup (X : MatrixPresentation k ℝ g r)
    (i : Fin r) : X.relationGrade i ≤ gradeSup X := by
  unfold gradeSup
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))

private theorem countP_eq_essentialPart_card_of_late
    (D : Multiset (ℝ × WithTop ℝ)) (t : ℝ)
    (hb : ∀ p ∈ D, p.1 ≤ t)
    (hd : ∀ p ∈ D, p.2 ≠ ⊤ → p.2 ≤ (t : WithTop ℝ)) :
    D.countP (fun p => p.1 ≤ t ∧ (t : WithTop ℝ) < p.2) =
      (essentialPart D).card := by
  induction D using Multiset.induction_on with
  | empty => simp [essentialPart]
  | @cons p D ih =>
    obtain ⟨b, d⟩ := p
    have hb₀ : b ≤ t := hb (b, d) (by simp)
    have hbD : ∀ q ∈ D, q.1 ≤ t := fun q hq => hb q (by simp [hq])
    have hdD : ∀ q ∈ D, q.2 ≠ ⊤ → q.2 ≤ (t : WithTop ℝ) :=
      fun q hq hne => hd q (by simp [hq]) hne
    cases d with
    | top =>
      simp [essentialPart, hb₀, ih hbD hdD]
    | coe e =>
      have hd₀ : (e : WithTop ℝ) ≤ (t : WithTop ℝ) :=
        hd (b, (e : WithTop ℝ)) (by simp) (by simp)
      have hnot : ¬ (t : WithTop ℝ) < (e : WithTop ℝ) := not_lt.mpr hd₀
      simp [essentialPart, hnot, ih hbD hdD]

/-- Once all presentation grades have been reached, the structure-map rank of the
ordinary barcode realization is exactly the number of essential occurrences. -/
private theorem ordinaryBarcode_essential_eq_rank_at_gradeSup
    (X : MatrixPresentation k ℝ g r) :
    X.ordinaryBarcode.points.countP
        (fun p => p.1 ≤ gradeSup X ∧ (gradeSup X : WithTop ℝ) < p.2) =
      (essentialPart X.ordinaryBarcode.points).card := by
  apply countP_eq_essentialPart_card_of_late
  · intro p hp
    obtain ⟨j, hj⟩ := (X.ordinaryBarcode_endpoint_labels p hp).1
    rw [hj]
    exact generatorGrade_le_gradeSup X j
  · intro p hp hfinite
    obtain ⟨i, hi⟩ :=
      ((X.ordinaryBarcode_endpoint_labels p hp).2.resolve_left hfinite)
    rw [hi]
    exact WithTop.coe_le_coe.mpr (relationGrade_le_gradeSup X i)

/-- The actual ordinary barcode of a one-dimensional matrix presentation has
one essential occurrence for each dimension of the full coefficient cokernel. -/
theorem ordinaryBarcode_essential_count
    (X : MatrixPresentation k ℝ g r) :
    (essentialPart X.ordinaryBarcode.points).card =
      Module.finrank k X.coefficientCokernel := by
  let t := gradeSup X
  calc
    (essentialPart X.ordinaryBarcode.points).card =
        X.ordinaryBarcode.points.countP
          (fun p => p.1 ≤ t ∧ (t : WithTop ℝ) < p.2) := by
      simpa [t] using
        (ordinaryBarcode_essential_eq_rank_at_gradeSup X).symm
    _ = rankOfStructureMap (RealBarcode.realize (k := k) X.ordinaryBarcode)
        (le_rfl : t ≤ t) := by
      symm
      exact RealBarcode.rank_realize (k := k) X.ordinaryBarcode t t le_rfl
    _ = rankOfStructureMap X.toPresentation.presented (le_rfl : t ≤ t) :=
      rankOfStructureMap_iso (le_rfl : t ≤ t) X.ordinaryBarcode_realizationIso.symm
    _ = Module.finrank k (X.toPresentation.presented.obj t) := by
      unfold rankOfStructureMap
      rw [structureMapLinear_self, LinearMap.range_id, finrank_top]
    _ = Module.finrank k X.coefficientCokernel :=
      Internal.presentedFiber_finrank_eq_coefficientCokernel X t
        (generatorGrade_le_gradeSup X) (relationGrade_le_gradeSup X)

end TDA.Persistence.MatrixPresentation
