import TDA.Persistence.AffineRatioArrangementPush
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace TDA.Persistence.AffineRatioArrangement

/-- The determinant of the two linear parts of a pair of affine forms. -/
def determinant (f g : AffineForm) : ℝ :=
  f.pCoeff * g.qCoeff - f.qCoeff * g.pCoeff

/-- The Cramer intersection of two affine lines; the formula is total when the
linear parts are dependent, while candidate construction keeps only independent pairs. -/
def intersectionPoint (f g : AffineForm) : Point :=
  ((f.qCoeff * g.const - g.qCoeff * f.const) / determinant f g,
   (g.pCoeff * f.const - f.pCoeff * g.const) / determinant f g)

/-- Cramer's formula satisfies both affine equations when their linear parts are
independent. -/
theorem intersectionPoint_on_both_forms (f g : AffineForm)
    (hdet : determinant f g ≠ 0) :
    f.eval (intersectionPoint f g) = 0 ∧ g.eval (intersectionPoint f g) = 0 := by
  rcases f with ⟨a, b, e⟩
  rcases g with ⟨c, d, f⟩
  have hdet' : a * d - b * c ≠ 0 := by simpa [determinant] using hdet
  simp only [determinant, intersectionPoint, AffineForm.eval]
  field_simp [hdet']
  constructor <;> ring_nf

/-- The explicit finite set of box-contained intersections of pairs of forms with
independent linear parts. -/
def Box.candidatePoints {ι : Type*} [Fintype ι]
    (B : Box) (forms : ι → AffineForm) : Finset Point := by
  classical
  let pairs := (Finset.univ.product Finset.univ).filter fun ij =>
    determinant (forms ij.1) (forms ij.2) ≠ 0
  exact (pairs.image fun ij => intersectionPoint (forms ij.1) (forms ij.2)).filter
    fun x => x ∈ B.contains

/-- Membership in the candidate set is exactly box membership and representation
as the Cramer intersection of an independent pair. -/
theorem mem_candidatePoints_iff {ι : Type*} [Fintype ι]
    (B : Box) (forms : ι → AffineForm) {x : Point} :
    x ∈ B.candidatePoints forms ↔ x ∈ B.contains ∧
      ∃ i j, determinant (forms i) (forms j) ≠ 0 ∧
        intersectionPoint (forms i) (forms j) = x := by
  classical
  have hmem : x ∈ B.candidatePoints forms ↔
      (∃ i j, determinant (forms i) (forms j) ≠ 0 ∧
        intersectionPoint (forms i) (forms j) = x) ∧ x ∈ B.contains := by
    simp [Box.candidatePoints, Finset.mem_filter, Finset.mem_image]
  exact hmem.trans and_comm

/-- The candidate set is nonempty because adjacent sides meet at a box corner. -/
theorem candidatePoints_nonempty {ι : Type*} [Fintype ι]
    (B : Box) (forms : ι → AffineForm) (hsides : B.hasSideForms forms) :
    (B.candidatePoints forms).Nonempty := by
  obtain ⟨i, hi⟩ := hsides ⟨0, by omega⟩
  obtain ⟨j, hj⟩ := hsides ⟨2, by omega⟩
  have hdet : determinant (forms i) (forms j) ≠ 0 := by
    rw [hi, hj]
    norm_num [determinant, Box.sideForm]
  have hpoint : intersectionPoint (forms i) (forms j) = (B.pLo, B.qLo) := by
    rw [hi, hj]
    simp [intersectionPoint, determinant, Box.sideForm]
  have hcorner : (B.pLo, B.qLo) ∈ B.contains := by
    exact ⟨le_rfl, le_of_lt B.pLt, le_rfl, le_of_lt B.qLt⟩
  refine ⟨(B.pLo, B.qLo), ?_⟩
  rw [mem_candidatePoints_iff]
  exact ⟨hcorner, i, j, hdet, hpoint⟩

end TDA.Persistence.AffineRatioArrangement
