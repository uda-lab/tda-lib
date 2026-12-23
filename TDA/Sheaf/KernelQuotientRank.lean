import TDA.Persistence.Reduction.F2MatrixRank
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rank of a map from a kernel to a quotient

Projection from the kernel of the block map onto the kernel of the induced map has
kernel isomorphic to the kernel of the relation map. Rank-nullity then gives an additive
identity before any subtraction in ℕ.
-/

set_option autoImplicit false

namespace TDA.Sheaf.AlternatingDiagram.KernelQuotient

open Module LinearMap TDA.Persistence.Reduction

section
variable {K P Q R S : Type*} [Field K]
  [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
  [AddCommGroup R] [Module K R] [AddCommGroup S] [Module K S]
  (δ : P →ₗ[K] Q) (e : P →ₗ[K] S) (β : R →ₗ[K] S)

/-- The lower triangular block map with rows `(δ, 0)` and `(e, β)`. -/
def block : P × R →ₗ[K] Q × S :=
  (δ.comp (fst K P R)).prod (e.coprod β)

/-- Restrict `e` to the kernel of `δ` and reduce modulo the range of `β`. -/
def induced : ker δ →ₗ[K] S ⧸ range β :=
  (range β).mkQ.comp (e.comp (ker δ).subtype)

private theorem mem_ker_induced (x : ker δ) :
    x ∈ ker (induced δ e β) ↔ e x.val ∈ range β := by
  rw [mem_ker]
  exact Submodule.Quotient.mk_eq_zero _

private def project : ker (block δ e β) →ₗ[K] ker (induced δ e β) :=
  let p : ker (block δ e β) →ₗ[K] ker δ :=
    ((fst K P R).comp (ker (block δ e β)).subtype).codRestrict _ fun x =>
      congrArg Prod.fst (mem_ker.mp x.property)
  p.codRestrict _ fun x => by
    rw [mem_ker_induced]
    have h : e x.val.1 + β x.val.2 = 0 := congrArg Prod.snd (mem_ker.mp x.property)
    exact ⟨-x.val.2, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩

private theorem project_surjective : Function.Surjective (project δ e β) := by
  intro x
  obtain ⟨y, hy⟩ := (mem_ker_induced δ e β x.val).mp x.property
  refine ⟨⟨(x.val.val, -y), mem_ker.mpr (Prod.ext (mem_ker.mp x.val.property) ?_)⟩, rfl⟩
  change e x.val.val + β (-y) = 0
  rw [map_neg, hy, add_neg_cancel]

private def projectKerEquiv : ker (project δ e β) ≃ₗ[K] ker β where
  toFun x := ⟨x.val.val.2, by
    have h : e x.val.val.1 + β x.val.val.2 = 0 :=
      congrArg Prod.snd (mem_ker.mp x.val.property)
    have hx : x.val.val.1 = 0 := congrArg (fun z => z.val.val) (mem_ker.mp x.property)
    rw [mem_ker]
    rwa [hx, map_zero, zero_add] at h⟩
  invFun y := ⟨⟨(0, y.val), by
    rw [mem_ker]
    change (δ 0, e 0 + β y.val) = (0, 0)
    rw [map_zero, map_zero, zero_add, mem_ker.mp y.property]⟩, rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext
    (congrArg (fun z => z.val.val) (mem_ker.mp x.property)).symm rfl))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional K P] [FiniteDimensional K R]

/-- The additive block rank formula over a field. -/
theorem rank_add :
    finrank K (range (induced δ e β)) + finrank K (range δ) + finrank K (range β) =
      finrank K (range (block δ e β)) := by
  have hp := (project δ e β).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (project_surjective δ e β), finrank_top,
    (projectKerEquiv δ e β).finrank_eq] at hp
  have hb := (block δ e β).finrank_range_add_finrank_ker
  rw [finrank_prod] at hb
  have hd := δ.finrank_range_add_finrank_ker
  have hr := β.finrank_range_add_finrank_ker
  have hi := (induced δ e β).finrank_range_add_finrank_ker
  omega

/-- Neither diagonal rank is lost to truncated subtraction. -/
theorem rank_le :
    finrank K (range δ) + finrank K (range β) ≤ finrank K (range (block δ e β)) := by
  rw [← rank_add]
  omega

/-- Rank of the induced map, using only ranks of maps between the original spaces. -/
theorem rank_eq :
    finrank K (range (induced δ e β)) =
      finrank K (range (block δ e β)) - finrank K (range δ) - finrank K (range β) := by
  rw [← rank_add]
  omega

end

local notation "F" => ZMod 2

variable {a b c d : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
  [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq d]

private def enumerations (a b : Type) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] :
    Trunc ((a ≃ Fin (Fintype.card a)) × (b ≃ Fin (Fintype.card b))) := do
  return (← Fintype.truncEquivFin a, ← Fintype.truncEquivFin b)

/-- Exhaustive rank for small finite F₂ matrices, independent of the enumerations of both axes. -/
def execRank (M : Matrix b a F) : ℕ :=
  (enumerations b a).liftOn (fun p => F2Matrix.rank (M.reindex p.1 p.2)) (by
    intro p q
    rw [F2Matrix.rank_eq_matrixRank, F2Matrix.rank_eq_matrixRank,
      Matrix.rank_reindex, Matrix.rank_reindex])

/-- Reindexing to `Fin` and enumerating the image gives the ordinary matrix rank. -/
theorem execRank_eq (M : Matrix b a F) : execRank M = M.rank := by
  unfold execRank
  induction enumerations b a using Trunc.ind with
  | _ p => exact (F2Matrix.rank_eq_matrixRank _).trans (Matrix.rank_reindex p.1 p.2 M)

variable {P Q R S : Type} [AddCommGroup P] [Module F P] [AddCommGroup Q] [Module F Q]
  [AddCommGroup R] [Module F R] [AddCommGroup S] [Module F S]
  (u : (a → F) ≃ₗ[F] P) (v : (b → F) ≃ₗ[F] Q)
  (w : (c → F) ≃ₗ[F] R) (z : (d → F) ≃ₗ[F] S)
  (δ : P →ₗ[F] Q) (e : P →ₗ[F] S) (β : R →ₗ[F] S)

/-- Columns are images of the source coordinate vectors in target coordinates. -/
def matrixOf : Matrix b a F :=
  Matrix.of fun i j => v.symm (δ (u (Pi.single j 1))) i

omit [Fintype b] [DecidableEq b] in
private theorem mul_matrixOf (x : a → F) :
    (matrixOf u v δ).mulVec x = v.symm (δ (u x)) := by
  let f := v.symm.toLinearMap.comp (δ.comp u.toLinearMap)
  change Matrix.toLin' (LinearMap.toMatrix' f) x = f x
  rw [Matrix.toLin'_toMatrix']

private theorem rank_of_coords (M : Matrix b a F)
    (h : ∀ x, M.mulVec x = v.symm (δ (u x))) :
    execRank M = finrank F (range δ) := by
  have hm : M.mulVecLin = v.symm.toLinearMap.comp (δ.comp u.toLinearMap) :=
    LinearMap.ext h
  rw [execRank_eq,
    Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun F b) (Pi.basisFun F a),
    Matrix.toLin_eq_toLin', Matrix.toLin'_apply', hm, range_comp, range_comp,
    LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq]

/-- The computed coordinate rank is the range dimension. -/
theorem execRank_matrixOf : execRank (matrixOf u v δ) = finrank F (range δ) :=
  rank_of_coords u v δ _ (mul_matrixOf u v δ)

private def pairCoords : (a ⊕ c → F) ≃ₗ[F] P × R :=
  (LinearEquiv.sumArrowLequivProdArrow a c F F).trans (u.prodCongr w)

/-- Executable additive formula, with equations above relations and source columns first. -/
theorem matrix_rank_add [FiniteDimensional F P] [FiniteDimensional F R] :
    finrank F (range (induced δ e β)) + execRank (matrixOf u v δ) +
      execRank (matrixOf w z β) =
    execRank (Matrix.fromBlocks (matrixOf u v δ) 0 (matrixOf u z e) (matrixOf w z β)) := by
  rw [execRank_matrixOf, execRank_matrixOf, rank_add]
  symm
  apply rank_of_coords (pairCoords u w) (pairCoords v z) (block δ e β)
  intro x
  rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, mul_matrixOf,
    mul_matrixOf, mul_matrixOf, ← map_add]
  rfl

end TDA.Sheaf.AlternatingDiagram.KernelQuotient
