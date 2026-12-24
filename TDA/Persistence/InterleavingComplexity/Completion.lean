import TDA.Persistence.InterleavingComplexity.Certificate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Completion of a rectangular right inverse

A rectangular right inverse determines a section and a complementary kernel. Extending the
section by a basis of the kernel gives two inverse matrices with prescribed rows and columns.
-/

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open scoped Matrix

/-- If `L * R = 1`, there are inverse square matrices `A` and `B` whose first `t` rows
and first `t` columns, respectively, are `L` and `R`. -/
theorem complete_corner {t u : ℕ} (L : Matrix (Fin t) (Fin (t + u)) F)
    (R : Matrix (Fin (t + u)) (Fin t) F) (h : L * R = 1) :
    ∃ A B : Matrix (Fin (t + u)) (Fin (t + u)) F,
      B * A = 1 ∧ A * B = 1 ∧
      (∀ i j, A (Fin.castAdd u i) j = L i j) ∧
      (∀ i j, B i (Fin.castAdd u j) = R i j) := by
  let l := L.mulVecLin
  let r := R.mulVecLin
  have hlr (x : Fin t → F) : l (r x) = x := by
    have hcomp : l.comp r = LinearMap.id := by
      rw [← Matrix.mulVecLin_one, ← h, Matrix.mulVecLin_mul]
    exact LinearMap.congr_fun hcomp x
  have hker : Module.finrank F (LinearMap.ker l) = u := by
    have hrange : LinearMap.range l = ⊤ :=
      LinearMap.range_eq_top_of_surjective l fun x => ⟨r x, hlr x⟩
    have hrank := l.finrank_range_add_finrank_ker
    rw [hrange, finrank_top] at hrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
    exact Nat.add_left_cancel hrank
  obtain ⟨b⟩ : Nonempty ((Fin u → F) ≃ₗ[F] LinearMap.ker l) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
      rw [hker, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  let remainder (z : Fin (t + u) → F) : LinearMap.ker l :=
    ⟨z - r (l z), LinearMap.mem_ker.mpr (by rw [map_sub, hlr, sub_self])⟩
  have hproject (x : Fin t → F) (y : Fin u → F) : l (r x + (b y).val) = x := by
    rw [map_add, hlr, LinearMap.mem_ker.mp (b y).property, add_zero]
  let split : ((Fin t → F) × (Fin u → F)) ≃ₗ[F] (Fin (t + u) → F) :=
    { toFun := fun (x, y) => r x + (b y).val
      invFun := fun z => (l z, b.symm (remainder z))
      left_inv := fun (x, y) => by
        apply Prod.ext
        · exact hproject x y
        · change b.symm (remainder (r x + (b y).val)) = y
          have hrem : remainder (r x + (b y).val) = b y := by
            apply Subtype.ext
            change r x + (b y).val - r (l (r x + (b y).val)) = (b y).val
            rw [hproject, add_sub_cancel_left]
          rw [hrem, b.symm_apply_apply]
      right_inv := fun z => by
        change r (l z) + (b (b.symm (remainder z))).val = z
        rw [b.apply_symm_apply]
        change r (l z) + (z - r (l z)) = z
        rw [add_comm (r (l z)), sub_add_cancel]
      map_add' := fun x y => by
        change r (x.1 + y.1) + (b (x.2 + y.2)).val =
          (r x.1 + (b x.2).val) + (r y.1 + (b y.2).val)
        simp only [map_add, Submodule.coe_add]
        abel
      map_smul' := fun c x => by
        change r (c • x.1) + (b (c • x.2)).val = c • (r x.1 + (b x.2).val)
        simp only [map_smul, SetLike.val_smul, smul_add] }
  let blocks : (Fin (t + u) → F) ≃ₗ[F] ((Fin t → F) × (Fin u → F)) :=
    (LinearEquiv.funCongrLeft F F finSumFinEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin t) (Fin u) F F)
  have hsingle (j : Fin t) :
      blocks (Pi.single (Fin.castAdd u j) 1) = (Pi.single j 1, 0) := by
    apply Prod.ext <;> funext i
    · change (Pi.single (Fin.castAdd u j) 1 : Fin (t + u) → F) (Fin.castAdd u i) =
        (Pi.single j 1 : Fin t → F) i
      simp [Pi.single_apply]
    · change (Pi.single (Fin.castAdd u j) 1 : Fin (t + u) → F) (Fin.natAdd t i) = 0
      have hne : Fin.natAdd t i ≠ Fin.castAdd u j := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      simp [hne]
  have hfirst (p : (Fin t → F) × (Fin u → F)) (i : Fin t) :
      blocks.symm p (Fin.castAdd u i) = p.1 i := by
    change Sum.elim p.1 p.2 (finSumFinEquiv.symm (Fin.castAdd u i)) = p.1 i
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  let e := blocks.trans split
  refine ⟨LinearMap.toMatrix' e.symm.toLinearMap, LinearMap.toMatrix' e.toLinearMap,
    ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, e.symm_comp, LinearMap.toMatrix'_id]
  · intro i j
    change blocks.symm (split.symm (Pi.single j 1)) (Fin.castAdd u i) = L i j
    rw [hfirst]
    change l (Pi.single j 1) i = L i j
    simp [l]
  · intro i j
    change split (blocks (Pi.single (Fin.castAdd u j) 1)) i = R i j
    rw [hsingle]
    change (r (Pi.single j 1) + (b 0).val) i = R i j
    simp [r]

end TDA.Persistence.InterleavingComplexity
