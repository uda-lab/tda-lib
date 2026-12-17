import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.SuccPred.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace TDA.Persistence.MatrixPresentation.Internal

private noncomputable def intervalMove (a b c e x : ℝ) : ℝ :=
  if x ≤ a then x - a + c else if b ≤ x then x - b + e
  else c + (x - a) * ((e - c) / (b - a))

private theorem intervalMove_strictMono {a b c e : ℝ} (hab : a < b) (hce : c < e) :
    StrictMono (intervalMove a b c e) := by
  have hs : 0 < (e - c) / (b - a) := div_pos (sub_pos.mpr hce) (sub_pos.mpr hab)
  have he : (b - a) * ((e - c) / (b - a)) = e - c := by
    field_simp [sub_ne_zero.mpr hab.ne']
  intro x y hxy
  unfold intervalMove
  split_ifs <;> nlinarith [mul_pos (sub_pos.mpr hxy) hs]

private theorem intervalMove_surjective {a b c e : ℝ} (hab : a < b) (hce : c < e) :
    Function.Surjective (intervalMove a b c e) := by
  intro y
  by_cases hl : y ≤ c
  · refine ⟨y - c + a, ?_⟩
    unfold intervalMove
    rw [ite_eq_left (by linarith)]
    ring
  by_cases hr : e ≤ y
  · refine ⟨y - e + b, ?_⟩
    unfold intervalMove
    rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
    ring
  have hs : 0 < (b - a) / (e - c) := div_pos (sub_pos.mpr hab) (sub_pos.mpr hce)
  have he : (e - c) * ((b - a) / (e - c)) = b - a := by
    field_simp [sub_ne_zero.mpr hce.ne']
  refine ⟨a + (y - c) * ((b - a) / (e - c)), ?_⟩
  unfold intervalMove
  rw [ite_eq_right (by nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge hl)) hs]),
    ite_eq_right (by nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge hr)) hs])]
  field_simp [sub_ne_zero.mpr hce.ne', sub_ne_zero.mpr hab.ne']
  ring

private noncomputable def intervalMoveIso {a b c e : ℝ} (hab : a < b) (hce : c < e) :
    ℝ ≃o ℝ := (intervalMove_strictMono hab hce).orderIsoOfSurjective _
      (intervalMove_surjective hab hce)

private theorem intervalMoveIso_left {a b c e : ℝ} (hab : a < b) (hce : c < e) :
    intervalMoveIso hab hce a = c := by
  change intervalMove a b c e a = c
  simp [intervalMove]

private theorem intervalMoveIso_fix_right {a b c : ℝ} (hab : a < b) (hcb : c < b)
    {x : ℝ} (hx : b ≤ x) : intervalMoveIso hab hcb x = x := by
  change intervalMove a b c b x = x
  have hxa : ¬ x ≤ a := not_le_of_gt (lt_of_lt_of_le hab hx)
  rw [intervalMove, ite_eq_right hxa, ite_eq_left hx]
  ring

/-- A finite strictly increasing correspondence of real data extends to an order
isomorphism of the real line. This auxiliary construction supports the slice-template
transport proof. -/
theorem exists_orderIso_fin (n : ℕ) (p q : Fin n → ℝ)
    (hp : StrictMono p) (hq : StrictMono q) :
    ∃ φ : ℝ ≃o ℝ, ∀ i, φ (p i) = q i := by
  induction n with
  | zero => exact ⟨OrderIso.refl ℝ, fun i => Fin.elim0 i⟩
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨OrderIso.addRight (q 0 - p 0), ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => Fin.elim0 j) i
      simp [OrderIso.addRight_apply]
    | succ n =>
      have hp' : StrictMono (fun i : Fin (n + 1) => p i.succ) := by
        intro i j hij
        exact hp (Fin.val_fin_lt.mpr (Nat.succ_lt_succ (Fin.val_fin_lt.mp hij)))
      have hq' : StrictMono (fun i : Fin (n + 1) => q i.succ) := by
        intro i j hij
        exact hq (Fin.val_fin_lt.mpr (Nat.succ_lt_succ (Fin.val_fin_lt.mp hij)))
      obtain ⟨φ, hφ⟩ := ih (fun i : Fin (n + 1) => p i.succ)
        (fun i : Fin (n + 1) => q i.succ) hp' hq'
      let a := φ (p 0)
      let b := q 1
      let c := q 0
      have h01 : (0 : Fin (n + 2)) < 1 := Fin.val_fin_lt.mpr Nat.zero_lt_one
      have hφone : φ (p 1) = q 1 := by
        have h := hφ (0 : Fin (n + 1))
        simpa using h
      have hab : a < b := by
        dsimp [a, b]
        rw [← hφone]
        exact φ.strictMono (hp h01)
      have hce : c < b := by
        dsimp [c, b]
        exact hq h01
      let ψ := intervalMoveIso hab hce
      refine ⟨φ.trans ψ, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change ψ (φ (p 0)) = q 0
        change ψ a = c
        exact intervalMoveIso_left hab hce
      · have htail := hφ j
        have hψ : ψ (q j.succ) = q j.succ := by
          apply intervalMoveIso_fix_right hab hce
          have hj : (1 : Fin (n + 2)) ≤ j.succ :=
            Fin.one_le_of_ne_zero (Fin.succ_ne_zero j)
          exact hq.monotone hj
        calc
          ψ (φ (p j.succ)) = ψ (q j.succ) := congrArg ψ htail
          _ = q j.succ := hψ

end TDA.Persistence.MatrixPresentation.Internal
