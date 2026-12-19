import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Sort

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching

universe u

/-- The value at a position in the insertion-sorted list, with a harmless empty default. -/
def sortedValue {κ : Type u} [AddCommGroup κ] [LinearOrder κ] [IsOrderedAddMonoid κ]
    (xs : List κ) (i : Fin xs.length) : κ :=
  (xs.insertionSort (· ≤ ·)).get (Fin.cast (by simp) i)

private def finCastEquiv {n m : ℕ} (h : n = m) : Fin n ≃ Fin m where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv := by intro i; apply Fin.ext; rfl
  right_inv := by intro i; apply Fin.ext; rfl

private theorem exists_fin_interval_not_lt {n : ℕ} (e : Fin n ≃ Fin n) (i : Fin n) :
    ∃ k : Fin n, k ≤ i ∧ ¬ e k < i := by
  classical
  by_contra h
  push Not at h
  have hS : i.val + 1 ≤ n := Nat.succ_le_of_lt i.isLt
  let f : Fin (i.val + 1) → Fin i.val := fun k =>
    ⟨(e (Fin.castLE hS k)).val, by
      apply Fin.lt_def.mpr
      have hki : Fin.castLE hS k ≤ i := by
        apply Fin.le_iff_val_le_val.mpr
        change k.val ≤ i.val
        omega
      exact h (Fin.castLE hS k) hki⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hv : (f a).val = (f b).val := congrArg Fin.val hab
    have he : e (Fin.castLE hS a) = e (Fin.castLE hS b) := by
      apply Fin.ext
      exact hv
    have hab' := e.injective he
    apply Fin.ext
    simpa [Fin.castLE] using congrArg Fin.val hab'
  have hcard := Fintype.card_le_of_injective f hf
  simp at hcard
  omega

private theorem sorted_right_le_left_add {κ : Type u}
    [AddCommGroup κ] [LinearOrder κ] [IsOrderedAddMonoid κ]
    {xs ys : List κ} {t : κ}
    (hxs : List.Pairwise (· ≤ ·) xs) (hys : List.Pairwise (· ≤ ·) ys)
    (hlen : xs.length = ys.length)
    (e : Fin xs.length ≃ Fin ys.length)
    (hedge : ∀ i, |xs.get i - ys.get (e i)| ≤ t)
    (i : Fin xs.length) :
    ys.get (Fin.cast hlen i) ≤ xs.get i + t := by
  let e' : Fin xs.length ≃ Fin xs.length :=
    e.trans (finCastEquiv hlen).symm
  obtain ⟨k, hki, hnot⟩ := exists_fin_interval_not_lt e' i
  have hik : i ≤ e' k := le_of_not_gt hnot
  have hx : xs.get k ≤ xs.get i := hxs.rel_get_of_le hki
  have hyidx : Fin.cast hlen i ≤ Fin.cast hlen (e' k) := by
    apply Fin.le_iff_val_le_val.mpr
    exact Fin.le_iff_val_le_val.mp hik
  have hy : ys.get (Fin.cast hlen i) ≤ ys.get (Fin.cast hlen (e' k)) :=
    hys.rel_get_of_le hyidx
  have heq : e k = Fin.cast hlen (e' k) := by
    apply Fin.ext
    simp [e', finCastEquiv]
  have hedge' := (abs_sub_le_iff.mp (hedge k)).2
  rw [heq] at hedge'
  have hybound : ys.get (Fin.cast hlen (e' k)) ≤ xs.get k + t := by
    simpa [add_comm] using (sub_le_iff_le_add).mp hedge'
  have hx' : xs.get k + t ≤ xs.get i + t := by
    simpa [add_comm] using add_le_add_left hx t
  exact le_trans hy (le_trans hybound hx')

private theorem sorted_pairing_iff_of_sorted {κ : Type u}
    [AddCommGroup κ] [LinearOrder κ] [IsOrderedAddMonoid κ]
    (xs ys : List κ) (t : κ)
    (hxs : List.Pairwise (· ≤ ·) xs) (hys : List.Pairwise (· ≤ ·) ys)
    (hlen : xs.length = ys.length) :
    (∃ e : Fin xs.length ≃ Fin ys.length,
      ∀ i, |xs.get i - ys.get (e i)| ≤ t) ↔
    ∀ i : Fin xs.length,
      |xs.get i - ys.get (Fin.cast hlen i)| ≤ t := by
  constructor
  · rintro ⟨e, hedge⟩ i
    have hyx := sorted_right_le_left_add hys hxs hlen.symm e.symm
      (fun j => by simpa [abs_sub_comm] using hedge (e.symm j)) (Fin.cast hlen i)
    have hxy := sorted_right_le_left_add hxs hys hlen e hedge i
    have hxy' : xs.get i - ys.get (Fin.cast hlen i) ≤ t := by
      apply (sub_le_iff_le_add).2
      simpa [add_comm] using hyx
    have hyx' : ys.get (Fin.cast hlen i) - xs.get i ≤ t := by
      apply (sub_le_iff_le_add).2
      simpa [add_comm] using hxy
    exact abs_sub_le_iff.mpr ⟨hxy', hyx'⟩
  · intro hsorted
    let e : Fin xs.length ≃ Fin ys.length := finCastEquiv hlen
    refine ⟨e, ?_⟩
    intro i
    have he : e i = Fin.cast hlen i := by rfl
    simpa [he] using hsorted i

private noncomputable def permFinEquiv {α : Type u} [BEq α] [LawfulBEq α]
    {xs ys : List α} (h : xs.Perm ys) : Fin xs.length ≃ Fin ys.length :=
  Equiv.ofBijective h.idxBij ⟨h.idxBij_injective, h.idxBij_surjective⟩

private theorem perm_get {α : Type u} [BEq α] [LawfulBEq α]
    {xs ys : List α} (h : xs.Perm ys) (i : Fin xs.length) :
    ys.get (permFinEquiv h i) = xs.get i := by
  change ys.get (h.idxBij i) = xs.get i
  exact h.getElem_idxBij_eq_getElem i

/-- A threshold-bounded bijection exists exactly when the sorted positions are bounded. -/
theorem sorted_bijection_threshold_iff {κ : Type u}
    [AddCommGroup κ] [LinearOrder κ] [IsOrderedAddMonoid κ]
    (xs ys : List κ) (t : κ) (hlen : xs.length = ys.length) :
    (∃ e : Fin xs.length ≃ Fin ys.length,
      ∀ i, |xs.get i - ys.get (e i)| ≤ t) ↔
    ∀ i : Fin xs.length,
      |sortedValue xs i - sortedValue ys (Fin.cast hlen i)| ≤ t := by
  classical
  letI : BEq κ := ⟨fun a b => decide (a = b)⟩
  let sx := xs.insertionSort (· ≤ ·)
  let sy := ys.insertionSort (· ≤ ·)
  have hxs : List.Pairwise (· ≤ ·) sx := List.pairwise_insertionSort _ _
  have hys : List.Pairwise (· ≤ ·) sy := List.pairwise_insertionSort _ _
  have hpermX : sx.Perm xs := List.perm_insertionSort _ _
  have hpermY : sy.Perm ys := List.perm_insertionSort _ _
  let ex := permFinEquiv hpermX
  let ey := permFinEquiv hpermY
  have hlenSort : sx.length = sy.length := by
    simp [sx, sy, hlen]
  have htransport :
      (∃ e : Fin xs.length ≃ Fin ys.length,
        ∀ i, |xs.get i - ys.get (e i)| ≤ t) ↔
      ∃ e : Fin sx.length ≃ Fin sy.length,
        ∀ i, |sx.get i - sy.get (e i)| ≤ t := by
    constructor
    · rintro ⟨e, hedge⟩
      let eSorted := ex.trans (e.trans ey.symm)
      refine ⟨eSorted, ?_⟩
      intro i
      have hx := perm_get hpermX i
      have hy := perm_get hpermY (eSorted i)
      have heq : ey (eSorted i) = e (ex i) := by
        apply Fin.ext
        simp [eSorted]
      have hyEq : sy.get (eSorted i) = ys.get (e (ex i)) := by
        rw [← heq]
        exact hy.symm
      rw [← hx, hyEq]
      simpa [eSorted] using hedge (ex i)
    · rintro ⟨e, hedge⟩
      let eOrig := ex.symm.trans (e.trans ey)
      refine ⟨eOrig, ?_⟩
      intro i
      have hx := perm_get hpermX (ex.symm i)
      have hy := perm_get hpermY (e (ex.symm i))
      have hxEq : sx.get (ex.symm i) = xs.get i := by
        exact hx.symm.trans (congrArg xs.get (ex.apply_symm_apply i))
      have hyEq : sy.get (e (ex.symm i)) = ys.get (eOrig i) := by
        simpa [eOrig] using hy.symm
      rw [← hxEq, ← hyEq]
      simpa [eOrig] using hedge (ex.symm i)
  have hsorted := sorted_pairing_iff_of_sorted sx sy t hxs hys hlenSort
  have hxlen : sx.length = xs.length := by simp [sx]
  have hylen : sy.length = ys.length := by simp [sy]
  let cx : Fin xs.length ≃ Fin sx.length := finCastEquiv hxlen.symm
  let cy : Fin ys.length ≃ Fin sy.length := finCastEquiv hylen.symm
  constructor
  · intro h
    have hs := (htransport.mp h)
    have hb := (hsorted.mp hs)
    intro i
    have hcast : cy (Fin.cast hlen i) = Fin.cast hlenSort (cx i) := by
      apply Fin.ext
      simp [cx, cy, finCastEquiv, Fin.cast, hlenSort]
    have hleft : Fin.cast (by simp [sx]) i = cx i := by
      apply Fin.ext
      rfl
    have hright : Fin.cast (by simp [sy]) (Fin.cast hlen i) =
        Fin.cast hlenSort (cx i) := by
      apply Fin.ext
      rfl
    simpa [sortedValue, hleft, hright, sx, sy] using hb (cx i)
  · intro h
    have hb : ∀ i : Fin sx.length,
        |sx.get i - sy.get (Fin.cast hlenSort i)| ≤ t := by
      intro i
      have hcast : cy (Fin.cast hlen (cx.symm i)) =
          Fin.cast hlenSort i := by
        apply Fin.ext
        simp [cx, cy, finCastEquiv, Fin.cast, hlenSort]
      have hleft : Fin.cast (by simp [sx]) (cx.symm i) = i := by
        apply Fin.ext
        rfl
      have hright : Fin.cast (by simp [sy]) (Fin.cast hlen (cx.symm i)) =
          Fin.cast hlenSort i := by
        apply Fin.ext
        rfl
      have hi := h (cx.symm i)
      simpa [sortedValue, hleft, hright, sx, sy] using hi
    have hs := (hsorted.mpr hb)
    exact htransport.mpr hs

/-- A bijection between finite index types requires equal list lengths. -/
theorem no_bijection_of_unequal_lengths {α : Type u} {xs ys : List α}
    (hlen : xs.length ≠ ys.length) :
    ¬ Nonempty (Fin xs.length ≃ Fin ys.length) := by
  rintro ⟨e⟩
  apply hlen
  have hcard := Fintype.card_congr e
  simpa using hcard

end TDA.Persistence.ThresholdMatching
