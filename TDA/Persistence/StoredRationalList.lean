import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Nodup
import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace TDA.Persistence.StoredRational

variable {α : Type}

/-- Pass a natural number to a continuation after exposing its numeral. -/
def withNat (n : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn (n + 1) (f 0) f

/-- `withNat` applies its continuation to the input natural number. -/
theorem withNat_eq (n : ℕ) (f : ℕ → α) : withNat n f = f n := rfl

/-- Pass the normalized numerator and denominator of a rational to the next computation. -/
def withRat (q : ℚ) (f : ℚ → α) : α :=
  match q.num with
  | .ofNat n => withNat n fun a => withNat q.den fun d => f (mkRat (.ofNat a) d)
  | .negSucc n => withNat n fun a => withNat q.den fun d => f (mkRat (.negSucc a) d)

/-- `withRat` applies its continuation to the input rational number. -/
theorem withRat_eq (q : ℚ) (f : ℚ → α) : withRat q f = f q := by
  unfold withRat
  split <;> rename_i n h <;> simp only [withNat_eq, ← h, Rat.mkRat_self]

private def intKey : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

/-- A natural key for exact rational equality. -/
def key (q : ℚ) : ℕ := Nat.pair (intKey q.num) q.den

/-- Exact rational keys distinguish rational numbers. -/
theorem key_injective : Function.Injective key := by
  intro a b h
  have ⟨hn, hd⟩ := Nat.pair_eq_pair.mp h
  refine Rat.ext ?_ hd
  generalize a.num = m, b.num = n at hn ⊢
  cases m <;> cases n <;>
    simp only [intKey, Int.ofNat.injEq, Int.negSucc.injEq, reduceCtorEq] at hn ⊢ <;> omega

private inductive Tree (α : Type) where
  | nil
  | node (x : α) (l r : Tree α)

namespace Tree

private def insert (k : α → ℕ) (a : α) (n : ℕ) : Tree α → Tree α
  | .nil => .node a .nil .nil
  | .node x l r =>
    bif n == k x then .node x l r
    else bif Nat.ble n (k x) then .node x (insert k a n l) r
    else .node x l (insert k a n r)

private def entries : Tree α → List α → List α
  | .nil, acc => acc
  | .node x l r, acc => entries l (x :: entries r acc)

private theorem entries_append (t : Tree α) (xs : List α) :
    t.entries xs = t.entries [] ++ xs := by
  induction t generalizing xs with
  | nil => rfl
  | node x l r ihl ihr =>
    rw [entries, entries, ihl, ihl (x :: r.entries []), ihr, List.append_assoc,
      List.cons_append]

private theorem entries_node (x : α) (l r : Tree α) :
    (node x l r).entries [] = l.entries [] ++ x :: r.entries [] :=
  entries_append l _

private theorem mem_insert (k : α → ℕ) (hk : Function.Injective k) (a y : α) (t : Tree α) :
    y ∈ (t.insert k a (k a)).entries [] ↔ y = a ∨ y ∈ t.entries [] := by
  induction t with
  | nil => simp [insert, entries]
  | node x l r ihl ihr =>
    by_cases he : k a = k x
    · have ha := hk he
      subst a
      simp [insert, entries_node]
      tauto
    · simp only [insert, beq_eq_false_iff_ne.mpr he, Bool.cond_false]
      cases Nat.ble (k a) (k x) <;>
        simp only [Bool.cond_true, Bool.cond_false, entries_node, List.mem_append,
          List.mem_cons, ihl, ihr] <;>
        tauto

private inductive Ordered (k : α → ℕ) : Tree α → Prop where
  | nil : Ordered k .nil
  | node {x : α} {l r : Tree α} (hl : Ordered k l) (hr : Ordered k r)
      (lo : ∀ y ∈ l.entries [], k y < k x)
      (hi : ∀ y ∈ r.entries [], k x < k y) : Ordered k (.node x l r)

private theorem ordered_insert (k : α → ℕ) (hk : Function.Injective k)
    (a : α) {t : Tree α} (h : Ordered k t) :
    Ordered k (t.insert k a (k a)) := by
  induction h with
  | nil => exact .node .nil .nil (by simp [entries]) (by simp [entries])
  | @node x l r hl hr lo hi ihl ihr =>
    by_cases he : k a = k x
    · rw [insert, he, beq_self_eq_true, Bool.cond_true]
      exact .node hl hr lo hi
    · rw [insert, beq_eq_false_iff_ne.mpr he, Bool.cond_false]
      cases hb : Nat.ble (k a) (k x) with
      | true =>
        refine .node ihl hr ?_ hi
        intro y hy
        rcases (mem_insert k hk _ _ _).mp hy with rfl | hy
        · exact lt_of_le_of_ne (Nat.le_of_ble_eq_true hb) he
        · exact lo y hy
      | false =>
        refine .node hl ihr lo ?_
        intro y hy
        rcases (mem_insert k hk _ _ _).mp hy with rfl | hy
        · exact lt_of_not_ge (fun h => Bool.false_ne_true (hb.symm.trans (Nat.ble_eq.mpr h)))
        · exact hi y hy

private theorem nodup_entries (k : α → ℕ) {t : Tree α} (h : Ordered k t) :
    (t.entries []).Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @node x l r hl hr lo hi ihl ihr =>
    rw [entries_node, List.nodup_append, List.nodup_cons]
    refine ⟨ihl, ⟨fun h => (lt_irrefl _ (hi _ h)), ihr⟩, ?_⟩
    rintro y hy _ hy' rfl
    rcases List.mem_cons.mp hy' with rfl | hy'
    · exact lt_irrefl _ (lo _ hy)
    · exact (not_lt_of_ge (lo _ hy).le) (hi _ hy')

end Tree

/-- Deduplicate by an injective natural key and list entries in key order. -/
def distinct (k : α → ℕ) (xs : List α) : List α :=
  (xs.foldl (fun t a => withNat (k a) (t.insert k a)) Tree.nil).entries []

/-- For an injective key, `distinct` is nodup and has exactly the membership of `xs`. -/
theorem distinct_spec (k : α → ℕ) (hk : Function.Injective k) (xs : List α) :
    (distinct k xs).Nodup ∧ ∀ a, a ∈ distinct k xs ↔ a ∈ xs := by
  suffices ∀ t : Tree α, t.Ordered k →
      let u := xs.foldl (fun t a => withNat (k a) (t.insert k a)) t
      u.Ordered k ∧ ∀ y, y ∈ u.entries [] ↔ y ∈ xs ∨ y ∈ t.entries [] by
    obtain ⟨ho, hm⟩ := this .nil .nil
    exact ⟨Tree.nodup_entries k ho, by simpa [distinct, Tree.entries] using hm⟩
  induction xs with
  | nil => intro t ht; exact ⟨ht, by simp⟩
  | cons a xs ih =>
    intro t ht
    obtain ⟨ho, hm⟩ := ih _ (Tree.ordered_insert k hk a ht)
    refine ⟨ho, ?_⟩
    intro y
    rw [List.foldl_cons, withNat_eq, hm, Tree.mem_insert k hk, List.mem_cons]
    tauto

end TDA.Persistence.StoredRational
