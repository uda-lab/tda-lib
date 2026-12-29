import TDA.Persistence.Morse.Optimal.Count

/-!
# Fixtures for pair counts of acyclic matchings

The empty complexes on `Fin 0` and `Fin 2`, one isolated vertex, a single segment, the filled
triangle and the three-edge loop. On the empty complexes no relation has a pair. On the
complexes with a supported vertex the upper bounds apply `pairs_eq_lowerCount`,
`lowerCount_zero_add_one_le` and `lowerCount_one_add_missed`, and the positive lower bounds
exhibit acyclic matchings with an explicit topological rank. The filled triangle reaches three
pairs but not four, the loop two but not three, the segment one but not two, and the isolated
vertex and the empty complexes reach only zero.
-/

set_option autoImplicit false

open TDA.Simplicial TDA.Persistence.Morse TDA.Persistence.Morse.Optimal

namespace TDA.Persistence.Morse.Optimal.CountExamples

/-! ### Two consequences of the count theorems -/

private theorem pairs_add_one_le {k : ℕ} (C : FiniteComplex k) (R : Rel C)
    (hd : ∀ s ∈ C.faces, s.card ≤ 3) (hR : IsAcyclicMatching R)
    (hv : Nonempty (Face C.toPre 0)) :
    pairs C R + 1 ≤ Nat.card (Face C.toPre 0) + Nat.card (Face C.toPre 2) := by
  have h0 := pairs_eq_lowerCount C R hd hR.1
  have h1 := lowerCount_zero_add_one_le C R hR hv
  have h2 := lowerCount_one_add_missed C R hR.1
  omega

private theorem not_reaches_of_le {k : ℕ} (C : FiniteComplex k) (b : ℕ)
    (hd : ∀ s ∈ C.faces, s.card ≤ 3) (hv : Nonempty (Face C.toPre 0))
    (hb : Nat.card (Face C.toPre 0) + Nat.card (Face C.toPre 2) ≤ b) : ¬ reaches C b := by
  rintro ⟨R, hR, hbR⟩
  have := pairs_add_one_le C R hd hR hv
  omega

/-! ### Matchings listed by their pairs of faces -/

/-- The relation pairing exactly the listed faces. -/
private def listRel {k : ℕ} (C : FiniteComplex k)
    (L : Finset (Finset (Fin k) × Finset (Fin k))) : Rel C :=
  fun σ τ => (σ.val, τ.val) ∈ L

private theorem listRel_reaches {k : ℕ} (C : FiniteComplex k)
    (L : Finset (Finset (Fin k) × Finset (Fin k))) (rk : Finset (Fin k) → ℕ) (b : ℕ)
    (hb : b ≤ L.card)
    (hmem : ∀ p ∈ L, p.1 ∈ C.faces ∧ p.2 ∈ C.faces)
    (hcov : ∀ p ∈ L, p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1)
    (hlow : ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 → p.2 = q.2)
    (hup : ∀ p ∈ L, ∀ q ∈ L, p.2 = q.2 → p.1 = q.1)
    (hdis : ∀ p ∈ L, ∀ q ∈ L, p.2 ≠ q.1)
    (hrank : ∀ s ∈ C.faces, ∀ t ∈ C.faces,
      (t ⊆ s ∧ s.card = t.card + 1 ∧ (t, s) ∉ L → rk s < rk t) ∧
        ((s, t) ∈ L → rk s < rk t)) :
    reaches C b := by
  refine ⟨listRel C L, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro σ τ h
    exact covBy_iff_subset_card.mpr (hcov _ h)
  · intro σ τ τ' h h'
    exact Subtype.ext (hlow _ h _ h' rfl)
  · intro σ σ' τ h h'
    exact Subtype.ext (hup _ h _ h' rfl)
  · intro σ τ ρ h h'
    exact hdis _ h _ h' rfl
  · refine IsTopologicalRank.isAcyclic (rank := fun σ => rk σ.val) ?_
    rintro u v (⟨hc, hn⟩ | hm)
    · obtain ⟨hsub, hcard⟩ := covBy_iff_subset_card.mp hc
      exact (hrank u.val ((C.mem_toPre _).mp u.property) v.val
        ((C.mem_toPre _).mp v.property)).1 ⟨hsub, hcard, hn⟩
    · exact (hrank u.val ((C.mem_toPre _).mp u.property) v.val
        ((C.mem_toPre _).mp v.property)).2 hm
  · let g : {x // x ∈ L} → {p : FaceOf C × FaceOf C // listRel C L p.1 p.2} :=
      fun x => ⟨(⟨x.val.1, (C.mem_toPre _).mpr (hmem _ x.property).1⟩,
        ⟨x.val.2, (C.mem_toPre _).mpr (hmem _ x.property).2⟩), x.property⟩
    have hg : Function.Injective g := by
      rintro ⟨⟨a, b⟩, hx⟩ ⟨⟨a', b'⟩, hx'⟩ h
      have h1 : a = a' := congrArg (fun p => p.1.1.val) h
      have h2 : b = b' := congrArg (fun p => p.1.2.val) h
      subst h1
      subst h2
      rfl
    have := Nat.card_le_card_of_injective g hg
    rw [Nat.card_eq_fintype_card (α := {x // x ∈ L}), Fintype.card_coe] at this
    exact hb.trans this

/-! ### Empty complexes -/

/-- The empty complex on `Fin 0`. -/
def emptyZero : FiniteComplex 0 where
  faces := ∅
  nonempty := by simp
  downClosed := by simp

/-- The empty complex on `Fin 2`: two ambient labels and no supported vertex. -/
def emptyTwo : FiniteComplex 2 where
  faces := ∅
  nonempty := by simp
  downClosed := by simp

private theorem pairs_eq_zero_of_faces_empty {k : ℕ} (C : FiniteComplex k)
    (h : C.faces = ∅) (R : Rel C) : pairs C R = 0 := by
  have : IsEmpty {p : FaceOf C × FaceOf C // R p.1 p.2} := ⟨fun p => by
    have hm : p.1.1.val ∈ C.faces := (C.mem_toPre _).mp p.1.1.property
    rw [h] at hm
    exact Finset.notMem_empty _ hm⟩
  exact Nat.card_of_isEmpty

private theorem reaches_iff_of_faces_empty {k : ℕ} (C : FiniteComplex k)
    (h : C.faces = ∅) (b : ℕ) : reaches C b ↔ b = 0 := by
  constructor
  · rintro ⟨R, -, hb⟩
    rw [pairs_eq_zero_of_faces_empty C h R] at hb
    omega
  · rintro rfl
    exact ⟨fun _ _ => False, isAcyclicMatching_empty, Nat.zero_le _⟩

/-- The empty complex on `Fin 0` reaches exactly zero pairs. -/
theorem emptyZero_reaches_iff (b : ℕ) : reaches emptyZero b ↔ b = 0 :=
  reaches_iff_of_faces_empty emptyZero rfl b

/-- The empty complex on `Fin 2` reaches exactly zero pairs, although it has ambient labels. -/
theorem emptyTwo_reaches_iff (b : ℕ) : reaches emptyTwo b ↔ b = 0 :=
  reaches_iff_of_faces_empty emptyTwo rfl b

/-- The empty complex on `Fin 2` has no supported vertex. -/
theorem emptyTwo_card_vertices : Nat.card (Face emptyTwo.toPre 0) = 0 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-! ### One isolated vertex -/

/-- One vertex on `Fin 1`. -/
def point : FiniteComplex 1 where
  faces := {{0}}
  nonempty := by decide
  downClosed := by decide

/-- The isolated vertex reaches zero pairs. -/
theorem point_reaches_zero : reaches point 0 :=
  ⟨fun _ _ => False, isAcyclicMatching_empty, Nat.zero_le _⟩

/-- The isolated vertex reaches no pair. -/
theorem point_not_reaches_one : ¬ reaches point 1 := by
  apply not_reaches_of_le point 1 (by decide) ⟨⟨{0}, by decide, by decide⟩⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-! ### One segment -/

/-- The segment `{0, 1}` on `Fin 2`. -/
def segment : FiniteComplex 2 where
  faces := {{0}, {1}, {0, 1}}
  nonempty := by decide
  downClosed := by decide

/-- The segment reaches one pair. -/
theorem segment_reaches_one : reaches segment 1 :=
  listRel_reaches segment {({0}, {0, 1})}
    (fun s => if s = {0} then 0 else if s = {0, 1} then 1 else 2) 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The segment reaches no second pair. -/
theorem segment_not_reaches_two : ¬ reaches segment 2 := by
  apply not_reaches_of_le segment 2 (by decide) ⟨⟨{0}, by decide, by decide⟩⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- A matching attaining one pair on the segment leaves exactly one critical face. -/
example :
    ∃ R : Rel segment, IsAcyclicMatching R ∧ pairs segment R = 1 ∧
      Nat.card {σ : FaceOf segment // (¬ ∃ τ, R σ τ) ∧ ¬ ∃ τ, R τ σ} = 1 := by
  obtain ⟨R, hR, hlower⟩ := segment_reaches_one
  have hupper : pairs segment R < 2 := by
    by_contra! h
    exact segment_not_reaches_two ⟨R, hR, h⟩
  have hfaces : Nat.card (FaceOf segment) = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hcount := critical_add_two_mul_pairs segment R hR.1
  rw [hfaces] at hcount
  exact ⟨R, hR, by omega, by omega⟩

/-! ### The filled triangle and the three-edge loop -/

/-- The filled triangle on `Fin 3`. -/
def triangle : FiniteComplex 3 where
  faces := {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}
  nonempty := by decide
  downClosed := by decide

/-- The three-edge loop on `Fin 3`, without the triangle. -/
def loop : FiniteComplex 3 where
  faces := {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}
  nonempty := by decide
  downClosed := by decide

/-- The filled triangle reaches three pairs: `0 → 01`, `1 → 12` and `02 → 012`. -/
theorem triangle_reaches_three : reaches triangle 3 :=
  listRel_reaches triangle {({0}, {0, 1}), ({1}, {1, 2}), ({0, 2}, {0, 1, 2})}
    (fun s => if s = {0, 2} then 0 else if s = {0, 1, 2} then 1 else if s = {0} then 2
      else if s = {0, 1} then 3 else if s = {1} then 4 else if s = {1, 2} then 5 else 6) 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The filled triangle reaches no fourth pair. -/
theorem triangle_not_reaches_four : ¬ reaches triangle 4 := by
  apply not_reaches_of_le triangle 4 (by decide) ⟨⟨{0}, by decide, by decide⟩⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- The empty matching misses the single triangle. -/
theorem triangle_empty_missed : missed triangle (fun _ _ => False) = 1 := by
  have h := lowerCount_one_add_missed triangle (fun _ _ => False) isAcyclicMatching_empty.1
  have h0 : lowerCount triangle (fun _ _ => False) 1 = 0 := by
    unfold lowerCount
    have : IsEmpty {p : FaceOf triangle × FaceOf triangle // False ∧ p.1.val.card = 1 + 1} :=
      ⟨fun p => p.property.1⟩
    exact Nat.card_of_isEmpty
  rw [h0, Nat.card_eq_fintype_card] at h
  have h1 : Fintype.card (Face triangle.toPre 2) = 1 := by decide
  omega

/-- The loop reaches two vertex–edge pairs: `0 → 01` and `1 → 12`. -/
theorem loop_reaches_two : reaches loop 2 :=
  listRel_reaches loop {({0}, {0, 1}), ({1}, {1, 2})}
    (fun s => if s = {0, 2} then 0 else if s = {0} then 1 else if s = {0, 1} then 2
      else if s = {1} then 3 else if s = {1, 2} then 4 else 5) 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The loop reaches no third pair. -/
theorem loop_not_reaches_three : ¬ reaches loop 3 := by
  apply not_reaches_of_le loop 3 (by decide) ⟨⟨{0}, by decide, by decide⟩⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

end TDA.Persistence.Morse.Optimal.CountExamples
