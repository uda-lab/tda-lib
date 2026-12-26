import TDA.Persistence.IntervalMatchingSums

/-!
# Fixtures for support matching interleavings

Each fixture below applies the public set-level matching theorem.
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence.IntervalMatching

open CategoryTheory
open scoped NNReal

variable {k : Type u} [Field k]

private theorem directedClose_Icc_endpoint_bounds (ε : ℝ≥0) {b d b' d' : ℝ}
    (hb : b' < b + (ε : ℝ)) (hd₁ : d' < d + (ε : ℝ))
    (hd₂ : d < d' + (ε : ℝ)) :
    directedClose ε (Set.Icc b d) (Set.Icc b' d') := by
  constructor
  · intro p q hpq hp hq
    simp only [Set.mem_Icc] at hp hq ⊢
    rcases hp with ⟨hpb, hpd⟩
    rcases hq with ⟨hqb, hqd⟩
    constructor
    · constructor
      · exact le_trans hpb hpq
      · linarith [hd₁]
    · constructor <;> linarith
  · intro t ht ht2
    simp only [Set.mem_Icc] at ht ht2 ⊢
    rcases ht with ⟨htb, htd⟩
    rcases ht2 with ⟨ht2b, ht2d⟩
    constructor <;> linarith [hd₂]

private theorem epsilonClose_Icc_endpoint_bounds (ε : ℝ≥0) {b d b' d' : ℝ}
    (hb₁ : b' < b + (ε : ℝ)) (hb₂ : b < b' + (ε : ℝ))
    (hd₁ : d' < d + (ε : ℝ)) (hd₂ : d < d' + (ε : ℝ)) :
    epsilonClose ε (Set.Icc b d) (Set.Icc b' d') :=
  ⟨directedClose_Icc_endpoint_bounds ε hb₁ hd₁ hd₂,
    directedClose_Icc_endpoint_bounds ε hb₂ hd₂ hd₁⟩

private theorem epsilonClose_closed_open_unit :
    epsilonClose (1 / 2 : ℝ≥0) (Set.Icc (0 : ℝ) 1) (Set.Ioc 0 1) := by
  have hhalf : (0 : ℝ) < ((1 / 2 : ℝ≥0) : ℝ) := by norm_num
  have hsum : ((1 / 2 : ℝ≥0) : ℝ) + ((1 / 2 : ℝ≥0) : ℝ) = 1 := by norm_num
  constructor
  · constructor
    · intro p q hpq hp hq
      simp only [Set.mem_Icc, Set.mem_Ioc] at hp hq ⊢
      rcases hp with ⟨hp₀, hp₁⟩
      rcases hq with ⟨hq₀, hq₁⟩
      constructor
      · constructor <;> linarith [hhalf]
      · constructor <;> linarith [hhalf]
    · intro t ht ht2
      simp only [Set.mem_Icc] at ht ht2
      simp only [Set.mem_Ioc]
      rcases ht with ⟨ht₀, ht₁⟩
      rcases ht2 with ⟨ht2₀, ht2₁⟩
      constructor <;> linarith [hhalf]
  · constructor
    · intro p q hpq hp hq
      simp only [Set.mem_Ioc, Set.mem_Icc] at hp hq ⊢
      rcases hp with ⟨hp₀, hp₁⟩
      rcases hq with ⟨hq₀, hq₁⟩
      constructor
      · constructor <;> linarith [hhalf]
      · constructor <;> linarith [hhalf]
    · intro t ht ht2
      simp only [Set.mem_Ioc] at ht ht2
      rcases ht with ⟨ht₀, ht₁⟩
      rcases ht2 with ⟨ht2₀, ht2₁⟩
      linarith [hhalf, hsum]

private theorem twoThin_Icc_of_short_width (ε : ℝ≥0) {b d : ℝ}
    (hwidth : d - b < ((ε + ε : ℝ≥0) : ℝ)) :
    twoThin ε (Set.Icc b d) := by
  intro t ht ht2
  simp only [Set.mem_Icc] at ht ht2
  have hwidth' : d - b < (ε : ℝ) + (ε : ℝ) := by
    simpa [NNReal.coe_add] using hwidth
  linarith

private def closedOpenUnitDatum :
    MatchingDatum (1 / 2 : ℝ≥0)
      (fun _ : Unit => Set.Icc (0 : ℝ) 1)
      (fun _ : Unit => Set.Ioc (0 : ℝ) 1) where
  forward _ := some ()
  backward _ := some ()
  matches_iff _ _ := by simp
  close_of_forward := by
    intro i j h
    exact epsilonClose_closed_open_unit
  thin_of_forward_none := by
    intro i h
    simp at h
  thin_of_backward_none := by
    intro j h
    simp at h

/-- A positive-radius matched pair can have different endpoint decorations. -/
noncomputable def closed_open_endpoint_fixture :
    RealInterleaving (1 / 2 : ℝ≥0)
      (AlgebraicFamily.familyModule
        (fun _ : Unit => SupportInterval.module (k := k)
          (Set.Icc (0 : ℝ) 1) Set.ordConnected_Icc))
      (AlgebraicFamily.familyModule
        (fun _ : Unit => SupportInterval.module (k := k)
          (Set.Ioc (0 : ℝ) 1) Set.ordConnected_Ioc)) :=
  realInterleaving_of_matchingDatum (1 / 2 : ℝ≥0)
    (fun _ => Set.ordConnected_Icc) (fun _ => Set.ordConnected_Ioc)
    closedOpenUnitDatum

noncomputable def boolLeftSupport : Bool → Set ℝ
  | false => Set.Icc 0 1
  | true => Set.Icc 2 (9 / 4)

noncomputable def boolRightSupport : Bool → Set ℝ
  | false => Set.Ioc 0 1
  | true => Set.Icc 4 (17 / 4)

theorem boolLeftSupport_ordConnected (i : Bool) :
    (boolLeftSupport i).OrdConnected := by
  cases i with
  | false => exact Set.ordConnected_Icc
  | true => exact Set.ordConnected_Icc

theorem boolRightSupport_ordConnected (i : Bool) :
    (boolRightSupport i).OrdConnected := by
  cases i with
  | false => exact Set.ordConnected_Ioc
  | true => exact Set.ordConnected_Icc

private def boolForward : Bool → Option Bool
  | false => some false
  | true => none

private def boolBackward : Bool → Option Bool
  | false => some false
  | true => none

private def boolMatchingDatum :
    MatchingDatum (1 / 2 : ℝ≥0) boolLeftSupport boolRightSupport where
  forward := boolForward
  backward := boolBackward
  matches_iff := by
    intro i j
    cases i <;> cases j <;> simp [boolForward, boolBackward]
  close_of_forward := by
    intro i j hij
    cases i with
    | false =>
      cases j with
      | false => exact epsilonClose_closed_open_unit
      | true => simp [boolForward] at hij
    | true => simp [boolForward] at hij
  thin_of_forward_none := by
    intro i hi
    cases i with
    | false => simp [boolForward] at hi
    | true => exact twoThin_Icc_of_short_width _ (by norm_num)
  thin_of_backward_none := by
    intro j hj
    cases j with
    | false => simp [boolBackward] at hj
    | true => exact twoThin_Icc_of_short_width _ (by norm_num)

/-- Both families contain an unmatched interval whose `2ε` transition is zero. -/
noncomputable def two_sided_unmatched_fixture :
    RealInterleaving (1 / 2 : ℝ≥0)
      (AlgebraicFamily.familyModule (fun i =>
        SupportInterval.module (k := k) (boolLeftSupport i)
          (boolLeftSupport_ordConnected i)))
      (AlgebraicFamily.familyModule (fun j =>
        SupportInterval.module (k := k) (boolRightSupport j)
          (boolRightSupport_ordConnected j))) :=
  realInterleaving_of_matchingDatum (1 / 2 : ℝ≥0)
    (by intro i; cases i <;> exact Set.ordConnected_Icc)
    (by intro j; cases j with
      | false => exact Set.ordConnected_Ioc
      | true => exact Set.ordConnected_Icc)
    boolMatchingDatum

def infiniteLeftSupport (n : ℕ) : Set ℝ :=
  Set.Icc (2 * (n : ℝ)) (2 * (n : ℝ) + 1)

noncomputable def infiniteRightSupport (n : ℕ) : Set ℝ :=
  Set.Icc (2 * (n : ℝ) + 1 / 4) (2 * (n : ℝ) + 5 / 4)

theorem infiniteLeftSupport_ordConnected (n : ℕ) :
    (infiniteLeftSupport n).OrdConnected := Set.ordConnected_Icc

theorem infiniteRightSupport_ordConnected (n : ℕ) :
    (infiniteRightSupport n).OrdConnected := Set.ordConnected_Icc

private def infiniteMatchingDatum :
    MatchingDatum (1 / 2 : ℝ≥0) infiniteLeftSupport infiniteRightSupport where
  forward n := some n
  backward n := some n
  matches_iff i j := by
    simp only [Option.some.injEq]
    exact eq_comm
  close_of_forward := by
    intro i j hij
    have h : i = j := Option.some.inj hij
    subst j
    apply epsilonClose_Icc_endpoint_bounds (1 / 2 : ℝ≥0)
    all_goals
      norm_num
      all_goals linarith
  thin_of_forward_none := by
    intro i h
    simp at h
  thin_of_backward_none := by
    intro j h
    simp at h

/-- Infinite Nat-indexed interval families are interleaved by the same datum. -/
noncomputable def infinite_family_fixture :
    RealInterleaving (1 / 2 : ℝ≥0)
      (AlgebraicFamily.familyModule (fun n =>
        SupportInterval.module (k := k) (infiniteLeftSupport n)
          (infiniteLeftSupport_ordConnected n)))
      (AlgebraicFamily.familyModule (fun n =>
        SupportInterval.module (k := k) (infiniteRightSupport n)
          (infiniteRightSupport_ordConnected n))) :=
  realInterleaving_of_matchingDatum (1 / 2 : ℝ≥0)
    (fun _ => Set.ordConnected_Icc) (fun _ => Set.ordConnected_Icc)
    infiniteMatchingDatum

end TDA.Persistence.IntervalMatching
