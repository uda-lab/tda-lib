import TDA.Stability.FlowInterleaving
import Mathlib.Basic.ENNReal.Operations

/-!
# The extended interleaving distance over a strong flow

`T.interleavingDist X Y` is the infimum, in `ℝ≥0∞`, of the parameters `ε : ℝ≥0` admitting an
`ε`-interleaving of `X` and `Y` over the strong flow `T`. The infimum of the empty set is `⊤`,
and the infimum need not be attained. The distance is symmetric, vanishes on isomorphic
objects, satisfies the triangle inequality (including infinite summands) and is invariant under
isomorphisms; it vanishes exactly when interleavings exist at every positive parameter. Zero
distance is kept apart from the existence of a `0`-interleaving
(`Interleaving.zeroEquivIso`). No `EDist`, `PseudoEMetricSpace` or `MetricSpace` instance is
installed. See `docs/math/stability-flow.md`.
-/

open CategoryTheory
open scoped NNReal ENNReal

universe v u

namespace TDA.Stability

namespace Flow

variable {C : Type u} [Category.{v} C] (T : Flow C) {X Y Z X' Y' : C}

/-- The extended interleaving distance: the infimum of the parameters admitting an
interleaving. -/
noncomputable def interleavingDist (X Y : C) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : Nonempty (T.Interleaving ε X Y)), (ε : ℝ≥0∞)

variable {T}

/-- Any witness bounds the distance. -/
theorem interleavingDist_le_of_nonempty {ε : ℝ≥0} (h : Nonempty (T.Interleaving ε X Y)) :
    T.interleavingDist X Y ≤ ε :=
  iInf₂_le ε h

/-- An explicit interleaving bounds the distance by its parameter. -/
theorem Interleaving.interleavingDist_le {ε : ℝ≥0} (i : T.Interleaving ε X Y) :
    T.interleavingDist X Y ≤ ε :=
  interleavingDist_le_of_nonempty ⟨i⟩

/-- Lower bounds of the distance are the lower bounds of the admissible parameters. -/
theorem le_interleavingDist_iff {r : ℝ≥0∞} :
    r ≤ T.interleavingDist X Y ↔ ∀ ε : ℝ≥0, Nonempty (T.Interleaving ε X Y) → r ≤ ε :=
  le_iInf₂_iff

/-- Approximation from above at any extended bound, including `0` and `⊤`. -/
theorem interleavingDist_lt_iff {r : ℝ≥0∞} :
    T.interleavingDist X Y < r ↔
      ∃ ε : ℝ≥0, (ε : ℝ≥0∞) < r ∧ Nonempty (T.Interleaving ε X Y) := by
  simp only [interleavingDist, iInf_lt_iff, exists_prop]
  exact exists_congr fun _ => and_comm

/-- The distance is `⊤` exactly when no parameter admits an interleaving. -/
theorem interleavingDist_eq_top_iff :
    T.interleavingDist X Y = ⊤ ↔ ∀ ε : ℝ≥0, IsEmpty (T.Interleaving ε X Y) := by
  simp only [interleavingDist, iInf_eq_top, ENNReal.coe_ne_top, imp_false, not_nonempty_iff]

/-- A `0`-interleaving gives distance `0`. -/
theorem Interleaving.interleavingDist_eq_zero (i : T.Interleaving 0 X Y) :
    T.interleavingDist X Y = 0 :=
  nonpos_iff_eq_zero.1 (by simpa using i.interleavingDist_le)

variable (T) in
theorem interleavingDist_self (X : C) : T.interleavingDist X X = 0 :=
  (Interleaving.refl T 0 X).interleavingDist_eq_zero

theorem interleavingDist_eq_zero_of_iso (e : X ≅ Y) : T.interleavingDist X Y = 0 :=
  (Interleaving.ofIso e).interleavingDist_eq_zero

variable (T) in
theorem interleavingDist_comm (X Y : C) : T.interleavingDist X Y = T.interleavingDist Y X :=
  le_antisymm (le_iInf₂ fun _ ⟨i⟩ => i.symm.interleavingDist_le)
    (le_iInf₂ fun _ ⟨i⟩ => i.symm.interleavingDist_le)

variable (T) in
/-- The triangle inequality, also for empty witness sets and infinite summands. -/
theorem interleavingDist_triangle (X Y Z : C) :
    T.interleavingDist X Z ≤ T.interleavingDist X Y + T.interleavingDist Y Z := by
  apply ENNReal.le_iInf₂_add_iInf₂
  intro ε hi δ hj
  obtain ⟨i⟩ := hi
  obtain ⟨j⟩ := hj
  simpa only [ENNReal.coe_add] using (i.trans j).interleavingDist_le

/-- Isomorphisms of both arguments preserve the distance. -/
theorem interleavingDist_congr (e : X ≅ X') (d : Y ≅ Y') :
    T.interleavingDist X Y = T.interleavingDist X' Y' :=
  le_antisymm (le_iInf₂ fun _ ⟨i⟩ => (i.congr e.symm d.symm).interleavingDist_le)
    (le_iInf₂ fun _ ⟨i⟩ => (i.congr e d).interleavingDist_le)

/-- Zero distance means interleavings at every positive parameter, without attainment. -/
theorem interleavingDist_eq_zero_iff :
    T.interleavingDist X Y = 0 ↔ ∀ ε : ℝ≥0, 0 < ε → Nonempty (T.Interleaving ε X Y) := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, ⟨i⟩⟩ := interleavingDist_lt_iff.1 (h.trans_lt (ENNReal.coe_pos.2 hε))
    exact ⟨i.mono (ENNReal.coe_lt_coe.1 hδ).le⟩
  · intro h
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    simpa using interleavingDist_le_of_nonempty (h ε hε)

end Flow

end TDA.Stability
