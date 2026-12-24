import Mathlib.Basic.Real.Basic

/-!
# Axiom audit smoke test

The permanent `placeholder_add_zero` theorem exercises the live axiom audit and coverage guard.
-/

namespace TDA

/-- Placeholder pinned in the axiom audit. Stating it over `ℝ` makes its
axiom closure the kernel trio (`propext`, `Classical.choice`, `Quot.sound`), so the
audit's allowlist path is tested rather than only the "no axioms" path. -/
theorem placeholder_add_zero (x : ℝ) : x + 0 = x := add_zero x

end TDA
