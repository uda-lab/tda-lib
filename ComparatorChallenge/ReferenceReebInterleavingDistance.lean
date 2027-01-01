import ComparatorChallenge.ReferenceReebSmoothing

open Set CategoryTheory
open scoped NNReal ENNReal

universe v u

namespace TDA.Reeb

open OpenInterval

section Distance

variable {C : Type u} [Category.{v} C]

noncomputable def interleavingDistance (F G : OpenInterval ⥤ C) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : Nonempty (Interleaving ε F G)), (ε : ℝ≥0∞)

end Distance

end TDA.Reeb
