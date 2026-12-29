import TDA.Persistence.RationalPresentationInput
import TDA.Persistence.CoordinateShift

/-!
# Finite interleaving certificates for validated presentations

For validated rationally graded `F₂` presentations `X` and `Y`, the matrix `D X` has the
generator occurrences of `X` as rows and its relation occurrences as columns; it is the
transpose of the stored coefficients, whose rows are relations. All certificate matrices act
on columns: the column of a source occurrence lists its image in the target occurrences.

`ValidAt ε X Y w` asks that `A` and `B` lift generators across the shift by `ε`, that `U` and
`V` lift relations across the same shift, and that `H` and `K` express the doubled-shift
identities `B * A + 1` and `A * B + 1` through relations available at the doubled shift. Every
occurrence keeps its own index, so empty, repeated and non-square inputs are allowed.
-/

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput CoordinateShift
open scoped NNReal Matrix

/-- The coefficient field `F₂`. -/
abbrev F := ZMod 2

/-- Real grades in two coordinates. -/
abbrev Grade := Fin 2 → ℝ

/-- The generator occurrences of a validated presentation. -/
abbrev G (X : ValidatedPresentation) := Fin X.raw.generatorCount

/-- The relation occurrences of a validated presentation. -/
abbrev R (X : ValidatedPresentation) := Fin X.raw.relationCount

/-- The real grade of each generator occurrence. -/
def gen (X : ValidatedPresentation) : G X → Grade :=
  X.toMatrixPresentation.generatorGrade

/-- The real grade of each relation occurrence. -/
def rel (X : ValidatedPresentation) : R X → Grade :=
  X.toMatrixPresentation.relationGrade

/-- The relation matrix with generator rows and relation columns. -/
def D (X : ValidatedPresentation) : Matrix (G X) (R X) F :=
  X.raw.coefficientsᵀ

/-- Every nonzero entry in column `j` and row `i` has target grade `t i` at most the source
grade `s j` translated by `ε` in both coordinates. -/
def fits {α β : Type} (ε : ℝ≥0) (s : α → Grade) (t : β → Grade)
    (A : Matrix β α F) : Prop :=
  ∀ i j, A i j ≠ 0 → t i ≤ translation ε (s j)

/-- The six matrices of a finite interleaving certificate from `X` to `Y`. -/
structure Cert (X Y : ValidatedPresentation) where
  /-- Generator lift from `X` to `Y`. -/
  A : Matrix (G Y) (G X) F
  /-- Generator lift from `Y` to `X`. -/
  B : Matrix (G X) (G Y) F
  /-- Relation lift from `X` to `Y`. -/
  U : Matrix (R Y) (R X) F
  /-- Relation lift from `Y` to `X`. -/
  V : Matrix (R X) (R Y) F
  /-- Relations of `X` witnessing `B * A + 1` at the doubled shift. -/
  H : Matrix (R X) (G X) F
  /-- Relations of `Y` witnessing `A * B + 1` at the doubled shift. -/
  K : Matrix (R Y) (G Y) F

/-- The six support masks and the four matrix equations of a certificate at shift `ε`. -/
def ValidAt (ε : ℝ≥0) (X Y : ValidatedPresentation) (w : Cert X Y) : Prop :=
  fits ε (gen X) (gen Y) w.A ∧ fits ε (gen Y) (gen X) w.B ∧
    fits ε (rel X) (rel Y) w.U ∧ fits ε (rel Y) (rel X) w.V ∧
    fits (ε + ε) (gen X) (rel X) w.H ∧ fits (ε + ε) (gen Y) (rel Y) w.K ∧
    w.A * D X = D Y * w.U ∧ w.B * D Y = D X * w.V ∧
    w.B * w.A + 1 = D X * w.H ∧ w.A * w.B + 1 = D Y * w.K

variable {ε : ℝ≥0} {X Y : ValidatedPresentation} {w : Cert X Y}

/-- The ten conditions assemble a valid certificate. -/
theorem ValidAt.intro (hA : fits ε (gen X) (gen Y) w.A) (hB : fits ε (gen Y) (gen X) w.B)
    (hU : fits ε (rel X) (rel Y) w.U) (hV : fits ε (rel Y) (rel X) w.V)
    (hH : fits (ε + ε) (gen X) (rel X) w.H) (hK : fits (ε + ε) (gen Y) (rel Y) w.K)
    (hAD : w.A * D X = D Y * w.U) (hBD : w.B * D Y = D X * w.V)
    (hBA : w.B * w.A + 1 = D X * w.H) (hAB : w.A * w.B + 1 = D Y * w.K) :
    ValidAt ε X Y w :=
  ⟨hA, hB, hU, hV, hH, hK, hAD, hBD, hBA, hAB⟩

/-- The generator map from `X` to `Y` fits the shift `ε`. -/
theorem ValidAt.fits_A (h : ValidAt ε X Y w) : fits ε (gen X) (gen Y) w.A := h.1

/-- The generator map from `Y` to `X` fits the shift `ε`. -/
theorem ValidAt.fits_B (h : ValidAt ε X Y w) : fits ε (gen Y) (gen X) w.B := h.2.1

/-- The relation map from `X` to `Y` fits the shift `ε`. -/
theorem ValidAt.fits_U (h : ValidAt ε X Y w) : fits ε (rel X) (rel Y) w.U := h.2.2.1

/-- The relation map from `Y` to `X` fits the shift `ε`. -/
theorem ValidAt.fits_V (h : ValidAt ε X Y w) : fits ε (rel Y) (rel X) w.V := h.2.2.2.1

/-- The correction from generators to relations of `X` fits the shift `ε + ε`. -/
theorem ValidAt.fits_H (h : ValidAt ε X Y w) : fits (ε + ε) (gen X) (rel X) w.H :=
  h.2.2.2.2.1

/-- The correction from generators to relations of `Y` fits the shift `ε + ε`. -/
theorem ValidAt.fits_K (h : ValidAt ε X Y w) : fits (ε + ε) (gen Y) (rel Y) w.K :=
  h.2.2.2.2.2.1

/-- The forward generator and relation maps commute with the presentation matrices. -/
theorem ValidAt.A_mul_D (h : ValidAt ε X Y w) : w.A * D X = D Y * w.U :=
  h.2.2.2.2.2.2.1

/-- The reverse generator and relation maps commute with the presentation matrices. -/
theorem ValidAt.B_mul_D (h : ValidAt ε X Y w) : w.B * D Y = D X * w.V :=
  h.2.2.2.2.2.2.2.1

/-- On `X`, the round trip plus the identity factors as `D X * w.H`. -/
theorem ValidAt.B_mul_A_add_one (h : ValidAt ε X Y w) : w.B * w.A + 1 = D X * w.H :=
  h.2.2.2.2.2.2.2.2.1

/-- On `Y`, the round trip plus the identity factors as `D Y * w.K`. -/
theorem ValidAt.A_mul_B_add_one (h : ValidAt ε X Y w) : w.A * w.B + 1 = D Y * w.K :=
  h.2.2.2.2.2.2.2.2.2

/-- The certificate in the opposite direction: exchange `A`/`B`, `U`/`V` and `H`/`K`. -/
def Cert.swap (w : Cert X Y) : Cert Y X where
  A := w.B
  B := w.A
  U := w.V
  V := w.U
  H := w.K
  K := w.H

@[simp] theorem Cert.swap_swap (w : Cert X Y) : w.swap.swap = w := rfl

/-- A valid certificate stays valid after exchanging its two presentations. -/
theorem ValidAt.swap (h : ValidAt ε X Y w) : ValidAt ε Y X w.swap :=
  ⟨h.fits_B, h.fits_A, h.fits_V, h.fits_U, h.fits_K, h.fits_H, h.B_mul_D, h.A_mul_D,
    h.A_mul_B_add_one, h.B_mul_A_add_one⟩

end TDA.Persistence.InterleavingComplexity
