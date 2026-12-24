import TDA.Persistence.InterleavingComplexity.Equivalence
import TDA.Persistence.InterleavingComplexity.CheckEncoding

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput TDA.Persistence.CoordinateShift
open scoped NNReal Matrix

private def allFin {n : ℕ} (f : Fin n → Bool) : Bool :=
  (List.finRange n).all f

@[simp] private theorem allFin_eq_true {n : ℕ} (f : Fin n → Bool) :
    allFin f = true ↔ ∀ i, f i = true :=
  List.all_eq_true.trans ⟨fun h i => h i (List.mem_finRange i), fun h i _ => h i⟩

private def checkFits {m n : ℕ} (δ : ℕ) (s : Fin m → Fin 2 → ℚ)
    (t : Fin n → Fin 2 → ℚ) (A : Matrix (Fin n) (Fin m) F) : Bool :=
  allFin fun i => allFin fun j => allFin fun c =>
    decide (A i j = 0 ∨ t i c ≤ s j c + δ)

@[simp] private theorem checkFits_eq_true {m n : ℕ} (δ : ℕ) (s : Fin m → Fin 2 → ℚ)
    (t : Fin n → Fin 2 → ℚ) (A : Matrix (Fin n) (Fin m) F) :
    checkFits δ s t A = true ↔
      fits (δ : ℝ≥0) (fun j c => (s j c : ℝ)) (fun i c => (t i c : ℝ)) A := by
  simp only [checkFits, allFin_eq_true, decide_eq_true_eq, fits, Pi.le_def,
    translation_apply, NNReal.coe_natCast]
  have cast_le (i : Fin n) (j : Fin m) (c : Fin 2) :
      t i c ≤ s j c + δ ↔ (t i c : ℝ) ≤ (s j c : ℝ) + δ := by
    rw [← Rat.cast_le (K := ℝ), Rat.cast_add, Rat.cast_natCast]
  constructor
  · intro h i j hn c
    exact (cast_le i j c).mp ((h i j c).resolve_left hn)
  · intro h i j c
    by_cases hz : A i j = 0
    · exact Or.inl hz
    · exact Or.inr ((cast_le i j c).mpr (h i j hz c))

private def checkMatrix {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F) : Bool :=
  allFin fun i => allFin fun j => decide (A i j = B i j)

@[simp] private theorem checkMatrix_eq_true {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F) :
    checkMatrix A B = true ↔ A = B := by
  simp only [checkMatrix, allFin_eq_true, decide_eq_true_eq]
  exact Matrix.ext_iff

private def checkCert (X Y : ValidatedPresentation) (c : Cert X Y) : Bool :=
  checkFits 1 X.raw.generatorGrade Y.raw.generatorGrade c.A &&
    checkFits 1 Y.raw.generatorGrade X.raw.generatorGrade c.B &&
    checkFits 1 X.raw.relationGrade Y.raw.relationGrade c.U &&
    checkFits 1 Y.raw.relationGrade X.raw.relationGrade c.V &&
    checkFits 2 X.raw.generatorGrade X.raw.relationGrade c.H &&
    checkFits 2 Y.raw.generatorGrade Y.raw.relationGrade c.K &&
    checkMatrix (c.A * D X) (D Y * c.U) &&
    checkMatrix (c.B * D Y) (D X * c.V) &&
    checkMatrix (c.B * c.A + 1) (D X * c.H) &&
    checkMatrix (c.A * c.B + 1) (D Y * c.K)

private theorem checkCert_eq_true (X Y : ValidatedPresentation) (c : Cert X Y) :
    checkCert X Y c = true ↔ ValidAt 1 X Y c := by
  simp [checkCert, ValidAt, gen, rel, ValidatedPresentation.toMatrixPresentation, and_assoc,
    one_add_one_eq_two]

/-- Validate the input and check a bit certificate at coordinate shift one. -/
def checkOne (I : RawInput) (w : List Bool) : Bool :=
  match validateInput I with
  | .error _ => false
  | .ok J =>
    if h : w.length = bits J.left J.right then checkCert J.left J.right (decode J.left J.right w h)
    else false

/-- The raw input has valid support and its presented modules are one-interleaved. -/
def oneYes (I : RawInput) : Prop :=
  ∃ J : ValidatedInput, validateInput I = .ok J ∧
    Nonempty (CoordinateInterleaving 1 J.left.presentedModule J.right.presentedModule)

/-- A list is accepted exactly when validation succeeds and its decoded matrices are valid. -/
theorem checkOne_witness_iff (I : RawInput) (w : List Bool) :
    checkOne I w = true ↔
      ∃ J : ValidatedInput, validateInput I = .ok J ∧
        ∃ h : w.length = bits J.left J.right,
          ValidAt 1 J.left J.right (decode J.left J.right w h) := by
  constructor
  · intro hw
    cases hv : validateInput I with
    | error e => simp [checkOne, hv] at hw
    | ok J =>
      by_cases h : w.length = bits J.left J.right
      · simp only [checkOne, hv, dite_eq_left h, checkCert_eq_true] at hw
        exact ⟨J, rfl, h, hw⟩
      · simp [checkOne, hv, h] at hw
  · rintro ⟨J, hv, h, hc⟩
    simpa only [checkOne, hv, dite_eq_left h, checkCert_eq_true] using hc

/-- An accepted list has exactly the prescribed number of bits. -/
theorem checkOne_length {I : RawInput} {J : ValidatedInput} {w : List Bool}
    (hv : validateInput I = .ok J) (hw : checkOne I w = true) :
    w.length = bits J.left J.right := by
  obtain ⟨J', hv', h, _⟩ := (checkOne_witness_iff I w).mp hw
  cases Except.ok.inj (hv.symm.trans hv')
  exact h

/-- An accepted list exists exactly when the validated modules are one-interleaved. -/
theorem checkOne_iff (I : RawInput) :
    (∃ w, checkOne I w = true) ↔ oneYes I := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨J, hv, h, hc⟩ := (checkOne_witness_iff I w).mp hw
    exact ⟨J, hv, (cert_iff 1 J.left J.right).mp ⟨decode J.left J.right w h, hc⟩⟩
  · rintro ⟨J, hv, hi⟩
    obtain ⟨c, hc⟩ := (cert_iff 1 J.left J.right).mpr hi
    refine ⟨encode J.left J.right c, (checkOne_witness_iff I _).mpr
      ⟨J, hv, encode_length J.left J.right c, ?_⟩⟩
    rwa [decode_encode]

end TDA.Persistence.InterleavingComplexity
