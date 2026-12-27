import TDA.Persistence.InterleavingComplexity.Certificate
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput

/-- The total number of entries of the six certificate matrices. -/
def bits (X Y : ValidatedPresentation) : ℕ :=
  Y.raw.generatorCount * X.raw.generatorCount +
  (X.raw.generatorCount * Y.raw.generatorCount +
  (Y.raw.relationCount * X.raw.relationCount +
  (X.raw.relationCount * Y.raw.relationCount +
  (X.raw.relationCount * X.raw.generatorCount + Y.raw.relationCount * Y.raw.generatorCount))))

/-- The bit count depends only on the four occurrence counts. -/
theorem bits_eq (X Y : ValidatedPresentation) :
    bits X Y = 2 * X.raw.generatorCount * Y.raw.generatorCount +
      2 * X.raw.relationCount * Y.raw.relationCount +
      X.raw.relationCount * X.raw.generatorCount +
      Y.raw.relationCount * Y.raw.generatorCount := by
  unfold bits
  ring

/-- The bit count is bounded by twice the square of the total occurrence count. -/
theorem bits_le (X Y : ValidatedPresentation) :
    bits X Y ≤ 2 * (X.raw.generatorCount + Y.raw.generatorCount +
      X.raw.relationCount + Y.raw.relationCount)^2 := by
  rw [bits_eq]
  let m := X.raw.generatorCount
  let n := Y.raw.generatorCount
  let p := X.raw.relationCount
  let q := Y.raw.relationCount
  change 2 * m * n + 2 * p * q + p * m + q * n ≤ 2 * (m + n + p + q)^2
  calc
    _ ≤ (2 * m * n + 2 * p * q + p * m + q * n) +
        (2 * m * m + 2 * n * n + 2 * p * p + 2 * q * q + 2 * m * n + 2 * p * q +
          3 * p * m + 4 * m * q + 4 * n * p + 3 * q * n) := Nat.le_add_right _ _
    _ = _ := by ring

private abbrev Entry (X Y : ValidatedPresentation) :=
  (G Y × G X) ⊕ (G X × G Y) ⊕ (R Y × R X) ⊕ (R X × R Y) ⊕ (R X × G X) ⊕
    (R Y × G Y)

private def join {α β : Type} {m n : ℕ} (e : α ≃ Fin m) (f : β ≃ Fin n) :
    (α ⊕ β) ≃ Fin (m + n) :=
  (Equiv.sumCongr e f).trans finSumFinEquiv

private def position (X Y : ValidatedPresentation) : Entry X Y ≃ Fin (bits X Y) :=
  join finProdFinEquiv <| join finProdFinEquiv <| join finProdFinEquiv <|
    join finProdFinEquiv <| join finProdFinEquiv finProdFinEquiv

private def entry {X Y : ValidatedPresentation} (c : Cert X Y) : Entry X Y → F
  | .inl (i, j) => c.A i j
  | .inr (.inl (i, j)) => c.B i j
  | .inr (.inr (.inl (i, j))) => c.U i j
  | .inr (.inr (.inr (.inl (i, j)))) => c.V i j
  | .inr (.inr (.inr (.inr (.inl (i, j))))) => c.H i j
  | .inr (.inr (.inr (.inr (.inr (i, j))))) => c.K i j

private def toBit (z : F) : Bool := decide (z.val = 1)

private def ofBit (b : Bool) : F := if b then 1 else 0

@[simp] private theorem toBit_ofBit (b : Bool) : toBit (ofBit b) = b := by
  cases b <;> rfl

@[simp] private theorem ofBit_toBit (z : F) : ofBit (toBit z) = z := by
  have hz := ZMod.val_lt z
  have hc := ZMod.natCast_zmod_val z
  rcases show z.val = 0 ∨ z.val = 1 from by omega with h | h
  · simpa [toBit, ofBit, h] using hc
  · simpa [toBit, ofBit, h] using hc

/-- Encode A, B, U, V, H, K in order, listing each matrix by row and then column. -/
def encode (X Y : ValidatedPresentation) (cert : Cert X Y) : List Bool :=
  List.ofFn fun i => toBit (entry cert ((position X Y).symm i))

/-- The encoding contains one bit per certificate entry. -/
theorem encode_length (X Y : ValidatedPresentation) (cert : Cert X Y) :
    (encode X Y cert).length = bits X Y :=
  List.length_ofFn

private def readEntry {X Y : ValidatedPresentation} (w : List Bool)
    (h : w.length = bits X Y) (e : Entry X Y) : F :=
  ofBit (w.get (Fin.cast h.symm (position X Y e)))

/-- Decode the six matrices from an exact-length bit list. -/
def decode (X Y : ValidatedPresentation) (w : List Bool)
    (h : w.length = bits X Y) : Cert X Y where
  A := Matrix.of fun i j => readEntry w h (.inl (i, j))
  B := Matrix.of fun i j => readEntry w h (.inr (.inl (i, j)))
  U := Matrix.of fun i j => readEntry w h (.inr (.inr (.inl (i, j))))
  V := Matrix.of fun i j => readEntry w h (.inr (.inr (.inr (.inl (i, j)))))
  H := Matrix.of fun i j => readEntry w h (.inr (.inr (.inr (.inr (.inl (i, j))))))
  K := Matrix.of fun i j => readEntry w h (.inr (.inr (.inr (.inr (.inr (i, j))))))

private theorem entry_decode {X Y : ValidatedPresentation} (w : List Bool)
    (h : w.length = bits X Y) (e : Entry X Y) :
    entry (decode X Y w h) e = readEntry w h e := by
  rcases e with e | (e | (e | (e | (e | e)))) <;> rcases e with ⟨i, j⟩ <;> rfl

private theorem entry_injective {X Y : ValidatedPresentation} :
    Function.Injective (entry (X := X) (Y := Y)) := by
  rintro ⟨a, b, u, v, h, k⟩ ⟨a', b', u', v', h', k'⟩ he
  congr 1 <;> apply Matrix.ext <;> intro i j
  · exact congrFun he (.inl (i, j))
  · exact congrFun he (.inr (.inl (i, j)))
  · exact congrFun he (.inr (.inr (.inl (i, j))))
  · exact congrFun he (.inr (.inr (.inr (.inl (i, j)))))
  · exact congrFun he (.inr (.inr (.inr (.inr (.inl (i, j))))))
  · exact congrFun he (.inr (.inr (.inr (.inr (.inr (i, j))))))

/-- Decoding an encoded certificate recovers every matrix. -/
theorem decode_encode (X Y : ValidatedPresentation) (cert : Cert X Y) :
    decode X Y (encode X Y cert) (encode_length X Y cert) = cert := by
  apply entry_injective
  funext e
  rw [entry_decode]
  simp [readEntry, encode, List.get_eq_getElem]
  exact congrArg (entry cert) ((position X Y).symm_apply_apply e)

/-- Encoding the decoded certificate recovers the entire exact-length bit list. -/
theorem encode_decode (X Y : ValidatedPresentation) (w : List Bool)
    (h : w.length = bits X Y) : encode X Y (decode X Y w h) = w := by
  unfold encode
  simp only [entry_decode, readEntry, Equiv.apply_symm_apply, toBit_ofBit]
  apply List.ext_get
  · simpa only [List.length_ofFn] using h.symm
  · intro i hi hj
    simp [List.get_eq_getElem]

private theorem readEntry_getD (X Y : ValidatedPresentation) (w : List Bool)
    (h : w.length = bits X Y) (e : Entry X Y) (offset : ℕ)
    (hoffset : (position X Y e).val = offset) :
    readEntry w h e = (if w.getD offset false then (1 : F) else 0) := by
  unfold readEntry
  have hlt : offset < w.length := by
    rw [h, ← hoffset]
    exact (position X Y e).isLt
  have hcast : Fin.cast h.symm (position X Y e) = ⟨offset, hlt⟩ := by
    apply Fin.ext
    exact hoffset
  rw [List.getD_eq_getElem _ _ hlt]
  simp [List.get_eq_getElem, hcast, ofBit]

/-- The decoded certificate reads the six row-major blocks at their wire offsets. -/
theorem decode_rowMajor_reads (X Y : ValidatedPresentation) (w : List Bool)
    (h : w.length = bits X Y) :
    let m := X.raw.generatorCount
    let n := Y.raw.generatorCount
    let p := X.raw.relationCount
    let q := Y.raw.relationCount
    (∀ i j, (decode X Y w h).A i j =
      (if w.getD (j.val + m * i.val) false then (1 : F) else 0)) ∧
    (∀ i j, (decode X Y w h).B i j =
      (if w.getD (n * m + (j.val + n * i.val)) false then (1 : F) else 0)) ∧
    (∀ i j, (decode X Y w h).U i j =
      (if w.getD (n * m + (m * n + (j.val + p * i.val))) false then (1 : F) else 0)) ∧
    (∀ i j, (decode X Y w h).V i j =
      (if w.getD (n * m + (m * n + (q * p + (j.val + q * i.val)))) false then
        (1 : F) else 0)) ∧
    (∀ i j, (decode X Y w h).H i j =
      (if w.getD (n * m + (m * n + (q * p + (p * q + (j.val + m * i.val))))) false then
        (1 : F) else 0)) ∧
    (∀ i j, (decode X Y w h).K i j =
      (if w.getD (n * m + (m * n + (q * p + (p * q + (p * m +
        (j.val + n * i.val)))))) false then (1 : F) else 0)) := by
  constructor
  · intro i j
    change readEntry w h (.inl (i, j)) = _
    apply readEntry_getD X Y w h (.inl (i, j))
    rfl
  constructor
  · intro i j
    change readEntry w h (.inr (.inl (i, j))) = _
    apply readEntry_getD X Y w h (.inr (.inl (i, j)))
    rfl
  constructor
  · intro i j
    change readEntry w h (.inr (.inr (.inl (i, j)))) = _
    apply readEntry_getD X Y w h (.inr (.inr (.inl (i, j))))
    rfl
  constructor
  · intro i j
    change readEntry w h (.inr (.inr (.inr (.inl (i, j))))) = _
    apply readEntry_getD X Y w h (.inr (.inr (.inr (.inl (i, j)))))
    rfl
  constructor
  · intro i j
    change readEntry w h (.inr (.inr (.inr (.inr (.inl (i, j)))))) = _
    apply readEntry_getD X Y w h (.inr (.inr (.inr (.inr (.inl (i, j))))))
    rfl
  · intro i j
    change readEntry w h (.inr (.inr (.inr (.inr (.inr (i, j)))))) = _
    apply readEntry_getD X Y w h (.inr (.inr (.inr (.inr (.inr (i, j))))))
    rfl

end TDA.Persistence.InterleavingComplexity
