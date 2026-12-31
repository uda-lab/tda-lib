import TDA.Simplicial.Patch.Emit

set_option autoImplicit false

namespace TDA.Simplicial.Patch

/-- Encode a record as its tag followed by its vertex IDs in record order. -/
def encodeRecord : Record → List ℕ
  | .v a => [0, a]
  | .e a b => [1, a, b]
  | .t a b c => [2, a, b, c]

/-- Concatenate the wire encodings of records without changing their order. -/
def serialize : List Record → List ℕ
  | [] => []
  | record :: records => encodeRecord record ++ serialize records

/-- Read one tagged record and return the unconsumed suffix, if the prefix is complete. -/
def parseRecord : List ℕ → Option (Record × List ℕ)
  | 0 :: a :: rest => some (.v a, rest)
  | 1 :: a :: b :: rest => some (.e a b, rest)
  | 2 :: a :: b :: c :: rest => some (.t a b c, rest)
  | _ => none

/-- Parsing an encoded record prefix returns its record and the untouched suffix. -/
theorem parseRecord_encodeRecord_append (record : Record) (rest : List ℕ) :
    parseRecord (encodeRecord record ++ rest) = some (record, rest) := by
  cases record <;> rfl

/-- Parse an entire wire, rejecting unknown tags and records with missing vertex IDs. -/
def parseWire : List ℕ → Option (List Record)
  | [] => some []
  | 0 :: a :: rest => (parseWire rest).map (fun records => Record.v a :: records)
  | 1 :: a :: b :: rest => (parseWire rest).map (fun records => Record.e a b :: records)
  | 2 :: a :: b :: c :: rest => (parseWire rest).map (fun records => Record.t a b c :: records)
  | _ => none

/-- Parsing a serialized record list recovers the same records and their order. -/
theorem parseWire_serialize (records : List Record) :
    parseWire (serialize records) = some records := by
  induction records with
  | nil => rfl
  | cons record records ih =>
      cases record <;> simp [serialize, encodeRecord, parseWire, ih]

end TDA.Simplicial.Patch
