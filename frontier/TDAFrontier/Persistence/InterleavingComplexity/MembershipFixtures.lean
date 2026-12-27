import TDAFrontier.Persistence.InterleavingComplexity.Membership

set_option autoImplicit false

namespace TDA.Persistence.InterleavingComplexity

open TDA.Persistence.RationalPresentationInput

/-- The default point code at the origin. -/
def defaultPointCode : PointCode := ((false, 0, 1), (false, 0, 1))

/-- A point with first coordinate `-2/4` and second coordinate `0/1`. -/
def negativeHalfCode : PointCode := ((true, 2, 4), (false, 0, 1))

/-- A point with first coordinate `2/4` and second coordinate `0/1`. -/
def positiveHalfCode : PointCode := ((false, 2, 4), (false, 0, 1))

/-- The empty presentation code. -/
def emptyPresentationCode : PresCode := ([], ([], []))

/-- A presentation code with one generator and no relations. -/
def oneGeneratorPresentationCode (p : PointCode) : PresCode := ([p], ([], []))

/-- A presentation code with two repeated generators and no relations. -/
def twoGeneratorPresentationCode (p : PointCode) : PresCode := ([p, p], ([], []))

/-- Decode a syntactically shaped presentation code to the parser's raw record. -/
def rawFromCode (p : PresCode) : RawPresentation where
  generatorCount := p.1.length
  relationCount := p.2.1.length
  generatorGrade j c := pointCodeValue (p.1.getD j.val defaultPointCode) c
  relationGrade i c := pointCodeValue (p.2.1.getD i.val defaultPointCode) c
  coefficients i j :=
    if (p.2.2.getD i.val []).getD j.val false then (1 : ZMod 2) else 0

/-- The empty pair code. -/
def emptyMembershipCode : PairCode := (emptyPresentationCode, emptyPresentationCode)

/-- One generator per side, at `(-2/4, 0/1)` and `(2/4, 0/1)`. -/
def oneGeneratorMembershipCode : PairCode :=
  (oneGeneratorPresentationCode negativeHalfCode, oneGeneratorPresentationCode positiveHalfCode)

/-- Two repeated generators per side, with the grades of the one-generator fixture. -/
def repeatedGeneratorMembershipCode : PairCode :=
  (twoGeneratorPresentationCode negativeHalfCode, twoGeneratorPresentationCode positiveHalfCode)

/-- The exact 245000-bit witness with a two-bit identity prefix and false padding. -/
def oneGeneratorMembershipWitness : List Bool :=
  [true, true] ++ List.replicate 244998 false

/-- The one-generator fixture witness with its final suffix bit flipped. -/
def oneGeneratorMembershipFlippedWitness : List Bool :=
  [true, true] ++ List.replicate 244997 false ++ [true]

/-- The exact 957728-bit witness with two row-major identity prefixes and false padding. -/
def repeatedGeneratorMembershipWitness : List Bool :=
  [true, false, false, true, true, false, false, true] ++ List.replicate 957720 false

/-- The repeated-generator fixture witness with its final suffix bit flipped. -/
def repeatedGeneratorMembershipFlippedWitness : List Bool :=
  [true, false, false, true, true, false, false, true] ++
    List.replicate 957719 false ++ [true]

attribute [irreducible] oneGeneratorMembershipWitness
  oneGeneratorMembershipFlippedWitness repeatedGeneratorMembershipWitness
  repeatedGeneratorMembershipFlippedWitness

/-- The raw pair represented by the empty fixture code. -/
def emptyMembershipInput : RawInput :=
  ⟨rawFromCode emptyPresentationCode, rawFromCode emptyPresentationCode⟩

/-- The raw pair represented by the one-generator fixture code. -/
def oneGeneratorMembershipInput : RawInput :=
  ⟨rawFromCode (oneGeneratorPresentationCode negativeHalfCode),
    rawFromCode (oneGeneratorPresentationCode positiveHalfCode)⟩

/-- The raw pair represented by the repeated-generator fixture code. -/
def repeatedGeneratorMembershipInput : RawInput :=
  ⟨rawFromCode (twoGeneratorPresentationCode negativeHalfCode),
    rawFromCode (twoGeneratorPresentationCode positiveHalfCode)⟩

end TDA.Persistence.InterleavingComplexity
