import TDA.Persistence.FiniteFilterStabilityOrderFree
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

universe v

namespace TDA.Persistence.SublevelDiagramOrderFreeExamples

open TDA.Filtration TDA.Simplicial TDA.Persistence

noncomputable section

namespace StabilityFixture

private inductive TypeOneVertexBase
  | a
  | b
  | c
  deriving DecidableEq

private def typeOneVertexBaseEquiv : TypeOneVertexBase ≃ Fin 3 :=
  Equiv.ofBijective
    (fun
      | .a => 0
      | .b => 1
      | .c => 2)
    ⟨by
      intro x y h
      cases x <;> cases y <;> simp_all,
     by
      intro i
      fin_cases i
      · exact ⟨.a, rfl⟩
      · exact ⟨.b, rfl⟩
      · exact ⟨.c, rfl⟩⟩

private instance : Fintype TypeOneVertexBase :=
  Fintype.ofEquiv (Fin 3) typeOneVertexBaseEquiv.symm

private abbrev TypeOneVertex := ULift.{1} TypeOneVertexBase

end StabilityFixture

open StabilityFixture

private abbrev unitComplex : PreAbstractSimplicialComplex TypeOneVertex :=
  singletonFace (ULift.up TypeOneVertexBase.a)

private instance unitComplexMem (s : Finset TypeOneVertex) : Decidable (s ∈ unitComplex) :=
  decidable_of_iff (s = {ULift.up TypeOneVertexBase.a})
    (mem_singletonFace_iff (ULift.up TypeOneVertexBase.a) s).symm

private instance unitComplexFaces : Fintype (TotalFace unitComplex) := inferInstance

private def unitFilter (a : ℝ) : FilterFunction unitComplex ℝ where
  value _ := a
  mono := by intros; exact le_rfl

theorem typeOne_zmod2_stability :
    bottleneck (dgmOrderFree (ZMod 2) (unitFilter 0) 0)
      (dgmOrderFree (ZMod 2) (unitFilter 1) 0) ≤ ENNReal.ofReal 1 := by
  apply bottleneck_dgmOrderFree_le_of_abs_sub_le (k := ZMod 2)
    (f := unitFilter 0) (g := unitFilter 1) (ε := 1)
  · norm_num
  · intro s
    simp [unitFilter]

theorem typeOne_zmod3_stability :
    bottleneck (dgmOrderFree (ZMod 3) (unitFilter 0) 0)
      (dgmOrderFree (ZMod 3) (unitFilter 1) 0) ≤ ENNReal.ofReal 1 := by
  apply bottleneck_dgmOrderFree_le_of_abs_sub_le (k := ZMod 3)
    (f := unitFilter 0) (g := unitFilter 1) (ε := 1)
  · norm_num
  · intro s
    simp [unitFilter]

private def twoPointComplex : PreAbstractSimplicialComplex TypeOneVertex :=
  singletonFace (ULift.up TypeOneVertexBase.a) ⊔ singletonFace (ULift.up TypeOneVertexBase.b)

private noncomputable instance twoPointFaces : Fintype (TotalFace twoPointComplex) :=
  Fintype.ofFinite _

private def twoPointFilter : FilterFunction twoPointComplex ℝ where
  value _ := 0
  mono := by intros; exact le_rfl

private def twoPointAFace : TotalFace twoPointComplex := by
  refine ⟨{ULift.up TypeOneVertexBase.a}, ?_⟩
  have ha : ({ULift.up TypeOneVertexBase.a} : Finset TypeOneVertex) ∈
      singletonFace (ULift.up TypeOneVertexBase.a) :=
    (mem_singletonFace_iff _ _).2 rfl
  have hle : singletonFace (ULift.up TypeOneVertexBase.a) ≤ twoPointComplex := le_sup_left
  exact hle ha

private def twoPointBFace : TotalFace twoPointComplex := by
  refine ⟨{ULift.up TypeOneVertexBase.b}, ?_⟩
  have hb : ({ULift.up TypeOneVertexBase.b} : Finset TypeOneVertex) ∈
      singletonFace (ULift.up TypeOneVertexBase.b) :=
    (mem_singletonFace_iff _ _).2 rfl
  have hle : singletonFace (ULift.up TypeOneVertexBase.b) ≤ twoPointComplex := le_sup_right
  exact hle hb

theorem typeOne_repeated_face_values :
    twoPointAFace ≠ twoPointBFace ∧ twoPointFilter.value twoPointAFace =
      twoPointFilter.value twoPointBFace := by
  constructor
  · intro h
    have hfaces :
        ({ULift.up TypeOneVertexBase.a} : Finset TypeOneVertex) =
          {ULift.up TypeOneVertexBase.b} := congrArg Subtype.val h
    have hmem : (ULift.up TypeOneVertexBase.a : TypeOneVertex) ∈
        ({ULift.up TypeOneVertexBase.b} : Finset TypeOneVertex) := by
      have ha : (ULift.up TypeOneVertexBase.a : TypeOneVertex) ∈
          ({ULift.up TypeOneVertexBase.a} : Finset TypeOneVertex) := by simp
      rw [hfaces] at ha
      exact ha
    have hab := Finset.mem_singleton.mp hmem
    have hbase : TypeOneVertexBase.a = TypeOneVertexBase.b := congrArg ULift.down hab
    cases hbase
  · rfl

private def twoBirthFilter (b : ℝ) (hb : 0 ≤ b) : FilterFunction twoPointComplex ℝ where
  value s := if ULift.up TypeOneVertexBase.b ∈ s.val then b else 0
  mono := by
    intro s t hst
    by_cases hs : ULift.up TypeOneVertexBase.b ∈ s.val
    · simp [hs, hst hs]
    · by_cases ht : ULift.up TypeOneVertexBase.b ∈ t.val <;> simp [hs, ht, hb]

private theorem twoBirthFilter_bound (s : TotalFace twoPointComplex) :
    |(twoBirthFilter 2 (by norm_num)).value s -
      (twoBirthFilter 3 (by norm_num)).value s| ≤ 1 := by
  by_cases h : ULift.up TypeOneVertexBase.b ∈ s.val <;> norm_num [twoBirthFilter, h]

/-- Delay one of two distinct births on the lifted vertex type, over `ZMod 2`. -/
example :
    bottleneck (dgmOrderFree (ZMod 2) (twoBirthFilter 2 (by norm_num)) 0)
      (dgmOrderFree (ZMod 2) (twoBirthFilter 3 (by norm_num)) 0) ≤ ENNReal.ofReal 1 :=
  bottleneck_dgmOrderFree_le_of_abs_sub_le (ZMod 2) _ _ (by norm_num) twoBirthFilter_bound 0

/-- The same two-birth perturbation over `ZMod 3`. -/
example :
    bottleneck (dgmOrderFree (ZMod 3) (twoBirthFilter 2 (by norm_num)) 0)
      (dgmOrderFree (ZMod 3) (twoBirthFilter 3 (by norm_num)) 0) ≤ ENNReal.ofReal 1 :=
  bottleneck_dgmOrderFree_le_of_abs_sub_le (ZMod 3) _ _ (by norm_num) twoBirthFilter_bound 0

private def emptyFilter (V : Type v) :
    FilterFunction (⊥ : PreAbstractSimplicialComplex V) ℝ where
  value s := ((mem_bot_iff s.val).mp s.property).elim
  mono := by
    intro s t h
    exact ((mem_bot_iff s.val).mp s.property).elim

private def emptyNatFilter (V : Type v) :
    FilterFunction (⊥ : PreAbstractSimplicialComplex V) ℕ where
  value s := ((mem_bot_iff s.val).mp s.property).elim
  mono := by
    intro s t h
    exact ((mem_bot_iff s.val).mp s.property).elim

private instance emptyTotalFaces (V : Type v) :
    IsEmpty (TotalFace (⊥ : PreAbstractSimplicialComplex V)) :=
  ⟨fun s => ((mem_bot_iff s.val).mp s.property).elim⟩

private instance emptyFaces (V : Type v) :
    Fintype (TotalFace (⊥ : PreAbstractSimplicialComplex V)) := Fintype.ofIsEmpty

theorem no_face_diagram_has_no_points (k : Type v) [Field k] (n : ℕ) :
    (dgmOrderFree k (emptyFilter TypeOneVertex) n).points = 0 :=
  dgmOrderFree_empty_faces k (emptyFilter TypeOneVertex) n

example (k : Type v) [Field k] (n : ℕ) :
    (dgmOrderFree k (emptyNatFilter TypeOneVertex) n).points = 0 :=
  dgmOrderFree_empty_faces k (emptyNatFilter TypeOneVertex) n

end

end TDA.Persistence.SublevelDiagramOrderFreeExamples
