import TDA.Persistence.CechStabilityOrderFree
import TDA.Persistence.SublevelConstructibleExamples
import TDA.Persistence.SublevelDiagramLinearOrderExamples
import TDA.Persistence.Reduction.TriangleSublevelDiagrams
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 800000

universe v

namespace TDA.Persistence.SublevelDiagramOrderFreeExamples

open TDA.Filtration TDA.Simplicial TDA.Persistence
open TDA.Persistence.SublevelConstructibleExamples
open TDA.Persistence.SublevelDiagramLinearOrderExamples
open TDA.Persistence.Reduction.Examples.HollowTriangle

noncomputable section

/-! The support relabelling below lives in `Type 1`, while the two coefficient fields are in
`Type 0`. No order on the Type-1 labels enters the diagram or stability statements. -/

private abbrev unitComplex : PreAbstractSimplicialComplex (Fin 1) :=
  singletonFace (0 : Fin 1)

private instance unitComplexMem (s : Finset (Fin 1)) : Decidable (s ∈ unitComplex) :=
  decidable_of_iff (s = {0}) (mem_singletonFace_iff 0 s).symm

private instance unitComplexFaces : Fintype (TotalFace unitComplex) := inferInstance

private def unitFilter (a : ℝ) : FilterFunction unitComplex ℝ where
  value _ := a
  mono := by intros; exact le_rfl

private noncomputable abbrev unitSupportComplex := supportComplex.{0, 1} unitComplex

private noncomputable def unitSupportFilter (a : ℝ) :
    FilterFunction unitSupportComplex ℝ := unitFilter a |>.toSupport.{0, 1, 0}

theorem typeOne_zmod2_stability :
    bottleneck (dgmOrderFree (ZMod 2) (unitSupportFilter 0) 0)
      (dgmOrderFree (ZMod 2) (unitSupportFilter 1) 0) ≤ ENNReal.ofReal 1 := by
  apply bottleneck_dgmOrderFree_le_of_abs_sub_le (k := ZMod 2)
    (f := unitSupportFilter 0) (g := unitSupportFilter 1) (ε := 1)
  · norm_num
  · intro s
    simp [unitSupportFilter, unitFilter, FilterFunction.toSupport]

theorem typeOne_zmod3_stability :
    bottleneck (dgmOrderFree (ZMod 3) (unitSupportFilter 0) 0)
      (dgmOrderFree (ZMod 3) (unitSupportFilter 1) 0) ≤ ENNReal.ofReal 1 := by
  apply bottleneck_dgmOrderFree_le_of_abs_sub_le (k := ZMod 3)
    (f := unitSupportFilter 0) (g := unitSupportFilter 1) (ε := 1)
  · norm_num
  · intro s
    simp [unitSupportFilter, unitFilter, FilterFunction.toSupport]

/-- The existing universe-zero hollow-triangle fixture, in real grades. -/
theorem hollowReal_dgm_zmod2_one :
    (dgm (ZMod 2) hollowReal 1).points = {((1 : ℝ), (⊤ : WithTop ℝ))} := by
  rw [← moduleDiagram_sublevelModule]
  exact hollowReal_moduleDiagram_one

/-- The existing universe-zero `ZMod 3` hollow-triangle fixture in the natural label order. -/
theorem hollowReal_dgm_zmod3_one :
    (dgm (ZMod 3) hollowReal 1).points = {((1 : ℝ), (⊤ : WithTop ℝ))} := by
  calc
    (dgm (ZMod 3) hollowReal 1).points =
        (letI := fin3Reversed; dgm (ZMod 3) hollowReal 1).points :=
      congrArg Diagram.points hollowReal_dgm_congr_reversed_zmod3
    _ = {((1 : ℝ), (⊤ : WithTop ℝ))} := hollowReal_dgm_reversed_one_zmod3

private noncomputable abbrev hollowSupportComplex :=
  supportComplex.{0, 1} C.toPre

private noncomputable def hollowSupportFilter : FilterFunction hollowSupportComplex ℝ :=
  hollowReal.toSupport.{0, 1, 0}

theorem typeOne_hollow_dgm_zmod2_one :
    (dgmOrderFree (ZMod 2) hollowSupportFilter 1).points =
      {((1 : ℝ), (⊤ : WithTop ℝ))} := by
  calc
    (dgmOrderFree (ZMod 2) hollowSupportFilter 1).points =
        (dgmOrderFree (ZMod 2) hollowReal 1).points := by
      exact congrArg Diagram.points
        (dgmOrderFree_eq_toSupport (k := ZMod 2) hollowReal 1).symm
    _ = (dgm (ZMod 2) hollowReal 1).points := by
      exact congrArg Diagram.points (dgmOrderFree_eq_dgm (k := ZMod 2) hollowReal 1)
    _ = {((1 : ℝ), (⊤ : WithTop ℝ))} := hollowReal_dgm_zmod2_one

theorem typeOne_hollow_dgm_zmod3_one :
    (dgmOrderFree (ZMod 3) hollowSupportFilter 1).points =
      {((1 : ℝ), (⊤ : WithTop ℝ))} := by
  calc
    (dgmOrderFree (ZMod 3) hollowSupportFilter 1).points =
        (dgmOrderFree (ZMod 3) hollowReal 1).points := by
      exact congrArg Diagram.points
        (dgmOrderFree_eq_toSupport (k := ZMod 3) hollowReal 1).symm
    _ = (dgm (ZMod 3) hollowReal 1).points := by
      exact congrArg Diagram.points (dgmOrderFree_eq_dgm (k := ZMod 3) hollowReal 1)
    _ = {((1 : ℝ), (⊤ : WithTop ℝ))} := hollowReal_dgm_zmod3_one

/-! The ambient carrier is `Nat`; only the face `{0}` occurs, so all other natural numbers
are unused by this finite complex. -/

private abbrev natSingletonComplex : PreAbstractSimplicialComplex Nat :=
  singletonFace (0 : Nat)

private def natSingletonFace : TotalFace natSingletonComplex :=
  ⟨{0}, (mem_singletonFace_iff 0 _).2 rfl⟩

private theorem natSingletonFace_eq (s : TotalFace natSingletonComplex) :
    s = natSingletonFace := by
  apply Subtype.ext
  exact (mem_singletonFace_iff 0 _).1 s.property

private noncomputable def natSingletonEquiv : Fin 1 ≃ TotalFace natSingletonComplex :=
  Equiv.ofBijective (fun _ => natSingletonFace)
    ⟨by intro a b _; fin_cases a; fin_cases b; rfl,
      by intro s; exact ⟨0, (natSingletonFace_eq s).symm⟩⟩

private instance natSingletonFaces : Fintype (TotalFace natSingletonComplex) :=
  Fintype.ofEquiv (Fin 1) natSingletonEquiv

private def natSingletonFilter : FilterFunction natSingletonComplex ℝ where
  value _ := 0
  mono := by intros; exact le_rfl

theorem nat_singleton_ordered_diagram_agrees :
    dgmOrderFree (ZMod 2) natSingletonFilter 0 = dgm (ZMod 2) natSingletonFilter 0 :=
  dgmOrderFree_eq_dgm (k := ZMod 2) natSingletonFilter 0

theorem nat_one_is_unused : 1 ∉ usedVertices natSingletonComplex := by
  unfold usedVertices
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  rintro ⟨s, hs⟩
  have hface := natSingletonFace_eq s
  rw [hface] at hs
  norm_num [natSingletonFace] at hs

theorem nat_ambient_is_infinite : Infinite Nat := inferInstance

/-! Empty total-face and repeated-grade acceptance checks. -/

private def emptyFilter (V : Type) : FilterFunction (⊥ : PreAbstractSimplicialComplex V) ℝ where
  value s := ((mem_bot_iff s.val).mp s.property).elim
  mono := by
    intro s t h
    exact ((mem_bot_iff s.val).mp s.property).elim

private instance emptyTotalFaces (V : Type) :
    IsEmpty (TotalFace (⊥ : PreAbstractSimplicialComplex V)) :=
  ⟨fun s => ((mem_bot_iff s.val).mp s.property).elim⟩

private instance emptyFaces (V : Type) :
    Fintype (TotalFace (⊥ : PreAbstractSimplicialComplex V)) := Fintype.ofIsEmpty

theorem no_face_diagram_has_no_points (k : Type v) [Field k] (n : ℕ) :
    (dgmOrderFree k (emptyFilter Nat) n).points = 0 :=
  dgmOrderFree_empty_faces k (emptyFilter Nat) n

theorem hollow_triangle_repeated_face_grades :
    List.ofFn (fun i : Fin (faceCount C.toPre) => f.value (e.enum i)) =
      [0, 0, 0, 1, 1, 1] := face_grades

theorem cech_stability_client (p q : Fin 2 → ℝ) (n : ℕ) :
    bottleneck (Cech.diagram (ZMod 2) p n) (Cech.diagram (ZMod 2) q n) ≤
      ENNReal.ofReal (Cech.displacement p q) :=
  Cech.bottleneck_diagramOrderFree_le_displacement (ZMod 2) p q n

end

end TDA.Persistence.SublevelDiagramOrderFreeExamples
