import TDA.Persistence.SublevelDiagramOrderFreeTransport
import TDA.Persistence.SublevelDiagramLinearOrderExamples
import TDA.Persistence.Reduction.TriangleSublevelDiagrams
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 800000

universe u

namespace TDA.Persistence.SublevelDiagramOrderFreeExamples

open TDA.Filtration TDA.Simplicial TDA.Persistence
open TDA.Persistence.SublevelConstructibleExamples
open TDA.Persistence.SublevelDiagramLinearOrderExamples
open TDA.Persistence.Reduction.Examples.HollowTriangle

noncomputable section

namespace HollowFixture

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

private def typeOneVertexEquiv : TypeOneVertex ≃ Fin 3 :=
  Equiv.ulift.trans typeOneVertexBaseEquiv

end HollowFixture

open HollowFixture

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

private noncomputable abbrev hollowTypeOneComplex :=
  PreAbstractSimplicialComplex.map C.toPre typeOneVertexEquiv.symm

private noncomputable instance hollowTypeOneFaces :
    Fintype (TotalFace hollowTypeOneComplex) := Fintype.ofFinite _

private theorem hollowTypeOneFaceBack {s : Finset TypeOneVertex}
    (hs : s ∈ hollowTypeOneComplex) : s.image typeOneVertexEquiv ∈ C.toPre := by
  change s ∈ C.toPre.faces.image (fun q => q.image typeOneVertexEquiv.symm) at hs
  simp only [Set.mem_image] at hs
  obtain ⟨q, hq, hqs⟩ := hs
  have hq' : q ∈ C.toPre := by
    change q ∈ C.toPre.faces
    exact hq
  rw [← hqs, Finset.image_image]
  simpa [Function.comp_def] using hq'

private theorem hollowTypeOneFaceForward {s : Finset (Fin 3)} (hs : s ∈ C.toPre) :
    s.image typeOneVertexEquiv.symm ∈ hollowTypeOneComplex := by
  change s.image typeOneVertexEquiv.symm ∈
    C.toPre.faces.image (fun q => q.image typeOneVertexEquiv.symm)
  exact Set.mem_image_of_mem _ hs

private noncomputable def hollowTypeOneFilter : FilterFunction hollowTypeOneComplex ℝ where
  value s := hollowReal.value
    ⟨s.val.image typeOneVertexEquiv, hollowTypeOneFaceBack (s := s.val) s.property⟩
  mono h := hollowReal.mono (Finset.image_subset_image h)

private theorem hollowTypeOne_dgmOrderFree_eq (k : Type u) [Field k] :
    dgmOrderFree k hollowTypeOneFilter 1 = dgmOrderFree k hollowReal 1 := by
  apply dgmOrderFree_eq_of_vertexMaps (k := k)
    (K := hollowTypeOneComplex) (L := C.toPre)
    (f := hollowTypeOneFilter) (g := hollowReal)
    typeOneVertexEquiv typeOneVertexEquiv.symm
  · intro r s hs
    obtain ⟨hsK, hsval⟩ := (FilterFunction.mem_sublevel_iff hollowTypeOneFilter r s).1 hs
    have hbase : s.image typeOneVertexEquiv ∈ C.toPre :=
      hollowTypeOneFaceBack (s := s) hsK
    have hval : hollowTypeOneFilter.value ⟨s, hsK⟩ =
        hollowReal.value ⟨s.image typeOneVertexEquiv, hbase⟩ := rfl
    exact (FilterFunction.mem_sublevel_iff hollowReal r (s.image typeOneVertexEquiv)).2
      ⟨hbase, by rw [← hval]; exact hsval⟩
  · intro r s hs
    obtain ⟨hsK, hsval⟩ := (FilterFunction.mem_sublevel_iff hollowReal r s).1 hs
    let t := s.image typeOneVertexEquiv.symm
    have htK : t ∈ hollowTypeOneComplex := hollowTypeOneFaceForward (s := s) hsK
    have hback : t.image typeOneVertexEquiv = s := by
      simp [t, Finset.image_image]
    have hval : hollowTypeOneFilter.value ⟨t, htK⟩ = hollowReal.value ⟨s, hsK⟩ := by
      change hollowReal.value
        ⟨t.image typeOneVertexEquiv, hollowTypeOneFaceBack (s := t) htK⟩ = _
      have hface : (⟨t.image typeOneVertexEquiv,
          hollowTypeOneFaceBack (s := t) htK⟩ : TotalFace C.toPre) = ⟨s, hsK⟩ :=
        Subtype.ext hback
      exact congrArg hollowReal.value hface
    have htval : hollowTypeOneFilter.value ⟨t, htK⟩ ≤ r := by
      rw [hval]
      exact hsval
    have ht : t ∈ hollowTypeOneFilter.sublevel r :=
      (FilterFunction.mem_sublevel_iff_of_mem hollowTypeOneFilter r ⟨t, htK⟩).2 htval
    simpa [t] using ht
  · intro s _ x _
    exact typeOneVertexEquiv.symm_apply_apply x
  · intro s _ x _
    exact typeOneVertexEquiv.apply_symm_apply x

theorem typeOne_hollow_dgm_zmod2_one :
    (dgmOrderFree (ZMod 2) hollowTypeOneFilter 1).points =
      {((1 : ℝ), (⊤ : WithTop ℝ))} := by
  calc
    (dgmOrderFree (ZMod 2) hollowTypeOneFilter 1).points =
        (dgmOrderFree (ZMod 2) hollowReal 1).points :=
      congrArg Diagram.points (hollowTypeOne_dgmOrderFree_eq (ZMod 2))
    _ = (dgm (ZMod 2) hollowReal 1).points := by
      exact congrArg Diagram.points (dgmOrderFree_eq_dgm (k := ZMod 2) hollowReal 1)
    _ = {((1 : ℝ), (⊤ : WithTop ℝ))} := hollowReal_dgm_zmod2_one

theorem typeOne_hollow_dgm_zmod3_one :
    (dgmOrderFree (ZMod 3) hollowTypeOneFilter 1).points =
      {((1 : ℝ), (⊤ : WithTop ℝ))} := by
  calc
    (dgmOrderFree (ZMod 3) hollowTypeOneFilter 1).points =
        (dgmOrderFree (ZMod 3) hollowReal 1).points :=
      congrArg Diagram.points (hollowTypeOne_dgmOrderFree_eq (ZMod 3))
    _ = (dgm (ZMod 3) hollowReal 1).points := by
      exact congrArg Diagram.points (dgmOrderFree_eq_dgm (k := ZMod 3) hollowReal 1)
    _ = {((1 : ℝ), (⊤ : WithTop ℝ))} := hollowReal_dgm_zmod3_one

theorem hollow_triangle_repeated_face_grades :
    List.ofFn (fun i : Fin (faceCount C.toPre) => f.value (e.enum i)) =
      [0, 0, 0, 1, 1, 1] := face_grades

end

end TDA.Persistence.SublevelDiagramOrderFreeExamples
