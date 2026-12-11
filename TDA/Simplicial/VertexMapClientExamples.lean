import TDA.Simplicial.CollapseCertificate
import TDA.Simplicial.CollapseHomology
import TDA.Simplicial.ContiguityHomotopy

/-!
# Client statements of the vertex map face conditions

The face conditions on `Fin 3` use the vertex type’s decidable equality. Finite face checks
construct a contraction of a two-edge path to one edge and prove its contiguity with the path
inclusion into a filled triangle.

* The face condition of a vertex map between complexes on `Fin 3`.
* The criterion for the image complex of a map of vertices to lie in a complex, for a plain
  function and for a vertex map.
-/

namespace TDA.Simplicial.VertexMapClientExamples

/-- The image of a face under a vertex map of complexes on `Fin 3` is a face. -/
theorem fin_three_map_face (K L : PreAbstractSimplicialComplex (Fin 3)) (f : VertexMap K L)
    (s : Finset (Fin 3)) (hs : s ∈ K) : s.image f.toFun ∈ L :=
  f.map_face_image s hs

/-- A function of `Fin 3` maps the complex `K` into `L` exactly when it maps every face into a
face. -/
theorem fin_three_map_le_iff (K L : PreAbstractSimplicialComplex (Fin 3)) (r : Fin 3 → Fin 3) :
    PreAbstractSimplicialComplex.map K r ≤ L ↔ ∀ s ∈ K, s.image r ∈ L :=
  map_le_iff r

/-- The same criterion for a vertex map of complexes on `Fin 3`. -/
theorem fin_three_vertexMap_map_le_iff (K L : PreAbstractSimplicialComplex (Fin 3))
    (f : VertexMap K L) :
    PreAbstractSimplicialComplex.map K f ≤ L ↔ ∀ s ∈ K, s.image f ∈ L :=
  f.map_le_iff

section Contraction

open CategoryTheory

private def finiteComplex (faces : Finset (Finset (Fin 3)))
    (nonempty : ∀ s ∈ faces, Finset.Nonempty s)
    (closed : ∀ s t : Finset (Fin 3), s ∈ faces → t.Nonempty → t ⊆ s → t ∈ faces) :
    FiniteComplex 3 :=
  ⟨faces, nonempty, fun {s t} => closed s t⟩

private def path : FiniteComplex 3 :=
  finiteComplex {{0}, {1}, {2}, {0, 1}, {0, 2}} (by decide +kernel) (by decide +kernel)

private def edge : FiniteComplex 3 :=
  finiteComplex {{0}, {1}, {0, 1}} (by decide +kernel) (by decide +kernel)

private def triangle : FiniteComplex 3 :=
  finiteComplex {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}
    (by decide +kernel) (by decide +kernel)

private theorem pathLeTriangle : path.toPre ≤ triangle.toPre := by
  have h : ∀ s, s ∈ path.faces → s ∈ triangle.faces := by decide +kernel
  exact fun s hs => h s hs

private theorem triangleCollapsesToEdge : CollapsesTo triangle.toPre edge.toPre :=
  FiniteComplex.collapsesTo_of_checkSteps (steps := [({0, 2}, {0, 1, 2}), ({2}, {1, 2})])
    (by decide +kernel)

private theorem edgeLeTriangle : edge.toPre ≤ triangle.toPre := triangleCollapsesToEdge.le

private def contractVertex (v : Fin 3) : Fin 3 := if v = 2 then 1 else v

private theorem contractFaces :
    ∀ s : Finset (Fin 3), s ∈ path.toPre → s.image contractVertex ∈ edge.toPre := by
  decide +kernel

private noncomputable def contraction : VertexMap path.toPre edge.toPre :=
  VertexMap.ofFaceImage contractVertex contractFaces

example : contraction 2 = 1 := by
  simp only [contraction, VertexMap.ofFaceImage_apply]
  decide

private theorem contractionContiguous :
    Contiguous
      (VertexMap.comp contraction (inclusionVertexMap edgeLeTriangle))
      (inclusionVertexMap pathLeTriangle) := by
  apply (contiguous_iff_faceImage_union _ _).2
  change ∀ s : Finset (Fin 3), s ∈ path.toPre →
    s.image contractVertex ∪ s.image id ∈ triangle.toPre
  decide +kernel

example (k : Type) [Field k] (n : ℕ) :
    IsIso (simplicialHomologyIncl k edgeLeTriangle n) ∧
      simplicialHomologyMap k contraction n ≫ simplicialHomologyIncl k edgeLeTriangle n =
        simplicialHomologyIncl k pathLeTriangle n := by
  refine ⟨triangleCollapsesToEdge.isIso_simplicialHomologyIncl k edgeLeTriangle n, ?_⟩
  simpa only [simplicialHomologyMap_comp, simplicialHomologyMap_inclusion] using
    Contiguous.simplicialHomologyMap_eq k contractionContiguous n

end Contraction

end TDA.Simplicial.VertexMapClientExamples
