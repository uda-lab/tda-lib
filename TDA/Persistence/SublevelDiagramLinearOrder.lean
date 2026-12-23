import TDA.Persistence.SublevelDiagram
import TDA.Persistence.SimplicialOrderFree

set_option autoImplicit false

/-!
# The sublevel diagram does not depend on the vertex order

`dgm k f n` is built from the ordered simplicial homology of the grade filtration of `f`.  For
two linear orders on the vertices the grade homology modules are isomorphic
(`simplicialHomologyPModuleIso_of_linearOrder`), so their rank barcodes and the diagrams agree
(`dgm_congr_linearOrder`).
-/

namespace TDA.Persistence

open TDA.Simplicial TDA.Filtration CategoryTheory

universe u w

/-- The sublevel diagram does not depend on the linear order of the vertices: for every
coefficient field, value order, filter and degree, the diagrams for two orders agree. -/
theorem dgm_congr_linearOrder {V : Type u} (o₁ o₂ : LinearOrder V) (k : Type u) [Field k]
    {α : Type w} [LinearOrder α] {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] (f : FilterFunction K α) (n : ℕ) :
    (letI := o₁; dgm k f n) = (letI := o₂; dgm k f n) := by
  have h : @gradeHomologyBarcode V o₁ k _ α _ K _ f n =
      @gradeHomologyBarcode V o₂ k _ α _ K _ f n :=
    @rankBarcode_eq_of_iso _ _ _ _ _
      (fun i => @gradeHomology_finiteDimensional V o₁ k _ α _ K _ f n i)
      (fun i => @gradeHomology_finiteDimensional V o₂ k _ α _ K _ f n i)
      (simplicialHomologyPModuleIso_of_linearOrder k o₁ o₂ f.gradeFiltration n)
  unfold dgm
  rw [h]

end TDA.Persistence
