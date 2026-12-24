import TDA.Reeb.Complexity.Subdivision
import TDA.Reeb.Complexity.LayersExamples

open CategoryTheory

namespace TDA.Reeb.Complexity.Examples

private def singleton (q : ℚ) : Grid 0 where
  q _ := q
  increasing := by
    intro i j hij
    omega

private def interiorGrid : Σ k : ℕ, Grid k :=
  unionGrid twoLevelGrid (singleton (1 / 2))

private theorem interior_extends : Extends twoLevelGrid interiorGrid.2 :=
  unionGrid_extends_left _ _

private def splitInterior (L : Layers 1) : Layers interiorGrid.1 :=
  splitLayers twoLevelGrid interiorGrid.2 interior_extends L

example : List.ofFn interiorGrid.2.q = [0, 1 / 2, 1] := by decide +kernel

example : List.ofFn (splitInterior singleArc).verts = [1, 1, 1] ∧
    List.ofFn (splitInterior singleArc).arcs = [1, 1] := by decide +kernel

example : List.ofFn (splitInterior parallelArcs).verts = [1, 2, 1] ∧
    List.ofFn (splitInterior parallelArcs).arcs = [2, 2] := by decide +kernel

private def lowerGap : Fin interiorGrid.1 := ⟨0, by decide +kernel⟩

private def upperGap : Fin interiorGrid.1 := ⟨1, by decide +kernel⟩

example : ∀ z : Fin 2,
    ((splitInterior parallelArcs).right lowerGap (Fin.cast (by decide +kernel) z)).val = z.val ∧
    ((splitInterior parallelArcs).left upperGap (Fin.cast (by decide +kernel) z)).val = z.val := by
  decide +kernel

private def exteriorLevels : Grid 1 where
  q := ![-1, 1]
  increasing := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *

private def exteriorGrid : Σ k : ℕ, Grid k :=
  unionGrid oneLevelGrid exteriorLevels

private def splitExterior (L : Layers 0) : Layers exteriorGrid.1 :=
  splitLayers oneLevelGrid exteriorGrid.2 (unionGrid_extends_left _ _) L

example : List.ofFn exteriorGrid.2.q = [-1, 0, 1] := by decide +kernel

example : List.ofFn (splitExterior oneVertex).verts = [0, 1, 0] ∧
    List.ofFn (splitExterior oneVertex).arcs = [0, 0] := by decide +kernel

example : List.ofFn (splitExterior zeroVertices).verts = [0, 0, 0] ∧
    List.ofFn (splitExterior zeroVertices).arcs = [0, 0] := by decide +kernel

example : let coincident := unionGrid (singleton (1 / 2)) (singleton (2 / 4))
    coincident.1 = 0 ∧ List.ofFn coincident.2.q = [1 / 2] := by decide +kernel

example : IsoYes interiorGrid.2 (splitInterior singleArc)
    (splitLayers interiorGrid.2 interiorGrid.2 Set.Subset.rfl (splitInterior singleArc)) :=
  (splitIsoYes_iff interior_extends Set.Subset.rfl singleArc (splitInterior singleArc)).2
    ⟨(splitIso interior_extends singleArc).symm⟩

example : ReebAt interiorGrid.2 (splitInterior singleArc)
    (splitLayers interiorGrid.2 interiorGrid.2 Set.Subset.rfl (splitInterior singleArc)) 1 :=
  (splitReebAt_iff interior_extends Set.Subset.rfl singleArc (splitInterior singleArc) 1).2
    ⟨(Interleaving.refl 1 _).isoRight
      (intervalComponentsOver.mapIso (splitIso interior_extends singleArc).symm)⟩

end TDA.Reeb.Complexity.Examples
