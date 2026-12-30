import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

set_option autoImplicit false

open SimpleGraph unitInterval Topology

namespace TDA.Reeb.GraphRealization

universe u v w

noncomputable section

section Realization

variable {V : Type u} (G : SimpleGraph V)

def Cells : Type u := V ⊕ Σ _ : G.Dart, unitInterval

instance instTopologicalSpaceCells : TopologicalSpace (Cells G) :=
  @instTopologicalSpaceSum V (Σ _ : G.Dart, unitInterval) ⊥ inferInstance

inductive CellRel : Cells G → Cells G → Prop
  | symm (d : G.Dart) (t : unitInterval) : CellRel (.inr ⟨d, t⟩) (.inr ⟨d.symm, σ t⟩)
  | start (d : G.Dart) : CellRel (.inr ⟨d, 0⟩) (.inl d.fst)

def Realization : Type u := Quot (CellRel G)

instance instTopologicalSpaceRealization : TopologicalSpace (Realization G) :=
  inferInstanceAs (TopologicalSpace (Quot (CellRel G)))

end Realization

end

end TDA.Reeb.GraphRealization
