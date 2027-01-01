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

def quotMk (x : Cells G) : Realization G := Quot.mk _ x

theorem isQuotientMap_quotMk : IsQuotientMap (quotMk G) := isQuotientMap_quot_mk

section lift

variable {Y : Type*}

def lift (fv : V → Y) (fe : G.Dart → unitInterval → Y)
    (hsymm : ∀ d t, fe d.symm (σ t) = fe d t) (hstart : ∀ d, fe d 0 = fv d.fst) :
    Realization G → Y :=
  Quot.lift (Sum.elim fv fun p => fe p.1 p.2) fun _ _ h => by
    cases h with
    | symm d t => exact (hsymm d t).symm
    | start d => exact hstart d

variable (fv : V → Y) (fe : G.Dart → unitInterval → Y)
  (hsymm : ∀ d t, fe d.symm (σ t) = fe d t) (hstart : ∀ d, fe d 0 = fv d.fst)

theorem continuous_lift [TopologicalSpace Y] (hfe : ∀ d, Continuous (fe d)) :
    Continuous (lift G fv fe hsymm hstart) := by
  let _ : TopologicalSpace V := ⊥
  rw [(isQuotientMap_quotMk G).continuous_iff]
  change Continuous (Sum.elim fv fun p : Σ _ : G.Dart, unitInterval => fe p.1 p.2)
  exact continuous_sum_dom.2 ⟨continuous_bot, continuous_sigma hfe⟩

end lift

section continuousLift

variable {Y : Type*} [TopologicalSpace Y] (fv : V → Y) (fe : G.Dart → C(unitInterval, Y))
  (hsymm : ∀ d t, fe d.symm (σ t) = fe d t) (hstart : ∀ d, fe d 0 = fv d.fst)

def continuousLift : C(Realization G, Y) :=
  ⟨lift G fv (fun d => fe d) hsymm hstart,
    continuous_lift G fv (fun d => fe d) hsymm hstart fun d => (fe d).continuous⟩

end continuousLift

end Realization

end

end TDA.Reeb.GraphRealization
