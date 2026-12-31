import ComparatorChallenge.ReferenceReebGraphRealization
import ComparatorChallenge.ReferenceReebInterval
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.ProjIcc

open SimpleGraph Topology Set CategoryTheory

local notation "σ" => unitInterval.symm

universe u

namespace TDA.Reeb.GraphPL

open TDA.Reeb.GraphRealization

noncomputable section

section dartHeight

variable {V : Type u} {G : SimpleGraph V} (h : V → ℝ)

def dartHeight (d : G.Dart) (t : unitInterval) : ℝ :=
  (1 - (t : ℝ)) * h d.fst + (t : ℝ) * h d.snd

theorem continuous_dartHeight (d : G.Dart) : Continuous (dartHeight h d) := by
  unfold dartHeight
  fun_prop

theorem dartHeight_symm (d : G.Dart) (t : unitInterval) :
    dartHeight h d.symm (σ t) = dartHeight h d t := by
  show (1 - (σ t : ℝ)) * h d.snd + (σ t : ℝ) * h d.fst =
    (1 - (t : ℝ)) * h d.fst + (t : ℝ) * h d.snd
  rw [unitInterval.coe_symm_eq]
  ring

@[simp] theorem dartHeight_zero (d : G.Dart) : dartHeight h d 0 = h d.fst := by
  simp [dartHeight]

end dartHeight

section plHeight

variable {V : Type u} (G : SimpleGraph V) (h : V → ℝ)

def plHeight : C(Realization G, ℝ) :=
  continuousLift G h (fun d => ⟨dartHeight h d, continuous_dartHeight h d⟩)
    (fun d t => dartHeight_symm h d t) (fun d => dartHeight_zero h d)

end plHeight

end

end TDA.Reeb.GraphPL
