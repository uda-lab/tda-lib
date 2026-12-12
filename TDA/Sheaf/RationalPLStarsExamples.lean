import TDA.Sheaf.RationalPLStars
import Mathlib.Data.Fin.VecNotation

/-! Exact computations of cuts, stars and arrow endpoints for rational PL inputs. -/

namespace TDA.Sheaf.RationalPLStarsExamples

open RationalPLStars RealStratification AlternatingDiagram
open TopologicalSpace

private def emptyPL : PL 0 :=
  (Fin.elim0, [])

example : cuts emptyPL (1, 0) = [] := by decide +kernel

example : cuts (⟨Fin.elim0, [∅]⟩ : PL 0) (1, 0) = [] := by decide +kernel

example : List.ofFn (win (cuts emptyPL (1, 0))) = [(none, none)] := by decide +kernel

example : K emptyPL = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro s hs
  obtain ⟨i, _⟩ := (mem_K.1 hs).1
  exact i.elim0

example : star (pReal emptyPL (1, 0) 1) 0 = (⊤ : Opens realLine) := by
  rw [← win_ok emptyPL (1, 0) one_pos]
  ext x
  change x ∈ Ω 1 (none, none) ↔ x ∈ (⊤ : Opens realLine)
  refine (mem_Ω (a := 1) (W := (none, none)) (x := x)).trans ?_
  simp

example : ¬ ∃ i j, Arrow (orient (cuts emptyPL (1, 0)).length) i j := by decide +kernel

private def coincident : PL 2 :=
  (![(-3 / 2, 2), (-3 / 2, 2)], [∅])

example : List.ofFn (heights coincident (1, 0)) = [-3 / 2, -3 / 2] := by decide +kernel

example : cuts coincident (1, 0) = [-3 / 2] := by decide +kernel

example : List.ofFn (win (cuts coincident (1, 0))) =
    [(none, some (-3 / 2)), (none, none), (some (-3 / 2), none)] := by decide +kernel

example : ({0} : Finset (Fin 2)) ∈ K coincident := singleton_mem_K _ _

example : ({1} : Finset (Fin 2)) ∈ K coincident := singleton_mem_K _ _

example : ({0, 1} : Finset (Fin 2)) ∉ K coincident := by
  rw [mem_K]
  decide +kernel

private def tied : PL 3 :=
  (![(-1 / 4, 1), (3 / 2, 2), (-1 / 4, 3)], [{0, 1}, ∅])

private def negativeCovector : ℚ × ℚ := (-2, 0)

example : List.ofFn (heights tied negativeCovector) = [1 / 2, -3, 1 / 2] := by decide +kernel

example : cuts tied negativeCovector = [-3, 1 / 2] := by decide +kernel

example : ({0, 1} : Finset (Fin 3)) ∈ K tied := by
  rw [mem_K]
  decide +kernel

example : ({2} : Finset (Fin 3)) ∈ K tied := singleton_mem_K _ _

example : List.ofFn (win (cuts tied negativeCovector)) =
    [(none, some (-3)), (none, some (1 / 2)), (some (-3), some (1 / 2)),
      (some (-3), none), (some (1 / 2), none)] := by decide +kernel

example : contains (win (cuts tied negativeCovector) 2) 0 = true ∧
    contains (win (cuts tied negativeCovector) 2) (-3) = false ∧
    contains (win (cuts tied negativeCovector) 2) (1 / 2) = false := by decide +kernel

example : (3 / 4 : ℝ) ∈ star (pReal tied negativeCovector 2) 2 := by
  have ha : (0 : ℝ) < 2 := by norm_num
  have hx : (2 : ℝ) * ((3 / 8 : ℚ) : ℝ) = 3 / 4 := by norm_num
  rw [← win_ok tied negativeCovector ha, ← hx]
  exact (contains_iff ha (win (cuts tied negativeCovector) 2) (3 / 8)).1 (by decide +kernel)

example :
    let o := orient (cuts tied negativeCovector).length
    List.ofFn (fun e => ((src o e).val, (tgt o e).val)) =
      [(1, 0), (1, 2), (3, 2), (3, 4)] := by decide +kernel

end TDA.Sheaf.RationalPLStarsExamples
