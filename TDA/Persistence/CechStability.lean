import TDA.Filtration.CechDisplacement
import TDA.Persistence.FiniteFilterStability
import TDA.Persistence.RipsStability

/-!
# Same-label displacement stability of Čech diagrams

On a fixed finite ordered label type, moving every labelled point in a common pseudometric
ambient space by at most the displacement `δ` changes every Čech value by at most `δ`. The
existing finite-face stability theorem then bounds the Čech diagrams, with their
occurrence multiplicity and essential bars, by `δ` in every homological degree. Under
distance-compatible label metrics the Rips diagrams are bounded by `2 * δ`.
-/

universe w u

namespace TDA.Persistence.Cech

open TDA.Filtration

variable {X : Type w} [PseudoMetricSpace X] {V : Type u} [LinearOrder V] [Fintype V]

omit [LinearOrder V] in
theorem faceSupDifference_filter_le (p q : V → X) :
    faceSupDifference (Cech.filter p) (Cech.filter q) ≤ Cech.displacement p q := by
  classical
  apply (Finset.fold_max_le _).mpr
  exact ⟨Cech.displacement_nonneg p q,
    fun s _ => Cech.abs_filter_value_sub_le_displacement p q s⟩

/-- Čech diagram stability in the same-label displacement, retaining precisely the
existing ordered-vertex, finite-carrier and coefficient-field assumptions. -/
theorem bottleneck_dgm_le_displacement (k : Type u) [Field k] (p q : V → X) (n : ℕ) :
    bottleneck (dgm k (Cech.filter p) n) (dgm k (Cech.filter q) n) ≤
      ENNReal.ofReal (Cech.displacement p q) :=
  (bottleneck_dgm_le_faceSupDifference k (Cech.filter p) (Cech.filter q) n).trans
    (ENNReal.ofReal_le_ofReal (faceSupDifference_filter_le p q))

/-- If every labelled point moves by distance at most the real budget `ε`, the bottleneck
distance between the full Čech diagrams is at most `ENNReal.ofReal ε`. -/
theorem bottleneck_dgm_le_of_dist_le (k : Type u) [Field k] (p q : V → X) {ε : ℝ}
    (h : ∀ v, dist (p v) (q v) ≤ ε) (n : ℕ) :
    bottleneck (dgm k (Cech.filter p) n) (dgm k (Cech.filter q) n) ≤ ENNReal.ofReal ε := by
  apply (bottleneck_dgm_le_displacement k p q n).trans
  rcases le_total 0 ε with hε | hε
  · exact ENNReal.ofReal_le_ofReal ((Cech.displacement_le_iff p q ε).2 ⟨hε, h⟩)
  · rw [ENNReal.ofReal_of_nonpos hε, ← ENNReal.ofReal_zero]
    exact ENNReal.ofReal_le_ofReal ((Cech.displacement_le_iff p q 0).2
      ⟨le_rfl, fun v => (h v).trans hε⟩)

/-- If the bottleneck distance between the full Čech diagrams exceeds `ENNReal.ofReal ε`,
some labelled point moved by more than the real budget `ε`. -/
theorem exists_lt_dist_of_ofReal_lt_bottleneck_dgm (k : Type u) [Field k] (p q : V → X)
    {ε : ℝ} (n : ℕ)
    (h : ENNReal.ofReal ε <
      bottleneck (dgm k (Cech.filter p) n) (dgm k (Cech.filter q) n)) :
    ∃ v, ε < dist (p v) (q v) := by
  by_contra hne
  have hle : ∀ v, dist (p v) (q v) ≤ ε := fun v => not_lt.mp fun hv => hne ⟨v, hv⟩
  exact (not_le.mpr h) (bottleneck_dgm_le_of_dist_le k p q hle n)

/-- Under distance-compatible label metrics, the Rips diagrams move by at most twice
the same-label displacement. -/
theorem bottleneck_rips_dgm_le_two_mul_displacement (k : Type u) [Field k]
    (d e : MetricSpace V) (p q : V → X)
    (hd : ∀ v w, d.dist v w = dist (p v) (p w)) (he : ∀ v w, e.dist v w = dist (q v) (q w))
    (n : ℕ) :
    bottleneck (dgm k (Rips.filter d) n) (dgm k (Rips.filter e) n) ≤
      ENNReal.ofReal (2 * Cech.displacement p q) :=
  (Rips.bottleneck_dgm_le_pairwiseDiscrepancy k d e n).trans
    (ENNReal.ofReal_le_ofReal (Cech.pairwiseDiscrepancy_le_two_mul_displacement d e p q hd he))

end TDA.Persistence.Cech
