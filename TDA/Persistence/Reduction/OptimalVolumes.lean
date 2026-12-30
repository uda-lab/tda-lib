import TDA.Persistence.Reduction.PersistentVolumes

/-!
# Optimal volumes for persistence pairs

An optimal volume is a member of the persistent-volume constraint set with least support
cardinality.
-/

universe u w

namespace TDA.Persistence.Reduction

open TDA.Persistence TDA.Simplicial TDA.Filtration

variable {V : Type u} [LinearOrder V]
variable {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]
variable {α : Type w} [LinearOrder α] {f : FilterFunction K α}
variable (k : Type u) [Field k] [DecidableEq k]

/-- For a birth–death pair, a chain in `persistentVolumes` with minimum support cardinality,
as in §2.3, p. 679, Eq. 10. -/
def IsOptimalVolume (e : CompatibleOrder f) {p : ℕ}
    (b : Face K p) (d : Face K (p + 1)) (v : Chain K k (p + 1)) : Prop :=
  v ∈ persistentVolumes k e b d ∧
    ∀ w : Chain K k (p + 1), w ∈ persistentVolumes k e b d →
      v.support.card ≤ w.support.card

/-- Every persistence pair on a finite complex has an optimal volume. The minimum is taken
over support cardinalities of members of `persistentVolumes`. -/
theorem exists_optimalVolume_of_isPersistencePair
    (e : CompatibleOrder f) {p : ℕ} (b : Face K p) (d : Face K (p + 1))
    (hpair : IsPersistencePair k e b d) :
    ∃ v : Chain K k (p + 1), IsOptimalVolume k e b d v := by
  classical
  obtain ⟨v, hv⟩ := exists_persistentVolume_of_isPersistencePair k e b d hpair
  let P : ℕ → Prop := fun n =>
    ∃ w : Chain K k (p + 1), w ∈ persistentVolumes k e b d ∧ w.support.card = n
  have hP : ∃ n, P n := ⟨v.support.card, v, hv, rfl⟩
  let n := Nat.find hP
  have hn : P n := Nat.find_spec hP
  rcases hn with ⟨w, hw, hnw⟩
  refine ⟨w, hw, ?_⟩
  intro w' hw'
  rw [hnw]
  exact Nat.find_min' hP ⟨w', hw', rfl⟩

end TDA.Persistence.Reduction
