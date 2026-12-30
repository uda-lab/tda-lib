import TDA.Persistence.Reduction.OptimalVolumes

/-!
# Bandwidth-restricted stable volumes

The candidate definitions use the existing compatible face order, grades, chains and
boundary. Their minimum-support predicates state conditional minimization without asserting
that a candidate set is nonempty.
-/

universe u

namespace TDA.Persistence.Reduction

open TDA.Persistence TDA.Simplicial TDA.Filtration

variable {V : Type u} [LinearOrder V]
variable {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]
variable {f : FilterFunction K ℝ}
variable (k : Type u) [Field k] [DecidableEq k]

/-- The Definition 6 candidate set for a birth–death pair and positive real bandwidth `δ`,
using the existing ordered faces, grades and boundary. -/
def stableVolumeCandidates (e : CompatibleOrder f) {p : ℕ}
    (b : Face K p) (d : Face K (p + 1)) (δ : ℝ) : Set (Chain K k (p + 1)) :=
  {v | v d = 1 ∧
    (∀ s : Face K (p + 1), v s ≠ 0 →
      s = d ∨
        (degreewiseFaceIndex e (p + 1) s < degreewiseFaceIndex e (p + 1) d ∧
          f.value ⟨b.1, b.2.1⟩ + δ ≤ f.value ⟨s.1, s.2.1⟩)) ∧
    ∀ s : Face K p,
      f.value ⟨b.1, b.2.1⟩ + δ ≤ f.value ⟨s.1, s.2.1⟩ →
      degreewiseFaceIndex e p s < degreewiseFaceIndex e (p + 1) d →
      (boundary K k p v) s = 0}

/-- For a birth–death pair and positive real bandwidth `δ`, a minimum-support member of
`stableVolumeCandidates` (Definition 6, p. 691, Eqs. 49–50). -/
def IsStableVolume (e : CompatibleOrder f) {p : ℕ}
    (b : Face K p) (d : Face K (p + 1)) (δ : ℝ)
    (v : Chain K k (p + 1)) : Prop :=
  v ∈ stableVolumeCandidates k e b d δ ∧
    ∀ w : Chain K k (p + 1), w ∈ stableVolumeCandidates k e b d δ →
      v.support.card ≤ w.support.card

/-- For a birth–death pair and positive real bandwidth `δ`, Definition 7's candidate set,
taking a chain `o` as data. Its source use takes `o` to be an optimal volume (p. 694). -/
def stableSubVolumes (e : CompatibleOrder f) {p : ℕ}
    (b : Face K p) (d : Face K (p + 1)) (δ : ℝ)
    (o : Chain K k (p + 1)) : Set (Chain K k (p + 1)) :=
  {v | v ∈ stableVolumeCandidates k e b d δ ∧ v.support ⊆ o.support}

/-- For a birth–death pair and positive real bandwidth `δ`, a minimum-support member of
`stableSubVolumes` for a supplied optimal volume `o`, as in Definition 7, p. 694. -/
def IsStableSubVolume (e : CompatibleOrder f) {p : ℕ}
    (b : Face K p) (d : Face K (p + 1)) (δ : ℝ)
    (o : Chain K k (p + 1)) (v : Chain K k (p + 1)) : Prop :=
  v ∈ stableSubVolumes k e b d δ o ∧
    ∀ w : Chain K k (p + 1), w ∈ stableSubVolumes k e b d δ o →
      v.support.card ≤ w.support.card

omit [DecidableEq k] in
/-- A nonempty stable-volume candidate set has a minimum-support member. -/
theorem exists_isStableVolume_of_nonempty
    (e : CompatibleOrder f) {p : ℕ} (b : Face K p) (d : Face K (p + 1)) (δ : ℝ)
    (hne : (stableVolumeCandidates k e b d δ).Nonempty) :
    ∃ v : Chain K k (p + 1), IsStableVolume k e b d δ v := by
  classical
  rcases hne with ⟨v, hv⟩
  let P : ℕ → Prop := fun n =>
    ∃ w : Chain K k (p + 1), w ∈ stableVolumeCandidates k e b d δ ∧ w.support.card = n
  have hP : ∃ n, P n := ⟨v.support.card, v, hv, rfl⟩
  let n := Nat.find hP
  have hn : P n := Nat.find_spec hP
  rcases hn with ⟨w, hw, hnw⟩
  refine ⟨w, hw, ?_⟩
  intro w' hw'
  rw [hnw]
  exact Nat.find_min' hP ⟨w', hw', rfl⟩

omit [DecidableEq k] in
/-- A nonempty stable-sub-volume candidate set has a minimum-support member. -/
theorem exists_isStableSubVolume_of_nonempty
    (e : CompatibleOrder f) {p : ℕ} (b : Face K p) (d : Face K (p + 1)) (δ : ℝ)
    (o : Chain K k (p + 1))
    (hne : (stableSubVolumes k e b d δ o).Nonempty) :
    ∃ v : Chain K k (p + 1), IsStableSubVolume k e b d δ o v := by
  classical
  rcases hne with ⟨v, hv⟩
  let P : ℕ → Prop := fun n =>
    ∃ w : Chain K k (p + 1), w ∈ stableSubVolumes k e b d δ o ∧ w.support.card = n
  have hP : ∃ n, P n := ⟨v.support.card, v, hv, rfl⟩
  let n := Nat.find hP
  have hn : P n := Nat.find_spec hP
  rcases hn with ⟨w, hw, hnw⟩
  refine ⟨w, hw, ?_⟩
  intro w' hw'
  rw [hnw]
  exact Nat.find_min' hP ⟨w', hw', rfl⟩

end TDA.Persistence.Reduction
