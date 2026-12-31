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

/-- The library candidate set for a birth–death pair and any real bandwidth `δ`, using the
existing ordered faces, grades and boundary. Correspondence locator:
`Obayashi23-VoR`, Definition 6, p. 691, Eqs. 49–50. -/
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

/-- For a birth–death pair and any real bandwidth `δ`, a minimum-support member of the library's
`stableVolumeCandidates`. Correspondence locator: `Obayashi23-VoR`, Definition 6, p. 691,
Eqs. 49–50. -/
def IsStableVolume (e : CompatibleOrder f) {p : ℕ}
    (b : Face K p) (d : Face K (p + 1)) (δ : ℝ)
    (v : Chain K k (p + 1)) : Prop :=
  v ∈ stableVolumeCandidates k e b d δ ∧
    ∀ w : Chain K k (p + 1), w ∈ stableVolumeCandidates k e b d δ →
      v.support.card ≤ w.support.card

/-- The library candidate set for a birth–death pair, any real bandwidth `δ` and any supplied
chain `o`. Correspondence locator: `Obayashi23-VoR`, Definition 7, p. 694. -/
def stableSubVolumes (e : CompatibleOrder f) {p : ℕ}
    (b : Face K p) (d : Face K (p + 1)) (δ : ℝ)
    (o : Chain K k (p + 1)) : Set (Chain K k (p + 1)) :=
  {v | v ∈ stableVolumeCandidates k e b d δ ∧ v.support ⊆ o.support}

/-- For a birth–death pair, any real bandwidth `δ` and any supplied chain `o`, a minimum-support
member of the library's `stableSubVolumes`. Correspondence locator: `Obayashi23-VoR`, Definition 7,
p. 694. -/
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
  obtain ⟨v, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun w : Chain K k (p + 1) => w ∈ stableVolumeCandidates k e b d δ)
    (fun w => w.support.card) hne
  refine ⟨v, hmin.1, ?_⟩
  intro w hw
  exact not_lt.mp (hmin.not_lt hw)

omit [DecidableEq k] in
/-- A nonempty stable-sub-volume candidate set has a minimum-support member. -/
theorem exists_isStableSubVolume_of_nonempty
    (e : CompatibleOrder f) {p : ℕ} (b : Face K p) (d : Face K (p + 1)) (δ : ℝ)
    (o : Chain K k (p + 1))
    (hne : (stableSubVolumes k e b d δ o).Nonempty) :
    ∃ v : Chain K k (p + 1), IsStableSubVolume k e b d δ o v := by
  classical
  obtain ⟨v, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun w : Chain K k (p + 1) => w ∈ stableSubVolumes k e b d δ o)
    (fun w => w.support.card) hne
  refine ⟨v, hmin.1, ?_⟩
  intro w hw
  exact not_lt.mp (hmin.not_lt hw)

end TDA.Persistence.Reduction
