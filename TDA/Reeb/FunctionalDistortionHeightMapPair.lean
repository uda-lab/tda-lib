import TDA.Reeb.FunctionalDistortion
import TDA.Reeb.HeightMapPair

universe u

namespace TDA.Reeb

open Set
open scoped NNReal ENNReal

private theorem mem_functionalDistortionCorrespondence_iff
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) (ψ : C(Y, X)) (p : X × Y) :
    p ∈ functionalDistortionCorrespondence φ ψ ↔
      p.2 = φ p.1 ∨ p.1 = ψ p.2 := by
  constructor
  · intro hp
    change p ∈ Set.range (fun x : X => (x, φ x)) ∪
      Set.range (fun y : Y => (ψ y, y)) at hp
    rcases hp with ⟨x, hx⟩ | ⟨y, hy⟩
    · have h₁ := congrArg Prod.fst hx
      have h₂ := congrArg Prod.snd hx
      left
      calc
        p.2 = φ x := h₂.symm
        _ = φ p.1 := congrArg φ h₁
    · have h₁ := congrArg Prod.fst hy
      have h₂ := congrArg Prod.snd hy
      right
      calc
        p.1 = ψ y := h₁.symm
        _ = ψ p.2 := congrArg ψ h₂
  · rintro (h | h)
    · change p ∈ Set.range (fun x : X => (x, φ x)) ∪
        Set.range (fun y : Y => (ψ y, y))
      left
      refine ⟨p.1, ?_⟩
      exact Prod.ext rfl h.symm
    · change p ∈ Set.range (fun x : X => (x, φ x)) ∪
        Set.range (fun y : Y => (ψ y, y))
      right
      refine ⟨p.2, ?_⟩
      exact Prod.ext h.symm rfl

private theorem coe_le_three_mul (r : ℝ≥0) :
    (r : ℝ) ≤ ((3 * r : ℝ≥0) : ℝ) := by
  apply NNReal.coe_le_coe.mpr
  calc
    r = 1 * r := by simp
    _ ≤ 3 * r := mul_le_mul_of_nonneg_right (by norm_num) (show 0 ≤ r from zero_le)

private theorem startConnector
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, ℝ)} {g : C(Y, ℝ)} {r : ℝ≥0}
    (P : HeightMapPair f g r) (x : X) (y : Y)
    (hmem : (x, y) ∈ functionalDistortionCorrespondence P.φ P.ψ) :
    ∃ γ : Path y (P.φ x), ∀ t,
      |g (γ t) - f x| ≤ ((3 * r : ℝ≥0) : ℝ) := by
  have h := (mem_functionalDistortionCorrespondence_iff P.φ P.ψ (x, y)).1 hmem
  rcases h with hgraph | hswap
  · have hgraph' : y = P.φ x := by simpa using hgraph
    subst y
    refine ⟨Path.refl (P.φ x), ?_⟩
    intro t
    change |g (P.φ x) - f x| ≤ ((3 * r : ℝ≥0) : ℝ)
    have hr := coe_le_three_mul r
    exact (P.hφ x).trans hr
  · have hswap' : x = P.ψ y := by simpa using hswap
    subst x
    obtain ⟨γ, hγ⟩ := P.hφψ y
    refine ⟨γ, ?_⟩
    intro t
    have hy : |g y - f (P.ψ y)| ≤ (r : ℝ) :=
      (abs_sub_comm _ _).trans_le (P.hψ y)
    calc
      |g (γ t) - f (P.ψ y)| ≤
          |g (γ t) - g y| + |g y - f (P.ψ y)| := abs_sub_le _ _ _
      _ ≤ ((r + r : ℝ≥0) : ℝ) + (r : ℝ) := add_le_add (hγ t) hy
      _ = ((3 * r : ℝ≥0) : ℝ) := by push_cast; ring

private theorem endConnector
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, ℝ)} {g : C(Y, ℝ)} {r : ℝ≥0}
    (P : HeightMapPair f g r) (x : X) (y : Y)
    (hmem : (x, y) ∈ functionalDistortionCorrespondence P.φ P.ψ) :
    ∃ γ : Path (P.φ x) y, ∀ t,
      |g (γ t) - f x| ≤ ((3 * r : ℝ≥0) : ℝ) := by
  obtain ⟨γ, hγ⟩ := startConnector P x y hmem
  refine ⟨γ.symm, ?_⟩
  intro t
  change |g (γ (unitInterval.symm t)) - f x| ≤ _
  exact hγ (unitInterval.symm t)

private theorem mapHeightBand
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, ℝ)} {g : C(Y, ℝ)} {r : ℝ≥0}
    (P : HeightMapPair f g r) {p q : X × Y}
    (hp : p ∈ functionalDistortionCorrespondence P.φ P.ψ)
    (hq : q ∈ functionalDistortionCorrespondence P.φ P.ψ)
    (B : HeightBandPath f p.1 q.1) :
    ∃ C : HeightBandPath g p.2 q.2,
      C.upper - C.lower = (B.upper - B.lower) +
        ((3 * r + 3 * r : ℝ≥0) : ℝ) := by
  obtain ⟨left, hleft⟩ := startConnector P p.1 p.2 hp
  obtain ⟨right, hright⟩ := endConnector P q.1 q.2 hq
  have hpband : f p.1 ∈ Set.Icc B.lower B.upper := by
    have h := B.height_mem 0
    rw [B.path.source] at h
    exact h
  have hqband : f q.1 ∈ Set.Icc B.lower B.upper := by
    have h := B.height_mem 1
    rw [B.path.target] at h
    exact h
  have hmiddle (t : unitInterval) :
      g (P.φ (B.path t)) ∈ Set.Icc (B.lower - (r : ℝ))
        (B.upper + (r : ℝ)) := by
    rcases B.height_mem t with ⟨hflo, hfhi⟩
    rcases abs_le.mp (P.hφ (B.path t)) with ⟨hφlo, hφhi⟩
    constructor
    · linarith
    · linarith
  have hR : (r : ℝ) ≤ ((3 * r : ℝ≥0) : ℝ) := by
    exact coe_le_three_mul r
  have hleftBand (t : unitInterval) :
      g (left t) ∈ Set.Icc (B.lower - ((3 * r : ℝ≥0) : ℝ))
        (B.upper + ((3 * r : ℝ≥0) : ℝ)) := by
    rcases abs_le.mp (hleft t) with ⟨hlo', hhi'⟩
    rcases hpband with ⟨hlo, hhi⟩
    constructor <;> linarith
  have hrightBand (t : unitInterval) :
      g (right t) ∈ Set.Icc (B.lower - ((3 * r : ℝ≥0) : ℝ))
        (B.upper + ((3 * r : ℝ≥0) : ℝ)) := by
    rcases abs_le.mp (hright t) with ⟨hlo', hhi'⟩
    rcases hqband with ⟨hlo, hhi⟩
    constructor <;> linarith
  let middle : Path (P.φ p.1) (P.φ q.1) := B.path.map P.φ.continuous
  have hmiddleBand (t : unitInterval) :
      g (middle t) ∈ Set.Icc (B.lower - ((3 * r : ℝ≥0) : ℝ))
        (B.upper + ((3 * r : ℝ≥0) : ℝ)) := by
    change g (P.φ (B.path t)) ∈ _
    rcases hmiddle t with ⟨hlo, hhi⟩
    constructor <;> linarith
  let fullPath : Path p.2 q.2 := (left.trans middle).trans right
  have hfull (t : unitInterval) :
      g (fullPath t) ∈ Set.Icc (B.lower - ((3 * r : ℝ≥0) : ℝ))
        (B.upper + ((3 * r : ℝ≥0) : ℝ)) := by
    change g (((left.trans middle).trans right) t) ∈
      Set.Icc (B.lower - ((3 * r : ℝ≥0) : ℝ))
        (B.upper + ((3 * r : ℝ≥0) : ℝ))
    have ht : ((left.trans middle).trans right) t ∈
        Set.range ((left.trans middle).trans right) := ⟨t, rfl⟩
    rw [Path.trans_range, Path.trans_range] at ht
    rcases ht with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
    · rw [← hs]
      exact hleftBand s
    · rw [← hs]
      exact hmiddleBand s
    · rw [← hs]
      exact hrightBand s
  let C : HeightBandPath g p.2 q.2 := {
    lower := B.lower - ((3 * r : ℝ≥0) : ℝ)
    upper := B.upper + ((3 * r : ℝ≥0) : ℝ)
    lower_le_upper := by
      have hnonneg : 0 ≤ ((3 * r : ℝ≥0) : ℝ) := NNReal.zero_le_coe
      linarith [B.lower_le_upper]
    path := fullPath
    height_mem := hfull
  }
  refine ⟨C, ?_⟩
  dsimp [C]
  ring

private theorem heightPathDistance_le_ofHeightMapPair
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, ℝ)} {g : C(Y, ℝ)} {r : ℝ≥0}
    (P : HeightMapPair f g r) {p q : X × Y}
    (hp : p ∈ functionalDistortionCorrespondence P.φ P.ψ)
    (hq : q ∈ functionalDistortionCorrespondence P.φ P.ψ) :
    heightPathDistance g p.2 q.2 ≤ heightPathDistance f p.1 q.1 +
      ((3 * r + 3 * r : ℝ≥0) : ℝ≥0∞) := by
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη hfinite
  have hsource_ne : heightPathDistance f p.1 q.1 ≠ ⊤ := by
    intro htop
    rw [htop] at hfinite
    simp at hfinite
  have hstrict : heightPathDistance f p.1 q.1 <
      heightPathDistance f p.1 q.1 + (η : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hsource_ne, ← ENNReal.coe_add]
    exact ENNReal.coe_lt_coe.2 (lt_add_of_pos_right _ hη)
  obtain ⟨B, hB⟩ := heightPathBandDistance_lt_iff.1 hstrict
  obtain ⟨C, hwidth⟩ := mapHeightBand P hp hq B
  have htarget : heightPathDistance g p.2 q.2 ≤ ENNReal.ofReal (C.upper - C.lower) := by
    rw [heightPathDistance_eq_heightPathBandDistance]
    exact iInf_le _ C
  have hcost : ENNReal.ofReal (C.upper - C.lower) ≤
      ENNReal.ofReal (B.upper - B.lower) +
        ((3 * r + 3 * r : ℝ≥0) : ℝ≥0∞) := by
    rw [hwidth, ENNReal.ofReal_add (sub_nonneg.mpr B.lower_le_upper) (by positivity)]
    simp only [ENNReal.ofReal_coe_nnreal]
    exact le_rfl
  calc
    heightPathDistance g p.2 q.2 ≤
        ENNReal.ofReal (B.upper - B.lower) +
          ((3 * r + 3 * r : ℝ≥0) : ℝ≥0∞) := htarget.trans hcost
    _ ≤ (heightPathDistance f p.1 q.1 + (η : ℝ≥0∞)) +
          ((3 * r + 3 * r : ℝ≥0) : ℝ≥0∞) := add_le_add hB.le le_rfl
    _ = heightPathDistance f p.1 q.1 +
          ((3 * r + 3 * r : ℝ≥0) : ℝ≥0∞) + (η : ℝ≥0∞) := by
      rw [add_assoc, add_comm (η : ℝ≥0∞), ← add_assoc]

/-- A height map pair induces a functional-distortion witness at three times its radius. -/
def FunctionalDistortionWitness.ofHeightMapPair
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, ℝ)} {g : C(Y, ℝ)} {rho : ℝ≥0}
    (P : HeightMapPair f g rho) :
    FunctionalDistortionWitness f g (3 * rho) where
  φ := P.φ
  ψ := P.ψ
  hφ := by
    intro x
    have hr := coe_le_three_mul rho
    exact (P.hφ x).trans hr
  hψ := by
    intro y
    have hr := coe_le_three_mul rho
    exact (P.hψ y).trans hr
  distortion := by
    constructor
    · intro p q hp hq
      have hp' : (p.2, p.1) ∈ functionalDistortionCorrespondence P.ψ P.φ := by
        apply (mem_functionalDistortionCorrespondence_iff P.ψ P.φ (p.2, p.1)).2
        rcases (mem_functionalDistortionCorrespondence_iff P.φ P.ψ p).1 hp with
          hgraph | hswap
        · exact Or.inr hgraph
        · exact Or.inl hswap
      have hq' : (q.2, q.1) ∈ functionalDistortionCorrespondence P.ψ P.φ := by
        apply (mem_functionalDistortionCorrespondence_iff P.ψ P.φ (q.2, q.1)).2
        rcases (mem_functionalDistortionCorrespondence_iff P.φ P.ψ q).1 hq with
          hgraph | hswap
        · exact Or.inr hgraph
        · exact Or.inl hswap
      exact heightPathDistance_le_ofHeightMapPair P.symm hp' hq'
    · intro p q hp hq
      exact heightPathDistance_le_ofHeightMapPair P hp hq

end TDA.Reeb
