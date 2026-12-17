import TDA.Reeb.HeightMapPairFromInterleaving

/-!
# Fixtures for interleaving followers
-/

open CategoryTheory TDA.Topology
open scoped NNReal

universe u

namespace TDA.Reeb

open OpenInterval

example {X : Type u} [TopologicalSpace X] (f : C(X, ℝ))
    (σ : ℝ≥0) (hσ : 0 < σ) :
    ∃ hΦ : followsWithin (Interleaving.refl 0 (intervalComponents f)).φ
        (fun x : X => x) σ,
      ∃ hΨ : followsWithin (Interleaving.refl 0 (intervalComponents f)).ψ
          (fun x : X => x) σ,
        let P := HeightMapPair.ofInterleavingFollowers
          (Interleaving.refl 0 (intervalComponents f)) (ContinuousMap.id X)
          (ContinuousMap.id X) hΦ hΨ
        P.φ = ContinuousMap.id X ∧ P.ψ = ContinuousMap.id X := by
  have hσR : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ
  have hΦ : followsWithin (Interleaving.refl 0 (intervalComponents f)).φ
      (fun x : X => x) σ := by
    intro x
    let I := OpenInterval.ioo (f x - (σ : ℝ)) (f x + (σ : ℝ))
    have hxI : f x ∈ (I : Set ℝ) := by
      change f x ∈ Set.Ioo (f x - (σ : ℝ)) (f x + (σ : ℝ))
      simp only [Set.mem_Ioo]
      constructor <;> linarith
    have hy : f x ∈ toOpens (thicken 0 I) := by
      change f x ∈ (thicken 0 I : Set ℝ)
      rw [thicken_zero]
      exact hxI
    refine ⟨I, ?_, ?_⟩
    · change f x ∈ (I : Set ℝ)
      exact hxI
    · constructor
      · intro s hs
        change s ∈ Set.Ioo (f x - (σ : ℝ)) (f x + (σ : ℝ)) at hs
        rw [Set.mem_Ioo] at hs
        have hs' : -(σ : ℝ) < s - f x ∧ s - f x < (σ : ℝ) := by
          constructor <;> linarith [hs.1, hs.2]
        exact le_of_lt (abs_lt.mpr hs')
      · refine ⟨hy, ?_⟩
        change ZerothHomotopy.mk (⟨x, hy⟩ :
            {z : X // f z ∈ toOpens (thicken 0 I)}) =
          (intervalComponents f).map ((thickenUnit 0).app I)
            (ZerothHomotopy.mk (⟨x, hxI⟩ : {z : X // f z ∈ toOpens I}))
        rw [intervalComponents_map_mk]
        rfl
  have hΨ : followsWithin (Interleaving.refl 0 (intervalComponents f)).ψ
      (fun x : X => x) σ := by
    simpa [Interleaving.refl, Interleaving.ofApp] using hΦ
  refine ⟨hΦ, hΨ, ?_⟩
  exact ⟨HeightMapPair.ofInterleavingFollowers_φ _ _ _ hΦ hΨ,
    HeightMapPair.ofInterleavingFollowers_ψ _ _ _ hΦ hΨ⟩

example {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, ℝ)} {g : C(Y, ℝ)} {ε : ℝ≥0}
    (P : HeightMapPair f g ε) (σ : ℝ≥0) (hσ : 0 < σ) :
    ∃ hΦ : followsWithin P.interleaving.φ P.φ σ,
      ∃ hΨ : followsWithin P.interleaving.ψ P.ψ σ,
        (HeightMapPair.ofInterleavingFollowers P.interleaving P.φ P.ψ hΦ hΨ).φ = P.φ ∧
        (HeightMapPair.ofInterleavingFollowers P.interleaving P.φ P.ψ hΦ hΨ).ψ = P.ψ := by
  have hσR : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ
  have hΦ : followsWithin P.interleaving.φ P.φ σ := by
    intro x
    let I := OpenInterval.ioo (f x - (σ : ℝ)) (f x + (σ : ℝ))
    have hxI : f x ∈ (I : Set ℝ) := by
      change f x ∈ Set.Ioo (f x - (σ : ℝ)) (f x + (σ : ℝ))
      simp only [Set.mem_Ioo]
      constructor <;> linarith
    have hySet : g (P.φ x) ∈ thicken ε I :=
      mem_thicken.mpr ⟨f x, hxI, P.hφ x⟩
    have hy : g (P.φ x) ∈ toOpens (thicken ε I) := by
      change g (P.φ x) ∈ (thicken ε I : Set ℝ)
      exact hySet
    refine ⟨I, ?_, ?_⟩
    · change f x ∈ (I : Set ℝ)
      exact hxI
    · constructor
      · intro s hs
        change s ∈ Set.Ioo (f x - (σ : ℝ)) (f x + (σ : ℝ)) at hs
        rw [Set.mem_Ioo] at hs
        have hs' : -(σ : ℝ) < s - f x ∧ s - f x < (σ : ℝ) := by
          constructor <;> linarith [hs.1, hs.2]
        exact le_of_lt (abs_lt.mpr hs')
      · refine ⟨hy, ?_⟩
        rw [P.interleaving_φ, HeightMapPair.natTrans_app_mk]
  have hΨ : followsWithin P.interleaving.ψ P.ψ σ := by
    intro y
    let I := OpenInterval.ioo (g y - (σ : ℝ)) (g y + (σ : ℝ))
    have hyI : g y ∈ (I : Set ℝ) := by
      change g y ∈ Set.Ioo (g y - (σ : ℝ)) (g y + (σ : ℝ))
      simp only [Set.mem_Ioo]
      constructor <;> linarith
    have hxSet : f (P.ψ y) ∈ thicken ε I :=
      mem_thicken.mpr ⟨g y, hyI, P.hψ y⟩
    have hx : f (P.ψ y) ∈ toOpens (thicken ε I) := by
      change f (P.ψ y) ∈ (thicken ε I : Set ℝ)
      exact hxSet
    refine ⟨I, ?_, ?_⟩
    · change g y ∈ (I : Set ℝ)
      exact hyI
    · constructor
      · intro s hs
        change s ∈ Set.Ioo (g y - (σ : ℝ)) (g y + (σ : ℝ)) at hs
        rw [Set.mem_Ioo] at hs
        have hs' : -(σ : ℝ) < s - g y ∧ s - g y < (σ : ℝ) := by
          constructor <;> linarith [hs.1, hs.2]
        exact le_of_lt (abs_lt.mpr hs')
      · refine ⟨hx, ?_⟩
        rw [P.interleaving_ψ, HeightMapPair.natTransSymm_app_mk]
  exact ⟨hΦ, hΨ, rfl, rfl⟩

example {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, ℝ)} {g : C(Y, ℝ)} {σ : ℝ≥0}
    (j : Interleaving 0 (intervalComponents f) (intervalComponents g))
    (Φ : C(X, Y)) (Ψ : C(Y, X))
    (hΦ : followsWithin j.φ Φ σ) (hΨ : followsWithin j.ψ Ψ σ) :
    let P := HeightMapPair.ofInterleavingFollowers j Φ Ψ hΦ hΨ
    P.φ = Φ ∧ P.ψ = Ψ := by
  exact ⟨HeightMapPair.ofInterleavingFollowers_φ j Φ Ψ hΦ hΨ,
    HeightMapPair.ofInterleavingFollowers_ψ j Φ Ψ hΦ hΨ⟩

end TDA.Reeb
