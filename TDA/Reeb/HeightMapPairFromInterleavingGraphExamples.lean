import TDA.Mapper.GraphPLReebMapPairExamples
import TDA.Reeb.HeightMapPairFromInterleaving

/-!
# Graph-pair consumer fixture for interleaving followers
-/

open CategoryTheory TDA.Reeb TDA.Reeb.GraphPL TDA.Reeb.GraphRealization
  TDA.Mapper.GraphPL TDA.Mapper.GraphPL.Examples.HeightMapPair
open TDA.Reeb.Examples.GraphRealization (edgeGraph d₀ half pointGraph)
open TDA.Reeb.Examples.GraphPLVertexPerturbation (tilted)
open scoped NNReal
open OpenInterval

namespace TDA.Reeb.Examples.HeightMapPairFromInterleaving

example :
    vertex edgeGraph false ≠ edgePoint edgeGraph d₀ half ∧
      ∃ γ : Path (vertex edgeGraph false) (edgePoint edgeGraph d₀ half),
        ∀ t, |edgeHeight (γ t) - edgeHeight (vertex edgeGraph false)| ≤
          ((1 / 2 : ℝ≥0) + 1) + ((1 / 2 : ℝ≥0) + 1) := by
  have hvertex : edgeHeight (vertex edgeGraph false) = 0 := by
    simp [edgeHeight, tilted]
  have hmove : vertex edgeGraph false ≠ edgePoint edgeGraph d₀ half := by
    intro h
    have hheights := congrArg edgeHeight h
    rw [hvertex, edgeMidpoint_height] at hheights
    norm_num at hheights
  let P : TDA.Reeb.HeightMapPair edgeHeight pointHeight (1 / 2 : ℝ≥0) :=
    edgePointPair
  have hΦ : followsWithin P.interleaving.φ P.φ (1 : ℝ≥0) := by
    intro x
    let I := OpenInterval.ioo (edgeHeight x - (1 : ℝ)) (edgeHeight x + (1 : ℝ))
    have hxI : edgeHeight x ∈ (I : Set ℝ) := by
      change edgeHeight x ∈ Set.Ioo (edgeHeight x - 1) (edgeHeight x + 1)
      simp only [Set.mem_Ioo]
      constructor <;> linarith
    have hySet : pointHeight (P.φ x) ∈ thicken (1 / 2 : ℝ≥0) I :=
      mem_thicken.mpr ⟨edgeHeight x, hxI, P.hφ x⟩
    have hy : pointHeight (P.φ x) ∈ toOpens (thicken (1 / 2 : ℝ≥0) I) := by
      change pointHeight (P.φ x) ∈ (thicken (1 / 2 : ℝ≥0) I : Set ℝ)
      exact hySet
    refine ⟨I, ?_, ?_⟩
    · change edgeHeight x ∈ (I : Set ℝ)
      exact hxI
    · constructor
      · intro s hs
        change s ∈ Set.Ioo (edgeHeight x - 1) (edgeHeight x + 1) at hs
        rw [Set.mem_Ioo] at hs
        have hs' : -(1 : ℝ) < s - edgeHeight x ∧ s - edgeHeight x < 1 := by
          constructor <;> linarith [hs.1, hs.2]
        exact le_of_lt (abs_lt.mpr hs')
      · refine ⟨hy, ?_⟩
        rw [TDA.Reeb.HeightMapPair.interleaving_φ,
          TDA.Reeb.HeightMapPair.natTrans_app_mk]
  have hΨ : followsWithin P.interleaving.ψ P.ψ (1 : ℝ≥0) := by
    intro y
    let I := OpenInterval.ioo (pointHeight y - (1 : ℝ)) (pointHeight y + (1 : ℝ))
    have hyI : pointHeight y ∈ (I : Set ℝ) := by
      change pointHeight y ∈ Set.Ioo (pointHeight y - 1) (pointHeight y + 1)
      simp only [Set.mem_Ioo]
      constructor <;> linarith
    have hxSet : edgeHeight (P.ψ y) ∈ thicken (1 / 2 : ℝ≥0) I :=
      mem_thicken.mpr ⟨pointHeight y, hyI, P.hψ y⟩
    have hx : edgeHeight (P.ψ y) ∈ toOpens (thicken (1 / 2 : ℝ≥0) I) := by
      change edgeHeight (P.ψ y) ∈ (thicken (1 / 2 : ℝ≥0) I : Set ℝ)
      exact hxSet
    refine ⟨I, ?_, ?_⟩
    · change pointHeight y ∈ (I : Set ℝ)
      exact hyI
    · constructor
      · intro s hs
        change s ∈ Set.Ioo (pointHeight y - 1) (pointHeight y + 1) at hs
        rw [Set.mem_Ioo] at hs
        have hs' : -(1 : ℝ) < s - pointHeight y ∧ s - pointHeight y < 1 := by
          constructor <;> linarith [hs.1, hs.2]
        exact le_of_lt (abs_lt.mpr hs')
      · refine ⟨hx, ?_⟩
        rw [TDA.Reeb.HeightMapPair.interleaving_ψ,
          TDA.Reeb.HeightMapPair.natTransSymm_app_mk]
  let Q := TDA.Reeb.HeightMapPair.ofInterleavingFollowers
    P.interleaving P.φ P.ψ hΦ hΨ
  refine ⟨hmove, ?_⟩
  obtain ⟨γ, hγ⟩ := Q.hψφ (vertex edgeGraph false)
  refine ⟨γ, ?_⟩
  exact hγ

end TDA.Reeb.Examples.HeightMapPairFromInterleaving
