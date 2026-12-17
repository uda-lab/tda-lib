module

public import Mathlib.Topology.Path
public import Mathlib.Topology.Defs.Basic

open Set
open unitInterval

universe u

namespace TDA.Reeb

/-- Reparameterize a path over a nondegenerate closed real interval. -/
private noncomputable def pathSegmentMap {Y : Type u} [TopologicalSpace Y]
    {a b : ℝ} {y z : Y} (hab : a < b) (γ : Path y z) : C(Set.Icc a b, Y) where
  toFun t := γ ⟨((t : ℝ) - a) / (b - a), by
    constructor
    · exact div_nonneg (sub_nonneg.mpr t.2.1) (le_of_lt (sub_pos.mpr hab))
    · exact (div_le_iff₀ (sub_pos.mpr hab)).2 (by
        simpa using sub_le_sub_right t.2.2 a)
    ⟩
  continuous_toFun := by
    apply γ.continuous.comp
    apply Continuous.subtype_mk
    · fun_prop

private theorem pathSegmentMap_left {Y : Type u} [TopologicalSpace Y]
    {a b : ℝ} {y z : Y} (hab : a < b) (γ : Path y z) :
    pathSegmentMap hab γ ⟨a, le_rfl, le_of_lt hab⟩ = γ 0 := by
  simp [pathSegmentMap]

private theorem pathSegmentMap_right {Y : Type u} [TopologicalSpace Y]
    {a b : ℝ} {y z : Y} (hab : a < b) (γ : Path y z) :
    pathSegmentMap hab γ ⟨b, le_of_lt hab, le_rfl⟩ = γ 1 := by
  simp [pathSegmentMap, div_self (ne_of_gt (sub_pos.mpr hab))]

private theorem pathSegmentMap_mem_range {Y : Type u} [TopologicalSpace Y]
    {a b : ℝ} {y z : Y} (hab : a < b) (γ : Path y z) (t : Set.Icc a b) :
    pathSegmentMap hab γ t ∈ Set.range γ := by
  exact ⟨⟨((t : ℝ) - a) / (b - a), by
    constructor
    · exact div_nonneg (sub_nonneg.mpr t.2.1) (le_of_lt (sub_pos.mpr hab))
    · exact (div_le_iff₀ (sub_pos.mpr hab)).2 (by
        simpa using sub_le_sub_right t.2.2 a)
    ⟩, rfl⟩

private def clampLeft {a c b : ℝ} (hac : a ≤ c) :
    C(Set.Icc a b, Set.Icc a c) where
  toFun t := ⟨min (t : ℝ) c, le_min t.2.1 hac, min_le_right _ _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    · exact continuous_subtype_val.min continuous_const

private def clampRight {a c b : ℝ} (hcb : c ≤ b) :
    C(Set.Icc a b, Set.Icc c b) where
  toFun t := ⟨max (t : ℝ) c, le_max_right _ _, max_le t.2.2 hcb⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    · exact continuous_subtype_val.max continuous_const

/-- Glue two continuous maps on adjacent closed intervals that agree at the shared endpoint. -/
private noncomputable def glueIcc {Y : Type u} [TopologicalSpace Y]
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (f : C(Set.Icc a c, Y)) (g : C(Set.Icc c b, Y))
    (hjoin : f ⟨c, hac, le_rfl⟩ = g ⟨c, le_rfl, hcb⟩) : C(Set.Icc a b, Y) := by
  classical
  let L : C(Set.Icc a b, Set.Icc a c) :=
    clampLeft (a := a) (c := c) (b := b) hac
  let R : C(Set.Icc a b, Set.Icc c b) :=
    clampRight (a := a) (c := c) (b := b) hcb
  let s : Set (Set.Icc a b) := {t | (t : ℝ) ≤ c}
  let r : Set (Set.Icc a b) := {t | c ≤ (t : ℝ)}
  let φ : Set.Icc a b → Y := fun t =>
    if (t : ℝ) ≤ c then f (L t) else g (R t)
  have hs : IsClosed s := by
    dsimp [s]
    exact isClosed_Iic.preimage continuous_subtype_val
  have hr : IsClosed r := by
    dsimp [r]
    exact isClosed_Ici.preimage continuous_subtype_val
  have hcover : s ∪ r = Set.univ := by
    ext t
    change ((t : ℝ) ≤ c ∨ c ≤ (t : ℝ)) ↔ True
    exact ⟨fun _ => trivial, fun _ => le_total _ _⟩
  have hleft : ContinuousOn φ s := by
    apply (f.comp L).continuous.continuousOn.congr
    intro t ht
    have ht' : (t : ℝ) ≤ c := by simpa [s] using ht
    simp [φ, ht']
  have hright : ContinuousOn φ r := by
    apply (g.comp R).continuous.continuousOn.congr
    intro t ht
    have ht' : c ≤ (t : ℝ) := by simpa [r] using ht
    by_cases htc : (t : ℝ) ≤ c
    · have hval : (t : ℝ) = c := le_antisymm htc ht'
      have hL : L t = ⟨c, hac, le_rfl⟩ := by
        apply Subtype.ext
        simp [L, clampLeft, hval]
      have hR : R t = ⟨c, le_rfl, hcb⟩ := by
        apply Subtype.ext
        simp [R, clampRight, hval]
      simp [φ, htc, hL, hR, hjoin]
    · simp [φ, htc, R, clampRight, max_eq_left ht']
  have hcont : Continuous φ := by
    apply continuousOn_univ.mp
    rw [← hcover]
    exact hleft.union_of_isClosed hright hs hr
  exact ⟨φ, hcont⟩

private theorem glueIcc_apply_left {Y : Type u} [TopologicalSpace Y]
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (f : C(Set.Icc a c, Y)) (g : C(Set.Icc c b, Y))
    (hjoin : f ⟨c, hac, le_rfl⟩ = g ⟨c, le_rfl, hcb⟩)
    (t : Set.Icc a b) (ht : (t : ℝ) ≤ c) :
    glueIcc hac hcb f g hjoin t = f ⟨t, t.2.1, ht⟩ := by
  classical
  simp [glueIcc, ht, clampLeft]

private theorem glueIcc_apply_right {Y : Type u} [TopologicalSpace Y]
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (f : C(Set.Icc a c, Y)) (g : C(Set.Icc c b, Y))
    (hjoin : f ⟨c, hac, le_rfl⟩ = g ⟨c, le_rfl, hcb⟩)
    (t : Set.Icc a b) (ht : c ≤ (t : ℝ)) :
    glueIcc hac hcb f g hjoin t = g ⟨t, ht, t.2.2⟩ := by
  classical
  by_cases htc : (t : ℝ) ≤ c
  · have hval : (t : ℝ) = c := le_antisymm htc ht
    have hL : clampLeft hac t = ⟨c, hac, le_rfl⟩ := by
      apply Subtype.ext
      simp [clampLeft, hval]
    calc
      glueIcc hac hcb f g hjoin t = f ⟨c, hac, le_rfl⟩ := by
        simp [glueIcc, htc, hL]
      _ = g ⟨c, le_rfl, hcb⟩ := hjoin
      _ = g ⟨t, ht, t.2.2⟩ := by
        congr 1
        apply Subtype.ext
        exact hval.symm
  · simp [glueIcc, htc, clampRight, max_eq_left ht]

/-- Glue a finite sequence of paths into one continuous map on a closed interval.

The map takes the prescribed value at every cut point, and each input point is sent into the
range of a supplied path on a piece containing that point. -/
public theorem exists_continuousMap_of_paths
    {Y : Type u} [TopologicalSpace Y]
    {a b : ℝ} (hab : a ≤ b) {m : ℕ} (hm : 0 < m)
    (cut : Fin (m + 1) → Set.Icc a b)
    (hcut : StrictMono (fun i => (cut i : ℝ)))
    (hfirst : cut 0 = ⟨a, le_rfl, hab⟩)
    (hlast : cut (Fin.last m) = ⟨b, hab, le_rfl⟩)
    (p : Fin (m + 1) → Y)
    (γ : ∀ i : Fin m, Path (p i.castSucc) (p i.succ)) :
    ∃ Φ : C(Set.Icc a b, Y),
      (∀ i, Φ (cut i) = p i) ∧
      ∀ t : Set.Icc a b, ∃ i : Fin m,
        (cut i.castSucc : ℝ) ≤ (t : ℝ) ∧
        (t : ℝ) ≤ (cut i.succ : ℝ) ∧ Φ t ∈ Set.range (γ i) := by
  classical
  suffices aux : ∀ n, 0 < n → ∀ {a b : ℝ} (hab : a ≤ b)
      (cut : Fin (n + 1) → Set.Icc a b)
      (hcut : StrictMono (fun i => (cut i : ℝ)))
      (hfirst : cut 0 = ⟨a, le_rfl, hab⟩)
      (hlast : cut (Fin.last n) = ⟨b, hab, le_rfl⟩)
      (p : Fin (n + 1) → Y)
      (γ : ∀ i : Fin n, Path (p i.castSucc) (p i.succ)),
      ∃ Φ : C(Set.Icc a b, Y),
        (∀ i, Φ (cut i) = p i) ∧
        ∀ t : Set.Icc a b, ∃ i : Fin n,
          (cut i.castSucc : ℝ) ≤ (t : ℝ) ∧
          (t : ℝ) ≤ (cut i.succ : ℝ) ∧ Φ t ∈ Set.range (γ i) by
    exact aux m hm hab cut hcut hfirst hlast p γ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn a b hab cut hcut hfirst hlast p γ
      cases n with
      | zero => omega
      | succ n =>
          cases n with
          | zero =>
              have hlt : a < b := by
                have h := hcut (show (0 : Fin 2) < Fin.last 1 by decide)
                change (cut 0 : ℝ) < (cut (Fin.last 1) : ℝ) at h
                calc
                  a = (cut 0 : ℝ) := (congrArg Subtype.val hfirst).symm
                  _ < (cut (Fin.last 1) : ℝ) := h
                  _ = b := congrArg Subtype.val hlast
              let Φ : C(Set.Icc a b, Y) := pathSegmentMap hlt (γ 0)
              refine ⟨Φ, ?_, ?_⟩
              · intro i
                induction i using Fin.lastCases with
                | last =>
                    calc
                      Φ (cut (Fin.last 1)) = Φ ⟨b, hab, le_rfl⟩ := by rw [hlast]
                      _ = γ (0 : Fin 1) 1 := by
                        simpa [Φ] using pathSegmentMap_right hlt (γ (0 : Fin 1))
                      _ = p (Fin.last 1) := by
                        simpa using (γ (0 : Fin 1)).target
                | cast i =>
                    have hi : i = 0 := Fin.ext (by omega)
                    subst i
                    have hidx : (0 : Fin 1).castSucc = (0 : Fin 2) := Fin.ext rfl
                    calc
                      Φ (cut ((0 : Fin 1).castSucc)) = Φ (cut (0 : Fin 2)) := by
                        rw [hidx]
                      _ = Φ ⟨a, le_rfl, hab⟩ := by rw [hfirst]
                      _ = γ (0 : Fin 1) 0 := by
                        simpa [Φ] using pathSegmentMap_left hlt (γ (0 : Fin 1))
                      _ = p ((0 : Fin 1).castSucc) := by
                        simpa using (γ (0 : Fin 1)).source
              · intro t
                refine ⟨0, ?_, ?_, ?_⟩
                · simpa [hfirst] using t.2.1
                · have hlast_val : (cut (1 : Fin 2) : ℝ) = b := by
                    have hidx : (1 : Fin 2) = Fin.last 1 := Fin.ext rfl
                    rw [hidx]
                    exact congrArg Subtype.val hlast
                  have hsucc : (0 : Fin 1).succ = (1 : Fin 2) := Fin.ext rfl
                  rw [hsucc, hlast_val]
                  exact t.2.2
                · simpa [Φ] using pathSegmentMap_mem_range hlt (γ 0) t
          | succ k =>
              let q := Nat.succ k
              let c : ℝ := cut (Fin.castSucc (Fin.last q))
              have hac : a ≤ c := by
                dsimp [c]
                calc
                  a = (cut 0 : ℝ) := (congrArg Subtype.val hfirst).symm
                  _ ≤ (cut (Fin.castSucc (Fin.last q)) : ℝ) :=
                    hcut.monotone (Fin.zero_le _)
              have hcb : c ≤ b := (cut (Fin.castSucc (Fin.last q))).2.2
              have hcb' : c < b := by
                dsimp [c]
                have h := hcut (Fin.castSucc_lt_last (Fin.last q))
                change (cut (Fin.castSucc (Fin.last q)) : ℝ) <
                  (cut (Fin.last (q + 1)) : ℝ) at h
                calc
                  (cut (Fin.castSucc (Fin.last q)) : ℝ) <
                      (cut (Fin.last (q + 1)) : ℝ) := h
                  _ = b := by simpa [q] using congrArg Subtype.val hlast
              let cut' : Fin (q + 1) → Set.Icc a c := fun i =>
                ⟨cut i.castSucc, by
                  constructor
                  · have h := hcut.monotone
                      (Fin.castSucc_le_castSucc_iff.mpr (Fin.zero_le i))
                    calc
                      a = (cut 0 : ℝ) := (congrArg Subtype.val hfirst).symm
                      _ ≤ (cut i.castSucc : ℝ) := by simpa using h
                  · have h := hcut.monotone
                      (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
                    exact h⟩
              have hcut' : StrictMono (fun i => (cut' i : ℝ)) := by
                intro i j hij
                apply hcut
                simpa [cut'] using hij
              have hfirst' : cut' 0 = ⟨a, le_rfl, hac⟩ := by
                apply Subtype.ext
                simpa [cut'] using congrArg Subtype.val hfirst
              have hlast' : cut' (Fin.last q) = ⟨c, hac, le_rfl⟩ := by
                apply Subtype.ext
                rfl
              let p' : Fin (q + 1) → Y := fun i => p i.castSucc
              let γ' : ∀ i : Fin q, Path (p' i.castSucc) (p' i.succ) := fun i => by
                have hidx : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
                simpa only [p', hidx] using γ i.castSucc
              obtain ⟨Φ₀, hvals₀, hparts₀⟩ :=
                ih q (by dsimp [q]; omega) (by dsimp [q]; omega)
                  (a := a) (b := c) hac cut' hcut' hfirst' hlast' p' γ'
              let Φ₁ : C(Set.Icc c b, Y) := pathSegmentMap hcb' (γ (Fin.last q))
              have hjoin : Φ₀ ⟨c, hac, le_rfl⟩ = Φ₁ ⟨c, le_rfl, hcb⟩ := by
                rw [← hlast', hvals₀ (Fin.last q)]
                calc
                  p' (Fin.last q) = γ (Fin.last q) 0 := by
                    simpa [p'] using (γ (Fin.last q)).source.symm
                  _ = Φ₁ ⟨c, le_rfl, hcb⟩ := by
                    symm
                    exact pathSegmentMap_left hcb' (γ (Fin.last q))
              let Φ := glueIcc hac hcb Φ₀ Φ₁ hjoin
              refine ⟨Φ, ?_, ?_⟩
              · intro i
                induction i using Fin.lastCases with
                | last =>
                    rw [hlast]
                    have ht : c ≤ b := hcb
                    simpa [Φ, Φ₁, hlast] using
                      (glueIcc_apply_right hac hcb Φ₀ Φ₁ hjoin
                        ⟨b, hab, le_rfl⟩ ht).trans (pathSegmentMap_right hcb' (γ (Fin.last q)))
                | cast i =>
                    have hleft : (cut i.castSucc : ℝ) ≤ c := by
                      have h := hcut.monotone
                        (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
                      simpa [c] using h
                    rw [glueIcc_apply_left hac hcb Φ₀ Φ₁ hjoin (cut i.castSucc) hleft]
                    simpa [cut', p'] using hvals₀ i
              · intro t
                by_cases ht : (t : ℝ) ≤ c
                · let t' : Set.Icc a c := ⟨t, t.2.1, ht⟩
                  obtain ⟨i, hi₁, hi₂, hi₃⟩ := hparts₀ t'
                  refine ⟨i.castSucc, ?_, ?_, ?_⟩
                  · simpa [cut', t'] using hi₁
                  · simpa [cut', t'] using hi₂
                  · rw [glueIcc_apply_left hac hcb Φ₀ Φ₁ hjoin t ht]
                    simpa [p', γ'] using hi₃
                · have hct : c ≤ (t : ℝ) := le_of_lt (lt_of_not_ge ht)
                  let t' : Set.Icc c b := ⟨t, hct, t.2.2⟩
                  have hlastIndex : (Fin.last q).succ = Fin.last (q + 1) := Fin.ext rfl
                  have hcutFinal : (cut (Fin.last q).succ : ℝ) = b := by
                    rw [hlastIndex]
                    exact congrArg Subtype.val hlast
                  have hcutFinal' : (cut (Fin.last (q + 1)) : ℝ) = b := by
                    simpa [hlastIndex] using hcutFinal
                  refine ⟨Fin.last q, ?_, ?_, ?_⟩
                  · simpa [c, t'] using hct
                  · simpa [hcutFinal', t'] using t.2.2
                  · rw [glueIcc_apply_right hac hcb Φ₀ Φ₁ hjoin t hct]
                    exact pathSegmentMap_mem_range hcb' (γ (Fin.last q)) t'

end TDA.Reeb
