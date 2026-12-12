import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Closed bands and lenses in a normed space

For a normed group `E` and `a b : ℝ`:

* `band E a = {(x, z) | dist x z ≤ a}` and `bandChain E a b = {(x, y, z) | dist x y ≤ a ∧
  dist y z ≤ b}`, both closed (`isClosed_band`, `isClosed_bandChain`);
* `lens x z a b = closedBall x a ∩ closedBall z b`, the set of middle points `y` of the triples
  of `bandChain E a b` over `(x, z)` (`mem_bandChain_iff_mem_lens`). It is closed
  (`isClosed_lens`), compact in a proper space (`isCompact_lens`) and convex in a real normed
  space (`convex_lens`).

In a real normed space, for `0 ≤ a` and `0 ≤ b`, the lens is nonempty exactly when
`dist x z ≤ a + b` (`lens_nonempty_iff`). The equality case `dist x z = a + b` and the case
`a = b = 0` are included: `lensPoint x z a b = x + (a / (a + b)) • (z - x)` lies in the lens
(`lensPoint_mem_lens`), and it is `x` when `a + b = 0`.

The projections of the chain, as maps of subspaces:

* `forgetFirst a b : bandChain E a b → band E b`, `(x, y, z) ↦ (y, z)`, with fibre over `(y, z)`
  the closed ball of radius `a` around `y` (`forgetFirst_eq_iff`);
* `forgetMiddle a b : bandChain E a b → band E (a + b)`, `(x, y, z) ↦ (x, z)`, with fibre over
  `(x, z)` the lens (`forgetMiddle_eq_iff`).

In a proper space both are proper maps (`isProperMap_forgetFirst`, `isProperMap_forgetMiddle`):
the omitted coordinate of a point over a compact set `K` lies in the closed `a`-thickening of the
compact set of first coordinates of `K`, and the chain is closed. In a real normed space
`forgetMiddle a b` is surjective for `0 ≤ a`, `0 ≤ b` (`surjective_forgetMiddle`).

A finite-dimensional real normed space is proper, so every statement applies to it.
-/

open Metric Set

namespace TDA.Sheaf.NormedBand

section Normed

variable (E : Type*) [NormedAddCommGroup E]

/-- The closed band of radius `a`: pairs of points at distance at most `a`. -/
def band (a : ℝ) : Set (E × E) := {w | dist w.1 w.2 ≤ a}

/-- The chains of two bands: triples `(x, y, z)` with `dist x y ≤ a` and `dist y z ≤ b`. -/
def bandChain (a b : ℝ) : Set (E × E × E) := {w | dist w.1 w.2.1 ≤ a ∧ dist w.2.1 w.2.2 ≤ b}

variable {E}

/-- Membership in `band E a`. -/
@[simp]
lemma mem_band {a : ℝ} {w : E × E} : w ∈ band E a ↔ dist w.1 w.2 ≤ a := Iff.rfl

/-- Membership in `bandChain E a b`. -/
@[simp]
lemma mem_bandChain {a b : ℝ} {w : E × E × E} :
    w ∈ bandChain E a b ↔ dist w.1 w.2.1 ≤ a ∧ dist w.2.1 w.2.2 ≤ b := Iff.rfl

/-- `band E a` is closed. -/
lemma isClosed_band (a : ℝ) : IsClosed (band E a) :=
  isClosed_le (continuous_fst.dist continuous_snd) continuous_const

/-- `bandChain E a b` is closed. -/
lemma isClosed_bandChain (a b : ℝ) : IsClosed (bandChain E a b) :=
  (isClosed_le (continuous_fst.dist (continuous_fst.comp continuous_snd)) continuous_const).inter
    (isClosed_le ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))
      continuous_const)

/-- The outer points of a chain are at distance at most `a + b`. -/
lemma dist_le_add_of_mem_bandChain {a b : ℝ} {w : E × E × E} (hw : w ∈ bandChain E a b) :
    dist w.1 w.2.2 ≤ a + b :=
  (dist_triangle w.1 w.2.1 w.2.2).trans (add_le_add hw.1 hw.2)

/-- The lens of `x` and `z` with radii `a` and `b`: the points within `a` of `x` and within `b`
of `z`. -/
def lens (x z : E) (a b : ℝ) : Set E := closedBall x a ∩ closedBall z b

/-- Membership in the lens, written in the order of a chain `(x, y, z)`. -/
lemma mem_lens {x y z : E} {a b : ℝ} : y ∈ lens x z a b ↔ dist x y ≤ a ∧ dist y z ≤ b := by
  rw [lens, mem_inter_iff, mem_closedBall, mem_closedBall, dist_comm y x]

/-- The middle points of the chains over `(x, z)` form the lens. -/
lemma mem_bandChain_iff_mem_lens {x y z : E} {a b : ℝ} :
    (x, y, z) ∈ bandChain E a b ↔ y ∈ lens x z a b :=
  mem_lens.symm

/-- The second points of the band over `x` form the closed ball of radius `a`. -/
lemma mem_band_iff_mem_closedBall {x y : E} {a : ℝ} : (x, y) ∈ band E a ↔ y ∈ closedBall x a := by
  rw [mem_band, mem_closedBall, dist_comm]

/-- A lens is closed. -/
lemma isClosed_lens (x z : E) (a b : ℝ) : IsClosed (lens x z a b) :=
  isClosed_closedBall.inter isClosed_closedBall

/-- In a proper space a lens is compact. -/
lemma isCompact_lens [ProperSpace E] (x z : E) (a b : ℝ) : IsCompact (lens x z a b) :=
  (isCompact_closedBall x a).inter_right isClosed_closedBall

/-- A nonempty lens has centres at distance at most `a + b`. -/
lemma dist_le_add_of_lens_nonempty {x z : E} {a b : ℝ} (h : (lens x z a b).Nonempty) :
    dist x z ≤ a + b := by
  obtain ⟨y, hy⟩ := h
  rw [mem_lens] at hy
  exact (dist_triangle x y z).trans (add_le_add hy.1 hy.2)

/-- The projection of a chain that forgets the first point. -/
def forgetFirst (a b : ℝ) (w : bandChain E a b) : band E b := ⟨(w.1.2.1, w.1.2.2), w.2.2⟩

/-- The projection of a chain that forgets the middle point. -/
def forgetMiddle (a b : ℝ) (w : bandChain E a b) : band E (a + b) :=
  ⟨(w.1.1, w.1.2.2), dist_le_add_of_mem_bandChain w.2⟩

/-- The coordinates of `forgetFirst a b w`. -/
@[simp]
lemma coe_forgetFirst (a b : ℝ) (w : bandChain E a b) :
    (forgetFirst a b w : E × E) = (w.1.2.1, w.1.2.2) := rfl

/-- The coordinates of `forgetMiddle a b w`. -/
@[simp]
lemma coe_forgetMiddle (a b : ℝ) (w : bandChain E a b) :
    (forgetMiddle a b w : E × E) = (w.1.1, w.1.2.2) := rfl

/-- `forgetFirst a b` is continuous. -/
lemma continuous_forgetFirst (a b : ℝ) : Continuous (forgetFirst (E := E) a b) :=
  Continuous.subtype_mk (by fun_prop) _

/-- `forgetMiddle a b` is continuous. -/
lemma continuous_forgetMiddle (a b : ℝ) : Continuous (forgetMiddle (E := E) a b) :=
  Continuous.subtype_mk (by fun_prop) _

/-- The fibre of `forgetFirst a b` over `(y, z)`: the chains `(x, y, z)` with `x` in the closed
ball of radius `a` around `y`. -/
lemma forgetFirst_eq_iff {a b : ℝ} (w : bandChain E a b) (v : band E b) :
    forgetFirst a b w = v ↔ w.1.2 = v.1 ∧ w.1.1 ∈ closedBall v.1.1 a := by
  constructor
  · rintro rfl
    exact ⟨rfl, mem_closedBall.2 w.2.1⟩
  · rintro ⟨h, -⟩
    exact Subtype.ext h

/-- The fibre of `forgetMiddle a b` over `(x, z)`: the chains `(x, y, z)` with `y` in the lens. -/
lemma forgetMiddle_eq_iff {a b : ℝ} (w : bandChain E a b) (v : band E (a + b)) :
    forgetMiddle a b w = v ↔
      w.1.1 = v.1.1 ∧ w.1.2.2 = v.1.2 ∧ w.1.2.1 ∈ lens v.1.1 v.1.2 a b := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, mem_lens.2 w.2⟩
  · rintro ⟨h₁, h₂, -⟩
    exact Subtype.ext (Prod.ext h₁ h₂)

/-- In a proper space `forgetFirst a b` is proper: the chains over a compact `K ⊆ band E b` lie in
the product of the closed `a`-thickening of the first coordinates of `K` with `K`. -/
theorem isProperMap_forgetFirst [ProperSpace E] (a b : ℝ) :
    IsProperMap (forgetFirst (E := E) a b) := by
  have : LocallyCompactSpace (band E b) := (isClosed_band b).locallyCompactSpace
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_forgetFirst a b, fun K hK => ?_⟩
  have hK' : IsCompact (Subtype.val '' K : Set (E × E)) := hK.image continuous_subtype_val
  have hc : IsCompact (bandChain E a b ∩ Prod.snd ⁻¹' (Subtype.val '' K)) :=
    (((hK'.image continuous_fst).cthickening (r := a)).prod hK').of_isClosed_subset
      ((isClosed_bandChain a b).inter (hK'.isClosed.preimage continuous_snd)) (by
        rintro ⟨x, y, z⟩ ⟨⟨hxy, -⟩, hyz⟩
        exact ⟨mem_cthickening_of_dist_le x y a _ ⟨(y, z), hyz, rfl⟩ hxy, hyz⟩)
  have := (isClosed_bandChain (E := E) a b).isClosedEmbedding_subtypeVal.isCompact_preimage hc
  convert this using 1
  ext w
  simp only [mem_preimage, mem_inter_iff]
  refine ⟨fun h => ⟨w.2, forgetFirst a b w, h, rfl⟩, fun h => ?_⟩
  exact (Subtype.val_injective.mem_set_image (a := forgetFirst a b w)).1 h.2

/-- In a proper space `forgetMiddle a b` is proper: the middle point of a chain over a compact
`K ⊆ band E (a + b)` lies in the closed `a`-thickening of the first coordinates of `K`. -/
theorem isProperMap_forgetMiddle [ProperSpace E] (a b : ℝ) :
    IsProperMap (forgetMiddle (E := E) a b) := by
  have : LocallyCompactSpace (band E (a + b)) := (isClosed_band (a + b)).locallyCompactSpace
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_forgetMiddle a b, fun K hK => ?_⟩
  have hK' : IsCompact (Subtype.val '' K : Set (E × E)) := hK.image continuous_subtype_val
  have hc : IsCompact (bandChain E a b ∩
      (fun w : E × E × E => (w.1, w.2.2)) ⁻¹' (Subtype.val '' K)) :=
    ((hK'.prod ((hK'.image continuous_fst).cthickening (r := a))).image
      (f := fun u : (E × E) × E => (u.1.1, u.2, u.1.2)) (by fun_prop)).of_isClosed_subset
      ((isClosed_bandChain a b).inter (hK'.isClosed.preimage (by fun_prop))) (by
        rintro ⟨x, y, z⟩ ⟨⟨hxy, -⟩, hxz⟩
        refine ⟨((x, z), y), ⟨hxz, ?_⟩, rfl⟩
        rw [dist_comm] at hxy
        exact mem_cthickening_of_dist_le y x a _ ⟨(x, z), hxz, rfl⟩ hxy)
  have := (isClosed_bandChain (E := E) a b).isClosedEmbedding_subtypeVal.isCompact_preimage hc
  convert this using 1
  ext w
  simp only [mem_preimage, mem_inter_iff]
  refine ⟨fun h => ⟨w.2, forgetMiddle a b w, h, rfl⟩, fun h => ?_⟩
  exact (Subtype.val_injective.mem_set_image (a := forgetMiddle a b w)).1 h.2

end Normed

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A lens is convex. -/
lemma convex_lens (x z : E) (a b : ℝ) : Convex ℝ (lens x z a b) :=
  (convex_closedBall x a).inter (convex_closedBall z b)

/-- The point of the segment from `x` to `z` at the fraction `a / (a + b)`; it is `x` when
`a + b = 0`. -/
noncomputable def lensPoint (x z : E) (a b : ℝ) : E := x + (a / (a + b)) • (z - x)

/-- `lensPoint x z a b = x` when `a + b = 0`. -/
lemma lensPoint_of_add_eq_zero (x z : E) {a b : ℝ} (h : a + b = 0) : lensPoint x z a b = x := by
  rw [lensPoint, h, div_zero, zero_smul, add_zero]

/-- For `0 ≤ a`, `0 ≤ b` and `dist x z ≤ a + b`, equality allowed, `lensPoint x z a b` lies in the
lens. -/
theorem lensPoint_mem_lens {x z : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : dist x z ≤ a + b) : lensPoint x z a b ∈ lens x z a b := by
  have hd : 0 ≤ dist x z := dist_nonneg
  have hxz : ‖z - x‖ = dist x z := by rw [dist_comm, dist_eq_norm]
  rw [mem_lens]
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
  · have hz : dist x z = 0 := le_antisymm (h0 ▸ h) hd
    rw [lensPoint_of_add_eq_zero x z h0.symm, dist_self, hz]
    exact ⟨ha, hb⟩
  · have ht : 0 ≤ a / (a + b) := div_nonneg ha hpos.le
    have ht' : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
    constructor
    · rw [lensPoint, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht, hxz]
      calc a / (a + b) * dist x z ≤ a / (a + b) * (a + b) := mul_le_mul_of_nonneg_left h ht
        _ = a := div_mul_cancel₀ a hpos.ne'
    · have hs : z - (x + (a / (a + b)) • (z - x)) = (b / (a + b)) • (z - x) := by
        rw [← ht', sub_smul, one_smul]
        abel
      rw [lensPoint, dist_comm, dist_eq_norm, hs, norm_smul,
        Real.norm_of_nonneg (div_nonneg hb hpos.le), hxz]
      calc b / (a + b) * dist x z ≤ b / (a + b) * (a + b) :=
            mul_le_mul_of_nonneg_left h (div_nonneg hb hpos.le)
        _ = b := div_mul_cancel₀ b hpos.ne'

/-- For `0 ≤ a` and `0 ≤ b` the lens is nonempty exactly when `dist x z ≤ a + b`. -/
theorem lens_nonempty_iff {x z : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (lens x z a b).Nonempty ↔ dist x z ≤ a + b :=
  ⟨dist_le_add_of_lens_nonempty, fun h => ⟨_, lensPoint_mem_lens ha hb h⟩⟩

/-- For `0 ≤ a` and `0 ≤ b`, every pair of the band of radius `a + b` is the pair of outer points
of a chain. -/
theorem surjective_forgetMiddle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Function.Surjective (forgetMiddle (E := E) a b) := fun v =>
  ⟨⟨(v.1.1, lensPoint v.1.1 v.1.2 a b, v.1.2),
    mem_bandChain_iff_mem_lens.2 (lensPoint_mem_lens ha hb v.2)⟩, rfl⟩

end Real

end TDA.Sheaf.NormedBand
