import TDA.Sheaf.RationalPLDecoration
import TDA.Sheaf.RationalPLStarComparison

/-! # Decorated graded barcodes of rational PL projections -/

set_option autoImplicit false

open CategoryTheory DerivedCategory TDA.Simplicial TDA.Topology

namespace TDA.Sheaf.RationalPLBarcode

open RationalPLStars RationalPLNerve RationalGraded AlternatingDiagram
open RealStratification RealConstructible
open RationalPointProjection (Pt)
open BandConvolution (boundedDirectImageRealizationHeight)

variable {n : ℕ} (X : PL n) (v : Pt)

private theorem strictCuts : StrictMono (cuts X v).get :=
  fun _ _ hij => List.pairwise_iff_get.1 (cuts_pairwise X v) _ _ hij

private def degreeBars (d : ℕ) : List Bar :=
  (Recovery.recover (stars X v d)).map fun J =>
    (decorate (cuts X v).get (strictCuts X v) J, (d : ℤ))

/-- All bars of a rational PL projection, with unscaled endpoints and one entry per copy.
The degrees run from zero through the number of facets minus one. -/
def bars : List Bar :=
  (List.range (facets X).length).flatMap (degreeBars X v)

/-- Multiset of supports in integer degree `z` after scaling the finite endpoints by `a > 0`. -/
noncomputable def supports (a : ℝ) (ha : 0 < a) (xs : List Bar) (z : ℤ) : Multiset (Set ℝ) :=
  ((xs : Multiset Bar).filter (fun x => x.2 = z)).map (fun x => (realizeE a ha x.1).support)

private theorem degree_of_mem {d : ℕ} {x : Bar} (hx : x ∈ degreeBars X v d) : x.2 = d := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
  rfl

/-- Every output position has degree in the interval bounded by the facet count. -/
theorem bars_degree (i : Idx (bars X v)) :
    ((bars X v).get i).2 ∈ Finset.Icc (0 : ℤ) ((facets X).length - 1 : ℤ) := by
  obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 (List.get_mem (bars X v) i)
  rw [degree_of_mem X v hx, Finset.mem_Icc]
  have := List.mem_range.1 hd
  omega

private theorem select_degree (ds : List ℕ) (hd : ds.Nodup) (d : ℕ) :
    ((ds.flatMap (degreeBars X v) : Multiset Bar).filter (fun x => x.2 = (d : ℤ))) =
      if d ∈ ds then (degreeBars X v d : Multiset Bar) else 0 := by
  induction ds with
  | nil => simp
  | cons k ds ih =>
    obtain ⟨hk, hds⟩ := List.nodup_cons.1 hd
    rw [List.flatMap_cons, ← Multiset.coe_add, Multiset.filter_add, ih hds]
    by_cases h : d = k
    · subst d
      rw [Multiset.filter_eq_self.2 (fun x hx => degree_of_mem X v hx)]
      simp [hk]
    · have he : (degreeBars X v k : Multiset Bar).filter (fun x => x.2 = (d : ℤ)) = 0 := by
        apply Multiset.filter_eq_nil.2
        intro x hx
        rw [degree_of_mem X v hx]
        exact_mod_cast Ne.symm h
      rw [he, zero_add]
      simp only [List.mem_cons, h, false_or]

variable {a : ℝ}

private theorem supports_degree (ha : 0 < a) (d : ℕ) (hd : d < (facets X).length) :
    supports a ha (bars X v) d =
      (Recovery.recover (stars X v d) : Multiset _).map (intervalSet (pReal X v a)) := by
  rw [supports, bars, select_degree X v _ List.nodup_range, ite_eq_left (List.mem_range.2 hd),
    degreeBars, ← Multiset.map_coe, Multiset.map_map]
  exact Multiset.map_congr rfl fun J _ => decorate_ok _ (strictCuts X v) J ha

variable [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) (TopCat.of (Realization (K X))))]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) realLine)]
  [HasDerivedCategory.{1} (ModuleCat.{0} F)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) pt)]
  [∀ l r : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) (TopCat.of (Set.Icc l r)))]

/-- In every integer degree the scaled output supports, with multiplicity, are the graded
barcode sets of the bounded direct image of the scaled height. -/
theorem bars_ok (ha : 0 < a) (z : ℤ) :
    supports a ha (bars X v) z = gradedBarcodeSets F (cuts_ok X v ha).1
      (boundedDirectImageRealizationHeight F (K X) (hReal X v a)).obj
      (gridConstructible X v ha) z := by
  unfold gradedBarcodeSets
  by_cases hz : z ∈ Finset.Icc (0 : ℤ) ((facets X).length - 1 : ℤ)
  · obtain ⟨hl, hu⟩ := Finset.mem_Icc.1 hz
    lift z to ℕ using hl
    rw [supports_degree X v ha z (by omega), stars_ok X v ha]
  · have he : (bars X v : Multiset Bar).filter (fun x => x.2 = z) = 0 := by
      apply Multiset.filter_eq_nil.2
      intro x hx h
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
      exact hz (h ▸ bars_degree X v i)
    rw [supports, he, Multiset.map_zero]
    obtain ⟨lo, hi⟩ := facetAmplitude X v a
    rw [Finset.mem_Icc] at hz
    rcases lt_or_ge z 0 with h | h
    · rw [gradedBarcode_eq_zero_of_lt F _ _ h, Multiset.map_zero]
    · have hu : ((facets X).length - 1 : ℤ) < z := by omega
      rw [gradedBarcode_eq_zero_of_gt F _ _ hu, Multiset.map_zero]

end TDA.Sheaf.RationalPLBarcode
