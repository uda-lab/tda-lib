import TDA.Sheaf.RationalGradedMatching
import TDA.Sheaf.RationalPLBarcode

/-! # Rational matching of projected PL barcodes -/

set_option autoImplicit false

open CategoryTheory DerivedCategory TDA.Persistence TDA.Simplicial TDA.Topology

namespace TDA.Sheaf.RationalPLBarcode

open RationalPLStars RationalPLNerve RationalGraded RealStratification RealConstructible
open BandConvolution
open RationalPointProjection (Pt)

attribute [local irreducible] bars RationalPLStars.cuts RationalPLNerve.facets gradedBarcode

variable {n : ℕ} (X : PL n) (v : Pt) {a : ℝ}
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) (TopCat.of (Realization (K X))))]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) realLine)]
  [HasDerivedCategory.{1} (ModuleCat.{0} F)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) pt)]
  [∀ l r : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) (TopCat.of (Set.Icc l r)))]

/-- At a positive scale, the output positions present the graded barcode occurrences
of the bounded direct image of the scaled projected height. -/
theorem bars_present (ha : 0 < a) :
    Presents a ha (bars X v) (cuts_ok X v ha).1
      (gradedBarcodeOccurrence (Finset.Icc (0 : ℤ) ((facets X).length - 1 : ℤ))
        (gradedBarcode F (cuts_ok X v ha).1
          (boundedDirectImageRealizationHeight F (K X) (hReal X v a)).obj
          (gridConstructible X v ha))) := by
  classical
  let S := Finset.Icc (0 : ℤ) ((facets X).length - 1 : ℤ)
  let hp := (cuts_ok X v ha).1
  let A := (boundedDirectImageRealizationHeight F (K X) (hReal X v a)).obj
  let hA := gridConstructible X v ha
  let B := gradedBarcode F hp A hA
  let degree (i : Idx (bars X v)) : S := ⟨((bars X v).get i).2, bars_degree X v i⟩
  let support (b : Bar) := (realizeE a ha b.1).support
  let f (i : Idx (bars X v)) := support ((bars X v).get i)
  let g (d : S) (j : Fin (B d).toList.length) :=
    intervalSet (pReal X v a) (gradedBarcodeOccurrence S B ⟨d, j⟩).interval
  have hget : (Finset.univ : Finset (Idx (bars X v))).val.map (bars X v).get =
      (bars X v : Multiset Bar) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  have hf (d : S) :
      (Finset.univ : Finset { i // degree i = d }).val.map (fun i => f i.val) =
        supports a ha (bars X v) d := by
    have hfilter : Finset.univ.filter (fun i => degree i = d) =
        Finset.univ.filter (fun i => ((bars X v).get i).2 = (d : ℤ)) :=
      Finset.filter_congr (fun _ _ => Subtype.ext_iff)
    calc
      _ = (Finset.univ.filter (fun i => degree i = d)).val.map f := by
        simpa only [Subtype.restrict_def, Function.comp_apply] using
          Finset.univ_val_map_subtype_restrict f (fun i => degree i = d)
      _ = _ := by
        rw [hfilter, Finset.filter_val, supports, ← hget, Multiset.filter_map,
          Multiset.map_map]
        rfl
  have hs (d : S) :
      (Finset.univ : Finset { i // degree i = d }).val.map (fun i => f i.val) =
        (Finset.univ : Finset (Fin (B d).toList.length)).val.map (g d) := by
    rw [hf d, bars_ok X v ha d, Fin.univ_val_map]
    exact (gradedBarcodeOccurrence_sets F hp A hA S d).symm
  let e (d : S) := presentationEquiv (fun i : { i // degree i = d } => f i.val) (g d) (hs d)
  refine ⟨(Equiv.sigmaFiberEquiv degree).symm.trans (Equiv.sigmaCongrRight fun d => (e d).1),
    fun i => ⟨rfl, (e (degree i)).2 ⟨i, rfl⟩⟩⟩

variable {m : ℕ} (Y : PL m)
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) (TopCat.of (Realization (K Y))))]
  [∀ r : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) (D r))]
  [∀ r s : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) (Z r s))]

/-- At one positive scale, the rational optimum realizes the graded matching distance
of the two bounded derived height images' barcode occurrence families. -/
theorem bars_best_ok (a : ℝ) (ha : 0 < a) :
    let hp := (cuts_ok X v ha).1
    let hq := (cuts_ok Y v ha).1
    let B := gradedBarcode F hp (boundedDirectImageRealizationHeight F (K X) (hReal X v a)).obj
      (gridConstructible X v ha)
    let C := gradedBarcode F hq (boundedDirectImageRealizationHeight F (K Y) (hReal Y v a)).obj
      (gridConstructible Y v ha)
    scale a (best (bars X v) (bars Y v)) =
      matchingDistance
        (fun i => (gradedBarcodeOccurrence (Finset.Icc (0 : ℤ) ((facets X).length - 1 : ℤ))
          B i).obj F hp)
        (fun j => (gradedBarcodeOccurrence (Finset.Icc (0 : ℤ) ((facets Y).length - 1 : ℤ))
          C j).obj F hq) :=
  best_ok ha (bars_present X v ha) (bars_present Y v ha)

end TDA.Sheaf.RationalPLBarcode
