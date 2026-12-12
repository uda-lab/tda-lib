import TDA.Sheaf.BandWindowWitness
import TDA.Sheaf.BandDistanceAttainment
import TDA.Sheaf.BandIntervalMVDistance

/-!
# Reverse interval Mayer–Vietoris comparison for finite PL heights

The normalized band witness gives Hall inequalities on the required occurrences.
The pair-cost and deletion-cost formulas transfer their radius bounds to the
original barcode. For finite PL heights, the natural dual comparison supplies
the cohomological window equations from the signed interval witness. The band
and interval Mayer–Vietoris distances agree, and their zero value is classified
by the graded interval supports with multiplicities.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory DerivedCategory Limits Opposite TopologicalSpace TDA.Persistence TDA.Reeb
open scoped ENNReal NNReal

namespace TDA.Sheaf.BandConvolution

open RealConstructible RealStratification

private theorem IntervalEndpoints.sameType_comm (E F : IntervalEndpoints) :
    E.sameType F = F.sameType E := by
  cases E <;> cases F <;> rfl

section Matching

variable {k : Type} [Field k] [HasDerivedCategory.{1} (realLine.Sheaf (ModuleCat.{0} k))]
  [∀ a : ℝ, HasDerivedCategory.{1} ((D a).Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory.{1} ((Z a b).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory.{1} (pt.Sheaf (ModuleCat.{0} k))]
  [∀ u v : ℝ, HasDerivedCategory.{1} ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat.{0} k))]

variable {I J : Type} [Fintype I] [Fintype J]
  {mi : I → ℕ} {nj : J → ℕ} {pi : (i : I) → Fin (mi i) → ℝ} {qj : (j : J) → Fin (nj j) → ℝ}
  (hpi : ∀ i, StrictMono (pi i)) (hqj : ∀ j, StrictMono (qj j))
  {X : (i : I) → GradedInterval (mi i)} {Y : (j : J) → GradedInterval (nj j)}

local notation "XX" => (fun i => GradedInterval.obj k (hpi i) (X i))
local notation "YY" => (fun j => GradedInterval.obj k (hqj j) (Y j))

/-- A witness on the normalized sums gives a radius-bounded matching of the original occurrences. -/
theorem Witness.exists_gradedMatching_cost_le_of_normalized
    (E : I → IntervalEndpoints) (F : J → IntervalEndpoints)
    (hE : ∀ i, intervalSet (pi i) (X i).interval = (E i).support)
    (hF : ∀ j, intervalSet (qj j) (Y j).interval = (F j).support)
    {s : ℝ} (hs : 0 ≤ s)
    (hEs : ∀ i, (E i).normalizationThreshold < 2 * s)
    (hFs : ∀ j, (F j).normalizationThreshold < 2 * s)
    {X' : (i : I) → GradedInterval (bandBreakpoints (pi i) s).card}
    {Y' : (j : J) → GradedInterval (bandBreakpoints (qj j) s).card}
    (hX : ∀ i, intervalSet (sortedBreakpoints (bandBreakpoints (pi i) s)) (X' i).interval =
      ((E i).normalized hs (hEs i)).support)
    (hY : ∀ j, intervalSet (sortedBreakpoints (bandBreakpoints (qj j) s)) (Y' j).interval =
      ((F j).normalized hs (hFs j)).support)
    (dX : ∀ i, (X' i).degree = (E i).effectiveDegree (X i).degree)
    (dY : ∀ j, (Y' j).degree = (F j).effectiveDegree (Y j).degree)
    {r : ℝ} (hr : 0 ≤ r)
    (w : Witness k hr
      (⨁ fun i => (X' i).obj k (strictMono_sortedBreakpoints (bandBreakpoints (pi i) s)))
      (⨁ fun j => (Y' j).obj k (strictMono_sortedBreakpoints (bandBreakpoints (qj j) s)))) :
    ∃ M : GradedMatching I J, M.cost XX YY ≤ ENNReal.ofReal r := by
  classical
  let hp' i := strictMono_sortedBreakpoints (bandBreakpoints (pi i) s)
  let hq' j := strictMono_sortedBreakpoints (bandBreakpoints (qj j) s)
  let P i := (E i).normalized hs (hEs i)
  let Q j := (F j).normalized hs (hFs j)
  have hP i := (E i).normalized_hasDegreeOneOutput hs (hEs i)
  have hQ j := (F j).normalized_hasDegreeOneOutput hs (hFs j)
  have hPd i : (P i).deletionCost = (E i).deletionCost :=
    (E i).normalized_deletionCost hs (hEs i)
  have hQd j : (Q j).deletionCost = (F j).deletionCost :=
    (F j).normalized_deletionCost hs (hFs j)
  let edge i j := (X' i).degree = (Y' j).degree ∧ (P i).sameType (Q j) = true ∧
    max |(P i).coordinates.1 - (Q j).coordinates.1|
      |(P i).coordinates.2 - (Q j).coordinates.2| ≤ r
  let edge' j i := (Y' j).degree = (X' i).degree ∧ (Q j).sameType (P i) = true ∧
    max |(Q j).coordinates.1 - (P i).coordinates.1|
      |(Q j).coordinates.2 - (P i).coordinates.2| ≤ r
  have hsymm : edge' = fun j i => edge i j := by
    funext j i
    apply propext
    simp only [edge, edge', eq_comm (a := (Y' j).degree), (Q j).sameType_comm (P i),
      abs_sub_comm (a := (Q j).coordinates.1), abs_sub_comm (a := (Q j).coordinates.2)]
  let L := Finset.univ.filter fun i => ENNReal.ofReal r < (E i).deletionCost
  let N := Finset.univ.filter fun j => ENNReal.ofReal r < (F j).deletionCost
  have hL : ∀ S : Finset I, S ⊆ L → S.card ≤ (FiniteOccurrenceMatching.neighbors edge S).card := by
    intro S hS
    exact w.card_le_neighbors_of_stable hp' hq' P Q hX hY hP hQ hr S
      (fun i hi => (hPd i).symm ▸ (Finset.mem_filter.mp (hS hi)).2)
  have hN : ∀ S : Finset J, S ⊆ N → S.card ≤ (FiniteOccurrenceMatching.neighbors edge' S).card := by
    intro S hS
    exact w.symm.card_le_neighbors_of_stable hq' hp' Q P hY hX hQ hP hr S
      (fun j hj => (hQd j).symm ▸ (Finset.mem_filter.mp (hS hj)).2)
  rw [hsymm] at hN
  obtain ⟨M, hM, hML, hMN⟩ := FiniteOccurrenceMatching.exists_two_sided_of_hall edge L N hL hN
  refine ⟨M, (GradedMatching.cost_le_iff M).mpr ⟨?_, ?_, ?_⟩⟩
  · intro i j hij
    rw [(E i).distance_eq_totalPairCost k (hpi i) (hqj j) (X i) (Y j) (F j) (hE i) (hF j)]
    apply ((E i).totalPairCost_le_iff_normalizedEdge_or_deletable (F j) (X i).degree (Y j).degree
      hs (hEs i) (hFs j) hr).mpr
    refine Or.inl ?_
    simpa only [edge, IntervalEndpoints.normalizedEdge, dX i, dY j] using hM i j hij
  · intro i hi
    rw [(E i).distance_zero_eq k (hpi i) (X i) (hE i)]
    by_contra! hh
    obtain ⟨j, hj⟩ := hML i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    rw [hi] at hj
    cases hj
  · intro j hj
    rw [(F j).distance_zero_eq k (hqj j) (Y j) (hF j)]
    by_contra! hh
    exact hj (hMN j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))


variable [HasDerivedCategory.{1} (ModuleCat.{0} k)]

/-- A common-radius cohomological window interleaving of finite graded interval sums
bounds a graded matching of their original occurrences. -/
theorem HasWindowCohomologyInterleaving.exists_gradedMatching_cost_le {r : ℝ≥0}
    (w : HasWindowCohomologyInterleaving r (⨁ XX) (⨁ YY)) :
    ∃ M : GradedMatching I J, M.cost XX YY ≤ ENNReal.ofReal r := by
  let E i := IntervalEndpoints.ofInterval (hpi i) (X i).interval
  let F j := IntervalEndpoints.ofInterval (hqj j) (Y j).interval
  have hE i := IntervalEndpoints.support_ofInterval (hpi i) (X i).interval
  have hF j := IntervalEndpoints.support_ofInterval (hqj j) (Y j).interval
  obtain ⟨s, hs, hEs, hFs⟩ := exists_normalizing_radius E F
  obtain ⟨P, Q, hP, hQ, ⟨a⟩⟩ := w.exists_normalized_biproduct
    hpi hqj E F hE hF hs.le hEs hFs
  exact a.exists_gradedMatching_cost_le_of_normalized hpi hqj E F hE hF hs.le hEs hFs
    (fun i => (hP i).1) (fun j => (hQ j).1) (fun i => (hP i).2.1) (fun j => (hQ j).2.1)
    r.coe_nonneg

end Matching

section FinitePL

open TDA.Topology TDA.Simplicial TDA.Sheaf.SingularCochains TDA.Topology.DualCochains

variable (k : Type) [Field k] [HasDerivedCategory.{1} (ModuleCat.{0} k)]
  [HasDerivedCategory.{1} (realLine.Sheaf (ModuleCat.{0} k))]
  {V W : Type} [Fintype V] [Fintype W]
  (K : PreAbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex W)
  [HasDerivedCategory.{1} ((TopCat.of (Realization K)).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory.{1} ((TopCat.of (Realization L)).Sheaf (ModuleCat.{0} k))]
  (h : V → ℝ) (j : W → ℝ)

set_option quotPrecheck false in
local notation "Sh" => realLine.Sheaf (ModuleCat.{0} k)
local notation "Coh" => windowCohomology k
local notation "P[" K "," h "]" => boundedDirectImageRealizationHeight k K h
set_option quotPrecheck false in
local notation "F[" K "," h "]" => (boundedToPlus Sh).obj P[K,h]
set_option quotPrecheck false in
local notation "P₀[" K "," h "]" => (pushforwardPlus k (realizationHeight K h)).obj
  (constantCoefficients k (TopCat.of (Realization K)))

private def heightWindowOpIso (n : ℕ) :
    ((Coh (n : ℤ)).obj P₀[K,h]).rightOp ≅
      intervalSingularHomology k n (realizationHeight K h).hom ⋙ (moduleDual k).rightOp := by
  let A := ((Coh (n : ℤ)).obj P₀[K,h]).rightOp
  let B := intervalSingularHomology k n (realizationHeight K h).hom ⋙ (moduleDual k).rightOp
  have e : B ≅ A := NatIso.ofComponents (fun U => (heightIntervalDualIso k K h U n).op) (by
    intro U V u
    apply Quiver.Hom.unop_inj
    exact (heightIntervalDualIso_restrict k K h u n).symm)
  exact e.symm

omit [HasDerivedCategory.{1} (ModuleCat.{0} k)] in
private theorem heightDirectImage_isGE : P₀[K,h].IsGE 0 :=
  isGE_rightDerivedFunctorPlus_obj _ _ 0

private theorem heightWindow_isZero {n : ℤ} (hn : n < 0) :
    IsZero (((Coh n).obj P₀[K,h]).rightOp) := by
  rw [IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext I
  apply Quiver.Hom.unop_inj
  let X := P₀[K,h]
  let U : Opens realLine := I.toOpens
  have : X.IsGE 0 := heightDirectImage_isGE k K h
  have := openSections_additive k U
  have : ((derivedSections k U).obj X).IsGE 0 :=
    isGE_rightDerivedFunctorPlus_obj (openSections k U) X 0
  exact (Plus.isZero_homology_of_isGE ((derivedSections k U).obj X) 0 n hn).eq_of_src _ _

private def interleavingPostcompose {C D : Type*} [Category* C] [Category* D]
    {ε : ℝ≥0} {F G : OpenInterval ⥤ C} (w : Interleaving ε F G) (D' : C ⥤ D) :
    Interleaving ε (F ⋙ D') (G ⋙ D') :=
  Interleaving.ofApp (Functor.whiskerRight w.φ D') (Functor.whiskerRight w.ψ D')
    (fun U => (D'.map_comp _ _).symm.trans (congrArg D'.map (w.φ_ψ_app U)))
    (fun U => (D'.map_comp _ _).symm.trans (congrArg D'.map (w.ψ_φ_app U)))

/-- Interleavings of the interval singular homology of two finite PL heights induce
interleavings of the opposite window cohomology of their bounded-below constant-coefficient
derived direct images, in every integer degree and at the same radius. -/
def windowCohomologyInterleaving_of_realizationHeight {ε : ℝ≥0}
    (w : ∀ m : ℕ, Interleaving ε (intervalSingularHomology k m (realizationHeight K h).hom)
      (intervalSingularHomology k m (realizationHeight L j).hom)) (n : ℤ) :
    Interleaving ε (((Coh n).obj P₀[K,h]).rightOp) (((Coh n).obj P₀[L,j]).rightOp) := by
  by_cases hneg : n < 0
  · exact (Interleaving.ofIso ((heightWindow_isZero k K h hneg).iso
      (heightWindow_isZero k L j hneg))).mono bot_le
  · let m := n.toNat
    have hm : (m : ℤ) = n := Int.toNat_of_nonneg (le_of_not_gt hneg)
    rw [← hm]
    let z := interleavingPostcompose (w m) (moduleDual k).rightOp
    let a := heightWindowOpIso k K h m
    let b := heightWindowOpIso k L j m
    simpa only [zero_add, add_zero] using
      (((Interleaving.ofIso a).trans z).trans (Interleaving.ofIso b.symm))

variable [∀ a : ℝ, HasDerivedCategory.{1} ((D a).Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory.{1} ((Z a b).Sheaf (ModuleCat.{0} k))]
  [HasDerivedCategory.{1} (pt.Sheaf (ModuleCat.{0} k))]
  [∀ u v : ℝ, HasDerivedCategory.{1} ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat.{0} k))]

omit [HasDerivedCategory.{1} (ModuleCat.{0} k)]
  [∀ a : ℝ, HasDerivedCategory.{1} ((D a).Sheaf (ModuleCat.{0} k))]
  [∀ a b : ℝ, HasDerivedCategory.{1} ((Z a b).Sheaf (ModuleCat.{0} k))] in
private theorem boundedHeightDirectImage_isGE : P[K,h].obj.IsGE 0 :=
  (Plus.isGE_ι_obj_iff P₀[K,h] 0).2 (heightDirectImage_isGE k K h)

/-- Band distance of bounded direct images of finite PL heights is bounded above by the
signed interval Mayer–Vietoris distance. -/
theorem distanceB_realizationHeight_le_intervalMVDistance :
    distanceB P[K,h] P[L,j] ≤
      intervalMVDistance k (realizationHeight K h).hom (realizationHeight L j).hom := by
  let P := P[K,h]
  let Q := P[L,j]
  have : P.obj.IsGE 0 := boundedHeightDirectImage_isGE k K h
  have : Q.obj.IsGE 0 := boundedHeightDirectImage_isGE k L j
  obtain ⟨a, ha⟩ := P.property.2
  obtain ⟨b, hb⟩ := Q.property.2
  let p := strictMono_sortedBreakpoints (vertexHeights h)
  let q := strictMono_sortedBreakpoints (vertexHeights j)
  let hP := hasConstructibleCohomology_boundedDirectImageRealizationHeight k K h
  let hQ := hasConstructibleCohomology_boundedDirectImageRealizationHeight k L j
  obtain ⟨e⟩ := nonempty_iso_biproduct_gradedBarcode k p P 0 a hP
  obtain ⟨f⟩ := nonempty_iso_biproduct_gradedBarcode k q Q 0 b hQ
  apply le_intervalMVDistance_iff.mpr
  rintro ε ⟨w⟩
  let e' : F[K,h] ≅ ⨁ fun i =>
      (gradedBarcodeOccurrence (Finset.Icc 0 a) (gradedBarcode k p P.obj hP) i).obj k p :=
    (boundedToPlus Sh).mapIso e ≪≫ (boundedToPlus Sh).mapBiproduct _
  let f' : F[L,j] ≅ ⨁ fun i =>
      (gradedBarcodeOccurrence (Finset.Icc 0 b) (gradedBarcode k q Q.obj hQ) i).obj k q :=
    (boundedToPlus Sh).mapIso f ≪≫ (boundedToPlus Sh).mapBiproduct _
  have hw₀ : HasWindowCohomologyInterleaving ε P₀[K,h] P₀[L,j] :=
    fun n => ⟨windowCohomologyInterleaving_of_realizationHeight k K L h j w.degree n⟩
  have hw := hw₀.congr
    ((boundedDirectImageRealizationHeightIso k K h).symm ≪≫ e')
    ((boundedDirectImageRealizationHeightIso k L j).symm ≪≫ f')
  obtain ⟨M, hM⟩ := hw.exists_gradedMatching_cost_le (fun _ => p) (fun _ => q)
  exact (distance_le_matchingDistance e' f').trans ((matchingDistance_le_cost M).trans
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hM))

/-- The signed interval Mayer–Vietoris and bounded band distances agree for finite PL heights. -/
theorem intervalMVDistance_eq_distanceB_realizationHeight :
    intervalMVDistance k (realizationHeight K h).hom (realizationHeight L j).hom =
      distanceB P[K,h] P[L,j] :=
  le_antisymm (intervalMVDistance_le_distanceB_realizationHeight k K L h j)
    (distanceB_realizationHeight_le_intervalMVDistance k K L h j)


/-- Zero interval Mayer–Vietoris distance of finite PL heights is equivalent to an
isomorphism of their bounded direct images. -/
theorem intervalMVDistance_realizationHeight_eq_zero_iff_nonempty_iso :
    intervalMVDistance k (realizationHeight K h).hom (realizationHeight L j).hom = 0 ↔
      Nonempty (P[K,h] ≅ P[L,j]) := by
  rw [intervalMVDistance_eq_distanceB_realizationHeight k K L h j]
  let P := P[K,h]
  let Q := P[L,j]
  have : P.obj.IsGE 0 := boundedHeightDirectImage_isGE k K h
  have : Q.obj.IsGE 0 := boundedHeightDirectImage_isGE k L j
  obtain ⟨a, ha⟩ := P.property.2
  obtain ⟨b, hb⟩ := Q.property.2
  let p := strictMono_sortedBreakpoints (vertexHeights h)
  let q := strictMono_sortedBreakpoints (vertexHeights j)
  let hP := hasConstructibleCohomology_boundedDirectImageRealizationHeight k K h
  let hQ := hasConstructibleCohomology_boundedDirectImageRealizationHeight k L j
  constructor
  · intro hd
    have hw := (nonempty_witnessB_iff_distanceB_le p q P Q 0 a 0 b hP hQ
      (le_refl (0 : ℝ))).2 (by simpa [hd])
    rw [nonempty_witnessB_iff] at hw
    obtain ⟨e⟩ := Witness.nonempty_zero_iff.1 hw
    exact ⟨(boundedToPlus Sh).preimageIso e⟩
  · rintro ⟨e⟩
    exact (Witness.ofIso ((boundedToPlus Sh).mapIso e)).distance_eq_zero

/-- Zero interval Mayer–Vietoris distance of finite PL heights is equivalent to
equality of the multisets of real interval supports in every cohomological degree. -/
theorem intervalMVDistance_realizationHeight_eq_zero_iff_gradedBarcodeSets :
    intervalMVDistance k (realizationHeight K h).hom (realizationHeight L j).hom = 0 ↔
      ∀ n : ℤ,
        gradedBarcodeSets k (strictMono_sortedBreakpoints (vertexHeights h)) P[K,h].obj
          (hasConstructibleCohomology_boundedDirectImageRealizationHeight k K h) n =
        gradedBarcodeSets k (strictMono_sortedBreakpoints (vertexHeights j)) P[L,j].obj
          (hasConstructibleCohomology_boundedDirectImageRealizationHeight k L j) n := by
  rw [intervalMVDistance_realizationHeight_eq_zero_iff_nonempty_iso k K L h j]
  let P := P[K,h]
  let Q := P[L,j]
  let S := vertexHeights h ∪ vertexHeights j
  let p := strictMono_sortedBreakpoints (vertexHeights h)
  let q := strictMono_sortedBreakpoints (vertexHeights j)
  let r := strictMono_sortedBreakpoints S
  let hP := hasConstructibleCohomology_boundedDirectImageRealizationHeight k K h
  let hQ := hasConstructibleCohomology_boundedDirectImageRealizationHeight k L j
  have hpS : breakpoints (sortedBreakpoints (vertexHeights h)) ⊆
      breakpoints (sortedBreakpoints S) := by
    rw [breakpoints_sortedBreakpoints, breakpoints_sortedBreakpoints]
    exact Finset.subset_union_left
  have hqS : breakpoints (sortedBreakpoints (vertexHeights j)) ⊆
      breakpoints (sortedBreakpoints S) := by
    rw [breakpoints_sortedBreakpoints, breakpoints_sortedBreakpoints]
    exact Finset.subset_union_right
  have hPr := hP.mono hpS
  have hQr := hQ.mono hqS
  have hpr n := gradedBarcodeSets_eq k p r P.obj hP hPr n
  have hqr n := gradedBarcodeSets_eq k q r Q.obj hQ hQr n
  constructor
  · rintro ⟨e⟩ n
    exact (hpr n).trans ((gradedBarcodeSets_eq_of_iso k r
      ((DerivedCategory.Bounded.ι (C := Sh)).mapIso e) hPr hQr n).trans (hqr n).symm)
  · intro hn
    have hr : Function.Injective (intervalSet (sortedBreakpoints S)) := by
      intro A B e
      apply AlternatingDiagram.eq_of_alive_iff
      intro i
      obtain ⟨x, hx⟩ := stratum_nonempty r i
      exact (mem_intervalSet_iff_alive hx).symm.trans
        ((Set.ext_iff.mp e x).trans (mem_intervalSet_iff_alive hx))
    have hB (n : ℤ) : gradedBarcode k r P.obj hPr n = gradedBarcode k r Q.obj hQr n :=
      Multiset.map_injective hr ((hpr n).symm.trans ((hn n).trans (hqr n)))
    have : P.obj.IsGE 0 := boundedHeightDirectImage_isGE k K h
    have : Q.obj.IsGE 0 := boundedHeightDirectImage_isGE k L j
    obtain ⟨a, ha⟩ := P.property.2
    obtain ⟨b, hb⟩ := Q.property.2
    have : P.obj.IsLE (max a b) :=
      DerivedCategory.TStructure.t.isLE_of_le _ _ _ (le_max_left a b)
    have : Q.obj.IsLE (max a b) :=
      DerivedCategory.TStructure.t.isLE_of_le _ _ _ (le_max_right a b)
    obtain ⟨e⟩ := exists_iso_biproduct_barcodeSheaf k r P.obj 0 (max a b) hPr
    obtain ⟨f⟩ := exists_iso_biproduct_barcodeSheaf k r Q.obj 0 (max a b) hQr
    exact ⟨(DerivedCategory.Bounded.ι (C := Sh)).preimageIso
      (e ≪≫ biproduct.mapIso (fun i => eqToIso (congrArg
        (fun B => (singleFunctor Sh (i : ℤ)).obj (barcodeSheaf k r B)) (hB i))) ≪≫ f.symm)⟩

end FinitePL

end TDA.Sheaf.BandConvolution
