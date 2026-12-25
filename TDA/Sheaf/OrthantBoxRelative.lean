import TDA.Sheaf.OrthantBoxArrows
import TDA.Sheaf.OrthantBoxFibre
import TDA.Sheaf.DerivedProperSupport
import TDA.Sheaf.BandIntervalDegreeOne

/-! # Relative derived sections on a plane birth box -/

noncomputable section

open CategoryTheory Limits TopCat TopCat.Presheaf Topology Set
open scoped NNReal
open TDA.Sheaf.NormedBand

namespace TDA.Sheaf.OrthantBirthFixture

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k
local notation "Sh[" X "]" => TopologicalSheaf Mod X
local notation "single[" X "]" => DerivedCategory.Plus.singleFunctor Sh[X] 0
local notation "PB[" f "]" => TopologicalSheaf.pullback Mod f
local notation "St[" X "," x "]" => TopologicalSheaf.forget Mod X ⋙ stalkFunctor Mod x

private theorem stalkPreservesZeroMorphisms {X : TopCat.{0}} (x : X) :
    (St[X,x]).PreservesZeroMorphisms := by
  have : PreservesFiniteLimits St[X,x] := stalk_preservesFiniteLimits (X := X) k x
  have : (St[X,x]).Additive := Functor.additive_of_preserves_binary_products _
  exact Functor.preservesZeroMorphisms_of_additive _

private def scalarFromPoint (X : TopCat.{0}) :
    (pullbackPlus k (toPt X)).obj ((single[pt]).obj (locallyConstantScalarSheaf k pt)) ≅
      (single[X]).obj (locallyConstantScalarSheaf k X) :=
  rightDerivedFunctorPlusSingleIso (PB[toPt X]) 0 _ ≪≫
    (single[X]).mapIso ((PB[toPt X]).mapIso (constantScalarSheafIso k pt).symm ≪≫
      (pullbackConstantSheafIso k (toPt X)).app _ ≪≫ constantScalarSheafIso k X)

private def constantPullbacks {X Y Z : TopCat.{0}} (p : X ⟶ Y) (q : X ⟶ Z) :
    (pullbackPlus k p).obj ((single[Y]).obj (locallyConstantScalarSheaf k Y)) ≅
      (pullbackPlus k q).obj ((single[Z]).obj (locallyConstantScalarSheaf k Z)) :=
  (pullbackPlus k p).mapIso (scalarFromPoint k Y).symm ≪≫
    (pullbackPlusCompIso k p (toPt Y)).app _ ≪≫
    ((pullbackPlusCompIso k q (toPt Z)).app _).symm ≪≫
    (pullbackPlus k q).mapIso (scalarFromPoint k Z)

private theorem map_unit_of_comp {U X Y : TopCat.{0}} (j : U ⟶ X) (q : X ⟶ Y)
    [IsIso (derivedUnit k q)] [IsIso (derivedUnit k (j ≫ q))]
    (N : DerivedCategory.Plus Sh[Y]) :
    IsIso ((pushforwardPlus k q).map ((derivedUnit k j).app ((pullbackPlus k q).obj N))) := by
  let g := (pushforwardPlus k q).map ((derivedUnit k j).app ((pullbackPlus k q).obj N))
  let t := (pushforwardPlus k q).map ((pushforwardPlus k j).map
    ((pullbackPlusCompIso k j q).hom.app N)) ≫
    (pushforwardPlusCompIso k j q).inv.app ((pullbackPlus k (j ≫ q)).obj N)
  have ht : IsIso t := by dsimp only [t]; infer_instance
  have e : (derivedUnit k q).app N ≫ g ≫ t = (derivedUnit k (j ≫ q)).app N :=
    (derivedUnit_comp_app' k j q N).symm
  have : IsIso (g ≫ t) := IsIso.of_isIso_fac_left e
  exact IsIso.of_isIso_comp_right g t

private theorem box_unit (r : ℝ≥0) (y : Plane) :
    IsIso (derivedUnit k (toPt (TopCat.of (Metric.closedBall y r)))) :=
  isIso_derivedUnit_toPt_of_isCompact_convex k (isCompact_closedBall y r)
    (convex_closedBall y _) ⟨y, Metric.mem_closedBall_self r.coe_nonneg⟩

private abbrev boxSpace (r : ℝ≥0) (y : Plane) := TopCat.of (Metric.closedBall y r)
private abbrev boxSource (r : ℝ≥0) (y : Plane) : boxSpace r y ⟶ space Plane :=
  subspaceInclusion (X := space Plane) (Metric.closedBall y r)

private def omittedInclusion (r : ℝ≥0) (a y : Plane) :
    TopCat.of (omitted r a y) ⟶ boxSpace r y :=
  TopCat.ofHom (ContinuousMap.inclusion fun _ hx => hx.1)

private theorem omitted_range (r : ℝ≥0) (a y : Plane) :
    Set.range (omittedInclusion r a y) = {x | x.val ∉ strictOpen a} := by
  ext x
  exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property.2,
    fun hx => ⟨⟨x.val, x.property, hx⟩, rfl⟩⟩

private theorem omitted_closedEmbedding (r : ℝ≥0) (a y : Plane) :
    IsClosedEmbedding (omittedInclusion r a y) where
  toIsEmbedding := {
    toIsInducing := IsInducing.of_comp (omittedInclusion r a y).hom.continuous
      continuous_subtype_val IsInducing.subtypeVal
    injective := fun _ _ h => Subtype.ext (congrArg (fun z : boxSpace r y => z.val) h) }
  isClosed_range := by
    rw [omitted_range]
    exact (strictOpen a).isOpen.isClosed_compl.preimage continuous_subtype_val

private abbrev birthSequence (a : Plane) : ShortComplex Sh[space Plane] :=
  ShortComplex.mk (intoScalar k a) (cokernel.π (intoScalar k a)) (cokernel.condition _)

private theorem birthSequence_exact (a : Plane) : (birthSequence k a).ShortExact :=
  { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }

private theorem isZero_stalk_quotient (a x : Plane) (hx : x ∈ strictOpen a) :
    IsZero ((cokernel (intoScalar k a)).presheaf.stalk x) := by
  let S := St[space Plane,x]
  letI : S.IsLeftAdjoint := stalk_isLeftAdjoint (X := space Plane) k x
  letI : S.PreservesZeroMorphisms := stalkPreservesZeroMorphisms k (X := space Plane) x
  have : IsIso (S.map (intoScalar k a)) := isIso_stalk_intoScalar k a x hx
  exact (isZero_cokernel_of_epi (S.map (intoScalar k a))).of_iso
    (PreservesCokernel.iso S (intoScalar k a))

private theorem isIso_pull_quotient {X : TopCat.{0}} (p : X ⟶ space Plane) (a : Plane)
    (h : ∀ x : X, p x ∉ strictOpen a) :
    IsIso ((pullbackPlus k p).map ((single[space Plane]).map (cokernel.π (intoScalar k a)))) := by
  let S := (birthSequence k a).map (PB[p])
  have hs := (birthSequence_exact k a).map_of_exact (PB[p])
  have hz : IsZero S.X₁ := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2 fun x =>
    (isZero_openBirth_stalk k a (p x) (h x)).of_iso
      (stalkPullbackSheafIso k p (openBirth k a) x).symm
  have : Mono S.g := (S.exact_iff_mono (hz.eq_of_src _ _)).1 hs.exact
  have : Epi S.g := hs.epi_g
  have : IsIso S.g := isIso_of_mono_of_epi _
  apply (NatIso.isIso_map_iff (singleRightDerivedFunctorPlusIso (PB[p]) 0) _).1
  exact (single[X]).map_isIso S.g


private theorem supported_quotient (r : ℝ≥0) (a y : Plane) :
    IsIso ((derivedUnit k (omittedInclusion r a y)).app ((pullbackPlus k (boxSource r y)).obj
      ((single[space Plane]).obj (cokernel (intoScalar k a))))) := by
  let X := boxSpace r y
  let b := boxSource r y
  let F := cokernel (intoScalar k a)
  let e := rightDerivedFunctorPlusSingleIso (PB[b]) 0 F
  apply (NatTrans.isIso_app_iff_of_iso _ e).2
  apply isIso_derivedUnit_of_closedSupport k _ (omitted_closedEmbedding r a y)
  intro n x hx
  let S := St[X,x]
  letI : S.PreservesZeroMorphisms := stalkPreservesZeroMorphisms k (X := X) x
  by_cases hn : n = 0
  · subst n
    have hm : x.val ∈ strictOpen a := by
      by_contra h
      exact hx ⟨⟨x.val, x.property, h⟩, rfl⟩
    exact (isZero_stalk_quotient k a x.val hm).of_iso
      (S.mapIso ((singleFunctorCompHomologyFunctorIsoPlus Sh[X] 0).app ((PB[b]).obj F)) ≪≫
        (stalkPullbackSheafIso k b F x).symm)
  · rcases lt_or_gt_of_ne hn with h | h
    · exact S.map_isZero (DerivedCategory.Plus.isZero_homology_of_isGE _ 0 n h)
    · exact S.map_isZero (DerivedCategory.Plus.isZero_homology_of_isLE _ 0 n h)

private theorem absolute_to_omitted (r : ℝ≥0) (a y : Plane) (hne : (omitted r a y).Nonempty) :
    IsIso ((pushforwardPlus k (toPt (boxSpace r y))).map
      ((derivedUnit k (omittedInclusion r a y)).app ((pullbackPlus k (boxSource r y)).obj
        ((single[space Plane]).obj (locallyConstantScalarSheaf k (space Plane)))))) := by
  let j := omittedInclusion r a y
  let q := toPt (boxSpace r y)
  have : IsIso (derivedUnit k q) := box_unit k r y
  have : IsIso (derivedUnit k (j ≫ q)) := isIso_derivedUnit_omitted k r a y hne
  let η := Functor.whiskerRight (derivedUnit k j) (pushforwardPlus k q)
  exact (NatTrans.isIso_app_iff_of_iso η (constantPullbacks k (boxSource r y) q)).2
    (map_unit_of_comp k j q _)

private theorem isIso_by_restriction {C D : Type*} [Category* C] [Category* D]
    (R : C ⥤ D) {G : C ⥤ C} (η : 𝟭 C ⟶ G) {X Y : C} (m : X ⟶ Y)
    (hx : IsIso (R.map (η.app X))) (hy : IsIso (η.app Y)) (hm : IsIso (G.map m)) :
    IsIso (R.map m) := by
  have e : R.map m ≫ R.map (η.app Y) = R.map (η.app X) ≫ R.map (G.map m) :=
    (R.map_comp m (η.app Y)).symm.trans ((congrArg R.map (η.naturality m)).trans
      (R.map_comp (η.app X) (G.map m)))
  exact IsIso.of_isIso_fac_right e

private theorem relative_quotient_map (r : ℝ≥0) (a y : Plane) (hne : (omitted r a y).Nonempty) :
    IsIso (((pullbackPlus k (boxSource r y) ⋙ pushforwardPlus k (toPt (boxSpace r y))).map
      ((single[space Plane]).map (cokernel.π (intoScalar k a))))) := by
  let b := boxSource r y
  let j := omittedInclusion r a y
  let q := toPt (boxSpace r y)
  let π := (single[space Plane]).map (cokernel.π (intoScalar k a))
  let m := (pullbackPlus k b).map π
  let R := pushforwardPlus k q
  have hj : IsIso ((pullbackPlus k j).map m) :=
    (NatIso.isIso_map_iff (pullbackPlusCompIso k j b) π).2
      (isIso_pull_quotient k (j ≫ b) a fun z => z.property.2)
  exact isIso_by_restriction R (derivedUnit k j) m
    (absolute_to_omitted k r a y hne) (supported_quotient k r a y)
    ((pushforwardPlus k j).map_isIso ((pullbackPlus k j).map m))

/-- If the box meets the closed complement of the strict birth, its derived sections with
coefficients in the open extension vanish, including when the intersection is a boundary face. -/
theorem isZero_box_sections_of_omitted (r : ℝ≥0) (a y : Plane)
    (hne : (omitted r a y).Nonempty) :
    IsZero ((pullbackPlus k (subspaceInclusion (X := space Plane) (Metric.closedBall y r)) ⋙
      pushforwardPlus k (toPt (TopCat.of (Metric.closedBall y r)))).obj
        (derivedOpenBirth k a)) := by
  let F := pullbackPlus k (boxSource r y) ⋙ pushforwardPlus k (toPt (boxSpace r y))
  let S := birthSequence_exact k a
  let Δ := BandConvolution.singleTrianglePlus S
  exact Pretriangulated.Triangle.isZero₁_of_isIso₂ (F.mapTriangle.obj Δ)
    (F.map_distinguished Δ (BandConvolution.singleTrianglePlus_distinguished S))
    (relative_quotient_map k r a y hne)

/-- The lower corner as a point of the closed box. -/
def boxCornerPoint (r : ℝ≥0) (y : Plane) : pt ⟶ TopCat.of (Metric.closedBall y r) :=
  ptOf ⟨lower r y, (corner r y).property⟩

/-- On a box contained in the birth open, the scalar inclusion trivializes the inverse image. -/
def fullBoxScalar (r : ℝ≥0) (a y : Plane) (h : ¬ (omitted r a y).Nonempty) :
    (pullbackPlus k (subspaceInclusion (X := space Plane) (Metric.closedBall y r))).obj
        (derivedOpenBirth k a) ≅
      (pullbackPlus k (toPt (TopCat.of (Metric.closedBall y r)))).obj
        ((single[pt]).obj (locallyConstantScalarSheaf k pt)) := by
  let b := boxSource r y
  let f := intoScalar k a
  have : IsIso ((PB[b]).map f) := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).2
    intro z
    apply (NatIso.isIso_map_iff (stalkPullbackSheafNatIso k b z) f).1
    apply isIso_stalk_intoScalar
    by_contra hz
    exact h ⟨z.val, z.property, hz⟩
  have : IsIso ((pullbackPlus k b).map ((single[space Plane]).map f)) :=
    (NatIso.isIso_map_iff (singleRightDerivedFunctorPlusIso (PB[b]) 0) f).1
      ((single[boxSpace r y]).map_isIso _)
  exact asIso ((pullbackPlus k b).map ((single[space Plane]).map f)) ≪≫
    constantPullbacks k b (toPt (boxSpace r y))

private theorem restrict_unit {U X : TopCat.{0}} (d : U ⟶ X) (t : X ⟶ pt)
    [IsIso (derivedUnit k t)] (N : DerivedCategory.Plus Sh[pt]) :
    (derivedUnit k t).app N ≫ (corrRestr k d t t).app N = (derivedUnit k (d ≫ t)).app N := by
  have h := NatTrans.congr_app (corrUnitIso_inv_corrRestr k d (u := t) (v := t) rfl) N
  simpa only [corrUnitIso, NatTrans.comp_app, Iso.trans_inv, Iso.symm_inv, asIso_hom,
    Functor.isoWhiskerRight_inv, congrIsoOfEq_refl, Iso.refl_inv, Functor.whiskerRight_id',
    Category.comp_id, NatTrans.id_app, eqToHom_refl] using h

private theorem paste_section {C : Type*} [Category* C] {A B C₁ D E : C}
    (u : A ⟶ B) (v : B ⟶ C₁) (w : C₁ ⟶ D) (s : B ⟶ E) (t : E ⟶ D) (z : A ⟶ E)
    (h : s ≫ t = v ≫ w) (h' : u ≫ s = z) : u ≫ v ≫ w = z ≫ t := by
  rw [← h, ← Category.assoc, h']

private theorem constant_section_restriction {U X Y : TopCat.{0}} (d : U ⟶ X)
    (t : X ⟶ pt) [IsIso (derivedUnit k t)] (b : X ⟶ Y)
    (N : DerivedCategory.Plus Sh[pt]) (M : DerivedCategory.Plus Sh[Y])
    (c : (pullbackPlus k t).obj N ⟶ (pullbackPlus k b).obj M) :
    (derivedUnit k t).app N ≫ (pushforwardPlus k t).map c ≫ (corrRestr k d b t).app M =
      (derivedUnit k (d ≫ t)).app N ≫ (pushforwardPlus k (d ≫ t)).map
        ((pullbackPlusCompIso k d t).inv.app N ≫ (pullbackPlus k d).map c ≫
          (pullbackPlusCompIso k d b).hom.app M) := by
  let v := (pullbackPlusCompIso k d t).inv.app N ≫ (pullbackPlus k d).map c ≫
    (pullbackPlusCompIso k d b).hom.app M
  have hv := corrRestr_app_comp_map k d t b t N M c v
    ((pullbackPlusCompIso k d t).app N |>.hom_inv_id_assoc _)
  exact paste_section _ _ _ _ _ _ hv (restrict_unit k d t N)

/-- On a box inside the strict orthant, evaluation sends the constant section to its
restriction at the corner. The scalar trivialization is induced by the section one. -/
theorem boxCornerRestriction_generator (r : ℝ≥0) (a y : Plane) (h : ¬ (omitted r a y).Nonempty) :
    let B := TopCat.of (Metric.closedBall y r)
    let t := toPt B
    let b := subspaceInclusion (X := space Plane) (Metric.closedBall y r)
    let d := boxCornerPoint r y
    let N := (single[pt]).obj (locallyConstantScalarSheaf k pt)
    let M := derivedOpenBirth k a
    let c := (fullBoxScalar k r a y h).inv
    (derivedUnit k t).app N ≫ (pushforwardPlus k t).map c ≫ (corrRestr k d b t).app M =
      (derivedUnit k (d ≫ t)).app N ≫ (pushforwardPlus k (d ≫ t)).map
        ((pullbackPlusCompIso k d t).inv.app N ≫ (pullbackPlus k d).map c ≫
          (pullbackPlusCompIso k d b).hom.app M) := by
  have := box_unit k r y
  exact constant_section_restriction k _ _ _ _ _ _

private theorem pullBirth_zero {X : TopCat.{0}} (b : X ⟶ space Plane) (a : Plane)
    (h : ∀ x : X, b x ∉ strictOpen a) : IsZero ((pullbackPlus k b).obj (derivedOpenBirth k a)) := by
  have hz : IsZero ((PB[b]).obj (openBirth k a)) :=
    (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2 fun x =>
      (isZero_openBirth_stalk k a (b x) (h x)).of_iso (stalkPullbackSheafIso k b _ x).symm
  exact ((single[X]).map_isZero hz).of_iso (rightDerivedFunctorPlusSingleIso (PB[b]) 0 _)

/-- Restriction of relative derived sections to the lower corner is an isomorphism. -/
theorem isIso_boxCornerRestriction (r : ℝ≥0) (a y : Plane) :
    IsIso ((corrRestr k (boxCornerPoint r y)
      (subspaceInclusion (X := space Plane) (Metric.closedBall y r))
      (toPt (TopCat.of (Metric.closedBall y r)))).app (derivedOpenBirth k a)) := by
  let d := boxCornerPoint r y
  let b := boxSource r y
  let t := toPt (boxSpace r y)
  let D := derivedOpenBirth k a
  by_cases h : (omitted r a y).Nonempty
  · have h₁ := isZero_box_sections_of_omitted k r a y h
    have h₂ := pullBirth_zero k (d ≫ b) a (fun _ => (omitted_nonempty_iff r a y).1 h)
    exact isIso_of_source_target_iso_zero _ h₁.isoZero
      (((pushforwardPlus k (d ≫ t)).map_isZero h₂).isoZero)
  · have : IsIso (derivedUnit k t) := box_unit k r y
    have : IsIso (d ≫ t) := inferInstanceAs (IsIso (𝟙 pt))
    let η := Functor.whiskerRight (derivedUnit k d) (pushforwardPlus k t)
    have hm : IsIso ((pushforwardPlus k t).map
        ((derivedUnit k d).app ((pullbackPlus k b).obj D))) :=
      (NatTrans.isIso_app_iff_of_iso η (fullBoxScalar k r a y h)).2
        (map_unit_of_comp k d t _)
    change IsIso ((corrRestr k d b t).app D)
    rw [corrRestr_app]
    infer_instance

private theorem reflect_point_push {X Y : DerivedCategory.Plus Sh[pt]} (f : X ⟶ Y)
    (hf : IsIso ((pushforwardPlus k (𝟙 pt)).map f)) : IsIso f := by
  exact (NatIso.isIso_map_iff (asIso (derivedCounit k (𝟙 pt))) f).1
    ((pullbackPlus k (𝟙 pt)).map_isIso _)

private abbrev boxChain (r : ℝ≥0) (y : Plane) :=
  corrCompToChain k (p Plane r) (q Plane r) (ptOf (X := space Plane) y) (𝟙 pt)
    (fibreEmb Plane r y) (toPt (boxSpace r y)) (fibreEmb_comp_q r y)

private abbrev pointChain (r : ℝ≥0) (y : Plane) :=
  corrCompToChain k (corner r ≫ p Plane r) (corner r ≫ q Plane r)
    (𝟙 pt ≫ ptOf (X := space Plane) y) (𝟙 pt ≫ 𝟙 pt) (ptOf y) (𝟙 pt) rfl

private theorem isIso_boxChain (r : ℝ≥0) (y : Plane) : IsIso (boxChain k r y) := by
  let : CompactSpace (boxSpace r y) := isCompact_iff_compactSpace.mp (isCompact_closedBall y r)
  have := isIso_baseChange_of_compactFibre k (isProperMap_q Plane r).isClosedMap y
    (fibreEmb Plane r y) (toProd Plane r) (isInducing_fibreEmb_toProd r y) (range_fibreEmb r y)
    (fibreEmb_comp_q r y)
  apply isIso_corrCompToChain

private theorem isIso_pointChain (r : ℝ≥0) (y : Plane) : IsIso (pointChain k r y) := by
  have : IsIso (corner r ≫ q Plane r) := inferInstanceAs (IsIso (𝟙 (space Plane)))
  let v := ptOf (X := space Plane) y
  have w : v ≫ corner r ≫ q Plane r = 𝟙 pt ≫ 𝟙 pt ≫ v := rfl
  have : IsIso (baseChange k w) := isIso_baseChange_of_isIso k w
  exact isIso_corrCompToChain k _ _ _ _ _ _ w

private theorem map_isIso_of_restriction_square
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F G : C ⥤ D} {H I : D ⥤ E} {J K L : C ⥤ E}
    (a : F ⟶ G) (b : H ⟶ I) (u : G ⋙ I ⟶ J) (v : J ⟶ K) (w : F ⋙ H ⟶ L) (t : L ⟶ K)
    (e : (a ◫ b) ≫ u ≫ v = w ≫ t) (M : C)
    [IsIso b] [IsIso u] [IsIso v] [IsIso w] (ht : IsIso (t.app M)) : IsIso (H.map (a.app M)) := by
  have h : (a ◫ b).app M ≫ u.app M ≫ v.app M = w.app M ≫ t.app M := NatTrans.congr_app e M
  have : IsIso ((a ◫ b).app M) := IsIso.of_isIso_fac_right h
  exact IsIso.of_isIso_fac_right (show H.map (a.app M) ≫ b.app (G.obj M) = (a ◫ b).app M from
    b.naturality (a.app M))

private theorem corner_on_fibre (r : ℝ≥0) (a y : Plane) :
    IsIso ((pullbackPlus k (ptOf (X := space Plane) y) ⋙ pushforwardPlus k (𝟙 pt)).map
      (cornerEvaluation k r a)) := by
  let v := ptOf (X := space Plane) y
  let d := boxCornerPoint r y
  let α := fibreEmb Plane r y
  let β := toPt (boxSpace r y)
  have ha : v ≫ corner r = d ≫ α := rfl
  have hb : 𝟙 pt ≫ 𝟙 pt = d ≫ β := rfl
  have w : α ≫ q Plane r = β ≫ v := fibreEmb_comp_q r y
  have w' : v ≫ corner r ≫ q Plane r = 𝟙 pt ≫ 𝟙 pt ≫ v := rfl
  have h₁ := isIso_boxChain k r y
  have h₂ := isIso_pointChain k r y
  have hs := corrCompToChain_corrRestr k (p Plane r) (q Plane r) v (𝟙 pt) α β v (𝟙 pt)
    (corner r) (𝟙 pt) d ha hb w w'
  exact map_isIso_of_restriction_square _ _ _ _ _ _ hs (derivedOpenBirth k a)
    (isIso_boxCornerRestriction k r a y)

/-- Lower-corner evaluation identifies the box transform of the strict open birth with the
translation correspondence, at every nonnegative radius. -/
theorem isIso_cornerEvaluation (r : ℝ≥0) (a : Plane) : IsIso (cornerEvaluation k r a) := by
  apply (isIso_iff_forall_isIso_pullbackPlus_pt _).2
  intro y
  exact reflect_point_push k _ (corner_on_fibre k r a y)

/-- The generator arrow to the positively translated open birth identifies it with the band
transform of the original birth. -/
def boxBirthIso (r : ℝ≥0) (a : Plane) :
    (T k Plane r).obj (derivedOpenBirth k a) ≅ derivedOpenBirth k (fun i => a i + r) := by
  let b : Plane := fun i => a i + r
  have : IsIso (cornerEvaluation k r a) := isIso_cornerEvaluation k r a
  let d := corner r ≫ q Plane r
  have : PreservesFiniteColimits (TopologicalSheaf.pushforward Mod d) :=
    preservesFiniteColimits_pushforward_of_isClosedEmbedding k (f := d) .id
  let c := rightDerivedFunctorPlusSingleIso (PB[corner r ≫ p Plane r]) 0 (openBirth k a) ≪≫
    (single[space Plane]).mapIso (cornerPullbackIso k r a)
  exact asIso (cornerEvaluation k r a) ≪≫ (pushforwardPlus k d).mapIso c ≪≫
    rightDerivedFunctorPlusSingleIso (TopologicalSheaf.pushforward Mod d) 0 (openBirth k b)

/-- The forward map to the translated birth is the constant-generator arrow. -/
theorem boxBirthIso_hom (r : ℝ≥0) (a : Plane) :
    (boxBirthIso k r a).hom = boxGenerator k r (a := a) (b := fun i => a i + r) le_rfl := rfl

end TDA.Sheaf.OrthantBirthFixture
