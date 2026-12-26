import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import TDA.Sheaf.BandDirectImageApplications
import TDA.Sheaf.ClosedEmbedding
import TDA.Sheaf.ConstantSheaf
import TDA.Sheaf.CompactConvexProjection

/-!
# The derived direct image of a single closed simplex

The graph of the affine height in barycentric coordinates is compact and convex.
Projecting the graph onto its height range carries the constant sheaf to the constant
sheaf. The inclusion of the height range into the real line is a closed embedding.
-/

noncomputable section

open CategoryTheory DerivedCategory Limits Set Topology
open TDA.Simplicial TDA.Topology
open Convexity

namespace TDA.Sheaf.BandConvolution

attribute [local instance] Classical.propDecidable

variable (k : Type) [Ring k]

/-- Pulling back a constant sheaf gives the constant sheaf with the same value. -/
def constShPullbackIso {X Y : TopCat.{0}} (f : X ⟶ Y) (N : TopologicalSheaf (ModuleCat.{0} k) pt) :
    (TopologicalSheaf.pullback (ModuleCat.{0} k) f).obj (constSh k Y N) ≅ constSh k X N := by
  have h : f ≫ toPt Y = toPt X := TopCat.ext fun _ => rfl
  exact (pullbackCompIso k f (toPt Y)).app N ≪≫
    (eqToIso (congrArg (fun g : X ⟶ pt => TopologicalSheaf.pullback (ModuleCat.{0} k) g) h)).app N

/-- Pullback of a degree-zero constant sheaf identifies with the degree-zero constant
sheaf on the source. -/
def constantCoefficientsPullbackIso {X Y : TopCat.{0}} (f : X ⟶ Y)
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)] :
    (pullbackPlus k f).obj (constantCoefficients k Y) ≅ constantCoefficients k X :=
  rightDerivedFunctorPlusSingleIso (TopologicalSheaf.pullback (ModuleCat k) f) 0 _ ≪≫
    (Plus.singleFunctor _ 0).mapIso (constShPullbackIso k f (pointCoefficients k))

/-- A map with invertible derived unit carries constant coefficients to constant coefficients
before the remaining direct image. -/
def directImageConstantCompIso {X Y Z : TopCat.{0}}
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Y)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) Z)]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso (derivedUnit k f)] :
    (pushforwardPlus k (f ≫ g)).obj (constantCoefficients k X) ≅
      (pushforwardPlus k g).obj (constantCoefficients k Y) :=
  (pushforwardPlusCompIso k f g).app _ ≪≫
    (pushforwardPlus k g).mapIso
      ((pushforwardPlus k f).mapIso (constantCoefficientsPullbackIso k f).symm ≪≫
        (asIso ((derivedUnit k f).app (constantCoefficients k Y))).symm)

variable [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ a b : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Icc a b)))]

private def directImageConstantIsoOfFactor {X Y : TopCat.{0}}
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) Y)]
    (f : X ⟶ Y) (i : Y ⟶ realLine) (hi : IsClosedEmbedding i)
    [IsIso (derivedUnit k f)] :
    (pushforwardPlus k (f ≫ i)).obj (constantCoefficients k X) ≅
      (Plus.singleFunctor _ 0).obj
        ((TopologicalSheaf.pushforward (ModuleCat k) i).obj (constSh k Y (pointCoefficients k))) := by
  let : PreservesFiniteColimits (TopologicalSheaf.pushforward (ModuleCat k) i) :=
    preservesFiniteColimits_pushforward_of_isClosedEmbedding k hi
  exact directImageConstantCompIso k f i ≪≫
    rightDerivedFunctorPlusSingleIso (TopologicalSheaf.pushforward (ModuleCat k) i) 0 _

/-- The closed face in a realization consists of the points supported on the given vertex set. -/
def closedFace {V : Type} (K : PreAbstractSimplicialComplex V) (A : Finset V) :
    Set (Realization K) :=
  {x | x.val.weights.support ⊆ A}

/-- Each face is a closed subspace of the realization. -/
theorem isClosed_closedFace {V : Type} (K : PreAbstractSimplicialComplex V) (A : Finset V) :
    IsClosed (closedFace K A) := by
  have he : closedFace K A =
      ⋂ v ∈ (A : Set V)ᶜ, {x : Realization K | x.val.weights v = 0} := by
    ext x
    simp only [closedFace, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h v hv
      exact Finsupp.notMem_support_iff.mp (fun hv' => hv (h hv'))
    · intro h v hv
      by_contra hv'
      exact (Finsupp.mem_support_iff.mp hv) (h v hv')
  rw [he]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq ((StdSimplex.continuous_weights_apply ℝ v).comp continuous_subtype_val)
      continuous_const

/-- Intersecting two closed faces intersects their allowed vertex sets. -/
theorem closedFace_inter {V : Type} [DecidableEq V] (K : PreAbstractSimplicialComplex V)
    (A B : Finset V) : closedFace K (A ∩ B) = closedFace K A ∩ closedFace K B := by
  ext x
  exact Finset.subset_inter_iff

private def weightFace {V : Type} [Fintype V] (A : Finset V) : Set (V → ℝ) :=
  range (fun w : StdSimplex ℝ V => (w.weights : V → ℝ)) ∩
    ⋂ v ∈ (A : Set V)ᶜ, {w | w v = 0}

private theorem isCompact_weightFace {V : Type} [Fintype V] (A : Finset V) :
    IsCompact (weightFace A) :=
  (isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous).inter_right
    (isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (continuous_apply v)
      continuous_const)

private theorem convex_weightFace {V : Type} [Fintype V] (A : Finset V) :
    Convex ℝ (weightFace A) := by
  change Convex ℝ (range (fun w : StdSimplex ℝ V => (w.weights : V → ℝ)) ∩ _)
  rw [StdSimplex.range_toFun_comp_weights]
  intro x hx y hy a b ha hb hab
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq] at hx hy ⊢
  refine ⟨⟨fun v => add_nonneg (mul_nonneg ha (hx.1.1 v)) (mul_nonneg hb (hy.1.1 v)), ?_⟩,
    fun v hv => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1.2, hy.1.2, mul_one, hab]
  · simp [hx.2 v hv, hy.2 v hv]

private theorem weights_closedFace_range {V : Type} [Fintype V]
    {K : PreAbstractSimplicialComplex V} {A : Finset V} (hA : A ∈ K) :
    range (fun x : closedFace K A => (x.val.val.weights : V → ℝ)) = weightFace A := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨mem_range_self x.val.val, ?_⟩
    simp only [mem_iInter, mem_ofPred_eq]
    intro v hv
    exact Finsupp.notMem_support_iff.mp (fun h => hv (x.property h))
  · rintro ⟨hw, hz⟩
    obtain ⟨x, rfl⟩ := hw
    have hx : x.weights.support ⊆ A := by
      intro v hv
      by_contra h
      exact (Finsupp.mem_support_iff.mp hv) ((mem_iInter.1 (mem_iInter.1 hz v)) h)
    exact ⟨⟨⟨x, (K.isRelLowerSet_faces hA).2 hx x.support_weights_nonempty⟩, hx⟩, rfl⟩

/-- The restriction of an affine realization height to a closed face. -/
def closedFaceHeight {V : Type} [Fintype V] (K : PreAbstractSimplicialComplex V)
    (A : Finset V) (h : V → ℝ) : TopCat.of (closedFace K A) ⟶ realLine :=
  subspaceInclusion (X := TopCat.of (Realization K)) (closedFace K A) ≫ realizationHeight K h

/-- A closed-face height evaluates the affine combination of the vertex heights. -/
theorem closedFaceHeight_apply {V : Type} [Fintype V] (K : PreAbstractSimplicialComplex V)
    (A : Finset V) (h : V → ℝ) (x : closedFace K A) :
    closedFaceHeight K A h x = ∑ v, x.val.val.weights v • h v := rfl

private def linearHeight {V : Type} [Fintype V] (h : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ v, w v • h v
  map_add' x y := by simp [smul_eq_mul, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The image of a closed face under affine height is the interval between the minimum and
maximum on that face. -/
theorem range_closedFaceHeight {V : Type} [Fintype V]
    {K : PreAbstractSimplicialComplex V} {A : Finset V} (hA : A ∈ K) (h : V → ℝ) :
    range (closedFaceHeight K A h) =
      Icc (sInf (range (closedFaceHeight K A h))) (sSup (range (closedFaceHeight K A h))) := by
  have he : range (closedFaceHeight K A h) = linearHeight h '' weightFace A := by
    rw [← weights_closedFace_range hA, ← range_comp]
    rfl
  rw [he]
  have hne : (weightFace A).Nonempty := by
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hA).1
    have hvK := (K.isRelLowerSet_faces hA).2 (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)
    let x : closedFace K A :=
      ⟨SubdivisionRealization.vertexPoint K v hvK, by
        change (StdSimplex.single v).weights.support ⊆ A
        simpa using Finset.singleton_subset_iff.mpr hv⟩
    exact ⟨x.val.val.weights, weights_closedFace_range hA ▸ mem_range_self x⟩
  have hv := (convex_weightFace A).linear_image (linearHeight h)
  exact eq_Icc_of_connected_compact ⟨hne.image _, hv.isPreconnected⟩
    ((isCompact_weightFace A).image (linearHeight h).continuous_of_finiteDimensional)

/-- The derived direct image from a single closed face is the constant sheaf of its closed
height interval, pushed forward along the interval inclusion and placed in degree zero. -/
def directImageConstantClosedFaceIso {V : Type} [Fintype V]
    {K : PreAbstractSimplicialComplex V} {A : Finset V} (hA : A ∈ K) (h : V → ℝ)
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (closedFace K A)))] :
    let H := range (closedFaceHeight K A h)
    let I : Set ℝ := Icc (sInf H) (sSup H)
    (pushforwardPlus k (closedFaceHeight K A h)).obj (constantCoefficients k _) ≅
      (Plus.singleFunctor _ 0).obj
        ((TopologicalSheaf.pushforward (ModuleCat k) (subspaceInclusion (X := realLine) I)).obj
          (constSh k (TopCat.of I) (pointCoefficients k))) := by
  dsimp only
  let X := TopCat.of (closedFace K A)
  let H := range (closedFaceHeight K A h)
  let I : Set ℝ := Icc (sInf H) (sSup H)
  let l := (linearHeight h).prod (LinearMap.id : (V → ℝ) →ₗ[ℝ] (V → ℝ))
  let w : X → (V → ℝ) := fun x => x.val.val.weights
  let G : Set (ℝ × (V → ℝ)) := range (l ∘ w)
  have hG : G = l '' weightFace A := by
    rw [← weights_closedFace_range hA, ← range_comp]
  have he : IsEmbedding (l ∘ w) := by
    have hw : IsEmbedding w :=
      (Realization.isEmbedding_weights (K := K)).comp IsEmbedding.subtypeVal
    have hl : Continuous l := l.continuous_of_finiteDimensional
    exact ⟨IsInducing.of_comp (hl.comp hw.continuous) continuous_snd hw.isInducing,
      fun a b hab => hw.injective (congrArg Prod.snd hab)⟩
  let e : X ≅ TopCat.of G := TopCat.isoOfHomeo he.toHomeomorph
  let : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of G)) := .standard _
  let : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Prod.fst '' G))) :=
    .standard _
  have hg : IsCompact G := hG.symm ▸
    (isCompact_weightFace A).image l.continuous_of_finiteDimensional
  have hv : Convex ℝ G := hG.symm ▸ (convex_weightFace A).linear_image l
  have := CompactConvexProjection.isIso_derivedUnit_project_pi k hg hv
  have heq : Prod.fst '' G = I := by
    change Prod.fst '' range (l ∘ w) = I
    rw [← range_comp]
    exact range_closedFaceHeight hA h
  let j : TopCat.of (Prod.fst '' G) ≅ TopCat.of I :=
    TopCat.isoOfHomeo (Homeomorph.setCongr heq)
  let f := e.hom ≫ CompactConvexProjection.project G ≫ j.hom
  let i := subspaceInclusion (X := realLine) I
  have hh : closedFaceHeight K A h = f ≫ i := TopCat.ext fun _ => rfl
  have hunit : IsIso (derivedUnit k f) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro F
    dsimp only [f]
    rw [derivedUnit_comp_app', derivedUnit_comp_app']
    infer_instance
  have hi : IsClosedEmbedding i := isClosed_Icc.isClosedEmbedding_subtypeVal
  exact (congrIsoOfEq (pushforwardPlus k) hh).app (constantCoefficients k X) ≪≫
    directImageConstantIsoOfFactor k f i hi

/-- If a closed face has a single height, its derived direct image is the skyscraper
at that height in degree zero. -/
def directImageConstantClosedFaceSkyscraperIso {V : Type} [Fintype V]
    {K : PreAbstractSimplicialComplex V} {A : Finset V} (hA : A ∈ K) (h : V → ℝ)
    [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (closedFace K A)))]
    {a : ℝ} (ha : range (closedFaceHeight K A h) = {a}) :
    (pushforwardPlus k (closedFaceHeight K A h)).obj (constantCoefficients k _) ≅
      (Plus.singleFunctor _ 0).obj (_root_.skyscraperSheaf a (ModuleCat.of k k)) := by
  let H := range (closedFaceHeight K A h)
  let I := Icc (sInf H) (sSup H)
  have hI : I = {a} := (range_closedFaceHeight hA h).symm.trans ha
  let : Unique I :=
    ⟨⟨⟨a, hI.symm ▸ mem_singleton a⟩⟩, fun x =>
      Subtype.ext (mem_singleton_iff.mp (hI ▸ x.property))⟩
  let j : TopCat.of I ≅ pt := TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique I pt)
  let i := subspaceInclusion (X := realLine) I
  let q := ptOf (X := realLine) a
  have hi : i = j.hom ≫ q := TopCat.ext fun x =>
    mem_singleton_iff.mp (hI ▸ x.property)
  let : PreservesFiniteColimits (TopologicalSheaf.pushforward (ModuleCat k) i) :=
    preservesFiniteColimits_pushforward_of_isClosedEmbedding k
      (show IsClosedEmbedding i from isClosed_Icc.isClosedEmbedding_subtypeVal)
  have hq : IsClosedEmbedding q :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap q.hom.continuous
      (fun _ _ _ => Subsingleton.elim _ _) q.hom.continuous.isClosedMap
  let : PreservesFiniteColimits (TopologicalSheaf.pushforward (ModuleCat k) q) :=
    preservesFiniteColimits_pushforward_of_isClosedEmbedding k hq
  exact directImageConstantClosedFaceIso k hA h ≪≫
    (rightDerivedFunctorPlusSingleIso (TopologicalSheaf.pushforward (ModuleCat k) i) 0 _).symm ≪≫
    (congrIsoOfEq (pushforwardPlus k) hi).app (constantCoefficients k _) ≪≫
    directImageConstantCompIso k j.hom q ≪≫
    rightDerivedFunctorPlusSingleIso (TopologicalSheaf.pushforward (ModuleCat k) q) 0 _ ≪≫
    (Plus.singleFunctor _ 0).mapIso
      ((TopologicalSheaf.pushforward (ModuleCat k) q).mapIso
        (constSh_pt_iso (pointCoefficients k)) ≪≫
        pushforward_ptOf_pointCoefficients_iso k a)


end TDA.Sheaf.BandConvolution
