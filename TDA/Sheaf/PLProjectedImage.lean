import TDA.Sheaf.NormedBand
import TDA.Sheaf.PLConstructible
import TDA.Topology.PLProjection

/-!
# Projecting finite PL direct images onto the line

The composition isomorphism identifies the iterated derived direct image with the
direct image of the affine height. The latter supplies the bounds on cohomological
degrees and a single finite stratification for all cohomology sheaves.
-/

noncomputable section

open CategoryTheory DerivedCategory TDA.Simplicial TDA.Topology

namespace TDA.Sheaf.BandConvolution

open RealConstructible RealStratification

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A Euclidean unit direction in the plane. -/
abbrev UnitDir := {u : Plane // ‖u‖ = 1}

/-- Signed scalar projection onto the oriented axis of a unit vector. -/
abbrev axisMap (u : UnitDir) : NormedBand.space Plane ⟶ realLine :=
  TopCat.ofHom (innerSL ℝ u.val).toContinuousMap

section Geometry

variable {V : Type} [Fintype V] (K : PreAbstractSimplicialComplex V) (p : V → Plane)
  (u : UnitDir)

/-- Affine interpolation of the planar vertex positions on each simplex. -/
abbrev planeMap : TopCat.of (Realization K) ⟶ NormedBand.space Plane :=
  TopCat.ofHom (SubdivisionRealization.realize p K 0)

/-- The scalar projections of all vertex labels. -/
abbrev heights : V → ℝ := innerSL ℝ u.val ∘ p

/-- The upper degree bound from the cover by all faces, equal to `-1` for no faces. -/
abbrev lastDegree : ℤ := (K.faces.toFinite.toFinset.card : ℤ) - 1

/-- Projecting the interpolated map gives the affine height of the projected vertices. -/
theorem planeMap_comp :
    planeMap K p ≫ axisMap u = realizationHeight K (heights p u) :=
  TopCat.ext fun x => ContinuousMap.congr_fun
    (SubdivisionRealization.comp_realize (innerSL ℝ u.val) p K 0) x

end Geometry

variable (k : Type)

section Ring

variable [Ring k]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (NormedBand.space Plane))]
  {V : Type} [Fintype V] (K : PreAbstractSimplicialComplex V)
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization K)))]
  (p : V → Plane) (u : UnitDir)

/-- Derived direct image of the degree-zero constant sheaf along the planar PL map. -/
abbrev planeImage : Plus (TopologicalSheaf (ModuleCat.{0} k) (NormedBand.space Plane)) :=
  (pushforwardPlus k (planeMap K p)).obj (constantCoefficients k _)

/-- The ordinary derived direct image of the planar image along the projection. -/
abbrev projectedPlus : Plus (TopologicalSheaf (ModuleCat.{0} k) realLine) :=
  (pushforwardPlus k (axisMap u)).obj (planeImage k K p)

/-- The composition comparison at constant coefficients, followed by the PL map equality. -/
def projectedIso :
    projectedPlus k K p u ≅
      (pushforwardPlus k (realizationHeight K (heights p u))).obj
        (constantCoefficients k _) :=
  (pushforwardPlusCompIso k (planeMap K p) (axisMap u)).symm.app (constantCoefficients k _) ≪≫
    (congrIsoOfEq (pushforwardPlus k) (planeMap_comp K p u)).app _

variable [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ a b : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc a b)))]

/-- The bounded direct image for the single affine height on the realization. -/
abbrev heightB : Bounded (TopologicalSheaf (ModuleCat.{0} k) realLine) :=
  boundedDirectImageRealizationHeight k K (heights p u)

/-- The iterated image has cohomology only in degrees zero through the face count minus one. -/
theorem projectedAmplitude :
    (projectedPlus k K p u).IsGE 0 ∧
    (projectedPlus k K p u).IsLE (lastDegree K) := by
  have amp := isGE_isLE_directImage_realizationHeight k K (heights p u)
    K.faces.toFinite.toFinset (fun _ hA => K.faces.toFinite.mem_toFinset.mp hA)
    (fun x => ⟨x.val.weights.support, K.faces.toFinite.mem_toFinset.mpr x.property,
      Finset.Subset.rfl⟩)
  have := amp.1
  have := amp.2
  let e := (projectedIso k K p u).symm
  exact ⟨Plus.TStructure.t.isGE_of_iso e 0, Plus.TStructure.t.isLE_of_iso e (lastDegree K)⟩

/-- The iterated direct image as a bounded object on the line. -/
def projectedB : Bounded (TopologicalSheaf (ModuleCat.{0} k) realLine) :=
  let P := projectedPlus k K p u
  ⟨P.obj, P.property, lastDegree K,
    (Plus.isLE_ι_obj_iff P _).2 (projectedAmplitude k K p u).2⟩

/-- The projection comparison in the bounded derived category. -/
def projectedIsoB : projectedB k K p u ≅ heightB k K p u :=
  (boundedToPlus (TopologicalSheaf (ModuleCat.{0} k) realLine)).preimageIso
    (X := projectedB k K p u) (Y := heightB k K p u) (projectedIso k K p u)

/-- Inclusion into the bounded-below category recovers the original comparison. -/
theorem mapIso_projectedIsoB :
    (boundedToPlus (TopologicalSheaf (ModuleCat.{0} k) realLine)).mapIso (projectedIsoB k K p u) =
      projectedIso k K p u := by
  apply Iso.ext
  exact (boundedToPlus (TopologicalSheaf (ModuleCat.{0} k) realLine)).map_preimage
    (X := projectedB k K p u) (Y := heightB k K p u) (projectedIso k K p u).hom

end Ring

variable [Field k] [HasDerivedCategory.{1} (ModuleCat.{0} k)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (NormedBand.space Plane))]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ a b : ℝ, HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc a b)))]
  {V : Type} [Fintype V] (K : PreAbstractSimplicialComplex V)
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization K)))]
  (p : V → Plane) (u : UnitDir)

/-- Over a field, every cohomology sheaf of the iterated image is constructible for
the sorted distinct projected vertex heights. -/
theorem projectedConstructible :
    HasConstructibleCohomology k (sortedBreakpoints (vertexHeights (heights p u)))
      (projectedB k K p u).obj :=
  HasConstructibleCohomology.of_iso (Plus.ι.mapIso (projectedIso k K p u).symm)
    (hasConstructibleCohomology_boundedDirectImageRealizationHeight k K (heights p u))

end TDA.Sheaf.BandConvolution
