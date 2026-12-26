import TDA.Sheaf.BandConvolutionComparison
import TDA.Sheaf.BandAmplitude

/-!
# Closed-interval convolution on the bounded derived category

The comparison with bands gives the cohomological amplitude of convolution.
The bounded functors and their radius maps and unit are restrictions of the
bounded-below constructions.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace TDA.Sheaf.BandConvolution

section RestrictSquares

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

local notation "DPlus" => DerivedCategory.Plus C

private theorem restrictRadiusSquare {F F' G G' : DPlus ⥤ DPlus}
    (hF : PreservesBounded F) (hF' : PreservesBounded F')
    (hG : PreservesBounded G) (hG' : PreservesBounded G')
    (r : F ⟶ F') (s : G ⟶ G') (e : F ≅ G) (e' : F' ≅ G')
    (h : r ≫ e'.hom = e.hom ≫ s) :
    restrictBoundedMap (hΦ := hF) (hΨ := hF') r ≫
        (restrictBoundedIso (hΦ := hF') (hΨ := hG') e').hom =
      (restrictBoundedIso (hΦ := hF) (hΨ := hG) e).hom ≫
        restrictBoundedMap (hΦ := hG) (hΨ := hG') s :=
  congrArg (restrictBoundedMap (hΦ := hF) (hΨ := hG')) h

private theorem restrictUnitSquare {F G : DPlus ⥤ DPlus}
    (hF : PreservesBounded F) (hG : PreservesBounded G)
    (e : F ≅ G) (u : G ≅ 𝟭 DPlus) (v : F ≅ 𝟭 DPlus) (h : e.hom ≫ u.hom = v.hom) :
    (restrictBoundedIso (hΦ := hF) (hΨ := hG) e).hom ≫
        (restrictBoundedIso (hΦ := hG) (hΨ := PreservesBounded.id) u ≪≫
          restrictBoundedId C PreservesBounded.id).hom =
      (restrictBoundedIso (hΦ := hF) (hΨ := PreservesBounded.id) v ≪≫
        restrictBoundedId C PreservesBounded.id).hom := by
  let l := (restrictBoundedId C PreservesBounded.id).hom
  let e' := restrictBoundedMap (hΦ := hF) (hΨ := hG) e.hom
  let u' := restrictBoundedMap (hΦ := hG) (hΨ := PreservesBounded.id) u.hom
  exact (Category.assoc e' u' l).symm.trans
    (congrArg (· ≫ l) (congrArg (restrictBoundedMap (hΦ := hF) (hΨ := PreservesBounded.id)) h))

end RestrictSquares

variable (k : Type) [Field k]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder a))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D a))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))]

set_option quotPrecheck false in
local notation "Sh" => TopologicalSheaf (ModuleCat.{0} k) realLine

local notation "Dℝ" => DerivedCategory.Plus Sh
local notation "Dᵇℝ" => DerivedCategory.Bounded Sh

/-- The upper cohomological degree of closed-interval convolution increases by at most one. -/
theorem isLE_convolutionPlus_obj (a : ℝ) (K : Dℝ) (n : ℤ) [K.IsLE n] :
    ((convolutionPlus k a).obj K).IsLE (n + 1) := by
  let _ := isLE_T_obj k a K n
  exact DerivedCategory.Plus.TStructure.t.isLE_of_iso ((bandIsoConvolutionPlus k a).app K) (n + 1)

/-- Convolving an input in degrees `[m,n]` gives an object in degrees `[m,n+1]`. -/
theorem isGE_isLE_convolutionPlus_obj (a : ℝ) (K : Dℝ) (m n : ℤ) [K.IsGE m] [K.IsLE n] :
    ((convolutionPlus k a).obj K).IsGE m ∧ ((convolutionPlus k a).obj K).IsLE (n + 1) := by
  obtain ⟨hm, hn⟩ := isGE_isLE_T_obj k a K m n
  let _ := hm
  let _ := hn
  exact ⟨DerivedCategory.Plus.TStructure.t.isGE_of_iso ((bandIsoConvolutionPlus k a).app K) m,
    DerivedCategory.Plus.TStructure.t.isLE_of_iso ((bandIsoConvolutionPlus k a).app K) (n + 1)⟩

/-- Closed-interval convolution preserves bounded objects. -/
theorem preservesBounded_convolutionPlus (a : ℝ) : PreservesBounded (convolutionPlus k a) :=
  fun K n h => by
    let _ := h
    exact ⟨n + 1, isLE_convolutionPlus_obj k a K n⟩

/-- Closed-interval convolution restricted to the bounded derived category. -/
abbrev convolutionBounded (a : ℝ) : Dᵇℝ ⥤ Dᵇℝ :=
  restrictBounded (convolutionPlus k a) (preservesBounded_convolutionPlus k a)

/-- Bounded convolution followed by the inclusion agrees with bounded-below convolution. -/
theorem convolutionBounded_comp_boundedToPlus (a : ℝ) :
    convolutionBounded k a ⋙ boundedToPlus Sh = boundedToPlus Sh ⋙ convolutionPlus k a :=
  rfl

/-- Scalar kernel restriction on the bounded derived category. -/
def convolutionRestrBounded {a b : ℝ} (h : a ≤ b) :
    convolutionBounded k b ⟶ convolutionBounded k a :=
  restrictBoundedMap (convolutionRestr k h)

/-- The unit of bounded closed-interval convolution at zero. -/
def convolutionZeroIsoBounded : convolutionBounded k 0 ≅ 𝟭 _ :=
  restrictBoundedIso (hΨ := PreservesBounded.id) (convolutionZeroIso k) ≪≫
    restrictBoundedId _ PreservesBounded.id

/-- The natural comparison of the two real-line convolutions on bounded complexes. -/
def bandIsoConvolutionBounded (a : ℝ) : TB k a ≅ convolutionBounded k a :=
  restrictBoundedIso (bandIsoConvolutionPlus k a)

/-- The bounded comparison respects the scalar kernel restriction maps. -/
theorem bandIsoConvolutionBounded_restr {a b : ℝ} (h : a ≤ b) :
    restrB k h ≫ (bandIsoConvolutionBounded k a).hom =
      (bandIsoConvolutionBounded k b).hom ≫ convolutionRestrBounded k h :=
  restrictRadiusSquare (preservesBounded_T k b) (preservesBounded_T k a)
    (preservesBounded_convolutionPlus k b) (preservesBounded_convolutionPlus k a)
    (restr k h) (convolutionRestr k h) (bandIsoConvolutionPlus k b) (bandIsoConvolutionPlus k a)
    (bandIsoConvolutionPlus_restr k h)

/-- The bounded comparison preserves the unit at radius zero. -/
theorem bandIsoConvolutionBounded_unit :
    (bandIsoConvolutionBounded k 0).hom ≫ (convolutionZeroIsoBounded k).hom = (T0IsoB k).hom :=
  restrictUnitSquare (preservesBounded_T k 0) (preservesBounded_convolutionPlus k 0)
    (bandIsoConvolutionPlus k 0) (convolutionZeroIso k) (T0Iso k)
    (bandIsoConvolutionPlus_unit k)

end TDA.Sheaf.BandConvolution
