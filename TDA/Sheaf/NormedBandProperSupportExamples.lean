import Init.Data.Nat.Basic
import Init.Data.Zero
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Basic.Real.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import TDA.Sheaf.BandDirectImageApplications
import TDA.Sheaf.ClosedEmbedding
import TDA.Sheaf.NormedBand
import TDA.Sheaf.NormedBandComposition
import TDA.Sheaf.NormedBandProperSupport
import TDA.Sheaf.NormedBandWitness
import TDA.Sheaf.PointSheaf
import TDA.Sheaf.RealLine

/-! The proper-support round trips and a radius-one example supported at the origin. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits DerivedCategory Topology TDA.Sheaf TDA.Sheaf.NormedBand

namespace TDA.Sheaf.NormedBandProperSupportExamples

attribute [local instance] HasDerivedCategory.standard

section Equations

variable (k : Type) [Ring k] {S X : TopCat.{0}} {r : ℝ} (hr : 0 ≤ r)
  (i : S ⟶ X) (hi : IsClosedEmbedding i) (f g : X ⟶ space ℝ)
  (hf : IsProperMap (i ≫ f)) (hfg : ∀ s : S, ‖f (i s) - g (i s)‖ ≤ r)
  (F : Plus (X.Sheaf (ModuleCat.{0} k)))
  (hF : ∀ (n : ℤ) (x : X), x ∉ Set.range i →
    IsZero (((Plus.homologyFunctor _ n).obj F).presheaf.stalk x))

local notation "w" => properSupportDirectImageWitness k ℝ hr i hi f g hf hfg F hF

example : (TComp k ℝ hr hr).inv.app ((pushforwardWithProperSupportPlus k f).obj F) ≫
      (T k ℝ r).map (w).hom ≫ (w).inv =
    (aug k ℝ (add_nonneg hr hr)).app ((pushforwardWithProperSupportPlus k f).obj F) :=
  (w).hom_inv

example : (TComp k ℝ hr hr).inv.app ((pushforwardWithProperSupportPlus k g).obj F) ≫
      (T k ℝ r).map (w).inv ≫ (w).hom =
    (aug k ℝ (add_nonneg hr hr)).app ((pushforwardWithProperSupportPlus k g).obj F) :=
  (w).inv_hom

end Equations

private abbrev origin : pt ⟶ space ℝ := ptOf (0 : ℝ)
private abbrev zeroMap : space ℝ ⟶ space ℝ := toPt _ ≫ origin
private abbrev shift : space ℝ ⟶ space ℝ := TopCat.ofHom ⟨fun x => x + 1, by fun_prop⟩

/-- The constant zero map and translation by one have unbounded displacement on the line.
At the origin their distance is one. -/
example (M : Plus (pt.Sheaf (ModuleCat.{0} ℚ))) :
    let F := (pushforwardPlus ℚ origin).obj M
    Witness ℚ ℝ zero_le_one ((pushforwardWithProperSupportPlus ℚ zeroMap).obj F)
      ((pushforwardWithProperSupportPlus ℚ shift).obj F) := by
  have hi : IsClosedEmbedding origin := .of_continuous_injective_isClosedMap
    origin.hom.continuous (fun _ _ _ => Subsingleton.elim _ _) isClosedMap_const
  apply properSupportDirectImageWitness ℚ ℝ zero_le_one origin hi zeroMap shift
    ((origin ≫ zeroMap).hom.continuous.isProperMap)
    (fun _ => by change ‖(0 : ℝ) - (0 + 1)‖ ≤ 1; norm_num)
  intro n x hx
  exact isZero_stalk_homology_pushforwardPlus_of_notMem_range ℚ origin hi M n hx

private abbrev interval := Set.Icc (0 : ℝ) 1
private abbrev incl : TopCat.of interval ⟶ realLine :=
  subspaceInclusion (X := realLine) interval

private def dilate : realLine ⟶ realLine := TopCat.ofHom ⟨fun x => 2 * x, by fun_prop⟩

/-- The identity and doubling have a radius-one proper-support witness for the direct image
of the rational constant sheaf on `[0,1]`. -/
example :
    let F := (pushforwardPlus ℚ incl).obj (BandConvolution.constantCoefficients ℚ _)
    Witness ℚ ℝ zero_le_one ((pushforwardWithProperSupportPlus ℚ (𝟙 realLine)).obj F)
      ((pushforwardWithProperSupportPlus ℚ dilate).obj F) := by
  have hi : IsClosedEmbedding incl := isClosed_Icc.isClosedEmbedding_subtypeVal
  have hdist (x : interval) : ‖incl x - dilate (incl x)‖ ≤ 1 := by
    change ‖(x : ℝ) - 2 * x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [x.property.2], by linarith [x.property.1]⟩
  refine properSupportDirectImageWitness ℚ ℝ zero_le_one incl hi (𝟙 realLine) dilate
    (by simpa only [Category.comp_id] using hi.isProperMap) hdist _ ?_
  intro n x hx
  exact isZero_stalk_homology_pushforwardPlus_of_notMem_range ℚ incl hi _ n hx

end TDA.Sheaf.NormedBandProperSupportExamples
