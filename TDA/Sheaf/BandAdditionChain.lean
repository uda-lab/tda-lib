import TDA.Sheaf.BandComposition
import TDA.Sheaf.BandConvolutionComparison
import TDA.Sheaf.ProperBaseChange

/-!
# The chain correspondence in addition coordinates

The chain of two closed interval cylinders is the pullback over the intermediate
real coordinate. Addition of the increments maps this chain to the sum-radius
cylinder, with nonempty closed interval fibres for nonnegative radii.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Topology

namespace TDA.Sheaf.BandConvolution.AdditionChain

/-- Two increments and the initial point. -/
abbrev Space (a b : ℝ) : TopCat.{0} := TopCat.of (Set.Icc (-a) a × Set.Icc (-b) b × ℝ)

variable (a b : ℝ)

/-- The first arrow of the chain `(u,v,x) ↦ (u,x)`. -/
def first : Space a b ⟶ additionCylinder a :=
  TopCat.ofHom ⟨fun z : Space a b => (z.1, z.2.2), by fun_prop⟩

/-- The second arrow of the chain `(u,v,x) ↦ (v,u+x)`. -/
def second : Space a b ⟶ additionCylinder b :=
  TopCat.ofHom ⟨fun z : Space a b => (z.2.1, z.1.val + z.2.2), by fun_prop⟩

private def intervalAdd : Set.Icc (-a) a × Set.Icc (-b) b → Set.Icc (-(a + b)) (a + b) :=
  fun z => ⟨z.1.val + z.2.val, by
    exact ⟨by linarith [z.1.property.1, z.2.property.1],
      add_le_add z.1.property.2 z.2.property.2⟩⟩

/-- The sum arrow of the chain `(u,v,x) ↦ (u+v,x)`. -/
def total : Space a b ⟶ additionCylinder (a + b) :=
  TopCat.ofHom ⟨fun z => (intervalAdd a b (z.1, z.2.1), z.2.2), by
    unfold intervalAdd
    fun_prop⟩

/-- The two arrows meet at `u+x`. -/
theorem first_output :
    first a b ≫ additionCylinderOutput a = second a b ≫ additionCylinderInput b := rfl

/-- The first input is the input of the sum arrow. -/
theorem total_input :
    total a b ≫ additionCylinderInput (a + b) = first a b ≫ additionCylinderInput a := rfl

/-- The final output is the output of the sum arrow. -/
theorem total_output :
    total a b ≫ additionCylinderOutput (a + b) = second a b ≫ additionCylinderOutput b := by
  apply TopCat.ext
  intro z
  change z.1.val + z.2.1.val + z.2.2 = z.2.1.val + (z.1.val + z.2.2)
  ring

/-- The chain is the pullback matching the first output to the second input. -/
theorem isPullback_first_second :
    IsPullback (first a b) (second a b) (additionCylinderOutput a) (additionCylinderInput b) := by
  refine IsPullback.of_isLimit
    (c := PullbackCone.mk (first a b) (second a b) (first_output a b)) ?_
  apply PullbackCone.isLimitAux' _
  intro s
  let lift : s.pt ⟶ Space a b :=
    TopCat.ofHom ⟨fun z => ((s.fst z).1, (s.snd z).1, (s.fst z).2), by fun_prop⟩
  have condition (z : s.pt) : (s.fst z).1.val + (s.fst z).2 = (s.snd z).2 :=
    DFunLike.congr_fun (congrArg TopCat.Hom.hom s.condition) z
  refine ⟨lift, ?_, ?_, ?_⟩
  · exact TopCat.ext fun _ => rfl
  · exact TopCat.ext fun z => Prod.ext rfl (condition z)
  · intro m h₁ h₂
    apply TopCat.ext
    intro z
    have hz₁ : first a b (m z) = s.fst z :=
      DFunLike.congr_fun (congrArg TopCat.Hom.hom h₁) z
    have hz₂ : second a b (m z) = s.snd z :=
      DFunLike.congr_fun (congrArg TopCat.Hom.hom h₂) z
    have hu : (m z).1 = (s.fst z).1 := congrArg (fun z : additionCylinder a => z.1) hz₁
    have hv := congrArg (fun z : additionCylinder b => z.1) hz₂
    change (m z).2.1 = (s.snd z).1 at hv
    have hx : (m z).2.2 = (s.fst z).2 := congrArg (fun z : additionCylinder a => z.2) hz₁
    exact Prod.ext hu (Prod.ext hv hx)

/-- The map adding two increments is proper because their product is compact. -/
theorem isProperMap_total : IsProperMap (total a b) := by
  have h : IsProperMap (intervalAdd a b) := (show Continuous (intervalAdd a b) by
    unfold intervalAdd
    fun_prop).isProperMap
  exact (h.prodMap isProperMap_id).comp
    (Homeomorph.prodAssoc (Set.Icc (-a) a) (Set.Icc (-b) b) ℝ).symm.isProperMap

/-- The first increment is a fibre coordinate for addition of the increments. -/
def fibreCoordinate : FibreCoordinate (total a b) where
  t := ⟨fun z : Space a b => z.1.val, by fun_prop⟩
  isInducing := by
    let unpack (z : additionCylinder (a + b) × ℝ) : ℝ × ℝ × ℝ :=
      (z.2, z.1.1.val - z.2, z.1.2)
    apply IsInducing.of_comp (g := unpack)
    · change Continuous (fun z : Space a b => (total a b z, z.1.val))
      fun_prop
    · unfold unpack
      fun_prop
    · have h : unpack ∘ (fun z : Space a b => (total a b z, z.1.val)) =
          Prod.map Subtype.val (Prod.map Subtype.val id) := by
        funext z
        exact Prod.ext rfl (Prod.ext (add_sub_cancel_left _ _) rfl)
      change IsInducing (unpack ∘ (fun z : Space a b => (total a b z, z.1.val)))
      rw [h]
      exact IsInducing.subtypeVal.prodMap (IsInducing.subtypeVal.prodMap IsInducing.id)
  isClosedMap := (isProperMap_total a b).isClosedMap

/-- The fibre over `(w,x)` is parametrised by `u ↦ (u,w-u,x)`. -/
def fibreParam (y : additionCylinder (a + b)) :
    TopCat.of (Set.Icc (max (-a) (y.1.val - b)) (min a (y.1.val + b))) ⟶ Space a b :=
  TopCat.ofHom ⟨fun u =>
    (⟨u.val, (le_max_left _ _).trans u.property.1, u.property.2.trans (min_le_left _ _)⟩,
      ⟨y.1.val - u.val, by
        constructor
        · have := u.property.2.trans (min_le_right _ _)
          linarith
        · have := (le_max_right _ _).trans u.property.1
          linarith⟩, y.2), by fun_prop⟩

/-- Every fibre of addition carries the interval determined by the two increment bounds. -/
def intervalFibration : IntervalFibration (total a b) where
  toFibreCoordinate := fibreCoordinate a b
  lo y := max (-a) (y.1.val - b)
  hi y := min a (y.1.val + b)
  e := fibreParam a b
  isFibreParam y :=
    { comp_eq := TopCat.ext fun u => Prod.ext (Subtype.ext (by
        change u.val + (y.1.val - u.val) = y.1.val
        ring)) rfl
      t_apply := fun _ => rfl
      mem_range := by
        intro z hz
        have hsum := congrArg (fun w : additionCylinder (a + b) => w.1.val) hz
        have hx := congrArg (fun w : additionCylinder (a + b) => w.2) hz
        change z.1.val + z.2.1.val = y.1.val at hsum
        have hu : z.1.val ∈ Set.Icc (max (-a) (y.1.val - b)) (min a (y.1.val + b)) :=
          ⟨max_le z.1.property.1 (by linarith [z.2.1.property.2]),
            le_min z.1.property.2 (by linarith [z.2.1.property.1])⟩
        refine ⟨⟨z.1.val, hu⟩, Prod.ext rfl (Prod.ext (Subtype.ext ?_) hx.symm)⟩
        change y.1.val - z.1.val = z.2.1.val
        linarith }

variable {a b}

/-- For nonnegative radii all fibres, including at the endpoints, are nonempty. -/
theorem fibre_nonempty (ha : 0 ≤ a) (hb : 0 ≤ b) (y : additionCylinder (a + b)) :
    (intervalFibration a b).lo y ≤ (intervalFibration a b).hi y := by
  change max (-a) (y.1.val - b) ≤ min a (y.1.val + b)
  exact max_le (le_min (by linarith) (by linarith [y.1.property.1]))
    (le_min (by linarith [y.1.property.2]) (by linarith))

variable (a b)

/-- The ordinary band-chain coordinates `(x,y,z)` correspond to `(y-x,z-y,x)`. -/
def shearChain : Z a b ≃ₜ Space a b where
  toFun z := (⟨z.1.2.1 - z.1.1, by
    have h := z.property.1
    rw [Real.dist_eq, abs_le] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩⟩,
    ⟨z.1.2.2 - z.1.2.1, by
      have h := z.property.2
      rw [Real.dist_eq, abs_le] at h
      exact ⟨by linarith [h.2], by linarith [h.1]⟩⟩, z.1.1)
  invFun z := ⟨(z.2.2, z.1.val + z.2.2, z.2.1.val + (z.1.val + z.2.2)), by
    constructor <;> rw [Real.dist_eq, abs_le]
    · exact ⟨by linarith [z.1.property.2], by linarith [z.1.property.1]⟩
    · exact ⟨by linarith [z.2.1.property.2], by linarith [z.2.1.property.1]⟩⟩
  left_inv z := Subtype.ext (Prod.ext rfl
    (Prod.ext (by change z.1.2.1 - z.1.1 + z.1.1 = z.1.2.1; ring)
      (by change z.1.2.2 - z.1.2.1 + (z.1.2.1 - z.1.1 + z.1.1) = z.1.2.2; ring)))
  right_inv z := Prod.ext (Subtype.ext (by change z.1.val + z.2.2 - z.2.2 = z.1.val; ring))
    (Prod.ext (Subtype.ext (by
      change z.2.1.val + (z.1.val + z.2.2) - (z.1.val + z.2.2) = z.2.1.val
      ring)) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The shear respects the first projection from the chain. -/
theorem shearChain_first :
    (TopCat.isoOfHomeo (shearChain a b)).hom ≫ first a b =
      pr₁₂ a b ≫ (bandToAdditionCylinder a).hom := by
  exact TopCat.ext fun _ => rfl

/-- The shear respects the second projection from the chain. -/
theorem shearChain_second :
    (TopCat.isoOfHomeo (shearChain a b)).hom ≫ second a b =
      pr₂₃ a b ≫ (bandToAdditionCylinder b).hom := by
  apply TopCat.ext
  intro z
  exact Prod.ext rfl (by change z.1.2.1 - z.1.1 + z.1.1 = z.1.2.1; ring)

/-- Adding the increments corresponds to forgetting the middle point of the band chain. -/
theorem shearChain_total :
    (TopCat.isoOfHomeo (shearChain a b)).hom ≫ total a b =
      pr₁₃ a b ≫ (bandToAdditionCylinder (a + b)).hom := by
  apply TopCat.ext
  intro z
  refine Prod.ext (Subtype.ext ?_) rfl
  change (z.1.2.1 - z.1.1) + (z.1.2.2 - z.1.2.1) = z.1.2.2 - z.1.1
  ring

end TDA.Sheaf.BandConvolution.AdditionChain
