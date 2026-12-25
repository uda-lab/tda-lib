import TDA.Sheaf.NormedBandConvolutionSpecialization
import TDA.Sheaf.BandAdditionComparison

/-!
# Composition of closed-ball convolutions

Two successive increments determine a chain on the product of two closed balls and the input
space. Proper base change identifies the composite correspondence with this chain. Restriction
along addition of increments is invertible for nonnegative radii by the compact-convex lens
calculation in band coordinates. Together these give the closed-ball convolution product.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Topology Metric

namespace TDA.Sheaf.NormedBand.AdditionChain

section Geometry

variable (E : Type) [NormedAddCommGroup E]

/-- Two closed-ball increments and the initial point. -/
abbrev Space (a b : ℝ) : TopCat.{0} :=
  TopCat.of (closedBall (0 : E) a × closedBall (0 : E) b × E)

variable (a b : ℝ)

/-- The first arrow of the chain `(u,v,x) ↦ (u,x)`. -/
def first : Space E a b ⟶ additionCylinder E a :=
  TopCat.ofHom ⟨fun z : Space E a b => (z.1, z.2.2), by fun_prop⟩

/-- The second arrow of the chain `(u,v,x) ↦ (v,u+x)`. -/
def second : Space E a b ⟶ additionCylinder E b :=
  TopCat.ofHom ⟨fun z : Space E a b => (z.2.1, z.1.val + z.2.2), by fun_prop⟩

private def ballAdd : closedBall (0 : E) a × closedBall (0 : E) b →
    closedBall (0 : E) (a + b) :=
  fun z => ⟨z.1.val + z.2.val, by
    rw [mem_closedBall, dist_zero_right]
    apply (norm_add_le _ _).trans
    exact add_le_add (by simpa only [mem_closedBall, dist_zero_right] using z.1.property)
      (by simpa only [mem_closedBall, dist_zero_right] using z.2.property)⟩

/-- The sum arrow of the chain `(u,v,x) ↦ (u+v,x)`. -/
def total : Space E a b ⟶ additionCylinder E (a + b) :=
  TopCat.ofHom ⟨fun z => (ballAdd E a b (z.1, z.2.1), z.2.2), by
    unfold ballAdd
    fun_prop⟩

/-- The two arrows meet at `u+x`. -/
theorem first_output :
    first E a b ≫ cylinderOutput E a = second E a b ≫ cylinderInput E b := rfl

/-- The first input is the input of the sum arrow. -/
theorem total_input :
    total E a b ≫ cylinderInput E (a + b) = first E a b ≫ cylinderInput E a := rfl

/-- The final output is the output of the sum arrow. -/
theorem total_output :
    total E a b ≫ cylinderOutput E (a + b) = second E a b ≫ cylinderOutput E b := by
  apply TopCat.ext
  intro z
  change z.1.val + z.2.1.val + z.2.2 = z.2.1.val + (z.1.val + z.2.2)
  abel

/-- The chain is the pullback matching the first output to the second input. -/
theorem isPullback_first_second :
    IsPullback (first E a b) (second E a b) (cylinderOutput E a) (cylinderInput E b) := by
  refine IsPullback.of_isLimit
    (c := PullbackCone.mk (first E a b) (second E a b) (first_output E a b)) ?_
  apply PullbackCone.isLimitAux' _
  intro s
  let lift : s.pt ⟶ Space E a b :=
    TopCat.ofHom ⟨fun z => ((s.fst z).1, (s.snd z).1, (s.fst z).2), by fun_prop⟩
  have condition (z : s.pt) : (s.fst z).1.val + (s.fst z).2 = (s.snd z).2 :=
    DFunLike.congr_fun (congrArg TopCat.Hom.hom s.condition) z
  refine ⟨lift, ?_, ?_, ?_⟩
  · exact TopCat.ext fun _ => rfl
  · exact TopCat.ext fun z => Prod.ext rfl (condition z)
  · intro m h₁ h₂
    apply TopCat.ext
    intro z
    have hz₁ : first E a b (m z) = s.fst z :=
      DFunLike.congr_fun (congrArg TopCat.Hom.hom h₁) z
    have hz₂ : second E a b (m z) = s.snd z :=
      DFunLike.congr_fun (congrArg TopCat.Hom.hom h₂) z
    have hu : (m z).1 = (s.fst z).1 := congrArg (fun z : additionCylinder E a => z.1) hz₁
    have hv := congrArg (fun z : additionCylinder E b => z.1) hz₂
    change (m z).2.1 = (s.snd z).1 at hv
    have hx : (m z).2.2 = (s.fst z).2 := congrArg (fun z : additionCylinder E a => z.2) hz₁
    exact Prod.ext hu (Prod.ext hv hx)

/-- The shear of chains records the increments of the two band steps. -/
def shearChain : Z E a b ≃ₜ Space E a b where
  toFun z := ((shear E a ⟨(z.1.1, z.1.2.1), z.2.1⟩).1,
    (shear E b ⟨z.1.2, z.2.2⟩).1, z.1.1)
  invFun z := ⟨(z.2.2, z.1.val + z.2.2, z.2.1.val + (z.1.val + z.2.2)), by
    exact ⟨((shear E a).symm (z.1, z.2.2)).2,
      ((shear E b).symm (z.2.1, z.1.val + z.2.2)).2⟩⟩
  left_inv z := Subtype.ext (Prod.ext rfl (Prod.ext (sub_add_cancel _ _) (by
    change _ - _ + (_ - _ + _) = _
    rw [sub_add_cancel, sub_add_cancel])))
  right_inv z := Prod.ext (Subtype.ext (add_sub_cancel_right _ _))
    (Prod.ext (Subtype.ext (add_sub_cancel_right _ _)) rfl)
  continuous_toFun := by unfold shear; fun_prop
  continuous_invFun := by fun_prop

/-- The shear respects the first projection from the chain. -/
theorem shearChain_first :
    (TopCat.isoOfHomeo (shearChain E a b)).hom ≫ first E a b =
      pr₁₂ E a b ≫ (TopCat.isoOfHomeo (shear E a)).hom := by
  exact TopCat.ext fun _ => rfl

/-- The shear respects the second projection from the chain. -/
theorem shearChain_second :
    (TopCat.isoOfHomeo (shearChain E a b)).hom ≫ second E a b =
      pr₂₃ E a b ≫ (TopCat.isoOfHomeo (shear E b)).hom := by
  apply TopCat.ext
  intro z
  exact Prod.ext rfl (by change z.1.2.1 - z.1.1 + z.1.1 = z.1.2.1; abel)

/-- Adding the increments corresponds to forgetting the middle point of the band chain. -/
theorem shearChain_total :
    (TopCat.isoOfHomeo (shearChain E a b)).hom ≫ total E a b =
      pr₁₃ E a b ≫ (TopCat.isoOfHomeo (shear E (a + b))).hom := by
  apply TopCat.ext
  intro z
  refine Prod.ext (Subtype.ext ?_) rfl
  change (z.1.2.1 - z.1.1) + (z.1.2.2 - z.1.2.1) = z.1.2.2 - z.1.1
  abel

end Geometry

variable (k : Type) [Field k] (E : Type) [NormedAddCommGroup E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder E a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Space E a b))]

set_option quotPrecheck false in
local notation "D₊" => DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))

set_option quotPrecheck false in
local notation "C[" p ", " q "]" => pullbackPlus k p ⋙ pushforwardPlus k q

/-- The ordinary derived correspondence on the addition chain. -/
abbrev chainPlus (a b : ℝ) : D₊ ⥤ D₊ :=
  pullbackPlus k (first E a b ≫ cylinderInput E a) ⋙
    pushforwardPlus k (second E a b ≫ cylinderOutput E b)

/-- Restriction from the sum-radius cylinder via the sum of increments. -/
def totalRestr (a b : ℝ) : cylinderPlus k E (a + b) ⟶ chainPlus k E a b :=
  corrRestr k (total E a b) (cylinderInput E (a + b)) (cylinderOutput E (a + b)) ≫
    corrCast k (total_input E a b) (total_output E a b)

/-- The canonical base-change map from the twofold correspondence to the chain. -/
abbrev toChain (a b : ℝ) :
    cylinderPlus k E a ⋙ cylinderPlus k E b ⟶ chainPlus k E a b :=
  corrCompToChain k (cylinderInput E a) (cylinderOutput E a)
    (cylinderInput E b) (cylinderOutput E b) (first E a b) (second E a b) (first_output E a b)

/-- Proper base change makes the comparison with the chain an isomorphism. -/
theorem isIso_toChain [ProperSpace E] (a b : ℝ) : IsIso (toChain k E a b) := by
  have : IsIso (baseChange k (first_output E a b)) :=
    isIso_baseChange_of_isProperMap k (isProperMap_cylinderOutput E a)
      (isPullback_first_second E a b)
  exact isIso_corrCompToChain k (cylinderInput E a) (cylinderOutput E a)
    (cylinderInput E b) (cylinderOutput E b) (first E a b) (second E a b) (first_output E a b)

variable [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z E a b))]

private theorem chainShearInput (a b : ℝ) :
    (TopCat.isoOfHomeo (shearChain E a b)).hom ≫ first E a b ≫ cylinderInput E a =
      pr₁₂ E a b ≫ p E a := by
  rw [← Category.assoc, shearChain_first, Category.assoc, shear_input]

private theorem chainShearOutput (a b : ℝ) :
    (TopCat.isoOfHomeo (shearChain E a b)).hom ≫ second E a b ≫ cylinderOutput E b =
      pr₂₃ E a b ≫ q E b := by
  rw [← Category.assoc, shearChain_second, Category.assoc, shear_output]

private abbrev chainShearRestriction (a b : ℝ) :=
  corrRestrAlong k (TopCat.isoOfHomeo (shearChain E a b)).hom
    (first E a b ≫ cylinderInput E a) (second E a b ≫ cylinderOutput E b)
    (chainShearInput E a b) (chainShearOutput E a b)

/-- The shear of the chain induces the corresponding restriction isomorphism. -/
def shearChainPlus (a b : ℝ) :
    chainPlus k E a b ≅ C[(pr₁₂ E a b ≫ p E a), (pr₂₃ E a b ≫ q E b)] :=
  asIso (chainShearRestriction k E a b)

/-- Forgetting the middle point corresponds under shear to adding the two increments. -/
theorem shear_totalRestr (a b : ℝ) :
    (cylinderIsoBand k E (a + b)).hom ≫ TCompRestr k E a b =
      totalRestr k E a b ≫ (shearChainPlus k E a b).hom := by
  have h := BandConvolution.corrRestrAlong_comp_eq k (pr₁₃ E a b)
    (TopCat.isoOfHomeo (shear E (a + b))).hom
    (TopCat.isoOfHomeo (shearChain E a b)).hom (total E a b) (shearChain_total E a b).symm
    (cylinderInput E (a + b)) (cylinderOutput E (a + b)) (p E (a + b)) (q E (a + b))
    (first E a b ≫ cylinderInput E a) (second E a b ≫ cylinderOutput E b)
    (pr₁₂ E a b ≫ p E a) (pr₂₃ E a b ≫ q E b)
    (shear_input E _) (shear_output E _) (total_input E a b) (total_output E a b)
    (pr₁₃_p E a b) (pr₁₃_q E a b) (chainShearInput E a b) (chainShearOutput E a b)
  have hr : corrRestrAlong k (pr₁₃ E a b) (p E (a + b)) (q E (a + b))
      (pr₁₃_p E a b) (pr₁₃_q E a b) = TCompRestr k E a b := Category.comp_id _
  exact (congrArg ((cylinderIsoBand k E (a + b)).hom ≫ ·) hr).symm.trans h

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))]

/-- The sum-radius restriction is invertible by the compact-convex fibre unit for the
middle-point projection of the band chain. -/
theorem isIso_totalRestr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsIso (totalRestr k E a b) := by
  have := isIso_TCompRestr k E ha hb
  exact IsIso.of_isIso_fac_right (shear_totalRestr k E a b).symm

/-- The product of ordinary addition correspondences, by base change and the
inverse of the restriction from the sum radius. -/
def cylinderCompPlus {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cylinderPlus k E a ⋙ cylinderPlus k E b ≅
      cylinderPlus k E (a + b) :=
  haveI := isIso_toChain k E a b
  haveI := isIso_totalRestr k E ha hb
  asIso (toChain k E a b) ≪≫ (asIso (totalRestr k E a b)).symm

/-- Composing the product with sum-radius restriction gives the base-change map. -/
theorem cylinderCompPlus_hom_totalRestr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (cylinderCompPlus k E ha hb).hom ≫ totalRestr k E a b = toChain k E a b := by
  simp [cylinderCompPlus]

set_option quotPrecheck false in
local notation "j(" a ")" => (TopCat.isoOfHomeo (shear E a)).hom
set_option quotPrecheck false in
local notation "d(" a "," b ")" => (TopCat.isoOfHomeo (shearChain E a b)).hom
local notation "u(" a ")" => cylinderInput E a
local notation "v(" a ")" => cylinderOutput E a

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem restrictedSquare (a b : ℝ) :
    pr₁₂ E a b ≫ j(a) ≫ v(a) = pr₂₃ E a b ≫ j(b) ≫ u(b) := calc
  _ = d(a,b) ≫ first E a b ≫ v(a) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ v(a)) (shearChain_first E a b).symm).trans (Category.assoc _ _ _))
  _ = d(a,b) ≫ second E a b ≫ u(b) := congrArg (d(a,b) ≫ ·) (first_output E a b)
  _ = _ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ u(b)) (shearChain_second E a b)).trans (Category.assoc _ _ _))

private abbrev cylinderToBand (a : ℝ) :=
  corrRestrAlong k j(a) u(a) v(a)
    (shear_input E a) (shear_output E a)

omit [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Space E a b))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z E a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))] in
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem cylinderToBand_eq (a : ℝ) :
    (cylinderIsoBand k E a).hom = cylinderToBand k E a :=
  rfl

private abbrev bandToChain (a b : ℝ) :=
  corrCompToChain k (p E a) (q E a) (p E b) (q E b) (pr₁₂ E a b) (pr₂₃ E a b) (pr₁₂_q E a b)

omit [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder E a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Space E a b))] in
private theorem bandProductToChain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (TComp k E ha hb).hom ≫ TCompRestr k E a b = bandToChain k E a b :=
  NatTrans.ext (funext fun M =>
    (TComp_hom_app_TCompRestr k E ha hb M).trans
      (corrCompToChain_app_whisker k (p E a) (q E a) (p E b) (q E b)
        (pr₁₂ E a b) (pr₂₃ E a b) (pr₁₂_q E a b) M).symm)

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))] in
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem shearToChainGeneric (a b : ℝ) :
    (cylinderToBand k E a ◫ cylinderToBand k E b) ≫ bandToChain k E a b =
      toChain k E a b ≫ (shearChainPlus k E a b).hom :=
  corrCompToChain_naturality (A := additionCylinder E a) (A' := D E a)
    (B := additionCylinder E b) (B' := D E b) (H := Space E a b) (H' := Z E a b)
    (X := space E) (Y := space E) (Z := space E) k
    u(a) v(a) u(b) v(b) (p E a) (q E a) (p E b) (q E b)
    (first E a b) (second E a b) (pr₁₂ E a b) (pr₂₃ E a b) j(a) j(b) d(a,b)
    (shearChain_first E a b).symm (shearChain_second E a b).symm
    (shear_input E a) (shear_output E a)
    (shear_input E b) (shear_output E b)
    (chainShearInput E a b) (chainShearOutput E a b) (first_output E a b)
    (restrictedSquare E a b) (pr₁₂_q E a b)

/-- Restricting after the band product gives the same central map as shearing the chain. -/
theorem shear_toChain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((cylinderIsoBand k E a).hom ◫ (cylinderIsoBand k E b).hom) ≫
      (TComp k E ha hb).hom ≫ TCompRestr k E a b =
        toChain k E a b ≫ (shearChainPlus k E a b).hom :=
  (congrArg₂ (· ≫ ·)
    (congrArg₂ (· ◫ ·) (cylinderToBand_eq k E a) (cylinderToBand_eq k E b))
    (bandProductToChain k E ha hb)).trans (shearToChainGeneric k E a b)

/-- The independent product on addition cylinders agrees under the shear
with the product of band correspondences. -/
theorem shear_cylinderCompPlus {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((cylinderIsoBand k E a).hom ◫ (cylinderIsoBand k E b).hom) ≫
      (TComp k E ha hb).hom =
      (cylinderCompPlus k E ha hb).hom ≫ (cylinderIsoBand k E (a + b)).hom := by
  have := isIso_TCompRestr k E ha hb
  apply (cancel_mono (TCompRestr k E a b)).mp
  rw [Category.assoc, shear_toChain k E ha hb, Category.assoc, shear_totalRestr k E a b,
    reassoc_of% cylinderCompPlus_hom_totalRestr k E ha hb]

end TDA.Sheaf.NormedBand.AdditionChain

namespace TDA.Sheaf.NormedBand

variable (k : Type) [Field k] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (space E))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (E × E)))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (additionCylinder E a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space E a b))]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (D E a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (Z E a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))]

/-- Convolution composition by base change on the cylinder chain and addition of increments. -/
def convolutionCompPlus {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    convolutionPlus k E a ⋙ convolutionPlus k E b ≅ convolutionPlus k E (a + b) :=
  NatIso.hcomp (convolutionIsoCylinder k E a) (convolutionIsoCylinder k E b) ≪≫
    AdditionChain.cylinderCompPlus k E ha hb ≪≫ (convolutionIsoCylinder k E (a + b)).symm

/-- The comparison identifies the product of bands with the closed-ball convolution product. -/
theorem bandIsoConvolutionPlus_comp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (TComp k E ha hb).hom ≫ (bandIsoConvolutionPlus k E (a + b)).hom =
      ((bandIsoConvolutionPlus k E a).hom ◫ (bandIsoConvolutionPlus k E b).hom) ≫
        (convolutionCompPlus k E ha hb).hom :=
  BandConvolution.compareConvolutionProducts (cylinderIsoBand k E a) (cylinderIsoBand k E b)
    (cylinderIsoBand k E (a + b)) (convolutionIsoCylinder k E a) (convolutionIsoCylinder k E b)
    (convolutionIsoCylinder k E (a + b)) (AdditionChain.cylinderCompPlus k E ha hb)
    (TComp k E ha hb) (AdditionChain.shear_cylinderCompPlus k E ha hb)

section RealLine

private theorem compareProductPresentations {C : Type*} [Category* C]
    {F G H F₁ G₁ H₁ F₂ G₂ H₂ : C ⥤ C} (f : F ≅ F₁) (g : G ≅ G₁) (h : H ≅ H₁)
    (u : F₁ ≅ F₂) (v : G₁ ≅ G₂) (w : H₁ ≅ H₂)
    (t : F ⋙ G ⟶ H) (m : F₁ ⋙ G₁ ⟶ H₁) (p : F₂ ⋙ G₂ ⟶ H₂)
    (hm : t ≫ h.hom = (f.hom ◫ g.hom) ≫ m)
    (hp : t ≫ (h ≪≫ w).hom = ((f ≪≫ u).hom ◫ (g ≪≫ v).hom) ≫ p) :
    m ≫ w.hom = (u.hom ◫ v.hom) ≫ p := by
  apply (cancel_epi (NatIso.hcomp f g).hom).mp
  change (f.hom ◫ g.hom) ≫ m ≫ w.hom = (f.hom ◫ g.hom) ≫ (u.hom ◫ v.hom) ≫ p
  rw [← Category.assoc, ← hm, Category.assoc, ← Category.assoc (f.hom ◫ g.hom),
    ← NatTrans.exchange]
  exact hp

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))]
  [∀ A : Set ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (closedCylinder (X := realLine) A
    realLine))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space ℝ a b))]
  [∀ a b : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (BandConvolution.AdditionChain.Space a b))]
  [∀ A : Set (ℝ × ℝ), HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]
  [∀ A : Set (ℝ × ℝ × ℝ), HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]

/-- The real-line specialization of the sum-radius product commutes with the canonical
identifications of closed-ball and interval kernel functors. -/
theorem convolutionCompPlus_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (convolutionCompPlus k ℝ ha hb).hom ≫ eqToHom (convolutionPlus_real k (a + b)) =
      (eqToHom (convolutionPlus_real k a) ◫ eqToHom (convolutionPlus_real k b)) ≫
        (BandConvolution.convolutionCompPlus k ha hb).hom := by
  apply compareProductPresentations (bandIsoConvolutionPlus k ℝ a) (bandIsoConvolutionPlus k ℝ b)
    (bandIsoConvolutionPlus k ℝ (a + b)) (eqToIso (convolutionPlus_real k a))
    (eqToIso (convolutionPlus_real k b)) (eqToIso (convolutionPlus_real k (a + b)))
    (TComp k ℝ ha hb).hom _ _ (bandIsoConvolutionPlus_comp k ℝ ha hb)
  rw [bandIsoConvolutionPlus_real, bandIsoConvolutionPlus_real, bandIsoConvolutionPlus_real]
  exact BandConvolution.bandIsoConvolutionPlus_comp k ha hb

end RealLine

end TDA.Sheaf.NormedBand
