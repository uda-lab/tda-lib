import TDA.Sheaf.NormedBandConvolutionProduct
import TDA.Sheaf.BandConvolutionWitness
import TDA.Sheaf.NormedBandProperSupport

/-!
# Stability witnesses for convolution with a closed ball

The comparison with the band transports both witness maps, with their two composite equations.
This gives convolution witnesses for ordinary direct images and for proper-support images on a
common closed cohomological support. On the real line the band witness equations agree with the
interval construction, so transport also identifies the two convolution witness types.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits DerivedCategory Topology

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

set_option quotPrecheck false in
local notation "D₊" => Plus (TopologicalSheaf (ModuleCat.{0} k) (space E))

/-- Two radius-`r` convolution arrows whose composites give the two sum-radius augmentations. -/
abbrev ConvolutionWitness {r : ℝ} (hr : 0 ≤ r) (F G : D₊) :=
  BandConvolution.ConvolutionWitnessData (convolutionCompPlus k E hr hr)
    (convolutionAug k E (add_nonneg hr hr)) F G

private def witnessView {r : ℝ} (hr : 0 ≤ r) (F G : D₊) :
    Witness k E hr F G ≃ BandConvolution.ConvolutionWitnessData (TComp k E hr hr)
      (aug k E (add_nonneg hr hr)) F G where
  toFun w := ⟨w.hom, w.inv, w.hom_inv, w.inv_hom⟩
  invFun w := ⟨w.hom, w.inv, w.hom_inv, w.inv_hom⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Conjugate the two maps by the band-to-convolution comparison at radius `r`. -/
def convolutionWitnessEquiv {r : ℝ} (hr : 0 ≤ r) (F G : D₊) :
    Witness k E hr F G ≃ ConvolutionWitness k E hr F G :=
  (witnessView k E hr F G).trans
    (BandConvolution.ConvolutionWitnessData.equivOfIso (bandIsoConvolutionPlus k E r)
      (bandIsoConvolutionPlus k E (r + r)) (TComp k E hr hr) (convolutionCompPlus k E hr hr)
      (aug k E (add_nonneg hr hr)) (convolutionAug k E (add_nonneg hr hr))
      (bandIsoConvolutionPlus_comp k E hr hr) (bandIsoConvolutionPlus_aug k E (add_nonneg hr hr))
      F G)

variable {X : TopCat.{0}} [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)]

/-- A uniform displacement bound gives a closed-ball convolution witness for ordinary images. -/
def convolutionDirectImageWitness {r : ℝ} (hr : 0 ≤ r) (f g : X ⟶ space E)
    (hfg : ∀ x, dist (f x) (g x) ≤ r) (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X)) :
    ConvolutionWitness k E hr ((pushforwardPlus k f).obj F) ((pushforwardPlus k g).obj F) :=
  convolutionWitnessEquiv k E hr _ _ (directImageWitness k E hr f g hfg F)

variable {S : TopCat.{0}} [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) S)]

/-- A displacement bound on closed cohomological support, proper over the target by `f`, gives a
closed-ball convolution witness for the two derived proper-support images. -/
def convolutionProperSupportDirectImageWitness {r : ℝ} (hr : 0 ≤ r) (i : S ⟶ X)
    (hi : IsClosedEmbedding i) (f g : X ⟶ space E) (hf : IsProperMap (i ≫ f))
    (hfg : ∀ s : S, ‖f (i s) - g (i s)‖ ≤ r) (F : Plus (TopologicalSheaf (ModuleCat.{0} k) X))
    (hF : ∀ (n : ℤ) (x : X), x ∉ Set.range i →
      IsZero (((Plus.homologyFunctor _ n).obj F).presheaf.stalk x)) :
    ConvolutionWitness k E hr ((pushforwardWithProperSupportPlus k f).obj F)
      ((pushforwardWithProperSupportPlus k g).obj F) :=
  convolutionWitnessEquiv k E hr _ _ (properSupportDirectImageWitness k E hr i hi f g hf hfg F hF)

end TDA.Sheaf.NormedBand

namespace TDA.Sheaf.NormedBand

variable (k : Type) [Field k] [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [∀ A : Set (ℝ × ℝ), HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]

private theorem bandAug_real {r : ℝ} (hr : 0 ≤ r) :
    aug k ℝ hr = BandConvolution.aug k hr := rfl

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (ℝ × ℝ)))]

variable [∀ A : Set ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (closedCylinder (X := realLine) A
    realLine))]

/-- On the real line, restriction to radius zero followed by the unit agrees for the
closed-ball and interval kernels. -/
theorem convolutionAug_real {a : ℝ} (ha : 0 ≤ a) :
    eqToHom (convolutionPlus_real k a) ≫ BandConvolution.convolutionAug k ha =
      convolutionAug k ℝ ha := by
  rw [convolutionAug, BandConvolution.convolutionAug, ← Category.assoc,
    ← convolutionRestr_real, Category.assoc, convolutionZeroIso_real]

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) pt)]
  [∀ l r : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc l r)))]
  [∀ A : Set (ℝ × ℝ × ℝ), HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of A))]

/-- The band data specialized to the real line have precisely the interval band equations. -/
def realBandWitnessEquiv {r : ℝ} (hr : 0 ≤ r) (F G : Plus (TopologicalSheaf (ModuleCat.{0} k) realLine)) :
    Witness k ℝ hr F G ≃ BandConvolution.Witness k hr F G :=
  let h := bandAug_real k (add_nonneg hr hr)
  { toFun := fun w => ⟨w.hom, w.inv, w.hom_inv.trans (NatTrans.congr_app h F),
      w.inv_hom.trans (NatTrans.congr_app h G)⟩
    invFun := fun w => ⟨w.hom, w.inv, w.hom_inv.trans (NatTrans.congr_app h.symm F),
      w.inv_hom.trans (NatTrans.congr_app h.symm G)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

variable [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (AdditionChain.Space ℝ a b))]
  [∀ a b : ℝ, HasDerivedCategory
    (TopologicalSheaf (ModuleCat.{0} k) (BandConvolution.AdditionChain.Space a b))]

/-- The ball and interval witness types on the line correspond through the common band.
The band equivalence preserves both arrows. -/
def realConvolutionWitnessEquiv {r : ℝ} (hr : 0 ≤ r)
    (F G : Plus (TopologicalSheaf (ModuleCat.{0} k) realLine)) :
    ConvolutionWitness k ℝ hr F G ≃ BandConvolution.ConvolutionWitness k hr F G :=
  (convolutionWitnessEquiv k ℝ hr F G).symm.trans
    ((realBandWitnessEquiv k hr F G).trans BandConvolution.convolutionWitnessEquiv)

/-- For a band witness on the line the two comparisons produce corresponding convolution data. -/
theorem realConvolutionWitnessEquiv_apply {r : ℝ} (hr : 0 ≤ r)
    (F G : Plus (TopologicalSheaf (ModuleCat.{0} k) realLine)) (w : Witness k ℝ hr F G) :
    realConvolutionWitnessEquiv k hr F G (convolutionWitnessEquiv k ℝ hr F G w) =
      BandConvolution.convolutionWitnessEquiv (realBandWitnessEquiv k hr F G w) :=
  congrArg (fun v => BandConvolution.convolutionWitnessEquiv (realBandWitnessEquiv k hr F G v))
    ((convolutionWitnessEquiv k ℝ hr F G).symm_apply_apply w)

private theorem transport_arrow {C : Type*} [Category* C] {T A B : C ⥤ C}
    (e : T ≅ A) (j : A ≅ B) (u : T ≅ B) (h : e ≪≫ j = u) {F G : C}
    (f : T.obj F ⟶ G) : j.inv.app F ≫ e.inv.app F ≫ f = u.inv.app F ≫ f := by
  subst u
  exact (Category.assoc _ _ _).symm

/-- On each of the two arrows, the real-line witness equivalence acts by the identification
of the closed-ball convolution functor with interval convolution. -/
theorem realConvolutionWitnessEquiv_maps {r : ℝ} (hr : 0 ≤ r)
    (F G : Plus (TopologicalSheaf (ModuleCat.{0} k) realLine)) (w : ConvolutionWitness k ℝ hr F G) :
    ((eqToIso (convolutionPlus_real k r)).inv.app F ≫ w.hom =
      (realConvolutionWitnessEquiv k hr F G w).hom) ∧
    ((eqToIso (convolutionPlus_real k r)).inv.app G ≫ w.inv =
      (realConvolutionWitnessEquiv k hr F G w).inv) := by
  obtain ⟨v, rfl⟩ := (convolutionWitnessEquiv k ℝ hr F G).surjective w
  rw [realConvolutionWitnessEquiv_apply]
  have h {M N : Plus (TopologicalSheaf (ModuleCat.{0} k) realLine)} (f : (T k ℝ r).obj M ⟶ N) :=
    transport_arrow (bandIsoConvolutionPlus k ℝ r) (eqToIso (convolutionPlus_real k r))
      (BandConvolution.bandIsoConvolutionPlus k r) (bandIsoConvolutionPlus_real k r) f
  exact ⟨h v.hom, h v.inv⟩

end TDA.Sheaf.NormedBand
