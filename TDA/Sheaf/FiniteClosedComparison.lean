import TDA.Sheaf.BandWindowSections
import TDA.Sheaf.FiniteClosedResolution
import TDA.Sheaf.HereditarySplitting
import TDA.Sheaf.SingularCochainDerivedSections

/-!
# Derived sections from a finite closed resolution

When the pushed restrictions to intersections are acyclic for sections over the
preimage of a window, ordinary sections of the resolution compute the cohomology
of the derived direct image on that window.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex DerivedCategory TopologicalSpace TDA.Simplicial

namespace TDA.Sheaf.FiniteClosedResolution

open BandConvolution (positiveAcyclic acyclicClass_positive)
open SingularCochains (modelHomologyIso modelHomologyIso_naturality)

variable {I : Type} [LinearOrder I] (J : Finset I)
  {X : TopCat.{0}} (A : I → Set X) {k : Type} [Ring k]
  (F : TopologicalSheaf (ModuleCat.{0} k) X) (hc : ∀ i ∈ J, IsClosed (A i))
  (f : X ⟶ realLine)

/-- Ordinary sections of the closed resolution over the preimage of a real open. -/
abbrev B (U : Opens realLine) : CochainComplex (ModuleCat.{0} k) ℕ :=
  ((openSections k ((Opens.map f).obj U)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (C J A F hc)

/-- Termwise restriction of the section complex to a smaller window. -/
def res {W U : Opens realLine} (i : W ≤ U) :
    B J A F hc f U ⟶ B J A F hc f W :=
  ((openSectionsRestr k ((Opens.map f).monotone i)).mapHomologicalComplex _).app
    (C J A F hc)

variable [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory.{1} (ModuleCat.{0} k)]

/-- On the preimage of the window each nonempty label set gives a piece whose
positive derived sections vanish. -/
abbrev adapted (U : Opens realLine) : Prop :=
  ∀ S : Finset I, S.Nonempty → S ⊆ J →
    positiveAcyclic (openSections k ((Opens.map f).obj U)) (piece A F S)

private def localizedAugmentation (cover : ∀ x : X, ∃ i ∈ J, x ∈ A i) :
    (Plus.singleFunctor _ 0).obj F ≅ Plus.Q.obj (R J A F hc) := by
  have : IsIso (Plus.Q.map (aPlus J A F hc)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (quasi_aPlus J A F hc cover)
  exact singleFunctorIsoQ 0 F ≪≫ asIso (Plus.Q.map (aPlus J A F hc))

private def sectionsUnit (U : Opens realLine) (hU : adapted J A F f U) :
    Plus.Q.obj ((openSections k ((Opens.map f).obj U)).mapCochainComplexPlus.obj
      (R J A F hc)) ≅
    (derivedSections k ((Opens.map f).obj U)).obj (Plus.Q.obj (R J A F hc)) := by
  let G := openSections k ((Opens.map f).obj U)
  have hP := acyclicClass_positive G
  have : IsIso (G.rightDerivedFunctorPlusUnit.app (R J A F hc)) := by
    apply isIso_rightDerivedFunctorPlusUnit_app_of_acyclicClass hP
    intro i
    cases i with
    | negSucc r =>
      exact hP.zero _ (CochainComplex.isZero_of_isStrictlyGE
        ((C J A F hc).extend ComplexShape.embeddingUpNat) 0 _ (by omega))
    | ofNat r =>
      intro n hn
      let T := Plus.singleFunctor _ 0 ⋙ G.rightDerivedFunctorPlus ⋙
        Plus.homologyFunctor (ModuleCat.{0} k) n
      let : HasFiniteBiproducts (TopologicalSheaf (ModuleCat.{0} k) X) := Abelian.hasFiniteBiproducts
      let := Fintype.ofFinite (Face (simplexOn J) r)
      have hz := isZero_biproduct_of_isZero (fun s => T.obj (family J A F r s))
        (fun s => hU s.1 s.2.1.1 s.2.1.2 n hn)
      exact hz.of_iso (T.mapIso ((C J A F hc).extendXIso ComplexShape.embeddingUpNat
        (i := r) (i' := Int.ofNat r) rfl) ≪≫ T.mapBiproduct (family J A F r))
  exact asIso (G.rightDerivedFunctorPlusUnit.app (R J A F hc))

/-- For a finite closed cover adapted to the window, cohomology of derived sections of
the derived direct image agrees with cohomology of the ordinary section complex. -/
def compare (cover : ∀ x : X, ∃ i ∈ J, x ∈ A i)
    (U : Opens realLine) (hU : adapted J A F f U) (d : ℕ) :
    (Plus.homologyFunctor (ModuleCat.{0} k) (d : ℤ)).obj
      ((derivedSections k U).obj ((pushforwardPlus k f).obj
        ((Plus.singleFunctor _ 0).obj F))) ≅ (B J A F hc f U).homology d :=
  let H := Plus.homologyFunctor (ModuleCat.{0} k) (d : ℤ)
  let V := (Opens.map f).obj U
  H.mapIso ((derivedSectionsPushforwardIso k f U).app ((Plus.singleFunctor _ 0).obj F)) ≪≫
    H.mapIso ((derivedSections k V).mapIso (localizedAugmentation J A F hc cover)) ≪≫
    H.mapIso (sectionsUnit J A F hc f U hU).symm ≪≫
    modelHomologyIso (openSections k V) (C J A F hc) d

/-- The comparison for a finite closed cover intertwines derived restriction with
cohomology of termwise restriction between two adapted windows. -/
theorem compare_res (cover : ∀ x : X, ∃ i ∈ J, x ∈ A i)
    {W U : Opens realLine} (i : W ≤ U)
    (hU : adapted J A F f U) (hW : adapted J A F f W) (d : ℕ) :
    (Plus.homologyFunctor (ModuleCat.{0} k) (d : ℤ)).map
      ((derivedSectionsRestr k i).app ((pushforwardPlus k f).obj
        ((Plus.singleFunctor _ 0).obj F))) ≫ (compare J A F hc f cover W hW d).hom =
    (compare J A F hc f cover U hU d).hom ≫ homologyMap (res J A F hc f i) d := by
  let H := Plus.homologyFunctor (ModuleCat.{0} k) (d : ℤ)
  let j := (Opens.map f).monotone i
  let τ := openSectionsRestr k j
  let ρ := derivedSectionsRestr k j
  have p := CommSq.mk (NatTrans.congr_app (derivedSectionsPushforwardIso_restrict k f i)
    ((Plus.singleFunctor _ 0).obj F))
  have q := CommSq.mk (ρ.naturality (localizedAugmentation J A F hc cover).hom).symm
  have b : CommSq (Plus.Q.map (τ.mapCochainComplexPlus.app (R J A F hc)))
      (sectionsUnit J A F hc f U hU).hom (sectionsUnit J A F hc f W hW).hom
      (ρ.app (Plus.Q.obj (R J A F hc))) :=
    ⟨(derivedSectionsRestr_fac_app k j (R J A F hc)).symm⟩
  have m := CommSq.mk (modelHomologyIso_naturality (C J A F hc) τ d)
  exact ((H.map_commSq p).vert_comp ((H.map_commSq q).vert_comp
    ((H.map_commSq b.vert_inv).vert_comp m))).w

end TDA.Sheaf.FiniteClosedResolution
