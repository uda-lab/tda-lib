import TDA.Sheaf.BandWindowSectionsComp
import TDA.Sheaf.BandThickeningExamples
import TDA.Sheaf.ConstantSheaf
import Mathlib.Topology.Sheaves.Skyscraper

/-!
# Examples of derived sections on thickened windows

For the window `(0,1)` and radius one, the constant rational sheaf and the
skyscraper at `3/2` both give degree-zero sections isomorphic to `ℚ`.
-/

noncomputable section

open CategoryTheory DerivedCategory Limits Opposite TopologicalSpace
open TDA.Sheaf TDA.Sheaf.BandConvolution TDA.Sheaf.RealStratificationExamples
open TDA.Sheaf.BandThickeningExamples

attribute [local instance] HasDerivedCategory.standard Classical.propDecidable

private abbrev pointValue : TopologicalSheaf (ModuleCat ℚ) pt :=
  _root_.skyscraperSheaf (X := pt) PUnit.unit (ModuleCat.of ℚ ℚ)

private abbrev sky : TopologicalSheaf (ModuleCat ℚ) realLine :=
  _root_.skyscraperSheaf (X := realLine) (3 / 2 : ℝ) (ModuleCat.of ℚ ℚ)

local notation "Single" => Plus.singleFunctor (TopologicalSheaf (ModuleCat ℚ) realLine) 0
private abbrev thickWindow : Opens realLine := bandOpen 1 (ioo 0 1)
local notation "H₀" => Plus.homologyFunctor (ModuleCat ℚ) 0

example {r a b : ℝ} (hr : 0 ≤ r) :
    T ℚ r ⋙ derivedSections ℚ (ioo a b) ≅ derivedSections ℚ (bandOpen r (ioo a b)) :=
  bandWindowSectionsIso ℚ hr _ Set.ordConnected_Ioo

example {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    let I : Opens realLine := ⟨Set.Ioi a, isOpen_Ioi⟩
    T ℚ r ⋙ derivedSections ℚ I ≅ derivedSections ℚ (bandOpen r I) :=
  bandWindowSectionsIso ℚ hr _ Set.ordConnected_Ioi

example {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    let I : Opens realLine := ⟨Set.Iio a, isOpen_Iio⟩
    T ℚ r ⋙ derivedSections ℚ I ≅ derivedSections ℚ (bandOpen r I) :=
  bandWindowSectionsIso ℚ hr _ Set.ordConnected_Iio

example {r : ℝ} (hr : 0 ≤ r) :
    T ℚ r ⋙ derivedSections ℚ ⊤ ≅ derivedSections ℚ (bandOpen r ⊤) :=
  bandWindowSectionsIso ℚ hr _ Set.ordConnected_univ

example {r : ℝ} (hr : 0 ≤ r) :
    T ℚ r ⋙ derivedSections ℚ ⊥ ≅ derivedSections ℚ (bandOpen r ⊥) :=
  bandWindowSectionsIso ℚ hr _ Set.ordConnected_empty

private abbrev windowIso := bandWindowSectionsIso ℚ (r := 1) zero_le_one (ioo 0 1)
  (ordConnected_ioo 0 1)

example : (H₀).obj ((derivedSections ℚ (ioo 0 1)).obj
    ((T ℚ 1).obj ((Single).obj (constSh ℚ realLine pointValue)))) ≅ ModuleCat.of ℚ ℚ := by
  let N := pointValue
  let u := pullbackUnitRes ℚ (toPt realLine) N (B := ⊤) (W := thickWindow) le_top
  have hne : (thickWindow : Set ℝ).Nonempty := ⟨1 / 2, le_bandOpen zero_le_one _ (by
    change 0 < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < 1
    norm_num)⟩
  haveI : IsIso u := isIso_constSh_unitRes ℚ N hne
    (ordConnected_bandOpen 1 (ordConnected_ioo 0 1)).isPreconnected
  exact (H₀).mapIso (windowIso.app _) ≪≫ (derivedSectionsH0Iso ℚ thickWindow).app _ ≪≫
    (asIso u).symm ≪≫ eqToIso (ite_eq_left (show PUnit.unit ∈ (⊤ : Opens pt) from trivial))

example : (3 / 2 : ℝ) ∉ ioo 0 1 ∧ (3 / 2 : ℝ) ∈ thickWindow := by
  rw [thickWindow, bandOpen_one_ioo]
  change ¬ (0 < (3 : ℝ) / 2 ∧ (3 : ℝ) / 2 < 1) ∧ -1 < (3 : ℝ) / 2 ∧ (3 : ℝ) / 2 < 2
  norm_num

private def skyscraperWindow : (H₀).obj ((derivedSections ℚ (ioo 0 1)).obj
    ((T ℚ 1).obj ((Single).obj sky))) ≅
    ModuleCat.of ℚ ℚ := by
  have ha : (3 / 2 : ℝ) ∈ thickWindow := by rw [thickWindow, bandOpen_one_ioo]; norm_num [ioo]
  exact (H₀).mapIso (windowIso.app _) ≪≫ (derivedSectionsH0Iso ℚ thickWindow).app _ ≪≫
    eqToIso (ite_eq_left ha)

example : ¬ IsZero ((H₀).obj ((derivedSections ℚ (ioo 0 1)).obj
    ((T ℚ 1).obj ((Single).obj sky)))) := by
  intro h
  exact zero_ne_one ((ModuleCat.isZero_iff_subsingleton.mp (h.of_iso skyscraperWindow.symm)).elim
    (0 : ℚ) 1)
