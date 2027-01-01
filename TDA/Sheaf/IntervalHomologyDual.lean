import TDA.Sheaf.PLConstructible
import TDA.Sheaf.SingularCochainMayerVietoris
import TDA.Reeb.IntervalSingularHomologyStability

/-!
# Interval homology as the dual of derived sections

Evaluation on a homology class is covariant in the window and transposes the three
Mayer–Vietoris arrows. For finite PL heights, the closed-face calculation makes this
evaluation an isomorphism on all intervals.
-/

noncomputable section

open CategoryTheory DerivedCategory Limits Opposite TopologicalSpace
open TDA.Topology TDA.Topology.DualCochains TDA.Sheaf.BandConvolution TDA.Reeb TDA.Simplicial
open scoped NNReal

namespace TDA.Sheaf.SingularCochains

variable (k : Type) [Field k]

set_option quotPrecheck false in
local notation "Mod" => ModuleCat.{0} k

private def transposePairing {A B : Mod} (e : A ≅ (moduleDual k).obj (op B)) :
    B ⟶ (moduleDual k).obj (op A) :=
  ModuleCat.ofHom e.hom.hom.flip

private theorem isIso_transposePairing {A B : Mod} (e : A ≅ (moduleDual k).obj (op B))
    [Module.IsReflexive k B] : IsIso (transposePairing k e) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  exact ((Module.evalEquiv k B).trans e.toLinearEquiv.dualMap).bijective

private theorem transpose_square {A B A' B' : Mod}
    (e : A ≅ (moduleDual k).obj (op B)) (e' : A' ≅ (moduleDual k).obj (op B'))
    (a : A' ⟶ A) (b : B ⟶ B')
    (w : a ≫ e.hom = e'.hom ≫ (moduleDual k).map b.op) :
    b ≫ transposePairing k e' = transposePairing k e ≫ (moduleDual k).map a.op := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun z => LinearMap.ext fun ξ =>
    (DFunLike.congr_fun (ConcreteCategory.congr_hom w ξ) z).symm

variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
    [HasDerivedCategory (ModuleCat.{0} k)]

/-- Derived sections on the interval category, with restriction along inclusions. -/
def intervalDerivedSections (F : Plus (TopologicalSheaf Mod realLine)) : OpenIntervalᵒᵖ ⥤ Plus Mod where
  obj I := (derivedSections (X := realLine) k I.unop.toOpens).obj F
  map i := (derivedSectionsRestr (X := realLine) k
    (OpenInterval.toOpens_monotone i.unop.le)).app F
  map_id I := by
    change (derivedSectionsRestr (X := realLine) k (le_refl I.unop.toOpens)).app F = 𝟙 _
    rw [derivedSectionsRestr_id]
    rfl
  map_comp i j := by
    have eqn := NatTrans.congr_app (derivedSectionsRestr_comp (X := realLine) k
      (OpenInterval.toOpens_monotone i.unop.le) (OpenInterval.toOpens_monotone j.unop.le)) F
    exact eqn.symm

/-- The covariant dual of the degree-`n` cohomology of interval derived sections. -/
abbrev intervalSectionDual (F : Plus (TopologicalSheaf Mod realLine)) (n : ℤ) : OpenInterval ⥤ Mod :=
  (intervalDerivedSections k F ⋙ Plus.homologyFunctor Mod n).rightOp ⋙ moduleDual k

section Height

variable {X : TopCat.{0}} [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) X)] [R1Space X]
    (hp : ∀ W : Opens X, ParacompactSpace W)
    (hB : Opens.IsBasis {W : Opens X | ContractibleSpace W}) (f : X ⟶ realLine)

set_option quotPrecheck false in
local notation "P" f => (pushforwardPlus k f).obj (constantCoefficients k X)

/-- The functional on derived sections given by evaluation at a singular homology class. -/
def intervalHomologyEvaluation (n : ℕ) :
    intervalSingularHomology k n f.hom ⟶ intervalSectionDual k (P f) n where
  app I := transposePairing k (intervalSectionsDualIso k hp hB f I n)
  naturality _ _ j := transpose_square k _ _ _ _ (intervalSectionsDualIso_restrict k hp hB f j n)

/-- In a degree with reflexive homology on each interval, evaluation is a natural isomorphism. -/
def intervalHomologySectionDualIso (n : ℕ)
    (hr : ∀ I, Module.IsReflexive k ((intervalSingularHomology k n f.hom).obj I)) :
    intervalSingularHomology k n f.hom ≅ intervalSectionDual k (P f) n := by
  let Φ := intervalHomologyEvaluation k hp hB f n
  have (I : OpenInterval) : IsIso (Φ.app I) :=
    isIso_transposePairing k (intervalSectionsDualIso k hp hB f I n)
  have : IsIso Φ := NatIso.isIso_of_isIso_app Φ
  exact asIso Φ

/-- The forward map of the reflexive comparison is the evaluation transformation. -/
@[simp]
theorem intervalHomologySectionDualIso_hom (n : ℕ)
    (hr : ∀ I, Module.IsReflexive k ((intervalSingularHomology k n f.hom).obj I)) :
    (intervalHomologySectionDualIso k hp hB f n hr).hom = intervalHomologyEvaluation k hp hB f n :=
  rfl

/-- The value of the evaluation transformation on a section class and a homology class. -/
theorem intervalHomologyEvaluation_apply (I : OpenInterval) (n : ℕ)
    (z : (intervalSingularHomology k n f.hom).obj I)
    (ξ : (openCohomology k I.toOpens n).obj (P f)) :
    let φ : Module.Dual k ((openCohomology k I.toOpens n).obj (P f)) :=
      ((intervalHomologyEvaluation k hp hB f n).app I).hom z
    φ ξ = (intervalSectionsDualIso k hp hB f I n).hom.hom ξ z := rfl

variable (Q : IntervalMVSquare)

/-- Evaluation on the biproduct of homology groups of the two pieces of a square. -/
def intervalHomologyPiecesEvaluation (n : ℕ) :
    (intervalSingularHomology k n f.hom).obj Q.left ⊞ (intervalSingularHomology k n f.hom).obj
        Q.right ⟶ (moduleDual k).obj (op ((openCohomology k Q.left.toOpens n).obj (P f) ⊞
        (openCohomology k Q.right.toOpens n).obj (P f))) :=
  transposePairing k (intervalSectionsDualBiprodIso k Q hp hB f n)

/-- Evaluation on the two pieces is invertible when both pieces have finite homology. -/
theorem isIso_intervalHomologyPiecesEvaluation (n : ℕ)
    [Module.Finite k ((intervalSingularHomology k n f.hom).obj Q.left)]
    [Module.Finite k ((intervalSingularHomology k n f.hom).obj Q.right)] :
    IsIso (intervalHomologyPiecesEvaluation k hp hB f Q n) := by
  let H := intervalSingularHomology k n f.hom
  have : Module.Finite k (↥(H.obj Q.left ⊞ H.obj Q.right)) :=
    Module.Finite.equiv (ModuleCat.biprodIsoProd _ _).symm.toLinearEquiv
  exact isIso_transposePairing k _

/-- The singular boundary is the transpose of the derived-sections boundary with sign `+1`. -/
@[reassoc]
theorem intervalHomologyEvaluation_boundary (n : ℕ) :
    intervalMVδ f.hom Q k n ≫ (intervalHomologyEvaluation k hp hB f n).app Q.sw =
      (intervalHomologyEvaluation k hp hB f (n + 1)).app Q.ne ≫
        (moduleDual k).map (intervalSectionsMVδ k Q (P f) n).op :=
  transpose_square k _ _ _ _ (intervalSectionsDualIso_boundary k Q hp hB f n)

/-- The sum of inclusions is the transpose of the pair of restrictions. -/
@[reassoc]
theorem intervalHomologyEvaluation_sum (n : ℕ) :
    intervalMVSumMap f.hom Q k n ≫ (intervalHomologyEvaluation k hp hB f n).app Q.ne =
      intervalHomologyPiecesEvaluation k hp hB f Q n ≫
        (moduleDual k).map (intervalSectionsMVPair k Q (P f) n).op :=
  transpose_square k _ _ _ _ (intervalSectionsDualIso_pair k Q hp hB f n)

/-- The signed overlap inclusion is the transpose of the difference of restrictions. -/
@[reassoc]
theorem intervalHomologyEvaluation_inter (n : ℕ) :
    intervalMVInterMap f.hom Q k n ≫ intervalHomologyPiecesEvaluation k hp hB f Q n =
      (intervalHomologyEvaluation k hp hB f n).app Q.sw ≫
        (moduleDual k).map (intervalSectionsMVDifference k Q (P f) n).op :=
  transpose_square k _ _ _ _ (intervalSectionsDualIso_difference k Q hp hB f n)

section Perturbation

open OpenInterval

variable (g : X ⟶ realLine) {ε : ℝ≥0} (h : ∀ x, |f x - g x| ≤ ε)

/-- Pullback along the inclusion of preimages for a height perturbation, transported through
the direct-image comparison for each of the two heights. -/
def intervalSectionsPerturbation (I : OpenInterval) (n : ℕ) :
    (openCohomology k (thicken ε I).toOpens n).obj (P g) ⟶
      (openCohomology k I.toOpens n).obj (P f) :=
  (Plus.homologyFunctor Mod n).map
    (((derivedSectionsPushforwardIso k g (thicken ε I).toOpens).app _).hom ≫
      (derivedSectionsRestr k (show (Opens.map f).obj I.toOpens ≤
        (Opens.map g).obj (thicken ε I).toOpens from preimage_subset_preimage_thicken h I)).app
          (constantCoefficients k X) ≫ ((derivedSectionsPushforwardIso k f I.toOpens).app _).inv)

/-- Evaluation transposes the perturbation map `intervalSingularHomologyPerturbation`. Applying
the same square to the symmetric bound gives the reverse map of the interleaving. -/
@[reassoc]
theorem intervalHomologyEvaluation_perturbation (I : OpenInterval) (n : ℕ) :
    (intervalSingularHomologyPerturbation k n h).app I ≫
        (intervalHomologyEvaluation k hp hB g n).app (thicken ε I) =
      (intervalHomologyEvaluation k hp hB f n).app I ≫
        (moduleDual k).map (intervalSectionsPerturbation k f g h I n).op := by
  let H := Plus.homologyFunctor Mod (n : ℤ)
  let F := constantCoefficients k X
  let U := (Opens.map f).obj I.toOpens
  let V := (Opens.map g).obj (thicken ε I).toOpens
  let j : U ≤ V := preimage_subset_preimage_thicken h I
  let a := H.mapIso ((derivedSectionsPushforwardIso k f I.toOpens).app F)
  let b := H.mapIso ((derivedSectionsPushforwardIso k g (thicken ε I).toOpens).app F)
  have fac (s : X ⟶ realLine) (W : OpenInterval) :
      (intervalSectionsDualIso k hp hB s W n).hom =
        (H.mapIso ((derivedSectionsPushforwardIso k s W.toOpens).app F)).hom ≫
          (derivedSectionsDualIso k hp hB ((Opens.map s).obj W.toOpens) n).hom :=
    Category.assoc _ _ _
  apply transpose_square
  rw [fac, fac]
  change H.map (_ ≫ _ ≫ _) ≫ a.hom ≫ _ = (b.hom ≫ _) ≫ _
  rw [H.map_comp, H.map_comp]
  let u := (derivedSectionsDualIso k hp hB U n).hom
  let v := (derivedSectionsDualIso k hp hB V n).hom
  let m := (moduleDual k).map (((AlgebraicTopology.singularHomologyFunctor Mod n).obj
    (ModuleCat.of k k)).map ((Opens.toTopCat X).map (homOfLE j))).op
  change (b.hom ≫ H.map ((derivedSectionsRestr k j).app F) ≫ a.inv) ≫ a.hom ≫ u =
    (b.hom ≫ v) ≫ m
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
  exact congrArg (b.hom ≫ ·) (derivedSectionsDualIso_restrict k hp hB j n)

end Perturbation

end Height

section Realization

variable {V : Type} [Fintype V] (K : PreAbstractSimplicialComplex V) (h : V → ℝ)
variable [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization K)))]

local notation "f" => realizationHeight K h
local notation "X" => TopCat.of (Realization K)
set_option quotPrecheck false in
local notation "P" => (pushforwardPlus k f).obj (constantCoefficients k X)

omit [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) realLine)]
  [HasDerivedCategory (ModuleCat.{0} k)]
    [HasDerivedCategory (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization K)))] in
/-- All interval preimages of a finite PL height have finite-dimensional singular homology. -/
theorem finite_intervalSingularHomology_realizationHeight (I : OpenInterval) (n : ℕ) :
    Module.Finite k ((intervalSingularHomology k n (realizationHeight K h).hom).obj I) := by
  let : HasDerivedCategory.{1} (ModuleCat.{0} k) := .standard _
  let : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) realLine) := .standard _
  let : HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Realization K))) := .standard _
  have := finiteDimensional_realizationHeight_window k K h (U := I.toOpens) I.ordConnected n
  exact (Module.finite_dual_iff k).mp
    (Module.Finite.equiv (heightIntervalDualIso k K h I n).toLinearEquiv)

/-- The interval homology system of a finite PL height is the dual of its section cohomology. -/
def heightIntervalHomologyIso (n : ℕ) :
    intervalSingularHomology k n (realizationHeight K h).hom ≅ intervalSectionDual k P n :=
  intervalHomologySectionDualIso k
    (fun W => paracompactSpace_subtype_of_pseudoMetrizable (Y := Realization K) W)
    (Realization.isBasis_contractibleOpens K) f n fun I => by
      have := finite_intervalSingularHomology_realizationHeight k K h I n
      infer_instance

/-- The forward transformation of the PL isomorphism is the evaluation used in the
Mayer–Vietoris and perturbation squares. -/
@[simp]
theorem heightIntervalHomologyIso_hom (n : ℕ) :
    (heightIntervalHomologyIso k K h n).hom = intervalHomologyEvaluation k
      (fun W => paracompactSpace_subtype_of_pseudoMetrizable (Y := Realization K) W)
      (Realization.isBasis_contractibleOpens K) f n := rfl

/-- The comparison for a PL height sends a class to its canonical evaluation functional. -/
theorem heightIntervalHomologyIso_apply (I : OpenInterval) (n : ℕ)
    (z : (intervalSingularHomology k n (realizationHeight K h).hom).obj I)
    (ξ : (openCohomology k I.toOpens n).obj P) :
    let φ : Module.Dual k ((openCohomology k I.toOpens n).obj P) :=
      ((heightIntervalHomologyIso k K h n).hom.app I).hom z
    φ ξ = (heightIntervalDualIso k K h I n).hom.hom ξ z := rfl

end Realization

end TDA.Sheaf.SingularCochains
