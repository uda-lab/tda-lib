import TDA.Topology.DualCochains
import TDA.Sheaf.ConstantSheaf
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.Augment

/-!
# Augmented sheaves of singular cochains

On each open subspace take the linear dual of its singular chains. In degree zero a scalar
gives the cochain with that value on every vertex. Sheafifying each term gives the
augmentation by the constant sheaf.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Opposite TopologicalSpace
open scoped Simplicial

namespace TDA.Sheaf.SingularCochains

open TDA.Topology.DualCochains

variable (k : Type) [CommRing k]

/-- Singular cochains on spaces, contravariant by pullback of cochains. -/
abbrev cochains : TopCat.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} k) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{0} k)).obj (ModuleCat.of k k)).op ⋙
    dualCochainFunctor k

variable (X : TopCat.{0})

/-- The complex of presheaves whose sections over an open are its ordinary singular cochains. -/
abbrev presheafComplex : CochainComplex (X.Presheaf (ModuleCat.{0} k)) ℕ where
  X n :=
    { obj := fun U => ModuleCat.of k (Module.Dual k
        (((TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)).chainComplex (ModuleCat.of k k)).X n))
      map := fun f => (((Opens.toTopCat X).op ⋙ cochains k ⋙ eval _ _ n).map f)
      map_id := fun U => ((Opens.toTopCat X).op ⋙ cochains k ⋙ eval _ _ n).map_id U
      map_comp := fun f g => ((Opens.toTopCat X).op ⋙ cochains k ⋙ eval _ _ n).map_comp f g }
  d i j := Functor.whiskerLeft ((Opens.toTopCat X).op ⋙ cochains k) (dNatTrans _ _ i j)
  shape i j h := NatTrans.ext (funext fun U =>
    ((cochains k).obj (op ((Opens.toTopCat X).obj U.unop))).shape i j h)
  d_comp_d' i j l _ _ := NatTrans.ext (funext fun U =>
    ((cochains k).obj (op ((Opens.toTopCat X).obj U.unop))).d_comp_d i j l)

/-- Evaluating the presheaf complex on opens recovers the contravariant singular
cochain functor on their subspaces, naturally in the open. -/
def onOpensIso :
    (presheafComplex k X).asFunctor ≅ (Opens.toTopCat X).op ⋙ cochains k := Iso.refl _

/-- Restricting to a smaller open precomposes with the chain map of its inclusion. -/
theorem restrict_apply {U V : Opens X} (i : U ⟶ V) (n : ℕ)
    (φ : ((presheafComplex k X).X n).obj (op V))
    (z : (((TopCat.toSSet.obj ((Opens.toTopCat X).obj U)).chainComplex (ModuleCat.of k k)).X n)) :
    ((presheafComplex k X).X n).map i.op φ z =
      φ ((SSet.chainComplexMap (TopCat.toSSet.map ((Opens.toTopCat X).map i))
        (ModuleCat.of k k)).f n z) := rfl

/-- On an open subspace the coboundary evaluates a cochain on the singular boundary. -/
theorem differential_apply (U : Opens X) (i j : ℕ)
    (φ : ((presheafComplex k X).X i).obj (op U))
    (z : (((TopCat.toSSet.obj ((Opens.toTopCat X).obj U)).chainComplex (ModuleCat.of k k)).X j)) :
    ((presheafComplex k X).d i j).app (op U) φ z =
      φ (((TopCat.toSSet.obj ((Opens.toTopCat X).obj U)).chainComplex
        (ModuleCat.of k k)).d j i z) := rfl

private def total (Y : TopCat.{0}) :
    ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of k k)).X 0 ⟶ ModuleCat.of k k :=
  SSet.π₀.fromChainComplexXZero _ _ ≫ Sigma.desc (fun _ => 𝟙 _)

private theorem ι_total (Y : TopCat.{0}) (σ : (TopCat.toSSet.obj Y) _⦋0⦌) :
    (TopCat.toSSet.obj Y).ιChainComplex σ ≫ total k Y = 𝟙 _ := by
  simp [total]

private theorem total_naturality {Y Z : TopCat.{0}} (f : Y ⟶ Z) :
    (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of k k)).f 0 ≫ total k Z =
      total k Y := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [SSet.ι_chainComplexMap_f_assoc, ι_total, ι_total]

private theorem d_total (Y : TopCat.{0}) :
    ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of k k)).d 1 0 ≫ total k Y = 0 := by
  rw [total, SSet.π₀.d_fromChainComplexXZero_assoc, zero_comp]

/-- A scalar determines a constant singular zero-cochain on every open. -/
def augmentation :
    (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of k k) ⟶ (presheafComplex k X).X 0 where
  app U := ModuleCat.ofHom ((LinearMap.id (R := k) (M := k)).smulRight
    (total k ((Opens.toTopCat X).obj U.unop)).hom)
  naturality U V f := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun a => LinearMap.ext fun z => ?_
    change k at a
    exact congrArg (a * ·) (ConcreteCategory.congr_hom (total_naturality k
      ((Opens.toTopCat X).map f.unop)) z).symm

/-- On the singular zero-simplex with coefficient one the augmented cochain has value `a`. -/
theorem augmentation_apply_vertex (U : Opens X) (a : k)
    (σ : (TopCat.toSSet.obj ((Opens.toTopCat X).obj U)) _⦋0⦌) :
    (augmentation k X).app (op U) a
      (((TopCat.toSSet.obj ((Opens.toTopCat X).obj U)).ιChainComplex
        (R := ModuleCat.of k k) σ) 1) = a := by
  change a * (total k _ _) = a
  exact (congrArg (a * ·) (ConcreteCategory.congr_hom (ι_total k _ σ) 1)).trans (mul_one a)

/-- Constant zero-cochains annihilate boundaries. -/
theorem augmentation_d : augmentation k X ≫ (presheafComplex k X).d 0 1 = 0 := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun a => LinearMap.ext fun z => ?_
  change k at a
  change a * (total k _ _) = 0
  exact (congrArg (a * ·) (ConcreteCategory.congr_hom (d_total k _) z)).trans (mul_zero a)

/-- The augmentation followed by the first coboundary and a presheaf morphism is zero. -/
theorem augmentation_d_assoc {F : X.Presheaf (ModuleCat.{0} k)}
    (f : (presheafComplex k X).X 1 ⟶ F) :
    augmentation k X ≫ (presheafComplex k X).d 0 1 ≫ f = 0 := by
  rw [← Category.assoc, augmentation_d, zero_comp]

/-- The augmented presheaf complex, with scalars in degree zero and ordinary cochains
of degree `n` in degree `n + 1`. -/
abbrev augmentedPresheaf :=
  (presheafComplex k X).augment (augmentation k X) (augmentation_d k X)

/-- The complex of degreewise sheafified singular cochains. -/
def sheafComplex : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℕ :=
  ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} k)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (presheafComplex k X)

/-- The natural cochain map from ordinary cochains to sections of the cochain sheaves. -/
def toSheafComplex : presheafComplex k X ⟶
    ((TopCat.Sheaf.forget (ModuleCat.{0} k) X).mapHomologicalComplex _).obj (sheafComplex k X) where
  f n := toSheafify (Opens.grothendieckTopology X) ((presheafComplex k X).X n)
  comm' i j _ := (toSheafify_naturality _ ((presheafComplex k X).d i j)).symm

/-- The constant sheaf of scalars. -/
abbrev scalarSheaf (k : Type) [Ring k] (X : TopCat.{0}) : X.Sheaf (ModuleCat.{0} k) :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} k)).obj (ModuleCat.of k k)

/-- The augmentation of the singular cochain sheaves by the constant sheaf. -/
def sheafAugmentation : scalarSheaf k X ⟶ (sheafComplex k X).X 0 :=
  (presheafToSheaf _ _).map (augmentation k X)

@[reassoc]
theorem sheafAugmentation_d : sheafAugmentation k X ≫ (sheafComplex k X).d 0 1 = 0 := by
  change (presheafToSheaf _ _).map _ ≫ (presheafToSheaf _ _).map _ = _
  rw [← Functor.map_comp, augmentation_d, Functor.map_zero]
  rfl

/-- The map of complexes from the constant sheaf concentrated in degree zero. -/
def augmentedMap :
    (CochainComplex.single₀ (X.Sheaf (ModuleCat.{0} k))).obj (scalarSheaf k X) ⟶
      sheafComplex k X :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨_, sheafAugmentation_d k X⟩

/-- The unit of sheafification identifies each cochain sheaf stalk with the filtered
colimit of ordinary cochains on the open neighbourhoods. -/
def stalkIso (n : ℕ) (x : X) :
    ((presheafComplex k X).X n).stalk x ≅ ((sheafComplex k X).X n).presheaf.stalk x :=
  @asIso _ _ _ _ _ (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _
    ((presheafComplex k X).X n))

/-- The stalk identification is induced by the map from cochains to their sheafification. -/
theorem stalkIso_hom (n : ℕ) (x : X) :
    (stalkIso k X n x).hom = (TopCat.Presheaf.stalkFunctor _ x).map
      ((toSheafComplex k X).f n) := rfl

end TDA.Sheaf.SingularCochains
