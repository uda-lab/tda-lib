import Mathlib

open CategoryTheory
open scoped NNReal ENNReal

universe v u

namespace TDA.Stability

/-- The strong flow data and coherence laws in the digest’s Definition section. -/
structure Flow (C : Type u) [inst : Category.{v} C] where
  obj : ℝ≥0 → C ⥤ C
  le {a b : ℝ≥0} (h : a ≤ b) :
    @Quiver.Hom.{max u v, max u v} (C ⥤ C)
      (@CategoryTheory.CategoryStruct.toQuiver.{max u v, max u v} (C ⥤ C)
        (@CategoryTheory.Category.toCategoryStruct.{max u v, max u v} (C ⥤ C)
          (@CategoryTheory.Functor.category.{v, v, u, u} C inst C inst)))
      (obj a) (obj b)
  le_id (a : ℝ≥0) : le (le_refl a) = 𝟙 (obj a)
  le_comp {a b c : ℝ≥0} (h : a ≤ b) (h' : b ≤ c) : le h ≫ le h' = le (h.trans h')
  zeroIso : obj 0 ≅ 𝟭 C
  compIso (a b : ℝ≥0) : obj b ⋙ obj a ≅ obj (a + b)
  compIso_hom_le_left {a a' : ℝ≥0} (h : a ≤ a') (b : ℝ≥0) (X : C) :
    (compIso a b).hom.app X ≫ (le (add_le_add h le_rfl)).app X =
      (le h).app ((obj b).obj X) ≫ (compIso a' b).hom.app X
  compIso_hom_le_right (a : ℝ≥0) {b b' : ℝ≥0} (h : b ≤ b') (X : C) :
    (compIso a b).hom.app X ≫ (le (add_le_add le_rfl h)).app X =
      (obj a).map ((le h).app X) ≫ (compIso a b').hom.app X
  assoc (a b c : ℝ≥0) (X : C) :
    (obj a).map ((compIso b c).hom.app X) ≫ (compIso a (b + c)).hom.app X ≫
        (le (add_assoc a b c).ge).app X =
      (compIso a b).hom.app ((obj c).obj X) ≫ (compIso (a + b) c).hom.app X
  zero_left (b : ℝ≥0) (X : C) :
    (compIso 0 b).hom.app X ≫ (le (zero_add b).le).app X = zeroIso.hom.app ((obj b).obj X)
  zero_right (a : ℝ≥0) (X : C) :
    (compIso a 0).hom.app X ≫ (le (add_zero a).le).app X = (obj a).map (zeroIso.hom.app X)

namespace Flow

variable {C : Type u} [inst : Category.{v} C] (T : Flow C)

/-- The unit formula in the first sentence of Unit and derived laws. -/
def unit (a : ℝ≥0) :
    @Quiver.Hom.{max u v, max u v} (C ⥤ C)
      (@CategoryTheory.CategoryStruct.toQuiver.{max u v, max u v} (C ⥤ C)
        (@CategoryTheory.Category.toCategoryStruct.{max u v, max u v} (C ⥤ C)
          (@CategoryTheory.Functor.category.{v, v, u, u} C inst C inst)))
      (𝟭 C) (T.obj a) :=
  T.zeroIso.inv ≫ T.le (zero_le : 0 ≤ a)

/-- The two shifted maps and displayed equations in the first sentence of Interleavings. -/
structure Interleaving (ε : ℝ≥0) (X Y : C) where
  φ : @Quiver.Hom.{v, u} C
    (@CategoryTheory.CategoryStruct.toQuiver.{v, u} C
      (@CategoryTheory.Category.toCategoryStruct.{v, u} C inst))
    X ((T.obj ε).obj Y)
  ψ : @Quiver.Hom.{v, u} C
    (@CategoryTheory.CategoryStruct.toQuiver.{v, u} C
      (@CategoryTheory.Category.toCategoryStruct.{v, u} C inst))
    Y ((T.obj ε).obj X)
  φ_ψ : φ ≫ (T.obj ε).map ψ ≫ (T.compIso ε ε).hom.app X = (T.unit (ε + ε)).app X
  ψ_φ : ψ ≫ (T.obj ε).map φ ≫ (T.compIso ε ε).hom.app Y = (T.unit (ε + ε)).app Y

/-- The infimum formula in the first sentence of The interleaving distance. -/
noncomputable def interleavingDist (X Y : C) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : Nonempty (T.Interleaving ε X Y)), (ε : ℝ≥0∞)

/-- The triangle inequality in the second sentence of The interleaving distance. -/
theorem interleavingDist_triangle (X Y Z : C) :
    T.interleavingDist X Z ≤ T.interleavingDist X Y + T.interleavingDist Y Z := by sorry

end Flow
end TDA.Stability
