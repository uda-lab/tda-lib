import TDA.Sheaf.BandDirectImageApplications
import TDA.Sheaf.ClosedCover
import TDA.Sheaf.OpenDerivedSections

/-!
# Scalar sections on subspaces over a real window
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace TDA.Sheaf.FiniteClosedResolution

open BandConvolution

variable (k : Type) [Field k] {X : TopCat.{0}} (f : X ⟶ realLine)
attribute [local instance] Classical.propDecidable
local notation "N" => pointCoefficients k
local notation "F" => constSh k X N
set_option quotPrecheck false in
local notation "G[" A "]" => (subspaceRestriction k A).obj F
set_option quotPrecheck false in
local notation "V[" U "]" => (Opens.map f).obj U

/-- Global sections of the point coefficients identify with the scalar module. -/
def coeffIso : ModuleCat.of k k ≅ (N).presheaf.obj (op ⊤) :=
  (eqToIso (ite_eq_left (show PUnit.unit ∈ (⊤ : Opens pt) from trivial))).symm

/-- The constant scalar section on a subspace over an open window. -/
def pieceUnit (A : Set X) (U : Opens realLine) :
    ModuleCat.of k k ⟶ (openSections k (V[U])).obj (G[A]) :=
  (coeffIso k).hom ≫ pullbackUnitRes k (toPt X) N (B := ⊤) (W := V[U]) le_top ≫
    ((subspaceRestrictionUnit k A).app F).hom.app (op (V[U]))

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the window preserves the constant scalar section. -/
theorem pieceUnit_comp_res (A : Set X) {U W : Opens realLine} (h : U ≤ W) :
    pieceUnit k f A W ≫
      (openSectionsRestr k ((Opens.map f).monotone h)).app (G[A]) =
        pieceUnit k f A U := by
  unfold pieceUnit
  simp only [Category.assoc]
  change _ ≫ _ ≫ (((subspaceRestrictionUnit k A).app F).hom.app (op (V[W])) ≫
    ((subspaceRestriction k A).obj F).presheaf.map ((Opens.map f).map (homOfLE h)).op) = _
  let u := ((subspaceRestrictionUnit k A).app F).hom
  let l := ((Opens.map f).map (homOfLE h)).op
  erw [← u.naturality l]
  rw [← Category.assoc (pullbackUnitRes k (toPt X) N le_top)]
  erw [pullbackUnitRes_map k (toPt X) N le_top le_top ((Opens.map f).monotone h) le_rfl]
  have hid : (homOfLE (le_rfl : (⊤ : Opens pt) ≤ ⊤)).op = 𝟙 _ := Subsingleton.elim _ _
  simp only [hid, (N).presheaf.map_id, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restricting to a smaller subspace preserves the constant scalar section. -/
theorem pieceUnit_comp_piece {A B : Set X} (h : B ⊆ A) (U : Opens realLine) :
    pieceUnit k f A U ≫
      (openSections k (V[U])).map ((subspaceRestrictionMap k h).app F) =
      pieceUnit k f B U := by
  unfold pieceUnit
  simp only [Category.assoc]
  exact congrArg (fun φ => (coeffIso k).hom ≫
      pullbackUnitRes k (toPt X) N (B := ⊤) (W := V[U]) le_top ≫ φ.hom.app (op (V[U])))
    (subspaceRestrictionUnit_comp_map k h F)

end TDA.Sheaf.FiniteClosedResolution
