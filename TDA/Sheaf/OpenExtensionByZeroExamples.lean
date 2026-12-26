import TDA.Sheaf.OpenExtensionByZero
import TDA.Sheaf.ConstantSheaf
import TDA.Sheaf.RealLine

/-!
# Stalks of extension by zero on an open ray

The constant rational sheaf on the positive ray has its original stalk at one.
Its extension by zero has zero stalk at the endpoint.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology

namespace TDA.Sheaf.OpenExtensionByZeroExamples

private def U : Set realLine := Set.Ioi 0

private theorem hU : IsOpen U := isOpen_Ioi

private abbrev F : TopologicalSheaf (ModuleCat ℚ) (TopCat.of U) :=
  (constantSheaf (Opens.grothendieckTopology (TopCat.of U)) (ModuleCat ℚ)).obj
    (ModuleCat.of ℚ ℚ)

example : (extensionByZero ℚ
    (j := subspaceInclusion U) hU.isOpenEmbedding_subtypeVal F).presheaf.stalk (1 : ℝ) ≅
    F.presheaf.stalk ⟨1, by norm_num [U]⟩ :=
  stalkExtensionByZeroIso ℚ hU.isOpenEmbedding_subtypeVal F ⟨1, by norm_num [U]⟩

example : IsZero ((extensionByZero ℚ
    (j := subspaceInclusion U) hU.isOpenEmbedding_subtypeVal F).presheaf.stalk (0 : ℝ)) :=
  isZero_stalk_extensionByZero ℚ hU.isOpenEmbedding_subtypeVal F
    (show ¬ ∃ x : U, (x : ℝ) = 0 by
      rintro ⟨⟨x, hx⟩, rfl⟩
      simp [U] at hx)

end TDA.Sheaf.OpenExtensionByZeroExamples
