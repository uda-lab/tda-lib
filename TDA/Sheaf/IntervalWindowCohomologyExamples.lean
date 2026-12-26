import TDA.Sheaf.IntervalWindowCohomology

/-!
# Window cohomology fixtures

A half-open bar in negative degree is window-acyclic even on a ray containing
the omitted endpoint and on the empty window. Its pure derived endomorphisms
recover their underlying sheaf maps from ordinary sections.
-/

noncomputable section

open CategoryTheory DerivedCategory Limits Opposite TopologicalSpace
open TDA.Persistence TDA.Reeb TDA.Sheaf TDA.Sheaf.BandConvolution
open TDA.Sheaf.RealStratification TDA.Sheaf.RealConstructible

attribute [local instance] HasDerivedCategory.standard

private def breaks : Fin 2 → ℝ := ![0, 2]

private theorem mono_breaks : StrictMono breaks := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  norm_num [breaks]

private def bar : GradedInterval 2 := ⟨⟨1, 3, by decide, by decide⟩, -2⟩

private theorem support_bar : intervalSet breaks bar.interval = Set.Ico 0 2 := by
  rw [intervalSet_eq_Ico mono_breaks (i := 0) (j := 1) rfl rfl]
  simp [breaks]

example : IsZero (((windowCohomology ℚ (-1)).obj (bar.obj ℚ mono_breaks)).obj
    (op (OpenInterval.ioi 1))) :=
  isZero_windowCohomology_gradedInterval mono_breaks bar (.ico 0 2 (by norm_num))
    support_bar rfl _ (by decide)

example : IsZero (((windowCohomology ℚ (-3)).obj (bar.obj ℚ mono_breaks)).obj (op ⊥)) :=
  isZero_windowCohomology_gradedInterval mono_breaks bar (.ico 0 2 (by norm_num))
    support_bar rfl _ (by decide)

example {F G : TopologicalSheaf (ModuleCat ℚ) realLine} (f : F ⟶ G) :
    windowSectionsHomEquiv ℚ F G
      ((windowCohomologySingleIso ℚ (-2) F).inv ≫
        (windowCohomology ℚ (-2)).map ((Plus.singleFunctor _ (-2)).map f) ≫
        (windowCohomologySingleIso ℚ (-2) G).hom) = f := by
  apply (windowSectionsHomEquiv ℚ F G).symm.injective
  rw [Equiv.symm_apply_apply, ← Category.assoc, Category.assoc,
    windowCohomologySingleIso_naturality, Iso.inv_hom_id_assoc]
  apply NatTrans.ext
  funext U
  exact windowSectionsHomEquiv_symm_apply ℚ F G f U.unop |>.symm
