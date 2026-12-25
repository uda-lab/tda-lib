import TDA.Sheaf.ClosedExternalTensor

/-! Stalk checks for the closed external product at an endpoint and off its support. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open TDA.Sheaf

private def supportInterval : Set realLine := Set.Icc (0 : ℝ) 1

private theorem closed_supportInterval : IsClosed supportInterval := isClosed_Icc

private def endpoint : supportInterval := ⟨1, by norm_num [supportInterval]⟩

example (G : TopologicalSheaf (ModuleCat.{0} ℚ) realLine) (v : G.presheaf.stalk (0 : realLine)) :
    let i := closedCylinderInclusion supportInterval realLine
    let z : closedCylinder supportInterval realLine := (endpoint, 0)
    let r := TopCat.prodSnd (X := TopCat.of supportInterval) (Y := realLine)
    let F := (TopologicalSheaf.pullback (ModuleCat.{0} ℚ) r).obj G
    let K := locallyClosedConstant ℚ supportInterval closed_supportInterval.isLocallyClosed
    let e := closedKernelExternalTensorIso ℚ closed_supportInterval realLine
    let a := (closedKernelStalkIso ℚ closed_supportInterval endpoint).inv (2 : ℚ)
    ((stalkExternalTensorIso ℚ K G (1 : realLine) (0 : realLine)).inv ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) (i z)).map (e.hom.app G).hom ≫
        F.presheaf.stalkPushforward (ModuleCat.{0} ℚ) i z ≫
        (stalkPullbackSheafIso ℚ r G z).inv) (TensorProduct.tmul ℚ a v) = (2 : ℚ) • v := by
  dsimp only
  let e := closedKernelStalkIso ℚ closed_supportInterval endpoint
  refine (closedKernelExternalTensorIso_stalk_tmul ℚ closed_supportInterval
    G endpoint 0 (e.inv (2 : ℚ)) v).trans ?_
  exact congrArg (· • v) (ConcreteCategory.congr_hom e.inv_hom_id (2 : ℚ))

example (G : TopologicalSheaf (ModuleCat.{0} ℚ) realLine) :
    IsZero (((externalTensor ℚ realLine realLine).obj
      (locallyClosedConstant ℚ supportInterval closed_supportInterval.isLocallyClosed, G)
        ).presheaf.stalk ((-1 : ℝ), (0 : ℝ))) :=
  isZero_stalk_externalTensor_closedKernel ℚ closed_supportInterval G (-1 : ℝ) (0 : ℝ)
    (by norm_num [supportInterval, Set.mem_Icc])
