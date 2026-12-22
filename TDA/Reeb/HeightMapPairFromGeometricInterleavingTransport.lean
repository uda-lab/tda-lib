import TDA.Reeb.ComponentFollowing
import TDA.Reeb.ConstructibleComparison

open CategoryTheory
open scoped NNReal

universe u

namespace TDA.Reeb

open OpenInterval

variable {X X' Y : Type u} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y]
  {f : C(X, ℝ)} {f' : C(X', ℝ)} {g : C(Y, ℝ)}
  {ε sigma : ℝ≥0}

/-- Transport a map following an interval-component transformation along a height-preserving
homeomorphism. The interval witnesses and the slack are unchanged. -/
theorem followsWithin_comp_homeomorph_symm
    (e : X' ≃ₜ X) (he : ∀ x', f (e x') = f' x')
    (α : intervalComponents f ⟶ (smoothing ε).obj (intervalComponents g))
    (Φ' : C(X', Y))
    (hΦ' : followsWithin
      (intervalComponentNatTrans (⟨e, e.continuous⟩ : C(X', X)) he ≫ α) Φ' sigma) :
    followsWithin α
      (Φ'.comp (⟨e.symm, e.symm.continuous⟩ : C(X, X'))) sigma := by
  intro x
  obtain ⟨I, hx', hI, hy, hclass⟩ := hΦ' (e.symm x)
  have heq : f x = f' (e.symm x) := by
    simpa using (he (e.symm x))
  have hx : f x ∈ toOpens I := by
    rw [heq]
    exact hx'
  have hI' : ∀ s, s ∈ I → |s - f x| ≤ sigma := by
    intro s hs
    simpa [heq] using hI s hs
  have hmap :
      (intervalComponentNatTrans (⟨e, e.continuous⟩ : C(X', X)) he).app I
        (ZerothHomotopy.mk (⟨e.symm x, hx'⟩ :
          {x' : X' // f' x' ∈ toOpens I})) =
      ZerothHomotopy.mk (⟨x, hx⟩ : {x : X // f x ∈ toOpens I}) := by
    rw [intervalComponentNatTrans_app_mk]
    apply congrArg ZerothHomotopy.mk
    apply Subtype.ext
    exact e.apply_symm_apply x
  refine ⟨I, hx, hI', hy, ?_⟩
  change
    (ZerothHomotopy.mk (⟨Φ' (e.symm x), hy⟩ :
      {y : Y // g y ∈ toOpens (thicken ε I)})) =
    α.app I ((intervalComponentNatTrans
      (⟨e, e.continuous⟩ : C(X', X)) he).app I
      (ZerothHomotopy.mk (⟨e.symm x, hx'⟩ :
        {x' : X' // f' x' ∈ toOpens I}))) at hclass
  exact hclass.trans (congrArg (α.app I) hmap)

end TDA.Reeb
