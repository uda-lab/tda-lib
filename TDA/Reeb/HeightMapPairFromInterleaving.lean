import TDA.Reeb.ComponentFollowing
import TDA.Reeb.HeightMapPair

/-!
# Height-map pairs from component followers

For arbitrary topological spaces in one universe, an interleaving and continuous maps following
its two natural transformations within `σ` give a `HeightMapPair` at radius `ε + σ`. The proof
uses naturality and both interleaving composite identities on the path-component functors.
-/

open CategoryTheory TDA.Topology
open scoped NNReal

universe u

namespace TDA.Reeb

open OpenInterval

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {f : C(X, ℝ)} {g : C(Y, ℝ)} {ε σ : ℝ≥0}

private theorem height_bound_of_mem_thickened_interval {I : OpenInterval} {a z : ℝ}
    (hI : ∀ s, s ∈ I → |s - a| ≤ σ)
    (hz : z ∈ thicken ε (thicken (ε + σ) I)) :
    |z - a| ≤ (ε + σ) + (ε + σ) := by
  obtain ⟨u, hu, hzu⟩ := mem_thicken.mp hz
  obtain ⟨v, hv, huv⟩ := mem_thicken.mp hu
  have htriangle : |z - a| ≤ |z - u| + |u - v| + |v - a| := by
    have hsum : |(z - u) + (u - v)| ≤ |z - u| + |u - v| :=
      abs_add_le (z - u) (u - v)
    calc
      |z - a| = |((z - u) + (u - v)) + (v - a)| := by ring_nf
      _ ≤ |(z - u) + (u - v)| + |v - a| :=
        abs_add_le ((z - u) + (u - v)) (v - a)
      _ ≤ |z - u| + |u - v| + |v - a| := by
        have h := add_le_add_right hsum (|v - a|)
        simpa [add_comm, add_left_comm, add_assoc] using h
  calc
    |z - a| ≤ |z - u| + |u - v| + |v - a| := htriangle
    _ ≤ ε + (ε + σ) + σ := add_le_add (add_le_add hzu huv) (hI v hv)
    _ = (ε + σ) + (ε + σ) := by ring_nf

private theorem follower_return_path
    (j : Interleaving ε (intervalComponents f) (intervalComponents g))
    (Φ : C(X, Y)) (Ψ : C(Y, X))
    (hΦ : followsWithin j.φ Φ σ) (hΨ : followsWithin j.ψ Ψ σ) (x : X) :
    ∃ γ : Path x (Ψ (Φ x)),
      ∀ t, |f (γ t) - f x| ≤ (ε + σ) + (ε + σ) := by
  obtain ⟨I, hx, hI, hΦtarget, hΦclass⟩ := hΦ x
  obtain ⟨I', hy, hI', hΨtarget, hΨclass⟩ := hΨ (Φ x)
  let J : OpenInterval := thicken (ε + σ) I
  have heps : ε ≤ ε + σ := le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ σ from zero_le)
  have hΦtargetSet : g (Φ x) ∈ thicken ε I := by
    change g (Φ x) ∈ (toOpens (thicken ε I) : Set ℝ) at hΦtarget
    change g (Φ x) ∈ (thicken ε I : Set ℝ)
    rw [← OpenInterval.coe_toOpens (thicken ε I)]
    exact hΦtarget
  have hΨtargetSet : f (Ψ (Φ x)) ∈ thicken ε I' := by
    change f (Ψ (Φ x)) ∈ (toOpens (thicken ε I') : Set ℝ) at hΨtarget
    change f (Ψ (Φ x)) ∈ (thicken ε I' : Set ℝ)
    rw [← OpenInterval.coe_toOpens (thicken ε I')]
    exact hΨtarget
  have hIJ : I ≤ J := le_thicken (ε + σ) I
  have hεIJ : thicken ε I ≤ J := thicken_le_thicken_of_le heps I
  have hI'J : I' ≤ J := by
    intro z hz
    obtain ⟨w, hw, hbw⟩ := mem_thicken.mp hΦtargetSet
    apply mem_thicken.mpr
    refine ⟨w, hw, ?_⟩
    calc
      |z - w| = |(z - g (Φ x)) + (g (Φ x) - w)| := by ring_nf
      _ ≤ |z - g (Φ x)| + |g (Φ x) - w| := abs_add_le _ _
      _ ≤ σ + ε := add_le_add (hI' z hz) hbw
      _ = ε + σ := by ring
  let i : thicken ε I ⟶ J := homOfLE hεIJ
  let i' : I' ⟶ J := homOfLE hI'J
  have hxSet : f x ∈ I := by
    change f x ∈ (toOpens I : Set ℝ) at hx
    change f x ∈ (I : Set ℝ)
    rw [← OpenInterval.coe_toOpens I]
    exact hx
  have hxJ : f x ∈ J := hIJ hxSet
  have hxεJSet : f x ∈ thicken ε J := le_thicken ε J hxJ
  have hxεJ : f x ∈ toOpens (thicken ε J) := by
    change f x ∈ (toOpens (thicken ε J) : Set ℝ)
    rw [OpenInterval.coe_toOpens (thicken ε J)]
    exact hxεJSet
  have hΨJSet : f (Ψ (Φ x)) ∈ thicken ε J := thicken_mono hI'J hΨtargetSet
  have hΨJ : f (Ψ (Φ x)) ∈ toOpens (thicken ε J) := by
    change f (Ψ (Φ x)) ∈ (toOpens (thicken ε J) : Set ℝ)
    rw [OpenInterval.coe_toOpens (thicken ε J)]
    exact hΨJSet
  have hΨnat :
      (ZerothHomotopy.mk (⟨Ψ (Φ x), hΨJ⟩ :
        {z : X // f z ∈ toOpens (thicken ε J)}) :
        ZerothHomotopy {z : X // f z ∈ toOpens (thicken ε J)}) =
      j.ψ.app J ((intervalComponents g).map i'
        (ZerothHomotopy.mk (⟨Φ x, hy⟩ : {y : Y // g y ∈ toOpens I'}))) := by
    calc
      _ = ((smoothing ε).obj (intervalComponents f)).map i'
          (ZerothHomotopy.mk (⟨Ψ (Φ x), hΨtarget⟩ :
            {z : X // f z ∈ toOpens (thicken ε I')})) := rfl
      _ = ((smoothing ε).obj (intervalComponents f)).map i' (j.ψ.app I'
          (ZerothHomotopy.mk (⟨Φ x, hy⟩ : {y : Y // g y ∈ toOpens I'}))) :=
        congrArg (((smoothing ε).obj (intervalComponents f)).map i') hΨclass
      _ = j.ψ.app J ((intervalComponents g).map i'
          (ZerothHomotopy.mk (⟨Φ x, hy⟩ : {y : Y // g y ∈ toOpens I'}))) :=
        (NatTrans.naturality_apply j.ψ i'
          (ZerothHomotopy.mk (⟨Φ x, hy⟩ : {y : Y // g y ∈ toOpens I'}))).symm
  have hsameClassAtJ :
      (intervalComponents g).map i'
        (ZerothHomotopy.mk (⟨Φ x, hy⟩ : {y : Y // g y ∈ toOpens I'})) =
      (intervalComponents g).map i
        (ZerothHomotopy.mk (⟨Φ x, hΦtarget⟩ :
          {y : Y // g y ∈ toOpens (thicken ε I)})) := by
    rw [intervalComponents_map_mk, intervalComponents_map_mk]
  let hincl : I ⟶ thicken ε J :=
    homOfLE ((le_thicken ε I).trans (i.le.trans (le_thicken ε J)))
  have hcomposite :
      j.ψ.app J ((intervalComponents g).map i
        (j.φ.app I (ZerothHomotopy.mk (⟨x, hx⟩ : {x : X // f x ∈ toOpens I})))) =
      (intervalComponents f).map hincl
        (ZerothHomotopy.mk (⟨x, hx⟩ : {x : X // f x ∈ toOpens I})) := by
    change (j.φ.app I ≫ (intervalComponents g).map i ≫ j.ψ.app J)
      (ZerothHomotopy.mk (⟨x, hx⟩ : {x : X // f x ∈ toOpens I})) = _
    rw [j.φ_map_ψ i]
  have hclass :
      (ZerothHomotopy.mk (⟨x, hxεJ⟩ :
        {x : X // f x ∈ toOpens (thicken ε J)}) :
        ZerothHomotopy {x : X // f x ∈ toOpens (thicken ε J)}) =
      ZerothHomotopy.mk (⟨Ψ (Φ x), hΨJ⟩ :
        {x : X // f x ∈ toOpens (thicken ε J)}) := by
    have hβ :
        j.ψ.app J ((intervalComponents g).map i
          (ZerothHomotopy.mk (⟨Φ x, hΦtarget⟩ :
            {y : Y // g y ∈ toOpens (thicken ε I)}))) =
        (ZerothHomotopy.mk (⟨x, hxεJ⟩ :
          {x : X // f x ∈ toOpens (thicken ε J)}) :
          ZerothHomotopy {x : X // f x ∈ toOpens (thicken ε J)}) := by
      have hmapx :
          (intervalComponents f).map hincl
            (ZerothHomotopy.mk (⟨x, hx⟩ : {x : X // f x ∈ toOpens I})) =
          ZerothHomotopy.mk (⟨x, hxεJ⟩ :
            {x : X // f x ∈ toOpens (thicken ε J)}) := by
        rw [intervalComponents_map_mk]
      have hΦmapped := congrArg ((intervalComponents g).map i) hΦclass
      exact (congrArg (j.ψ.app J) hΦmapped).trans (hcomposite.trans hmapx)
    exact ((congrArg (j.ψ.app J) hsameClassAtJ).trans hβ).symm.trans hΨnat.symm
  let γsub : Path (⟨x, hxεJ⟩ : {z : X // f z ∈ toOpens (thicken ε J)})
      (⟨Ψ (Φ x), hΨJ⟩ : {z : X // f z ∈ toOpens (thicken ε J)}) :=
    (Quotient.exact hclass).somePath
  refine ⟨γsub.map continuous_subtype_val, fun t => ?_⟩
  have hmem : f (γsub t).1 ∈ thicken ε J := by
    have hpathMem := (γsub t).2
    change f (γsub t).1 ∈ (toOpens (thicken ε J) : Set ℝ) at hpathMem
    change f (γsub t).1 ∈ (thicken ε J : Set ℝ)
    rw [← OpenInterval.coe_toOpens (thicken ε J)]
    exact hpathMem
  change |f (γsub t).1 - f x| ≤ (ε + σ) + (ε + σ)
  exact height_bound_of_mem_thickened_interval hI (by simpa [J] using hmem)

namespace HeightMapPair

/-- An interleaving of interval-component functors and continuous maps following its two
transformations within `σ` give a height-map pair at radius `ε + σ`. The pair uses exactly the
supplied maps, and both return paths stay within twice that radius of their starting heights. -/
noncomputable def ofInterleavingFollowers
    (j : Interleaving ε (intervalComponents f) (intervalComponents g))
    (Φ : C(X, Y)) (Ψ : C(Y, X))
    (hΦ : followsWithin j.φ Φ σ) (hΨ : followsWithin j.ψ Ψ σ) :
    HeightMapPair f g (ε + σ) where
  φ := Φ
  ψ := Ψ
  hφ x := followsWithin_height_bound hΦ x
  hψ y := followsWithin_height_bound hΨ y
  hψφ x := follower_return_path j Φ Ψ hΦ hΨ x
  hφψ y := follower_return_path j.symm Ψ Φ hΨ hΦ y

/-- The forward map of `ofInterleavingFollowers` is the supplied continuous map. -/
theorem ofInterleavingFollowers_φ
    (j : Interleaving ε (intervalComponents f) (intervalComponents g))
    (Φ : C(X, Y)) (Ψ : C(Y, X))
    (hΦ : followsWithin j.φ Φ σ) (hΨ : followsWithin j.ψ Ψ σ) :
    (ofInterleavingFollowers j Φ Ψ hΦ hΨ).φ = Φ := rfl

/-- The reverse map of `ofInterleavingFollowers` is the supplied continuous map. -/
theorem ofInterleavingFollowers_ψ
    (j : Interleaving ε (intervalComponents f) (intervalComponents g))
    (Φ : C(X, Y)) (Ψ : C(Y, X))
    (hΦ : followsWithin j.φ Φ σ) (hΨ : followsWithin j.ψ Ψ σ) :
    (ofInterleavingFollowers j Φ Ψ hΦ hΨ).ψ = Ψ := rfl

end HeightMapPair

end TDA.Reeb
