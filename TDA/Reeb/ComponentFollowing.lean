import TDA.Reeb.IntervalComponents
import TDA.Reeb.Perturbation
import TDA.Reeb.Smoothing

/-!
# Maps following interval-component transformations

For continuous heights on topological spaces in one universe, `followsWithin` records both
the height neighbourhood and the path-component class of a map's value. The interval is open,
contains the source height, and lies in its closed `σ`-neighbourhood; the target value lies in
the `ε`-thickening of that interval and represents the image under the natural transformation.
-/

open CategoryTheory TDA.Topology
open scoped NNReal

universe u

namespace TDA.Reeb

open OpenInterval

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {f : C(X, ℝ)} {g : C(Y, ℝ)} {ε : ℝ≥0}

/-- A map follows a natural transformation within `σ` when each source point has an open
interval around its height, contained in the closed `σ`-neighbourhood, on which the target value
represents the transformed path component. -/
def followsWithin
    (α : intervalComponents f ⟶ (smoothing ε).obj (intervalComponents g))
    (Φ : X → Y) (σ : ℝ≥0) : Prop :=
  ∀ x, ∃ I : OpenInterval, ∃ hx : f x ∈ toOpens I,
    (∀ s, s ∈ I → |s - f x| ≤ σ) ∧
    ∃ hy : g (Φ x) ∈ toOpens (thicken ε I),
      (ZerothHomotopy.mk (⟨Φ x, hy⟩ :
        {y : Y // g y ∈ toOpens (thicken ε I)}) :
        ZerothHomotopy {y : Y // g y ∈ toOpens (thicken ε I)}) =
      α.app I (ZerothHomotopy.mk (⟨x, hx⟩ : {x : X // f x ∈ toOpens I}))

/-- Following within a radius implies following within every larger radius. -/
theorem followsWithin_mono {α : intervalComponents f ⟶ (smoothing ε).obj (intervalComponents g)}
    {Φ : X → Y} {σ τ : ℝ≥0} (h : followsWithin α Φ σ) (hστ : σ ≤ τ) :
    followsWithin α Φ τ := by
  intro x
  obtain ⟨I, hx, hI, hy, hα⟩ := h x
  refine ⟨I, hx, ?_, hy, hα⟩
  intro s hs
  exact (hI s hs).trans (by exact_mod_cast hστ)

/-- A map following a component transformation within `σ` changes height by at most
`ε + σ`. -/
theorem followsWithin_height_bound
    {α : intervalComponents f ⟶ (smoothing ε).obj (intervalComponents g)}
    {Φ : X → Y} {σ : ℝ≥0} (h : followsWithin α Φ σ) (x : X) :
    |g (Φ x) - f x| ≤ ε + σ := by
  obtain ⟨I, hx, hI, hy, hα⟩ := h x
  obtain ⟨t, ht, htg⟩ := mem_thicken.mp hy
  calc
    |g (Φ x) - f x| = |(g (Φ x) - t) + (t - f x)| := by ring_nf
    _ ≤ |g (Φ x) - t| + |t - f x| := abs_add_le _ _
    _ ≤ ε + σ := add_le_add htg (hI t ht)

end TDA.Reeb
