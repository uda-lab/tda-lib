import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Convex.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.NatIso
import Mathlib.Basic.NNReal.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Sets.Opens

open Set CategoryTheory
open scoped NNReal Pointwise

namespace TDA.Reeb

structure OpenInterval where
  carrier : Set ℝ
  isOpen' : IsOpen carrier
  ordConnected' : carrier.OrdConnected

namespace OpenInterval

instance : SetLike OpenInterval ℝ :=
  ⟨OpenInterval.carrier, fun p q h => by cases p; cases q; congr⟩

instance : PartialOrder OpenInterval := .ofSetLike OpenInterval

theorem isOpen (I : OpenInterval) : IsOpen (I : Set ℝ) := I.isOpen'

theorem ordConnected (I : OpenInterval) : (I : Set ℝ).OrdConnected := I.ordConnected'

theorem le_iff_subset {I J : OpenInterval} : I ≤ J ↔ (I : Set ℝ) ⊆ J :=
  SetLike.coe_subset_coe.symm

def toOpens (I : OpenInterval) : TopologicalSpace.Opens ℝ := ⟨I, I.isOpen⟩

theorem toOpens_monotone : Monotone toOpens := fun _ _ h => le_iff_subset.1 h

def toOpensFunctor : OpenInterval ⥤ TopologicalSpace.Opens ℝ := toOpens_monotone.functor

def thickenSet (ε : ℝ≥0) (s : Set ℝ) : Set ℝ := s + Icc (-(ε : ℝ)) ε

theorem mem_thickenSet {ε : ℝ≥0} {s : Set ℝ} {x : ℝ} :
    x ∈ thickenSet ε s ↔ ∃ y ∈ s, |x - y| ≤ ε := by
  simp only [thickenSet, mem_add, mem_Icc, abs_le]
  constructor
  · rintro ⟨y, hy, t, ⟨ht₁, ht₂⟩, rfl⟩
    exact ⟨y, hy, by linarith, by linarith⟩
  · rintro ⟨y, hy, h₁, h₂⟩
    exact ⟨y, hy, x - y, ⟨h₁, h₂⟩, by ring⟩

theorem isOpen_thickenSet {s : Set ℝ} (hs : IsOpen s) (ε : ℝ≥0) : IsOpen (thickenSet ε s) :=
  hs.add_right

theorem ordConnected_thickenSet {s : Set ℝ} (hs : s.OrdConnected) (ε : ℝ≥0) :
    (thickenSet ε s).OrdConnected :=
  convex_iff_ordConnected.1 ((convex_iff_ordConnected.2 hs).add (convex_Icc _ _))

def thicken (ε : ℝ≥0) (I : OpenInterval) : OpenInterval :=
  ⟨thickenSet ε I, isOpen_thickenSet I.isOpen ε, ordConnected_thickenSet I.ordConnected ε⟩

@[simp] theorem coe_thicken (ε : ℝ≥0) (I : OpenInterval) :
    (thicken ε I : Set ℝ) = (I : Set ℝ) + Icc (-(ε : ℝ)) ε := rfl

theorem mem_thicken {ε : ℝ≥0} {I : OpenInterval} {x : ℝ} :
    x ∈ thicken ε I ↔ ∃ y ∈ I, |x - y| ≤ ε := mem_thickenSet

theorem le_thicken (ε : ℝ≥0) (I : OpenInterval) : I ≤ thicken ε I := fun x hx =>
  mem_thicken.2 ⟨x, hx, by simp⟩

theorem thicken_mono {ε : ℝ≥0} {I J : OpenInterval} (h : I ≤ J) : thicken ε I ≤ thicken ε J :=
  fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_thicken.1 hx
    exact mem_thicken.2 ⟨y, h hy, hxy⟩

theorem thicken_monotone (ε : ℝ≥0) : Monotone (thicken ε) := fun _ _ h => thicken_mono h

theorem thicken_thicken (ε δ : ℝ≥0) (I : OpenInterval) :
    thicken ε (thicken δ I) = thicken (ε + δ) I := by
  apply SetLike.coe_injective
  simp only [coe_thicken, add_assoc,
    Set.Icc_add_Icc (by simp : -(δ : ℝ) ≤ δ) (by simp : -(ε : ℝ) ≤ ε)]
  congr 2 <;> push_cast <;> ring

theorem thicken_thicken' (ε δ : ℝ≥0) (I : OpenInterval) :
    thicken δ (thicken ε I) = thicken (ε + δ) I := by
  rw [thicken_thicken, add_comm]

def thickenFunctor (ε : ℝ≥0) : OpenInterval ⥤ OpenInterval := (thicken_monotone ε).functor

def thickenUnit (ε : ℝ≥0) : 𝟭 OpenInterval ⟶ thickenFunctor ε where
  app I := homOfLE (le_thicken ε I)

def thickenCompIso (ε δ : ℝ≥0) :
    thickenFunctor ε ⋙ thickenFunctor δ ≅ thickenFunctor (ε + δ) :=
  NatIso.ofComponents (fun I => eqToIso (thicken_thicken' ε δ I))

end OpenInterval

end TDA.Reeb
