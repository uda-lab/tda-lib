import ComparatorChallenge.ReferenceReebQuotientComparison
import Mathlib.Basic.NNReal.Basic
import Mathlib.Topology.Algebra.Ring.Real

open Set Topology CategoryTheory
open scoped NNReal

universe u v

namespace TDA.Reeb.GeometricThickening

noncomputable section

abbrev Band (ε : ℝ≥0) : Set ℝ := Icc (-(ε : ℝ)) ε

section Space

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def height (f : C(X, ℝ)) (ε : ℝ≥0) : C(X × Band ε, ℝ) where
  toFun z := f z.1 + z.2
  continuous_toFun := (f.continuous.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)

@[simp] theorem height_apply (f : C(X, ℝ)) (ε : ℝ≥0) (z : X × Band ε) :
    height f ε z = f z.1 + z.2 := rfl

def map (g : C(X, Y)) (ε : ℝ≥0) : C(X × Band ε, Y × Band ε) where
  toFun z := (g z.1, z.2)
  continuous_toFun := (g.continuous.comp continuous_fst).prodMk continuous_snd

@[simp] theorem map_apply (g : C(X, Y)) (ε : ℝ≥0) (z : X × Band ε) :
    map g ε z = (g z.1, z.2) := rfl

theorem height_map {f : C(X, ℝ)} {h : C(Y, ℝ)} (g : C(X, Y)) (comm : ∀ x, h (g x) = f x)
    (ε : ℝ≥0) (z : X × Band ε) : height h ε (map g ε z) = height f ε z := by
  simp [comm]

end Space

def functor (ε : ℝ≥0) : Over (TopCat.of ℝ) ⥤ Over (TopCat.of ℝ) where
  obj A := Over.mk (TopCat.ofHom (height (overBaseMap A) ε))
  map {A B} φ := Over.homMk (TopCat.ofHom (map φ.left.hom ε))
    (by ext z; exact height_map φ.left.hom (overBaseMap_comm φ) ε z)
  map_id A := by ext z; rfl
  map_comp φ ψ := by ext z; rfl

end

end TDA.Reeb.GeometricThickening
