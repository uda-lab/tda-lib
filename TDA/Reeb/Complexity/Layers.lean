import Mathlib.Data.Rat.Cast.Order
import TDA.Reeb.GeometricInterleavingEquivalence
import TDA.Reeb.RGraphCosheafEquivalence

open TDA.Reeb CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity

/-- A rational list of `n + 1` strictly increasing levels. -/
structure Grid (n : ℕ) where
  /-- The rational height assigned to each level. -/
  q : Fin (n + 1) → ℚ
  /-- The rational heights increase strictly with the level index. -/
  increasing : StrictMono q

/-- Finite vertex and arc labels over a fixed list of levels and its gaps. -/
structure Layers (n : ℕ) where
  /-- The number of vertex labels at each level. -/
  verts : Fin (n + 1) → ℕ
  /-- The number of arc labels in each regular gap. -/
  arcs : Fin n → ℕ
  /-- The left endpoint label of each arc. -/
  left : ∀ e : Fin n, Fin (arcs e) → Fin (verts e.castSucc)
  /-- The right endpoint label of each arc. -/
  right : ∀ e : Fin n, Fin (arcs e) → Fin (verts e.succ)

variable {n : ℕ}

/-- The real critical values obtained by casting a rational `Grid` into `ℝ`. -/
noncomputable def Grid.real (g : Grid n) : CriticalValues n where
  value i := (g.q i : ℝ)
  strictMono := Rat.cast_strictMono.comp g.increasing

/-- The `i`th critical value of `g.real` is the rational level `g.q i`. -/
theorem Grid.real_value (g : Grid n) (i : Fin (n + 1)) : g.real.value i = (g.q i : ℝ) := rfl

/-- The finite incidence data of `Layers`, with `Fin` as the vertex and arc label types. -/
@[reducible] def Layers.data (L : Layers n) : FiniteReebData.{0} n where
  V i := Fin (L.verts i)
  E e := Fin (L.arcs e)
  finiteV _ := inferInstance
  finiteE _ := inferInstance
  left := L.left
  right := L.right

/-- `IsoYes g L N` means the realizations of `L` and `N` over the common real grid `g.real`
are isomorphic in the real slice category. -/
def IsoYes (g : Grid n) (L N : Layers n) : Prop :=
  Nonempty (RGraph.toOver g.real L.data ≅ RGraph.toOver g.real N.data)

/-- `ReebAt g L N ε` means the component cosheaves of `L` and `N` over `g.real` have an
interleaving at the specified nonnegative radius `ε`. -/
def ReebAt (g : Grid n) (L N : Layers n) (ε : ℝ≥0) : Prop :=
  Nonempty (Interleaving ε (L.data.toCosheaf g.real) (N.data.toCosheaf g.real))

/-- Isomorphism of the realizations over a common grid is equivalent to isomorphism of the
underlying finite incidence data. -/
theorem isoYes_iff (g : Grid n) (L N : Layers n) :
    IsoYes g L N ↔ Nonempty (L.data ≅ N.data) := by
  constructor
  · rintro ⟨i⟩
    exact ⟨(RGraph.realizationFullyFaithful g.real).preimageIso i⟩
  · rintro ⟨i⟩
    exact ⟨(RGraph.realizationFunctor g.real).mapIso i⟩

/-- Isomorphism over a common grid is equivalent to a finite-data hom whose vertex and arc
components are all bijections. -/
theorem isoYes_iff_bijective (g : Grid n) (L N : Layers n) :
    IsoYes g L N ↔ ∃ f : L.data.Hom N.data,
      (∀ i, Function.Bijective (f.v i)) ∧ (∀ e, Function.Bijective (f.e e)) := by
  rw [isoYes_iff]
  constructor
  · rintro ⟨i⟩
    refine ⟨i.hom, ?_, ?_⟩
    · intro j
      refine ⟨RGraph.v_injective_of_iso i j, ?_⟩
      intro y
      refine ⟨i.inv.v j y, ?_⟩
      have h := congrArg (fun f : N.data ⟶ N.data => f.v j) i.inv_hom_id
      exact congrFun h y
    · intro e
      refine ⟨RGraph.e_injective_of_iso i e, ?_⟩
      intro y
      refine ⟨i.inv.e e y, ?_⟩
      have h := congrArg (fun f : N.data ⟶ N.data => f.e e) i.inv_hom_id
      exact congrFun h y
  · rintro ⟨f, hv, he⟩
    refine ⟨
      { hom := f
        inv := FiniteReebData.Hom.inv f hv he
        hom_inv_id := FiniteReebData.Hom.comp_inv f hv he
        inv_hom_id := FiniteReebData.Hom.inv_comp f hv he }⟩

/-- A specified-radius cosheaf interleaving is equivalent to a geometric interleaving of the
realized graph objects at that same radius. -/
theorem reebAt_iff (g : Grid n) (L N : Layers n) (ε : ℝ≥0) :
    ReebAt g L N ε ↔ Nonempty (RGraph.GeometricInterleaving ε
      ((RGraph.toRGraph g.real).obj L.data) ((RGraph.toRGraph g.real).obj N.data)) := by
  unfold ReebAt
  have hL : (RGraph.cosheafFunctor.obj ((RGraph.toRGraph g.real).obj L.data)).obj =
      L.data.toCosheaf g.real := by
    rw [RGraph.cosheafFunctor_obj_obj]
    exact intervalComponentsOver_obj_toOver g.real L.data
  have hN : (RGraph.cosheafFunctor.obj ((RGraph.toRGraph g.real).obj N.data)).obj =
      N.data.toCosheaf g.real := by
    rw [RGraph.cosheafFunctor_obj_obj]
    exact intervalComponentsOver_obj_toOver g.real N.data
  rw [← hL, ← hN]
  exact (RGraph.GeometricInterleaving.nonempty_iff_cosheaf
    (ε := ε) (A := (RGraph.toRGraph g.real).obj L.data)
    (B := (RGraph.toRGraph g.real).obj N.data)).symm

end TDA.Reeb.Complexity
