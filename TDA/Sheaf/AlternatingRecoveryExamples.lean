import TDA.Sheaf.AlternatingRecovery
import TDA.Sheaf.RealStratification

/-!
# Multiplicity and boundary checks for alternating barcode recovery
-/

set_option autoImplicit false

namespace TDA.Sheaf.AlternatingDiagram.Recovery

open CategoryTheory TDA.Persistence
open TDA.Persistence.Reduction.FiniteInput

local notation "F" => ZMod 2

/-- Two dimensions at the unique vertex. -/
def twice : PathData (fwd 0) where
  dim _ := 2
  mat _ := 0

/-- The unique bar on one vertex. -/
def onlyBar : FiniteInterval 1 := singletonInterval (n := 0) 0

/-- Both boundary guards apply to the same singleton, which occurs twice. -/
theorem twice_recovery : rho twice onlyBar = 2 ∧ delta twice onlyBar = 2 ∧
    recover twice = [onlyBar, onlyBar] := by
  decide +kernel

/-- The span with both arrows leaving vertex one. -/
def spanO : Fin 2 → Bool := RealStratification.orient 1

private def block (r c : ℕ) : Matrix (Fin r) (Fin c) F :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

/-- Two common coordinates and one additional coordinate at each end of the span. -/
def zig : PathData spanO where
  dim i := if i = 1 then 2 else 3
  mat _ := block _ _

/-- The full span. -/
def allThree : FiniteInterval 3 := ⟨0, 3, by decide, by decide⟩

/-- A singleton bar at any vertex of the span. -/
def single (i : Fin 3) : FiniteInterval 3 := singletonInterval (n := 2) i

private theorem extend (x y : Fin 3) (h : Arrow spanO x y) :
    block (zig.dim y) (zig.dim x) * block (zig.dim x) 2 = block (zig.dim y) 2 := by
  revert x y
  decide +kernel

private theorem project (x y : Fin 3) (h : Arrow spanO x y) :
    block 2 (zig.dim y) * block (zig.dim y) (zig.dim x) = block 2 (zig.dim x) := by
  revert x y
  decide +kernel

private theorem center : (block 2 2).mulVecLin = LinearMap.id := by
  rw [show block 2 2 = 1 by decide +kernel, Matrix.mulVecLin_one]

private theorem through_center (J : FiniteInterval 3) (h : J.alive 1) : rho zig J = 2 := by
  let v := PathData.atPoint J 1 h
  let P := ModuleCat.of F (Fin 2 → F)
  let u (t : PathData.Point (PathData.left J) (PathData.right J)) :
      P ⟶ zig.model.obj (vtx spanO t.val) := ModuleCat.ofHom (block (zig.dim t.val) 2).mulVecLin
  let w (t : PathData.Point (PathData.left J) (PathData.right J)) :
      zig.model.obj (vtx spanO t.val) ⟶ P := ModuleCat.ofHom (block 2 (zig.dim t.val)).mulVecLin
  rw [rho_eq_crossRank zig J v]
  refine (crossRank_of_split zig.model v u w ?_ ?_ ?_ ?_).trans ?_
  · intro x y a
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, zig.model_map_gen]
    exact (Matrix.mulVecLin_mul _ _).symm.trans (congrArg Matrix.mulVecLin (extend _ _ a))
  · intro x y a
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, zig.model_map_gen]
    exact (Matrix.mulVecLin_mul _ _).symm.trans (congrArg Matrix.mulVecLin (project _ _ a))
  · change Function.Surjective (block 2 2).mulVecLin
    rw [center]
    exact Function.surjective_id
  · change Function.Injective (block 2 2).mulVecLin
    rw [center]
    exact Function.injective_id
  · change Module.finrank F (Fin 2 → F) = 2
    rw [Module.finrank_pi, Fintype.card_fin]

/-- The ranks of all six nonempty intervals of the span. -/
theorem span_ranks : rho zig (single 0) = 3 ∧ rho zig (single 1) = 2 ∧
    rho zig (single 2) = 3 ∧ rho zig ⟨0, 2, by decide, by decide⟩ = 2 ∧
    rho zig ⟨1, 3, by decide, by decide⟩ = 2 ∧ rho zig allThree = 2 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    through_center _ (by decide), through_center _ (by decide), through_center _ (by decide)⟩

private theorem table : rankTable zig = Vector.ofFn fun i => Vector.ofFn fun j =>
    if i ≤ j then (if i = j then zig.dim i else 2) else 0 := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn]
  suffices ∀ x y : Fin 3, imageRank (rankTable zig) x y =
      if x ≤ y then (if x = y then zig.dim x else 2) else 0 from
    this ⟨i, hi⟩ ⟨j, hj⟩
  intro s t
  rw [rankTable_apply]
  split_ifs with h e
  · subst t
    change rho zig (single s) = zig.dim s
    fin_cases s
    · exact span_ranks.1
    · exact span_ranks.2.1
    · exact span_ranks.2.2.1
  · apply through_center
    change s.val ≤ 1 ∧ 1 < t.val + 1
    omega
  · rfl

/-- Signed inversion recovers the two extreme singletons and both full copies. -/
theorem span_multiplicities : delta zig (single 0) = 1 ∧ delta zig (single 1) = 0 ∧
    delta zig (single 2) = 1 ∧ delta zig allThree = 2 := by
  simp only [delta, table]
  decide +kernel

/-- The executed list has the same occurrences as the library barcode. -/
theorem span_recovery : (recover zig : Multiset (FiniteInterval 3)) = barcode zig.model ∧
    recover zig = [single 0, allThree, allThree, single 2] := by
  refine ⟨recover_ok zig, ?_⟩
  rw [recover, table]
  decide +kernel

private theorem no_path (i j : Fin 3) (hi : i ≠ 1) (hij : i ≠ j) :
    IsEmpty (vtx spanO i ⟶ vtx spanO j) := by
  have stay {x : Paths (Vertex spanO)} (f : vtx spanO i ⟶ x) : x = vtx spanO i := by
    induction f using Paths.induction_fixed_source with
    | id => rfl
    | @comp u v p q ih =>
      change u = (i : Vertex spanO) at ih
      subst u
      have ha := (RealStratification.arrow_orient_iff (m := 1)).mp q.down
      change i.val % 2 = 1 ∧ _ at ha
      omega
  exact ⟨fun f => hij (congrArg (fun x : Paths (Vertex spanO) => (x : Fin 3)) (stay f).symm)⟩

/-- The full comparison has rank two even though neither endpoint reaches the other. -/
theorem span_no_path : IsEmpty (vtx spanO 0 ⟶ vtx spanO 2) ∧
    IsEmpty (vtx spanO 2 ⟶ vtx spanO 0) ∧ rho zig allThree = 2 :=
  ⟨no_path _ _ (by decide) (by decide), no_path _ _ (by decide) (by decide),
    through_center _ (by decide)⟩

end TDA.Sheaf.AlternatingDiagram.Recovery
