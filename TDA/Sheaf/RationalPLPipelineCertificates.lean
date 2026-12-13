import TDA.Sheaf.AlternatingRecovery

/-!
# Small rank certificates for alternating paths

Suppose each vertex has at most two coordinates. Allow identity arrows, the diagonal
column from one to two coordinates and the first projection from two to one, as well as
maps through zero. On every span, the smallest dimension is the crossing rank. The
diagonal and projection provide the compatible cone and cocone at a minimum vertex.
-/

set_option autoImplicit false

namespace TDA.Sheaf.RationalPLPipeline

open CategoryTheory AlternatingDiagram AlternatingDiagram.Recovery TDA.Persistence
open TDA.Persistence.Reduction.FiniteInput

local notation "F" => ZMod 2
variable {m : ℕ} {o : Fin m → Bool}

/-- Dimension vector and matrices in edge order, with target rows and source columns. -/
def restrictions (A : PathData o) : List ℕ × List (List (List F)) :=
  (List.ofFn A.dim, List.ofFn fun a : Fin m =>
    List.ofFn fun i => List.ofFn fun j => A.mat (x := src o a) (y := tgt o a) ⟨a, rfl, rfl⟩ i j)

private theorem restrictions_injective : Function.Injective (restrictions (o := o)) := by
  rintro ⟨d, f⟩ ⟨d', g⟩ h
  obtain ⟨hd, hm⟩ := Prod.mk.inj h
  have he : d = d' := List.ofFn_injective hd
  subst d'
  suffices @f = @g by cases this; rfl
  funext i j e
  obtain ⟨a, rfl, rfl⟩ := e
  have hr := List.ofFn_injective (congrFun (List.ofFn_injective hm) a)
  exact Matrix.ext fun r c => congrFun (List.ofFn_injective (congrFun hr r)) c

/-- The full rank table, with row and column indices inclusive and lower entries zero. -/
def ranks (A : PathData o) : List (List ℕ) :=
  List.ofFn fun i => List.ofFn (imageRank (rankTable A) i)

private def block (b a : ℕ) : Matrix (Fin b) (Fin a) F :=
  Matrix.of fun i j => if a = 1 ∨ i.val = j.val then 1 else 0

private def dims (m : ℕ) (ds : List ℕ) (i : Fin (m + 1)) := ds[i.val]?.getD 0

/-- Read one dimension per vertex in path order, padding short lists with zeros and
ignoring entries beyond the last vertex. A one-dimensional source maps diagonally.
Other arrows retain the common initial coordinates and zero-fill the rest. -/
def standard (o : Fin m → Bool) (ds : List ℕ) : PathData o where
  dim := dims m ds
  mat _ := block _ _

private theorem block_comp (r a b : ℕ) (hra : r ≤ a) (hrb : r ≤ b)
    (ha : a ≤ 2) (hb : b ≤ 2) :
    block b a * block a r = block b r ∧ block r b * block b a = block r a := by
  have h : ∀ r a b : Fin 3, r ≤ a → r ≤ b →
      block b a * block a r = block b r ∧ block r b * block b a = block r a := by
    decide +kernel
  exact h ⟨r, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ hra hrb

private theorem block_id (r : ℕ) : (block r r).mulVecLin = LinearMap.id := by
  have h : block r r = 1 := by
    ext i j
    rw [Matrix.one_apply]
    simp only [block, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  rw [h, Matrix.mulVecLin_one]

private theorem minimum_rank (ds : List ℕ) (J : FiniteInterval (m + 1))
    (v : PathData.Point (PathData.left J) (PathData.right J))
    (small : ∀ i, dims m ds i ≤ 2)
    (least : ∀ t : PathData.Point (PathData.left J) (PathData.right J),
      dims m ds v.val ≤ dims m ds t.val) :
    rho (standard o ds) J = dims m ds v.val := by
  let A := standard o ds
  let r := dims m ds v.val
  let P := ModuleCat.of F (Fin r → F)
  let u (t : PathData.Point (PathData.left J) (PathData.right J)) :
      P ⟶ A.model.obj (vtx o t.val) := ModuleCat.ofHom (block (A.dim t.val) r).mulVecLin
  let w (t : PathData.Point (PathData.left J) (PathData.right J)) :
      A.model.obj (vtx o t.val) ⟶ P := ModuleCat.ofHom (block r (A.dim t.val)).mulVecLin
  rw [rho_eq_crossRank _ J v]
  refine (crossRank_of_split A.model v u w ?_ ?_ ?_ ?_).trans ?_
  · intro i j e
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, A.model_map_gen]
    exact (Matrix.mulVecLin_mul _ _).symm.trans (congrArg Matrix.mulVecLin
      (block_comp _ _ _ (least i) (least j) (small _) (small _)).1)
  · intro i j e
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, A.model_map_gen]
    exact (Matrix.mulVecLin_mul _ _).symm.trans (congrArg Matrix.mulVecLin
      (block_comp _ _ _ (least i) (least j) (small _) (small _)).2)
  · change Function.Surjective (block r r).mulVecLin
    rw [block_id]
    exact Function.surjective_id
  · change Function.Injective (block r r).mulVecLin
    rw [block_id]
    exact Function.injective_id
  · change Module.finrank F (Fin r → F) = r
    rw [Module.finrank_pi, Fintype.card_fin]

private def entries (m : ℕ) (ts : List (List ℕ)) (i j : Fin (m + 1)) :=
  ((ts[i.val]?.getD [])[j.val]?).getD 0

/-- Read dimensions as in `standard` and check that each is at most two. Verify that the
proposed table has the span minima on and above the diagonal and zeros below it. -/
def checks (m : ℕ) (ds : List ℕ) (ts : List (List ℕ)) : Prop :=
  (∀ i, dims m ds i ≤ 2) ∧
  (List.ofFn fun i => List.ofFn (entries m ts i)) = ts ∧
  ∀ i j : Fin (m + 1), if i ≤ j then
    (∃ k, i ≤ k ∧ k ≤ j ∧ dims m ds k = entries m ts i j) ∧
    (∀ k, i ≤ k → k ≤ j → entries m ts i j ≤ dims m ds k)
  else entries m ts i j = 0

instance (m : ℕ) (ds : List ℕ) (ts : List (List ℕ)) : Decidable (checks m ds ts) := by
  unfold checks
  infer_instance

/-- A matching dimension vector and all oriented matrix entries certify the rank table
of a path against a checked table of span minima. -/
theorem ranks_of_restrictions (A : PathData o) (ds : List ℕ) (ts : List (List ℕ))
    (ha : restrictions A = restrictions (standard o ds)) (ht : checks m ds ts) :
    ranks A = ts := by
  rw [restrictions_injective ha]
  obtain ⟨small, shape, cells⟩ := ht
  refine Eq.trans ?_ shape
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  rw [rankTable_apply]
  specialize cells i j
  split_ifs with h
  · rw [ite_eq_left h] at cells
    obtain ⟨⟨k, hik, hkj, hk⟩, lower⟩ := cells
    let J : FiniteInterval (m + 1) := ⟨i.val, j.val + 1, Nat.lt_succ_of_le h, j.isLt⟩
    let v := PathData.atPoint J k ⟨hik, Nat.lt_succ_of_le hkj⟩
    refine (minimum_rank (o := o) ds J v small ?_).trans hk
    intro t
    change dims m ds k ≤ _
    rw [hk]
    exact lower _ t.property.1 t.property.2
  · rw [ite_eq_right h] at cells
    exact cells.symm

end TDA.Sheaf.RationalPLPipeline
