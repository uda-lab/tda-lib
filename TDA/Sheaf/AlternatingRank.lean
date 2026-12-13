import TDA.Sheaf.AlternatingDiagram
import TDA.Sheaf.KernelQuotientRank

/-!
# Limit-to-colimit rank on a closed interval of an oriented path

Use the product of the vertex spaces also as their finite direct sum. Each internal
arrow contributes its target space to the equations and its source space to the
relations. The kernel and quotient realize the limit and colimit of the restricted
diagram. Their comparison through any vertex has an executable block rank formula.
-/

set_option autoImplicit false

namespace TDA.Sheaf.AlternatingDiagram

open CategoryTheory Limits KernelQuotient
open LinearMap (ker range)

local notation "F" => ZMod 2

variable {n : ℕ} {o : Fin n → Bool}

/-- A matrix on each generating arrow, with target rows and source columns. -/
structure PathData (o : Fin n → Bool) where
  dim : Fin (n + 1) → ℕ
  mat : ∀ {x y}, Arrow o x y → Matrix (Fin (dim y)) (Fin (dim x)) F

namespace PathData

variable (A : PathData o) {i j : Fin (n + 1)}

/-- The path diagram presented by the matrices. -/
noncomputable def model : Diagram F o :=
  ofArrows (fun x => ModuleCat.of F (Fin (A.dim x) → F))
    (fun h => ModuleCat.ofHom (A.mat h).mulVecLin)

instance finiteDimensional_model (X : Paths (Vertex o)) : FiniteDimensional F (A.model.obj X) :=
  inferInstanceAs (FiniteDimensional F (Fin (A.dim X) → F))

/-- The diagram acts by the given matrix on each generating arrow. -/
theorem model_map_gen {x y} (h : Arrow o x y) :
    (A.model.map (gen h)).hom = (A.mat h).mulVecLin := by
  exact congrArg (fun g => g.hom) (ofArrows_map_gen
    (fun x => ModuleCat.of F (Fin (A.dim x) → F))
    (fun h => ModuleCat.ofHom (A.mat h).mulVecLin) h)

/-- Vertices in the closed interval, with the original numbering. -/
abbrev Point (i j : Fin (n + 1)) := {x // i ≤ x ∧ x ≤ j}

/-- The quiver induced by `o` on the closed interval. -/
def Node (_o : Fin n → Bool) (i j : Fin (n + 1)) := Point i j

instance (o : Fin n → Bool) (i j : Fin (n + 1)) : Quiver (Node o i j) :=
  ⟨fun x y => PLift (Arrow o (x : Point i j).val (y : Point i j).val)⟩

/-- A vertex as an object of the restricted path category. -/
def node (o : Fin n → Bool) (v : Point i j) : Paths (Node o i j) := v

/-- Include paths using only the arrows inside the interval. -/
def inclusion (o : Fin n → Bool) (i j : Fin (n + 1)) :
    Paths (Node o i j) ⥤ Paths (Vertex o) :=
  Paths.lift { obj := fun x => vtx o (x : Point i j).val
               map := fun h => gen h.down }

/-- Restriction to the path on the closed interval. -/
abbrev restrict (M : Diagram F o) (i j : Fin (n + 1)) := inclusion o i j ⋙ M

/-- Ordered source and target pairs internal to the interval. -/
abbrev Edge (o : Fin n → Bool) (i j : Fin (n + 1)) :=
  {a : Point i j × Point i j // Arrow o a.1.val a.2.val}

/-- Coordinate space of a vertex. -/
abbrev Space (v : Point i j) := Fin (A.dim v.val) → F

private def action {x y} (h : Arrow o x y) : (Fin (A.dim x) → F) →ₗ[F] Fin (A.dim y) → F where
  toFun := (A.mat h).mulVec
  map_add' := Matrix.mulVec_add _
  map_smul' := Matrix.mulVec_smul _

/-- For each internal arrow subtract the mapped source vector from its target. -/
def delta (i j : Fin (n + 1)) :
    (∀ v : Point i j, A.Space v) →ₗ[F] ∀ a : Edge o i j, A.Space a.val.2 :=
  LinearMap.pi fun a => LinearMap.proj (R := F) (φ := A.Space) a.val.2 -
    (A.action a.property).comp (LinearMap.proj (R := F) (φ := A.Space) a.val.1)

private def relation (a : Edge o i j) :
    A.Space a.val.1 →ₗ[F] ∀ v : Point i j, A.Space v :=
  LinearMap.single F A.Space a.val.1 -
    (LinearMap.single F A.Space a.val.2).comp (A.action a.property)

/-- Sum the relations identifying each source vector with its image in the target summand. -/
def beta (i j : Fin (n + 1)) :
    (∀ a : Edge o i j, A.Space a.val.1) →ₗ[F] ∀ v : Point i j, A.Space v :=
  LinearMap.lsum F _ F A.relation

/-- Projection onto the selected vertex followed by inclusion into the sum. -/
def select (v : Point i j) : (∀ x : Point i j, A.Space x) →ₗ[F] ∀ x : Point i j, A.Space x :=
  (LinearMap.single F A.Space v).comp (LinearMap.proj v)

private def coords {ι : Type} (f : ι → Point i j) :
    ((Σ x, Fin (A.dim (f x).val)) → F) ≃ₗ[F] ∀ x, A.Space (f x) :=
  LinearEquiv.piCurry F (fun x (_ : Fin (A.dim (f x).val)) => F)

/-- Equation matrix with one row per target coordinate of each internal arrow. -/
def D (i j : Fin (n + 1)) :=
  matrixOf (A.coords (id : Point i j → _)) (A.coords fun a : Edge o i j => a.val.2) (A.delta i j)

/-- Relation matrix with one column per source coordinate of each internal arrow. -/
def B (i j : Fin (n + 1)) :=
  matrixOf (A.coords fun a : Edge o i j => a.val.1) (A.coords id) (A.beta i j)

/-- Diagonal matrix retaining just the coordinates at `v`. -/
def E (v : Point i j) :=
  matrixOf (A.coords (id : Point i j → _)) (A.coords id) (A.select v)

/-- Exhaustive reference calculation for small diagrams and a vertex in the interval. -/
def rankThrough (v : Point i j) : ℕ :=
  execRank (Matrix.fromBlocks (A.D i j) 0 (A.E v) (A.B i j)) -
    execRank (A.D i j) - execRank (A.B i j)

/-- Exhaustive reference rank on a nonempty closed interval of a small diagram.
The block rank enumerates all vectors of vertex and arrow-source coordinates. -/
def rank (i j : Fin (n + 1)) (h : i ≤ j) : ℕ :=
  A.rankThrough (i := i) (j := j) ⟨i, le_rfl, h⟩

/-- A generating arrow in the restricted path category. -/
def step {x y : Point i j} (h : Arrow o x.val y.val) : node o x ⟶ node o y :=
  (Paths.of (Node o i j)).map (X := x) (Y := y) ⟨h⟩

/-- The restriction retains the original generating morphisms. -/
theorem inclusion_step {x y : Point i j} (h : Arrow o x.val y.val) :
    (inclusion o i j).map (step h) = gen h :=
  Paths.lift_toPath _ _

private theorem map_step {x y : Point i j} (h : Arrow o x.val y.val) :
    (restrict A.model i j).map (step h) = ModuleCat.ofHom (A.action h) := by
  rw [Functor.comp_map, inclusion_step]
  exact ModuleCat.hom_ext (A.model_map_gen h)

private theorem adjacent_eq {M : Diagram F o} (C : Cone (restrict M i j))
    (L : Cocone (restrict M i j)) {x y : Point i j} (h : Arrow o x.val y.val) :
    C.π.app (node o x) ≫ L.ι.app (node o x) = C.π.app (node o y) ≫ L.ι.app (node o y) := by
  rw [← L.w (step h), ← Category.assoc, C.w]

/-- For any cone and cocone, the composite is constant along the closed interval. -/
theorem comparison_eq {M : Diagram F o} (C : Cone (restrict M i j))
    (L : Cocone (restrict M i j)) (v t : Point i j) :
    C.π.app (node o v) ≫ L.ι.app (node o v) = C.π.app (node o t) ≫ L.ι.app (node o t) := by
  let first : Point i j := ⟨i, le_rfl, v.property.1.trans v.property.2⟩
  have walk (k : ℕ) (lo : i.val ≤ k) (hi : k ≤ j.val) :
      C.π.app (node o first) ≫ L.ι.app (node o first) =
        C.π.app (node o (i := i) (j := j) ⟨⟨k, by omega⟩, lo, hi⟩) ≫
          L.ι.app (node o (i := i) (j := j) ⟨⟨k, by omega⟩, lo, hi⟩) := by
    induction k, lo using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      let x : Point i j := ⟨⟨k, by omega⟩, hk, Nat.le_of_succ_le hi⟩
      let y : Point i j := ⟨⟨k+1, by omega⟩, Nat.le.step hk, hi⟩
      refine (ih (by omega)).trans ?_
      rcases arrow_or_arrow o (i := x.val) (j := y.val) (Or.inl rfl) with h | h
      · exact adjacent_eq C L h
      · exact (adjacent_eq C L h).symm
  exact (walk v.val.val v.property.1 v.property.2).symm.trans
    (walk t.val.val t.property.1 t.property.2)

noncomputable section

private def projection (v : Point i j) :
    ModuleCat.of F (ker (A.delta i j)) ⟶ (restrict A.model i j).obj (node o v) :=
  ModuleCat.ofHom ((LinearMap.proj v).comp (ker (A.delta i j)).subtype)

private theorem projection_step {x y : Point i j} (h : Arrow o x.val y.val) :
    A.projection x ≫ (restrict A.model i j).map (step h) = A.projection y := by
  rw [map_step]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact (sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp z.property)
    (⟨(x, y), h⟩ : Edge o i j))).symm

/-- The cone of compatible tuples on the interval. -/
def cone (i j : Fin (n + 1)) : Cone (restrict A.model i j) where
  pt := ModuleCat.of F (ker (A.delta i j))
  π :=
    { app := fun v => A.projection (v : Point i j)
      naturality := by
        intro x y f
        erw [Functor.const_obj_map, Category.id_comp]
        induction f using Paths.induction with
        | id => erw [CategoryTheory.Functor.map_id, Category.comp_id]
        | comp p q ih =>
          erw [Functor.map_comp, ← Category.assoc, ← ih]
          exact (A.projection_step q.down).symm }

private def assemble (C : Cone (restrict A.model i j)) :
    C.pt →ₗ[F] ker (A.delta i j) :=
  (LinearMap.pi (φ := A.Space) fun v : Point i j =>
    (C.π.app (node o v)).hom).codRestrict _ fun z => by
      rw [LinearMap.mem_ker]
      funext a
      have h := C.w (step (x := a.val.1) (y := a.val.2) a.property)
      rw [map_step] at h
      exact sub_eq_zero.mpr (congrArg (fun f => f.hom z) h).symm

/-- Every cone factors uniquely through the projections of the kernel. -/
def isLimit (i j : Fin (n + 1)) : IsLimit (A.cone i j) where
  lift C := ModuleCat.ofHom (A.assemble C)
  fac _ _ := rfl
  uniq C m hm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext v
    exact congrArg (fun f => f.hom x) (hm (node o v))

private def injection (v : Point i j) :
    (restrict A.model i j).obj (node o v) ⟶
      ModuleCat.of F ((∀ x : Point i j, A.Space x) ⧸ range (A.beta i j)) :=
  ModuleCat.ofHom ((range (A.beta i j)).mkQ.comp (LinearMap.single F A.Space v))

private theorem injection_step {x y : Point i j} (h : Arrow o x.val y.val) :
    (restrict A.model i j).map (step h) ≫ A.injection y = A.injection x := by
  rw [map_step]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  symm
  apply (Submodule.Quotient.eq (range (A.beta i j))).mpr
  let a : Edge o i j := ⟨(x, y), h⟩
  exact ⟨Pi.single a z, LinearMap.lsum_piSingle F _ F A.relation a z⟩

/-- The cocone of vertex inclusions modulo all arrow relations. -/
def cocone (i j : Fin (n + 1)) : Cocone (restrict A.model i j) where
  pt := ModuleCat.of F ((∀ v : Point i j, A.Space v) ⧸ range (A.beta i j))
  ι :=
    { app := fun v => A.injection (v : Point i j)
      naturality := by
        intro x y f
        erw [Functor.const_obj_map, Category.comp_id]
        induction f using Paths.induction with
        | id => erw [CategoryTheory.Functor.map_id, Category.id_comp]
        | comp p q ih =>
          erw [Functor.map_comp, Category.assoc, A.injection_step q.down]
          exact ih }

private def total (C : Cocone (restrict A.model i j)) :
    (∀ v : Point i j, A.Space v) →ₗ[F] C.pt :=
  LinearMap.lsum F A.Space F fun v => (C.ι.app (node o v)).hom

private theorem total_single (C : Cocone (restrict A.model i j)) (v : Point i j)
    (x : A.Space v) :
    A.total C (Pi.single v x) = (C.ι.app (node o v)).hom x := by
  unfold total
  erw [LinearMap.lsum_piSingle]
  rfl

private theorem relations_le (C : Cocone (restrict A.model i j)) :
    range (A.beta i j) ≤ ker (A.total C) := by
  rw [LinearMap.range_le_ker_iff]
  apply LinearMap.pi_ext
  intro a z
  rw [LinearMap.comp_apply, beta, LinearMap.lsum_piSingle, relation, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.single_apply, LinearMap.single_apply, map_sub,
    total_single, total_single, LinearMap.zero_apply, sub_eq_zero]
  have h := C.w (step (x := a.val.1) (y := a.val.2) a.property)
  rw [map_step] at h
  exact (congrArg (fun f => f.hom z) h).symm

/-- Every cocone descends uniquely through the quotient by the relations. -/
def isColimit (i j : Fin (n + 1)) : IsColimit (A.cocone i j) where
  desc C := ModuleCat.ofHom ((range (A.beta i j)).liftQ (A.total C) (A.relations_le C))
  fac C v := ModuleCat.hom_ext (LinearMap.ext (A.total_single C (v : Point i j)))
  uniq C m hm := by
    apply ModuleCat.hom_ext
    apply Submodule.quot_hom_ext
    suffices m.hom.comp (range (A.beta i j)).mkQ = A.total C from
      fun x => DFunLike.congr_fun this x
    apply LinearMap.pi_ext
    intro v x
    rw [total_single]
    exact congrArg (fun f => f.hom x) (hm (node o v))

/-- The induced linear map is the composite through the chosen vertex of the two
universal cones. -/
theorem induced_eq (v : Point i j) :
    induced (A.delta i j) (A.select v) (A.beta i j) =
      ((A.cone i j).π.app (node o v) ≫ (A.cocone i j).ι.app (node o v)).hom := rfl

/-- The diagonal ranks together fit inside the computed block rank. -/
theorem diagonal_le (v : Point i j) :
    execRank (A.D i j) + execRank (A.B i j) ≤
      execRank (Matrix.fromBlocks (A.D i j) 0 (A.E v) (A.B i j)) := by
  unfold D B E
  rw [← matrix_rank_add]
  omega

/-- The kernel-to-quotient rank computed at a vertex is the rank of the comparison. -/
theorem rankThrough_correct (v : Point i j) :
    Module.finrank F (range
      ((A.cone i j).π.app (node o v) ≫ (A.cocone i j).ι.app (node o v)).hom) =
        A.rankThrough v := by
  rw [← induced_eq, rankThrough, D, E, B, ← matrix_rank_add,
    Nat.sub_sub, Nat.add_assoc, Nat.add_sub_cancel]
  rfl

/-- Changing the vertex leaves the executed number unchanged. -/
theorem rankThrough_eq (v t : Point i j) : A.rankThrough v = A.rankThrough t := by
  rw [← rankThrough_correct, ← rankThrough_correct, comparison_eq _ _ v t]
  rfl

/-- Any limiting cone and colimiting cocone on the closed interval give the computed
rank, through any vertex in that interval. -/
theorem rank_correct (i j : Fin (n + 1)) (h : i ≤ j)
    {C : Cone (restrict A.model i j)} {L : Cocone (restrict A.model i j)}
    (hc : IsLimit C) (hl : IsColimit L) (v : Point i j) :
    Module.finrank F (range (C.π.app (node o v) ≫ L.ι.app (node o v)).hom) = A.rank i j h := by
  let p := hc.conePointUniqueUpToIso (A.isLimit i j)
  let q := hl.coconePointUniqueUpToIso (A.isColimit i j)
  let x := node o v
  have comm : q.toLinearEquiv.toLinearMap.comp (C.π.app x ≫ L.ι.app x).hom =
      ((A.cone i j).π.app x ≫ (A.cocone i j).ι.app x).hom.comp p.toLinearEquiv.toLinearMap := by
    change ((C.π.app x ≫ L.ι.app x) ≫ q.hom).hom =
      (p.hom ≫ (A.cone i j).π.app x ≫ (A.cocone i j).ι.app x).hom
    rw [Category.assoc, show L.ι.app x ≫ q.hom = (A.cocone i j).ι.app x from
      hl.comp_coconePointUniqueUpToIso_hom (A.isColimit i j) x, ← Category.assoc,
      show p.hom ≫ (A.cone i j).π.app x = C.π.app x from
        hc.conePointUniqueUpToIso_hom_comp (A.isLimit i j) x]
  refine (q.toLinearEquiv.finrank_map_eq
    (range (C.π.app x ≫ L.ι.app x).hom)).symm.trans ?_
  erw [← LinearMap.range_comp, comm,
    LinearMap.range_comp_of_range_eq_top _ p.toLinearEquiv.range]
  exact (A.rankThrough_correct v).trans (A.rankThrough_eq v ⟨i, le_rfl, h⟩)

end

open TDA.Persistence

/-- First live vertex of a finite interval. -/
def left (J : FiniteInterval (n + 1)) : Fin (n + 1) :=
  ⟨J.birth, J.birth_lt_death.trans_le J.death_le_size⟩

/-- Final live vertex of a finite interval. -/
def right (J : FiniteInterval (n + 1)) : Fin (n + 1) :=
  ⟨J.death - 1, by have := J.death_le_size; have := J.birth_lt_death; omega⟩

/-- A live vertex as a point of the corresponding closed interval. -/
def atPoint (J : FiniteInterval (n + 1)) (t : Fin (n + 1)) (ht : J.alive t) :
    Point (left J) (right J) := ⟨t, ht.1, Nat.le_sub_one_of_lt ht.2⟩

/-- Exhaustive reference rank for small diagrams using half-open barcode endpoints. -/
def rankAt (J : FiniteInterval (n + 1)) (t : Fin (n + 1)) (ht : J.alive t) : ℕ :=
  A.rankThrough (atPoint J t ht)

/-- A half-open barcode interval gives the comparison on its closed span of live vertices. -/
theorem rankAt_ok (J : FiniteInterval (n + 1)) (t : Fin (n + 1)) (ht : J.alive t) :
    A.rankAt J t ht = Module.finrank F (range
      ((A.cone (left J) (right J)).π.app (node o (atPoint J t ht)) ≫
       (A.cocone (left J) (right J)).ι.app (node o (atPoint J t ht))).hom) :=
  (A.rankThrough_correct _).symm

end PathData
end TDA.Sheaf.AlternatingDiagram
