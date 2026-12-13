import TDA.Sheaf.AlternatingRank
import TDA.Sheaf.AlternatingDecomposition
import TDA.Sheaf.AlternatingHeredity
import TDA.Persistence.Reduction.FiniteInputImageBarcode
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Recovering a finite alternating barcode from interval ranks

On a restricted path the comparison from limit to colimit has an additive image functor.
An interval summand contributes one dimension exactly when it contains the path.
-/

set_option autoImplicit false

namespace TDA.Sheaf.AlternatingDiagram.Recovery

open CategoryTheory Limits ZeroObject TDA.Persistence
open TDA.Persistence.Reduction.FiniteInput
open PathData (Point node restrict left right)
open LinearMap (range)

local notation "F" => ZMod 2

variable {n : ℕ} {o : Fin n → Bool} {i j : Fin (n + 1)}

noncomputable section

section
variable {C : Type} [SmallCategory C] (x : C)

private def comparison : (lim : (C ⥤ ModuleCat.{0} F) ⥤ _) ⟶ colim :=
  lim.π x ≫ colim.ι x

private def comparisonImage : (C ⥤ ModuleCat.{0} F) ⥤ ModuleCat.{0} F where
  obj D := ModuleCat.of F (range ((comparison x).app D).hom)
  map {D E} f := ModuleCat.ofHom <|
    ((colim.map f).hom.comp (range ((comparison x).app D).hom).subtype).codRestrict
      (range ((comparison x).app E).hom) (by
        rintro ⟨_, y, rfl⟩
        exact ⟨(lim.map f).hom y, congrArg (fun g => g.hom y) ((comparison x).naturality f)⟩)
  map_id D := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change (colim.map (𝟙 D)).hom y.val = y.val
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change (colim.map (f ≫ g)).hom y.val = (colim.map g).hom ((colim.map f).hom y.val)
    rw [Functor.map_comp]
    rfl

private instance : (comparisonImage x).Additive where
  map_add {D E f g} := by
    have h : colim.map (f + g) = colim.map f + colim.map g := by
      apply colimit.hom_ext
      intro a
      rw [Preadditive.comp_add, colimit.ι_map, colimit.ι_map, colimit.ι_map,
        NatTrans.app_add, Preadditive.add_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change (colim.map (f + g)).hom y.val = (colim.map f).hom y.val + (colim.map g).hom y.val
    rw [h]
    rfl

end

private def crossingImage (o : Fin n → Bool) (v : Point i j) :
    Diagram F o ⥤ ModuleCat.{0} F :=
  (Functor.whiskeringLeft _ _ _).obj (PathData.inclusion o i j) ⋙ comparisonImage (node o v)

private instance (v : Point i j) : (crossingImage o v).Additive := by
  unfold crossingImage
  infer_instance

private instance (M : Diagram F o) [∀ X, FiniteDimensional F (M.obj X)] (v : Point i j) :
    FiniteDimensional F ((crossingImage o v).obj M) := by
  let D := restrict M i j
  let x := node o v
  have : FiniteDimensional F (D.obj x) := inferInstanceAs
    (FiniteDimensional F (M.obj ((PathData.inclusion o i j).obj x)))
  let h := LinearMap.range_comp_le_range (limit.π D x).hom (colimit.ι D x).hom
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

/-- Rank of the canonical comparison through a vertex of the restricted path. -/
def crossRank (M : Diagram F o) (v : Point i j) : ℕ :=
  let D := restrict M i j
  let x := node o v
  Module.finrank F (range (limit.π D x ≫ colimit.ι D x).hom)

/-- A finite direct sum contributes the sum of its comparison ranks. -/
theorem crossRank_biproduct {ι : Type} [Fintype ι] (M : ι → Diagram F o)
    [∀ a X, FiniteDimensional F ((M a).obj X)] (v : Point i j) :
    crossRank (⨁ M) v = ∑ a, crossRank (M a) v := by
  let G := crossingImage o v
  let e := G.mapBiproduct M ≪≫ ModuleCat.biproductIsoPi (G.obj ∘ M)
  have (a : ι) : FiniteDimensional F (G.obj (M a)) := by
    unfold G
    infer_instance
  exact e.toLinearEquiv.finrank_eq.trans
    (Module.finrank_pi_fintype F (M := fun a => G.obj (M a)))

/-- Binary additivity for the iterated biproduct in an interval decomposition. -/
theorem crossRank_biprod (M N : Diagram F o)
    [∀ X, FiniteDimensional F (M.obj X)] [∀ X, FiniteDimensional F (N.obj X)]
    (v : Point i j) :
    crossRank (M ⊞ N) v = crossRank M v + crossRank N v := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (crossingImage o v)
  let e := (crossingImage o v).mapBiprod M N ≪≫ ModuleCat.biprodIsoProd _ _
  exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_prod (R := F)
    (M := (crossingImage o v).obj M) (M' := (crossingImage o v).obj N))

/-- A cone surjecting at a vertex and a cocone injecting there witness full rank there.
It suffices to verify the two families on the internal generating arrows. -/
theorem crossRank_of_split (M : Diagram F o) (v : Point i j)
    {P Q : ModuleCat.{0} F} (u : ∀ t : Point i j, P ⟶ M.obj (vtx o t.val))
    (w : ∀ t : Point i j, M.obj (vtx o t.val) ⟶ Q)
    (hu : ∀ (x y : Point i j) (h : Arrow o x.val y.val), u x ≫ M.map (gen h) = u y)
    (hw : ∀ (x y : Point i j) (h : Arrow o x.val y.val), M.map (gen h) ≫ w y = w x)
    (hs : Function.Surjective (u v).hom) (hi : Function.Injective (w v).hom) :
    crossRank M v = Module.finrank F (M.obj (vtx o v.val)) := by
  let D := restrict M i j
  have hu' (x y : Point i j) (h : Arrow o x.val y.val) :
      u x ≫ D.map (PathData.step (x := x) (y := y) h) = u y := by
    exact (congrArg (fun f => u x ≫ M.map f)
      (PathData.inclusion_step (x := x) (y := y) h)).trans (hu x y h)
  have hw' (x y : Point i j) (h : Arrow o x.val y.val) :
      D.map (PathData.step (x := x) (y := y) h) ≫ w y = w x := by
    exact (congrArg (fun f => M.map f ≫ w y)
      (PathData.inclusion_step (x := x) (y := y) h)).trans (hw x y h)
  let C : Cone D :=
    { pt := P
      π := { app := fun t => u (t : Point i j)
             naturality := by
               intro x y f
               erw [Functor.const_obj_map, Category.id_comp]
               induction f using Paths.induction with
               | id => erw [CategoryTheory.Functor.map_id, Category.comp_id]
               | comp p q ih =>
                 erw [Functor.map_comp, ← Category.assoc, ← ih]
                 exact (hu' _ _ q.down).symm } }
  let L : Cocone D :=
    { pt := Q
      ι := { app := fun t => w (t : Point i j)
             naturality := by
               intro x y f
               erw [Functor.const_obj_map, Category.comp_id]
               induction f using Paths.induction with
               | id => erw [CategoryTheory.Functor.map_id, Category.id_comp]
               | comp p q ih =>
                 erw [Functor.map_comp, Category.assoc, hw' _ _ q.down]
                 exact ih } }
  let a := node o v
  have surj : Function.Surjective (limit.π D a).hom := by
    intro y
    obtain ⟨z, rfl⟩ := hs y
    exact ⟨(limit.lift D C).hom z, congrArg (fun f => f.hom z) (limit.lift_π C a)⟩
  have inj : Function.Injective (colimit.ι D a).hom := by
    intro y z h
    apply hi
    change (L.ι.app a).hom y = (L.ι.app a).hom z
    rw [← colimit.ι_desc L a, ModuleCat.hom_comp, LinearMap.comp_apply, h]
    rfl
  change Module.finrank F (range ((colimit.ι D a).hom.comp (limit.π D a).hom)) = _
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr surj),
    LinearMap.finrank_range_of_inj inj]
  rfl

private theorem crossRank_zero (M : Diagram F o) (v t : Point i j)
    [Subsingleton (M.obj (vtx o t.val))] : crossRank M v = 0 := by
  let D := restrict M i j
  have hz : limit.π D (node o t) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    exact Subsingleton.elim (α := M.obj (vtx o t.val)) _ _
  have he : limit.π D (node o v) ≫ colimit.ι D (node o v) =
      limit.π D (node o t) ≫ colimit.ι D (node o t) :=
    PathData.comparison_eq (M := M) (limit.cone D) (colimit.cocone D) v t
  change Module.finrank F (range (limit.π D (node o v) ≫ colimit.ι D (node o v)).hom) = 0
  rw [he, hz, zero_comp, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot]

/-- An interval contributes one precisely when it covers the entire closed span. -/
theorem crossRank_interval (o : Fin n → Bool) (I J : FiniteInterval (n + 1))
    (v : Point (left J) (right J)) :
    crossRank (interval (k := F) o I) v =
      if I.birth ≤ J.birth ∧ J.death ≤ I.death then 1 else 0 := by
  have hj := J.birth_lt_death
  split_ifs with h
  · have live (t : Point (left J) (right J)) : I.alive t.val := by
      have lo : J.birth ≤ t.val.val := t.property.1
      have hi : t.val.val ≤ J.death - 1 := t.property.2
      unfold FiniteInterval.alive
      omega
    let u (t : Point (left J) (right J)) :=
      ModuleCat.ofHom ((LinearMap.id (R := F) (M := F)).codRestrict (I.fiber t.val)
        fun _ => by simp [FiniteInterval.fiber, live t])
    let w (t : Point (left J) (right J)) :=
      ModuleCat.ofHom (I.fiber (k := F) t.val).subtype
    refine (crossRank_of_split (interval (k := F) o I) v u w ?_ ?_ ?_ ?_).trans ?_
    · intro x y a
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      change (fiberMap I x.val y.val ((u x).hom z) : F) = z
      rw [fiberMap_val, ite_eq_left ⟨live x, live y⟩]
      rfl
    · intro x y a
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change (fiberMap I x.val y.val z : F) = (z : I.fiber (k := F) x.val).val
      erw [fiberMap_val, ite_eq_left ⟨live x, live y⟩]
    · exact fun z => ⟨z.val, Subtype.ext rfl⟩
    · exact fun _ _ he => Subtype.ext he
    · rw [finrank_interval_obj, ite_eq_left (live v)]
  · have miss : ∃ t : Point (left J) (right J), ¬ I.alive t.val := by
      have hl : left J ≤ right J := v.property.1.trans v.property.2
      by_cases hb : I.birth ≤ J.birth
      · refine ⟨⟨right J, hl, le_rfl⟩, ?_⟩
        change ¬ (I.birth ≤ J.death - 1 ∧ J.death - 1 < I.death)
        omega
      · exact ⟨⟨left J, le_rfl, hl⟩, fun ht => hb ht.1⟩
    obtain ⟨t, ht⟩ := miss
    have : Subsingleton ((interval (k := F) o I).obj (vtx o t.val)) := by
      change Subsingleton (I.fiber (k := F) t.val)
      exact ⟨fun x y => Subtype.ext ((fiber_val_eq_zero ht x).trans
        (fiber_val_eq_zero ht y).symm)⟩
    exact crossRank_zero _ v t

private theorem crossRank_intervalSum (o : Fin n → Bool) (J : FiniteInterval (n + 1))
    (v : Point (left J) (right J)) (xs : List (FiniteInterval (n + 1))) :
    crossRank (intervalSum (k := F) o xs) v =
      xs.countP (fun I => decide (I.birth ≤ J.birth ∧ J.death ≤ I.death)) := by
  induction xs with
  | nil =>
    have : Subsingleton ((0 : Diagram F o).obj (vtx o v.val)) :=
      ModuleCat.subsingleton_of_isZero ((isZero_zero (Diagram F o)).obj _)
    exact crossRank_zero (0 : Diagram F o) v v
  | cons I xs ih =>
    rw [intervalSum_cons, crossRank_biprod, ih, crossRank_interval, List.countP_cons]
    simp [add_comm]

/-- The comparison on the live vertices of a bar counts all occurrences covering it. -/
theorem crossRank_eq_countP (M : Diagram F o) [∀ X, FiniteDimensional F (M.obj X)]
    (J : FiniteInterval (n + 1)) (v : Point (left J) (right J)) :
    crossRank M v =
      (barcode M).countP (fun I => I.birth ≤ J.birth ∧ J.death ≤ I.death) := by
  have h : crossRank M v = crossRank (barcodeDiagram (k := F) o (barcode M)) v :=
    ((crossingImage o v).mapIso (barcodeIso M)).toLinearEquiv.finrank_eq
  rw [h, barcodeDiagram, crossRank_intervalSum, ← Multiset.coe_countP, Multiset.coe_toList]

end

/-- Exhaustive rank through the first live vertex, for small finite F₂ diagrams. -/
def rho (A : PathData o) (J : FiniteInterval (n + 1)) : ℕ :=
  A.rankAt J (left J) ⟨le_rfl, J.birth_lt_death⟩

/-- The first-vertex calculation gives the comparison rank through any live vertex. -/
theorem rho_eq_crossRank (A : PathData o) (J : FiniteInterval (n + 1))
    (v : Point (left J) (right J)) : rho A J = crossRank A.model v := by
  let D := restrict A.model (left J) (right J)
  exact (A.rank_correct (left J) (right J) (v.property.1.trans v.property.2)
    (limit.isLimit D) (colimit.isColimit D) v).symm

/-- The computed rank counts the barcode occurrences containing the given interval. -/
theorem rho_ok (A : PathData o) (J : FiniteInterval (n + 1)) :
    rho A J = (barcode A.model).countP (fun I => I.birth ≤ J.birth ∧ J.death ≤ I.death) := by
  let v := PathData.atPoint J (left J) ⟨le_rfl, J.birth_lt_death⟩
  exact (rho_eq_crossRank A J v).trans (crossRank_eq_countP A.model J v)

/-- For a small finite F₂ diagram, store one rank per closed index interval. -/
def rankTable (A : PathData o) : ImageRankTable (n + 1) :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    if h : i ≤ j then rho A ⟨i.val, j.val + 1, Nat.lt_succ_of_le h, j.isLt⟩ else 0

/-- Entries below the diagonal vanish. The upper triangle includes all singleton ranks. -/
theorem rankTable_apply (A : PathData o) (i j : Fin (n + 1)) :
    imageRank (rankTable A) i j =
      if h : i ≤ j then rho A ⟨i.val, j.val + 1, Nat.lt_succ_of_le h, j.isLt⟩ else 0 := by
  simp [imageRank, rankTable]

/-- Four adjacent ranks in ℤ for a small finite F₂ diagram, extended by zero at the edges. -/
def delta (A : PathData o) (J : FiniteInterval (n + 1)) : ℤ :=
  imageMultiplicityInteger (rankTable A) J.birth J.death

private theorem table_integer (A : PathData o) (u v : ℤ) :
    imageRankInteger (rankTable A) u v =
      barcodeRankInteger (k := F) (barcode A.model) u v := by
  unfold imageRankInteger
  split_ifs with h
  · have huv : u.toNat ≤ v.toNat := by omega
    have hv : v.toNat < n + 1 := by omega
    have e := barcodeRankInteger_nat (k := F) (barcode A.model) _ _ huv hv
    rw [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg (h.1.trans h.2.1)] at e
    rw [e, rankTable_apply, dite_eq_left (Fin.le_iff_val_le_val.mpr huv), rho_ok]
    rfl
  · exact (barcodeRankInteger_eq_zero_of_invalid _ h).symm

/-- The signed difference is the exact multiplicity, including both boundary cases. -/
theorem delta_ok (A : PathData o) (J : FiniteInterval (n + 1)) :
    delta A J = (intervalMultiplicity A.model J : ℤ) := by
  simp only [delta, imageMultiplicityInteger, table_integer]
  rw [← multiplicity_eq_rank_difference _ _ _ J.birth_lt_death J.death_le_size]
  have he (I : FiniteInterval (n + 1)) :
      (I.birth = J.birth ∧ I.death = J.death) ↔ I = J := by
    cases I
    cases J
    simp
  simpa [barcodeMultiplicity, intervalMultiplicity, Multiset.count, eq_comm] using
    congrArg (fun m : ℕ => (m : ℤ)) (Multiset.countP_congr
      (s := barcode A.model) (s' := barcode A.model) rfl (fun I _ => propext (he I)))

/-- No negative count is lost when converting the difference to a natural number. -/
theorem delta_nonneg (A : PathData o) (J : FiniteInterval (n + 1)) : 0 ≤ delta A J := by
  rw [delta_ok]
  exact Int.natCast_nonneg _

/-- List all bars of a small finite F₂ diagram by birth then death, retaining duplicates. -/
def recover (A : PathData o) : List (FiniteInterval (n + 1)) :=
  imageBarcodeOfTable (rankTable A)

private theorem count_blocks {α : Type} [DecidableEq α] (x : α) {m : ℕ}
    (f : Fin m → List α) :
    ((List.ofFn f).flatten : Multiset α).count x = ∑ k, (f k : Multiset α).count x := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ, List.flatten_cons, ← Multiset.coe_add, Multiset.count_add,
      ih, Fin.sum_univ_succ]

private theorem count_table (R : ImageRankTable (n + 1)) (J : FiniteInterval (n + 1)) :
    (imageBarcodeOfTable R : Multiset _).count J =
      (imageMultiplicityInteger R J.birth J.death).toNat := by
  let b := left J
  let d : Fin (n + 1 + 1) := ⟨J.death, Nat.lt_succ_of_le J.death_le_size⟩
  unfold imageBarcodeOfTable
  rw [count_blocks, Finset.sum_eq_single b]
  · rw [count_blocks, Finset.sum_eq_single d]
    · rw [dite_eq_left (show b.val < d.val from J.birth_lt_death), Multiset.coe_replicate]
      exact Multiset.count_replicate_self J _
    · intro y _ hy
      split_ifs with h
      · rw [Multiset.coe_replicate, Multiset.count_replicate, ite_eq_right]
        exact fun e => hy (Fin.ext (congrArg FiniteInterval.death e))
      · simp
    · simp
  · intro x _ hx
    rw [count_blocks]
    apply Finset.sum_eq_zero
    intro y _
    split_ifs with h
    · rw [Multiset.coe_replicate, Multiset.count_replicate, ite_eq_right]
      exact fun e => hx (Fin.ext (congrArg FiniteInterval.birth e))
    · simp
  · simp

/-- Recovery agrees with the existing barcode in every degree supplied as a path diagram. -/
theorem recover_ok (A : PathData o) :
    (recover A : Multiset (FiniteInterval (n + 1))) = barcode A.model := by
  apply Multiset.ext'
  intro J
  rw [recover, count_table]
  apply Int.ofNat_inj.mp
  exact (Int.toNat_of_nonneg (delta_nonneg A J)).trans (delta_ok A J)

end TDA.Sheaf.AlternatingDiagram.Recovery
