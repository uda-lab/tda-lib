import TDA.Persistence.SublevelDiagramOrderFreeTransport
import TDA.Topology.MultiNerveMapDecidableEq
import TDA.Mapper.MultiNerveRefinementDecidableEq
import TDA.Mapper.RefinementHomologyOrderFreeCompanions
import TDA.Mapper.GraphPLConstructibleHeight
import TDA.Mapper.GraphPLReebExtremal
import TDA.Reeb.ComponentsDiscrete
import TDA.Reeb.FunctionalDistortionComparison
import TDA.Simplicial.H0Augmentation
import TDA.Filtration.SupportRelabel
import Mathlib.Combinatorics.SimpleGraph.Hasse

set_option autoImplicit false

/-!
# Client statements of support relabelling, cover refinement and order-free Mapper modules

Each section is written as a downstream file: it owns its data and uses public declarations.

* **Support relabelling.** A path on the vertices `10`, `20`, `30` of the ambient carrier `ℕ`,
  filtered by the largest vertex. Its used vertices, a face-membership goal in the relabelled
  support complex, and its order-free and ordered diagrams.
* **Cover refinement.** Three intervals refined by two, with derived `DecidableEq` instances on
  the labels. The image of a cell over two labels, the face order through `multiNerveMap`, and
  injectivity of the map from the intersection of two components to a preimage of a squared
  height, at two concrete points.
* **Order-free Mapper modules.** A tower of intervals over the line and a one-label tower over a
  two-point space have the same degree-zero barcode, so their order-free modules are isomorphic.
* **Graph heights.** A path graph on `ULift.{1} (Fin 3)` with a vertexwise height error of `2`:
  the resulting distance bound, its value, and its use for the interval components and the
  functional distortion distance.
-/

namespace TDA.Mapper.RelabelRefinementClientExamples

open CategoryTheory Set
open TDA.Topology TDA.Simplicial TDA.Persistence TDA.Filtration
open scoped NNReal ENNReal

universe u v w r

/-! ## Support relabelling -/

section Support

/-- The path `10 - 20 - 30` on the ambient carrier `ℕ`. -/
private def clientPath : PreAbstractSimplicialComplex ℕ where
  faces := {s | s.Nonempty ∧ (s ⊆ {10, 20} ∨ s ⊆ {20, 30})}
  isRelLowerSet_faces := by
    rintro s ⟨hs, h⟩
    exact ⟨hs, fun t hts ht => ⟨ht, h.imp hts.trans hts.trans⟩⟩

private theorem mem_clientPath (s : Finset ℕ) :
    s ∈ clientPath ↔ s.Nonempty ∧ (s ⊆ {10, 20} ∨ s ⊆ {20, 30}) := Iff.rfl

private noncomputable instance : Fintype (TotalFace clientPath) :=
  Fintype.ofFinset (p := {s | s ∈ clientPath})
    ((Finset.powerset {10, 20, 30}).filter
      fun s => s.Nonempty ∧ (s ⊆ {10, 20} ∨ s ⊆ {20, 30}))
    (by
      intro s
      simp only [Finset.mem_filter, Finset.mem_powerset, Set.mem_ofPred_eq, mem_clientPath]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases h.2 with h | h <;> exact h.trans (by decide))

/-- Each face enters at its largest vertex. -/
private noncomputable def clientFilter : FilterFunction clientPath ℝ where
  value s := ((s.val.sup id : ℕ) : ℝ)
  mono h := by exact_mod_cast Finset.sup_mono h

private def clientEdge : TotalFace clientPath := ⟨{10, 20}, (mem_clientPath _).2 (by decide)⟩

/-- The used vertices of the ambient complex are its three vertices. -/
private theorem usedVertices_clientPath : usedVertices clientPath = {10, 20, 30} := by
  ext x
  rw [mem_usedVertices_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    rcases ((mem_clientPath s).1 hs).2 with h | h <;>
      · have := h hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        omega
  · intro hx
    exact ⟨{x}, (mem_clientPath _).2 ⟨Finset.singleton_nonempty x, by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp⟩, Finset.mem_singleton_self x⟩

example : 10 ∈ usedVertices clientPath :=
  mem_usedVertices_of_face clientEdge.property (by simp [clientEdge])

/-- The relabelled edge has entered the support filtration at `25`. -/
private theorem clientEdge_mem_support_sublevel :
    (totalFaceRelabelEquiv.{0, v} clientPath clientEdge).val ∈
      (clientFilter.toSupport.{0, v, 0}).sublevel 25 := by
  rw [FilterFunction.toSupport_mem_sublevel_iff, FilterFunction.mem_sublevel_iff_of_mem]
  norm_num [clientFilter, clientEdge]

/-- The label of `30` is not a vertex of the relabelled edge. -/
private theorem label_notMem_clientEdge :
    supportLabel.{0, v} clientPath 30 ∉
      (totalFaceRelabelEquiv.{0, v} clientPath clientEdge).val := by
  rw [supportLabel_mem_totalFaceRelabelEquiv_iff]
  decide

/-- The three used vertices keep distinct labels. -/
private theorem label_ne : supportLabel.{0, v} clientPath 10 ≠ supportLabel.{0, v} clientPath 30 :=
  fun h => absurd (supportLabel_injOn clientPath
    (by simp [usedVertices_clientPath]) (by simp [usedVertices_clientPath]) h) (by decide)

example : (supportLabel.{0, v} clientPath 10).down ≠ ⊥ := by
  rw [supportLabel.eq_1]
  simp [usedVertices_clientPath]

/-- Every face of a support sublevel is the relabelling of a face of the original sublevel. -/
private theorem exists_face_of_mem_support_sublevel {V : Type u}
    {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)] (f : FilterFunction K ℝ) (a : ℝ)
    {t} (ht : t ∈ (f.toSupport.{u, v, 0}).sublevel a) :
    ∃ s : TotalFace K, (totalFaceRelabelEquiv.{u, v} K s).val = t ∧ s.val ∈ f.sublevel a := by
  let s := (totalFaceRelabelEquiv.{u, v} K).symm ⟨t, f.toSupport.sublevel_le a ht⟩
  have hs : (totalFaceRelabelEquiv.{u, v} K s).val = t :=
    congrArg Subtype.val ((totalFaceRelabelEquiv.{u, v} K).apply_symm_apply _)
  exact ⟨s, hs, (f.toSupport_mem_sublevel_iff a s).1 (hs ▸ ht)⟩

/-- The support filtration has the order-free diagram of the ambient filtration, with
independent label and coefficient universes. -/
private theorem clientFilter_orderFree_eq_support (k : Type v) [Field k] (n : ℕ) :
    dgmOrderFree k clientFilter n = dgmOrderFree k (clientFilter.toSupport.{0, r, 0}) n :=
  dgmOrderFree_eq_toSupport k clientFilter n

/-- The order of `ℕ` gives the same diagram as the support filtration. -/
private theorem clientFilter_ordered_eq_support (k : Type) [Field k] (n : ℕ) :
    dgm k clientFilter n = dgmOrderFree k (clientFilter.toSupport.{0, r, 0}) n :=
  (dgmOrderFree_eq_dgm k clientFilter n).symm.trans (dgmOrderFree_eq_toSupport k clientFilter n)

end Support

/-! ## Cover refinement -/

section Refinement

private inductive Fine
  | a | b | c
  deriving DecidableEq

private inductive Coarse
  | l | r
  deriving DecidableEq

private def fineCover : CoverFamily ℝ Fine
  | .a => Ioo 0 2
  | .b => Ioo 1 3
  | .c => Ioo 2 4

private def coarseCover : CoverFamily ℝ Coarse
  | .l => Ioo 0 3
  | .r => Ioo 1 5

/-- The client's selector merges the labels `a` and `b`. -/
private def clientRefinement : Refinement fineCover coarseCover where
  selector
    | .a => .l
    | .b => .l
    | .c => .r
  subset i := by
    cases i <;> intro x hx <;> simp only [fineCover, coarseCover, mem_Ioo] at hx ⊢ <;>
      constructor <;> linarith [hx.1, hx.2]

private theorem mem_fine_ab : (3 / 2 : ℝ) ∈ interMember fineCover {.a, .b} := by
  rw [mem_interMember_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  norm_num [fineCover]

private theorem mem_coarse_l : (3 / 2 : ℝ) ∈ interMember coarseCover {.l} := by
  rw [mem_interMember_iff]
  simp only [Finset.mem_singleton, forall_eq]
  norm_num [coarseCover]

/-- The cell over `{a, b}` through the point `3 / 2`. -/
private noncomputable def fineCell : MultiNerveCell fineCover :=
  .mk {.a, .b} (by simp) (ZerothHomotopy.mk ⟨3 / 2, mem_fine_ab⟩)

/-- The cell over `{l}` through the point `3 / 2`. -/
private noncomputable def coarseCell : MultiNerveCell coarseCover :=
  .mk {.l} (by simp) (ZerothHomotopy.mk ⟨3 / 2, mem_coarse_l⟩)

/-- The client's decidable equality evaluates the image support, and the image cell is the cell
of the same point. -/
private theorem clientRefinement_fineCell :
    multiNerveMapWithDecidableEq clientRefinement fineCell = coarseCell := by
  rw [fineCell, multiNerveMapWithDecidableEq_mk, refinementFaceMapWithDecidableEq_mk]
  exact MultiNerveCell.ext_of_support_eq (by decide) rfl

/-- The classical refinement map sends the cell to the same cell. -/
private theorem clientRefinement_fineCell_classical :
    multiNerveMap clientRefinement fineCell = coarseCell :=
  (congrFun (multiNerveMapWithDecidableEq_eq_multiNerveMap clientRefinement) fineCell).symm.trans
    clientRefinement_fineCell

/-- The face order is preserved by the map for the client's decidable equality. -/
private theorem clientRefinement_monotone :
    Monotone (multiNerveMapWithDecidableEq clientRefinement) := by
  rw [multiNerveMapWithDecidableEq_eq_multiNerveMap]
  exact multiNerveMap_monotone clientRefinement

/-- The image of the face over `{a}` lies below the image of the cell over `{a, b}`. -/
private theorem image_face_le :
    multiNerveMapWithDecidableEq clientRefinement
      (fineCell.face {.a} (by simp) (by simp [fineCell])) ≤ coarseCell := by
  rw [← clientRefinement_fineCell]
  exact clientRefinement_monotone (fineCell.face_le _ _ _)

private def squareHeight : C(ℝ, ℝ) := ⟨fun x => x ^ 2, by fun_prop⟩

/-- The two points `5 / 4` and `3 / 2` are joined in every set containing the interval between
them. -/
private theorem mk_eq_mk {S : Set ℝ} (hS : Icc (5 / 4) (3 / 2) ⊆ S)
    (hp : (5 / 4 : ℝ) ∈ S) (hq : (3 / 2 : ℝ) ∈ S) :
    (ZerothHomotopy.mk ⟨5 / 4, hp⟩ : ZerothHomotopy S) = ZerothHomotopy.mk ⟨3 / 2, hq⟩ :=
  have h : JoinedIn (Icc (5 / 4 : ℝ) (3 / 2)) (5 / 4) (3 / 2) :=
    ((convex_Icc _ _).isPathConnected ⟨5 / 4, by norm_num⟩).joinedIn
      _ (by norm_num) _ (by norm_num)
  ZerothHomotopy.sound (h.mono hS).joined_subtype.somePath

private theorem Icc_subset_preimage (i : Coarse) :
    Icc (5 / 4 : ℝ) (3 / 2) ⊆ squareHeight ⁻¹' coarseCover i := by
  rintro x ⟨h₁, h₂⟩
  cases i <;> simp only [squareHeight, coarseCover, mem_preimage, ContinuousMap.coe_mk, mem_Ioo] <;>
    constructor <;> nlinarith

/-- The component of `5 / 4` in the preimage of the member labelled `i`. The preimage has a second
component, on the negative numbers. -/
private noncomputable def positivePart (i : Coarse) : ComponentIndex squareHeight coarseCover :=
  ⟨i, ZerothHomotopy.mk ⟨5 / 4, Icc_subset_preimage i (by norm_num)⟩⟩

/-- The two positive components, over the labels `l` and `r`. -/
private noncomputable def positiveParts : Finset (ComponentIndex squareHeight coarseCover) := by
  classical exact {positivePart .l, positivePart .r}

private theorem mem_positiveParts {x : ℝ} (hx : x = 5 / 4 ∨ x = 3 / 2) :
    x ∈ interMember (componentCover squareHeight coarseCover) positiveParts := by
  have key (i : Coarse) : x ∈ componentCover squareHeight coarseCover (positivePart i) := by
    have hxi : squareHeight x ∈ coarseCover i :=
      Icc_subset_preimage i (by rcases hx with rfl | rfl <;> norm_num)
    refine (mem_componentCover_iff squareHeight coarseCover _ hxi).2 ?_
    rcases hx with rfl | rfl
    · rfl
    · exact (mk_eq_mk (Icc_subset_preimage i) _ _).symm
  rw [mem_interMember_iff]
  intro a ha
  simp only [positiveParts, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact key .l
  · exact key .r

/-- The points `5 / 4` and `3 / 2` have the same image under the map for the client's labels. -/
private theorem preimage_eq :
    interMemberPreimageMapWithDecidableEq squareHeight coarseCover positiveParts
        (ZerothHomotopy.mk ⟨5 / 4, mem_positiveParts (.inl rfl)⟩) =
      interMemberPreimageMapWithDecidableEq squareHeight coarseCover positiveParts
        (ZerothHomotopy.mk ⟨3 / 2, mem_positiveParts (.inr rfl)⟩) := by
  rw [interMemberPreimageMapWithDecidableEq_mk, interMemberPreimageMapWithDecidableEq_mk]
  refine mk_eq_mk (fun x hx => ?_) _ _
  exact mem_iInter₂.2 fun i _ => Icc_subset_preimage i hx

/-- Injectivity lifts the equality in the preimage to the intersection of the two components. -/
private theorem component_eq :
    (ZerothHomotopy.mk ⟨5 / 4, mem_positiveParts (.inl rfl)⟩ : ZerothHomotopy
        (interMember (componentCover squareHeight coarseCover) positiveParts)) =
      ZerothHomotopy.mk ⟨3 / 2, mem_positiveParts (.inr rfl)⟩ :=
  interMemberPreimageMapWithDecidableEq_injective squareHeight coarseCover positiveParts preimage_eq

/-- The transport to the classical image of labels carries the equality to the classical map. -/
private theorem classical_preimage_eq :
    interMemberPreimageMap squareHeight coarseCover positiveParts
        (ZerothHomotopy.mk ⟨5 / 4, mem_positiveParts (.inl rfl)⟩) =
      interMemberPreimageMap squareHeight coarseCover positiveParts
        (ZerothHomotopy.mk ⟨3 / 2, mem_positiveParts (.inr rfl)⟩) := by
  rw [← interMemberPreimageMapWithDecidableEq_classical_mk,
    ← interMemberPreimageMapWithDecidableEq_classical_mk, preimage_eq]

end Refinement

/-! ## Order-free Mapper modules -/

section Modules

/-- Equal rank tables of the order-free homology maps give isomorphic order-free modules. No
component order is mentioned. -/
private theorem iso_of_equal_ranks {N : ℕ} {X X' : Type u} {Y : Type v} {Y' : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (k : Type u) [Field k] (f : C(X, Y)) (f' : C(X', Y')) {Index Index' : Fin N → Type u}
    (cover : (q : Fin N) → Index q → Set Y) (cover' : (q : Fin N) → Index' q → Set Y')
    (r : ∀ {q t : Fin N}, q ≤ t → Refinement (cover q) (cover t))
    (r' : ∀ {q t : Fin N}, q ≤ t → Refinement (cover' q) (cover' t)) (n : ℕ)
    [∀ q, Finite (ComponentIndex f (cover q))] [∀ q, Finite (ComponentIndex f' (cover' q))]
    (hrank : ∀ (q t : Fin N) (h : q ≤ t),
      Module.finrank k (LinearMap.range
          (simplicialHomologyMapOrderFree k n (mapperMap f (r h))).hom) =
        Module.finrank k (LinearMap.range
          (simplicialHomologyMapOrderFree k n (mapperMap f' (r' h))).hom)) :
    Nonempty (mapperHomologyPModuleOrderFree k f cover r n ≅
      mapperHomologyPModuleOrderFree k f' cover' r' n) := by
  rw [nonempty_iso_iff_mapperBarcodeOrderFree_eq, mapperBarcodeOrderFree_eq_iff]
  intro q t h
  rw [hrank, finrank_range_mapperMap_orderFree]

section NoEdges

variable {X I : Type} [TopologicalSpace X] (f : C(X, ℝ)) (U : I → Set ℝ)

private theorem isEmpty_edge (hU : ∀ i j, i ≠ j → Disjoint (U i) (U j)) :
    IsEmpty (Face (mapper f U) 1) :=
  ⟨fun σ => by
    classical
    obtain ⟨a, b, hab, hσ⟩ := Finset.card_eq_two.1 σ.2.2
    have ha : a ∈ σ.1 := by simp [hσ]
    have hb : b ∈ σ.1 := by simp [hσ]
    obtain ⟨_, x, hx⟩ := (mem_mapper_iff f U σ.1).1 σ.2.1
    by_cases hi : a.1 = b.1
    · exact hab (eq_of_mem_mapper_face_of_fst_eq f U σ.2.1 ha hb hi)
    · exact Set.disjoint_left.1 (hU _ _ hi) (hx a ha).1 (hx b hb).1⟩

private theorem natCard_vertex :
    Nat.card (Face (mapper f U) 0) = Nat.card (ComponentIndex f U) :=
  (Nat.card_congr (Equiv.ofBijective
    (fun a => (⟨{a}, componentIndex_supported f U a, Finset.card_singleton a⟩ :
      Face (mapper f U) 0))
    ⟨fun _ _ hab => Finset.singleton_injective (congrArg Subtype.val hab), fun σ => by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 σ.2.2
      exact ⟨a, Subtype.ext ha.symm⟩⟩)).symm

end NoEdges

private def bar02 : FiniteInterval 2 := ⟨0, 2, by omega, le_rfl⟩
private def bar12 : FiniteInterval 2 := ⟨1, 2, by omega, le_rfl⟩

/-- One component at the first stage and two at the second, without edges, give the bars `[0, 2)`
and `[1, 2)`. The proof supplies one arbitrary linear order per stage to compute the ranks. -/
private theorem barcode_of_one_then_two {X : Type} [TopologicalSpace X] (f : C(X, ℝ))
    {Index : Fin 2 → Type} (cover : (q : Fin 2) → Index q → Set ℝ)
    (r : ∀ {q t : Fin 2}, q ≤ t → Refinement (cover q) (cover t))
    [∀ q, Finite (ComponentIndex f (cover q))]
    (hU : ∀ q i j, i ≠ j → Disjoint (cover q i) (cover q j))
    (h0 : Nat.card (ComponentIndex f (cover 0)) = 1)
    (h1 : Nat.card (ComponentIndex f (cover 1)) = 2) :
    mapperBarcodeOrderFree ℚ f cover r 0 = {bar02, bar12} := by
  classical
  let : ∀ q, LinearOrder (ComponentIndex f (cover q)) := fun q =>
    LinearOrder.lift' (Finite.equivFin _) (Finite.equivFin _).injective
  have hedge (q : Fin 2) : IsEmpty (Face (mapper f (cover q)) 1) := isEmpty_edge f _ (hU q)
  have hdim (q : Fin 2) : Module.finrank ℚ (simplicialHomology (mapper f (cover q)) ℚ 0) =
      Nat.card (ComponentIndex f (cover q)) := by
    have := Fintype.ofFinite (Face (mapper f (cover q)) 0)
    rw [finrank_zeroHomology_of_no_edges, Fintype.card_eq_nat_card, natCard_vertex]
  have hid (q : Fin 2) (h : q ≤ q) :
      Module.finrank ℚ (LinearMap.range (mapperHomologyMap ℚ f (r h) 0).hom) =
        Nat.card (ComponentIndex f (cover q)) := by
    rw [mapperHomologyMap_eq_id, ModuleCat.hom_id, LinearMap.range_id, finrank_top, hdim]
  rw [mapperBarcodeOrderFree_eq, mapperBarcode_eq_iff]
  intro q t h
  fin_cases q <;> fin_cases t
  · exact (hid 0 h).trans (h0.trans (by decide))
  · apply le_antisymm
    · exact (LinearMap.finrank_range_le _).trans (((hdim 0).trans h0).le.trans (by decide))
    · have : Nonempty (ComponentIndex f (cover 0)) := (Nat.card_pos_iff.1 (by omega)).1
      let a : ComponentIndex f (cover 0) := Classical.arbitrary _
      let σ : Face (mapper f (cover 0)) 0 :=
        ⟨{a}, componentIndex_supported _ _ a, Finset.card_singleton a⟩
      let τ := vertexImageFace (mapperMap f (r h)) σ (fun i j _ => Fin.ext (by omega))
      have hclass := simplicialHomologyMap_class ℚ (mapperMap f (r h)) 0
        (zeroVertexCycle _ ℚ σ) (zeroVertexCycle _ ℚ τ) (vertexChainMap_vertex ℚ _ σ 1)
      have hne := simplicialHomologyClass_zeroVertexCycle_ne_zero _ ℚ τ
      have hpos : 0 < Module.finrank ℚ
          (LinearMap.range (mapperHomologyMap ℚ f (r h) 0).hom) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨_, _, hclass⟩, fun hz => hne (congrArg Subtype.val hz)⟩
      exact (show _ = 1 by decide).le.trans hpos
  · exact absurd h (by decide)
  · exact (hid 1 h).trans (h1.trans (by decide))

/-- The labels `(2i, 2i + 1)`: one at the first stage and two at the second. -/
private def lineTower (q : Fin 2) (i : Fin (q.val + 1)) : Set ℝ :=
  Ioo (2 * (i.val : ℝ)) (2 * i.val + 1)

private def lineRefinement {q t : Fin 2} (h : q ≤ t) : Refinement (lineTower q) (lineTower t) where
  selector := Fin.castLE (Nat.succ_le_succ h)
  subset _ := Subset.rfl

private theorem lineTower_disjoint (q : Fin 2) (i j : Fin (q.val + 1)) (hij : i ≠ j) :
    Disjoint (lineTower q i) (lineTower q j) := by
  rw [Set.disjoint_left]
  rintro x ⟨hi, hi'⟩ ⟨hj, hj'⟩
  have h1 : (i.val : ℝ) < j.val + 1 := by linarith
  have h2 : (j.val : ℝ) < i.val + 1 := by linarith
  exact hij (Fin.ext (by norm_cast at h1 h2; omega))

/-- Each interval has one path component, so the component indices are the labels. -/
private noncomputable def lineIndexEquiv (q : Fin 2) :
    ComponentIndex (ContinuousMap.id ℝ) (lineTower q) ≃ Fin (q.val + 1) :=
  have hpc (i : Fin (q.val + 1)) :
      PathConnectedSpace (PullbackSpace (ContinuousMap.id ℝ) (lineTower q) i) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 (by linarith)))
  Equiv.ofBijective Sigma.fst
    ⟨fun a b h => Sigma.ext h (Subsingleton.helim
      (congrArg (fun i => ZerothHomotopy
        (PullbackSpace (ContinuousMap.id ℝ) (lineTower q) i)) h) a.2 b.2),
      fun i => ⟨⟨i, ZerothHomotopy.mk (hpc i).nonempty.some⟩, rfl⟩⟩

private instance (q : Fin 2) :
    Finite (ComponentIndex (ContinuousMap.id ℝ) (lineTower q)) :=
  Finite.of_equiv _ (lineIndexEquiv q).symm

/-- Heights `0` and `5` on a two-point space. -/
private noncomputable def pointHeight : C(Bool, ℝ) :=
  ⟨fun b => if b then 5 else 0, continuous_of_discreteTopology⟩

/-- One label at each stage: `(-1, 1)`, then `(-1, 6)`. -/
private def pointTower (q : Fin 2) (_ : Unit) : Set ℝ := Ioo (-1) (1 + 5 * (q.val : ℝ))

private def pointRefinement {q t : Fin 2} (h : q ≤ t) :
    Refinement (pointTower q) (pointTower t) where
  selector := id
  subset _ := Ioo_subset_Ioo_right (by
    have : (q.val : ℝ) ≤ t.val := by exact_mod_cast h
    linarith)

/-- The component indices are the points whose height lies in the single label. -/
private noncomputable def pointIndexEquiv (q : Fin 2) :
    ComponentIndex pointHeight (pointTower q) ≃ {b : Bool // pointHeight b ∈ pointTower q ()} :=
  (Equiv.uniqueSigma _).trans (TDA.Reeb.zerothHomotopyEquivOfDiscrete _)

private instance (q : Fin 2) : Finite (ComponentIndex pointHeight (pointTower q)) :=
  Finite.of_equiv _ (pointIndexEquiv q).symm

/-- The two towers have different domains, labels and component indices. Their order-free
degree-zero barcodes agree, so their order-free modules are isomorphic. -/
private theorem line_iso_point :
    Nonempty (mapperHomologyPModuleOrderFree ℚ (ContinuousMap.id ℝ) lineTower lineRefinement 0 ≅
      mapperHomologyPModuleOrderFree ℚ pointHeight pointTower pointRefinement 0) := by
  rw [nonempty_iso_iff_mapperBarcodeOrderFree_eq]
  rw [barcode_of_one_then_two _ _ _ lineTower_disjoint
      (by rw [Nat.card_congr (lineIndexEquiv 0)]; simp)
      (by rw [Nat.card_congr (lineIndexEquiv 1)]; simp),
    barcode_of_one_then_two _ _ _ (fun _ i j hij => absurd (Subsingleton.elim i j) hij)]
  · rw [Nat.card_congr (pointIndexEquiv 0), Nat.card_eq_one_iff_exists]
    refine ⟨⟨false, by norm_num [pointHeight, pointTower]⟩, ?_⟩
    rintro ⟨b, hb⟩
    cases b
    · rfl
    · norm_num [pointHeight, pointTower] at hb
  · rw [Nat.card_congr (pointIndexEquiv 1), Nat.card_congr (Equiv.subtypeUnivEquiv fun b => by
      cases b <;> norm_num [pointHeight, pointTower])]
    simp

example :
    (mapperHomologyPModuleOrderFree ℚ (ContinuousMap.id ℝ) lineTower lineRefinement 0).obj
        (1 : Fin 2) =
      simplicialHomologyOrderFree
        (mapper (ContinuousMap.id ℝ) (lineTower (1 : Fin 2))) ℚ 0 :=
  mapperHomologyPModuleOrderFree_obj ℚ (ContinuousMap.id ℝ) lineTower lineRefinement 0
    (1 : Fin 2)

example :
    structureMap
        (mapperHomologyPModuleOrderFree ℚ (ContinuousMap.id ℝ) lineTower lineRefinement 0)
        (show (0 : Fin 2) ≤ 1 from by decide) =
      simplicialHomologyMapOrderFree ℚ 0
        (mapperMap (ContinuousMap.id ℝ)
          (lineRefinement (show (0 : Fin 2) ≤ 1 from by decide))) :=
  structureMap_mapperHomologyPModuleOrderFree ℚ (ContinuousMap.id ℝ) lineTower lineRefinement 0
    (show (0 : Fin 2) ≤ 1 from by decide)

example : Nonempty
    (mapperHomologyPModuleOrderFree ℚ (ContinuousMap.id ℝ) lineTower lineRefinement 0 ≅
      mapperHomologyPModuleOrderFree ℚ pointHeight pointTower pointRefinement 0) := by
  have hlineBarcode :
      mapperBarcodeOrderFree ℚ (ContinuousMap.id ℝ) lineTower lineRefinement 0 =
        {bar02, bar12} :=
    barcode_of_one_then_two _ _ _ lineTower_disjoint
      (by rw [Nat.card_congr (lineIndexEquiv 0)]; simp)
      (by rw [Nat.card_congr (lineIndexEquiv 1)]; simp)
  have hpointBarcode :
      mapperBarcodeOrderFree ℚ pointHeight pointTower pointRefinement 0 = {bar02, bar12} :=
    barcode_of_one_then_two _ _ _ (fun _ i j hij => absurd (Subsingleton.elim i j) hij)
      (by
        rw [Nat.card_congr (pointIndexEquiv 0), Nat.card_eq_one_iff_exists]
        refine ⟨⟨false, by norm_num [pointHeight, pointTower]⟩, ?_⟩
        rintro ⟨b, hb⟩
        cases b
        · rfl
        · norm_num [pointHeight, pointTower] at hb)
      (by
        rw [Nat.card_congr (pointIndexEquiv 1), Nat.card_congr (Equiv.subtypeUnivEquiv fun b => by
          cases b <;> norm_num [pointHeight, pointTower])]
        simp)
  have hbar := hlineBarcode.trans hpointBarcode.symm
  have hlineRanks :=
    (mapperBarcodeOrderFree_eq_iff ℚ (ContinuousMap.id ℝ) lineTower lineRefinement 0
      (mapperBarcodeOrderFree ℚ pointHeight pointTower pointRefinement 0)).mp hbar
  have hpointRanks :=
    (mapperBarcodeOrderFree_eq_iff ℚ pointHeight pointTower pointRefinement 0
      (mapperBarcodeOrderFree ℚ pointHeight pointTower pointRefinement 0)).mp rfl
  apply iso_of_equal_ranks ℚ (ContinuousMap.id ℝ) pointHeight lineTower pointTower
    lineRefinement pointRefinement 0
  intro q t h
  exact (hlineRanks q t h).trans (hpointRanks q t h).symm

end Modules

/-! ## Graph heights -/

section Graph

open TDA.Reeb TDA.Reeb.GraphPL TDA.Reeb.RGraph TDA.Mapper.GraphPL

/-- The path `0 - 1 - 2` on a vertex type in universe `1`. -/
private abbrev clientGraph : SimpleGraph (ULift.{1} (Fin 3)) :=
  (SimpleGraph.pathGraph 3).comap ULift.down

private noncomputable def lowHeight (v : ULift.{1} (Fin 3)) : ℝ := ![0, 1, 0] v.down
private noncomputable def highHeight (v : ULift.{1} (Fin 3)) : ℝ := ![1 / 2, 3, 0] v.down

private theorem abs_lowHeight_sub_le (v : ULift.{1} (Fin 3)) :
    |lowHeight v - highHeight v| ≤ ((2 : ℝ≥0) : ℝ) := by
  rcases v with ⟨v⟩
  fin_cases v <;> norm_num [lowHeight, highHeight, abs_le]

private theorem constructible_low : IsConstructibleHeight (plHeight clientGraph lowHeight) :=
  isConstructibleHeight_plHeight clientGraph lowHeight

private theorem constructible_high : IsConstructibleHeight (plHeight clientGraph highHeight) :=
  isConstructibleHeight_plHeight clientGraph highHeight

/-- The vertexwise error bounds the distance of the heights on the graph realization. -/
private theorem graph_distance_le :
    constructibleHeightDistance constructible_low constructible_high ≤ (2 : ℝ≥0) :=
  constructibleHeightDistance_plHeight_le clientGraph abs_lowHeight_sub_le

/-- The bound for the interval path components of the two heights. -/
private theorem graph_components_distance_le :
    interleavingDistance (intervalComponents (plHeight clientGraph lowHeight))
      (intervalComponents (plHeight clientGraph highHeight)) ≤ (2 : ℝ≥0) :=
  (constructibleHeightDistance_eq_interleavingDistance constructible_low
    constructible_high).symm.trans_le graph_distance_le

/-- The bound for the functional distortion distance of the selected Reeb graphs. -/
private theorem graph_functionalDistortion_le :
    dFD (reebGraphOfHeight constructible_low) (reebGraphOfHeight constructible_high) ≤
      3 * (2 : ℝ≥0) := by
  refine (dFD_le_three_mul_geometricInterleavingDistance _ _).trans ?_
  rw [← constructibleHeightDistance_eq_geometricInterleavingDistance]
  gcongr
  exact graph_distance_le

/-- The displacement of the maximal vertex height shows that the bound is attained. The lower
bound is a statement about graphs on `Fin 3`, reached through `Equiv.ulift`. -/
private theorem graph_distance_eq :
    constructibleHeightDistance constructible_low constructible_high = (2 : ℝ≥0) := by
  refine le_antisymm graph_distance_le ?_
  rw [constructibleHeightDistance_plHeight_of_equiv Equiv.ulift]
  refine le_trans ?_ (ofReal_abs_sup'_sub_le_geometricInterleavingDistance_graphPLReebGraph _ _ _)
  have hlow : Finset.univ.sup' Finset.univ_nonempty (lowHeight ∘ Equiv.ulift.symm) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ => by fin_cases i <;> norm_num [lowHeight])
      (Finset.le_sup'_of_le _ (Finset.mem_univ (1 : Fin 3)) (by norm_num [lowHeight]))
  have hhigh : Finset.univ.sup' Finset.univ_nonempty (highHeight ∘ Equiv.ulift.symm) = 3 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ => by fin_cases i <;> norm_num [highHeight])
      (Finset.le_sup'_of_le _ (Finset.mem_univ (1 : Fin 3)) (by norm_num [highHeight]))
  rw [hlow, hhigh]
  norm_num

end Graph

end TDA.Mapper.RelabelRefinementClientExamples
