import TDA.Sheaf.PLClosedFaceSections

/-!
# Sections over three arms

The three edges have a common vertex of height zero and distinct tips of height one.
-/

noncomputable section

open CategoryTheory Limits DerivedCategory TopologicalSpace HomologicalComplex
open TDA.Simplicial TDA.Topology
open TDA.Sheaf.FiniteClosedResolution
open TDA.Sheaf.BandConvolution

namespace TDA.Sheaf.FiniteClosedComparisonExamples

attribute [local instance] HasDerivedCategory.standard

/-- The endpoints of the arm with label `i`. -/
def armVertices (i : Fin 3) : Finset (Fin 4) := {0, i.succ}

/-- Three edges with their common center and three tips. -/
def tripod : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ ∃ i : Fin 3, s ⊆ armVertices i}
  isRelLowerSet_faces := by
    rintro s ⟨hs, i, hsi⟩
    refine ⟨hs, ?_⟩
    intro t hts ht
    exact ⟨ht, i, hts.trans hsi⟩

/-- The center has height zero and the tips have height one. -/
def height (v : Fin 4) : ℝ := if v = 0 then 0 else 1

/-- The realization of the three arms. -/
abbrev X := TopCat.of (Realization tripod)

/-- All three arm labels. -/
abbrev J : Finset (Fin 3) := Finset.univ

/-- The closed edges in the realization. -/
abbrev A : Fin 3 → Set X := faces tripod armVertices

/-- The affine extension of the heights on the arms. -/
abbrev f : X ⟶ realLine := realizationHeight tripod height

/-- The constant rational sheaf on the three arms. -/
abbrev F : TopologicalSheaf (ModuleCat.{0} ℚ) X :=
  constSh ℚ X (pointCoefficients ℚ)

/-- The open window `(l, 2)` used by the three-arm regressions. -/
abbrev O (l : ℝ) : Opens realLine := ⟨Set.Ioo l 2, isOpen_Ioo⟩

private theorem arm_mem (i : Fin 3) : armVertices i ∈ tripod := by
  change (armVertices i).Nonempty ∧ ∃ j : Fin 3, armVertices i ⊆ armVertices j
  exact ⟨by simp [armVertices], i, Finset.Subset.rfl⟩

private theorem center_mem : ({0} : Finset (Fin 4)) ∈ tripod := by
  change ({0} : Finset (Fin 4)).Nonempty ∧
    ∃ i : Fin 3, ({0} : Finset (Fin 4)) ⊆ armVertices i
  exact ⟨by simp, 0, by simp [armVertices]⟩

private theorem height_tip (i : Fin 3) : height i.succ = 1 := by
  simp [height]

private theorem armValid : ∀ i ∈ J, armVertices i ∈ tripod := by
  intro i _
  exact arm_mem i

/-- Each of the arms is closed. -/
theorem arms_closed : ∀ i ∈ J, IsClosed (A i) := by
  intro i _
  exact isClosed_closedFace tripod (armVertices i)

/-- The three arms cover the realization. -/
theorem cover : ∀ x : X, ∃ i ∈ J, x ∈ A i := by
  intro x
  obtain ⟨i, hxi⟩ := (show ∃ i : Fin 3, x.val.weights.support ⊆ armVertices i from
    x.property.2)
  exact ⟨i, Finset.mem_univ i, hxi⟩

private theorem common_single (i : Fin 3) :
    commonVertices armVertices {i} = armVertices i := by
  classical
  ext v
  simp [commonVertices, armVertices]

private theorem common_all : commonVertices armVertices J = {0} := by
  classical
  ext v
  simp only [commonVertices, J, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  revert v
  decide

private theorem range_center :
    Set.range (closedFaceHeight tripod {0} height) = {0} := by
  obtain ⟨v, hv, w, hw, hr⟩ :=
    range_closedFaceHeight_eq_Icc_vertexHeights center_mem height
  have hv0 : v = (0 : Fin 4) := by simpa using hv
  have hw0 : w = (0 : Fin 4) := by simpa using hw
  rw [hr, hv0, hw0]
  simp [height]

private theorem range_arm_le (i : Fin 3) {y : ℝ}
    (hy : y ∈ Set.range (closedFaceHeight tripod (armVertices i) height)) : y ≤ 1 := by
  obtain ⟨v, _, w, _, hr⟩ :=
    range_closedFaceHeight_eq_Icc_vertexHeights (arm_mem i) height
  rw [hr] at hy
  exact hy.2.trans (by unfold height; split <;> norm_num)

private theorem windowOrdConnected (l : ℝ) :
    ((O l : Opens realLine) : Set ℝ).OrdConnected := by
  change (Set.Ioo l 2).OrdConnected
  exact Set.ordConnected_Ioo

/-- The three windows are nested from the full overlap to the excluded tips. -/
theorem nested : O 0 ≤ O (-1) ∧ O 1 ≤ O 0 := by
  exact ⟨Set.Ioo_subset_Ioo (by norm_num : (-1 : ℝ) ≤ 0) le_rfl,
    Set.Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1) le_rfl⟩

/-- All three closed arms meet the wide window at their common center. -/
theorem triple_hit : hit A f J (O (-1)) := by
  erw [hit_faces_iff tripod armVertices height J (O (-1)), common_all, range_center]
  exact ⟨0, by norm_num [O], by simp⟩

/-- The common center is removed when zero becomes an excluded endpoint. -/
theorem triple_miss : ¬ hit A f J (O 0) := by
  erw [hit_faces_iff tripod armVertices height J (O 0), common_all, range_center]
  rintro ⟨y, hy, hy0⟩
  obtain rfl := Set.mem_singleton_iff.mp hy0
  exact lt_irrefl _ hy.1

/-- Each individual arm still meets the middle window at its tip. -/
theorem arm_hit (i : Fin 3) : hit A f {i} (O 0) := by
  erw [hit_faces_iff tripod armVertices height {i} (O 0), common_single]
  refine ⟨1, by norm_num [O], ?_⟩
  rw [← height_tip i]
  exact height_mem_range_closedFaceHeight (arm_mem i) height (by simp [armVertices])

/-- The open window `(1,2)` misses each arm because its height is at most one. -/
theorem endpoint_miss (i : Fin 3) : ¬ hit A f {i} (O 1) := by
  erw [hit_faces_iff tripod armVertices height {i} (O 1), common_single]
  rintro ⟨y, hyU, hyR⟩
  exact (not_lt_of_ge (range_arm_le i hyR)) hyU.1

/-- The wide-window scalar generator for the triple overlap is invertible. -/
theorem triple_scalar : IsIso (u ℚ A f J (O (-1))) := by
  exact isIso_u_faces ℚ tripod armVertices height armValid (by simp [J]) (by simp)
    (windowOrdConnected (-1)) triple_hit

/-- Each arm has an invertible scalar generator in the middle window. -/
theorem arm_scalar (i : Fin 3) : IsIso (u ℚ A f {i} (O 0)) := by
  exact isIso_u_faces ℚ tripod armVertices height armValid (by simp) (by simp [J])
    (windowOrdConnected 0) (arm_hit i)

private theorem scalar_ne_zero {M : ModuleCat.{0} ℚ}
    (g : ModuleCat.of ℚ ℚ ⟶ M) (_hg : IsIso g) : g ≠ 0 := by
  have hinj : Function.Injective g.hom := (ModuleCat.mono_iff_injective g).1 inferInstance
  intro hz
  apply (one_ne_zero : (1 : ℚ) ≠ 0)
  exact hinj (by simp [hz])

/-- Restriction to the window above the tips kills each nonzero arm generator. -/
theorem arm_restrict (i : Fin 3) :
    u ℚ A f {i} (O 0) ≫ (openSectionsRestr ℚ
      ((Opens.map f).monotone nested.2)).app (piece A F {i}) = 0 ∧
    u ℚ A f {i} (O 0) ≠ 0 := by
  constructor
  · have hz := isZero_sections_of_miss A f F (endpoint_miss i)
    exact hz.eq_of_tgt _ _
  · exact scalar_ne_zero _ (arm_scalar i)

/-- Restriction from the triple overlap vanishes after its center is excluded. -/
theorem triple_restrict :
    u ℚ A f J (O (-1)) ≫ (openSectionsRestr ℚ
      ((Opens.map f).monotone nested.1)).app (piece A F J) = 0 ∧
    u ℚ A f J (O (-1)) ≠ 0 := by
  constructor
  · have hz := isZero_sections_of_miss A f F triple_miss
    exact hz.eq_of_tgt _ _
  · exact scalar_ne_zero _ triple_scalar

/-- The degree-two restriction has a nonzero kernel when the center drops out. -/
theorem triple_cochain_loss : ¬ Mono ((res J A F arms_closed f nested.1).f 2) := by
  let : HasFiniteBiproducts (TopologicalSheaf (ModuleCat.{0} ℚ) X) := Abelian.hasFiniteBiproducts
  let s : Face (simplexOn J) 2 := ⟨J, ⟨by simp [J], Finset.Subset.rfl⟩, by decide⟩
  let G := openSections ℚ ((Opens.map f).obj (O (-1)))
  let τ := openSectionsRestr ℚ ((Opens.map f).monotone nested.1)
  let ι := biproduct.ι (family J A F 2) s
  let π := biproduct.π (family J A F 2) s
  let a := u ℚ A f J (O (-1))
  have split : G.map ι ≫ G.map π = 𝟙 _ := by
    rw [← G.map_comp, biproduct.ι_π_self, G.map_id]
  have hz : a ≫ τ.app (family J A F 2 s) = 0 := triple_restrict.1
  change ¬ Mono (τ.app (term J A F 2))
  intro hm
  have kill : a ≫ G.map ι = 0 := by
    apply (cancel_mono (τ.app (term J A F 2))).mp
    rw [Category.assoc, τ.naturality, ← Category.assoc, hz, zero_comp, zero_comp]
  apply triple_restrict.2
  change a = 0
  rw [← Category.comp_id a, ← split, ← Category.assoc, kill, zero_comp]

/-- Face and window restriction preserve the scalar on the surviving arm pieces. -/
theorem surviving_scalar_compatibility (i : Fin 3) :
    u ℚ A f {i} (O (-1)) ≫ (openSections ℚ ((Opens.map f).obj (O (-1)))).map
      ((subspaceRestrictionMap ℚ (A := locus A {i}) (B := locus A J)
        (fun _ hx j _ => hx j (Finset.mem_univ j))).app F) =
        u ℚ A f J (O (-1)) ∧
    u ℚ A f {i} (O (-1)) ≫ (openSectionsRestr ℚ
      ((Opens.map f).monotone nested.1)).app (piece A F {i}) = u ℚ A f {i} (O 0) := by
  constructor
  · exact u_face ℚ A f (show {i} ⊆ J from Finset.subset_univ _) (O (-1))
  · exact u_res ℚ A f {i} nested.1

/-- The three arms are adapted to each open window ending at two. -/
theorem adapted_window (l : ℝ) : adapted J A F f (O l) :=
  adapted_faces ℚ tripod armVertices height armValid (O l) (windowOrdConnected l)

/-- The derived-section comparison commutes with restriction for every nested pair
of three-arm windows and every natural degree. -/
theorem window_square {l m : ℝ} (i : O m ≤ O l) (d : ℕ) :
    (Plus.homologyFunctor (ModuleCat.{0} ℚ) (d : ℤ)).map
        ((derivedSectionsRestr ℚ i).app
          ((pushforwardPlus ℚ f).obj ((Plus.singleFunctor _ 0).obj F))) ≫
        (FiniteClosedResolution.compare J A F arms_closed f cover (O m)
          (adapted_window m) d).hom =
      (FiniteClosedResolution.compare J A F arms_closed f cover (O l)
        (adapted_window l) d).hom ≫
        homologyMap (res J A F arms_closed f i) d :=
  compare_res J A F arms_closed f cover i (adapted_window l) (adapted_window m) d

end TDA.Sheaf.FiniteClosedComparisonExamples
