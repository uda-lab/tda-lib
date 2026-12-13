import TDA.Sheaf.RationalPLStars
import TDA.Sheaf.PLFaceWindows
import TDA.Topology.Nerve
import TDA.Persistence.Reduction.RipsInput
import TDA.Persistence.Reduction.FiniteInputVertexMap
import Mathlib.Data.Finset.Fin

/-!
# Exact nerves of clipped closed faces

The maximal faces of a rational PL input are indexed once for all windows.
A window clips each closed face by the affine height preimage. The nerve of
this family has an exact, grade-zero simplex list for the finite reducer.
-/

set_option autoImplicit false

namespace TDA.Sheaf.RationalPLNerve

open CategoryTheory TopologicalSpace TDA.Topology TDA.Simplicial
open RationalPointProjection (Pt)
open RationalPLStars RealStratification
open BandConvolution (closedFace closedFaceHeight realizationHeight
  range_closedFaceHeight_eq_Icc_vertexHeights height_mem_range_closedFaceHeight)
open TDA.Persistence.Reduction TDA.Persistence.Reduction.FiniteInput

variable {n : ℕ} (X : PL n) (v : Pt) (a : ℝ)

/-- The distinct nonempty maximal faces, indexed independently of the window. -/
def facets : List (Finset (Fin n)) :=
  let G := (generators X).dedup
  G.filter fun s => decide s.Nonempty && G.all (fun t => decide (¬ s ⊂ t))

/-- The identifiers of the maximal faces of the input. -/
def J : Finset ℕ := Finset.range (facets X).length

/-- The face with the given identifier, extended by the empty face off the identifier set. -/
def τ (i : ℕ) : Finset (Fin n) := ((facets X)[i]?).getD ∅

/-- The vertices common to all the chosen faces. -/
def common (S : Finset ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => ∀ i ∈ S, j ∈ τ X i

/-- Test whether the rational height interval of a nonempty vertex set meets the window. -/
def meets (W : Win) (s : Finset (Fin n)) : Bool :=
  decide s.Nonempty &&
    W.1.all (fun l => W.2.all fun u => decide (l < u)) &&
    W.1.all (fun l => decide (∃ j ∈ s, l < heights X v j)) &&
    W.2.all (fun u => decide (∃ j ∈ s, heights X v j < u))

private def labels {m : ℕ} (L : List (Fin m)) : Finset ℕ :=
  L.toFinset.map Fin.valEmbedding

/-- Enumerate the nerve faces of a rational window in increasing size, all in grade zero. -/
def encode (W : Win) : Input :=
  (DistanceTable.faceLists (facets X).length).filterMap fun L =>
    let S := labels L
    if meets X v W (common X S) then some (S, 0) else none

/-- Each maximal face occurs once in the identifier list. -/
theorem facets_nodup : (facets X).Nodup :=
  (List.nodup_dedup _).filter _

private theorem mem_facets_iff_generator (s : Finset (Fin n)) :
    s ∈ facets X ↔ s ∈ generators X ∧ s.Nonempty ∧
      ∀ t ∈ generators X, ¬ s ⊂ t := by
  simp only [facets, List.mem_filter, List.mem_dedup, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]

/-- The identifier list enumerates precisely the maximal faces of the input complex. -/
theorem mem_facets (s : Finset (Fin n)) :
    s ∈ facets X ↔ s ∈ K X ∧ ∀ t ∈ K X, s ⊆ t → t = s := by
  rw [mem_facets_iff_generator]
  constructor
  · rintro ⟨hs, hsne, hmax⟩
    refine ⟨mem_K.2 ⟨hsne, s, hs, le_rfl⟩, ?_⟩
    intro t ht hst
    obtain ⟨_, u, hu, htu⟩ := mem_K.1 ht
    have hus : u = s := by
      by_contra h
      exact hmax u hu (Finset.ssubset_iff_subset_ne.2 ⟨hst.trans htu, Ne.symm h⟩)
    subst u
    exact Finset.Subset.antisymm htu hst
  · rintro ⟨hs, hmax⟩
    obtain ⟨hsne, t, ht, hst⟩ := mem_K.1 hs
    have generatorFace {u : Finset (Fin n)} (hu : u ∈ generators X) (hsu : s ⊆ u) :
        u ∈ K X := mem_K.2 ⟨hsne.mono hsu, u, hu, le_rfl⟩
    have hts := hmax t (generatorFace ht hst) hst
    refine ⟨hts ▸ ht, hsne, ?_⟩
    intro u hu hsu
    exact (Finset.ssubset_iff_subset_ne.1 hsu).2
      (hmax u (generatorFace hu hsu.subset) hsu.subset).symm

private theorem τ_eq_get (i : Fin (facets X).length) :
    τ X i = (facets X).get i := by
  simp [τ]

/-- Looking up a valid identifier gives a member of the facet list. -/
theorem τ_mem_facets : ∀ i ∈ J X, τ X i ∈ facets X := by
  intro i hi
  let j : Fin (facets X).length := ⟨i, Finset.mem_range.1 hi⟩
  rw [show τ X i = (facets X).get j from τ_eq_get X j]
  exact List.get_mem _ j

/-- Every identifier in the list picks out a face of the input complex. -/
theorem facet_mem : ∀ i ∈ J X, τ X i ∈ K X :=
  fun i hi => ((mem_facets X _).1 (τ_mem_facets X i hi)).1

private theorem exists_facet_superset {s : Finset (Fin n)} (hs : s ∈ K X) :
    ∃ t ∈ facets X, s ⊆ t := by
  let candidates := (generators X).toFinset.filter fun t => s ⊆ t
  obtain ⟨hsne, u, hu, hsu⟩ := mem_K.1 hs
  have hu' : u ∈ candidates := Finset.mem_filter.2 ⟨List.mem_toFinset.2 hu, hsu⟩
  obtain ⟨t, ht, hmax⟩ := candidates.exists_max_image Finset.card ⟨u, hu'⟩
  obtain ⟨htg, hst⟩ := Finset.mem_filter.1 ht
  refine ⟨t, (mem_facets_iff_generator X t).2
    ⟨List.mem_toFinset.1 htg, hsne.mono hst, ?_⟩, hst⟩
  intro r hr htr
  have hr' : r ∈ candidates :=
    Finset.mem_filter.2 ⟨List.mem_toFinset.2 hr, hst.trans htr.subset⟩
  exact (Nat.not_lt_of_ge (hmax r hr')) (Finset.card_lt_card htr)

/-- The closed maximal faces cover the realization of the input complex. -/
theorem facet_cover :
    ∀ x : Realization (K X), ∃ i ∈ J X, x ∈ closedFace (K X) (τ X i) := by
  intro x
  obtain ⟨t, ht, hxt⟩ := exists_facet_superset X x.property
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ht
  refine ⟨i, Finset.mem_range.2 i.isLt, ?_⟩
  change x.val.weights.support ⊆ τ X i
  rwa [τ_eq_get X i]

/-- The closed face of the realization selected by an identifier. -/
def A (i : ℕ) : Set (Realization (K X)) := closedFace (K X) (τ X i)

/-- The affine extension of the scaled vertex heights to the realization. -/
noncomputable abbrev f : TopCat.of (Realization (K X)) ⟶ realLine :=
  realizationHeight (K X) (hReal X v a)

/-- The common closed-face locus has a point over the open window. -/
def hit (S : Finset ℕ) (U : Opens realLine) : Prop :=
  ({x : Realization (K X) | ∀ i ∈ S, x ∈ A X i} ∩ (f X v a ⁻¹' (U : Set ℝ))).Nonempty

/-- The nerve of the closed maximal faces clipped by the height preimage of the open window. -/
def N (U : Opens realLine) : PreAbstractSimplicialComplex ℕ :=
  TDA.Topology.nerve fun i =>
    {x : Realization (K X) | i ∈ J X ∧ x ∈ A X i ∧ f X v a x ∈ U}

/-- A nerve face is a nonempty collection of valid identifiers with a common point in the clip. -/
theorem mem_N (S : Finset ℕ) (U : Opens realLine) :
    S ∈ N X v a U ↔ S.Nonempty ∧ S ⊆ J X ∧ hit X v a S U := by
  unfold N
  rw [mem_nerve_iff]
  constructor
  · rintro ⟨hs, x, hx⟩
    obtain ⟨i, hi⟩ := hs
    exact ⟨⟨i, hi⟩, fun j hj => (hx j hj).1, x, fun j hj => (hx j hj).2.1, (hx i hi).2.2⟩
  · rintro ⟨hs, hj, x, hx, hu⟩
    exact ⟨hs, x, fun i hi => ⟨hj hi, hx i hi, hu⟩⟩

/-- Nested opens give a nerve inclusion on the common set of identifiers. -/
theorem incl {W U : Opens realLine} (i : W ≤ U) : N X v a W ≤ N X v a U :=
  nerve_mono fun _ _ hx => ⟨hx.1, hx.2.1, i hx.2.2⟩

/-- Intersecting any collection of closed faces keeps exactly their common allowed vertices. -/
theorem locus_eq (S : Finset ℕ) :
    {x : Realization (K X) | ∀ i ∈ S, x ∈ A X i} = closedFace (K X) (common X S) := by
  ext x
  change (∀ i ∈ S, x.val.weights.support ⊆ τ X i) ↔ x.val.weights.support ⊆ common X S
  constructor
  · intro hx j hj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => hx i hi hj⟩
  · intro hx i hi j hj
    exact (Finset.mem_filter.1 (hx hj)).2 i hi

private theorem hit_iff_interval (S : Finset ℕ) (U : Opens realLine)
    (hs : S.Nonempty) (hj : S ⊆ J X) :
    hit X v a S U ↔ ∃ h : (common X S).Nonempty,
      ((U : Set ℝ) ∩ Set.Icc ((common X S).inf' h (hReal X v a))
        ((common X S).sup' h (hReal X v a))).Nonempty := by
  let s := common X S
  let height := hReal X v a
  have hhit : hit X v a S U ↔
      ((U : Set ℝ) ∩ Set.range (closedFaceHeight (K X) s height)).Nonempty := by
    unfold hit
    rw [locus_eq]
    constructor
    · rintro ⟨x, hx, hu⟩
      exact ⟨f X v a x, hu, ⟨⟨x, hx⟩, rfl⟩⟩
    · rintro ⟨_, hu, ⟨x, rfl⟩⟩
      exact ⟨x.val, x.property, hu⟩
  rw [hhit]
  by_cases hn : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    have hsub : s ⊆ τ X i :=
      fun j hj' => (Finset.mem_filter.1 hj').2 i hi
    have hface := ((K X).isRelLowerSet_faces (facet_mem X i (hj hi))).2 hsub hn
    obtain ⟨p, hp, q, hq, hr⟩ := range_closedFaceHeight_eq_Icc_vertexHeights hface height
    have hall (j : Fin n) (hj' : j ∈ s) : height j ∈ Set.Icc (height p) (height q) :=
      hr ▸ height_mem_range_closedFaceHeight hface height hj'
    have hlo : s.inf' hn height = height p :=
      le_antisymm (Finset.inf'_le height hp) (Finset.le_inf' hn height fun j hj' => (hall j hj').1)
    have hhi : s.sup' hn height = height q :=
      le_antisymm (Finset.sup'_le hn height fun j hj' => (hall j hj').2) (Finset.le_sup' height hq)
    rw [hr]
    exact ⟨fun h => ⟨hn, by rwa [hlo, hhi]⟩, fun ⟨hn', h⟩ => by
      rw [hlo, hhi] at h
      exact h⟩
  · constructor
    · rintro ⟨_, _, ⟨x, rfl⟩⟩
      exact (hn (x.val.val.support_weights_nonempty.mono x.property)).elim
    · exact fun ⟨h, _⟩ => (hn h).elim

/-- The common face must be nonempty and its closed height interval must meet the open window. -/
theorem simplex_iff (S : Finset ℕ) (U : Opens realLine) :
    S ∈ N X v a U ↔ S.Nonempty ∧ S ⊆ J X ∧
      ∃ h : (common X S).Nonempty,
        ((U : Set ℝ) ∩ Set.Icc ((common X S).inf' h (hReal X v a))
          ((common X S).sup' h (hReal X v a))).Nonempty := by
  rw [mem_N]
  exact and_congr_right fun hs => and_congr_right fun hj =>
    hit_iff_interval X v a S U hs hj

/-- Real windows with strict optional bounds are order-connected. -/
theorem ord_Ω (W : Win) : (Ω a W : Set ℝ).OrdConnected := by
  constructor
  intro x hx y hy z hz
  exact mem_Ω.2 ⟨fun l hl => ((mem_Ω.1 hx).1 l hl).trans_le hz.1,
    fun u hu => hz.2.trans_lt ((mem_Ω.1 hy).2 u hu)⟩

private theorem exists_in_Icc_between {m M L B : ℝ} (hm : m ≤ M)
    (hLB : L < B) (hLM : L < M) (hmB : m < B) :
    ∃ x, (L < x ∧ x < B) ∧ m ≤ x ∧ x ≤ M := by
  by_cases hL : L < m
  · exact ⟨m, ⟨hL, hmB⟩, le_rfl, hm⟩
  by_cases hB : M < B
  · exact ⟨M, ⟨hLM, hB⟩, hm, le_rfl⟩
  obtain ⟨x, hLx, hxB⟩ := exists_between hLB
  exact ⟨x, ⟨hLx, hxB⟩, (le_of_not_gt hL).trans hLx.le, hxB.le.trans (le_of_not_gt hB)⟩

private theorem inter_Ω_Icc_nonempty_iff (W : Win) {m M : ℝ} (hm : m ≤ M) :
    ((Ω a W : Set ℝ) ∩ Set.Icc m M).Nonempty ↔
      (∀ l ∈ W.1, ∀ u ∈ W.2, a * (l : ℝ) < a * (u : ℝ)) ∧
      (∀ l ∈ W.1, a * (l : ℝ) < M) ∧ (∀ u ∈ W.2, m < a * (u : ℝ)) := by
  constructor
  · rintro ⟨x, hx, hmx, hxM⟩
    obtain ⟨hl, hu⟩ := mem_Ω.1 hx
    exact ⟨fun l h u h' => (hl l h).trans (hu u h'), fun l h => (hl l h).trans_le hxM,
      fun u h => hmx.trans_lt (hu u h)⟩
  · rcases W with ⟨_ | l, _ | u⟩
    · intro _
      exact ⟨m, mem_Ω.2 (by simp), le_rfl, hm⟩
    · intro h
      exact ⟨m, mem_Ω.2 (by simpa using h.2.2), le_rfl, hm⟩
    · intro h
      exact ⟨M, mem_Ω.2 (by simpa using h.2.1), hm, le_rfl⟩
    · intro h
      obtain ⟨x, hx, hmx, hxM⟩ :=
        exists_in_Icc_between hm (by simpa using h.1) (by simpa using h.2.1)
          (by simpa using h.2.2)
      exact ⟨x, mem_Ω.2 (by simpa using hx), hmx, hxM⟩

/-- Rational clipping agrees with nonempty intersection of the actual clipped closed faces. -/
theorem meets_iff (ha : 0 < a) (W : Win) {S : Finset ℕ}
    (hs : S.Nonempty) (hj : S ⊆ J X) :
    meets X v W (common X S) = true ↔ hit X v a S (Ω a W) := by
  rw [hit_iff_interval X v a S _ hs hj]
  by_cases h : (common X S).Nonempty
  · let height := hReal X v a
    have hm : (common X S).inf' h height ≤ (common X S).sup' h height := by
      obtain ⟨j, hj'⟩ := h
      exact (Finset.inf'_le height hj').trans (Finset.le_sup' height hj')
    have he : (∃ h' : (common X S).Nonempty,
        ((Ω a W : Set ℝ) ∩ Set.Icc ((common X S).inf' h' height)
          ((common X S).sup' h' height)).Nonempty) ↔
        ((Ω a W : Set ℝ) ∩ Set.Icc ((common X S).inf' h height)
          ((common X S).sup' h height)).Nonempty :=
      ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨h, h'⟩⟩
    rw [he, inter_Ω_Icc_nonempty_iff a W hm]
    rcases W with ⟨_ | l, _ | u⟩ <;>
      simp [meets, h, and_assoc, Finset.lt_sup'_iff, Finset.inf'_lt_iff,
        height, hReal, mul_lt_mul_iff_right₀ ha]
  · simp [meets, h]

private theorem labels_nonempty {m : ℕ} {L : List (Fin m)}
    (hL : L ∈ DistanceTable.faceLists m) : (labels L).Nonempty :=
  ((List.toFinset_nonempty_iff _).2 (DistanceTable.mem_faceLists.1 hL).1).map

private theorem labels_subset_J (L : List (Fin (facets X).length)) : labels L ⊆ J X := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hi
  exact Finset.mem_range.2 j.isLt

private theorem mem_encode_iff (ha : 0 < a) (W : Win) (e : Entry) :
    e ∈ encode X v W ↔ e.2 = 0 ∧ e.1 ∈ N X v a (Ω a W) := by
  unfold encode
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨L, hL, he⟩
    dsimp only at he
    split at he
    · cases he
      have hn := labels_nonempty hL
      have hj := labels_subset_J X L
      exact ⟨rfl, (mem_N X v a _ _).2 ⟨hn, hj, (meets_iff X v a ha W hn hj).1 ‹_›⟩⟩
    · simp at he
  · rintro ⟨he, hs⟩
    obtain ⟨hn, hj, hh⟩ := (mem_N X v a _ _).1 hs
    let lift := e.1.attachFin fun i hi => Finset.mem_range.1 (hj hi)
    let L := lift.sort
    have hl : labels L = e.1 := by
      simp [labels, L, lift, Finset.map_valEmbedding_attachFin]
    have hL : L ∈ DistanceTable.faceLists (facets X).length := by
      refine DistanceTable.mem_faceLists.2 ⟨?_, (Finset.sortedLT_sort lift).pairwise⟩
      exact (List.toFinset_nonempty_iff _).1 (Finset.map_nonempty.1 (hl.symm ▸ hn))
    refine ⟨L, hL, ?_⟩
    dsimp only
    rw [hl, ite_eq_left ((meets_iff X v a ha W hn hj).2 hh)]
    exact congrArg some (Prod.ext rfl he.symm)

private theorem faceLists_pairwise_length (m : ℕ) :
    (DistanceTable.faceLists m).Pairwise (fun L M => L.length ≤ M.length) := by
  unfold DistanceTable.faceLists
  rw [List.pairwise_flatMap]
  refine ⟨fun k _ => List.pairwise_iff_get.2 (fun i j _ => ?_), ?_⟩
  · rw [(List.mem_sublistsLen.1 (List.mem_reverse.1 (List.get_mem _ i))).2,
      (List.mem_sublistsLen.1 (List.mem_reverse.1 (List.get_mem _ j))).2]
  · refine List.pairwise_lt_range.imp ?_
    intro k l hkl L hL M hM
    rw [(List.mem_sublistsLen.1 (List.mem_reverse.1 hL)).2,
      (List.mem_sublistsLen.1 (List.mem_reverse.1 hM)).2]
    omega

private theorem encode_pairwise (W : Win) :
    (encode X v W).Pairwise (fun e d => e.1.card ≤ d.1.card ∧ e.1 ≠ d.1) := by
  unfold encode
  rw [List.pairwise_filterMap]
  refine ((faceLists_pairwise_length _).and DistanceTable.nodup_faceLists).imp_of_mem ?_
  intro L M hL hM h e he d hd
  dsimp only at he hd
  split at he <;> try simp at he
  split at hd <;> try simp at hd
  cases he
  cases hd
  have hL' := (DistanceTable.mem_faceLists.1 hL).2
  have hM' := (DistanceTable.mem_faceLists.1 hM).2
  refine ⟨?_, ?_⟩
  · simpa only [labels, Finset.card_map, List.toFinset_card_of_nodup (hL'.imp ne_of_lt),
      List.toFinset_card_of_nodup (hM'.imp ne_of_lt)] using h.1
  · intro heq
    have ht := Finset.map_injective _ heq
    apply h.2
    exact ((List.toFinset_sort (· ≤ ·) (hL'.imp ne_of_lt)).2 (hL'.imp le_of_lt)).symm.trans
      (ht ▸ (List.toFinset_sort (· ≤ ·) (hM'.imp ne_of_lt)).2 (hM'.imp le_of_lt))

/-- The list is valid for the finite reducer and its grade-zero sublevel is the clipped nerve. -/
theorem encode_ok (ha : 0 < a) (W : Win) :
    ∃ h : Valid (encode X v W),
      (gradeFilter (encode X v W) h).sublevel 0 = N X v a (Ω a W) := by
  let xs := encode X v W
  have hget (i : Fin xs.length) := (mem_encode_iff X v a ha W _).1 (List.get_mem xs i)
  have hpw := List.pairwise_iff_get.1 (encode_pairwise X v W)
  have hv : Valid xs := by
    refine ⟨fun i => ((N X v a (Ω a W)).isRelLowerSet_faces (hget i).2).1, ?_, ?_, ?_, ?_⟩
    · rw [faces, List.Nodup, List.pairwise_map]
      exact (encode_pairwise X v W).imp fun h => h.2
    · intro i t ht htn
      have hN := ((N X v a (Ω a W)).isRelLowerSet_faces (hget i).2).2
        (Finset.mem_powerset.1 ht) htn
      exact List.mem_map.2 ⟨(t, 0), (mem_encode_iff X v a ha W _).2 ⟨rfl, hN⟩, rfl⟩
    · intro i j hij
      by_contra hn
      rcases lt_or_eq_of_le (le_of_not_gt hn) with hji | hji
      · exact (Nat.not_lt_of_ge (hpw j i hji).1) (Finset.card_lt_card hij)
      · subst j
        exact ssubset_irrefl _ hij
    · intro i j _
      simpa only [(hget i).1, (hget j).1] using (le_rfl : (0 : ℤ) ≤ 0)
  refine ⟨hv, PreAbstractSimplicialComplex.ext ?_⟩
  ext S
  change S ∈ (gradeFilter xs hv).sublevel 0 ↔ S ∈ N X v a (Ω a W)
  rw [mem_sublevel_iff_list]
  constructor
  · rintro ⟨i, rfl, _⟩
    exact (hget i).2
  · intro h
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 ((mem_encode_iff X v a ha W (S, 0)).2 ⟨rfl, h⟩)
    exact ⟨i, congrArg Prod.fst hi, (congrArg Prod.snd hi).le⟩

/-- The identity on the stable labels passes the finite vertex-map check for nested windows. -/
theorem nested_vertexMapInput (ha : 0 < a) {W U : Win} (i : Ω a W ≤ Ω a U) :
    VertexMapInput (encode X v W) (encode X v U) 0 0 id := by
  obtain ⟨hW, eW⟩ := encode_ok X v a ha W
  obtain ⟨hU, eU⟩ := encode_ok X v a ha U
  refine ⟨hW, hU, (vertexMapCondition_iff _ _ hW hU 0 0 id).2 ?_⟩
  rw [eW, eU]
  intro S hS
  rw [Finset.image_id]
  change S ∈ (N X v a (Ω a U)).faces
  exact incl X v a i hS

end TDA.Sheaf.RationalPLNerve
