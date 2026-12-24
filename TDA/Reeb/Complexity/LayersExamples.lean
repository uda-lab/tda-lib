import TDA.Reeb.Complexity.Layers

open TDA.Reeb CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity.Examples

noncomputable section

/-- The single-level rational grid at height `0`. -/
def oneLevelGrid : Grid 0 where
  q _ := 0
  increasing := by
    intro i j hij
    omega

/-- A one-level diagram with `k.val` vertex labels and no gap labels. -/
def oneLevelLayers (k : Fin 3) : Layers 0 where
  verts _ := k.val
  arcs := Fin.elim0
  left e := Fin.elim0 e
  right e := Fin.elim0 e

/-- The one-level diagram with no vertices and no gaps. -/
def zeroVertices : Layers 0 := oneLevelLayers 0

/-- The one-level diagram with one vertex and no gaps. -/
def oneVertex : Layers 0 := oneLevelLayers 1

/-- The one-level diagram with two vertices and no gaps. -/
def twoVertices : Layers 0 := oneLevelLayers 2

/-- The three one-level diagrams are isomorphic exactly when their vertex counts agree. -/
theorem oneLevel_isoYes_iff_eq (a b : Fin 3) :
    IsoYes oneLevelGrid (oneLevelLayers a) (oneLevelLayers b) ↔ a = b := by
  constructor
  · intro h
    obtain ⟨f, hv, _⟩ :=
      (isoYes_iff_bijective oneLevelGrid (oneLevelLayers a) (oneLevelLayers b)).1 h
    have hcard := Fintype.card_congr (Equiv.ofBijective (f.v 0) (hv 0))
    have hval : a.val = b.val :=
      (Fintype.card_fin a.val).symm.trans
        (hcard.trans (Fintype.card_fin b.val))
    exact Fin.ext hval
  · intro hab
    subst b
    apply (isoYes_iff oneLevelGrid (oneLevelLayers a) (oneLevelLayers a)).2
    exact ⟨Iso.refl _⟩

/-- The three one-level diagrams interleave at radius zero exactly when their vertex counts
agree. -/
theorem oneLevel_reebAt_zero_iff_eq (a b : Fin 3) :
    ReebAt oneLevelGrid (oneLevelLayers a) (oneLevelLayers b) 0 ↔ a = b := by
  constructor
  · intro h
    obtain ⟨i⟩ := (reebAt_iff oneLevelGrid (oneLevelLayers a) (oneLevelLayers b) 0).1 h
    have hs : IsoYes oneLevelGrid (oneLevelLayers a) (oneLevelLayers b) :=
      ⟨RGraph.IsRGraph.ι.mapIso i.toIso⟩
    exact (oneLevel_isoYes_iff_eq a b).1 hs
  · intro hab
    subst b
    apply (reebAt_iff oneLevelGrid (oneLevelLayers a) (oneLevelLayers a) 0).2
    exact (RGraph.GeometricInterleaving.nonempty_zero_iff).2 ⟨Iso.refl _⟩

/-- The two-level rational grid with heights `0` and `1`. -/
def twoLevelGrid : Grid 1 where
  q i := (i.val : ℚ)
  increasing := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *

/-- Two distinct arc labels share the unique vertex at each of the levels `0` and `1`. -/
abbrev parallelArcs : Layers 1 where
  verts _ := 1
  arcs _ := 2
  left _ _ := 0
  right _ _ := 0

/-- One arc joins the unique vertices at the levels `0` and `1`. -/
abbrev singleArc : Layers 1 where
  verts _ := 1
  arcs _ := 1
  left _ _ := 0
  right _ _ := 0

/-- The finite-data map that swaps the two parallel arc labels and fixes both vertices. -/
def parallelSwap : parallelArcs.data.Hom parallelArcs.data where
  v _ := id
  e _ := Equiv.swap (0 : Fin 2) 1
  left_comm _ _ := rfl
  right_comm _ _ := rfl

/-- Applying the parallel-arc swap twice gives the identity finite-data map. -/
theorem parallelSwap_square :
    parallelSwap.comp parallelSwap = FiniteReebData.Hom.id parallelArcs.data := by
  apply FiniteReebData.Hom.ext
  · funext i x
    simp [parallelSwap, FiniteReebData.Hom.comp, FiniteReebData.Hom.id]
  · funext e x
    fin_cases x <;> simp [parallelSwap, FiniteReebData.Hom.comp,
      FiniteReebData.Hom.id]

/-- The parallel-arc swap is not the identity finite-data map. -/
theorem parallelSwap_ne_id : parallelSwap ≠ FiniteReebData.Hom.id parallelArcs.data := by
  intro h
  have h0 := congrArg (fun f : parallelArcs.data.Hom parallelArcs.data => f.e 0 (0 : Fin 2)) h
  have hswap : parallelSwap.e 0 (0 : Fin 2) = (1 : Fin 2) := by simp [parallelSwap]
  rw [hswap] at h0
  simp [FiniteReebData.Hom.id] at h0

/-- The parallel-arc diagram has exactly two components on its regular gap. -/
theorem parallel_gap_components : Nonempty
    (((parallelArcs.data.toCosheaf twoLevelGrid.real).obj
      (twoLevelGrid.real.K 0)) ≃ Fin 2) :=
  ⟨(parallelArcs.data.edgeLabel twoLevelGrid.real 0).symm⟩

/-- The single-arc diagram has exactly one component on its regular gap. -/
theorem single_gap_components : Nonempty
    (((singleArc.data.toCosheaf twoLevelGrid.real).obj
      (twoLevelGrid.real.K 0)) ≃ Fin 1) :=
  ⟨(singleArc.data.edgeLabel twoLevelGrid.real 0).symm⟩

/-- The parallel-arc and single-arc diagrams are not isomorphic over the common grid. -/
theorem parallel_not_iso_single :
    ¬ IsoYes twoLevelGrid parallelArcs singleArc := by
  intro h
  obtain ⟨f, _, he⟩ := (isoYes_iff_bijective twoLevelGrid parallelArcs singleArc).1 h
  have hcard := Fintype.card_congr (Equiv.ofBijective (f.e 0) (he 0))
  norm_num at hcard

/-- The parallel-arc and single-arc diagrams do not interleave at radius zero. -/
theorem parallel_not_reebAt_single :
    ¬ ReebAt twoLevelGrid parallelArcs singleArc 0 := by
  intro h
  obtain ⟨i⟩ := (reebAt_iff twoLevelGrid parallelArcs singleArc 0).1 h
  exact parallel_not_iso_single ⟨RGraph.IsRGraph.ι.mapIso i.toIso⟩

end

end TDA.Reeb.Complexity.Examples
