import TDA.Persistence.Reduction.OptimalVolumes
import TDA.Persistence.Reduction.StableVolumes
import TDA.Persistence.Reduction.DelayedEdgeReduction
import TDA.Persistence.Reduction.FilledTriangleReduction

namespace TDA.Persistence.Reduction.Examples.OptimalStableVolumes

universe u

open TDA.Persistence TDA.Simplicial TDA.Filtration TDA.Persistence.Reduction

private abbrev DE := DelayedEdge.C.toPre
private abbrev FT := FilledTriangle.C.toPre

local notation "Z₂" => ZMod 2

private local instance : NeZero (faceCount DE) := ⟨by decide⟩
private local instance : NeZero (faceCount FT) := ⟨by decide⟩

private theorem prefixComplex_le_self {V : Type*} [LinearOrder V]
    {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]
    {α : Type*} [LinearOrder α] {f : FilterFunction K α}
    (e : CompatibleOrder f) (t : ℕ) : e.prefixComplex t ≤ K := by
  intro s hs
  exact ((e.mem_prefixComplex t s).mp hs).1

private theorem boundary_single_coeff
    {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] (R : Type*) [CommRing R] {p : ℕ}
    (b : Face K p) (d : Face K (p + 1)) :
    (boundary K R p (Finsupp.single d (1 : R))) b =
      ∑ i : Fin (p + 2),
        if deletedFace K p d i = b then (-1 : R) ^ (i : ℕ) else 0 := by
  classical
  rw [boundary_single]
  rw [smul_apply, one_smul, sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hdel : deletedFace K p d i = b
  · simp [hdel]
  · simp [hdel]

private theorem boundary_single_faceBoundaryMatrix
    {V : Type u} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] {α : Type*} [LinearOrder α]
    {f : FilterFunction K α} (k : Type u) [Field k] [DecidableEq k] {p : ℕ}
    (e : CompatibleOrder f) (b : Face K p) (d : Face K (p + 1)) :
    (boundary K k p (Finsupp.single d (1 : k))) b =
      faceBoundaryMatrix (K := K) k e (degreewiseFaceIndex (K := K) e p b)
        (degreewiseFaceIndex (K := K) e (p + 1) d) := by
  have hcoeff := boundary_single_coeff (K := K) k b d
  letI : Fintype (Face K (p + 1)) := Fintype.ofFinite _
  have hentry := faceBoundaryMatrix_of_degree (K := K) k e
    (degreewiseFaceIndex (K := K) e p b)
    (degreewiseFaceIndex (K := K) e (p + 1) d) p
    (degreewiseFaceIndex_degree e p b) (degreewiseFaceIndex_degree e (p + 1) d)
  rw [indexedFace_degreewiseFaceIndex e p b,
    indexedFace_degreewiseFaceIndex e (p + 1) d] at hentry
  have hmatrix := boundaryMatrix_apply K k p b d
  rw [hmatrix] at hentry
  exact hcoeff.trans hentry.symm

private noncomputable def filledBirth : Face FT 1 :=
  indexedFace FilledTriangle.e 5 1 (by decide)

private noncomputable def filledDeath : Face FT 2 :=
  indexedFace FilledTriangle.e 6 2 (by decide)

private theorem filledBirthIndex :
    degreewiseFaceIndex FilledTriangle.e 1 filledBirth = ⟨5, by decide⟩ := by
  simp [filledBirth, degreewiseFaceIndex_indexedFace]
  apply Fin.ext
  rfl

private theorem filledDeathIndex :
    degreewiseFaceIndex FilledTriangle.e 2 filledDeath = ⟨6, by decide⟩ := by
  simp [filledDeath, degreewiseFaceIndex_indexedFace]
  apply Fin.ext
  rfl

private theorem filledFaceCount : faceCount FT = 7 := by decide

private theorem filledPair :
    IsPersistencePair Z₂ FilledTriangle.e filledBirth filledDeath := by
  apply (isPersistencePair_iff_columnPivot Z₂ FilledTriangle.e filledBirth filledDeath).2
  have h : List.ofFn (fun i : Fin (faceCount FT) =>
      columnPivot ((reducedFaceBoundary Z₂ FilledTriangle.e).col i)) =
      List.ofFn ![none, none, none, some (1 : Fin (faceCount FT)),
        some (2 : Fin (faceCount FT)), none, some (5 : Fin (faceCount FT))] :=
    FilledTriangle.filled_pivots
  have hp := congrFun (List.ofFn_injective h) (6 : Fin (faceCount FT))
  have hp' : columnPivot ((reducedFaceBoundary Z₂ FilledTriangle.e).col 6) =
      some (5 : Fin (faceCount FT)) := by
    norm_num at hp
    exact hp
  simpa [filledBirth, filledDeath, degreewiseFaceIndex_indexedFace] using hp'

private theorem filledDeath_mem : Finsupp.single filledDeath (1 : Z₂) ∈
    persistentVolumes Z₂ FilledTriangle.e filledBirth filledDeath := by
  classical
  simp only [persistentVolumes, Set.mem_ofPred_eq]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hsd : s = filledDeath
    · subst s
      have hlt : (⟨5, by decide⟩ : Fin (faceCount FT)) < ⟨6, by decide⟩ := by
        rw [← filledBirthIndex, ← filledDeathIndex]
        exact filledPair.index_lt
      rw [filledDeathIndex, filledBirthIndex] at hs
      rcases hs with hs | hs
      · exact ((not_le_of_gt hlt) hs).elim
      · exact (lt_irrefl _ hs).elim
    · simp [hsd]
  · have hboundary :
        (boundary FT Z₂ 1 (Finsupp.single filledDeath (1 : Z₂))) filledBirth = 1 := by
      have h := boundary_single_faceBoundaryMatrix Z₂ FilledTriangle.e filledBirth filledDeath
      rw [FilledTriangle.faceBoundaryMatrix_eq_expected] at h
      simpa [filledBirth, filledDeath, degreewiseFaceIndex_indexedFace,
        FilledTriangle.expected, filledFaceCount] using h
    rw [hboundary]
    exact one_ne_zero
  · intro s hsBirth hsDeath
    rw [filledBirthIndex] at hsBirth
    rw [filledDeathIndex] at hsDeath
    have hb : 5 < (degreewiseFaceIndex FilledTriangle.e 1 s).val :=
      Fin.lt_def.mp hsBirth
    have hd : (degreewiseFaceIndex FilledTriangle.e 1 s).val < 6 :=
      Fin.lt_def.mp hsDeath
    omega

private theorem filledDeath_isOptimalVolume :
    IsOptimalVolume Z₂ FilledTriangle.e filledBirth filledDeath
      (Finsupp.single filledDeath (1 : Z₂)) := by
  refine ⟨filledDeath_mem, ?_⟩
  intro w hw
  have hsingle : (Finsupp.single filledDeath (1 : Z₂)).support.card = 1 := by simp
  rw [hsingle]
  have hdeath : filledDeath ∈ w.support := by
    rw [Finsupp.mem_support_iff, hw.1]
    exact one_ne_zero
  exact Finset.card_pos.mpr ⟨filledDeath, hdeath⟩

example : ∃ v : Chain FT Z₂ 2,
    v ∈ persistentVolumes Z₂ FilledTriangle.e filledBirth filledDeath :=
  exists_persistentVolume_of_isPersistencePair Z₂ FilledTriangle.e
    filledBirth filledDeath filledPair

example : IsOptimalVolume Z₂ FilledTriangle.e filledBirth filledDeath
    (Finsupp.single filledDeath (1 : Z₂)) := filledDeath_isOptimalVolume

example : ¬ ∃ z : simplicialBoundaries
    (FilledTriangle.e.prefixComplex (degreewiseFaceIndex FilledTriangle.e 2 filledDeath).val)
      Z₂ 1,
    chainIncl Z₂ (prefixComplex_le_self FilledTriangle.e
      (degreewiseFaceIndex FilledTriangle.e 2 filledDeath).val) 1 z.1.1 =
      boundary FT Z₂ 1 (Finsupp.single filledDeath (1 : Z₂)) :=
  persistentVolume_boundary_not_boundary_before_death Z₂ FilledTriangle.e
    filledBirth filledDeath filledPair (Finsupp.single filledDeath 1) filledDeath_mem

namespace DelayedEdgeReal

private def f : FilterFunction DE ℝ where
  value s := (DelayedEdge.f.value s : ℝ)
  mono := by
    intro s t hst
    exact_mod_cast DelayedEdge.f.mono hst

private noncomputable def e : CompatibleOrder f where
  enum := DelayedEdge.e.enum
  face_lt := DelayedEdge.e.face_lt
  monotone := by
    intro i j hij
    change (DelayedEdge.f.value (DelayedEdge.e.enum i) : ℝ) ≤
      (DelayedEdge.f.value (DelayedEdge.e.enum j) : ℝ)
    exact_mod_cast DelayedEdge.e.monotone hij

end DelayedEdgeReal

private noncomputable def delayedBirth : Face DE 0 :=
  indexedFace DelayedEdgeReal.e 1 0 (by decide)

private noncomputable def delayedDeath : Face DE 1 :=
  indexedFace DelayedEdgeReal.e 2 1 (by decide)

private theorem delayedBirthIndex :
    degreewiseFaceIndex DelayedEdgeReal.e 0 delayedBirth = ⟨1, by decide⟩ := by
  simp [delayedBirth, degreewiseFaceIndex_indexedFace]
  apply Fin.ext
  rfl

private theorem delayedDeathIndex :
    degreewiseFaceIndex DelayedEdgeReal.e 1 delayedDeath = ⟨2, by decide⟩ := by
  simp [delayedDeath, degreewiseFaceIndex_indexedFace]
  apply Fin.ext
  rfl

private theorem delayedFaceCount : faceCount DE = 3 := by decide

private theorem delayedReal_faceBoundaryMatrix_eq_expected :
    faceBoundaryMatrix Z₂ DelayedEdgeReal.e = DelayedEdge.expected := by
  have hmatrix : faceBoundaryMatrix Z₂ DelayedEdgeReal.e =
      faceBoundaryMatrix Z₂ DelayedEdge.e := by
    rfl
  rw [hmatrix]
  exact DelayedEdge.faceBoundaryMatrix_eq_expected

private theorem delayedReal_reduced_eq :
    reducedFaceBoundary Z₂ DelayedEdgeReal.e = reducedFaceBoundary Z₂ DelayedEdge.e := by
  rfl

private theorem delayedRealPair :
    IsPersistencePair Z₂ DelayedEdgeReal.e delayedBirth delayedDeath := by
  apply (isPersistencePair_iff_columnPivot Z₂ DelayedEdgeReal.e delayedBirth delayedDeath).2
  have h : List.ofFn (fun i : Fin (faceCount DE) =>
      columnPivot ((reducedFaceBoundary Z₂ DelayedEdgeReal.e).col i)) =
      List.ofFn ![none, none, some (1 : Fin (faceCount DE))] := by
    have hpivots := DelayedEdge.delayed_edge_pivots
    rw [← delayedReal_reduced_eq] at hpivots
    exact hpivots
  have hp := congrFun (List.ofFn_injective h) (2 : Fin (faceCount DE))
  have hp' : columnPivot ((reducedFaceBoundary Z₂ DelayedEdgeReal.e).col 2) =
      some (1 : Fin (faceCount DE)) := by
    norm_num at hp
    exact hp
  simpa [delayedBirth, delayedDeath, degreewiseFaceIndex_indexedFace] using hp'

private theorem delayedReal_vertex_grade (s : Face DE 0) :
    DelayedEdgeReal.f.value ⟨s.1, s.2.1⟩ = 5 := by
  simp [DelayedEdgeReal.f, DelayedEdge.f, s.2.2]

private theorem delayedReal_edgeFaces_subsingleton : Subsingleton (Face DE 1) := by
  apply Fintype.card_le_one_iff_subsingleton.mp
  decide

private theorem delayedBoundaryAtBirth :
    (boundary DE Z₂ 0 (Finsupp.single delayedDeath (1 : Z₂))) delayedBirth = 1 := by
  have h := boundary_single_faceBoundaryMatrix Z₂ DelayedEdgeReal.e delayedBirth delayedDeath
  rw [delayedReal_faceBoundaryMatrix_eq_expected] at h
  simpa [delayedBirth, delayedDeath, degreewiseFaceIndex_indexedFace,
    DelayedEdge.expected, delayedFaceCount] using h

private theorem delayedDeath_mem : Finsupp.single delayedDeath (1 : Z₂) ∈
    persistentVolumes Z₂ DelayedEdgeReal.e delayedBirth delayedDeath := by
  classical
  simp only [persistentVolumes, Set.mem_ofPred_eq]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hsd : s = delayedDeath
    · subst s
      have hlt : (⟨1, by decide⟩ : Fin (faceCount DE)) < ⟨2, by decide⟩ := by
        rw [← delayedBirthIndex, ← delayedDeathIndex]
        exact delayedRealPair.index_lt
      rw [delayedDeathIndex, delayedBirthIndex] at hs
      rcases hs with hs | hs
      · exact ((not_le_of_gt hlt) hs).elim
      · exact (lt_irrefl _ hs).elim
    · simp [hsd]
  · rw [delayedBoundaryAtBirth]
    exact one_ne_zero
  · intro s hsBirth hsDeath
    rw [delayedBirthIndex] at hsBirth
    rw [delayedDeathIndex] at hsDeath
    have hb : 1 < (degreewiseFaceIndex DelayedEdgeReal.e 0 s).val :=
      Fin.lt_def.mp hsBirth
    have hd : (degreewiseFaceIndex DelayedEdgeReal.e 0 s).val < 2 :=
      Fin.lt_def.mp hsDeath
    omega

private theorem delayedDeath_stableCandidate :
    Finsupp.single delayedDeath (1 : Z₂) ∈
      stableVolumeCandidates Z₂ DelayedEdgeReal.e delayedBirth delayedDeath 1 := by
  classical
  simp only [stableVolumeCandidates, Set.mem_ofPred_eq]
  refine ⟨by simp, ?_, ?_⟩
  · intro s hs
    by_cases hsd : s = delayedDeath
    · exact Or.inl hsd
    · have hzero : (Finsupp.single delayedDeath (1 : Z₂)) s = 0 := by
        simp [hsd]
      exact (hs hzero).elim
  · intro s hgrade _hbefore
    rw [delayedReal_vertex_grade delayedBirth, delayedReal_vertex_grade s] at hgrade
    norm_num at hgrade

private theorem delayedDeath_isOptimalVolume :
    IsOptimalVolume Z₂ DelayedEdgeReal.e delayedBirth delayedDeath
      (Finsupp.single delayedDeath (1 : Z₂)) := by
  refine ⟨delayedDeath_mem, ?_⟩
  intro w hw
  have hsingle : (Finsupp.single delayedDeath (1 : Z₂)).support.card = 1 := by simp
  rw [hsingle]
  have hdeath : delayedDeath ∈ w.support := by
    rw [Finsupp.mem_support_iff, hw.1]
    exact one_ne_zero
  exact Finset.card_pos.mpr ⟨delayedDeath, hdeath⟩

private theorem delayedDeath_isStableVolume :
    IsStableVolume Z₂ DelayedEdgeReal.e delayedBirth delayedDeath 1
      (Finsupp.single delayedDeath (1 : Z₂)) := by
  refine ⟨delayedDeath_stableCandidate, ?_⟩
  intro w hw
  have hsingle : (Finsupp.single delayedDeath (1 : Z₂)).support.card = 1 := by simp
  rw [hsingle]
  have hdeath : delayedDeath ∈ w.support := by
    rw [Finsupp.mem_support_iff, hw.1]
    exact one_ne_zero
  exact Finset.card_pos.mpr ⟨delayedDeath, hdeath⟩

private theorem delayedDeath_stableSubVolume_mem :
    Finsupp.single delayedDeath (1 : Z₂) ∈
      stableSubVolumes Z₂ DelayedEdgeReal.e delayedBirth delayedDeath 1
        (Finsupp.single delayedDeath (1 : Z₂)) := by
  exact ⟨delayedDeath_stableCandidate, Finset.Subset.refl _⟩

private theorem delayedDeath_isStableSubVolume :
    IsStableSubVolume Z₂ DelayedEdgeReal.e delayedBirth delayedDeath 1
      (Finsupp.single delayedDeath (1 : Z₂)) (Finsupp.single delayedDeath (1 : Z₂)) := by
  refine ⟨delayedDeath_stableSubVolume_mem, ?_⟩
  intro w hw
  exact delayedDeath_isStableVolume.2 w hw.1

example : IsPersistencePair Z₂ DelayedEdgeReal.e delayedBirth delayedDeath := delayedRealPair

example : Finsupp.single delayedDeath (1 : Z₂) ∈
    stableVolumeCandidates Z₂ DelayedEdgeReal.e delayedBirth delayedDeath 1 :=
  delayedDeath_stableCandidate

example : ¬ (stableVolumeCandidates Z₂ DelayedEdgeReal.e delayedBirth delayedDeath 0).Nonempty := by
  rintro ⟨v, hv⟩
  have hsingle : v = Finsupp.single delayedDeath (1 : Z₂) := by
    ext s
    have hs : s = delayedDeath := delayedReal_edgeFaces_subsingleton.elim s delayedDeath
    subst s
    simpa using hv.1
  have hgrade :
      DelayedEdgeReal.f.value ⟨delayedBirth.1, delayedBirth.2.1⟩ + (0 : ℝ) ≤
        DelayedEdgeReal.f.value ⟨delayedBirth.1, delayedBirth.2.1⟩ := by
    simp [delayedReal_vertex_grade]
  have hbefore :
      degreewiseFaceIndex DelayedEdgeReal.e 0 delayedBirth <
        degreewiseFaceIndex DelayedEdgeReal.e 1 delayedDeath := by
    rw [delayedBirthIndex, delayedDeathIndex]
    decide
  have hzero := hv.2.2 delayedBirth hgrade hbefore
  rw [hsingle, delayedBoundaryAtBirth] at hzero
  exact one_ne_zero hzero

example : IsOptimalVolume Z₂ DelayedEdgeReal.e delayedBirth delayedDeath
    (Finsupp.single delayedDeath (1 : Z₂)) := delayedDeath_isOptimalVolume

example : IsStableVolume Z₂ DelayedEdgeReal.e delayedBirth delayedDeath 1
    (Finsupp.single delayedDeath (1 : Z₂)) := delayedDeath_isStableVolume

example : IsStableSubVolume Z₂ DelayedEdgeReal.e delayedBirth delayedDeath 1
    (Finsupp.single delayedDeath (1 : Z₂)) (Finsupp.single delayedDeath (1 : Z₂)) :=
  delayedDeath_isStableSubVolume

example : ∃ v : Chain DE Z₂ 1,
    IsStableVolume Z₂ DelayedEdgeReal.e delayedBirth delayedDeath 1 v :=
  exists_isStableVolume_of_nonempty Z₂ DelayedEdgeReal.e delayedBirth delayedDeath 1
    ⟨Finsupp.single delayedDeath (1 : Z₂), delayedDeath_stableCandidate⟩

example : ∃ v : Chain DE Z₂ 1,
    IsStableSubVolume Z₂ DelayedEdgeReal.e delayedBirth delayedDeath 1
      (Finsupp.single delayedDeath (1 : Z₂)) v :=
  exists_isStableSubVolume_of_nonempty Z₂ DelayedEdgeReal.e delayedBirth delayedDeath 1
    (Finsupp.single delayedDeath (1 : Z₂))
    ⟨Finsupp.single delayedDeath (1 : Z₂), delayedDeath_stableSubVolume_mem⟩

end TDA.Persistence.Reduction.Examples.OptimalStableVolumes
