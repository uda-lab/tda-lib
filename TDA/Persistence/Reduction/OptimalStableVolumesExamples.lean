import TDA.Persistence.Reduction.OptimalVolumes
import TDA.Persistence.Reduction.StableVolumes
import TDA.Persistence.Reduction.DelayedEdgeReduction
import TDA.Persistence.Reduction.FilledTriangleReduction
import TDA.Persistence.Reduction.PersistentVolumesExamples

namespace TDA.Persistence.Reduction.Examples.OptimalStableVolumes

universe u

open TDA.Persistence TDA.Simplicial TDA.Filtration TDA.Persistence.Reduction

private abbrev DE := DelayedEdge.C.toPre
private abbrev FT := FilledTriangle.C.toPre

local notation "Z₂" => ZMod 2

private local instance : NeZero (faceCount DE) := ⟨by decide⟩
private local instance : NeZero (faceCount FT) := ⟨by decide⟩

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

example : ∃ v : Chain FT Z₂ 2,
    IsOptimalVolume Z₂ FilledTriangle.e filledBirth filledDeath v :=
  exists_optimalVolume_of_isPersistencePair Z₂ FilledTriangle.e
    filledBirth filledDeath filledPair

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

private abbrev SQ := SquareVolume.C.toPre

private local instance : NeZero (faceCount SQ) := ⟨by decide⟩

namespace SquareVolumeReal

private def f : FilterFunction SQ ℝ where
  value s := (SquareVolume.f.value s : ℝ)
  mono := by
    intro s t hst
    exact_mod_cast SquareVolume.f.mono hst

private noncomputable def e : CompatibleOrder f where
  enum := SquareVolume.e.enum
  face_lt := SquareVolume.e.face_lt
  monotone := by
    intro i j hij
    change (SquareVolume.f.value (SquareVolume.e.enum i) : ℝ) ≤
      (SquareVolume.f.value (SquareVolume.e.enum j) : ℝ)
    exact_mod_cast SquareVolume.e.monotone hij

end SquareVolumeReal

private noncomputable def squareBirth : Face SQ 1 :=
  indexedFace SquareVolumeReal.e 7 1 (by decide)

private noncomputable def square012 : Face SQ 2 :=
  indexedFace SquareVolumeReal.e 9 2 (by decide)

private noncomputable def squareDeath : Face SQ 2 :=
  indexedFace SquareVolumeReal.e 10 2 (by decide)

private theorem squareBirthIndex :
    degreewiseFaceIndex SquareVolumeReal.e 1 squareBirth = ⟨7, by decide⟩ := by
  simp [squareBirth, degreewiseFaceIndex_indexedFace]
  apply Fin.ext
  rfl

private theorem square012Index :
    degreewiseFaceIndex SquareVolumeReal.e 2 square012 = ⟨9, by decide⟩ := by
  simp [square012, degreewiseFaceIndex_indexedFace]
  apply Fin.ext
  rfl

private theorem squareDeathIndex :
    degreewiseFaceIndex SquareVolumeReal.e 2 squareDeath = ⟨10, by decide⟩ := by
  simp [squareDeath, degreewiseFaceIndex_indexedFace]
  apply Fin.ext
  rfl

private theorem squareReal_reduced_eq :
    reducedFaceBoundary Z₂ SquareVolumeReal.e = reducedFaceBoundary Z₂ SquareVolume.e := by
  rfl

private theorem squarePair :
    IsPersistencePair Z₂ SquareVolumeReal.e squareBirth squareDeath := by
  apply (isPersistencePair_iff_columnPivot Z₂ SquareVolumeReal.e squareBirth squareDeath).2
  have h : List.ofFn (fun i : Fin (faceCount SQ) =>
      columnPivot ((reducedFaceBoundary Z₂ SquareVolumeReal.e).col i)) =
      List.ofFn ![none, none, none, none, some (1 : Fin (faceCount SQ)),
        some (2 : Fin (faceCount SQ)), some (3 : Fin (faceCount SQ)), none, none,
        some (8 : Fin (faceCount SQ)), some (7 : Fin (faceCount SQ))] := by
    have hpivots := SquareVolume.square_pivots
    rw [← squareReal_reduced_eq] at hpivots
    exact hpivots
  have hp := congrFun (List.ofFn_injective h) (10 : Fin (faceCount SQ))
  have hp' : columnPivot ((reducedFaceBoundary Z₂ SquareVolumeReal.e).col 10) =
      some (7 : Fin (faceCount SQ)) := by
    norm_num at hp
    exact hp
  simpa [squareBirth, squareDeath, degreewiseFaceIndex_indexedFace] using hp'

private theorem squareBirthGrade :
    SquareVolumeReal.f.value ⟨squareBirth.1, squareBirth.2.1⟩ = 1 := by
  change ((squareBirth.1.card - 1 : ℕ) : ℝ) = 1
  rw [squareBirth.2.2]
  norm_num

private theorem square012Grade :
    SquareVolumeReal.f.value ⟨square012.1, square012.2.1⟩ = 2 := by
  change ((square012.1.card - 1 : ℕ) : ℝ) = 2
  rw [square012.2.2]
  norm_num

private theorem squareEdgeGrade (s : Face SQ 1) :
    SquareVolumeReal.f.value ⟨s.1, s.2.1⟩ = 1 := by
  change ((s.1.card - 1 : ℕ) : ℝ) = 1
  rw [s.2.2]
  norm_num

private theorem square012_ne_death : square012 ≠ squareDeath := by
  intro h
  have hindex := congrArg (degreewiseFaceIndex SquareVolumeReal.e 2) h
  rw [square012Index, squareDeathIndex] at hindex
  have hvalue := congrArg Fin.val hindex
  norm_num at hvalue

private noncomputable def squareUpperVolume : Chain SQ Z₂ 2 :=
  Finsupp.single squareDeath (1 : Z₂) + Finsupp.single square012 (1 : Z₂)

private theorem squareDeath_mem_upper : squareDeath ∈ squareUpperVolume.support := by
  rw [Finsupp.mem_support_iff]
  simp [squareUpperVolume, square012_ne_death]

private theorem square012_mem_upper : square012 ∈ squareUpperVolume.support := by
  rw [Finsupp.mem_support_iff]
  simp [squareUpperVolume, square012_ne_death]

private theorem squareDeath_support_subset :
    (Finsupp.single squareDeath (1 : Z₂)).support ⊆ squareUpperVolume.support := by
  intro s hs
  have hval : (Finsupp.single squareDeath (1 : Z₂)) s ≠ 0 :=
    Finsupp.mem_support_iff.mp hs
  by_cases h : s = squareDeath
  · subst s
    exact squareDeath_mem_upper
  · simp [h] at hval

private theorem squareDeath_stableCandidate :
    Finsupp.single squareDeath (1 : Z₂) ∈
      stableVolumeCandidates Z₂ SquareVolumeReal.e squareBirth squareDeath 1 := by
  classical
  simp only [stableVolumeCandidates, Set.mem_ofPred_eq]
  refine ⟨by simp, ?_, ?_⟩
  · intro s hs
    by_cases hsd : s = squareDeath
    · exact Or.inl hsd
    · have hzero : (Finsupp.single squareDeath (1 : Z₂)) s = 0 := by simp [hsd]
      exact (hs hzero).elim
  · intro s hgrade _hbefore
    have hsgrade : SquareVolumeReal.f.value ⟨s.1, s.2.1⟩ = 1 := squareEdgeGrade s
    rw [squareBirthGrade, hsgrade] at hgrade
    norm_num at hgrade

private theorem squareUpper_stableCandidate :
    squareUpperVolume ∈
      stableVolumeCandidates Z₂ SquareVolumeReal.e squareBirth squareDeath 1 := by
  classical
  simp only [stableVolumeCandidates, Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp [squareUpperVolume, square012_ne_death]
  · intro s hs
    by_cases hsd : s = squareDeath
    · exact Or.inl hsd
    · by_cases hs012 : s = square012
      · subst s
        refine Or.inr ⟨?_, ?_⟩
        · rw [square012Index, squareDeathIndex]
          decide
        · rw [squareBirthGrade, square012Grade]
          norm_num
      · have hzero : squareUpperVolume s = 0 := by
          simp [squareUpperVolume, hsd, hs012]
        exact (hs hzero).elim
  · intro s hgrade _hbefore
    have hsgrade : SquareVolumeReal.f.value ⟨s.1, s.2.1⟩ = 1 := squareEdgeGrade s
    rw [squareBirthGrade, hsgrade] at hgrade
    norm_num at hgrade

private theorem squareLower_isStableSubVolume :
    IsStableSubVolume Z₂ SquareVolumeReal.e squareBirth squareDeath 1 squareUpperVolume
      (Finsupp.single squareDeath (1 : Z₂)) := by
  refine ⟨⟨squareDeath_stableCandidate, squareDeath_support_subset⟩, ?_⟩
  intro w hw
  have hdeath : squareDeath ∈ w.support := by
    rw [Finsupp.mem_support_iff, hw.1.1]
    exact one_ne_zero
  have hsingle : (Finsupp.single squareDeath (1 : Z₂)).support.card = 1 := by simp
  rw [hsingle]
  exact Finset.card_pos.mpr ⟨squareDeath, hdeath⟩

private theorem squareLower_support_lt_upper :
    (Finsupp.single squareDeath (1 : Z₂)).support.card < squareUpperVolume.support.card := by
  have hsubset :
      ({squareDeath, square012} : Finset (Face SQ 2)) ⊆ squareUpperVolume.support := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with hdeath | h012
    · subst s
      exact squareDeath_mem_upper
    · subst s
      exact square012_mem_upper
  have htwo : 2 ≤ squareUpperVolume.support.card := by
    calc
      2 = ({squareDeath, square012} : Finset (Face SQ 2)).card := by
        exact Finset.card_pair square012_ne_death.symm
      _ ≤ squareUpperVolume.support.card := Finset.card_le_card hsubset
  have hsingle : (Finsupp.single squareDeath (1 : Z₂)).support.card = 1 := by simp
  omega

example : IsPersistencePair Z₂ SquareVolumeReal.e squareBirth squareDeath := squarePair

example : squareUpperVolume ∈
    stableVolumeCandidates Z₂ SquareVolumeReal.e squareBirth squareDeath 1 :=
  squareUpper_stableCandidate

example : SquareVolumeReal.f.value ⟨squareBirth.1, squareBirth.2.1⟩ + 1 =
    SquareVolumeReal.f.value ⟨square012.1, square012.2.1⟩ := by
  rw [squareBirthGrade, square012Grade]
  norm_num

example : square012 ∈ squareUpperVolume.support := square012_mem_upper

example : square012 ∉ (Finsupp.single squareDeath (1 : Z₂)).support := by
  rw [Finsupp.mem_support_iff]
  simp [square012_ne_death]

example :
    (Finsupp.single squareDeath (1 : Z₂)).support.card < squareUpperVolume.support.card :=
  squareLower_support_lt_upper

example : IsStableSubVolume Z₂ SquareVolumeReal.e squareBirth squareDeath 1
    squareUpperVolume (Finsupp.single squareDeath (1 : Z₂)) :=
  squareLower_isStableSubVolume

end TDA.Persistence.Reduction.Examples.OptimalStableVolumes
