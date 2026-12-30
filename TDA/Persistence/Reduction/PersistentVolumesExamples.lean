import TDA.Persistence.Reduction.PersistentVolumes
import TDA.Persistence.Reduction.DelayedEdgeReduction
import TDA.Persistence.Reduction.FilledTriangleReduction

namespace TDA.Persistence.Reduction.Examples

universe u

open TDA.Persistence TDA.Simplicial TDA.Filtration

local notation "Z₂" => ZMod 2

private theorem prefixComplex_le_self {V : Type*} [LinearOrder V]
    {K : PreAbstractSimplicialComplex V} [Fintype (TotalFace K)]
    {α : Type*} [LinearOrder α] {f : FilterFunction K α}
    (e : CompatibleOrder f) (t : ℕ) : e.prefixComplex t ≤ K := by
  intro s hs
  exact ((e.mem_prefixComplex t s).mp hs).1

private abbrev DE := DelayedEdge.C.toPre
private abbrev FT := FilledTriangle.C.toPre

private local instance : NeZero (faceCount DE) := ⟨by decide⟩
private local instance : NeZero (faceCount FT) := ⟨by decide⟩

private theorem boundary_single_coeff
    {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    [Fintype (TotalFace K)] (R : Type*) [CommRing R] {p : ℕ}
    (b : Face K p) (d : Face K (p + 1)) :
    (boundary K R p (Finsupp.single d (1 : R))) b =
      ∑ i : Fin (p + 2),
        if deletedFace K p d i = b then (-1 : R) ^ (i : ℕ) else 0 := by
  classical
  rw [boundary_single]
  rw [Finsupp.smul_apply, one_smul, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hdel : deletedFace K p d i = b
  · simp [Finsupp.single_apply, hdel]
  · simp [Finsupp.single_apply, hdel, eq_comm]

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

private noncomputable def delayedBirth : Face DE 0 :=
  indexedFace DelayedEdge.e 1 0 (by decide)

private noncomputable def delayedDeath : Face DE 1 :=
  indexedFace DelayedEdge.e 2 1 (by decide)

private theorem delayedBirthIndex :
    degreewiseFaceIndex DelayedEdge.e 0 delayedBirth = ⟨1, by decide⟩ := by
  simp [delayedBirth, degreewiseFaceIndex_indexedFace]
  apply Fin.ext
  rfl

private theorem delayedDeathIndex :
    degreewiseFaceIndex DelayedEdge.e 1 delayedDeath = ⟨2, by decide⟩ := by
  simp [delayedDeath, degreewiseFaceIndex_indexedFace]
  apply Fin.ext
  rfl

private theorem delayedFaceCount : faceCount DE = 3 := by decide

private theorem delayedPair : IsPersistencePair Z₂ DelayedEdge.e delayedBirth delayedDeath := by
  apply (isPersistencePair_iff_columnPivot Z₂ DelayedEdge.e delayedBirth delayedDeath).2
  have h : List.ofFn (fun i : Fin (faceCount DE) =>
      columnPivot ((reducedFaceBoundary Z₂ DelayedEdge.e).col i)) =
      List.ofFn ![none, none, some (1 : Fin (faceCount DE))] :=
    DelayedEdge.delayed_edge_pivots
  have hp := congrFun (List.ofFn_injective h) (2 : Fin (faceCount DE))
  have hp' : columnPivot ((reducedFaceBoundary Z₂ DelayedEdge.e).col 2) =
      some (1 : Fin (faceCount DE)) := by
    norm_num at hp
    exact hp
  simpa [delayedBirth, delayedDeath, degreewiseFaceIndex_indexedFace] using hp'

example : ∃ v : Chain DE Z₂ 1,
    v ∈ persistentVolumes Z₂ DelayedEdge.e delayedBirth delayedDeath :=
  exists_persistentVolume_of_isPersistencePair Z₂ DelayedEdge.e
    delayedBirth delayedDeath delayedPair

private theorem delayedDeath_mem : Finsupp.single delayedDeath (1 : Z₂) ∈
    persistentVolumes Z₂ DelayedEdge.e delayedBirth delayedDeath := by
  classical
  simp only [persistentVolumes, Set.mem_setOf_eq]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hsd : s = delayedDeath
    · subst s
      have hlt : (⟨1, by decide⟩ : Fin (faceCount DE)) < ⟨2, by decide⟩ := by
        rw [← delayedBirthIndex, ← delayedDeathIndex]
        exact delayedPair.index_lt
      rw [delayedDeathIndex, delayedBirthIndex] at hs
      rcases hs with hs | hs
      · exact ((not_le_of_gt hlt) hs).elim
      · exact (lt_irrefl _ hs).elim
    · simp [Finsupp.single_apply, hsd]
  · have hboundary : (boundary DE Z₂ 0 (Finsupp.single delayedDeath (1 : Z₂)))
        delayedBirth = 1 := by
      have h := boundary_single_faceBoundaryMatrix Z₂ DelayedEdge.e delayedBirth delayedDeath
      rw [DelayedEdge.faceBoundaryMatrix_eq_expected] at h
      simpa [delayedBirth, delayedDeath, degreewiseFaceIndex_indexedFace,
        DelayedEdge.expected, delayedFaceCount] using h
    rw [hboundary]
    exact one_ne_zero
  · intro s hsBirth hsDeath
    rw [delayedBirthIndex] at hsBirth
    rw [delayedDeathIndex] at hsDeath
    have hb : 1 < (degreewiseFaceIndex DelayedEdge.e 0 s).val := by
      simpa using Fin.lt_iff_val_lt_val.mp hsBirth
    have hd : (degreewiseFaceIndex DelayedEdge.e 0 s).val < 2 := by
      simpa using Fin.lt_iff_val_lt_val.mp hsDeath
    have : False := by omega
    exact this.elim

example : Finsupp.single delayedDeath (1 : Z₂) ∈
    persistentVolumes Z₂ DelayedEdge.e delayedBirth delayedDeath := delayedDeath_mem

example : ¬ ∃ z : simplicialCycles
    (DelayedEdge.e.prefixComplex (degreewiseFaceIndex DelayedEdge.e 0 delayedBirth).val)
      Z₂ 0,
    chainIncl Z₂ (prefixComplex_le_self DelayedEdge.e
      (degreewiseFaceIndex DelayedEdge.e 0 delayedBirth).val) 0 z.1 =
      boundary DE Z₂ 0 (Finsupp.single delayedDeath (1 : Z₂)) :=
  persistentVolume_boundary_not_cycle_before_birth Z₂ DelayedEdge.e
    delayedBirth delayedDeath _ delayedDeath_mem

example : ∃ z : simplicialCycles
    (DelayedEdge.e.prefixComplex ((degreewiseFaceIndex DelayedEdge.e 0 delayedBirth).val + 1))
      Z₂ 0,
    chainIncl Z₂ (prefixComplex_le_self DelayedEdge.e
      ((degreewiseFaceIndex DelayedEdge.e 0 delayedBirth).val + 1)) 0 z.1 =
      boundary DE Z₂ 0 (Finsupp.single delayedDeath (1 : Z₂)) :=
  persistentVolume_boundary_cycle_at_birth Z₂ DelayedEdge.e
    delayedBirth delayedDeath _ delayedDeath_mem

example : ¬ ∃ z : simplicialBoundaries
    (DelayedEdge.e.prefixComplex (degreewiseFaceIndex DelayedEdge.e 1 delayedDeath).val)
      Z₂ 0,
    chainIncl Z₂ (prefixComplex_le_self DelayedEdge.e
      (degreewiseFaceIndex DelayedEdge.e 1 delayedDeath).val) 0 z.1.1 =
      boundary DE Z₂ 0 (Finsupp.single delayedDeath (1 : Z₂)) :=
  persistentVolume_boundary_not_boundary_before_death Z₂ DelayedEdge.e
    delayedBirth delayedDeath delayedPair (Finsupp.single delayedDeath 1) delayedDeath_mem

example : ∃ z : simplicialBoundaries
    (DelayedEdge.e.prefixComplex ((degreewiseFaceIndex DelayedEdge.e 1 delayedDeath).val + 1))
      Z₂ 0,
    chainIncl Z₂ (prefixComplex_le_self DelayedEdge.e
      ((degreewiseFaceIndex DelayedEdge.e 1 delayedDeath).val + 1)) 0 z.1.1 =
      boundary DE Z₂ 0 (Finsupp.single delayedDeath (1 : Z₂)) :=
  persistentVolume_boundary_boundary_at_death Z₂ DelayedEdge.e
    delayedBirth delayedDeath (Finsupp.single delayedDeath 1) delayedDeath_mem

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

private theorem filledPair : IsPersistencePair Z₂ FilledTriangle.e filledBirth filledDeath := by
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

example : ∃ v : Chain FT Z₂ 2,
    v ∈ persistentVolumes Z₂ FilledTriangle.e filledBirth filledDeath :=
  exists_persistentVolume_of_isPersistencePair Z₂ FilledTriangle.e
    filledBirth filledDeath filledPair

private theorem filledDeath_mem : Finsupp.single filledDeath (1 : Z₂) ∈
    persistentVolumes Z₂ FilledTriangle.e filledBirth filledDeath := by
  classical
  simp only [persistentVolumes, Set.mem_setOf_eq]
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
    · simp [Finsupp.single_apply, hsd]
  · have hboundary : (boundary FT Z₂ 1 (Finsupp.single filledDeath (1 : Z₂)))
        filledBirth = 1 := by
      have h := boundary_single_faceBoundaryMatrix Z₂ FilledTriangle.e filledBirth filledDeath
      rw [FilledTriangle.faceBoundaryMatrix_eq_expected] at h
      simpa [filledBirth, filledDeath, degreewiseFaceIndex_indexedFace,
        FilledTriangle.expected, filledFaceCount] using h
    rw [hboundary]
    exact one_ne_zero
  · intro s hsBirth hsDeath
    rw [filledBirthIndex] at hsBirth
    rw [filledDeathIndex] at hsDeath
    have hb : 5 < (degreewiseFaceIndex FilledTriangle.e 1 s).val := by
      simpa using Fin.lt_iff_val_lt_val.mp hsBirth
    have hd : (degreewiseFaceIndex FilledTriangle.e 1 s).val < 6 := by
      simpa using Fin.lt_iff_val_lt_val.mp hsDeath
    have : False := by omega
    exact this.elim

example : Finsupp.single filledDeath (1 : Z₂) ∈
    persistentVolumes Z₂ FilledTriangle.e filledBirth filledDeath := filledDeath_mem

example : ¬ ∃ z : simplicialCycles
    (FilledTriangle.e.prefixComplex (degreewiseFaceIndex FilledTriangle.e 1 filledBirth).val)
      Z₂ 1,
    chainIncl Z₂ (prefixComplex_le_self FilledTriangle.e
      (degreewiseFaceIndex FilledTriangle.e 1 filledBirth).val) 1 z.1 =
      boundary FT Z₂ 1 (Finsupp.single filledDeath (1 : Z₂)) :=
  persistentVolume_boundary_not_cycle_before_birth Z₂ FilledTriangle.e
    filledBirth filledDeath _ filledDeath_mem

example : ∃ z : simplicialCycles
    (FilledTriangle.e.prefixComplex ((degreewiseFaceIndex FilledTriangle.e 1 filledBirth).val + 1))
      Z₂ 1,
    chainIncl Z₂ (prefixComplex_le_self FilledTriangle.e
      ((degreewiseFaceIndex FilledTriangle.e 1 filledBirth).val + 1)) 1 z.1 =
      boundary FT Z₂ 1 (Finsupp.single filledDeath (1 : Z₂)) :=
  persistentVolume_boundary_cycle_at_birth Z₂ FilledTriangle.e
    filledBirth filledDeath _ filledDeath_mem

example : ¬ ∃ z : simplicialBoundaries
    (FilledTriangle.e.prefixComplex (degreewiseFaceIndex FilledTriangle.e 2 filledDeath).val)
      Z₂ 1,
    chainIncl Z₂ (prefixComplex_le_self FilledTriangle.e
      (degreewiseFaceIndex FilledTriangle.e 2 filledDeath).val) 1 z.1.1 =
      boundary FT Z₂ 1 (Finsupp.single filledDeath (1 : Z₂)) :=
  persistentVolume_boundary_not_boundary_before_death Z₂ FilledTriangle.e
    filledBirth filledDeath filledPair (Finsupp.single filledDeath 1) filledDeath_mem

example : ∃ z : simplicialBoundaries
    (FilledTriangle.e.prefixComplex ((degreewiseFaceIndex FilledTriangle.e 2 filledDeath).val + 1))
      Z₂ 1,
    chainIncl Z₂ (prefixComplex_le_self FilledTriangle.e
      ((degreewiseFaceIndex FilledTriangle.e 2 filledDeath).val + 1)) 1 z.1.1 =
      boundary FT Z₂ 1 (Finsupp.single filledDeath (1 : Z₂)) :=
  persistentVolume_boundary_boundary_at_death Z₂ FilledTriangle.e
    filledBirth filledDeath (Finsupp.single filledDeath 1) filledDeath_mem

namespace SquareVolume

def C : FiniteComplex 4 where
  faces := {{0}, {1}, {2}, {3}, {0,1}, {1,2}, {2,3}, {0,3}, {0,2},
    {0,1,2}, {0,2,3}}
  nonempty := by decide +kernel
  downClosed := by decide +kernel

def f : FilterFunction C.toPre ℕ where
  value s := s.val.card - 1
  mono := fun h => Nat.sub_le_sub_right (Finset.card_le_card h) 1

def enumFun (i : Fin (faceCount C.toPre)) : TotalFace C.toPre :=
  if i.val = 0 then ⟨{0}, by decide⟩
  else if i.val = 1 then ⟨{1}, by decide⟩
  else if i.val = 2 then ⟨{2}, by decide⟩
  else if i.val = 3 then ⟨{3}, by decide⟩
  else if i.val = 4 then ⟨{0,1}, by decide⟩
  else if i.val = 5 then ⟨{1,2}, by decide⟩
  else if i.val = 6 then ⟨{2,3}, by decide⟩
  else if i.val = 7 then ⟨{0,3}, by decide⟩
  else if i.val = 8 then ⟨{0,2}, by decide⟩
  else if i.val = 9 then ⟨{0,1,2}, by decide⟩
  else ⟨{0,2,3}, by decide⟩

noncomputable def e : CompatibleOrder f where
  enum := Equiv.ofBijective enumFun (by decide +kernel)
  face_lt := by decide +kernel
  monotone := by decide +kernel

private local instance : NeZero (faceCount C.toPre) := ⟨by decide⟩

def expected : Matrix (Fin (faceCount C.toPre)) (Fin (faceCount C.toPre)) (ZMod 2) :=
  fun r c =>
    if c.val = 4 then (if r.val = 0 ∨ r.val = 1 then 1 else 0)
    else if c.val = 5 then (if r.val = 1 ∨ r.val = 2 then 1 else 0)
    else if c.val = 6 then (if r.val = 2 ∨ r.val = 3 then 1 else 0)
    else if c.val = 7 then (if r.val = 0 ∨ r.val = 3 then 1 else 0)
    else if c.val = 8 then (if r.val = 0 ∨ r.val = 2 then 1 else 0)
    else if c.val = 9 then (if r.val = 4 ∨ r.val = 5 ∨ r.val = 8 then 1 else 0)
    else if c.val = 10 then (if r.val = 6 ∨ r.val = 7 ∨ r.val = 8 then 1 else 0)
    else 0

private theorem s01 : ({0,1} : Finset (Fin 4)).sort (· ≤ ·) = [0,1] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [Finset.sort_singleton]

private theorem s12 : ({1,2} : Finset (Fin 4)).sort (· ≤ ·) = [1,2] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [Finset.sort_singleton]

private theorem s23 : ({2,3} : Finset (Fin 4)).sort (· ≤ ·) = [2,3] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [Finset.sort_singleton]

private theorem s03 : ({0,3} : Finset (Fin 4)).sort (· ≤ ·) = [0,3] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [Finset.sort_singleton]

private theorem s02 : ({0,2} : Finset (Fin 4)).sort (· ≤ ·) = [0,2] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [Finset.sort_singleton]

private theorem s012 : ({0,1,2} : Finset (Fin 4)).sort (· ≤ ·) = [0,1,2] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [s12]

private theorem s023 : ({0,2,3} : Finset (Fin 4)).sort (· ≤ ·) = [0,2,3] := by
  rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide)]
  simp [s23]

theorem faceBoundaryMatrix_eq_expected : faceBoundaryMatrix (ZMod 2) e = expected := by
  funext i j
  rw [faceBoundaryMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [faceDegree, e, enumFun, expected, indexedFace, deletedFace,
      Fin.sum_univ_two, Fin.sum_univ_three, Finset.orderEmbOfFin_apply,
      s01, s12, s23, s03, s02, s012, s023]
  all_goals decide +kernel

theorem square_pivots :
    List.ofFn (fun j : Fin (faceCount C.toPre) =>
      columnPivot ((reducedFaceBoundary (ZMod 2) e).col j)) =
      [none, none, none, none, some (1 : Fin (faceCount C.toPre)),
        some (2 : Fin (faceCount C.toPre)), some (3 : Fin (faceCount C.toPre)),
        none, none, some (8 : Fin (faceCount C.toPre)),
        some (7 : Fin (faceCount C.toPre))] := by
  rw [reducedFaceBoundary, faceBoundaryMatrix_eq_expected]
  decide +kernel

end SquareVolume

private abbrev SQ := SquareVolume.C.toPre

private local instance : NeZero (faceCount SQ) := ⟨by decide⟩

private noncomputable def squareBirth : Face SQ 1 :=
  indexedFace SquareVolume.e 7 1 (by decide)

private noncomputable def squareDiagonal : Face SQ 1 :=
  indexedFace SquareVolume.e 8 1 (by decide)

private noncomputable def square012 : Face SQ 2 :=
  indexedFace SquareVolume.e 9 2 (by decide)

private noncomputable def squareDeath : Face SQ 2 :=
  indexedFace SquareVolume.e 10 2 (by decide)

private theorem squareBirthIndex :
    degreewiseFaceIndex SquareVolume.e 1 squareBirth = ⟨7, by decide⟩ := by
  simp [squareBirth, degreewiseFaceIndex_indexedFace]
  apply Fin.ext
  rfl

private theorem squareDiagonalIndex :
    degreewiseFaceIndex SquareVolume.e 1 squareDiagonal = ⟨8, by decide⟩ := by
  simp [squareDiagonal, degreewiseFaceIndex_indexedFace]
  apply Fin.ext
  rfl

private theorem square012Index :
    degreewiseFaceIndex SquareVolume.e 2 square012 = ⟨9, by decide⟩ := by
  simp [square012, degreewiseFaceIndex_indexedFace]
  apply Fin.ext
  rfl

private theorem squareDeathIndex :
    degreewiseFaceIndex SquareVolume.e 2 squareDeath = ⟨10, by decide⟩ := by
  simp [squareDeath, degreewiseFaceIndex_indexedFace]
  apply Fin.ext
  rfl

private theorem squarePair : IsPersistencePair Z₂ SquareVolume.e squareBirth squareDeath := by
  apply (isPersistencePair_iff_columnPivot Z₂ SquareVolume.e squareBirth squareDeath).2
  have h : List.ofFn (fun i : Fin (faceCount SQ) =>
      columnPivot ((reducedFaceBoundary Z₂ SquareVolume.e).col i)) =
      List.ofFn ![none, none, none, none, some (1 : Fin (faceCount SQ)),
        some (2 : Fin (faceCount SQ)), some (3 : Fin (faceCount SQ)), none, none,
        some (8 : Fin (faceCount SQ)), some (7 : Fin (faceCount SQ))] := by
    simpa using SquareVolume.square_pivots
  have hp := congrFun (List.ofFn_injective h) (10 : Fin (faceCount SQ))
  have hp' : columnPivot ((reducedFaceBoundary Z₂ SquareVolume.e).col 10) =
      some (7 : Fin (faceCount SQ)) := by
    norm_num at hp
    exact hp
  simpa [squareBirth, squareDeath, degreewiseFaceIndex_indexedFace] using hp'

private theorem square012_ne_death : square012 ≠ squareDeath := by
  intro h
  have hidx := congrArg (degreewiseFaceIndex SquareVolume.e 2) h
  rw [square012Index, squareDeathIndex] at hidx
  norm_num at hidx

private theorem squareTwoTriangle_mem :
    Finsupp.single squareDeath (1 : Z₂) + Finsupp.single square012 1 ∈
      persistentVolumes Z₂ SquareVolume.e squareBirth squareDeath := by
  classical
  simp only [persistentVolumes, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [square012_ne_death]
  · intro s hs
    by_cases hsD : s = squareDeath
    · subst s
      rw [squareDeathIndex, squareBirthIndex] at hs
      norm_num at hs
    · by_cases hs012 : s = square012
      · subst s
        rw [square012Index, squareBirthIndex, squareDeathIndex] at hs
        norm_num at hs
      · simp [hsD, hs012]
  · have hd : (boundary SQ Z₂ 1 (Finsupp.single squareDeath (1 : Z₂))) squareBirth = 1 := by
      have h := boundary_single_faceBoundaryMatrix Z₂ SquareVolume.e squareBirth squareDeath
      rw [SquareVolume.faceBoundaryMatrix_eq_expected] at h
      rw [squareBirthIndex, squareDeathIndex] at h
      norm_num [SquareVolume.expected] at h
      exact h
    have ht : (boundary SQ Z₂ 1 (Finsupp.single square012 (1 : Z₂))) squareBirth = 0 := by
      have h := boundary_single_faceBoundaryMatrix Z₂ SquareVolume.e squareBirth square012
      rw [SquareVolume.faceBoundaryMatrix_eq_expected] at h
      rw [squareBirthIndex, square012Index] at h
      norm_num [SquareVolume.expected] at h
      exact h
    rw [map_add, Finsupp.add_apply, hd, ht]
    norm_num
  · intro s hsBirth hsDeath
    have hval : (degreewiseFaceIndex SquareVolume.e 1 s).val = 8 ∨
        (degreewiseFaceIndex SquareVolume.e 1 s).val = 9 := by
      have hbi : (⟨7, by decide⟩ : Fin (faceCount SQ)) <
          degreewiseFaceIndex SquareVolume.e 1 s := by
        simpa only [squareBirthIndex] using hsBirth
      have hdi : degreewiseFaceIndex SquareVolume.e 1 s <
          (⟨10, by decide⟩ : Fin (faceCount SQ)) := by
        simpa only [Nat.reduceAdd, squareDeathIndex] using hsDeath
      simp only [Fin.lt_def] at hbi hdi
      omega
    have hsDiag : s = squareDiagonal := by
      have hdeg := degreewiseFaceIndex_degree SquareVolume.e 1 s
      rcases hval with h8 | h9
      · have hidx : degreewiseFaceIndex SquareVolume.e 1 s = ⟨8, by decide⟩ :=
          Fin.ext h8
        have hface : SquareVolume.e.enum (degreewiseFaceIndex SquareVolume.e 1 s) =
            (⟨s.1, s.2.1⟩ : TotalFace SQ) :=
          SquareVolume.e.enum.apply_symm_apply _
        have hvalFace :
            (SquareVolume.e.enum (degreewiseFaceIndex SquareVolume.e 1 s)).val = s.1 :=
          congrArg Subtype.val hface
        rw [hidx] at hvalFace
        apply Subtype.ext
        change s.1 = (SquareVolume.e.enum (⟨8, by decide⟩ : Fin (faceCount SQ))).val
        exact hvalFace.symm
      · have hidx : degreewiseFaceIndex SquareVolume.e 1 s = ⟨9, by decide⟩ :=
          Fin.ext h9
        rw [hidx] at hdeg
        norm_num [faceDegree, SquareVolume.e, SquareVolume.enumFun] at hdeg
    rw [hsDiag]
    have hd :
        (boundary SQ Z₂ 1 (Finsupp.single squareDeath (1 : Z₂))) squareDiagonal = 1 := by
      have h := boundary_single_faceBoundaryMatrix Z₂ SquareVolume.e squareDiagonal squareDeath
      rw [SquareVolume.faceBoundaryMatrix_eq_expected] at h
      rw [squareDiagonalIndex, squareDeathIndex] at h
      norm_num [SquareVolume.expected] at h
      exact h
    have ht :
        (boundary SQ Z₂ 1 (Finsupp.single square012 (1 : Z₂))) squareDiagonal = 1 := by
      have h := boundary_single_faceBoundaryMatrix Z₂ SquareVolume.e squareDiagonal square012
      rw [SquareVolume.faceBoundaryMatrix_eq_expected] at h
      rw [squareDiagonalIndex, square012Index] at h
      norm_num [SquareVolume.expected] at h
      exact h
    rw [map_add, Finsupp.add_apply, hd, ht]
    decide +kernel

private theorem squareDeath_not_mem :
    Finsupp.single squareDeath (1 : Z₂) ∉
      persistentVolumes Z₂ SquareVolume.e squareBirth squareDeath := by
  intro hmem
  simp only [persistentVolumes, Set.mem_setOf_eq] at hmem
  have hbefore : degreewiseFaceIndex SquareVolume.e 1 squareBirth <
      degreewiseFaceIndex SquareVolume.e 1 squareDiagonal := by
    rw [squareBirthIndex, squareDiagonalIndex]
    decide
  have hafter : degreewiseFaceIndex SquareVolume.e 1 squareDiagonal <
      degreewiseFaceIndex SquareVolume.e 2 squareDeath := by
    rw [squareDiagonalIndex, squareDeathIndex]
    decide
  have hzero := hmem.2.2.2 squareDiagonal hbefore hafter
  have hboundary :
      (boundary SQ Z₂ 1 (Finsupp.single squareDeath (1 : Z₂))) squareDiagonal = 1 := by
    have h := boundary_single_faceBoundaryMatrix Z₂ SquareVolume.e squareDiagonal squareDeath
    rw [SquareVolume.faceBoundaryMatrix_eq_expected] at h
    rw [squareDiagonalIndex, squareDeathIndex] at h
    norm_num [SquareVolume.expected] at h
    exact h
  rw [hboundary] at hzero
  exact one_ne_zero hzero

example : ∃ v : Chain SQ Z₂ 2,
    v ∈ persistentVolumes Z₂ SquareVolume.e squareBirth squareDeath :=
  exists_persistentVolume_of_isPersistencePair Z₂ SquareVolume.e
    squareBirth squareDeath squarePair

example : Finsupp.single squareDeath (1 : Z₂) + Finsupp.single square012 1 ∈
    persistentVolumes Z₂ SquareVolume.e squareBirth squareDeath := squareTwoTriangle_mem

example : Finsupp.single squareDeath (1 : Z₂) ∉
    persistentVolumes Z₂ SquareVolume.e squareBirth squareDeath := squareDeath_not_mem

example : ¬ ∃ z : simplicialCycles
    (SquareVolume.e.prefixComplex (degreewiseFaceIndex SquareVolume.e 1 squareBirth).val)
      Z₂ 1,
    chainIncl Z₂ (prefixComplex_le_self SquareVolume.e
      (degreewiseFaceIndex SquareVolume.e 1 squareBirth).val) 1 z.1 =
      boundary SQ Z₂ 1 (Finsupp.single squareDeath (1 : Z₂) + Finsupp.single square012 1) :=
  persistentVolume_boundary_not_cycle_before_birth Z₂ SquareVolume.e
    squareBirth squareDeath _ squareTwoTriangle_mem

example : ∃ z : simplicialCycles
    (SquareVolume.e.prefixComplex ((degreewiseFaceIndex SquareVolume.e 1 squareBirth).val + 1))
      Z₂ 1,
    chainIncl Z₂ (prefixComplex_le_self SquareVolume.e
      ((degreewiseFaceIndex SquareVolume.e 1 squareBirth).val + 1)) 1 z.1 =
      boundary SQ Z₂ 1 (Finsupp.single squareDeath (1 : Z₂) + Finsupp.single square012 1) :=
  persistentVolume_boundary_cycle_at_birth Z₂ SquareVolume.e
    squareBirth squareDeath _ squareTwoTriangle_mem

example : ¬ ∃ z : simplicialBoundaries
    (SquareVolume.e.prefixComplex (degreewiseFaceIndex SquareVolume.e 2 squareDeath).val)
      Z₂ 1,
    chainIncl Z₂ (prefixComplex_le_self SquareVolume.e
      (degreewiseFaceIndex SquareVolume.e 2 squareDeath).val) 1 z.1.1 =
      boundary SQ Z₂ 1 (Finsupp.single squareDeath (1 : Z₂) + Finsupp.single square012 1) :=
  persistentVolume_boundary_not_boundary_before_death Z₂ SquareVolume.e
    squareBirth squareDeath squarePair
    (Finsupp.single squareDeath (1 : Z₂) + Finsupp.single square012 1)
    squareTwoTriangle_mem

example : ∃ z : simplicialBoundaries
    (SquareVolume.e.prefixComplex ((degreewiseFaceIndex SquareVolume.e 2 squareDeath).val + 1))
      Z₂ 1,
    chainIncl Z₂ (prefixComplex_le_self SquareVolume.e
      ((degreewiseFaceIndex SquareVolume.e 2 squareDeath).val + 1)) 1 z.1.1 =
      boundary SQ Z₂ 1 (Finsupp.single squareDeath (1 : Z₂) + Finsupp.single square012 1) :=
  persistentVolume_boundary_boundary_at_death Z₂ SquareVolume.e
    squareBirth squareDeath (Finsupp.single squareDeath (1 : Z₂) + Finsupp.single square012 1)
    squareTwoTriangle_mem

end TDA.Persistence.Reduction.Examples
