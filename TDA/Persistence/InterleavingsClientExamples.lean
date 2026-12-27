import TDA.Persistence.SupportInterval
import TDA.Persistence.AlgebraicFamily
import TDA.Persistence.FiniteObservation
import TDA.Persistence.LeftBoundedFamilyMultiplicity
import TDA.Persistence.LeftBoundedPfdInterleaving
import TDA.Persistence.CenteredImageSmoothingDimensions
import TDA.Persistence.CenteredImageSmoothingInterleaving
import TDA.Persistence.CenteredImageSmoothingLeftBounded
import TDA.Persistence.LeftBoundedQTameIsometry
import TDA.Persistence.DiagramLaws
import TDA.Persistence.DiagramBottleneckIsolated
import TDA.Persistence.DiagramBottleneckLaws

set_option autoImplicit false

namespace TDA.Persistence.InterleavingsClientExamples

open CategoryTheory
open scoped ENNReal NNReal

def clientLeftSupport : Set ℝ := Set.Ico (2 : ℝ) 7

def clientRightSupport : Set ℝ := Set.Ioc (3 : ℝ) 8

noncomputable def clientLeftModule : PModule ℚ ℝ :=
  SupportInterval.module (k := ℚ) clientLeftSupport Set.ordConnected_Ico

noncomputable def clientRightModule : PModule ℚ ℝ :=
  SupportInterval.module (k := ℚ) clientRightSupport Set.ordConnected_Ioc

instance clientLeft_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (clientLeftModule.obj t) := by
  change FiniteDimensional ℚ (SupportInterval.fiber (k := ℚ) clientLeftSupport t)
  infer_instance

instance clientRight_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (clientRightModule.obj t) := by
  change FiniteDimensional ℚ (SupportInterval.fiber (k := ℚ) clientRightSupport t)
  infer_instance

theorem clientLeft_isLeftBounded : clientLeftModule.IsLeftBounded := by
  change (SupportInterval.module (k := ℚ) clientLeftSupport Set.ordConnected_Ico).IsLeftBounded
  refine ⟨0, fun t ht => ?_⟩
  have hnot : t ∉ clientLeftSupport := by
    intro hmem
    have hlow : (2 : ℝ) ≤ t := (Set.mem_Ico.mp hmem).1
    linarith
  refine ModuleCat.isZero_iff_subsingleton.mpr ?_
  change Subsingleton (SupportInterval.fiber (k := ℚ) clientLeftSupport t)
  refine ⟨fun x y => ?_⟩
  apply Subtype.ext
  calc
    (x : ℚ) = 0 := SupportInterval.val_eq_zero clientLeftSupport hnot x
    _ = (y : ℚ) := (SupportInterval.val_eq_zero clientLeftSupport hnot y).symm

theorem clientRight_isLeftBounded : clientRightModule.IsLeftBounded := by
  change (SupportInterval.module (k := ℚ) clientRightSupport Set.ordConnected_Ioc).IsLeftBounded
  refine ⟨0, fun t ht => ?_⟩
  have hnot : t ∉ clientRightSupport := by
    intro hmem
    have hlow : (3 : ℝ) < t := (Set.mem_Ioc.mp hmem).1
    linarith
  refine ModuleCat.isZero_iff_subsingleton.mpr ?_
  change Subsingleton (SupportInterval.fiber (k := ℚ) clientRightSupport t)
  refine ⟨fun x y => ?_⟩
  apply Subtype.ext
  calc
    (x : ℚ) = 0 := SupportInterval.val_eq_zero clientRightSupport hnot x
    _ = (y : ℚ) := (SupportInterval.val_eq_zero clientRightSupport hnot y).symm

theorem clientLeftQTame : clientLeftModule.QTame :=
  PModule.qTame_of_finiteDimensional clientLeftModule (fun _ => inferInstance)

theorem clientRightQTame : clientRightModule.QTame :=
  PModule.qTame_of_finiteDimensional clientRightModule (fun _ => inferInstance)

theorem smoothing_and_distance_bound (B : ℝ≥0∞)
    (hB : LocallyFiniteDecoratedDiagram.bottleneck
      (LocallyFiniteDecoratedDiagram.ofQModule clientLeftQTame)
      (LocallyFiniteDecoratedDiagram.ofQModule clientRightQTame) ≤ B) :
    (∀ t, FiniteDimensional ℚ
      ((CenteredImageSmoothing.module 1 clientLeftModule).obj t)) ∧
    (CenteredImageSmoothing.module 1 clientLeftModule).IsLeftBounded ∧
    Nonempty (RealInterleaving 1 clientLeftModule
      (CenteredImageSmoothing.module 1 clientLeftModule)) ∧
    (∀ t, FiniteDimensional ℚ
      ((CenteredImageSmoothing.module 1 clientRightModule).obj t)) ∧
    (CenteredImageSmoothing.module 1 clientRightModule).IsLeftBounded ∧
    Nonempty (RealInterleaving 1 clientRightModule
      (CenteredImageSmoothing.module 1 clientRightModule)) ∧
    realInterleavingDistance clientLeftModule clientRightModule ≤ B := by
  let η : ℝ≥0 := 1
  let Mη := CenteredImageSmoothing.module η clientLeftModule
  let Nη := CenteredImageSmoothing.module η clientRightModule
  have hfiniteM : ∀ t, FiniteDimensional ℚ (Mη.obj t) := fun t =>
    CenteredImageSmoothing.finiteDimensional_of_qTame η (by norm_num [η])
      clientLeftQTame t
  have hfiniteN : ∀ t, FiniteDimensional ℚ (Nη.obj t) := fun t =>
    CenteredImageSmoothing.finiteDimensional_of_qTame η (by norm_num [η])
      clientRightQTame t
  have hleftM : Mη.IsLeftBounded :=
    CenteredImageSmoothing.isLeftBounded_of_isLeftBounded η clientLeftModule
      clientLeft_isLeftBounded
  have hleftN : Nη.IsLeftBounded :=
    CenteredImageSmoothing.isLeftBounded_of_isLeftBounded η clientRightModule
      clientRight_isLeftBounded
  have hinterM : Nonempty (RealInterleaving η clientLeftModule Mη) :=
    ⟨CenteredImageSmoothing.interleaving η clientLeftModule⟩
  have hinterN : Nonempty (RealInterleaving η clientRightModule Nη) :=
    ⟨CenteredImageSmoothing.interleaving η clientRightModule⟩
  have hdist : realInterleavingDistance clientLeftModule clientRightModule ≤ B := by
    rw [realInterleavingDistance_eq_bottleneck_of_leftBounded_qTame
      clientLeftQTame clientRightQTame clientLeft_isLeftBounded clientRight_isLeftBounded]
    exact hB
  exact ⟨hfiniteM, hleftM, hinterM, hfiniteN, hleftN, hinterN, hdist⟩

noncomputable def partnerClientLeftSupport : Fin 3 → Set ℝ :=
  fun i => match i.val with
  | 0 => Set.Ico (2 : ℝ) 7
  | 1 => Set.Ici (12 : ℝ)
  | _ => Set.Ico (20 : ℝ) (41 / 2)

def partnerClientRightSupport : Fin 2 → Set ℝ :=
  fun i => match i.val with
  | 0 => Set.Ioc (2 : ℝ) 7
  | _ => Set.Ici (12 : ℝ)

theorem partnerClientLeftSupport_ordConnected (i : Fin 3) :
    (partnerClientLeftSupport i).OrdConnected := by
  fin_cases i
  · simpa [partnerClientLeftSupport] using Set.ordConnected_Ico
  · simpa [partnerClientLeftSupport] using Set.ordConnected_Ici
  · simpa [partnerClientLeftSupport] using Set.ordConnected_Ico

theorem partnerClientRightSupport_ordConnected (i : Fin 2) :
    (partnerClientRightSupport i).OrdConnected := by
  fin_cases i
  · simpa [partnerClientRightSupport] using Set.ordConnected_Ioc
  · simpa [partnerClientRightSupport] using Set.ordConnected_Ici

noncomputable def partnerClientLeft : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun i =>
    SupportInterval.module (k := ℚ) (partnerClientLeftSupport i)
      (partnerClientLeftSupport_ordConnected i))

noncomputable def partnerClientRight : PModule ℚ ℝ :=
  AlgebraicFamily.familyModule (fun i =>
    SupportInterval.module (k := ℚ) (partnerClientRightSupport i)
      (partnerClientRightSupport_ordConnected i))

instance partnerClientLeft_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (partnerClientLeft.obj t) := by
  change FiniteDimensional ℚ ((AlgebraicFamily.familyModule (fun i =>
    SupportInterval.module (k := ℚ) (partnerClientLeftSupport i)
      (partnerClientLeftSupport_ordConnected i))).obj t)
  exact FiniteObservation.locallyFinite_family_finiteDimensional
    partnerClientLeftSupport partnerClientLeftSupport_ordConnected
    (fun _ => Set.toFinite _) t

instance partnerClientRight_finiteDimensional (t : ℝ) :
    FiniteDimensional ℚ (partnerClientRight.obj t) := by
  change FiniteDimensional ℚ ((AlgebraicFamily.familyModule (fun i =>
    SupportInterval.module (k := ℚ) (partnerClientRightSupport i)
      (partnerClientRightSupport_ordConnected i))).obj t)
  exact FiniteObservation.locallyFinite_family_finiteDimensional
    partnerClientRightSupport partnerClientRightSupport_ordConnected
    (fun _ => Set.toFinite _) t

theorem partnerClientLeft_isLeftBounded : partnerClientLeft.IsLeftBounded :=
  familyModule_isLeftBounded partnerClientLeftSupport partnerClientLeftSupport_ordConnected 2
    (by
      intro i t ht
      fin_cases i
      · exact (Set.mem_Ico.mp ht).1
      · exact le_trans (by norm_num) (Set.mem_Ici.mp ht)
      · exact le_trans (by norm_num) (Set.mem_Ico.mp ht).1)

theorem partnerClientRight_isLeftBounded : partnerClientRight.IsLeftBounded :=
  familyModule_isLeftBounded partnerClientRightSupport partnerClientRightSupport_ordConnected 2
    (by
      intro i t ht
      fin_cases i
      · exact le_of_lt (Set.mem_Ioc.mp ht).1
      · exact le_trans (by norm_num) (Set.mem_Ici.mp ht))

def partnerClientFiniteMap (i : Fin 2) : Option (Fin 1) :=
  if i.val = 0 then some 0 else none

def partnerClientFiniteMatching : OccurrenceMatching (Fin 2) (Fin 1) (Fin 1) (Fin 1) where
  finite := partnerClientFiniteMap
  finite_injective := by
    intro i i' j hi hi'
    fin_cases i <;> fin_cases i' <;> simp_all [partnerClientFiniteMap]
  essential := Equiv.refl _

noncomputable def partnerClientFiniteLeftPoints (i : Fin 2) : ℝ × ℝ :=
  if i.val = 0 then ((2 : ℝ), 7) else (20, 41 / 2)

def partnerClientFiniteRightPoints : Fin 1 → ℝ × ℝ := fun _ => (2, 7)

def partnerClientEssentialLeftBirths : Fin 1 → ℝ := fun _ => 12

def partnerClientEssentialRightBirths : Fin 1 → ℝ := fun _ => 12

theorem partnerClientFiniteMatching_cost_lt :
    partnerClientFiniteMatching.cost partnerClientFiniteLeftPoints
      partnerClientFiniteRightPoints partnerClientEssentialLeftBirths
      partnerClientEssentialRightBirths < 1 := by
  norm_num [OccurrenceMatching.cost, partnerClientFiniteMatching,
    partnerClientFiniteMap, partnerClientFiniteLeftPoints, partnerClientFiniteRightPoints,
    partnerClientEssentialLeftBirths, partnerClientEssentialRightBirths,
    finitePairCost, diagonalCost, essentialPairCost]

def isolatedClientDiagram : Diagram ℝ where
  points := {((2 : ℝ), ((8 : ℝ) : WithTop ℝ))} +
    {((20 : ℝ), ((26 : ℝ) : WithTop ℝ))}
  offDiagonal := by
    intro p hp
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hp
    rcases hp with hp | hp <;> subst p <;> norm_num

def isolatedClientEnumeration (i : Fin 2) : ℝ × ℝ :=
  if i.val = 0 then ((2 : ℝ), 8) else (20, 26)

theorem isolatedClientEnumeration_spec :
    (Finset.univ : Finset (Fin 2)).val.map isolatedClientEnumeration =
      finitePart isolatedClientDiagram.points := by
  change (Finset.univ : Finset (Fin 2)).val.map isolatedClientEnumeration =
    finitePart
      ({((2 : ℝ), ((8 : ℝ) : WithTop ℝ))} +
        {((20 : ℝ), ((26 : ℝ) : WithTop ℝ))})
  rw [finitePart_add]
  rw [finitePart_singleton, finitePart_singleton]
  simp [isolatedClientEnumeration]
  rfl

theorem isolatedClient_uniquePartner :
    ∃! j : Fin 2,
      finitePairCost (isolatedClientEnumeration 0) (isolatedClientEnumeration j) ≤ 0 := by
  have hdiag : (1 : ℝ≥0∞) ≤ diagonalCost (isolatedClientEnumeration 0) := by
    norm_num [isolatedClientEnumeration, diagonalCost]
  have hsep : ∀ i' : Fin 2, i' ≠ 0 →
      (1 : ℝ≥0∞) ≤ finitePairCost (isolatedClientEnumeration 0)
        (isolatedClientEnumeration i') := by
    intro i' hi
    fin_cases i'
    · exact (hi rfl).elim
    · norm_num [isolatedClientEnumeration, finitePairCost]
  have hself : bottleneck isolatedClientDiagram isolatedClientDiagram ≤ 0 := by
    rw [bottleneck_self]
  exact existsUnique_partner_of_bottleneck_le
    isolatedClientEnumeration_spec isolatedClientEnumeration_spec hself (by norm_num) 0 hdiag hsep

end TDA.Persistence.InterleavingsClientExamples
