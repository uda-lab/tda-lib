import TDA.Persistence.Morse.Optimal.Propagation
import TDA.Simplicial.Patch.Incidence

/-!
# Fixtures for propagation through connected port patches

The fixtures cover one empty column, one and repeated row-0 occurrences, two one-occurrence
columns, and zero-column complexes with and without rows. Column, row, side, and occurrence
indices in these examples start at 0.
-/

set_option autoImplicit false

open TDA.Simplicial
open TDA.Simplicial.Patch

namespace TDA.Persistence.Morse.Optimal.PropagationExamples

/-- One empty column and no rows. -/
def emptyColumn : Patch.Ports 0 1 := ⟨fun _ => []⟩

/-- One port occurrence in row 0 of one column. -/
def singlePort : Patch.Ports 1 1 := ⟨fun _ => [0]⟩

/-- The list position of the only occurrence in `singlePort`. -/
def singleOcc (j : Fin 1) : Patch.Occ singlePort j := ⟨0, by simp [singlePort]⟩

/-- Two occurrences of row 0 in one column. -/
def repeatedPort : Patch.Ports 1 1 := ⟨fun _ => [0, 0]⟩

/-- The first list position in `repeatedPort`. -/
def repeatedOcc0 : Patch.Occ repeatedPort 0 := ⟨0, by simp [repeatedPort]⟩

/-- The second list position in `repeatedPort`. -/
def repeatedOcc1 : Patch.Occ repeatedPort 0 := ⟨1, by simp [repeatedPort]⟩

/-- Two columns, each with one occurrence of row 0. -/
def twoSingleColumns : Patch.Ports 1 2 := ⟨fun _ => [0]⟩

/-- The only list position of a column in `twoSingleColumns`. -/
def twoOcc (j : Fin 2) : Patch.Occ twoSingleColumns j :=
  ⟨0, by simp [twoSingleColumns]⟩

/-- No rows and no columns. -/
def zeroByZero : Patch.Ports 0 0 := ⟨fun j => Fin.elim0 j⟩

/-- One row and no columns. -/
def positiveRowsZeroColumns : Patch.Ports 1 0 := ⟨fun j => Fin.elim0 j⟩

/-- Bottom gap 0 is the first triangle of `emptyColumn`. -/
def emptyFirst (j : Fin 1) : Patch.PatchTri emptyColumn j := .inl 0

/-- The row-0, side-0 port face is first in `singlePort`. -/
def singleFirst (j : Fin 1) : Patch.PatchTri singlePort j :=
  .inr (.inr (singleOcc j, true, true, 0))

/-- Bottom gap 0 is the first triangle of `repeatedPort`. -/
def repeatedFirst (j : Fin 1) : Patch.PatchTri repeatedPort j := .inl 0

/-- The first column starts at bottom gap 0; the second starts at its row-0, side-0 port face. -/
def twoFirst (j : Fin 2) : Patch.PatchTri twoSingleColumns j :=
  if j = 0 then .inl 0 else .inr (.inr (twoOcc j, true, true, 0))

/-- There are no first triangles when the column type is empty. -/
def noFirst (j : Fin 0) : Patch.PatchTri zeroByZero j := Fin.elim0 j

/-- There are no first triangles with a positive row type and no columns. -/
def noFirstPositiveRows (j : Fin 0) : Patch.PatchTri positiveRowsZeroColumns j :=
  Fin.elim0 j

private theorem skipped_eq_one {r c : ℕ} (P : Patch.Ports r c) (j₀ : Fin c)
    (first : (j : Fin c) → Patch.PatchTri P j) (p : Peel (Patch.complex P))
    (hp : ∀ t : Patch.Tri P,
      p.chosen (Patch.triEquiv P t) = none ↔
        ∃ j ∈ ({j₀} : Finset (Fin c)), t = .inl ⟨j, first j⟩) :
    skipped p = 1 := by
  unfold skipped
  let e := Patch.triEquiv P
  rw [Nat.card_congr ((Equiv.subtypeEquivOfSubtype
    (p := fun f => p.chosen f = none) e).symm)]
  have hsingle (t : Patch.Tri P) :
      p.chosen (e t) = none ↔ t = .inl ⟨j₀, first j₀⟩ := by
    simpa using hp t
  rw [Nat.card_congr (Equiv.subtypeEquivRight hsingle)]
  let target : Patch.Tri P := .inl ⟨j₀, first j₀⟩
  letI : Unique {t : Patch.Tri P // t = target} :=
    ⟨⟨target, rfl⟩, fun z => Subtype.ext z.property⟩
  rw [Nat.card_eq_fintype_card]
  simp

theorem emptyColumn_peel :
    ∃ p : Peel (Patch.complex emptyColumn),
      (∀ t : Patch.Tri emptyColumn,
        p.chosen (Patch.triEquiv emptyColumn t) = none ↔
          ∃ j ∈ ({0} : Finset (Fin 1)), t = .inl ⟨j, emptyFirst j⟩) ∧
      Nat.card (Face (Patch.complex emptyColumn).toPre 2) = 7 ∧ skipped p = 1 := by
  obtain ⟨p, hp⟩ := peel_of_phases emptyColumn (fun _ => 0) emptyFirst {0} (by
    intro j hj
    have hj0 : j = 0 := Fin.ext (by omega)
    subst j
    simp at hj)
  have hcard : Nat.card (Face (Patch.complex emptyColumn).toPre 2) = 7 := by
    rw [Patch.card_face_two]
    norm_num [Patch.mass, emptyColumn]
  exact ⟨p, hp, hcard, skipped_eq_one emptyColumn 0 emptyFirst p hp⟩

private theorem singlePort_start (phase : Fin 1 → ℕ) :
    ∀ j : Fin 1, j ∉ (∅ : Finset (Fin 1)) →
      ∃ (i : Fin 1) (h : Fin 3),
        Patch.incident singlePort (.inl (i, h)) (.inl ⟨j, singleFirst j⟩) ∧
        ∀ u : Patch.Tri singlePort, Patch.incident singlePort (.inl (i, h)) u →
          u ≠ .inl ⟨j, singleFirst j⟩ →
            ∃ (k : Fin 1) (t : Patch.PatchTri singlePort k),
              u = .inl ⟨k, t⟩ ∧ phase k < phase j := by
  intro j hj
  have hj0 : j = 0 := Fin.ext (by omega)
  subst j
  refine ⟨0, 0, ?_, ?_⟩
  · apply (Patch.row_incident_iff singlePort 0 0 _).2
    exact ⟨0, singleOcc 0, by simp [singlePort, singleOcc],
      by simp [singleFirst, singleOcc, Patch.portFace]⟩
  · intro u hu hne
    obtain ⟨k, s, hrow, huEq⟩ := (Patch.row_incident_iff singlePort 0 0 u).1 hu
    have hk : k = 0 := Fin.ext (by omega)
    subst k
    have hs : s = singleOcc 0 := by
      apply Fin.ext
      have hslt : s.val < 1 := by simpa [singlePort] using s.isLt
      change s.val = 0
      omega
    subst s
    have heq : u = .inl ⟨0, singleFirst 0⟩ := by
      simpa [singleFirst, singleOcc, Patch.portFace] using huEq
    exact (hne heq).elim

theorem singlePort_peel :
    ∃ p : Peel (Patch.complex singlePort),
      (∀ t : Patch.Tri singlePort,
        p.chosen (Patch.triEquiv singlePort t) = none ↔ False) ∧
      Nat.card (Face (Patch.complex singlePort).toPre 2) = 20 := by
  obtain ⟨p, hp⟩ := peel_of_phases singlePort (fun _ => 0) singleFirst ∅
    (singlePort_start (fun _ => 0))
  have hcard : Nat.card (Face (Patch.complex singlePort).toPre 2) = 20 := by
    rw [Patch.card_face_two]
    norm_num [Patch.mass, singlePort]
  refine ⟨p, ?_, hcard⟩
  intro t
  simpa using hp t

/-- Each row edge of `singlePort` has exactly its one port-face hit. -/
theorem singlePort_row_hits (h : Fin 3) (u : Patch.Tri singlePort) :
    Patch.incident singlePort (.inl (0, h)) u ↔
      u = Patch.portFace singlePort 0 (singleOcc 0) h := by
  constructor
  · intro hu
    obtain ⟨j, s, _, hEq⟩ := (Patch.row_incident_iff singlePort 0 h u).1 hu
    have hj : j = 0 := Fin.ext (by omega)
    subst j
    have hs : s = singleOcc 0 := by
      apply Fin.ext
      have hslt : s.val < 1 := by simpa [singlePort] using s.isLt
      change s.val = 0
      omega
    subst s
    exact hEq
  · intro hu
    subst u
    exact (Patch.row_incident_iff singlePort 0 h _).2
      ⟨0, singleOcc 0, by simp [singlePort, singleOcc], rfl⟩

theorem repeatedPort_row_faces (h : Fin 3) :
    let a := Patch.portFace repeatedPort 0 repeatedOcc0 h
    let b := Patch.portFace repeatedPort 0 repeatedOcc1 h
    a ≠ b ∧ Patch.incident repeatedPort (.inl (0, h)) a ∧
      Patch.incident repeatedPort (.inl (0, h)) b := by
  dsimp
  constructor
  · simp [Patch.portFace, repeatedOcc0, repeatedOcc1]
  constructor
  · apply (Patch.row_incident_iff repeatedPort 0 h _).2
    exact ⟨0, repeatedOcc0, by simp [repeatedPort, repeatedOcc0], rfl⟩
  · apply (Patch.row_incident_iff repeatedPort 0 h _).2
    exact ⟨0, repeatedOcc1, by simp [repeatedPort, repeatedOcc1], rfl⟩

theorem repeatedPort_no_start (phase : Fin 1 → ℕ)
    (first : (j : Fin 1) → Patch.PatchTri repeatedPort j) :
    ¬ ∀ j : Fin 1, j ∉ (∅ : Finset (Fin 1)) →
      ∃ (i : Fin 1) (h : Fin 3),
        Patch.incident repeatedPort (.inl (i, h)) (.inl ⟨j, first j⟩) ∧
        ∀ u : Patch.Tri repeatedPort, Patch.incident repeatedPort (.inl (i, h)) u →
          u ≠ .inl ⟨j, first j⟩ →
            ∃ (k : Fin 1) (t : Patch.PatchTri repeatedPort k),
              u = .inl ⟨k, t⟩ ∧ phase k < phase j := by
  intro hstart
  obtain ⟨i, h, _, otherHits⟩ := hstart 0 (by simp)
  have hi : i = 0 := Fin.ext (by omega)
  subst i
  let a := Patch.portFace repeatedPort 0 repeatedOcc0 h
  let b := Patch.portFace repeatedPort 0 repeatedOcc1 h
  have hab : a ≠ b := by
    simp [a, b, Patch.portFace, repeatedOcc0, repeatedOcc1]
  have ha : Patch.incident repeatedPort (.inl (0, h)) a :=
    (Patch.row_incident_iff repeatedPort 0 h a).2
      ⟨0, repeatedOcc0, by simp [repeatedPort, repeatedOcc0], rfl⟩
  have hb : Patch.incident repeatedPort (.inl (0, h)) b :=
    (Patch.row_incident_iff repeatedPort 0 h b).2
      ⟨0, repeatedOcc1, by simp [repeatedPort, repeatedOcc1], rfl⟩
  by_cases hfirst : .inl ⟨0, first 0⟩ = a
  · have hne : b ≠ .inl ⟨0, first 0⟩ := by
      intro heq
      exact hab (hfirst.symm.trans heq.symm)
    obtain ⟨k, t, hEq, hlt⟩ := otherHits b hb hne
    have hk : k = 0 := by
      have hEq' := hEq
      change Sum.inl
          (⟨0, .inr (.inr (repeatedOcc1, true, true, h))⟩ :
            Σ j : Fin 1, Patch.PatchTri repeatedPort j) =
        Sum.inl ⟨k, t⟩ at hEq'
      have hSigma := Sum.inl_injective hEq'
      exact congrArg Sigma.fst hSigma |>.symm
    subst k
    exact Nat.lt_irrefl _ hlt
  · have hne : a ≠ .inl ⟨0, first 0⟩ := fun heq => hfirst heq.symm
    obtain ⟨k, t, hEq, hlt⟩ := otherHits a ha hne
    have hk : k = 0 := by
      have hEq' := hEq
      change Sum.inl
          (⟨0, .inr (.inr (repeatedOcc0, true, true, h))⟩ :
            Σ j : Fin 1, Patch.PatchTri repeatedPort j) =
        Sum.inl ⟨k, t⟩ at hEq'
      have hSigma := Sum.inl_injective hEq'
      exact congrArg Sigma.fst hSigma |>.symm
    subst k
    exact Nat.lt_irrefl _ hlt

theorem repeatedPort_peel :
    ∃ p : Peel (Patch.complex repeatedPort),
      (∀ t : Patch.Tri repeatedPort,
        p.chosen (Patch.triEquiv repeatedPort t) = none ↔
          ∃ j ∈ ({0} : Finset (Fin 1)), t = .inl ⟨j, repeatedFirst j⟩) ∧
      Nat.card (Face (Patch.complex repeatedPort).toPre 2) = 33 ∧ skipped p = 1 := by
  obtain ⟨p, hp⟩ := peel_of_phases repeatedPort (fun _ => 0) repeatedFirst {0} (by
    intro j hj
    have hj0 : j = 0 := Fin.ext (by omega)
    subst j
    simp at hj)
  have hcard : Nat.card (Face (Patch.complex repeatedPort).toPre 2) = 33 := by
    rw [Patch.card_face_two]
    norm_num [Patch.mass, repeatedPort]
  exact ⟨p, hp, hcard, skipped_eq_one repeatedPort 0 repeatedFirst p hp⟩

private theorem twoColumns_start :
    ∀ j : Fin 2, j ∉ ({0} : Finset (Fin 2)) →
      ∃ (i : Fin 1) (h : Fin 3),
        Patch.incident twoSingleColumns (.inl (i, h)) (.inl ⟨j, twoFirst j⟩) ∧
        ∀ u : Patch.Tri twoSingleColumns,
          Patch.incident twoSingleColumns (.inl (i, h)) u →
          u ≠ .inl ⟨j, twoFirst j⟩ →
            ∃ (k : Fin 2) (t : Patch.PatchTri twoSingleColumns k),
              u = .inl ⟨k, t⟩ ∧ k.val < j.val := by
  intro j hj
  fin_cases j
  · simp at hj
  · refine ⟨0, 0, ?_, ?_⟩
    · apply (Patch.row_incident_iff twoSingleColumns 0 0 _).2
      exact ⟨1, twoOcc 1, by simp [twoSingleColumns, twoOcc],
        by simp [twoFirst, twoOcc, Patch.portFace]⟩
    · intro u hu hne
      obtain ⟨k, s, hrow, huEq⟩ :=
        (Patch.row_incident_iff twoSingleColumns 0 0 u).1 hu
      have hs : s = twoOcc k := by
        apply Fin.ext
        have hslt : s.val < 1 := by simpa [twoSingleColumns] using s.isLt
        change s.val = 0
        omega
      subst s
      fin_cases k
      · refine ⟨0, .inr (.inr (twoOcc 0, true, true, 0)), ?_, by decide⟩
        simpa [Patch.portFace, twoOcc] using huEq
      ·
        have hEq : u = .inl ⟨1, twoFirst 1⟩ := by
          simpa [twoFirst, twoOcc, Patch.portFace] using huEq
        exact (hne hEq).elim

theorem twoColumns_peel :
    ∃ p : Peel (Patch.complex twoSingleColumns),
      (∀ t : Patch.Tri twoSingleColumns,
        p.chosen (Patch.triEquiv twoSingleColumns t) = none ↔
          ∃ j ∈ ({0} : Finset (Fin 2)), t = .inl ⟨j, twoFirst j⟩) ∧
      Nat.card (Face (Patch.complex twoSingleColumns).toPre 2) = 39 ∧ skipped p = 1 := by
  obtain ⟨p, hp⟩ := peel_of_phases twoSingleColumns (fun j => j.val) twoFirst {0}
    twoColumns_start
  have hcard : Nat.card (Face (Patch.complex twoSingleColumns).toPre 2) = 39 := by
    rw [Patch.card_face_two]
    norm_num [Patch.mass, twoSingleColumns]
  exact ⟨p, hp, hcard, skipped_eq_one twoSingleColumns 0 twoFirst p hp⟩

/-- Every row edge in the two-column fixture meets the port face in each column. -/
theorem twoColumns_row_hits (h : Fin 3) :
    let a := Patch.portFace twoSingleColumns 0 (twoOcc 0) h
    let b := Patch.portFace twoSingleColumns 1 (twoOcc 1) h
    a ≠ b ∧ Patch.incident twoSingleColumns (.inl (0, h)) a ∧
      Patch.incident twoSingleColumns (.inl (0, h)) b := by
  dsimp
  constructor
  · simp [Patch.portFace]
  constructor
  · exact (Patch.row_incident_iff twoSingleColumns 0 h _).2
      ⟨0, twoOcc 0, by simp [twoSingleColumns, twoOcc], rfl⟩
  · exact (Patch.row_incident_iff twoSingleColumns 0 h _).2
      ⟨1, twoOcc 1, by simp [twoSingleColumns, twoOcc], rfl⟩

theorem zeroByZero_pad_peel :
    ∃ p : Peel (Patch.complex zeroByZero),
      (∀ t : Patch.Tri zeroByZero,
        p.chosen (Patch.triEquiv zeroByZero t) = none ↔ False) ∧
      Nat.card (Face (Patch.complex zeroByZero).toPre 2) = 1 := by
  obtain ⟨p, hp⟩ := peel_of_phases zeroByZero (fun j => Fin.elim0 j) noFirst ∅ (by
    intro j
    exact Fin.elim0 j)
  have hcard : Nat.card (Face (Patch.complex zeroByZero).toPre 2) = 1 := by
    rw [Patch.card_face_two]
    norm_num [Patch.mass, zeroByZero]
  refine ⟨p, ?_, hcard⟩
  intro t
  simpa using hp t

theorem positiveRowsZeroColumns_pad_peel :
    ∃ p : Peel (Patch.complex positiveRowsZeroColumns),
      (∀ t : Patch.Tri positiveRowsZeroColumns,
        p.chosen (Patch.triEquiv positiveRowsZeroColumns t) = none ↔ False) ∧
      Nat.card (Face (Patch.complex positiveRowsZeroColumns).toPre 2) = 1 := by
  obtain ⟨p, hp⟩ := peel_of_phases positiveRowsZeroColumns (fun j => Fin.elim0 j)
    noFirstPositiveRows ∅ (by intro j; exact Fin.elim0 j)
  have hcard : Nat.card (Face (Patch.complex positiveRowsZeroColumns).toPre 2) = 1 := by
    rw [Patch.card_face_two]
    norm_num [Patch.mass, positiveRowsZeroColumns]
  refine ⟨p, ?_, hcard⟩
  intro t
  simpa using hp t

/-- No row edge has an incident triangle when the row list has no columns. -/
theorem positiveRowsZeroColumns_no_row_hits (i : Fin 1) (h : Fin 3)
    (u : Patch.Tri positiveRowsZeroColumns) :
    ¬ Patch.incident positiveRowsZeroColumns (.inl (i, h)) u := by
  intro hu
  obtain ⟨j, s, _, _⟩ :=
    (Patch.row_incident_iff positiveRowsZeroColumns i h u).1 hu
  exact Fin.elim0 j

end TDA.Persistence.Morse.Optimal.PropagationExamples
