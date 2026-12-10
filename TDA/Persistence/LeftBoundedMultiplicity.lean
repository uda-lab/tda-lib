import TDA.Persistence.ScalarRectangleMultiplicity
import TDA.Persistence.EssentialScalarOccurrences
import TDA.Persistence.PersistenceMeasureLowerBound
import TDA.Persistence.Constructible
import TDA.Persistence.QTameDiagramStability

/-!
# Canonical multiplicities of left-bounded pointwise finite-dimensional real modules

A real persistence module is left bounded if its fibres vanish below some real parameter.
For a left-bounded pointwise finite-dimensional module, the birth cut of every occurrence
of the selected scalar decomposition lies in a finite decorated cell. At every decorated
cut pair, the canonical finite-birth multiplicity is the number of positive-width
occurrences of the selected scalar decomposition with exactly that cut pair. Both sides
vanish at every pair with death cut `infinityCut` whose birth cut lies in no finite decorated
cell, and at every pair with another death cut that lies in no strict rectangle cell.
-/

set_option autoImplicit false

universe u w

namespace TDA.Persistence

open CategoryTheory CategoryTheory.Limits
open RealIntervalDecomposition RectangleMeasure

namespace PModule

variable {R : Type u} [Ring R] {M N : PModule.{u,0,w} R ℝ}

/-- A real persistence module is left bounded if all its fibres below some real parameter
are zero. The parameter is only a witness: it need not be the largest one. -/
def IsLeftBounded (M : PModule.{u,0,w} R ℝ) : Prop :=
  ∃ a : ℝ, ∀ t < a, IsZero (M.obj t)

/-- A module with zero fibres at all parameters is left bounded. -/
theorem isLeftBounded_of_forall_isZero (h : ∀ t, IsZero (M.obj t)) : M.IsLeftBounded :=
  ⟨0, fun t _ => h t⟩

/-- Left boundedness is invariant under natural isomorphism, with the same witness. -/
theorem IsLeftBounded.of_iso (e : M ≅ N) (hM : M.IsLeftBounded) : N.IsLeftBounded := by
  obtain ⟨a, ha⟩ := hM
  exact ⟨a, fun t ht => (ha t ht).of_iso (e.app t).symm⟩

end PModule

namespace FiniteConstructible

variable {R : Type u} [Ring R] {n : ℕ}

/-- A finitely constructible module is left bounded. For a nonempty grid, the first critical
value is a witness; for the empty grid, all fibres are zero. -/
theorem IsConstructible.isLeftBounded {c : Fin n ↪o ℝ} {M : PModule.{u,0,w} R ℝ}
    (hM : IsConstructible c M) : M.IsLeftBounded := by
  rcases n with _ | n
  · exact ⟨0, fun t _ => hM.zero_left t (fun i => i.elim0)⟩
  · exact ⟨c 0, fun t ht => hM.zero_left t (fun i => ht.trans_le (c.monotone (Fin.zero_le i)))⟩

end FiniteConstructible

variable {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]

/-- Each exact decorated positive-width fibre of the selected scalar decomposition is a
finite type. -/
instance PositiveScalarOccurrence.finite (p : Cut ℝ × Cut ℝ) :
    Finite (PositiveScalarOccurrence M p) :=
  (positiveScalarOccurrence_finite M p).to_subtype

/-- No occurrence of the selected scalar decomposition is supported at a parameter whose
fibre is zero. -/
theorem not_mem_scalarSupport_of_isZero {t : ℝ} (ht : IsZero (M.obj t))
    (j : ScalarIndex M) : t ∉ scalarSupport M j := by
  intro hj
  have hrank := persistenceImage_finrank_eq_scalar_crossing_of_le M t t le_rfl
  have hsub : Subsingleton (M.obj t) := ModuleCat.isZero_iff_subsingleton.mp ht
  rw [Module.finrank_zero_of_subsingleton] at hrank
  have hfin : Finite {j : ScalarIndex M // t ∈ scalarSupport M j ∧ t ∈ scalarSupport M j} :=
    (scalar_crossing_finite M t t).to_subtype
  exact (Finite.card_eq_zero_iff.mp hrank.symm).false ⟨j, hj, hj⟩

/-- If the fibres of the module vanish below `T`, then the birth cut of every occurrence of
the selected scalar decomposition supported at `s` lies in the finite decorated cell
`cutCell a s`, for each `a < T`. -/
theorem birthCut_mem_cutCell_of_zero_left {T : ℝ} (hzero : ∀ t < T, IsZero (M.obj t))
    {j : ScalarIndex M} {a s : ℝ} (ha : a < T) (hs : s ∈ scalarSupport M j) :
    j.1.val.1 ∈ cutCell a s := by
  have has : a ≤ s := le_of_not_gt fun hsa =>
    not_mem_scalarSupport_of_isZero M (hzero s (hsa.trans ha)) j hs
  exact ⟨(j.1.val.1.mem_lower_or_upper a).resolve_right fun hau =>
    not_mem_scalarSupport_of_isZero M (hzero a ha) j ⟨hau, Cut.lower_of_le has hs.2⟩, hs.1⟩

/-- In a left-bounded module, the birth cut of every occurrence of the selected scalar
decomposition lies in a finite decorated cell. This covers the positive-width occurrences
with finite or infinite death cut, and the occurrences supported at a single parameter. -/
theorem exists_cutCell_birth_of_isLeftBounded (hL : M.IsLeftBounded) (j : ScalarIndex M) :
    ∃ a b : ℝ, a < b ∧ j.1.val.1 ∈ cutCell a b := by
  obtain ⟨T, hT⟩ := hL
  obtain ⟨s, hs⟩ := scalarSupport_nonempty M j
  have hb := birthCut_mem_cutCell_of_zero_left M hT (sub_one_lt T) hs
  exact ⟨T - 1, s, lt_of_mem_cutCell hb, hb⟩

/-- In a left-bounded module, the exact decorated cut pair of a positive-width occurrence
of the selected scalar decomposition whose death cut is not `infinityCut` lies in a strict
rectangle cell. -/
theorem exists_rectangleCell_of_positiveScalarWidth (hL : M.IsLeftBounded)
    {j : ScalarIndex M} (hj : PositiveScalarWidth M j) (hd : j.1.val.2 ≠ infinityCut) :
    ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ j.1.val ∈ rectangleCell a b c d := by
  obtain ⟨T, hT⟩ := hL
  obtain ⟨s, t, hst, hs, ht⟩ := hj
  obtain ⟨d, hdu⟩ := upper_nonempty_of_ne_infinityCut hd
  have hb := birthCut_mem_cutCell_of_zero_left M hT (sub_one_lt T) hs
  exact ⟨T - 1, s, t, d, lt_of_mem_cutCell hb, hst, j.1.val.2.lower_lt_upper ht.2 hdu,
    hb, ht.2, hdu⟩

/-- For a left-bounded pointwise finite-dimensional real module and every decorated cut
pair `p`, the canonical finite-birth multiplicity of `p` is the number of positive-width
occurrences of the selected scalar decomposition whose exact decorated cut pair is `p`.

If `p.2 = infinityCut` and `p.1` lies in a finite decorated cell, this is the essential
count. If `p.2 ≠ infinityCut` and `p` lies in a strict rectangle cell, it is the
finite-death count. At all other pairs both sides are zero: such pairs include those with a
birth cut whose lower or upper part is empty, reversed or equal cuts, and the pair
`(minusCut x, plusCut x)` of an occurrence supported at the single parameter `x`. -/
theorem leftBounded_pfd_multiplicity_eq_card
    {k : Type u} [Field k] (M : PModule.{u,0,u} k ℝ)
    [∀ t, FiniteDimensional k (M.obj t)]
    (hL : M.IsLeftBounded) (p : Cut ℝ × Cut ℝ) :
    moduleExtendedDiagramMultiplicity M
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance)) p =
      Nat.card (PositiveScalarOccurrence M p) := by
  let hQ := PModule.qTame_of_finiteDimensional M (fun _ => inferInstance)
  by_cases hInf : p.2 = infinityCut
  · obtain ⟨ℓ, r⟩ := p
    obtain rfl : r = infinityCut := hInf
    rw [moduleExtendedDiagramMultiplicity_infinity]
    by_cases hvis : ∃ a b : ℝ, ℓ ∈ cutCell a b
    · obtain ⟨a, b, hℓ⟩ := hvis
      exact moduleEssentialMultiplicity_eq_card_occurrences M hQ (lt_of_mem_cutCell hℓ) hℓ
    · have hempty : IsEmpty (PositiveScalarOccurrence M (ℓ, infinityCut)) := ⟨fun o => by
        obtain ⟨a, b, _, hb⟩ := exists_cutCell_birth_of_isLeftBounded M hL o.val
        rw [o.property.1] at hb
        exact hvis ⟨a, b, hb⟩⟩
      rw [Nat.card_of_isEmpty]
      by_contra hne
      obtain ⟨U, ⟨a, b, _, rfl⟩, hU⟩ :=
        moduleEssentialMultiplicity_visible_of_pos M hQ (Nat.pos_of_ne_zero hne)
      exact hvis ⟨a, b, hU⟩
  · simp only [moduleExtendedDiagramMultiplicity, hInf, ↓reduceIte]
    by_cases hvis : ∃ U ∈ separatedRectangleCells, p ∈ U
    · obtain ⟨U, hU, hpU⟩ := hvis
      rcases hU with rfl | ⟨a, b, c, d, hab, hbc, hcd, rfl⟩
      · exact hpU.elim
      · exact moduleDiagramMultiplicity_eq_card_positiveScalarOccurrence M hab hbc hcd hpU
    · have hempty : IsEmpty (PositiveScalarOccurrence M p) := ⟨fun o => by
        obtain ⟨a, b, c, d, hab, hbc, hcd, hmem⟩ :=
          exists_rectangleCell_of_positiveScalarWidth M hL o.property.2
            (by rw [o.property.1]; exact hInf)
        rw [o.property.1] at hmem
        exact hvis ⟨_, Or.inr ⟨a, b, c, d, hab, hbc, hcd, rfl⟩, hmem⟩⟩
      rw [Nat.card_of_isEmpty]
      exact moduleDiagramMultiplicity_eq_zero_of_not_visible M hQ p hvis

/-- For a left-bounded pointwise finite-dimensional real module, a decorated cut pair has
positive canonical finite-birth multiplicity exactly when the selected scalar decomposition
has a positive-width occurrence with that exact cut pair. -/
theorem leftBounded_pfd_multiplicity_pos_iff (hL : M.IsLeftBounded) (p : Cut ℝ × Cut ℝ) :
    0 < moduleExtendedDiagramMultiplicity M
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance)) p ↔
      Nonempty (PositiveScalarOccurrence M p) := by
  rw [leftBounded_pfd_multiplicity_eq_card M hL p, Nat.card_pos_iff]
  exact and_iff_left (PositiveScalarOccurrence.finite M p)

/-- If the fibres of a pointwise finite-dimensional real module vanish below `T`, then the
birth cut of a positive-width occurrence of the selected scalar decomposition has numeric
endpoint at least `T`. The birth cut lies in a finite decorated cell by
`exists_cutCell_birth_of_isLeftBounded`, so its numeric endpoint is a real birth time. -/
theorem le_cutEndpoint_birth_of_positiveScalarOccurrence {T : ℝ}
    (hzero : ∀ t < T, IsZero (M.obj t)) {p : Cut ℝ × Cut ℝ}
    (o : PositiveScalarOccurrence M p) : T ≤ cutEndpoint p.1 :=
  moduleExtendedDiagramMultiplicity_birth_lower_bound M
    (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance)) T hzero
    ((leftBounded_pfd_multiplicity_pos_iff M ⟨T, hzero⟩ p).mpr ⟨o⟩)

/-- Naturally isomorphic left-bounded pointwise finite-dimensional real modules have equally
many positive-width occurrences at every exact decorated cut pair, although their selected
index types may differ. The comparison passes through the canonical multiplicities, which
depend only on ranks of structure maps. -/
theorem positiveScalarOccurrence_card_eq_of_iso {N : PModule.{u,0,u} k ℝ}
    [∀ t, FiniteDimensional k (N.obj t)] (e : M ≅ N) (hL : M.IsLeftBounded)
    (p : Cut ℝ × Cut ℝ) :
    Nat.card (PositiveScalarOccurrence M p) = Nat.card (PositiveScalarOccurrence N p) := by
  rw [← leftBounded_pfd_multiplicity_eq_card M hL p,
    ← leftBounded_pfd_multiplicity_eq_card N (hL.of_iso e) p]
  exact congrArg (fun D => D.multiplicity p)
    (LocallyFiniteDecoratedDiagram.ofQModule_eq_of_iso e
      (PModule.qTame_of_finiteDimensional M (fun _ => inferInstance))
      (PModule.qTame_of_finiteDimensional N (fun _ => inferInstance)))

end TDA.Persistence
