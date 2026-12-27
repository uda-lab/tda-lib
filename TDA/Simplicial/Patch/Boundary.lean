import TDA.Simplicial.FiniteCoordinates
import TDA.Simplicial.FiniteCycles
import TDA.Simplicial.Patch.Incidence
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Mul

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TDA.Simplicial.Patch

variable {r c : ℕ}

instance incidentDecidable (P : Ports r c) (e : Edge P) :
    DecidablePred (incident P e) := fun t =>
  inferInstanceAs (Decidable (edge P e ⊆ tri P t))

/-- The binary coefficient field used for patch chains. -/
abbrev F := ZMod 2

/-- The binary boundary coefficient at an edge, summed over incident patch triangles. -/
def δ (P : Ports r c) (x : Tri P → F) (e : Edge P) : F :=
  ∑ t, if incident P e t then x t else 0

/-- A column value on every triangle in its patch, and zero on the padding triangle. -/
def fill (P : Ports r c) (v : Fin c → F) : Tri P → F
  | .inl ⟨j, _⟩ => v j
  | .inr _ => 0

/-- A row value on its three row edges, and zero on private and padding edges. -/
def loop (P : Ports r c) (b : Fin r → F) : Edge P → F
  | .inl (i, _) => b i
  | .inr (.inl _) => 0
  | .inr (.inr _) => 0

/-- A filling takes the value of column `j` on every triangle of the patch of `j`. -/
@[simp] theorem fill_patch (P : Ports r c) (v : Fin c → F) (j : Fin c) (t : PatchTri P j) :
    fill P v (.inl ⟨j, t⟩) = v j := rfl

/-- A row loop takes the value of row `i` on each of its three row edges. -/
@[simp] theorem loop_row (P : Ports r c) (b : Fin r → F) (i : Fin r) (h : Fin 3) :
    loop P b (.inl (i, h)) = b i := rfl

/-- The linear map that extends column coordinates to constant patch fillings. -/
def fillLinear (P : Ports r c) : (Fin c → F) →ₗ[F] (Tri P → F) where
  toFun := fill P
  map_add' := by
    intro v w
    funext t
    cases t <;> simp [fill]
  map_smul' := by
    intro a v
    funext t
    cases t <;> simp [fill]

/-- Applying `fillLinear` gives the patch filling function. -/
theorem fillLinear_apply (P : Ports r c) (v : Fin c → F) :
    fillLinear P v = fill P v := rfl

/-- Distinct column coordinates give distinct patch fillings. -/
theorem fill_injective (P : Ports r c) : Function.Injective (fill P) := by
  intro v w h
  funext j
  exact congrFun h (.inl ⟨j, .inl 0⟩)

/-- Distinct row coordinates give distinct row loops. -/
theorem loop_injective (P : Ports r c) : Function.Injective (loop P) := by
  intro b b' h
  funext i
  exact congrFun h (.inl (i, 0))

private theorem exists_deleted_eq_of_incident (P : Ports r c)
    [Fintype (Face (K P) 2)] [DecidableEq (Face (K P) 2)]
    (e : Edge P) (t : Tri P) (h : incident P e t) :
    ∃ i : Fin 3, deletedFace (K P) 1 (triEquiv P t) i = edgeEquiv P e := by
  classical
  let σ := triEquiv P t
  let τ := edgeEquiv P e
  have hsubset : τ.1 ⊆ σ.1 := h
  have hnot : ¬ σ.1 ⊆ τ.1 := by
    intro hst
    have hc := Finset.card_le_card hst
    rw [σ.2.2, τ.2.2] at hc
    omega
  obtain ⟨v, hvσ, hvτ⟩ := Finset.not_subset.mp hnot
  have hvRange : v ∈ Set.range (σ.1.orderEmbOfFin σ.2.2) := by
    rw [Finset.range_orderEmbOfFin]
    exact hvσ
  obtain ⟨i, hi⟩ := Set.mem_range.mp hvRange
  have hsubErase : τ.1 ⊆ σ.1.erase v := by
    intro w hw
    rw [Finset.mem_erase]
    constructor
    · intro hwv
      subst w
      exact hvτ hw
    · exact hsubset hw
  have herase : τ.1 = σ.1.erase v :=
    Finset.eq_of_subset_of_card_le hsubErase (by
      rw [τ.2.2, Finset.card_erase_of_mem hvσ, σ.2.2]
      )
  refine ⟨i, ?_⟩
  apply Subtype.ext
  change σ.1.erase (σ.1.orderEmbOfFin σ.2.2 i) = τ.1
  rw [hi]
  exact herase.symm

/-- A binary boundary matrix entry is one exactly at an incident edge-triangle pair. -/
theorem boundaryMatrix_entry_eq_incident (P : Ports r c)
    [Fintype (Face (K P) 2)] [DecidableEq (Face (K P) 2)]
    (e : Edge P) (t : Tri P) :
    boundaryMatrix (K P) F 1 (edgeEquiv P e) (triEquiv P t) =
      if incident P e t then 1 else 0 := by
  classical
  by_cases h : incident P e t
  · obtain ⟨i, hi⟩ := exists_deleted_eq_of_incident P e t h
    have hneg : (-1 : F) = 1 := by decide
    have hentry :
        boundaryMatrix (K P) F 1 (edgeEquiv P e) (triEquiv P t) = 1 := by
      calc
        boundaryMatrix (K P) F 1 (edgeEquiv P e) (triEquiv P t) =
            boundaryMatrix (K P) F 1 (deletedFace (K P) 1 (triEquiv P t) i)
              (triEquiv P t) := by rw [hi]
        _ = (-1 : F) ^ (i : ℕ) :=
          boundaryMatrix_deletedFace (K P) F 1 (triEquiv P t) i
        _ = 1 := by simp [hneg]
    simpa [h] using hentry
  · have hzero :
        boundaryMatrix (K P) F 1 (edgeEquiv P e) (triEquiv P t) = 0 := by
      apply boundaryMatrix_eq_zero_of_not_deletedFace (K P) F 1
        (edgeEquiv P e) (triEquiv P t)
      intro i hi
      apply h
      have hval := congrArg Subtype.val hi
      rw [edgeEquiv_val] at hval
      change edge P e ⊆ (triEquiv P t).val
      rw [← hval]
      exact Finset.erase_subset _ _
    simpa [h] using hzero

/-- The coordinate boundary matrix acts as the incidence-sum patch boundary. -/
theorem boundaryMatrix_mulVec_eq_delta (P : Ports r c)
    [Fintype (Face (K P) 2)] [DecidableEq (Face (K P) 2)]
    (x : Tri P → F) (e : Edge P) :
    (boundaryMatrix (K P) F 1 *ᵥ (x ∘ (triEquiv P).symm))
      (edgeEquiv P e) = δ P x e := by
  classical
  calc
    (boundaryMatrix (K P) F 1 *ᵥ (x ∘ (triEquiv P).symm)) (edgeEquiv P e) =
        ∑ t : Tri P,
          boundaryMatrix (K P) F 1 (edgeEquiv P e) (triEquiv P t) * x t := by
      rw [Matrix.mulVec_apply_eq_sum]
      exact Fintype.sum_equiv (triEquiv P).symm
        (fun σ => boundaryMatrix (K P) F 1 (edgeEquiv P e) σ *
          (x ∘ (triEquiv P).symm) σ)
        (fun t => boundaryMatrix (K P) F 1 (edgeEquiv P e) (triEquiv P t) * x t)
        (fun _ => by simp)
    _ = ∑ t : Tri P, (if incident P e t then 1 else 0) * x t := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [boundaryMatrix_entry_eq_incident]
    _ = δ P x e := by
      simp only [δ]
      simp_rw [ite_mul, one_mul, zero_mul]

private theorem sum_if_eq_subtype {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : α → F) :
    (∑ a, if p a then f a else 0) = ∑ a : {a // p a}, f a.1 := by
  classical
  have hpart := Fintype.sum_subtype_add_sum_subtype p
    (fun a => if p a then f a else 0)
  calc
    (∑ a, if p a then f a else 0) =
        (∑ a : {a // p a}, if p a.1 then f a.1 else 0) +
          ∑ a : {a // ¬ p a}, if p a.1 then f a.1 else 0 := hpart.symm
    _ = ∑ a : {a // p a}, f a.1 := by
      have hpos :
          (∑ a : {a // p a}, if p a.1 then f a.1 else 0) =
            ∑ a : {a // p a}, f a.1 := by
        apply Finset.sum_congr rfl
        intro a ha
        simp [a.property]
      have hneg :
          (∑ a : {a // ¬ p a}, if p a.1 then f a.1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        simp [a.property]
      rw [hpos, hneg, add_zero]

private theorem sum_if_eq_or {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) [DecidablePred (fun x : α => x = a ∨ x = b)]
    (f : α → F) :
    (∑ x, if x = a ∨ x = b then f x else 0) = f a + f b := by
  classical
  calc
    (∑ x, if x = a ∨ x = b then f x else 0) =
        ∑ x, ((if x = a then f x else 0) + (if x = b then f x else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hxa : x = a
      · subst x
        simp [hab]
      · by_cases hxb : x = b
        · subst x
          simp [hxa]
        · simp [hxa, hxb]
    _ = f a + f b := by rw [Finset.sum_add_distrib]; simp

private theorem delta_private_eq (P : Ports r c) (x : Tri P → F) (j : Fin c)
    (e : LocalEdge P j) (a b : PatchTri P j) (hab : a ≠ b)
    (hstar : ∀ t : Tri P,
      incident P (.inr (.inl ⟨j, e⟩)) t ↔
        t = .inl ⟨j, a⟩ ∨ t = .inl ⟨j, b⟩) :
    δ P x (.inr (.inl ⟨j, e⟩)) =
      x (.inl ⟨j, a⟩) + x (.inl ⟨j, b⟩) := by
  classical
  have habTri : (.inl ⟨j, a⟩ : Tri P) ≠ .inl ⟨j, b⟩ := by
    intro h
    apply hab
    have h' : (⟨j, a⟩ : Σ k : Fin c, PatchTri P k) = ⟨j, b⟩ := Sum.inl.inj h
    cases h'
    rfl
  calc
    δ P x (.inr (.inl ⟨j, e⟩)) =
        ∑ t : Tri P, if t = .inl ⟨j, a⟩ ∨ t = .inl ⟨j, b⟩ then x t else 0 := by
      simp only [δ, hstar]
    _ = x (.inl ⟨j, a⟩) + x (.inl ⟨j, b⟩) :=
      @sum_if_eq_or (Tri P) inferInstance inferInstance
        (.inl ⟨j, a⟩) (.inl ⟨j, b⟩) habTri
        (fun t => Classical.propDecidable _) x

private theorem delta_pad_eq (P : Ports r c) (x : Tri P → F) (h : Fin 3) :
    δ P x (.inr (.inr h)) = x (.inr ()) := by
  classical
  simp [δ, pad_incident_iff]

private theorem delta_fill_row (P : Ports r c) (v : Fin c → F)
    (i : Fin r) (h : Fin 3) :
    δ P (fill P v) (.inl (i, h)) = (mat P *ᵥ v) i := by
  classical
  calc
    δ P (fill P v) (.inl (i, h)) =
        ∑ t : {t : Tri P // incident P (.inl (i, h)) t}, fill P v t.1 := by
      exact sum_if_eq_subtype _ _
    _ = ∑ p : {p : Σ j : Fin c, Occ P j // (P.rows p.1).get p.2 = i},
          fill P v (rowStarEquiv P i h p).1 := by
      exact (Fintype.sum_equiv (rowStarEquiv P i h)
        (fun p => fill P v (rowStarEquiv P i h p).1)
        (fun t => fill P v t.1) (fun _ => rfl)).symm
    _ = ∑ p : {p : Σ j : Fin c, Occ P j // (P.rows p.1).get p.2 = i}, v p.1.1 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [rowStarEquiv_val]
      rfl
    _ = (mat P *ᵥ v) i := by
      calc
        (∑ p : {p : Σ j : Fin c, Occ P j // (P.rows p.1).get p.2 = i}, v p.1.1) =
            ∑ p : Σ j : Fin c, Occ P j,
              if (P.rows p.1).get p.2 = i then v p.1 else 0 := by
          symm
          exact sum_if_eq_subtype (fun p : Σ j : Fin c, Occ P j =>
            (P.rows p.1).get p.2 = i) (fun p => v p.1)
        _ = (mat P *ᵥ v) i := by
          rw [Fintype.sum_sigma]
          exact (mat_mulVec_eq_sum_occurrences P v i).symm

private theorem add_self_eq_zero (a : F) : a + a = 0 := by
  have htwo : (2 : F) = 0 := by decide
  calc
    a + a = (2 : F) * a := by rw [← two_mul]
    _ = 0 := by rw [htwo]; simp

private theorem eq_of_add_eq_zero {a b : F} (h : a + b = 0) : a = b := by
  calc
    a = a + 0 := by simp
    _ = a + (a + b) := by rw [h]
    _ = (a + a) + b := by ac_rfl
    _ = 0 + b := by rw [add_self_eq_zero]
    _ = b := by simp

private theorem adjacent_coeff_eq (P : Ports r c) (x : Tri P → F) (j : Fin c)
    {a b : PatchTri P j} (hab : adjacent P j a b)
    (hzero : ∀ e : LocalEdge P j, δ P x (.inr (.inl ⟨j, e⟩)) = 0) :
    x (.inl ⟨j, a⟩) = x (.inl ⟨j, b⟩) := by
  rcases hab with ⟨hne, e, ha, hb⟩
  obtain ⟨u, v, huv, hstar⟩ := private_incident_iff P j e
  have hsum : x (.inl ⟨j, u⟩) + x (.inl ⟨j, v⟩) = 0 := by
    rw [← delta_private_eq P x j e u v huv hstar]
    exact hzero e
  have hauv : a = u ∨ a = v := by
    simpa using (hstar (.inl ⟨j, a⟩)).mp ha
  have hbuv : b = u ∨ b = v := by
    simpa using (hstar (.inl ⟨j, b⟩)).mp hb
  rcases hauv with hau | hav <;> rcases hbuv with hbu | hbv
  · exact (hne (hau.trans hbu.symm)).elim
  · subst a
    subst b
    exact eq_of_add_eq_zero hsum
  · subst a
    subst b
    exact (eq_of_add_eq_zero hsum).symm
  · exact (hne (hav.trans hbv.symm)).elim

/-- The boundary of a constant patch filling is the row loop of the input matrix product. -/
theorem boundary_fill (P : Ports r c) (v : Fin c → F) :
    δ P (fill P v) = loop P (mat P *ᵥ v) := by
  funext e
  cases e with
  | inl row =>
    rcases row with ⟨i, h⟩
    exact (delta_fill_row P v i h).trans rfl
  | inr rest =>
    cases rest with
    | inl col =>
      rcases col with ⟨j, e⟩
      obtain ⟨a, b, hab, hstar⟩ := private_incident_iff P j e
      rw [delta_private_eq P (fill P v) j e a b hab hstar]
      simp [fill, loop, add_self_eq_zero]
    | inr h =>
      rw [delta_pad_eq]
      simp [fill, loop]

/-- A row-loop boundary is supported exactly on the constant fillings with those row values. -/
theorem supported_iff (P : Ports r c) (x : Tri P → F) (b : Fin r → F) :
    δ P x = loop P b ↔ ∃ v, x = fill P v ∧ mat P *ᵥ v = b := by
  constructor
  · intro h
    let v : Fin c → F := fun j => x (.inl ⟨j, .inl 0⟩)
    have hxpad : x (.inr ()) = 0 := by
      have hp := congrFun h (.inr (.inr 0))
      rw [delta_pad_eq] at hp
      simpa [loop] using hp
    have hx : x = fill P v := by
      funext t
      cases t with
      | inr _ => simp [fill, hxpad]
      | inl z =>
        rcases z with ⟨j, y⟩
        have hzero : ∀ e : LocalEdge P j,
            δ P x (.inr (.inl ⟨j, e⟩)) = 0 := by
          intro e
          simpa [loop] using congrFun h (.inr (.inl ⟨j, e⟩))
        have hconst : x (.inl ⟨j, y⟩) = x (.inl ⟨j, .inl 0⟩) := by
          exact (Relation.ReflTransGen.head_induction_on
            (motive := fun z _ =>
              x (.inl ⟨j, z⟩) = x (.inl ⟨j, y⟩))
            (connected P j (.inl 0) y) rfl
            (fun hxy hrest ih => (adjacent_coeff_eq P x j hxy hzero).trans ih)).symm
        simpa [fill, v] using hconst
    have hfill : δ P (fill P v) = loop P b := by
      simpa [hx] using h
    refine ⟨v, hx, ?_⟩
    funext i
    have hrow := congrFun hfill (.inl (i, 0))
    calc
      (mat P *ᵥ v) i = loop P (mat P *ᵥ v) (.inl (i, 0)) := rfl
      _ = δ P (fill P v) (.inl (i, 0)) := (congrFun (boundary_fill P v) _).symm
      _ = loop P b (.inl (i, 0)) := hrow
      _ = b i := rfl
  · rintro ⟨v, rfl, rfl⟩
    exact boundary_fill P v

end TDA.Simplicial.Patch
