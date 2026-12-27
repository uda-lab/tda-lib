import TDA.Reeb.Complexity.LeafEnumeration
import TDAFrontier.Reeb.Complexity.Encoding

/-! # Token records of raw diagrams

`tokenCodes d` lists the tokens of an encoded diagram as flat records, in the order of the core
enumeration `tokens`. A record holds the arc tag, the level or gap, the position in its block, and
the two endpoint positions of an arc (`0, 0` for a vertex). -/

set_option autoImplicit false

open Turing.MultiTapeTM

namespace TDA.Reeb.Complexity

/-- The arc tag, the level or gap, the position in the block, and the two endpoint positions. -/
abbrev TokenCode := Bool × (ℕ × (ℕ × (ℕ × ℕ)))

/-- Token records with unary level and block position and binary endpoint positions. -/
abbrev encTokenCode : TokenCode ↪ List Bool :=
  encProd encBool (encProd encUnary (encProd encUnary (encProd encNat encNat)))

/-- The token records of a raw diagram: vertices by level, then arcs by gap. -/
def tokenCodes (d : DiagramCode) : List TokenCode :=
  (d.1.zipIdx.flatMap fun p => (List.range p.1.length).map fun v => (false, p.2, v, 0, 0)) ++
    d.2.zipIdx.flatMap fun p => p.1.zipIdx.map fun a => (true, p.2, a.2, a.1.1, a.1.2)

/-- A raw diagram has one record per occurrence. -/
theorem tokenCodes_length (d : DiagramCode) :
    (tokenCodes d).length = diagramOccurrenceCount d := by
  have hz {α : Type} (l : List (List α)) :
      (l.zipIdx.map fun p => p.1.length).sum = (l.map List.length).sum := by
    conv_rhs => rw [← List.zipIdx_map_fst 0 l, List.map_map]
    rfl
  simp [tokenCodes, diagramOccurrenceCount, List.length_flatMap, hz]

private def rawEndpoint (v a : TokenCode) : Bool :=
  (decide (v.2.1 = a.2.1) && decide (v.2.2.1 = a.2.2.2.1)) ||
    (decide (v.2.1 = a.2.1 + 1) && decide (v.2.2.1 = a.2.2.2.2))

/-- Whether one record is a vertex and the other an arc ending at it. -/
def incidentCode (s t : TokenCode) : Bool :=
  (!s.1 && t.1 && rawEndpoint s t) || (s.1 && !t.1 && rawEndpoint t s)

/-! ## Agreement with the enumerated tokens -/

section Agreement

variable {n : ℕ}

/-- The record of a token. -/
def tokenToCode (L : Layers n) : Token L → TokenCode
  | .inl ⟨i, v⟩ => (false, i.val, v.val, 0, 0)
  | .inr ⟨e, a⟩ => (true, e.val, a.val, (L.left e a).val, (L.right e a).val)

private theorem zipIdx_ofFn {α : Type} {k : ℕ} (f : Fin k → α) :
    (List.ofFn f).zipIdx = (List.finRange k).map fun i => (f i, i.val) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem map_range_eq {α : Type} (k : ℕ) (f : ℕ → α) :
    (List.range k).map f = (List.finRange k).map fun i => f i.val := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- The records of a written diagram are the records of the enumerated tokens in order. -/
theorem tokenCodes_write (L : Layers n) :
    tokenCodes (WireDiagram.write L) = (tokens L).map (tokenToCode L) := by
  simp only [tokenCodes, WireDiagram.write, zipIdx_ofFn, tokens, List.sigma, List.map_append,
    List.flatMap_map, List.map_flatMap, List.map_map, List.length_replicate]
  simp only [map_range_eq]
  rfl

private theorem sigma_fin_eq_iff {m : ℕ} {f : Fin m → ℕ} {i j : Fin m} {a : Fin (f i)}
    {b : Fin (f j)} :
    (⟨i, a⟩ : Σ i, Fin (f i)) = ⟨j, b⟩ ↔ i.val = j.val ∧ a.val = b.val := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨hi, ha⟩
    obtain rfl := Fin.ext hi
    obtain rfl := Fin.ext ha
    rfl

/-- Distinct tokens have distinct records. -/
theorem tokenToCode_injective (L : Layers n) : Function.Injective (tokenToCode L) := by
  rintro (⟨i, v⟩ | ⟨e, a⟩) (⟨j, w⟩ | ⟨e', b⟩) h
  · simp only [tokenToCode, Prod.mk.injEq] at h
    exact congrArg Sum.inl (sigma_fin_eq_iff.mpr ⟨h.2.1, h.2.2.1⟩)
  · simp [tokenToCode] at h
  · simp [tokenToCode] at h
  · simp only [tokenToCode, Prod.mk.injEq] at h
    exact congrArg Sum.inr (sigma_fin_eq_iff.mpr ⟨h.2.1, h.2.2.1⟩)

private theorem rawEndpoint_tokenToCode (L : Layers n) (v : Σ i : Fin (n + 1), Fin (L.verts i))
    (e : Fin n) (a : Fin (L.arcs e)) :
    rawEndpoint (tokenToCode L (.inl v)) (tokenToCode L (.inr ⟨e, a⟩)) =
      incident L (.inl v) (.inr ⟨e, a⟩) := by
  have key (m : ℕ) (j : Fin (n + 1)) (w : Fin (L.verts j)) (hm : m = j.val) :
      (decide (v.1.val = m) && decide (v.2.val = w.val)) = decide (v = ⟨j, w⟩) := by
    rw [hm, ← Bool.decide_and]
    exact decide_eq_decide.mpr sigma_fin_eq_iff.symm
  exact congrArg₂ or (key e.val e.castSucc (L.left e a) rfl)
    (key (e.val + 1) e.succ (L.right e a) rfl)

/-- Incidence of records is incidence of tokens. -/
theorem incidentCode_tokenToCode (L : Layers n) (s t : Token L) :
    incidentCode (tokenToCode L s) (tokenToCode L t) = incident L s t := by
  rcases s with v | ⟨e, a⟩ <;> rcases t with w | ⟨e', b⟩
  · rfl
  · simpa [incidentCode, tokenToCode] using rawEndpoint_tokenToCode L v e' b
  · rw [incident_symm]
    simpa [incidentCode, tokenToCode] using rawEndpoint_tokenToCode L w e a
  · rfl

end Agreement

/-! ## Machine certificates -/

/-- Listing the token records of a raw diagram is polynomial-time. -/
theorem tokenCodes_poly :
    ComputableInPolyTime tokenCodes encDiagram (encList encTokenCode) := by
  have hverts : ComputableInPolyTime
      (fun d : DiagramCode => d.1.zipIdx.flatMap fun p =>
        (List.range p.1.length).map fun v => ((false, p.2, v, 0, 0) : TokenCode))
      encDiagram (encList encTokenCode) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encProd (encList encBool) encUnary)
      (f := fun _ p => (List.range p.1.length).map fun v => (false, p.2, v, 0, 0))
      ((ComputableInPolyTime.zipIdx (encList encBool)).comp
        (ComputableInPolyTime.fst (encList (encList encBool)) _)) ?_
    have hp := ComputableInPolyTime.snd encDiagram (encProd (encList encBool) encUnary)
    refine ComputableInPolyTime.mapWithInput (encA := encUnary)
      (f := fun (q : DiagramCode × (List Bool × ℕ)) v => (false, q.2.2, v, 0, 0))
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list'
        ((ComputableInPolyTime.fst _ _).comp hp))) ?_
    exact (ComputableInPolyTime.const false).prod
      (((ComputableInPolyTime.snd _ _).comp (hp.comp (ComputableInPolyTime.fst _ _))).prod
        ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const (0, 0))))
  have harcs : ComputableInPolyTime
      (fun d : DiagramCode => d.2.zipIdx.flatMap fun p =>
        p.1.zipIdx.map fun a => ((true, p.2, a.2, a.1.1, a.1.2) : TokenCode))
      encDiagram (encList encTokenCode) := by
    refine ComputableInPolyTime.flatMapWithInput
      (encA := encProd (encList (encProd encNat encNat)) encUnary)
      (f := fun _ p => p.1.zipIdx.map fun a => (true, p.2, a.2, a.1.1, a.1.2))
      ((ComputableInPolyTime.zipIdx (encList (encProd encNat encNat))).comp
        (ComputableInPolyTime.snd _ (encList (encList (encProd encNat encNat))))) ?_
    have hp := ComputableInPolyTime.snd encDiagram
      (encProd (encList (encProd encNat encNat)) encUnary)
    refine ComputableInPolyTime.mapWithInput (encA := encProd (encProd encNat encNat) encUnary)
      (f := fun (q : DiagramCode × (List (ℕ × ℕ) × ℕ)) a => (true, q.2.2, a.2, a.1.1, a.1.2))
      ((ComputableInPolyTime.zipIdx (encProd encNat encNat)).comp
        ((ComputableInPolyTime.fst _ _).comp hp)) ?_
    have ha := ComputableInPolyTime.snd
      (encProd encDiagram (encProd (encList (encProd encNat encNat)) encUnary))
      (encProd (encProd encNat encNat) encUnary)
    exact (ComputableInPolyTime.const true).prod
      (((ComputableInPolyTime.snd _ _).comp (hp.comp (ComputableInPolyTime.fst _ _))).prod
        (((ComputableInPolyTime.snd _ _).comp ha).prod ((ComputableInPolyTime.fst _ _).comp ha)))
  exact (ComputableInPolyTime.listAppend encTokenCode).comp (hverts.prod harcs)

/-- The level or gap of a record is computable in unary. -/
theorem tokenCode_level_poly :
    ComputableInPolyTime (fun t : TokenCode => t.2.1) encTokenCode encUnary :=
  (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd encBool _)

private theorem rawEndpoint_poly :
    ComputableInPolyTime (fun p : TokenCode × TokenCode => rawEndpoint p.1 p.2)
      (encProd encTokenCode encTokenCode) encBool := by
  have htail := ComputableInPolyTime.snd encBool
    (encProd encUnary (encProd encUnary (encProd encNat encNat)))
  have hrest := (ComputableInPolyTime.snd encUnary
    (encProd encUnary (encProd encNat encNat))).comp htail
  have hpos := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.fst encUnary (encProd encNat encNat)).comp hrest)
  have hends := (ComputableInPolyTime.snd encUnary (encProd encNat encNat)).comp hrest
  have hv := ComputableInPolyTime.fst encTokenCode encTokenCode
  have ha := ComputableInPolyTime.snd encTokenCode encTokenCode
  have hlevel := tokenCode_level_poly.comp hv
  have hgap := tokenCode_level_poly.comp ha
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_and' (hlevel.decide_eq' hgap)
      ((hpos.comp hv).decide_eq' ((ComputableInPolyTime.fst _ _).comp (hends.comp ha))))
    (ComputableInPolyTime.bool_and'
      (hlevel.decide_eq'
        (ComputableInPolyTime.unary_add' hgap (ComputableInPolyTime.const 1)))
      ((hpos.comp hv).decide_eq' ((ComputableInPolyTime.snd _ _).comp (hends.comp ha))))

/-- Incidence of two records is polynomial-time. -/
theorem incidentCode_poly :
    ComputableInPolyTime (fun p : TokenCode × TokenCode => incidentCode p.1 p.2)
      (encProd encTokenCode encTokenCode) encBool := by
  have ha := ComputableInPolyTime.fst encTokenCode encTokenCode
  have hb := ComputableInPolyTime.snd encTokenCode encTokenCode
  have harc := ComputableInPolyTime.fst encBool
    (encProd encUnary (encProd encUnary (encProd encNat encNat)))
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp (harc.comp ha))
        (harc.comp hb)) rawEndpoint_poly)
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (harc.comp ha)
        (ComputableInPolyTime.bool_not.comp (harc.comp hb)))
      (rawEndpoint_poly.comp (hb.prod ha)))

end TDA.Reeb.Complexity
