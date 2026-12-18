import TDA.Persistence.DiagramBottleneck

set_option autoImplicit false

namespace TDA.Persistence

/-- Finite and essential token occurrences with parameter-dependent endpoint heights.
Multiset entries retain repeated tokens as separate occurrences. -/
structure TokenDiagramData (P F E : Type*) [DecidableEq F] [DecidableEq E] where
  finiteTokens : Multiset F
  essentialTokens : Multiset E
  birth : P → F → ℝ
  death : P → F → ℝ
  essentialBirth : P → E → ℝ

namespace TokenDiagramData

variable {P F E : Type*} [DecidableEq F] [DecidableEq E]

/-- Every finite token has positive lifetime at this parameter. -/
def strictAt (D : TokenDiagramData P F E) (p : P) : Prop :=
  ∀ x ∈ D.finiteTokens, D.birth p x < D.death p x

/-- Birth and death coordinates indexed by finite token occurrences. -/
def finiteCoordinates (D : TokenDiagramData P F E) (p : P)
    (i : D.finiteTokens) : ℝ × ℝ := (D.birth p i.1, D.death p i.1)

/-- Essential birth coordinates indexed by essential token occurrences. -/
def essentialCoordinates (D : TokenDiagramData P F E) (p : P)
    (i : D.essentialTokens) : ℝ := D.essentialBirth p i.1

private def finiteEmbed (p : ℝ × ℝ) : ℝ × WithTop ℝ := (p.1, (p.2 : WithTop ℝ))

private def essentialEmbed (b : ℝ) : ℝ × WithTop ℝ := (b, ⊤)

private theorem filterMap_none {α β : Type*} (s : Multiset α) :
    s.filterMap (fun _ => (none : Option β)) = 0 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | @cons a s ih => simpa using ih

private theorem finitePart_finiteEmbed (s : Multiset (ℝ × ℝ)) :
    finitePart (s.map finiteEmbed) = s := by
  rw [finitePart, Multiset.filterMap_map]
  simpa only [finiteEmbed, Function.comp_def] using Multiset.filterMap_some s

private theorem finitePart_essentialEmbed (s : Multiset ℝ) :
    finitePart (s.map essentialEmbed) = 0 := by
  rw [finitePart, Multiset.filterMap_map]
  simpa only [essentialEmbed, Function.comp_def] using
    filterMap_none (s := s) (β := ℝ × ℝ)

private theorem essentialPart_finiteEmbed (s : Multiset (ℝ × ℝ)) :
    essentialPart (s.map finiteEmbed) = 0 := by
  rw [essentialPart, Multiset.filterMap_map]
  simpa only [finiteEmbed, Function.comp_def] using
    filterMap_none (s := s) (β := ℝ)

private theorem essentialPart_essentialEmbed (s : Multiset ℝ) :
    essentialPart (s.map essentialEmbed) = s := by
  rw [essentialPart, Multiset.filterMap_map]
  simpa only [essentialEmbed, Function.comp_def] using Multiset.filterMap_some s

private theorem essentialPart_add (s t : Multiset (ℝ × WithTop ℝ)) :
    essentialPart (s + t) = essentialPart s + essentialPart t := by
  unfold essentialPart
  exact Multiset.filterMap_add _ _ _

/-- The diagram of a token multiset at `p`, provided every finite token has strictly ordered
birth and death. Essential tokens map to infinite deaths. -/
def toDiagram (D : TokenDiagramData P F E) (p : P) (h : D.strictAt p) : Diagram ℝ where
  points :=
    (D.finiteTokens.map (fun x => (D.birth p x, D.death p x))).map finiteEmbed +
      (D.essentialTokens.map (fun x => D.essentialBirth p x)).map essentialEmbed
  offDiagonal := by
    intro z hz
    rcases Multiset.mem_add.mp hz with hz | hz
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hq
      exact ne_of_lt (WithTop.coe_lt_coe.mpr (h x hx))
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hq
      simp [essentialEmbed]

/-- The finite part of a token diagram preserves every finite token occurrence. -/
theorem finitePart_toDiagram (D : TokenDiagramData P F E) (p : P)
    (h : D.strictAt p) :
    finitePart (D.toDiagram p h).points =
      D.finiteTokens.map (fun x => (D.birth p x, D.death p x)) := by
  change finitePart
      ((D.finiteTokens.map (fun x => (D.birth p x, D.death p x))).map finiteEmbed +
        (D.essentialTokens.map (fun x => D.essentialBirth p x)).map essentialEmbed) = _
  rw [Internal.finitePart_add, finitePart_finiteEmbed, finitePart_essentialEmbed, add_zero]

/-- The essential part of a token diagram preserves every essential token occurrence. -/
theorem essentialPart_toDiagram (D : TokenDiagramData P F E) (p : P)
    (h : D.strictAt p) :
    essentialPart (D.toDiagram p h).points =
      D.essentialTokens.map (fun x => D.essentialBirth p x) := by
  change essentialPart
      ((D.finiteTokens.map (fun x => (D.birth p x, D.death p x))).map finiteEmbed +
        (D.essentialTokens.map (fun x => D.essentialBirth p x)).map essentialEmbed) = _
  rw [essentialPart_add, essentialPart_finiteEmbed, essentialPart_essentialEmbed, zero_add]

end TokenDiagramData

end TDA.Persistence
