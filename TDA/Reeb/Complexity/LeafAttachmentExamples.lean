import TDA.Reeb.Complexity.Leaves

namespace TDA.Reeb.Complexity

private def attachments (endpoints : Fin 2 → Fin 2 × Fin 2) : Layers 1 where
  verts _ := 2
  arcs _ := 2
  left _ z := (endpoints z).1
  right _ z := (endpoints z).2

private def repeated := attachments (fun _ => (0, 0))
private def splitLeft := attachments (fun z => (z, 0))
private def splitRight := attachments (fun z => (0, z))

example : ((nodes repeated).length, (plainEdges repeated).length) = (24, 22) := rfl

example : ((nodes splitLeft).length, (plainEdges splitLeft).length) = (24, 22) := rfl

example : ((nodes splitRight).length, (plainEdges splitRight).length) = (24, 22) := rfl

private theorem left_reattachment : ¬ SameAdj (plain repeated) (plain splitLeft) := by
  intro h
  obtain ⟨f, _, he⟩ := (isoYes_iff_bijective _ _ _).1 ((plain_iff levels01 _ _).1 h)
  have hconst (z : Fin 2) : f.e 0 z = f.v 0 (0 : Fin 2) := f.left_comm 0 z
  have hne : (0 : Fin 2) ≠ 1 := by decide
  exact hne ((he 0).1 ((hconst 0).trans (hconst 1).symm))

private theorem right_reattachment : ¬ SameAdj (plain repeated) (plain splitRight) := by
  intro h
  obtain ⟨f, _, he⟩ := (isoYes_iff_bijective _ _ _).1 ((plain_iff levels01 _ _).1 h)
  have hconst (z : Fin 2) : f.e 0 z = f.v 1 (0 : Fin 2) := f.right_comm 0 z
  have hne : (0 : Fin 2) ≠ 1 := by decide
  exact hne ((he 0).1 ((hconst 0).trans (hconst 1).symm))

example (z : Fin 2) :
    (splitLeft.left 0 z, splitLeft.right 0 z).swap =
      (splitRight.left 0 z, splitRight.right 0 z) := rfl

private theorem reversal_not_iso : ¬ SameAdj (plain splitLeft) (plain splitRight) := by
  intro h
  obtain ⟨f, _, he⟩ := (isoYes_iff_bijective _ _ _).1 ((plain_iff levels01 _ _).1 h)
  have hconst (z : Fin 2) : f.e 0 z = f.v 1 (0 : Fin 2) := f.right_comm 0 z
  have hne : (0 : Fin 2) ≠ 1 := by decide
  exact hne ((he 0).1 ((hconst 0).trans (hconst 1).symm))

end TDA.Reeb.Complexity
