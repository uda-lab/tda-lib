import TDA.Simplicial.Localization.Wire

namespace TDA.Simplicial.Localization

private def repeatedSource : EquationWire := (1, [[0, 0]], [true], 0)

private theorem emptySource_valid : equationValid (0, [], [], 0) := by
  rfl

private theorem shortTarget_invalid : ¬ equationValid (1, [], [], 0) := by
  intro h
  simp [equationValid] at h

private theorem outOfRangeSource_invalid : ¬ equationValid (1, [[1]], [false], 0) := by
  intro h
  simp [equationValid] at h

private theorem repeatedSource_preserves_occurrences :
    ∃ hs : equationValid repeatedSource,
      (decodePorts repeatedSource hs).rows (⟨0, by decide⟩ : Fin 1) =
        [⟨0, by decide⟩, ⟨0, by decide⟩] := by
  let i : Fin repeatedSource.2.1.length := ⟨0, by decide⟩
  refine ⟨by rfl, ?_⟩
  change (decodePorts repeatedSource (by rfl)).rows i = [i, i]
  rfl

private theorem invalidSources_emit_sentinel :
    emitUnit (1, [], [], 0) = ([[]], [], 0) ∧
      emitUnit (1, [[1]], [false], 0) = ([[]], [], 0) := by
  constructor <;> rfl

private theorem duplicateFace_rejected :
    ¬ cycleValid ([[0], [0]], [], 0) := by
  intro h
  exact (List.nodup_cons.mp h.2.1).1 (by simp)

private theorem emptyFace_rejected :
    ¬ cycleValid ([[]], [], 0) := by
  intro h
  have hlen := (h.1 [] (by simp)).1
  simp at hlen

private theorem missingSingleton_rejected :
    ¬ cycleValid ([[0, 1]], [false], 0) := by
  intro h
  obtain ⟨_, _, hclosed, _, _⟩ := h
  have hsub : ({0} : Finset ℕ) ∈ ({0, 1} : Finset ℕ).powerset.erase ∅ := by simp
  obtain ⟨q, hq, hqeq⟩ := hclosed [0, 1] (by simp) {0} hsub
  have hq' : q = [0, 1] := by simpa using hq
  subst q
  have hcard := congrArg Finset.card hqeq
  norm_num at hcard

private theorem noncycle_rejected :
    ¬ cycleValid ([[0], [1], [0, 1]], [true], 0) := by
  intro h
  have hdegree := h.2.2.2.2.1 0 (by simp)
  change 1 % 2 = 0 at hdegree
  norm_num at hdegree

end TDA.Simplicial.Localization
