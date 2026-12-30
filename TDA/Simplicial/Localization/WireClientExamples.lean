import TDA.Simplicial.Localization.Wire

namespace TDA.Simplicial.Localization

example :
    ([[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]], [true, true, true], 0) ∈
      cycleYes := by
  let clientTriangleFaces : List (List ℕ) :=
    [[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]]
  let clientTriangleBoundary : CycleWire :=
    (clientTriangleFaces, [true, true, true], 3)
  let clientTriangleZero : CycleWire :=
    (clientTriangleFaces, [false, false, false], 0)

  have clientTriangle_subfaces_fin (s : Finset (Fin 3)) (hs : s.Nonempty) :
      ∃ q ∈ clientTriangleFaces, q.toFinset = s.image Fin.val := by
    classical
    fin_cases s
    · simp at hs
    all_goals
      first
      | exact ⟨[0], by decide, by decide +kernel⟩
      | exact ⟨[1], by decide, by decide +kernel⟩
      | exact ⟨[2], by decide, by decide +kernel⟩
      | exact ⟨[0, 1], by decide, by decide +kernel⟩
      | exact ⟨[0, 2], by decide, by decide +kernel⟩
      | exact ⟨[1, 2], by decide, by decide +kernel⟩
      | exact ⟨[0, 1, 2], by decide, by decide +kernel⟩

  have clientTriangle_subfaces (u : Finset ℕ) (hu : u.Nonempty)
      (hsub : u ⊆ {0, 1, 2}) : ∃ q ∈ clientTriangleFaces, q.toFinset = u := by
    let f : ℕ → Fin 3 := fun n => ⟨n % 3, Nat.mod_lt _ (by omega)⟩
    let s : Finset (Fin 3) := u.image f
    have hs : s.Nonempty := by
      rcases hu with ⟨n, hn⟩
      exact ⟨f n, Finset.mem_image.mpr ⟨n, hn, rfl⟩⟩
    have hval : s.image Fin.val = u := by
      ext n
      constructor
      · intro hn
        rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
        have hm' : m ∈ ({0, 1, 2} : Finset ℕ) := hsub hm
        have hm_lt : m < 3 := by simp at hm'; omega
        simpa [f, Nat.mod_eq_of_lt hm_lt] using hm
      · intro hn
        have hn' : n ∈ ({0, 1, 2} : Finset ℕ) := hsub hn
        have hn_lt : n < 3 := by simp at hn'; omega
        refine Finset.mem_image.mpr ⟨f n, Finset.mem_image.mpr ⟨n, hn, rfl⟩, ?_⟩
        simp [f, Nat.mod_eq_of_lt hn_lt]
    obtain ⟨q, hq, hqeq⟩ := clientTriangle_subfaces_fin s hs
    exact ⟨q, hq, hqeq.trans hval⟩

  have clientTriangleValid (b : Bool) (threshold : ℕ) :
      cycleValid (clientTriangleFaces, [b, b, b], threshold) := by
    change
      (((∀ q ∈ clientTriangleFaces,
          (q.length = 1 ∨ q.length = 2 ∨ q.length = 3) ∧ q.Pairwise (· < ·)) ∧
        clientTriangleFaces.Nodup ∧
        (∀ q ∈ clientTriangleFaces, ∀ u ∈ q.toFinset.powerset.erase ∅,
          ∃ q' ∈ clientTriangleFaces, q'.toFinset = u) ∧
        [b, b, b].length = (clientTriangleFaces.filter fun q => q.length == 2).length) ∧
        ∀ v ∈ clientTriangleFaces.flatten,
          (∑ i : Fin (clientTriangleFaces.filter fun q => q.length == 2).length,
            if [b, b, b].getD i.val false &&
                v ∈ (clientTriangleFaces.filter fun q => q.length == 2).get i then 1 else 0) %
            2 = 0)
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro q hq
        have hq' : q = [0] ∨ q = [1] ∨ q = [2] ∨ q = [0, 1] ∨
            q = [0, 2] ∨ q = [1, 2] ∨ q = [0, 1, 2] := by
          simpa [clientTriangleFaces] using hq
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · decide +kernel
      · intro q hq u hu
        have hq' : q = [0] ∨ q = [1] ∨ q = [2] ∨ q = [0, 1] ∨
            q = [0, 2] ∨ q = [1, 2] ∨ q = [0, 1, 2] := by
          simpa [clientTriangleFaces] using hq
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          rcases Finset.mem_erase.mp hu with ⟨hne, hpower⟩
          have hsub := Finset.mem_powerset.mp hpower
          have hnonempty : u.Nonempty := Finset.ne_empty_iff_nonempty.mp hne
          exact clientTriangle_subfaces u hnonempty (hsub.trans (by decide))
      · cases b <;> decide +kernel
    · intro v hv
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by
        simp [clientTriangleFaces] at hv
        omega
      rcases hv' with rfl | rfl | rfl <;> cases b <;> decide +kernel

  have hboundary := clientTriangleValid true 3
  have hzero := clientTriangleValid false 0
  have hhomologous := cycleHomologous_of_triangleFilling clientTriangleBoundary
    clientTriangleZero hboundary hzero rfl [true] (by decide +kernel) (by
      intro i
      fin_cases i <;> decide +kernel)
  simpa [clientTriangleBoundary, clientTriangleZero, clientTriangleFaces] using
    cycleHomologous_support_feasible clientTriangleBoundary clientTriangleZero hhomologous

end TDA.Simplicial.Localization
