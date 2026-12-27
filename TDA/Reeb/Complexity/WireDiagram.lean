import Mathlib.Data.List.GetD
import TDA.Reeb.Complexity.Merge

namespace TDA.Reeb.Complexity

/-- Vertex markers by level and zero-based endpoint pairs by gap, in arc occurrence order. -/
abbrev DiagramCode := List (List Bool) × List (List (ℕ × ℕ))

namespace WireDiagram

variable {n : ℕ}

private def block {α : Type} {k : ℕ} (xs : List α) (h : xs.length = k) (i : Fin k) : α :=
  xs[i.val]'(h.symm ▸ i.isLt)

@[simp] private theorem block_ofFn {α : Type} {k : ℕ} (f : Fin k → α) (i : Fin k)
    (h : (List.ofFn f).length = k) : block (List.ofFn f) h i = f i := by
  simp [block]

private def widths (d : DiagramCode) (hv : d.1.length = n + 1) (i : Fin (n + 1)) : ℕ :=
  (block d.1 hv i).length

private def arcBlock (d : DiagramCode) (he : d.2.length = n) (e : Fin n) : List (ℕ × ℕ) :=
  block d.2 he e

private abbrev InBounds (d : DiagramCode) (hv : d.1.length = n + 1)
    (he : d.2.length = n) : Prop :=
  ∀ (e : Fin n) (a : Fin (arcBlock d he e).length),
    (arcBlock d he e)[a.val].1 < widths d hv e.castSucc ∧
    (arcBlock d he e)[a.val].2 < widths d hv e.succ

private def layers (d : DiagramCode) (hv : d.1.length = n + 1) (he : d.2.length = n)
    (h : InBounds d hv he) : Layers n where
  verts := widths d hv
  arcs e := (arcBlock d he e).length
  left e a := ⟨(arcBlock d he e)[a.val].1, (h e a).1⟩
  right e a := ⟨(arcBlock d he e)[a.val].2, (h e a).2⟩

/-- Read the checked vertex and arc blocks over `n + 1` levels, preserving each arc occurrence. -/
def read (d : DiagramCode) : Option (Layers n) :=
  if hv : d.1.length = n + 1 then
    if he : d.2.length = n then
      if h : InBounds d hv he ∧ (d.1.all (·.all (! ·))) = true then
        some (layers d hv he h.1)
      else none
    else none
  else none

/-- Emit one false marker per vertex and one endpoint pair per arc, in index order. -/
def write (L : Layers n) : DiagramCode :=
  (List.ofFn (fun i => List.replicate (L.verts i) false),
    List.ofFn (fun e => List.ofFn (fun a => ((L.left e a).val, (L.right e a).val))))

private theorem layers_ext {L N : Layers n}
    (hv : L.verts = N.verts) (he : L.arcs = N.arcs)
    (hl : ∀ e a b, a.val = b.val → (L.left e a).val = (N.left e b).val)
    (hr : ∀ e a b, a.val = b.val → (L.right e a).val = (N.right e b).val) : L = N := by
  cases L with
  | mk lv le ll lr =>
    cases N with
    | mk nv ne nl nr =>
      dsimp at hv he
      subst nv ne
      congr
      · exact funext fun e => funext fun a => Fin.ext (hl e a a rfl)
      · exact funext fun e => funext fun a => Fin.ext (hr e a a rfl)

private theorem widths_write (L : Layers n) (hv : (write L).1.length = n + 1) (i : Fin (n + 1)) :
    widths (write L) hv i = L.verts i := by
  simp only [widths, write, block_ofFn, List.length_replicate]

private theorem arcBlock_write (L : Layers n) (he : (write L).2.length = n) (e : Fin n) :
    arcBlock (write L) he e = List.ofFn (fun a => ((L.left e a).val, (L.right e a).val)) := by
  simp [arcBlock, write]

private theorem written_arc (L : Layers n) (he : (write L).2.length = n) (e : Fin n)
    (a : Fin (arcBlock (write L) he e).length) (b : Fin (L.arcs e)) (hab : a.val = b.val) :
    (arcBlock (write L) he e)[a.val] = ((L.left e b).val, (L.right e b).val) := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem a.isLt]
  simp [arcBlock_write, hab, b.isLt]

/-- Decoding the emitted blocks recovers all vertex counts and both endpoint maps. -/
theorem read_write (L : Layers n) : read (write L) = some L := by
  have hv : (write L).1.length = n + 1 := List.length_ofFn
  have he : (write L).2.length = n := List.length_ofFn
  have hcounts (e : Fin n) : (arcBlock (write L) he e).length = L.arcs e := by
    simp [arcBlock_write]
  have hb : InBounds (write L) hv he := by
    intro e a
    let b := a.cast (hcounts e)
    rw [written_arc L he e a b rfl, widths_write, widths_write]
    exact ⟨(L.left e b).isLt, (L.right e b).isLt⟩
  have hm : (write L).1.all (·.all (! ·)) = true := by
    simp [write, List.all_eq_true]
  rw [read, dite_eq_left hv, dite_eq_left he, dite_eq_left (And.intro hb hm), Option.some.injEq]
  refine layers_ext (funext (widths_write L hv)) (funext hcounts) ?_ ?_
  · intro e a b hab
    exact congrArg Prod.fst (written_arc L he e a b hab)
  · intro e a b hab
    exact congrArg Prod.snd (written_arc L he e a b hab)

/-- A successfully decoded diagram code is the emitted code of its layers. -/
theorem write_of_read {d : DiagramCode} {L : Layers n} (h : read d = some L) : write L = d := by
  unfold read at h
  split at h
  next hv =>
    split at h
    next he =>
      split at h
      next hb =>
        cases h
        refine Prod.ext (List.ext_getElem (by simp [write, hv]) ?_)
          (List.ext_getElem (by simp [write, he]) ?_)
        · intro i hi hj
          have hfalse := List.all_eq_true.mp hb.2 _ (List.getElem_mem hj)
          simp only [write, List.getElem_ofFn]
          exact (List.eq_replicate_iff.mpr ⟨rfl, by simpa [block] using hfalse⟩).symm
        · intro e _ hj
          simp only [write, List.getElem_ofFn]
          exact List.ofFn_getElem
      next => contradiction
    next => contradiction
  next => contradiction

private theorem block_lengths {α : Type} {k : ℕ} (xs : List (List α)) (h : xs.length = k) :
    List.ofFn (fun i => (block xs h i).length) = xs.map List.length := by
  apply List.ext_getElem (by simp [h])
  intro i hi hj
  simp [block]

/-- On successful decoding the total vertex and arc counts equal the raw block length sums. -/
theorem read_counts {d : DiagramCode} {L : Layers n} (h : read d = some L) :
    (List.ofFn L.verts).sum = (d.1.map List.length).sum ∧
    (List.ofFn L.arcs).sum = (d.2.map List.length).sum := by
  unfold read at h
  split at h
  next hv =>
    split at h
    next he =>
      split at h
      next hb =>
        cases h
        exact ⟨congrArg List.sum (block_lengths d.1 hv),
          congrArg List.sum (block_lengths d.2 he)⟩
      next => contradiction
    next => contradiction
  next => contradiction

private abbrev OrderedLeft (L : Layers n) : Prop :=
  ∀ e : Fin n, List.ofFn (fun a => (L.left e a).val) = List.range (L.verts e.castSucc)

private theorem arcs_eq_width {L : Layers n} (h : OrderedLeft L) (e : Fin n) :
    L.arcs e = L.verts e.castSucc := by
  simpa only [List.length_ofFn, List.length_range] using congrArg List.length (h e)

private theorem left_val_eq {L : Layers n} (h : OrderedLeft L) (e : Fin n) (a : Fin (L.arcs e)) :
    (L.left e a).val = a.val := by
  have hr : a.val < L.verts e.castSucc := arcs_eq_width h e ▸ a.isLt
  simpa [List.getElem?_ofFn, a.isLt, List.getElem?_eq_getElem (l := List.range _)
    (i := a.val) (by simpa using hr)] using congrArg (fun xs : List ℕ => xs[a.val]?) (h e)

/-- Check that the last level is a singleton and each gap's left indices enumerate the lower
vertex block in order. The checked right endpoints give the merge steps. -/
def asMerge (L : Layers n) : Option (Merge n) :=
  if h : L.verts (Fin.last n) = 1 ∧ OrderedLeft L then
    some ⟨L.verts, fun e a => L.right e (a.cast (arcs_eq_width h.2 e).symm), h.1⟩
  else none

private theorem layers_left_map_eq (d : DiagramCode) (hv : d.1.length = n + 1)
    (he : d.2.length = n) (hb : InBounds d hv he) (e : Fin n) :
    (d.2.getD e.val []).map Prod.fst =
      List.ofFn (fun a : Fin (arcBlock d he e).length => ((layers d hv he hb).left e a).val) := by
  have hi : e.val < d.2.length := by omega
  have hget := List.getD_eq_getElem d.2 [] hi
  apply List.ext_getElem
  · simp only [List.length_map, List.length_ofFn]
    change (d.2.getD e.val []).length = (d.2[e.val]'(he.symm ▸ e.isLt)).length
    exact congrArg List.length hget
  · intro i hi hj
    have hopt := congrArg (fun xs : List (ℕ × ℕ) => xs[i]?) hget
    have hiGet : i < (d.2.getD e.val []).length := by simpa using hi
    have hiRaw : i < (d.2[e.val]'(he.symm ▸ e.isLt)).length := by
      have hiArc : i < (arcBlock d he e).length := by simpa using hj
      simpa [arcBlock, block] using hiArc
    have hcell :
        (d.2.getD e.val [])[i]'hiGet = (d.2[e.val]'(he.symm ▸ e.isLt))[i]'hiRaw := by
      apply Option.some.inj
      simpa only [List.getElem?_eq_getElem hiGet, List.getElem?_eq_getElem hiRaw] using hopt
    simp only [List.getElem_map, List.getElem_ofFn, layers, arcBlock, block]
    change Prod.fst ((d.2.getD e.val [])[i]'hiGet) =
      Prod.fst ((d.2[e.val]'(he.symm ▸ e.isLt))[i]'hiRaw)
    exact congrArg Prod.fst hcell

private theorem asMerge_layers_raw_eq (d : DiagramCode) (hv : d.1.length = n + 1)
    (he : d.2.length = n) (hb : InBounds d hv he) :
    (asMerge (layers d hv he hb)).isSome =
      (decide ((d.1.getD n []).length = 1) &&
        (List.range n).all (fun e =>
          (d.2.getD e []).map Prod.fst == List.range (d.1.getD e []).length)) := by
  classical
  let L := layers d hv he hb
  have hwidth (e : Fin n) : L.verts e.castSucc = (d.1.getD e.val []).length := by
    have hi : e.val < d.1.length := by omega
    have hget := List.getD_eq_getElem d.1 [] hi
    dsimp [L, layers, widths, block]
    exact congrArg List.length hget.symm
  have hterminal : L.verts (Fin.last n) = (d.1.getD n []).length := by
    have hi : n < d.1.length := by omega
    have hget := List.getD_eq_getElem d.1 [] hi
    dsimp [L, layers, widths, block]
    exact congrArg List.length hget.symm
  have hleft (e : Fin n) :
      (d.2.getD e.val []).map Prod.fst =
        List.ofFn (fun a : Fin (L.arcs e) => (L.left e a).val) := by
    simpa [L, layers] using layers_left_map_eq d hv he hb e
  have hordered : OrderedLeft L ↔
      ∀ e : Fin n,
        (d.2.getD e.val []).map Prod.fst = List.range (d.1.getD e.val []).length := by
    constructor
    · intro h e
      rw [hleft e]
      simpa [L, hwidth e] using h e
    · intro h e
      have heq := h e
      rw [hleft e] at heq
      simpa [L, hwidth e] using heq
  change (asMerge L).isSome = _
  by_cases hcheck : L.verts (Fin.last n) = 1 ∧ OrderedLeft L
  · have hterm : (d.1.getD n []).length = 1 := by
      simpa [hterminal] using hcheck.1
    have hord := hordered.mp hcheck.2
    have hlist : (List.range n).all (fun e =>
        (d.2.getD e []).map Prod.fst == List.range (d.1.getD e []).length) = true := by
      apply List.all_eq_true.mpr
      intro e he
      have h := hord ⟨e, List.mem_range.mp he⟩
      simpa using h
    have hleft : (asMerge L).isSome = true := by
      simp only [asMerge, dite_eq_left hcheck, Option.isSome_some]
    have hraw : (decide ((d.1.getD n []).length = 1) &&
        (List.range n).all (fun e =>
          (d.2.getD e []).map Prod.fst == List.range (d.1.getD e []).length)) = true := by
      rw [hterm, hlist]
      rfl
    rw [hleft, hraw]
  · by_cases hterm : (d.1.getD n []).length = 1
    · have hord : ¬ ∀ e : Fin n,
          (d.2.getD e.val []).map Prod.fst = List.range (d.1.getD e.val []).length := by
        intro h
        apply hcheck
        exact ⟨by simpa [hterminal] using hterm, hordered.mpr h⟩
      have hlist : (List.range n).all (fun e =>
          (d.2.getD e []).map Prod.fst == List.range (d.1.getD e []).length) = false := by
        cases hscan : (List.range n).all (fun e =>
            (d.2.getD e []).map Prod.fst == List.range (d.1.getD e []).length) with
        | false => rfl
        | true =>
          have hall := List.all_eq_true.mp hscan
          obtain ⟨e, hbad⟩ := Classical.not_forall.mp hord
          have hgood := hall e.val (List.mem_range.mpr e.isLt)
          have hEq : (d.2.getD e.val []).map Prod.fst = List.range (d.1.getD e.val []).length := by
            simpa using hgood
          exact False.elim (hbad hEq)
      have hnotOrdered : ¬ OrderedLeft L := by
        intro ho
        exact hord (hordered.mp ho)
      have hleft : (asMerge L).isSome = false := by
        have hno : ¬ (L.verts (Fin.last n) = 1 ∧ OrderedLeft L) := by
          intro h
          exact hnotOrdered h.2
        simp only [asMerge, dite_eq_right hno, Option.isSome_none]
      have hraw : (decide ((d.1.getD n []).length = 1) &&
          (List.range n).all (fun e =>
            (d.2.getD e []).map Prod.fst == List.range (d.1.getD e []).length)) = false := by
        rw [hterm, hlist]
        rfl
      rw [hleft, hraw]
    · have hnotTerminal : ¬ L.verts (Fin.last n) = 1 := by
        intro h
        apply hterm
        simpa [hterminal] using h
      have hleft : (asMerge L).isSome = false := by
        have hno : ¬ (L.verts (Fin.last n) = 1 ∧ OrderedLeft L) := by
          intro h
          exact hnotTerminal h.1
        simp only [asMerge, dite_eq_right hno, Option.isSome_none]
      have hraw : (decide ((d.1.getD n []).length = 1) &&
          (List.range n).all (fun e =>
            (d.2.getD e []).map Prod.fst == List.range (d.1.getD e []).length)) = false := by
        have hdec : decide ((d.1.getD n []).length = 1) = false :=
          decide_eq_false_iff_not.mpr hterm
        rw [hdec]
        rfl
      rw [hleft, hraw]

/-- Reading then merge-checking agrees with the raw terminal and left-order syntax. -/
theorem read_asMerge_isSome_eq (d : DiagramCode) :
    ((read (n := n) d).bind (asMerge (n := n))).isSome =
      ((read (n := n) d).isSome && decide ((d.1.getD n []).length = 1) &&
        (List.range n).all (fun e =>
          (d.2.getD e []).map Prod.fst == List.range (d.1.getD e []).length)) := by
  cases hread : read (n := n) d with
  | none => simp
  | some L =>
    unfold read at hread
    split at hread
    · rename_i hv
      split at hread
      · rename_i he
        split at hread
        · rename_i hchecked
          cases hread
          simp only [Option.bind_some, Option.isSome_some]
          rw [asMerge_layers_raw_eq d hv he hchecked.1]
          simp
        · contradiction
      · contradiction
    · contradiction

/-- Successful merge validation preserves the entire incidence diagram. -/
theorem layers_of_asMerge {L : Layers n} {X : Merge n} (h : asMerge L = some X) :
    X.layers = L := by
  unfold asMerge at h
  split at h
  next hv =>
    cases h
    refine layers_ext rfl (funext fun e => (arcs_eq_width hv.2 e).symm) ?_ ?_
    · intro e a b hab
      exact hab.trans (left_val_eq hv.2 e b).symm
    · intro e a b hab
      exact congrArg (fun c => (L.right e c).val) (Fin.ext hab)
  next => contradiction

/-- Validating the layer diagram of a merge tree recovers that merge tree. -/
theorem asMerge_layers (X : Merge n) : asMerge X.layers = some X := by
  have ho : OrderedLeft X.layers := by
    intro e
    apply List.ext_getElem (by simp [Merge.layers])
    intros
    simp [Merge.layers]
  have h : X.layers.verts (Fin.last n) = 1 ∧ OrderedLeft X.layers := ⟨X.root, ho⟩
  rw [asMerge, dite_eq_left h]
  rfl

end WireDiagram

end TDA.Reeb.Complexity
