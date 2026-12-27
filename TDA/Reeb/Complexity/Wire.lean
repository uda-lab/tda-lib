import Mathlib.Data.List.GetD
import TDA.Reeb.Complexity.Cells
import TDA.Reeb.Complexity.Merge
import TDA.Reeb.Complexity.WireFraction
import TDA.Reeb.Complexity.WireDiagram

/-!
# Common-grid wire for finite Reeb and merge diagrams

Both diagrams use the same nonempty rational height list. Vertex markers and endpoint pairs
give the finite incidence data by occurrence. Decision codes also carry a nonnegative
rational radius. The readers check syntax, and the three languages apply the corresponding
semantic predicate to the decoded data.
-/

namespace TDA.Reeb.Complexity

/-- One height list and two diagrams on that common grid. -/
abbrev IsoCode := List FractionCode × DiagramCode × DiagramCode

/-- A specified rational radius followed by the common-grid pair. -/
abbrev DecisionCode := FractionCode × IsoCode

variable {n : ℕ}

private def height (x : IsoCode) (h : x.1.length = n + 1) (i : Fin (n + 1)) : FractionCode :=
  x.1[i.val]'(h.symm ▸ i.isLt)

private def readPairAt (x : IsoCode) (h : x.1.length = n + 1) :
    Option (Grid n × Layers n × Layers n) := do
  let g ← WireFraction.readGrid (height x h)
  let L ← WireDiagram.read x.2.1
  let N ← WireDiagram.read x.2.2
  return (g, L, N)

/-- Reject an empty or invalid common grid, or either invalid diagram. -/
def readPair (x : IsoCode) : Option (Σ n : ℕ, Grid n × Layers n × Layers n) :=
  match h : x.1.length with
  | 0 => none
  | n + 1 => (readPairAt x h).map (Sigma.mk n)

/-- Read a common-grid pair with a checked nonnegative rational radius. -/
def readR (x : DecisionCode) : Option (Σ n : ℕ, Grid n × Layers n × Layers n × Radius) := do
  let r ← WireFraction.readRadius x.1
  let ⟨n, g, L, N⟩ ← readPair x.2
  return ⟨n, g, L, N, r⟩

/-- Read a witnessed-radius problem input whose layer diagrams both satisfy merge syntax. -/
def readM (x : DecisionCode) : Option (Σ n : ℕ, Grid n × Merge n × Merge n × Radius) := do
  let ⟨n, g, L, N, r⟩ ← readR x
  let X ← WireDiagram.asMerge L
  let Y ← WireDiagram.asMerge N
  return ⟨n, g, X, Y, r⟩

/-- The language of valid common-grid codes for height-preserving Reeb isomorphism. -/
def isoProblem : Set IsoCode := {x | match readPair x with
  | none => False
  | some ⟨_, g, L, N⟩ => IsoYes g L N}

/-- The language of valid codes for finite Reeb interleavings at the specified radius. -/
def reebProblem : Set DecisionCode := {x | match readR x with
  | none => False
  | some ⟨_, g, L, N, r⟩ => ReebAt g L N (eps r)}

/-- The language of valid codes for strict-cut merge interleavings at the specified radius. -/
def mergeProblem : Set DecisionCode := {x | match readM x with
  | none => False
  | some ⟨_, g, X, Y, r⟩ => TreeAt g X Y .strict (eps r)}

/-- Membership in the isomorphism language is the predicate on a successfully decoded pair. -/
theorem mem_isoProblem_iff (x : IsoCode) :
    x ∈ isoProblem ↔ match readPair x with
    | none => False
    | some ⟨_, g, L, N⟩ => IsoYes g L N := Iff.rfl

/-- Membership in the Reeb language is the specified-radius predicate on decoded layers. -/
theorem mem_reebProblem_iff (x : DecisionCode) :
    x ∈ reebProblem ↔ match readR x with
    | none => False
    | some ⟨_, g, L, N, r⟩ => ReebAt g L N (eps r) := Iff.rfl

/-- Membership in the merge language is the strict-cut predicate on decoded merge trees. -/
theorem mem_mergeProblem_iff (x : DecisionCode) :
    x ∈ mergeProblem ↔ match readM x with
    | none => False
    | some ⟨_, g, X, Y, r⟩ => TreeAt g X Y .strict (eps r) := Iff.rfl

/-- Emit the common heights in level order followed by the two incidence diagrams. -/
def writePair (g : Grid n) (L N : Layers n) : IsoCode :=
  (List.ofFn (fun i => WireFraction.write (g.q i)), WireDiagram.write L, WireDiagram.write N)

/-- Prepend the encoded rational radius to a common-grid pair. -/
def writeDecision (g : Grid n) (L N : Layers n) (r : Radius) : DecisionCode :=
  (WireFraction.write r.val, writePair g L N)

/-- Test whether the wire has a valid radius, grid and two valid merge diagrams. -/
def validMerge (x : DecisionCode) : Bool :=
  (readM x).isSome

/-- The merge syntax bit agrees with success of the merge reader, regardless of membership. -/
theorem validMerge_eq_isSome (x : DecisionCode) : validMerge x = (readM x).isSome := rfl

private theorem readPair_at_length (x : IsoCode) (h : x.1.length = n + 1) :
    readPair x = (readPairAt x h).map (Sigma.mk n) := by
  unfold readPair
  split
  next hz => omega
  next m hm =>
    obtain rfl : m = n := by omega
    rfl

/-- Reading the emitted common-grid pair recovers the grid and both diagrams exactly. -/
theorem readPair_writePair (g : Grid n) (L N : Layers n) :
    readPair (writePair g L N) = some ⟨n, g, L, N⟩ := by
  have h : (writePair g L N).1.length = n + 1 := List.length_ofFn
  have hq : height (writePair g L N) h = fun i => WireFraction.write (g.q i) := by
    funext i
    change (List.ofFn (fun j => WireFraction.write (g.q j)))[i.val] = _
    exact List.getElem_ofFn _
  have hL : WireDiagram.read (writePair g L N).2.1 = some L := WireDiagram.read_write L
  have hN : WireDiagram.read (writePair g L N).2.2 = some N := WireDiagram.read_write N
  rw [readPair_at_length _ h]
  simp only [readPairAt, hq, WireFraction.readGrid_write, hL, hN]
  rfl

/-- Reading a Reeb decision code emitted from layers recovers the pair and radius. -/
theorem readR_writeDecision (g : Grid n) (L N : Layers n) (r : Radius) :
    readR (writeDecision g L N r) = some ⟨n, g, L, N, r⟩ := by
  simp [readR, writeDecision, WireFraction.readRadius_write, readPair_writePair]

/-- Reading a decision code emitted from merge layers recovers the merge trees and radius. -/
theorem readM_writeDecision (g : Grid n) (X Y : Merge n) (r : Radius) :
    readM (writeDecision g X.layers Y.layers r) = some ⟨n, g, X, Y, r⟩ := by
  simp [readM, readR_writeDecision, WireDiagram.asMerge_layers]

/-- A successfully decoded merge pair has a Reeb decode on the same underlying layers. -/
theorem readR_of_readM {x : DecisionCode} {g : Grid n} {X Y : Merge n} {r : Radius}
    (h : readM x = some ⟨n, g, X, Y, r⟩) :
    readR x = some ⟨n, g, X.layers, Y.layers, r⟩ := by
  unfold readM at h
  obtain ⟨⟨m, t, L, N, s⟩, hR, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [WireDiagram.layers_of_asMerge hA, WireDiagram.layers_of_asMerge hB]
  exact hR

private theorem layer_reads_of_readPairAt {x : IsoCode} {hl : x.1.length = n + 1}
    {g : Grid n} {L N : Layers n} (h : readPairAt x hl = some (g, L, N)) :
    WireDiagram.read x.2.1 = some L ∧ WireDiagram.read x.2.2 = some N := by
  unfold readPairAt at h
  obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨hA, hB⟩

/-- Both raw diagrams of a decoded pair decode to its layers. -/
theorem readPair_layer_reads {x : IsoCode} {g : Grid n} {L N : Layers n}
    (h : readPair x = some ⟨n, g, L, N⟩) :
    WireDiagram.read x.2.1 = some L ∧ WireDiagram.read x.2.2 = some N := by
  unfold readPair at h
  split at h
  · contradiction
  next k hk =>
    obtain ⟨data, hd, hs⟩ := Option.map_eq_some_iff.mp h
    cases hs
    exact layer_reads_of_readPairAt hd

/-- A successful Reeb read exposes the two raw diagrams it decoded. -/
theorem readR_layer_reads {x : DecisionCode} {g : Grid n} {L N : Layers n} {r : Radius}
    (h : readR x = some ⟨n, g, L, N, r⟩) :
    WireDiagram.read x.2.2.1 = some L ∧ WireDiagram.read x.2.2.2 = some N := by
  unfold readR at h
  obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨m, t, A, B⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact readPair_layer_reads hp

/-- The raw heights of a decoded pair decode to its grid. -/
theorem readPair_grid_read {x : IsoCode} {g : Grid n} {L N : Layers n}
    (h : readPair x = some ⟨n, g, L, N⟩) :
    ∃ hl : x.1.length = n + 1,
      WireFraction.readGrid (fun i => x.1[i.val]'(hl.symm ▸ i.isLt)) = some g := by
  unfold readPair at h
  split at h
  · contradiction
  next k hk =>
    obtain ⟨data, hd, hs⟩ := Option.map_eq_some_iff.mp h
    cases hs
    unfold readPairAt at hd
    obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨A, _, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨B, _, hd⟩ := Option.bind_eq_some_iff.mp hd
    cases hd
    exact ⟨hk, ht⟩

/-- A successful Reeb read exposes the raw radius and the pair it decoded. -/
theorem readR_pair_read {x : DecisionCode} {g : Grid n} {L N : Layers n} {r : Radius}
    (h : readR x = some ⟨n, g, L, N, r⟩) :
    WireFraction.readRadius x.1 = some r ∧ readPair x.2 = some ⟨n, g, L, N⟩ := by
  unfold readR at h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨m, t, A, B⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨hs, hp⟩

/-- Both diagrams of a decoded pair have exactly the vertex and arc totals supplied by their
blocks, and their common level count is the number of supplied heights. -/
theorem readPair_counts {x : IsoCode} {g : Grid n} {L N : Layers n}
    (h : readPair x = some ⟨n, g, L, N⟩) :
    n + 1 = x.1.length ∧
    ((List.ofFn L.verts).sum = (x.2.1.1.map List.length).sum ∧
      (List.ofFn L.arcs).sum = (x.2.1.2.map List.length).sum) ∧
    ((List.ofFn N.verts).sum = (x.2.2.1.map List.length).sum ∧
      (List.ofFn N.arcs).sum = (x.2.2.2.map List.length).sum) := by
  unfold readPair at h
  split at h
  · contradiction
  next m hm =>
    obtain ⟨data, hd, hs⟩ := Option.map_eq_some_iff.mp h
    cases hs
    obtain ⟨hL, hN⟩ := layer_reads_of_readPairAt hd
    exact ⟨hm.symm, WireDiagram.read_counts hL, WireDiagram.read_counts hN⟩

/-- The layer sizes of a decoded Reeb decision code are exactly the supplied list counts. -/
theorem readR_counts {x : DecisionCode} {g : Grid n} {L N : Layers n} {r : Radius}
    (h : readR x = some ⟨n, g, L, N, r⟩) :
    n + 1 = x.2.1.length ∧
    ((List.ofFn L.verts).sum = (x.2.2.1.1.map List.length).sum ∧
      (List.ofFn L.arcs).sum = (x.2.2.1.2.map List.length).sum) ∧
    ((List.ofFn N.verts).sum = (x.2.2.2.1.map List.length).sum ∧
      (List.ofFn N.arcs).sum = (x.2.2.2.2.map List.length).sum) := by
  unfold readR at h
  obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨m, t, A, B⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact readPair_counts hp

/-- The layer sizes of a decoded merge decision code are exactly the supplied list counts. -/
theorem readM_counts {x : DecisionCode} {g : Grid n} {X Y : Merge n} {r : Radius}
    (h : readM x = some ⟨n, g, X, Y, r⟩) :
    n + 1 = x.2.1.length ∧
    ((List.ofFn X.layers.verts).sum = (x.2.2.1.1.map List.length).sum ∧
      (List.ofFn X.layers.arcs).sum = (x.2.2.1.2.map List.length).sum) ∧
    ((List.ofFn Y.layers.verts).sum = (x.2.2.2.1.map List.length).sum ∧
      (List.ofFn Y.layers.arcs).sum = (x.2.2.2.2.map List.length).sum) :=
  readR_counts (readR_of_readM h)

/-- Reading one fixed-length pair succeeds exactly when its three readers succeed. -/
private theorem readPairAt_isSome_eq (x : IsoCode) (h : x.1.length = n + 1) :
    (readPairAt x h).isSome =
      (((WireFraction.readGrid (height x h)).isSome &&
        (WireDiagram.read (n := n) x.2.1).isSome) &&
        (WireDiagram.read (n := n) x.2.2).isSome) := by
  unfold readPairAt
  cases hgrid : WireFraction.readGrid (height x h) with
  | none => rfl
  | some g =>
    cases hleft : WireDiagram.read (n := n) x.2.1 with
    | none => rfl
    | some L =>
      cases hright : WireDiagram.read (n := n) x.2.2 with
      | none => rfl
      | some N => rfl

/-- Pair decoding succeeds exactly when its raw grid and both diagram blocks decode. -/
theorem readPair_isSome_eq (x : IsoCode) :
    (readPair x).isSome =
      match x.1 with
      | [] => false
      | _ :: rest =>
        (WireFraction.readGrid
          (fun i : Fin (rest.length + 1) => x.1.getD i.val (false, 0, 1))).isSome &&
          (WireDiagram.read (n := rest.length) x.2.1).isSome &&
          (WireDiagram.read (n := rest.length) x.2.2).isSome := by
  rcases x with ⟨hs, dL, dR⟩
  cases hs with
  | nil => rfl
  | cons first rest =>
    let n := rest.length
    have hlen : (first :: rest).length = n + 1 := by simp [n]
    have hheight : height (first :: rest, dL, dR) hlen =
        (fun i : Fin (n + 1) => (first :: rest).getD i.val (false, 0, 1)) := by
      funext i
      have hi : i.val < (first :: rest).length := by rw [hlen]; exact i.isLt
      exact (List.getD_eq_getElem (first :: rest) (false, 0, 1) hi).symm
    have hgridEq := congrArg WireFraction.readGrid hheight
    rw [readPair_at_length _ hlen]
    have hmap :
        ((readPairAt (n := n) (first :: rest, dL, dR) hlen).map
          (fun p : Grid n × Layers n × Layers n =>
            (⟨n, p⟩ : Σ m : ℕ, Grid m × Layers m × Layers m))).isSome =
          (readPairAt (n := n) (first :: rest, dL, dR) hlen).isSome := by
      cases readPairAt (n := n) (first :: rest, dL, dR) hlen <;> rfl
    rw [hmap, readPairAt_isSome_eq, hgridEq]

end TDA.Reeb.Complexity
