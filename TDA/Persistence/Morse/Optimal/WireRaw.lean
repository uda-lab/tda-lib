import TDA.Persistence.Morse.Optimal.WireCore

set_option autoImplicit false

namespace TDA.Persistence.Morse.Optimal

private def rawGraphValid (n : ℕ) (edges : List (ℕ × ℕ)) : Prop :=
  edges.Nodup ∧ edges.all (fun e => decide (e.1 < e.2 ∧ e.2 < n)) = true

private instance rawGraphValid_decidable (n : ℕ) (edges : List (ℕ × ℕ)) :
    Decidable (rawGraphValid n edges) := by
  unfold rawGraphValid
  infer_instance

private def rawEdgeFin (n : ℕ) (edges : List (ℕ × ℕ))
    (h : rawGraphValid n edges) (e : {edge // edge ∈ edges}) : Fin n × Fin n :=
  let he := of_decide_eq_true ((List.all_eq_true.mp h.2) e.val e.property)
  (⟨e.val.1, Nat.lt_trans he.1 he.2⟩, ⟨e.val.2, he.2⟩)

private def rawGraph (n : ℕ) (edges : List (ℕ × ℕ))
    (h : rawGraphValid n edges) : Graph where
  n := n
  edges := edges.attach.map (rawEdgeFin n edges h)
  lt := by
    intro e he
    rcases List.mem_map.mp he with ⟨raw, hraw, rfl⟩
    exact (of_decide_eq_true ((List.all_eq_true.mp h.2) raw.val raw.property)).1
  unique := by
    have hattach : edges.attach.Nodup := List.nodup_attach.mpr h.1
    apply hattach.map_on
    intro a ha b hb hab
    apply Subtype.ext
    have hval := congrArg (fun e : Fin n × Fin n => (e.1.val, e.2.val)) hab
    exact hval

private theorem rawGraphValid_finGraph (G : Graph) :
    rawGraphValid G.n (G.edges.map fun e => (e.1.val, e.2.val)) := by
  constructor
  · exact G.unique.map (by
      intro a b hab
      apply Prod.ext
      · exact Fin.ext (congrArg Prod.fst hab)
      · exact Fin.ext (congrArg Prod.snd hab))
  · apply List.all_eq_true.mpr
    intro e he
    rcases List.mem_map.mp he with ⟨f, hf, rfl⟩
    simp [G.lt f hf]

private theorem graph_ext {G H : Graph} (hn : G.n = H.n)
    (he : hn ▸ G.edges = H.edges) : G = H := by
  cases G with
  | mk n edges hlt hnodup =>
      cases H with
      | mk n' edges' hlt' hnodup' =>
          cases hn
          simp only at he
          cases he
          rfl

/-- Emit the rooted Morse wire for vertex-cover budget `k` on `n` vertices when `edges` is
duplicate-free and every edge `(u, v)` satisfies `u < v < n`; otherwise return the fixed malformed
wire. -/
def toWireRaw (n : ℕ) (edges : List (ℕ × ℕ)) (k : ℕ) : MorseWire :=
  if h : rawGraphValid n edges then toWire (rawGraph n edges h) k else ([[]], 0)

private theorem rawGraph_eq_of_finGraph (G : Graph) :
    rawGraph G.n (G.edges.map fun e => (e.1.val, e.2.val)) (rawGraphValid_finGraph G) = G := by
  classical
  apply graph_ext (G := rawGraph G.n (G.edges.map fun e => (e.1.val, e.2.val))
    (rawGraphValid_finGraph G)) (H := G) rfl
  symm
  calc
    G.edges = G.edges.attach.map Subtype.val := (List.attach_map_subtype_val _).symm
    _ = (G.edges.map fun e => (e.1.val, e.2.val)).attach.map
        (rawEdgeFin G.n (G.edges.map fun e => (e.1.val, e.2.val))
          (rawGraphValid_finGraph G)) := by
      rw [List.attach_map]
      simp only [List.map_map]
      apply List.map_congr_left
      intro e he
      apply Prod.ext <;> apply Fin.ext <;> rfl

/-- Natural-list emission agrees exactly with indexed emission for every `Graph`. -/
theorem toWireRaw_eq_toWire (G : Graph) (k : ℕ) :
    toWireRaw G.n (G.edges.map fun e => (e.1.val, e.2.val)) k = toWire G k := by
  unfold toWireRaw
  rw [dite_eq_left (rawGraphValid_finGraph G), rawGraph_eq_of_finGraph]

/-- Forward face-list equation for the natural-list emitter on a valid graph. -/
theorem toWireRaw_faces (G : Graph) (k : ℕ) :
    (toWireRaw G.n (G.edges.map fun e => (e.1.val, e.2.val)) k).1 =
      (input G).map (fun p => p.1.sort) := by
  rw [toWireRaw_eq_toWire, toWire_faces]

/-- Forward threshold equation for the natural-list emitter on a valid graph. -/
theorem toWireRaw_threshold (G : Graph) (k : ℕ) :
    (toWireRaw G.n (G.edges.map fun e => (e.1.val, e.2.val)) k).2 = capacity G - k := by
  rw [toWireRaw_eq_toWire, toWire_threshold]

end TDA.Persistence.Morse.Optimal
