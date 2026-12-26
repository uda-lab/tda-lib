import TDA.Simplicial.Patch.Incidence
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

open TDA.Simplicial

namespace TDA.Persistence.Morse.Optimal

/-- A finite simple graph whose vertices are positions and whose edges are listed in increasing
endpoint order. Isolated vertices remain in `n`. -/
structure Graph where
  /-- The number of vertex positions. -/
  n : ℕ
  /-- The edges, in their chosen list order. -/
  edges : List (Fin n × Fin n)
  /-- Each edge's first endpoint is strictly below its second endpoint. -/
  lt : ∀ e ∈ edges, e.1 < e.2
  /-- No edge occurs more than once in the list. -/
  unique : edges.Nodup

/-- A vertex cover of `G` is a set of positions meeting every listed edge. -/
def covers (G : Graph) (S : Finset (Fin G.n)) : Prop :=
  ∀ e ∈ G.edges, e.1 ∈ S ∨ e.2 ∈ S

/-- The disjoint vertex and edge column labels, in vertex-then-edge order. -/
def columnLabelEquiv (G : Graph) :
    Fin G.n ⊕ Fin G.edges.length ≃ Fin (G.n + G.edges.length) :=
  finSumFinEquiv

/-- The disjoint vertex and endpoint-incidence row labels, in vertex-then-edge order. -/
def rowLabelEquiv (G : Graph) :
    Fin G.n ⊕ (Fin G.edges.length × Fin 2) ≃ Fin (G.n + 2 * G.edges.length) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- The column assigned to vertex position `v`. -/
def vertexCol (G : Graph) (v : Fin G.n) : Fin (G.n + G.edges.length) :=
  columnLabelEquiv G (.inl v)

/-- The column assigned to edge position `e`. -/
def edgeCol (G : Graph) (e : Fin G.edges.length) : Fin (G.n + G.edges.length) :=
  columnLabelEquiv G (.inr e)

/-- The row assigned to vertex position `v`. -/
def vertexRow (G : Graph) (v : Fin G.n) : Fin (G.n + 2 * G.edges.length) :=
  rowLabelEquiv G (.inl v)

/-- The endpoint selected by side 0 or 1 of edge position `e`. -/
def endVertex (G : Graph) (e : Fin G.edges.length) (s : Fin 2) : Fin G.n :=
  if s = 0 then (G.edges.get e).1 else (G.edges.get e).2

/-- The row assigned to side `s` of edge position `e`; side 0 is the first endpoint. -/
def incidenceRow (G : Graph) (e : Fin G.edges.length) (s : Fin 2) :
    Fin (G.n + 2 * G.edges.length) :=
  rowLabelEquiv G (.inr (e, s))

@[simp]
theorem endVertex_zero (G : Graph) (e : Fin G.edges.length) :
    endVertex G e 0 = (G.edges.get e).1 := by
  simp [endVertex]

@[simp]
theorem endVertex_one (G : Graph) (e : Fin G.edges.length) :
    endVertex G e 1 = (G.edges.get e).2 := by
  simp [endVertex]

@[simp]
theorem vertexCol_val (G : Graph) (v : Fin G.n) : (vertexCol G v).val = v.val := by
  simp [vertexCol, columnLabelEquiv]

@[simp]
theorem edgeCol_val (G : Graph) (e : Fin G.edges.length) :
    (edgeCol G e).val = G.n + e.val := by
  simp [edgeCol, columnLabelEquiv]

@[simp]
theorem vertexRow_val (G : Graph) (v : Fin G.n) : (vertexRow G v).val = v.val := by
  simp [vertexRow, rowLabelEquiv]

@[simp]
theorem incidenceRow_val (G : Graph) (e : Fin G.edges.length) (s : Fin 2) :
    (incidenceRow G e s).val = G.n + 2 * e.val + s.val := by
  simp [incidenceRow, rowLabelEquiv, finProdFinEquiv]
  omega

private def endpointRows (G : Graph) (v : Fin G.n) (s : Fin 2) :
    List (Fin (G.n + 2 * G.edges.length)) :=
  (List.finRange G.edges.length).flatMap fun e =>
    if endVertex G e s = v then [incidenceRow G e s, incidenceRow G e s] else []

private def vertexRows (G : Graph) (v : Fin G.n) :
    List (Fin (G.n + 2 * G.edges.length)) :=
  [vertexRow G v] ++ endpointRows G v 0 ++ endpointRows G v 1

private def edgeRows (G : Graph) (e : Fin G.edges.length) :
    List (Fin (G.n + 2 * G.edges.length)) :=
  let endpoints := G.edges.get e
  [incidenceRow G e 0, incidenceRow G e 1,
    vertexRow G endpoints.1, vertexRow G endpoints.1,
    vertexRow G endpoints.2, vertexRow G endpoints.2]

/-- The port columns: a vertex column records its vertex row and both copies of every incident
endpoint row; an edge column records both endpoint rows and two copies of each vertex row. -/
def ports (G : Graph) : Patch.Ports (G.n + 2 * G.edges.length) (G.n + G.edges.length) where
  rows := fun j => Sum.elim (vertexRows G) (edgeRows G) ((columnLabelEquiv G).symm j)

private theorem finRange_sum (n : ℕ) : ∀ f : Fin n → ℕ,
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => intro f; simp
  | succ n ih =>
      intro f
      simp only [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
        List.map_map]
      exact congrArg (fun x => f 0 + x) (ih (fun i => f i.succ))

private theorem endpointRows_length (G : Graph) (v : Fin G.n) (s : Fin 2) :
    (endpointRows G v s).length =
      ∑ e : Fin G.edges.length, if endVertex G e s = v then 2 else 0 := by
  simp only [endpointRows, List.length_flatMap, finRange_sum]
  congr 1
  funext e
  split_ifs <;> simp

private theorem endpointRows_count (G : Graph) (v : Fin G.n) (s : Fin 2)
    (i : Fin (G.n + 2 * G.edges.length)) :
    (endpointRows G v s).count i =
      ∑ e : Fin G.edges.length,
        if endVertex G e s = v ∧ incidenceRow G e s = i then 2 else 0 := by
  classical
  rw [endpointRows, List.count_flatMap, finRange_sum]
  congr 1
  funext e
  by_cases h : endVertex G e s = v
  · by_cases hi : incidenceRow G e s = i <;> simp [h, hi, List.count, beq_iff_eq]
  · simp [h]

private theorem vertexRow_injective (G : Graph) :
    Function.Injective (vertexRow G) := by
  intro v w h
  have h' := (rowLabelEquiv G).injective h
  exact Sum.inl.inj h'

private theorem incidenceRow_injective (G : Graph) :
    Function.Injective (fun x : Fin G.edges.length × Fin 2 => incidenceRow G x.1 x.2) := by
  intro x y h
  have h' := (rowLabelEquiv G).injective h
  exact Sum.inr.inj h'

private theorem incidenceRow_ne_vertexRow (G : Graph) (e : Fin G.edges.length) (s : Fin 2)
    (v : Fin G.n) : incidenceRow G e s ≠ vertexRow G v := by
  intro h
  have h' := (rowLabelEquiv G).injective h
  cases h'

private theorem vertexRow_ne_incidenceRow (G : Graph) (v : Fin G.n)
    (e : Fin G.edges.length) (s : Fin 2) : vertexRow G v ≠ incidenceRow G e s :=
  fun h => incidenceRow_ne_vertexRow G e s v h.symm

private theorem vertexRow_eq_iff (G : Graph) (v w : Fin G.n) :
    vertexRow G v = vertexRow G w ↔ v = w := by
  constructor
  · intro h
    exact Sum.inl.inj ((rowLabelEquiv G).injective h)
  · rintro rfl
    rfl

private theorem incidenceRow_eq_iff (G : Graph) (e f : Fin G.edges.length) (s t : Fin 2) :
    incidenceRow G e s = incidenceRow G f t ↔ e = f ∧ s = t := by
  constructor
  · intro h
    exact Prod.mk.inj (Sum.inr.inj ((rowLabelEquiv G).injective h))
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem endpointRows_count_vertexRow (G : Graph) (v w : Fin G.n) (s : Fin 2) :
    (endpointRows G v s).count (vertexRow G w) = 0 := by
  rw [endpointRows_count]
  apply Finset.sum_eq_zero
  intro e he
  simp [incidenceRow_ne_vertexRow]

private theorem endpointRows_count_incidenceRow (G : Graph) (v : Fin G.n)
    (s : Fin 2) (e : Fin G.edges.length) (t : Fin 2) :
    (endpointRows G v s).count (incidenceRow G e t) =
      if s = t ∧ endVertex G e t = v then 2 else 0 := by
  classical
  rw [endpointRows_count]
  simp_rw [incidenceRow_eq_iff]
  by_cases hst : s = t
  · subst t
    by_cases hv : endVertex G e s = v
    · rw [Finset.sum_eq_single e]
      · simp [hv]
      · intro e' he' hne
        simp [hne]
      · simp
    · rw [Finset.sum_eq_single e]
      · simp [hv]
      · intro e' he' hne
        simp [hne]
      · simp
  · simp [hst]

private theorem vertexRows_count_vertexRow (G : Graph) (v w : Fin G.n) :
    (vertexRows G w).count (vertexRow G v) = if v = w then 1 else 0 := by
  classical
  by_cases hvw : v = w
  · subst w
    simp [vertexRows, endpointRows_count_vertexRow]
  · have hwv : w ≠ v := Ne.symm hvw
    simp [vertexRows, vertexRow_eq_iff, endpointRows_count_vertexRow, hvw, hwv]

private theorem vertexRows_count_incidenceRow (G : Graph) (v : Fin G.n)
    (e : Fin G.edges.length) (s : Fin 2) :
    (vertexRows G v).count (incidenceRow G e s) =
      if endVertex G e s = v then 2 else 0 := by
  classical
  fin_cases s <;>
    simp [vertexRows, endpointRows_count_incidenceRow, incidenceRow_ne_vertexRow,
      ne_comm, endVertex]

private theorem edgeRows_count_vertexRow (G : Graph) (v : Fin G.n)
    (e : Fin G.edges.length) :
    (edgeRows G e).count (vertexRow G v) =
      if endVertex G e 0 = v ∨ endVertex G e 1 = v then 2 else 0 := by
  classical
  let u := (G.edges.get e).1
  let w := (G.edges.get e).2
  have hlt : (G.edges.get e).1 < (G.edges.get e).2 := G.lt _ (List.get_mem _ _)
  have hne : u ≠ w := ne_of_lt hlt
  change ([incidenceRow G e 0, incidenceRow G e 1, vertexRow G u, vertexRow G u,
    vertexRow G w, vertexRow G w]).count (vertexRow G v) = if u = v ∨ w = v then 2 else 0
  simp only [List.count_cons, List.count_nil, beq_iff_eq, incidenceRow_ne_vertexRow,
    vertexRow_eq_iff]
  by_cases hu : u = v <;> by_cases hw : w = v
  · exact False.elim (hne (hu.trans hw.symm))
  · simp [hu, hw]
  · simp [hu, hw]
  · simp [hu, hw]

private theorem edgeRows_count_incidenceRow (G : Graph) (e f : Fin G.edges.length)
    (s : Fin 2) :
    (edgeRows G f).count (incidenceRow G e s) = if e = f then 1 else 0 := by
  classical
  fin_cases s
  · simp only [edgeRows, List.count_cons, List.count_nil, beq_iff_eq, incidenceRow_eq_iff,
      vertexRow_ne_incidenceRow]
    by_cases hef : e = f <;> simp [hef, eq_comm]
  · simp only [edgeRows, List.count_cons, List.count_nil, beq_iff_eq, incidenceRow_eq_iff,
      vertexRow_ne_incidenceRow]
    by_cases hef : e = f <;> simp [hef, eq_comm]

/-- Each vertex column has one vertex-row occurrence and two copies of each incident endpoint
row. -/
private theorem vertexRows_length (G : Graph) (v : Fin G.n) :
    (vertexRows G v).length = 1 +
      (∑ e : Fin G.edges.length, if endVertex G e 0 = v then 2 else 0) +
      (∑ e : Fin G.edges.length, if endVertex G e 1 = v then 2 else 0) := by
  simp [vertexRows, endpointRows_length] ; omega

private theorem edgeRows_length (G : Graph) (e : Fin G.edges.length) :
    (edgeRows G e).length = 6 := by
  simp [edgeRows]

private theorem endpoint_mass (G : Graph) (s : Fin 2) :
    (∑ v : Fin G.n, ∑ e : Fin G.edges.length,
      if endVertex G e s = v then 2 else 0) = 2 * G.edges.length := by
  classical
  rw [Finset.sum_comm]
  simp
  omega

/-- The port incidence system built from a finite vertex-cover instance has mass
`G.n + 10 * G.edges.length`. -/
theorem mass_ports (G : Graph) :
    Patch.mass (ports G) = G.n + 10 * G.edges.length := by
  classical
  unfold Patch.mass
  calc
    (∑ j : Fin (G.n + G.edges.length), ((ports G).rows j).length) =
        ∑ x : Fin G.n ⊕ Fin G.edges.length,
          ((ports G).rows (columnLabelEquiv G x)).length := by
      symm
      exact Fintype.sum_equiv (columnLabelEquiv G) _ _ (fun _ => rfl)
    _ = (∑ v : Fin G.n, (vertexRows G v).length) +
        ∑ e : Fin G.edges.length, (edgeRows G e).length := by
      simp [ports, columnLabelEquiv, Fintype.sum_sum_type]
    _ = G.n + 10 * G.edges.length := by
      simp only [vertexRows_length, edgeRows_length, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      rw [endpoint_mass G 0, endpoint_mass G 1]
      norm_cast
      omega

/-- A vertex row occurs once in its own vertex column and zero in every other vertex column. -/
theorem vertexRow_count_vertexCol (G : Graph) (v w : Fin G.n) :
    ((ports G).rows (vertexCol G w)).count (vertexRow G v) = if v = w then 1 else 0 := by
  simpa [ports, vertexCol, columnLabelEquiv] using vertexRows_count_vertexRow G v w

/-- A vertex row occurs twice in an edge column exactly when it names an endpoint of that edge. -/
theorem vertexRow_count_edgeCol (G : Graph) (v : Fin G.n) (e : Fin G.edges.length) :
    ((ports G).rows (edgeCol G e)).count (vertexRow G v) =
      if endVertex G e 0 = v ∨ endVertex G e 1 = v then 2 else 0 := by
  simpa [ports, edgeCol, columnLabelEquiv] using edgeRows_count_vertexRow G v e

/-- An incidence row occurs twice in the vertex column of its selected endpoint and zero in any
other vertex column. -/
theorem incidenceRow_count_vertexCol (G : Graph) (e : Fin G.edges.length) (s : Fin 2)
    (v : Fin G.n) :
    ((ports G).rows (vertexCol G v)).count (incidenceRow G e s) =
      if endVertex G e s = v then 2 else 0 := by
  simpa [ports, vertexCol, columnLabelEquiv] using vertexRows_count_incidenceRow G v e s

/-- An incidence row occurs once in its edge's column and zero in every different edge column. -/
theorem incidenceRow_count_edgeCol (G : Graph) (e f : Fin G.edges.length) (s : Fin 2) :
    ((ports G).rows (edgeCol G f)).count (incidenceRow G e s) = if e = f then 1 else 0 := by
  simpa [ports, edgeCol, columnLabelEquiv] using edgeRows_count_incidenceRow G e f s

private noncomputable def rowOccurrenceEquiv (G : Graph)
    (i : Fin (G.n + 2 * G.edges.length)) (h : Fin 3)
    (j : Fin (G.n + G.edges.length)) :
    {s : Patch.Occ (ports G) j // ((ports G).rows j).get s = i} ≃
      {t : Patch.PatchTri (ports G) j //
        Patch.incident (ports G) (.inl (i, h)) (.inl ⟨j, t⟩)} := by
  classical
  refine Equiv.ofBijective
    (fun s => ⟨Sum.inr (Sum.inr (s.1, true, true, h)), ?_⟩) ?_
  · exact (Patch.row_incident_iff (ports G) i h
      (.inl ⟨j, Sum.inr (Sum.inr (s.1, true, true, h))⟩)).2
        ⟨j, s.1, s.2, rfl⟩
  constructor
  · intro s t hst
    apply Subtype.ext
    have hval := congrArg Subtype.val hst
    exact congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj hval))
  · intro t
    obtain ⟨j', s, hs, hface⟩ :=
      (Patch.row_incident_iff (ports G) i h (.inl ⟨j, t.1⟩)).1 t.2
    have hSigma : (⟨j, t.1⟩ : Σ k : Fin (G.n + G.edges.length),
        Patch.PatchTri (ports G) k) =
        ⟨j', Sum.inr (Sum.inr (s, true, true, h))⟩ := by
      simpa only [Patch.portFace, Sum.inl.injEq] using hface
    have hj : j = j' := congrArg Sigma.fst hSigma
    subst j'
    refine ⟨⟨s, hs⟩, ?_⟩
    apply Subtype.ext
    have htag : t.1 = Sum.inr (Sum.inr (s, true, true, h)) := by
      simpa only [Sigma.mk.inj_iff, true_and, heq_eq_eq] using hSigma
    exact htag.symm

/-- For each row boundary side, the triangles in a fixed column incident to its row edge are
in bijection with the occurrences of that row in the column's port list. -/
theorem rowHits_card (G : Graph) (i : Fin (G.n + 2 * G.edges.length)) (h : Fin 3)
    (j : Fin (G.n + G.edges.length)) :
    Nat.card {t : Patch.PatchTri (ports G) j //
      Patch.incident (ports G) (.inl (i, h)) (.inl ⟨j, t⟩)} =
      ((ports G).rows j).count i := by
  classical
  calc
    Nat.card {t : Patch.PatchTri (ports G) j //
        Patch.incident (ports G) (.inl (i, h)) (.inl ⟨j, t⟩)} =
        Nat.card {s : Patch.Occ (ports G) j // ((ports G).rows j).get s = i} :=
      Nat.card_congr (rowOccurrenceEquiv G i h j).symm
    _ = Fintype.card {s : Fin ((ports G).rows j).length //
        ((ports G).rows j).get s = i} := Nat.card_eq_fintype_card
    _ = (Finset.univ.filter fun s : Fin ((ports G).rows j).length =>
        ((ports G).rows j).get s = i).card :=
      Fintype.card_subtype _
    _ = ((ports G).rows j).count i := by
      let v : List.Vector (Fin (G.n + 2 * G.edges.length)) ((ports G).rows j).length :=
        ⟨(ports G).rows j, rfl⟩
      have h := Fin.card_filter_univ_eq_vector_get_eq_count i v
      calc
        (Finset.univ.filter fun s : Fin ((ports G).rows j).length =>
            ((ports G).rows j).get s = i).card =
          (Finset.univ.filter fun s : Fin ((ports G).rows j).length => v.get s = i).card := by
            congr 1
        _ = ((ports G).rows j).count i := by
          change _ = v.toList.count i
          exact h.symm

end TDA.Persistence.Morse.Optimal
