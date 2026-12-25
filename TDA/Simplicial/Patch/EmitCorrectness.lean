import TDA.Simplicial.Patch.EmitDefinitions

set_option autoImplicit false

namespace TDA.Simplicial.Patch

open TDA.Simplicial

private theorem vertices_v (a : ℕ) : vertices (.v a) = {a} := by
  simp [vertices, Record.ids]

private theorem vertices_e (a b : ℕ) : vertices (.e a b) = {a, b} := by
  simp [vertices, Record.ids]

private theorem vertices_t (a b c : ℕ) : vertices (.t a b c) = {a, b, c} := by
  simp [vertices, Record.ids]

private theorem triangleRecord_vertices_local {a b c : ℕ} :
    vertices (triangleRecord a b c) = {a, b, c} := by
  dsimp [triangleRecord]
  split_ifs <;> ext x <;> simp [vertices, Record.ids] <;> tauto

private theorem edgeRecord_vertices_local (a b : ℕ) :
    vertices (edgeRecord a b) = {a, b} := by
  by_cases h : a ≤ b <;>
    simp [edgeRecord, vertices, Record.ids, h, Finset.pair_comm]

private theorem vertices_edgeRecord_fin {n : ℕ} (a b : Fin n) :
    vertices (edgeRecord a.val b.val) = ({a, b} : Finset (Fin n)).image Fin.val := by
  rw [edgeRecord_vertices_local]
  simp

private theorem vertices_triangleRecord_fin {n : ℕ} (a b c : Fin n) :
    vertices (triangleRecord a.val b.val c.val) =
      ({a, b, c} : Finset (Fin n)).image Fin.val := by
  rw [triangleRecord_vertices_local]
  simp

private theorem nextThree_fin (t : Fin 3) : nextThree t.val = (cycNext t).val := by
  fin_cases t <;> decide

private theorem cycNext_zero_fin : cycNext (0 : Fin 3) = 1 := by decide

private theorem cycNext_one_fin : cycNext (1 : Fin 3) = 2 := by decide

private theorem cycNext_two_fin : cycNext (2 : Fin 3) = 0 := by decide

private theorem rimNext_fin {k : ℕ} (g : Fin (k + 3)) :
    rimNext k g.val = (cycNext g).val := by
  unfold rimNext
  by_cases h : g.val = k + 2
  · have hg : g = Fin.last (k + 2) := Fin.ext h
    have hc : cycNext g = 0 := by
      apply Fin.ext
      unfold cycNext
      rw [hg]
      simp [coe_finRotate]
    simp [h, hc]
  · have hg : g ≠ Fin.last (k + 2) := by
      intro he
      apply h
      simpa using congrArg Fin.val he
    have hc : (cycNext g).val = g.val + 1 := by
      unfold cycNext
      rw [coe_finRotate_of_ne_last hg]
    simp [h, hc]

@[simp] private theorem code_gap {r c : ℕ} (P : Ports r c) (j : Fin c)
    (o : Occ P j) (t : Fin 3) :
    (gapRing P j o t).val =
      gapId (columnStart P j) o.val t.val := by
  fin_cases t
  · simp [gapRing, topPole, code_pole, gapId]
  · simp [gapRing, rimVertex, code_rim, gapId, Fin.val_castAdd]
  · have hne : Fin.castAdd 3 o ≠ Fin.last ((P.rows j).length + 2) := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_last] at hv
      omega
    have hnext : (cycNext (Fin.castAdd 3 o)).val = o.val + 1 := by
      unfold cycNext
      rw [coe_finRotate_of_ne_last hne]
      simp
    simp [gapRing, rimVertex, code_rim, gapId, hnext] <;> omega

private def tailPorts {r n : ℕ} (P : Ports r (n + 1)) : Ports r n :=
  ⟨fun i => P.rows (Fin.succ i)⟩

private def columnPrefix {r c : ℕ} (base : ℕ) (P : Ports r c) (j : Fin c) : ℕ :=
  base + ∑ h : Fin j.val,
    (4 * (P.rows (Fin.castLE j.isLt.le h)).length + 5)

private theorem columnPrefix_zero {r n : ℕ} (base : ℕ) (P : Ports r (n + 1)) :
    columnPrefix base P (0 : Fin (n + 1)) = base := by
  simp [columnPrefix]

private theorem tailPorts_cons {r : ℕ} (row : List (Fin r)) (rows : List (List (Fin r))) :
    tailPorts (⟨(row :: rows).get⟩ : Ports r (rows.length + 1)) =
      (⟨rows.get⟩ : Ports r rows.length) := by
  rfl

private theorem columnPrefix_succ {r n : ℕ} (base : ℕ) (P : Ports r (n + 1))
    (j : Fin n) :
    columnPrefix base P (Fin.succ j) =
      columnPrefix (base + 4 * (P.rows 0).length + 5) (tailPorts P) j := by
  have hz : Fin.castLE (Fin.succ j).isLt.le (0 : Fin (j.val + 1)) = 0 := by
    apply Fin.ext
    rfl
  have hs (i : Fin j.val) :
      Fin.castLE (Fin.succ j).isLt.le i.succ = Fin.succ (Fin.castLE j.isLt.le i) := by
    apply Fin.ext
    rfl
  simp [columnPrefix, Fin.sum_univ_succ, tailPorts, hz, hs, Nat.add_assoc]

private theorem emitColumns_column_mem {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) (j : Fin cols.length) {q : Record}
    (hq : q ∈ emitColumn
      (columnPrefix base (⟨cols.get⟩ : Ports r cols.length) j)
      (cols.get j).length (cols.get j) rfl) :
    q ∈ (emitColumns base cols).1 := by
  induction cols generalizing base with
  | nil => exact Fin.elim0 j
  | cons row cols ih =>
      cases j using Fin.cases with
      | zero =>
          rw [emitColumns_cons]
          apply List.mem_append.mpr
          left
          simpa [columnPrefix_zero] using hq
      | succ j =>
          rw [emitColumns_cons]
          apply List.mem_append.mpr
          right
          apply ih
          simpa [columnPrefix_succ, tailPorts_cons] using hq

private theorem emitColumnRun_column_mem (s : Sparse) (j : Fin s.cols.length)
    {q : Record} (hq : q ∈ emitColumn (columnStart s.ports j)
      (s.ports.rows j).length (s.ports.rows j) rfl) :
    q ∈ (emitColumnRun s).1 := by
  unfold emitColumnRun
  apply emitColumns_column_mem (base := 3 * s.r) (cols := s.cols) (j := j)
  simpa [Sparse.ports, columnPrefix, columnStart] using hq

private theorem emitColumn_pole_record_mem {r : ℕ} (base k : ℕ) (rows : List (Fin r))
    (hrows : rows.length = k) : Record.v base ∈ emitColumn base k rows hrows := by
  unfold emitColumn
  apply List.mem_append.mpr
  left
  simp [emitColumnShellVertices]

private theorem emitColumn_pole_id_mem {r : ℕ} (base k : ℕ) (rows : List (Fin r))
    (hrows : rows.length = k) (p : Fin 2) :
    Record.v (base + p.val) ∈ emitColumn base k rows hrows := by
  fin_cases p
  · simpa using emitColumn_pole_record_mem base k rows hrows
  · unfold emitColumn
    apply List.mem_append.mpr
    left
    simp [emitColumnShellVertices]

private theorem emitColumn_rim_record_mem {r : ℕ} (base k : ℕ) (rows : List (Fin r))
    (hrows : rows.length = k) (i : Fin (k + 3)) :
    Record.v (base + 2 + i.val) ∈ emitColumn base k rows hrows := by
  unfold emitColumn
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  unfold emitColumnShellVertices
  apply List.mem_append.mpr
  right
  apply List.mem_map.mpr
  exact ⟨i.val, List.mem_range.mpr i.isLt, by simp [rimId]⟩

private theorem emitColumnPort_collar_record_mem {r : ℕ} (base k s : ℕ) (row : Fin r)
    (t : Fin 3) :
    Record.v (base + k + 5 + 3 * s + t.val) ∈ emitColumnPort base k s row := by
  have hverts : Record.v (base + k + 5 + 3 * s + t.val) ∈
      (List.range 3).map (fun t => Record.v (collarId base k s t)) := by
    apply List.mem_map.mpr
    exact ⟨t.val, List.mem_range.mpr t.isLt, by simp [collarId]⟩
  unfold emitColumnPort
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  exact hverts

private theorem emitColumnPorts_collar_record_mem {r : ℕ} (base k s : ℕ)
    (rows : List (Fin r)) (o : Fin rows.length) (t : Fin 3) :
    Record.v (base + k + 5 + 3 * (s + o.val) + t.val) ∈
      emitColumnPorts base k s rows := by
  induction rows generalizing s with
  | nil => exact Fin.elim0 o
  | cons row rows ih =>
      cases o using Fin.cases with
      | zero =>
          rw [emitColumnPorts_cons]
          apply List.mem_append.mpr
          left
          simpa using emitColumnPort_collar_record_mem base k s row t
      | succ o =>
          rw [emitColumnPorts_cons]
          apply List.mem_append.mpr
          right
          have hi := ih (s + 1) o
          have hidx : s + o.succ.val = s + 1 + o.val := by
            simp only [Fin.val_succ]
            omega
          rw [hidx]
          simpa only [List.get_cons_succ'] using hi

private theorem emitColumn_collar_record_mem {r : ℕ} (base k : ℕ) (rows : List (Fin r))
    (hrows : rows.length = k) (o : Fin rows.length) (t : Fin 3) :
    Record.v (base + k + 5 + 3 * o.val + t.val) ∈ emitColumn base k rows hrows := by
  unfold emitColumn
  apply List.mem_append.mpr
  right
  simpa only [Nat.zero_add] using emitColumnPorts_collar_record_mem base k 0 rows o t

private theorem emitColumnShell_rim_edge_mem (base k : ℕ) (g : Fin (k + 3)) :
    edgeRecord (rimId base g.val) (rimId base (cycNext g).val) ∈
      emitColumnShellEdges base k := by
  unfold emitColumnShellEdges
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  apply List.mem_map.mpr
  exact ⟨g.val, List.mem_range.mpr g.isLt, by simp [rimId, rimNext_fin]⟩

private theorem emitColumnShell_top_edge_mem (base k : ℕ) (g : Fin (k + 3)) :
    edgeRecord base (rimId base g.val) ∈ emitColumnShellEdges base k := by
  unfold emitColumnShellEdges
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  apply List.mem_map.mpr
  exact ⟨g.val, List.mem_range.mpr g.isLt, rfl⟩

private theorem emitColumnShell_bottom_edge_mem (base k : ℕ) (g : Fin (k + 3)) :
    edgeRecord (base + 1) (rimId base g.val) ∈ emitColumnShellEdges base k := by
  unfold emitColumnShellEdges
  apply List.mem_append.mpr
  right
  apply List.mem_map.mpr
  exact ⟨g.val, List.mem_range.mpr g.isLt, rfl⟩

private theorem emitColumnShell_bottom_triangle_mem (base k : ℕ) (g : Fin (k + 3)) :
    triangleRecord (base + 1) (rimId base g.val) (rimId base (cycNext g).val) ∈
      emitColumnShellTriangles base k := by
  unfold emitColumnShellTriangles
  apply List.mem_append.mpr
  left
  apply List.mem_map.mpr
  exact ⟨g.val, List.mem_range.mpr g.isLt, by simp [rimId, rimNext_fin]⟩

private theorem emitColumnShell_top_triangle_mem (base k : ℕ) (t : Fin 3) :
    triangleRecord base (rimId base (Fin.natAdd k t).val)
      (rimId base (cycNext (Fin.natAdd k t)).val) ∈ emitColumnShellTriangles base k := by
  unfold emitColumnShellTriangles
  apply List.mem_append.mpr
  right
  apply List.mem_map.mpr
  refine ⟨t.val, List.mem_range.mpr t.isLt, ?_⟩
  have hnext := rimNext_fin (Fin.natAdd k t)
  simpa [Fin.val_natAdd] using
    congrArg (fun i => triangleRecord base
      (rimId base (Fin.natAdd k t).val) (rimId base i)) hnext

private theorem emitColumnPort_edge_record_mem {r : ℕ} (base k s : ℕ) (row : Fin r)
    (q : Fin 5) (t : Fin 3) :
    portEdgeRecord base k s row q.val t.val ∈ emitColumnPort base k s row := by
  unfold emitColumnPort
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨q.val, List.mem_range.mpr q.isLt, ?_⟩
  apply List.mem_map.mpr
  exact ⟨t.val, List.mem_range.mpr t.isLt, rfl⟩

private theorem emitColumnPorts_edge_record_mem {r : ℕ} (base k s : ℕ)
    (rows : List (Fin r)) (o : Fin rows.length) (q : Fin 5) (t : Fin 3) :
    portEdgeRecord base k (s + o.val) (rows.get o) q.val t.val ∈
      emitColumnPorts base k s rows := by
  induction rows generalizing s with
  | nil => exact Fin.elim0 o
  | cons row rows ih =>
      cases o using Fin.cases with
      | zero =>
          rw [emitColumnPorts_cons]
          apply List.mem_append.mpr
          left
          simpa using emitColumnPort_edge_record_mem base k s row q t
      | succ o =>
          rw [emitColumnPorts_cons]
          apply List.mem_append.mpr
          right
          have hidx : s + o.succ.val = s + 1 + o.val := by
            simp only [Fin.val_succ]
            omega
          rw [hidx]
          simpa only [List.get_cons_succ'] using ih (s + 1) o

private theorem portEdgeRecord_vertices {r c : ℕ} (P : Ports r c) (j : Fin c)
    (o : Occ P j) (q : Fin 5) (t : Fin 3) :
    vertices (portEdgeRecord (columnStart P j) (P.rows j).length o.val
      ((P.rows j).get o) q.val t.val) =
        (edge P (Sum.inr (Sum.inl ⟨j, Sum.inr (o, q, t)⟩))).image Fin.val := by
  fin_cases q <;>
    simp [portEdgeRecord, edge, edgeRecord_vertices_local, collarRing, rowRing,
      code_collar, code_gap, code_row, gapId, nextThree_fin] <;>
    (try unfold collarId) <;> (try unfold rowId) <;> rfl

private theorem stripTriangleRecord_vertices {r c : ℕ} (P : Ports r c) (j : Fin c)
    (o : Occ P j) (stage shape : Fin 2) (t : Fin 3) :
    vertices (stripTriangleRecord (columnStart P j) (P.rows j).length o.val
      ((P.rows j).get o) stage.val shape.val t.val) =
        (tri P (Sum.inl ⟨j, Sum.inr (Sum.inr (o,
          decide (stage.val = 1), decide (shape.val = 1), t))⟩)).image Fin.val := by
  fin_cases stage <;> fin_cases shape <;>
    fin_cases t <;>
    simp_all [stripTriangleRecord, tri, stripTri, outer, inner,
      triangleRecord_vertices_local, code_gap, code_collar, code_row, nextThree,
      cycNext_zero_fin, cycNext_one_fin, cycNext_two_fin, collarRing, rowRing,
      gapId, collarId, rowId]

private theorem emitColumnPort_triangle_record_mem {r : ℕ} (base k s : ℕ) (row : Fin r)
    (stage shape : Fin 2) (t : Fin 3) :
    stripTriangleRecord base k s row stage.val shape.val t.val ∈
      emitColumnPort base k s row := by
  unfold emitColumnPort
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨stage.val, ?_, ?_⟩
  · fin_cases stage <;> simp
  apply List.mem_flatMap.mpr
  refine ⟨shape.val, ?_, ?_⟩
  · fin_cases shape <;> simp
  apply List.mem_map.mpr
  refine ⟨t.val, ?_, rfl⟩
  fin_cases t <;> simp

private theorem emitColumnPorts_triangle_record_mem {r : ℕ} (base k s : ℕ)
    (rows : List (Fin r)) (o : Fin rows.length) (stage shape : Fin 2) (t : Fin 3) :
    stripTriangleRecord base k (s + o.val) (rows.get o) stage.val shape.val t.val ∈
      emitColumnPorts base k s rows := by
  induction rows generalizing s with
  | nil => exact Fin.elim0 o
  | cons row rows ih =>
      cases o using Fin.cases with
      | zero =>
          rw [emitColumnPorts_cons]
          apply List.mem_append.mpr
          left
          simpa using emitColumnPort_triangle_record_mem base k s row stage shape t
      | succ o =>
          rw [emitColumnPorts_cons]
          apply List.mem_append.mpr
          right
          have hidx : s + o.succ.val = s + 1 + o.val := by
            simp only [Fin.val_succ]
            omega
          rw [hidx]
          simpa only [List.get_cons_succ'] using ih (s + 1) o

private theorem emitColumns_end_base {r : ℕ} (base : ℕ)
    (cols : List (List (Fin r))) :
    (emitColumns base cols).2 = base + 4 * (cols.map List.length).sum + 5 * cols.length := by
  induction cols generalizing base with
  | nil => simp [emitColumns]
  | cons rows cols ih =>
      rw [emitColumns_cons]
      simp only [Prod.snd, List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]
      omega

private theorem sparse_mass_eq (s : Sparse) :
    mass s.ports = (s.cols.map List.length).sum := by
  cases s with
  | mk r cols => simp [mass, Sparse.ports]

private theorem emitColumnRun_padBase (s : Sparse) :
    (emitColumnRun s).2 = size s.ports - 3 := by
  unfold emitColumnRun
  rw [emitColumns_end_base]
  have hm := sparse_mass_eq s
  simp only [size]
  rw [← hm]
  omega

private theorem emitPad_vertex_record_mem (base : ℕ) (t : Fin 3) :
    Record.v (base + t.val) ∈ emitPad base := by
  fin_cases t <;> simp [emitPad]

private theorem emitPad_edge_record_mem (base : ℕ) (t : Fin 3) :
    edgeRecord (base + t.val) (base + (cycNext t).val) ∈ emitPad base := by
  fin_cases t <;>
    simp [emitPad, edgeRecord, cycNext_zero_fin, cycNext_one_fin, cycNext_two_fin]

private theorem emitPad_triangle_record_mem (base : ℕ) :
    triangleRecord base (base + 1) (base + 2) ∈ emitPad base := by
  simp [emitPad]

private theorem columnRun_mem_emit (s : Sparse) {q : Record}
    (hq : q ∈ (emitColumnRun s).1) : q ∈ emit s := by
  rw [emit_eq]
  simp only [List.mem_append]
  exact Or.inl (Or.inr hq)

private theorem row_vertex_record_exists (s : Sparse) (i : Fin s.r) (t : Fin 3) :
    ∃ q ∈ emit s, vertices q = {(code s.ports (Sum.inl (i, t))).val} := by
  let q : Record := .v (3 * i.val + t.val)
  have hrows : q ∈ emitRows s.r := by
    unfold emitRows
    refine List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
    fin_cases t <;> simp [q, emitRowBlock, rowId]
  have hem : q ∈ emit s := by
    rw [emit_eq]
    simp only [List.mem_append]
    exact Or.inl (Or.inl hrows)
  refine ⟨q, hem, ?_⟩
  simp [q, vertices_v, code_row]

private theorem column_record_mem (s : Sparse) (j : Fin s.cols.length) {q : Record}
    (hq : q ∈ emitColumn (columnStart s.ports j) (s.ports.rows j).length
      (s.ports.rows j) rfl) :
    q ∈ emit s :=
  columnRun_mem_emit s (emitColumnRun_column_mem s j hq)

private theorem vertex_record_exists (s : Sparse) (v : Fin (size s.ports)) :
    ∃ q ∈ emit s, vertices q = {v.val} := by
  rcases (code s.ports).surjective v with ⟨x, rfl⟩
  cases x with
  | inl row =>
      rcases row with ⟨i, t⟩
      exact row_vertex_record_exists s i t
  | inr rest =>
      cases rest with
      | inl col =>
          rcases col with ⟨j, data⟩
          cases data with
          | inl p =>
              let q : Record := .v (columnStart s.ports j + p.val)
              have hqcol : q ∈ emitColumn (columnStart s.ports j)
                  (s.ports.rows j).length (s.ports.rows j) rfl := by
                unfold emitColumn
                apply List.mem_append.mpr
                left
                unfold emitColumnShellVertices
                fin_cases p <;> simp [q]
              refine ⟨q, column_record_mem s j hqcol, ?_⟩
              simp [q, vertices_v, code_pole]
          | inr rimOrCollar =>
              cases rimOrCollar with
              | inl rim =>
                  let q : Record := .v (columnStart s.ports j + 2 + rim.val)
                  have hqcol : q ∈ emitColumn (columnStart s.ports j)
                      (s.ports.rows j).length (s.ports.rows j) rfl := by
                    unfold emitColumn
                    apply List.mem_append.mpr
                    left
                    apply List.mem_append.mpr
                    left
                    apply List.mem_append.mpr
                    left
                    unfold emitColumnShellVertices
                    apply List.mem_append.mpr
                    right
                    apply List.mem_map.mpr
                    exact ⟨rim.val, List.mem_range.mpr rim.isLt, by simp [q, rimId]⟩
                  refine ⟨q, column_record_mem s j hqcol, ?_⟩
                  simp [q, vertices_v, code_rim]
              | inr collar =>
                  rcases collar with ⟨o, t⟩
                  let q : Record := .v
                    (columnStart s.ports j + (s.ports.rows j).length + 5 + 3 * o.val + t.val)
                  have hqcol : q ∈ emitColumn (columnStart s.ports j)
                      (s.ports.rows j).length (s.ports.rows j) rfl :=
                    emitColumn_collar_record_mem _ _ _ rfl o t
                  refine ⟨q, column_record_mem s j hqcol, ?_⟩
                  simp [q, vertices_v, code_collar]
      | inr pad =>
          let base := (emitColumnRun s).2
          let q : Record := .v (base + pad.val)
          have hq : q ∈ emit s := by
            rw [emit_eq]
            apply List.mem_append.mpr
            right
            exact emitPad_vertex_record_mem base pad
          refine ⟨q, hq, ?_⟩
          simp [q, base, vertices_v, code_pad, emitColumnRun_padBase]

private theorem row_edge_record_exists (s : Sparse) (i : Fin s.r) (t : Fin 3) :
    ∃ q ∈ emit s,
      vertices q = (edge s.ports (Sum.inl (i, t))).image Fin.val := by
  let q : Record := edgeRecord (rowId i.val t.val) (rowId i.val (nextThree t.val))
  have hqRows : q ∈ emitRows s.r := by
    unfold emitRows
    apply List.mem_flatMap.mpr
    refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
    fin_cases t <;> simp [q, emitRowBlock, rowId, nextThree]
  have hq : q ∈ emit s := by
    rw [emit_eq]
    apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    left
    exact hqRows
  refine ⟨q, hq, ?_⟩
  rw [edgeRecord_vertices_local]
  simp [q, edge, rowEdge, rowRing, code_row, nextThree_fin, rowId]

private theorem edge_record_exists (s : Sparse) (e : Edge s.ports) :
    ∃ q ∈ emit s, vertices q = (edge s.ports e).image Fin.val := by
  cases e with
  | inl row =>
      rcases row with ⟨i, t⟩
      exact row_edge_record_exists s i t
  | inr rest =>
      cases rest with
      | inl col =>
          rcases col with ⟨j, localEdge⟩
          cases localEdge with
          | inl shell =>
              rcases shell with ⟨f, g⟩
              fin_cases f
              · let base := columnStart s.ports j
                let k := (s.ports.rows j).length
                let q : Record := edgeRecord (base + 2 + g.val)
                  (base + 2 + (cycNext g).val)
                have hqcol : q ∈ emitColumn base k (s.ports.rows j) rfl := by
                  unfold emitColumn
                  apply List.mem_append.mpr
                  left
                  apply List.mem_append.mpr
                  left
                  apply List.mem_append.mpr
                  right
                  exact emitColumnShell_rim_edge_mem base k g
                refine ⟨q, column_record_mem s j hqcol, ?_⟩
                rw [edgeRecord_vertices_local]
                simp [q, base, edge, rimVertex, code_rim]
              · let base := columnStart s.ports j
                let k := (s.ports.rows j).length
                let q : Record := edgeRecord base (base + 2 + g.val)
                have hqcol : q ∈ emitColumn base k (s.ports.rows j) rfl := by
                  unfold emitColumn
                  apply List.mem_append.mpr
                  left
                  apply List.mem_append.mpr
                  left
                  apply List.mem_append.mpr
                  right
                  exact emitColumnShell_top_edge_mem base k g
                refine ⟨q, column_record_mem s j hqcol, ?_⟩
                rw [edgeRecord_vertices_local]
                simp [q, base, edge, topPole, rimVertex, code_pole, code_rim]
              · let base := columnStart s.ports j
                let k := (s.ports.rows j).length
                let q : Record := edgeRecord (base + 1) (base + 2 + g.val)
                have hqcol : q ∈ emitColumn base k (s.ports.rows j) rfl := by
                  unfold emitColumn
                  apply List.mem_append.mpr
                  left
                  apply List.mem_append.mpr
                  left
                  apply List.mem_append.mpr
                  right
                  exact emitColumnShell_bottom_edge_mem base k g
                refine ⟨q, column_record_mem s j hqcol, ?_⟩
                rw [edgeRecord_vertices_local]
                simp [q, base, edge, bottomPole, rimVertex, code_pole, code_rim]
          | inr port =>
              rcases port with ⟨o, q, t⟩
              let base := columnStart s.ports j
              let k := (s.ports.rows j).length
              let rows := s.ports.rows j
              let qRec : Record := portEdgeRecord base k o.val (rows.get o) q.val t.val
              have hqcol : qRec ∈ emitColumn base k rows rfl := by
                unfold emitColumn
                apply List.mem_append.mpr
                right
                simpa [qRec] using emitColumnPorts_edge_record_mem base k 0 rows o q t
              refine ⟨qRec, column_record_mem s j hqcol, ?_⟩
              simpa [qRec, base, k, rows] using portEdgeRecord_vertices s.ports j o q t
      | inr t =>
          let base := size s.ports - 3
          let q : Record := edgeRecord (base + t.val) (base + (cycNext t).val)
          have hq : q ∈ emit s := by
            rw [emit_eq]
            rw [emitColumnRun_padBase s]
            apply List.mem_append.mpr
            right
            exact emitPad_edge_record_mem base t
          refine ⟨q, hq, ?_⟩
          rw [edgeRecord_vertices_local]
          simp [q, edge, padVertex, code_pad, base, nextThree_fin]

private theorem triangle_record_exists (s : Sparse) (z : Tri s.ports) :
    ∃ q ∈ emit s, vertices q = (tri s.ports z).image Fin.val := by
  cases z with
  | inl col =>
      rcases col with ⟨j, patch⟩
      cases patch with
      | inl g =>
          let base := columnStart s.ports j
          let k := (s.ports.rows j).length
          let q : Record := triangleRecord (base + 1) (base + 2 + g.val)
            (base + 2 + (cycNext g).val)
          have hqcol : q ∈ emitColumn base k (s.ports.rows j) rfl := by
            unfold emitColumn
            apply List.mem_append.mpr
            left
            apply List.mem_append.mpr
            right
            exact emitColumnShell_bottom_triangle_mem base k g
          refine ⟨q, column_record_mem s j hqcol, ?_⟩
          rw [triangleRecord_vertices_local]
          simp [q, base, tri, bottomPole, rimVertex, code_pole, code_rim]
      | inr rest =>
          cases rest with
          | inl t =>
              let base := columnStart s.ports j
              let k := (s.ports.rows j).length
              let g := Fin.natAdd k t
              let q : Record := triangleRecord base (base + 2 + g.val)
                (base + 2 + (cycNext g).val)
              have hqcol : q ∈ emitColumn base k (s.ports.rows j) rfl := by
                unfold emitColumn
                apply List.mem_append.mpr
                left
                apply List.mem_append.mpr
                right
                exact emitColumnShell_top_triangle_mem base k t
              refine ⟨q, column_record_mem s j hqcol, ?_⟩
              rw [triangleRecord_vertices_local]
              simp [q, base, k, g, tri, topPole, rimVertex, code_pole, code_rim]
          | inr port =>
              rcases port with ⟨o, stageBool, shapeBool, t⟩
              let base := columnStart s.ports j
              let k := (s.ports.rows j).length
              let rows := s.ports.rows j
              let stage : Fin 2 := if stageBool then 1 else 0
              let shape : Fin 2 := if shapeBool then 1 else 0
              let q : Record := stripTriangleRecord base k o.val (rows.get o)
                stage.val shape.val t.val
              have hstage : decide (stage.val = 1) = stageBool := by
                cases stageBool <;> simp [stage]
              have hshape : decide (shape.val = 1) = shapeBool := by
                cases shapeBool <;> simp [shape]
              have hqcol : q ∈ emitColumn base k rows rfl := by
                unfold emitColumn
                apply List.mem_append.mpr
                right
                simpa [q, stage, shape] using
                  emitColumnPorts_triangle_record_mem base k 0 rows o stage shape t
              refine ⟨q, column_record_mem s j hqcol, ?_⟩
              simpa [q, base, k, rows, stage, shape, hstage, hshape] using
                stripTriangleRecord_vertices s.ports j o stage shape t
  | inr unit =>
      cases unit
      let base := size s.ports - 3
      let q : Record := triangleRecord base (base + 1) (base + 2)
      have hq : q ∈ emit s := by
        rw [emit_eq]
        rw [emitColumnRun_padBase s]
        apply List.mem_append.mpr
        right
        exact emitPad_triangle_record_mem base
      refine ⟨q, hq, ?_⟩
      rw [triangleRecord_vertices_local]
      simp [q, base, tri, padVertex, code_pad]

private theorem face_image_card (s : Sparse) :
    ((complex s.ports).faces.image (fun f => f.image Fin.val)).card =
      (complex s.ports).faces.card := by
  classical
  apply Finset.card_image_of_injOn
  intro f hf g hg hfg
  exact Finset.image_injective Fin.val_injective hfg

private theorem complex_faces_subset_decoded (s : Sparse) :
    (complex s.ports).faces.image (fun f => f.image Fin.val) ⊆
      (decoded s).toFinset := by
  classical
  intro f hf
  rcases Finset.mem_image.mp hf with ⟨face, hface, rfl⟩
  have hfK : face ∈ K s.ports := by
    change face ∈ (complex s.ports).toPre
    rw [FiniteComplex.mem_toPre]
    exact hface
  have hpos : 0 < face.card := (complex s.ports).nonempty face hface |>.card_pos
  have hle : face.card ≤ 3 := card_le_three_of_mem s.ports hfK
  have hcard : face.card = 1 ∨ face.card = 2 ∨ face.card = 3 := by omega
  rcases hcard with hone | htwo | hthree
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
    rcases vertex_record_exists s v with ⟨q, hq, hqv⟩
    apply List.mem_toFinset.mpr
    unfold decoded
    apply List.mem_map.mpr
    exact ⟨q, hq, by simpa [hqv]⟩
  · let edgeFace : Face (K s.ports) 1 := ⟨face, hfK, by omega⟩
    let e : Edge s.ports := (edgeEquiv s.ports).symm edgeFace
    have he : edge s.ports e = face := by
      have hval := congrArg Subtype.val ((edgeEquiv s.ports).apply_symm_apply edgeFace)
      rw [edgeEquiv_val] at hval
      simpa [edgeFace, e] using hval
    rcases edge_record_exists s e with ⟨q, hq, hqv⟩
    apply List.mem_toFinset.mpr
    unfold decoded
    apply List.mem_map.mpr
    exact ⟨q, hq, by simpa [he] using hqv⟩
  · obtain ⟨z, hfaceEq⟩ := (mem_iff_of_card_eq_three s.ports hthree).1 hfK
    rcases triangle_record_exists s z with ⟨q, hq, hqv⟩
    apply List.mem_toFinset.mpr
    unfold decoded
    apply List.mem_map.mpr
    exact ⟨q, hq, by simpa [hfaceEq] using hqv⟩

/-- Decoding the emitted stream gives exactly the vertex, edge, and triangle faces of `complex`. -/
theorem decoded_faces (s : Sparse) :
    (decoded s).toFinset =
      (complex s.ports).faces.image (fun f => f.image Fin.val) := by
  classical
  let faceSet := (complex s.ports).faces.image (fun f => f.image Fin.val)
  let decodedSet := (decoded s).toFinset
  have hsubset : faceSet ⊆ decodedSet := by
    simpa [faceSet, decodedSet] using complex_faces_subset_decoded s
  have hfaceCard : faceSet.card = (complex s.ports).faces.card := by
    simpa [faceSet] using face_image_card s
  have hdecodedCard : decodedSet.card ≤ faceSet.card := by
    calc
      decodedSet.card ≤ (decoded s).length := List.toFinset_card_le (decoded s)
      _ = (emit s).length := by simp [decoded]
      _ = (complex s.ports).faces.card := by rw [emit_length, faces_card]
      _ = faceSet.card := hfaceCard.symm
  exact (Finset.eq_of_subset_of_card_le hsubset hdecodedCard).symm

/-- No two emitted records decode to the same finite simplex. -/
theorem decoded_nodup (s : Sparse) : (decoded s).Nodup := by
  classical
  have hcard : (decoded s).toFinset.card = (decoded s).length := by
    rw [decoded_faces s]
    calc
      ((complex s.ports).faces.image (fun f => f.image Fin.val)).card =
          (complex s.ports).faces.card := face_image_card s
      _ = (emit s).length := by rw [faces_card, emit_length]
      _ = (decoded s).length := by simp [decoded]
  have hdedup : (decoded s).dedup.length = (decoded s).length := by
    calc
      (decoded s).dedup.length = ((decoded s).dedup.toFinset).card :=
        (List.toFinset_card_of_nodup (List.nodup_dedup (decoded s))).symm
      _ = (decoded s).toFinset.card := by
        congr 1
        ext x
        simp
      _ = (decoded s).length := hcard
  exact (List.nodup_iff_length_dedup_eq).2 hdedup

end TDA.Simplicial.Patch
