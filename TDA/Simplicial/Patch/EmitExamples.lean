import TDA.Simplicial.Patch.Emit
import TDA.Simplicial.Patch.EmitDefinitions

set_option autoImplicit false
set_option maxRecDepth 4096

namespace TDA.Simplicial.Patch.EmitExamples

open TDA.Simplicial.Patch

private def noPorts : Sparse := ⟨0, []⟩

private def emptyColumn : Sparse := ⟨0, [[]]⟩

private def repeatedColumns : Sparse := ⟨2, [[0, 0], [0, 0]]⟩

example : emit noPorts =
    [ .v 0, .v 1, .v 2, .e 0 1, .e 0 2, .e 1 2, .t 0 1 2 ] := by
  decide

example : (decoded noPorts).Nodup := decoded_nodup noPorts

example : (decoded noPorts).toFinset =
    (complex noPorts.ports).faces.image (fun f => f.image Fin.val) :=
  decoded_faces noPorts

example : (emit emptyColumn).length = 27 := by
  simpa [Sparse.ports, mass, emptyColumn] using emit_length emptyColumn

example : (decoded emptyColumn).Nodup := decoded_nodup emptyColumn

example : (decoded emptyColumn).toFinset =
    (complex emptyColumn.ports).faces.image (fun f => f.image Fin.val) :=
  decoded_faces emptyColumn

example : (emit repeatedColumns).length = 199 := by
  have hm : mass repeatedColumns.ports = 4 := by decide
  have hc : repeatedColumns.cols.length = 2 := rfl
  have hr : repeatedColumns.r = 2 := rfl
  rw [emit_length, hm, hc, hr]

example : (decoded repeatedColumns).Nodup := decoded_nodup repeatedColumns

example : (decoded repeatedColumns).toFinset =
    (complex repeatedColumns.ports).faces.image (fun f => f.image Fin.val) :=
  decoded_faces repeatedColumns

example : Record.t 6 8 14 ∈ emit repeatedColumns := by
  decide

example : Record.t 6 8 12 ∈ emit repeatedColumns := by
  decide

example : Record.t 6 8 9 ∉ emit repeatedColumns := by
  decide

example : (emit repeatedColumns).count (Record.e 3 4) = 1 := by
  decide

example : (emit repeatedColumns).count (Record.e 3 5) = 1 := by
  decide

example : (emit repeatedColumns).count (Record.e 4 5) = 1 := by
  decide

example : (emitColumn 0 1 ([0] : List (Fin 2)) rfl).length = 55 := by
  decide

example : (emit repeatedColumns).take 6 =
    [ .v 0, .v 1, .v 2, .e 0 1, .e 1 2, .e 0 2 ] := by
  decide

example : ((emit repeatedColumns).drop 12).take 2 = [.v 6, .v 7] := by
  decide

example : (emit repeatedColumns).drop 192 =
    [ .v 32, .v 33, .v 34, .e 32 33, .e 32 34, .e 33 34, .t 32 33 34 ] := by
  decide

example (q : Record) (hq : q ∈ emit repeatedColumns) :
    q.ids.Pairwise (· < ·) ∧ ∀ i ∈ q.ids, i < size repeatedColumns.ports := by
  exact emit_ids repeatedColumns hq

end TDA.Simplicial.Patch.EmitExamples
