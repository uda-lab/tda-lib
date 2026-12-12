-- Live axiom audit pins for Basic. Append new pins here; do not remove existing pins.
import TDA


-- Permanent smoke test of the audit path (TDA/Basic/AuditSmoke.lean). Never remove.
#print axioms TDA.placeholder_add_zero

#print axioms TDA.finitePositivePartMax_le_iff
#print axioms TDA.finitePositivePartMax_eq_zero_of_isEmpty
