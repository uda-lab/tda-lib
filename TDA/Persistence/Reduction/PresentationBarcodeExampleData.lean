import TDA.Persistence.Reduction.PresentationBarcode
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace TDA.Persistence.Reduction.PresentationBarcode.Examples

def tiedMatrix : Matrix (Fin 1) (Fin 1) (ZMod 2) := !![1]
def duplicatedRows : Matrix (Fin 2) (Fin 1) (ZMod 2) := !![1; 1]
def duplicatedColumns : Matrix (Fin 1) (Fin 2) (ZMod 2) := !![1, 1]
def zeroRectangular : Matrix (Fin 2) (Fin 3) (ZMod 2) := 0
def noGenerators : Matrix (Fin 1) (Fin 0) (ZMod 2) := 0
def noRelations : Matrix (Fin 0) (Fin 2) (ZMod 2) := 0
def oneRelation : Matrix (Fin 1) (Fin 1) (ZMod 2) := !![1]

def oneBirth : Fin 1 → ℚ := fun _ => 0
def tiedRelation : Fin 1 → ℚ := fun _ => 0
def twoDeaths : Fin 2 → ℚ := fun i => if i.val = 0 then 1 else 2
def oneDeath : Fin 1 → ℚ := fun _ => 1
def twoBirths : Fin 2 → ℚ := fun _ => 0
def threeBirths : Fin 3 → ℚ := fun i => i.val
def twoRelations : Fin 2 → ℚ := fun i => i.val + 3
def twoNonintegerBirths : Fin 2 → ℚ :=
  fun i => if i.val = 0 then 1 / 3 else 5 / 4
def oneThirdBirth : Fin 1 → ℚ := fun _ => 1 / 3
def fiveQuarterDeath : Fin 1 → ℚ := fun _ => 5 / 4

end TDA.Persistence.Reduction.PresentationBarcode.Examples
