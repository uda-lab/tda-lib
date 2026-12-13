import TDA.Sheaf.RationalPLNerve
import TDA.Persistence.Reduction.FiniteInputHomologyMapCorrectness

/-! Executable restrictions in the duals of the computed grade-zero homology bases. -/

set_option autoImplicit false

namespace TDA.Sheaf.RationalPLNerve

open RationalPLStars
open RationalPointProjection (Pt)
open TDA.Persistence.Reduction.FiniteInput TDA.Simplicial

/-- The coefficient field of the finite homology engine. -/
abbrev F := ZMod 2

/-- The active basis indices in degree `d` at grade zero. -/
abbrev B (xs : Input) (d : ℕ) := BasisIndex xs d 0

/-- Transpose the admitted homology rows into a restriction from the larger window to the smaller.
The active basis indices give both dimensions, including when the homology row list is empty. -/
def res (xs ys : Input) (d : ℕ) : Option (Matrix (B xs d) (B ys d) F) :=
  (runHomologyMap xs ys d 0 0 id).map fun rows => Matrix.of fun i j =>
    ((rows[j.val]?).bind fun row => row[i.val]?).getD 0

/-- An admitted inclusion returns exactly the transpose of its induced homology matrix. -/
theorem res_ok (xs ys : Input) (d : ℕ) (h : VertexMapInput xs ys 0 0 id) :
    res xs ys d = some (Matrix.transpose (homologyMapMatrix xs ys d 0 0 id)) := by
  have hr := (runHomologyMap_eq_some_iff xs ys d 0 0 id _).2 ⟨h, rfl⟩
  rw [res, hr, Option.map_some]
  congr 1
  ext i j
  change (((homologyMapRows xs ys d 0 0 id)[j.val]?).bind
    (fun row => row[i.val]?)).getD 0 = homologyMapMatrix xs ys d 0 0 id j i
  rw [runHomologyMap_get xs ys d 0 0 id _ hr j i]
  rfl

/-- Each restriction entry is present in the successful run at the swapped pair of indices. -/
theorem res_entry (xs ys : Input) (d : ℕ)
    {rows : List (List F)} (hr : runHomologyMap xs ys d 0 0 id = some rows)
    {M : Matrix (B xs d) (B ys d) F} (hm : res xs ys d = some M)
    (i : B xs d) (j : B ys d) :
    (rows[j.val]?).bind (fun row => row[i.val]?) = some (M i j) := by
  have h := (runHomologyMap_eq_some_iff xs ys d 0 0 id rows).1 hr |>.1
  have he := Option.some.inj (hm.symm.trans (res_ok xs ys d h))
  rw [he]
  exact runHomologyMap_get xs ys d 0 0 id rows hr j i

/-- On dual basis coordinates, the restriction acts by precomposition with the induced
grade-zero homology map. -/
theorem res_correct (xs ys : Input) (d : ℕ)
    (hx : Valid xs) (hy : Valid ys) (h : VertexMapCondition xs ys 0 0 id)
    {M : Matrix (B xs d) (B ys d) F} (hm : res xs ys d = some M)
    (ℓ : Module.Dual F (simplicialHomology ((gradeFilter ys hy).sublevel 0) F d)) :
    M.mulVec (fun j => ℓ (basisClass ys hy d 0 j)) = fun i =>
      ℓ ((simplicialHomologyMap F (validatedVertexMap xs ys hx hy 0 0 id h) d).hom
        (basisClass xs hx d 0 i)) := by
  have hv : VertexMapInput xs ys 0 0 id := ⟨hx, hy, h⟩
  have hr := (runHomologyMap_eq_some_iff xs ys d 0 0 id _).2 ⟨hv, rfl⟩
  obtain ⟨_, _, _, _, hmap⟩ := runHomologyMap_correct xs ys d 0 0 id _ hr
  have he := Option.some.inj (hm.symm.trans (res_ok xs ys d hv))
  funext i
  let x := (simplicialHomologyMap F (validatedVertexMap xs ys hx hy 0 0 id h) d).hom
    (basisClass xs hx d 0 i)
  have hc : sublevelCoordinates ys hy d 0 x = (homologyMapMatrix xs ys d 0 0 id).col i := by
    simpa only [sublevelCoordinates_basisClass, Matrix.mulVec_single_one] using
      hmap (basisClass xs hx d 0 i)
  have hex := congrArg ℓ (sublevelClass_expansion ys hy d 0 x)
  rw [hc, map_sum] at hex
  simpa only [he, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply,
    map_smul, smul_eq_mul] using hex

variable {n : ℕ} (X : PL n) (v : Pt) (a : ℝ)

/-- The finite homology run succeeds for every pair of nested rational windows at positive scale. -/
theorem nested_run (ha : 0 < a) {W U : Win} (i : Ω a W ≤ Ω a U) (d : ℕ) :
    runHomologyMap (encode X v W) (encode X v U) d 0 0 id =
      some (homologyMapRows (encode X v W) (encode X v U) d 0 0 id) :=
  (runHomologyMap_eq_some_iff _ _ d 0 0 id _).2 ⟨nested_vertexMapInput X v a ha i, rfl⟩

/-- The restriction of nested encoded nerves is the transpose of their homology matrix. -/
theorem nested_res (ha : 0 < a) {W U : Win} (i : Ω a W ≤ Ω a U) (d : ℕ) :
    res (encode X v W) (encode X v U) d =
      some (Matrix.transpose (homologyMapMatrix (encode X v W) (encode X v U) d 0 0 id)) :=
  res_ok _ _ d (nested_vertexMapInput X v a ha i)

/-- For two admitted inclusions, restriction multiplies from the largest window to the smallest. -/
theorem res_comp (x y z : Input) (d : ℕ)
    (h : VertexMapInput x y 0 0 id) (g : VertexMapInput y z 0 0 id)
    {M : Matrix (B x d) (B y d) F} {Q : Matrix (B y d) (B z d) F}
    (hm : res x y d = some M) (hq : res y z d = some Q) :
    res x z d = some (M * Q) := by
  have hcomp := vertexMapCondition_comp x y z 0 0 0 id id h.2.2 g.2.2
  have hzx : VertexMapInput x z 0 0 id := ⟨h.1, g.2.1, hcomp⟩
  have he := homologyMapMatrix_comp x y z h.1 h.2.1 g.2.1 d 0 0 0 id id h.2.2 g.2.2
  change homologyMapMatrix x z d 0 0 id = _ at he
  rw [res_ok x z d hzx, he, Matrix.transpose_mul,
    Option.some.inj ((res_ok x y d h).symm.trans hm),
    Option.some.inj ((res_ok y z d g).symm.trans hq)]

/-- Restriction along the identity of a valid input returns the identity matrix. -/
theorem res_id (xs : Input) (d : ℕ) (h : Valid xs) :
    res xs xs d = some 1 := by
  rw [res_ok xs xs d ⟨h, h, vertexMapCondition_id xs 0 0 le_rfl⟩,
    homologyMapMatrix_id xs h, Matrix.transpose_one]

end TDA.Sheaf.RationalPLNerve
