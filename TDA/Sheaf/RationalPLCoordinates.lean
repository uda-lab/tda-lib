import TDA.Sheaf.RationalPLCech
import TDA.Sheaf.RationalPLRestriction

/-! Coordinates for derived window cohomology from the executable finite homology bases. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory DerivedCategory Module TopologicalSpace
open TDA.Simplicial TDA.Topology TDA.Topology.DualCochains
open TDA.Persistence.Reduction.FiniteInput

namespace TDA.Sheaf.RationalPLNerve

open RationalPLStars
open RationalPointProjection (Pt)

/-- Homology of inclusions commutes with transport along equalities of the two complexes. -/
theorem transport_incl {L R L' R' : PreAbstractSimplicialComplex ℕ}
    (e : L = L') (g : R = R') (j : L ≤ R) (j' : L' ≤ R') (d : ℕ) :
    simplicialHomologyIncl F j d ≫
        (eqToIso (congrArg (fun T => simplicialHomology T F d) g)).hom =
      (eqToIso (congrArg (fun T => simplicialHomology T F d) e)).hom ≫
        simplicialHomologyIncl F j' d := by
  subst L'
  subst R'
  simp

private def basisDualIso (xs : Input) (hx : Valid xs) (d : ℕ) :
    (moduleDual F).obj (Opposite.op (simplicialHomology ((gradeFilter xs hx).sublevel 0) F d)) ≅
      ModuleCat.of F (B xs d → F) :=
  (sublevelBasis xs hx d 0).dualBasis.equivFun.toModuleIso

private theorem basisDualIso_apply (xs : Input) (hx : Valid xs) (d : ℕ)
    (ℓ : Module.Dual F (simplicialHomology ((gradeFilter xs hx).sublevel 0) F d))
    (i : B xs d) : (basisDualIso xs hx d).hom ℓ i = ℓ (basisClass xs hx d 0 i) := by
  change (sublevelBasis xs hx d 0).dualBasis.equivFun ℓ i = _
  rw [Basis.dualBasis_equivFun, sublevelBasis_apply]

private theorem basisDualIso_res (xs ys : Input) (hx : Valid xs) (hy : Valid ys)
    (d : ℕ) (j : (gradeFilter xs hx).sublevel 0 ≤ (gradeFilter ys hy).sublevel 0)
    (h : VertexMapCondition xs ys 0 0 id) {M : Matrix (B xs d) (B ys d) F}
    (hm : res xs ys d = some M) :
    (moduleDual F).map (simplicialHomologyIncl F j d).op ≫ (basisDualIso xs hx d).hom =
      (basisDualIso ys hy d).hom ≫ ModuleCat.ofHom M.mulVecLin := by
  have hv : validatedVertexMap xs ys hx hy 0 0 id h = inclusionVertexMap j :=
    VertexMap.ext fun _ => rfl
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun ℓ => funext fun i => ?_
  change (basisDualIso xs hx d).hom ((simplicialHomologyIncl F j d).hom.dualMap ℓ) i =
    M.mulVec ((basisDualIso ys hy d).hom ℓ) i
  rw [basisDualIso_apply, LinearMap.dualMap_apply,
    show (basisDualIso ys hy d).hom ℓ = fun j => ℓ (basisClass ys hy d 0 j) from
      funext (basisDualIso_apply ys hy d ℓ)]
  have hc := congrFun (res_correct xs ys d hx hy h hm ℓ) i
  rw [hv, simplicialHomologyMap_inclusion] at hc
  exact hc.symm

variable {n : ℕ} (X : PL n) (v : Pt) (a : ℝ)

private def nerveHomologyIso (ha : 0 < a) (W : Win) (d : ℕ) :
    simplicialHomology ((gradeFilter (encode X v W) (encode_ok X v a ha W).choose).sublevel 0)
        F d ≅ simplicialHomology (N X v a (Ω a W)) F d :=
  eqToIso (congrArg (fun T => simplicialHomology T F d) (encode_ok X v a ha W).choose_spec)

variable [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) (TopCat.of (Realization (K X))))]
  [HasDerivedCategory.{1} (TopologicalSheaf (ModuleCat.{0} F) realLine)]
  [HasDerivedCategory.{1} (ModuleCat.{0} F)]

set_option quotPrecheck false in
local notation "H" d => Plus.homologyFunctor (ModuleCat.{0} F) (d : ℤ)

/-- The cohomology coordinates of a rational window in the dual of its computed homology basis. -/
def coord (ha : 0 < a) (W : Win) (d : ℕ) :
    (H d).obj ((derivedSections F (Ω a W)).obj (imagePlus F X v a)) ≅
      ModuleCat.of F (B (encode X v W) d → F) :=
  cech F X v a (Ω a W) (ord_Ω a W) d ≪≫
    (moduleDual F).mapIso (nerveHomologyIso X v a ha W d).op ≪≫
    basisDualIso (encode X v W) (encode_ok X v a ha W).choose d

/-- Derived restriction to a smaller rational window acts by the returned restriction matrix
in the cohomology coordinates. -/
theorem coords_res (ha : 0 < a) {W U : Win} (i : Ω a W ≤ Ω a U) (d : ℕ)
    {M : Matrix (B (encode X v W) d) (B (encode X v U) d) F}
    (hm : res (encode X v W) (encode X v U) d = some M) :
    (H d).map ((derivedSectionsRestr F i).app (imagePlus F X v a)) ≫
        (coord X v a ha W d).hom =
      (coord X v a ha U d).hom ≫ ModuleCat.ofHom M.mulVecLin := by
  let xs := encode X v W
  let ys := encode X v U
  let hx := (encode_ok X v a ha W).choose
  let hy := (encode_ok X v a ha U).choose
  have eW : (gradeFilter xs hx).sublevel 0 = N X v a (Ω a W) :=
    (encode_ok X v a ha W).choose_spec
  have eU : (gradeFilter ys hy).sublevel 0 = N X v a (Ω a U) :=
    (encode_ok X v a ha U).choose_spec
  have j : (gradeFilter xs hx).sublevel 0 ≤ (gradeFilter ys hy).sublevel 0 := by
    rw [eW, eU]
    exact incl X v a i
  have h := (nested_vertexMapInput X v a ha i).2.2
  have hs := transport_incl eW eU j (incl X v a i) d
  change simplicialHomologyIncl F j d ≫ (nerveHomologyIso X v a ha U d).hom =
    (nerveHomologyIso X v a ha W d).hom ≫ simplicialHomologyIncl F (incl X v a i) d at hs
  have ht :
      (moduleDual F).map (simplicialHomologyIncl F (incl X v a i) d).op ≫
          (moduleDual F).map (nerveHomologyIso X v a ha W d).hom.op =
        (moduleDual F).map (nerveHomologyIso X v a ha U d).hom.op ≫
          (moduleDual F).map (simplicialHomologyIncl F j d).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hs]
  have hcech := cech_res F X v a i (ord_Ω a U) (ord_Ω a W) d
  simp only [coord, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Category.assoc]
  rw [reassoc_of% hcech, reassoc_of% ht, basisDualIso_res xs ys hx hy d j h hm]

/-- Successive derived restrictions act by the product of the two returned matrices,
with the restriction into the smallest window on the left of the product. -/
theorem coords_res_comp (ha : 0 < a) {W V U : Win}
    (i : Ω a W ≤ Ω a V) (j : Ω a V ≤ Ω a U) (d : ℕ)
    {M : Matrix (B (encode X v W) d) (B (encode X v V) d) F}
    {Q : Matrix (B (encode X v V) d) (B (encode X v U) d) F}
    (hm : res (encode X v W) (encode X v V) d = some M)
    (hq : res (encode X v V) (encode X v U) d = some Q) :
    (H d).map ((derivedSectionsRestr F j).app (imagePlus F X v a)) ≫
      (H d).map ((derivedSectionsRestr F i).app (imagePlus F X v a)) ≫
        (coord X v a ha W d).hom =
      (coord X v a ha U d).hom ≫ ModuleCat.ofHom (M * Q).mulVecLin := by
  have hc := res_comp (encode X v W) (encode X v V) (encode X v U) d
    (nested_vertexMapInput X v a ha i) (nested_vertexMapInput X v a ha j) hm hq
  have hr := congrArg (fun ρ => ρ.app (imagePlus F X v a)) (derivedSectionsRestr_comp F j i)
  rw [← Category.assoc, ← Functor.map_comp, ← NatTrans.comp_app, hr]
  exact coords_res X v a ha (i.trans j) d hc

end TDA.Sheaf.RationalPLNerve
