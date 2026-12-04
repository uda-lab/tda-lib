import TDA.Simplicial.GraphH0

set_option autoImplicit false

/-! The degree-zero homology of a finite graph complex is free on its connected
components. -/

namespace TDA.Simplicial.Graph

open CategoryTheory Limits TDA.Simplicial

universe u v

variable {V : Type u} [LinearOrder V] [Fintype V]
variable (G : SimpleGraph V) (k : Type v) [Field k]

private noncomputable def vertexOfFace (σ : Face (complex G) 0) : V :=
  Classical.choose (Finset.card_eq_one.mp σ.2.2)

omit [LinearOrder V] [Fintype V] in
private theorem vertexOfFace_eq (σ : Face (complex G) 0) :
    σ = vertex G (vertexOfFace G σ) := by
  apply Subtype.ext
  exact Classical.choose_spec (Finset.card_eq_one.mp σ.2.2)

omit [LinearOrder V] [Fintype V] in
private theorem vertexOfFace_vertex (v : V) :
    vertexOfFace G (vertex G v) = v := by
  have h := congrArg (fun σ : Face (complex G) 0 => σ.1)
    (vertexOfFace_eq G (vertex G v))
  exact Finset.singleton_injective (by simpa [vertex] using h.symm)

private noncomputable def faceComponent (σ : Face (complex G) 0) :
    G.ConnectedComponent :=
  G.connectedComponentMk (vertexOfFace G σ)

omit [LinearOrder V] [Fintype V] in
private theorem singleton_mem_complex (v : V) : ({v} : Finset V) ∈ complex G := by
  simpa [vertex] using (vertex G v).property.1

omit [LinearOrder V] [Fintype V] in
private theorem faceComponent_vertex (v : V) :
    faceComponent G (vertex G v) = G.connectedComponentMk v := by
  simp [faceComponent, vertexOfFace_vertex]

omit [LinearOrder V] [Fintype V] in
private theorem faceComponent_singleton (v : V) :
    faceComponent G
      (⟨{v}, singleton_mem_complex G v, Finset.card_singleton v⟩ : Face (complex G) 0) =
        G.connectedComponentMk v := by
  have hface :
      (⟨{v}, singleton_mem_complex G v, Finset.card_singleton v⟩ : Face (complex G) 0) =
        vertex G v := by
    apply Subtype.ext
    rfl
  rw [hface, faceComponent_vertex]

omit [Fintype V] in
private theorem pair_mem_complex {u w : V} (h : G.Adj u w) :
    ({u, w} : Finset V) ∈ complex G := by
  change ({u, w} : Finset V).Nonempty ∧ ({u, w} : Finset V).card ≤ 2 ∧
    ∀ a ∈ ({u, w} : Finset V), ∀ b ∈ ({u, w} : Finset V), a ≠ b → G.Adj a b
  constructor
  · simp
  · constructor
    · simp [h.ne]
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact h
      · exact h.symm
      · exact (hab rfl).elim

private noncomputable def vertexChain (v : V) : Chain (complex G) k 0 :=
  Finsupp.single (vertex G v) 1

omit [LinearOrder V] [Fintype V] in
private theorem vertexChain_eq (v : V) :
    TDA.Simplicial.vertexChain k (singleton_mem_complex G) v =
      vertexChain G k v := by
  simp [TDA.Simplicial.vertexChain, vertexChain, vertex]

omit [Fintype V] in
private theorem reachable_pair_eqvGen {u w : V} (h : G.Reachable u w) :
    Relation.EqvGen (fun a b => ({a, b} : Finset V) ∈ complex G) u w := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hbc ih =>
    exact Relation.EqvGen.trans _ _ _ ih
      (Relation.EqvGen.rel _ _ (pair_mem_complex G hbc))

omit [LinearOrder V] [Fintype V] in
private noncomputable def componentChainMap :
    Chain (complex G) k 0 →ₗ[k] (G.ConnectedComponent →₀ k) := by
  classical
  exact Finsupp.lmapDomain k k (faceComponent G)

omit [LinearOrder V] [Fintype V] in
private noncomputable def componentRepFace (c : G.ConnectedComponent) :
    Face (complex G) 0 :=
  vertex G c.out

omit [LinearOrder V] [Fintype V] in
private theorem component_out_rep (c : G.ConnectedComponent) :
    G.connectedComponentMk c.out = c :=
  (SimpleGraph.ConnectedComponent.mem_supp_iff c c.out).mp c.out_eq

omit [LinearOrder V] [Fintype V] in
private noncomputable def componentChainSection :
    (G.ConnectedComponent →₀ k) →ₗ[k] Chain (complex G) k 0 := by
  classical
  exact Finsupp.lmapDomain k k (componentRepFace G)

omit [LinearOrder V] [Fintype V] in
private theorem componentChainMap_single (σ : Face (complex G) 0) (a : k) :
    componentChainMap G k (Finsupp.single σ a) =
      Finsupp.single (faceComponent G σ) a := by
  simp [componentChainMap]

omit [LinearOrder V] [Fintype V] in
private theorem componentChainSection_single (c : G.ConnectedComponent) (a : k) :
    componentChainSection G k (Finsupp.single c a) =
      Finsupp.single (componentRepFace G c) a := by
  simp [componentChainSection]

omit [Fintype V] in
private theorem componentChainMap_boundary :
    (componentChainMap G k).comp (boundary (complex G) k 0) = 0 := by
  classical
  apply Finsupp.lhom_ext
  intro e a
  change componentChainMap G k (boundary (complex G) k 0 (Finsupp.single e a)) = 0
  rw [← Finsupp.smul_single_one e a, map_smul, map_smul,
    TDA.Simplicial.signed_boundary_edge k (singleton_mem_complex G) e]
  simp only [map_sub, componentChainMap_single, TDA.Simplicial.vertexChain]
  rw [faceComponent_singleton, faceComponent_singleton]
  have hadj : G.Adj (TDA.Simplicial.edgeEnds e 0) (TDA.Simplicial.edgeEnds e 1) := by
    simpa [TDA.Simplicial.edgeEnds, TDA.Simplicial.Graph.edgeEnds] using edgeEnds_adj G e
  have hcomp : G.connectedComponentMk (TDA.Simplicial.edgeEnds e 0) =
      G.connectedComponentMk (TDA.Simplicial.edgeEnds e 1) :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
  rw [hcomp]
  simp

omit [LinearOrder V] [Fintype V] in
private theorem componentChainMap_comp_section :
    (componentChainMap G k).comp (componentChainSection G k) = LinearMap.id := by
  classical
  apply Finsupp.lhom_ext
  intro c a
  rw [LinearMap.comp_apply, componentChainSection_single, componentChainMap_single]
  rw [componentRepFace, faceComponent_vertex]
  exact congrArg (fun c => Finsupp.single c a) (component_out_rep G c)

omit [LinearOrder V] [Fintype V] in
private theorem componentChainMap_surjective :
    Function.Surjective (componentChainMap G k) := by
  intro z
  refine ⟨componentChainSection G k z, ?_⟩
  exact DFunLike.congr_fun (componentChainMap_comp_section G k) z

omit [Fintype V] in
private noncomputable def componentCorrection :
    Chain (complex G) k 0 →ₗ[k] Chain (complex G) k 0 :=
  LinearMap.id - (componentChainSection G k).comp (componentChainMap G k)

omit [Fintype V] in
private theorem componentCorrection_mem_boundary (z : Chain (complex G) k 0) :
    componentCorrection G k z ∈ LinearMap.range (boundary (complex G) k 0) := by
  let B := LinearMap.range (boundary (complex G) k 0)
  change componentCorrection G k z ∈ B
  induction z using Finsupp.induction_linear with
  | zero =>
    simp [componentCorrection]
  | add x y hx hy =>
    rw [map_add]
    exact B.add_mem hx hy
  | single σ a =>
    have hc : G.connectedComponentMk (faceComponent G σ).out =
        G.connectedComponentMk (vertexOfFace G σ) := by
      calc
        _ = faceComponent G σ := component_out_rep G (faceComponent G σ)
        _ = _ := rfl
    have hpath := TDA.Simplicial.signed_path_boundary k
      (singleton_mem_complex G)
      (reachable_pair_eqvGen G (SimpleGraph.ConnectedComponent.exact hc))
    rw [vertexChain_eq, vertexChain_eq] at hpath
    have hsingle : componentCorrection G k (Finsupp.single σ a) =
        a • (vertexChain G k (vertexOfFace G σ) -
          vertexChain G k (faceComponent G σ).out) := by
      simp only [componentCorrection, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, componentChainMap_single, componentChainSection_single]
      change Finsupp.single σ a -
          Finsupp.single (componentRepFace G (faceComponent G σ)) a =
        a • (Finsupp.single (vertex G (vertexOfFace G σ)) (1 : k) -
          Finsupp.single (vertex G (faceComponent G σ).out) 1)
      rw [← Finsupp.smul_single_one σ a,
        ← Finsupp.smul_single_one (componentRepFace G (faceComponent G σ)) a,
        ← smul_sub]
      congr 1
      rw [show Finsupp.single σ (1 : k) =
          Finsupp.single (vertex G (vertexOfFace G σ)) 1 from
            congrArg (fun τ => Finsupp.single τ (1 : k)) (vertexOfFace_eq G σ)]
      rfl
    rw [hsingle]
    exact B.smul_mem a hpath

omit [Fintype V] in
private theorem componentChainMap_ker_eq_boundary :
    LinearMap.ker (componentChainMap G k) =
      LinearMap.range (boundary (complex G) k 0) := by
  apply le_antisymm
  · calc
      LinearMap.ker (componentChainMap G k) = LinearMap.range (componentCorrection G k) :=
        LinearMap.ker_eq_range_of_comp_eq_id (componentChainMap_comp_section G k)
      _ ≤ LinearMap.range (boundary (complex G) k 0) := by
        rintro z ⟨x, rfl⟩
        exact componentCorrection_mem_boundary G k x
  · exact LinearMap.range_le_ker_iff.mpr (componentChainMap_boundary G k)

omit [Fintype V] in
private theorem componentChainMap_exact :
    Function.Exact (boundary (complex G) k 0) (componentChainMap G k) := by
  rw [LinearMap.exact_iff]
  exact componentChainMap_ker_eq_boundary G k

private noncomputable abbrev componentShortComplex :=
  (simplicialChainComplex (complex G) k).sc 0

private noncomputable def componentCokernelMap :
    (componentShortComplex G k).X₂ ⟶ ModuleCat.of k (G.ConnectedComponent →₀ k) :=
  ModuleCat.ofHom (componentChainMap G k)

omit [Fintype V] in
private theorem componentCokernelMap_exact :
    Function.Exact (componentShortComplex G k).f.hom (componentCokernelMap G k).hom := by
  change Function.Exact
    ((simplicialChainComplex (complex G) k).d ((ComplexShape.down ℕ).prev 0) 0).hom
    (componentChainMap G k)
  rw [ChainComplex.prev, simplicialChainComplex_d]
  exact componentChainMap_exact G k

omit [Fintype V] in
private theorem componentCokernelMap_surjective :
    Function.Surjective (componentCokernelMap G k).hom := by
  change Function.Surjective (componentChainMap G k)
  exact componentChainMap_surjective G k

private noncomputable def componentCokernelCofork :
    CokernelCofork (componentShortComplex G k).f :=
  CokernelCofork.ofπ (componentCokernelMap G k)
    (ModuleCat.hom_ext (LinearMap.ext fun x =>
      (componentCokernelMap_exact G k).apply_apply_eq_zero x))

private noncomputable def componentCokernelIsColimit :
    IsColimit (componentCokernelCofork G k) :=
  ModuleCat.isColimitCokernelCofork (componentShortComplex G k).f
    (componentCokernelMap G k) (componentCokernelMap_exact G k)
    (componentCokernelMap_surjective G k)

private noncomputable def componentLeftHomologyData :
    (componentShortComplex G k).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork
    (componentShortComplex G k) (zeroShortG (complex G) k)
    (componentCokernelCofork G k) (componentCokernelIsColimit G k)

/-- Degree-zero homology of the graph complex is the free module on graph components. -/
noncomputable def homologyComponentEquiv :
    simplicialHomology (complex G) k 0 ≃ₗ[k] G.ConnectedComponent →₀ k :=
  (componentLeftHomologyData G k).homologyIso.toLinearEquiv

omit [Fintype V] in
set_option backward.isDefEq.respectTransparency false in
/-- The class of a vertex maps to the basis vector of its connected component. -/
theorem homologyComponentEquiv_vertex (v : V) :
    homologyComponentEquiv G k
      (simplicialHomologyClass k (complex G) 0
        (zeroVertexCycle (complex G) k (vertex G v))) =
      Finsupp.single (G.connectedComponentMk v) (1 : k) := by
  let S := componentShortComplex G k
  let D := componentLeftHomologyData G k
  let z := zeroVertexCycle (complex G) k (vertex G v)
  have hi : D.cyclesIso.hom = S.iCycles := by
    have h := D.cyclesIso_hom_comp_i
    change D.cyclesIso.hom ≫ 𝟙 D.K = S.iCycles at h
    rw [Category.comp_id] at h
    exact h
  change (S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ D.homologyIso.hom).hom z = _
  rw [D.homologyπ_comp_homologyIso_hom, hi, ← Category.assoc,
    S.moduleCatCyclesIso_inv_iCycles]
  change componentChainMap G k (Finsupp.single (vertex G v) (1 : k)) = _
  rw [componentChainMap_single, faceComponent_vertex]

/-- The dimension of graph-complex H₀ is the number of connected components. -/
theorem finrank_homology_eq_card_connectedComponent :
    Module.finrank k (simplicialHomology (complex G) k 0) =
      Fintype.card G.ConnectedComponent := by
  exact (homologyComponentEquiv G k).finrank_eq.trans
    (Module.finrank_finsupp_self (ι := G.ConnectedComponent) k)

end TDA.Simplicial.Graph
