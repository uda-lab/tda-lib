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
private theorem faceComponent_vertex (v : V) :
    faceComponent G (vertex G v) = G.connectedComponentMk v := by
  simp [faceComponent, vertexOfFace_vertex]

omit [Fintype V] in
private theorem face_eq_edgeEnds (e : Face (complex G) 1) :
    ({edgeEnds G e 0, edgeEnds G e 1} : Finset V) = e.1 := by
  rw [← edgeEnds_range G e]
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

omit [Fintype V] in
private theorem deletedFace_edge_zero (e : Face (complex G) 1) :
    deletedFace (complex G) 0 e 0 = vertex G (edgeEnds G e 1) := by
  apply Subtype.ext
  change e.1.erase (edgeEnds G e 0) = {edgeEnds G e 1}
  rw [← face_eq_edgeEnds G e]
  simp [edgeEnds_ne G e]

omit [Fintype V] in
private theorem deletedFace_edge_one (e : Face (complex G) 1) :
    deletedFace (complex G) 0 e 1 = vertex G (edgeEnds G e 0) := by
  apply Subtype.ext
  change e.1.erase (edgeEnds G e 1) = {edgeEnds G e 0}
  rw [← face_eq_edgeEnds G e]
  simp [Finset.erase_insert_of_ne, edgeEnds_ne G e]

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

omit [Fintype V] in
private theorem signed_boundary_edge (e : Face (complex G) 1) :
    boundary (complex G) k 0 (Finsupp.single e 1) =
      vertexChain G k (edgeEnds G e 1) - vertexChain G k (edgeEnds G e 0) := by
  have hne := edgeEnds_ne G e
  have hd (i : Fin 2) : deletedFace (complex G) 0 e i =
      vertex G (edgeEnds G e (1 - i)) := by
    apply Subtype.ext
    change e.1.erase (edgeEnds G e i) = {edgeEnds G e (1 - i)}
    rw [← face_eq_edgeEnds G e]
    fin_cases i
    · simp [hne]
    · simp [Finset.erase_insert_of_ne, hne]
  have d0 : deletedFace (complex G) 0 e 0 = vertex G (edgeEnds G e 1) := by
    simpa using hd 0
  have d1 : deletedFace (complex G) 0 e 1 = vertex G (edgeEnds G e 0) := by
    simpa using hd 1
  rw [boundary_single, Fin.sum_univ_two, d0, d1, sub_eq_add_neg]
  simp only [one_smul, Fin.val_zero, pow_zero, Fin.val_one, pow_one,
    vertexChain, Finsupp.single_neg]

omit [Fintype V] in
private theorem signed_boundary_ordered_pair {u w : V} (huw : u < w)
    (hm : ({u, w} : Finset V) ∈ complex G) :
    vertexChain G k w - vertexChain G k u ∈
      LinearMap.range (boundary (complex G) k 0) := by
  let e : Face (complex G) 1 := ⟨{u, w}, hm, Finset.card_pair huw.ne⟩
  have hends : edgeEnds G e = ![u, w] := by
    symm
    apply Finset.orderEmbOfFin_unique
    · intro i
      fin_cases i <;> simp [e]
    · exact Fin.strictMono_iff_lt_succ.2 (fun i => by
        fin_cases i
        simpa using huw)
  exact ⟨Finsupp.single e 1, by rw [signed_boundary_edge, hends]; rfl⟩

private theorem signed_path_boundary {u w : V}
    (h : Relation.EqvGen (fun a b => ({a, b} : Finset V) ∈ complex G) u w) :
    vertexChain G k w - vertexChain G k u ∈
      LinearMap.range (boundary (complex G) k 0) := by
  let B := LinearMap.range (boundary (complex G) k 0)
  change _ ∈ B
  induction h with
  | rel a b hab =>
    rcases lt_trichotomy a b with ab | rfl | ba
    · exact signed_boundary_ordered_pair G k ab hab
    · rw [sub_self]
      exact B.zero_mem
    · have hba := signed_boundary_ordered_pair G k ba (by rwa [Finset.pair_comm])
      simpa only [neg_sub] using B.neg_mem hba
  | refl a =>
    rw [sub_self]
    exact B.zero_mem
  | symm a b hab h =>
    simpa only [neg_sub] using B.neg_mem h
  | trans a b c hab hbc ha hb =>
    simpa only [sub_add_sub_cancel] using B.add_mem hb ha

omit [Fintype V] in
private theorem reachable_pair_eqvGen {u w : V} (h : G.Reachable u w) :
    Relation.EqvGen (fun a b => ({a, b} : Finset V) ∈ complex G) u w := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hbc ih =>
    exact Relation.EqvGen.trans _ _ _ ih
      (Relation.EqvGen.rel _ _ (pair_mem_complex G hbc))

private noncomputable def componentChainMap :
    Chain (complex G) k 0 →ₗ[k] (G.ConnectedComponent →₀ k) := by
  classical
  exact Finsupp.lmapDomain k k (faceComponent G)

omit [LinearOrder V] [Fintype V] in
private theorem component_exists_rep (c : G.ConnectedComponent) :
    ∃ v : V, G.connectedComponentMk v = c := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v => exact ⟨v, rfl⟩

private noncomputable def componentRepresentative (c : G.ConnectedComponent) : V :=
  Classical.choose (component_exists_rep G c)

omit [LinearOrder V] [Fintype V] in
private theorem componentRepresentative_spec (c : G.ConnectedComponent) :
    G.connectedComponentMk (componentRepresentative G c) = c :=
  Classical.choose_spec (component_exists_rep G c)

private noncomputable def componentRepFace (c : G.ConnectedComponent) :
    Face (complex G) 0 :=
  vertex G (componentRepresentative G c)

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

private theorem componentChainMap_boundary :
    (componentChainMap G k).comp (boundary (complex G) k 0) = 0 := by
  classical
  apply Finsupp.lhom_ext
  intro e a
  change componentChainMap G k (boundary (complex G) k 0 (Finsupp.single e a)) = 0
  rw [← Finsupp.smul_single_one e a, map_smul, map_smul, signed_boundary_edge]
  simp only [map_sub, componentChainMap_single, vertexChain]
  rw [faceComponent_vertex, faceComponent_vertex,
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (edgeEnds_adj G e)]
  simp

private theorem componentChainMap_comp_section :
    (componentChainMap G k).comp (componentChainSection G k) = LinearMap.id := by
  classical
  apply Finsupp.lhom_ext
  intro c a
  rw [LinearMap.comp_apply, componentChainSection_single, componentChainMap_single]
  simp [faceComponent_vertex, componentRepFace, componentRepresentative_spec]

private theorem componentChainMap_surjective :
    Function.Surjective (componentChainMap G k) := by
  intro z
  refine ⟨componentChainSection G k z, ?_⟩
  exact DFunLike.congr_fun (componentChainMap_comp_section G k) z

private noncomputable def componentCorrection :
    Chain (complex G) k 0 →ₗ[k] Chain (complex G) k 0 :=
  LinearMap.id - (componentChainSection G k).comp (componentChainMap G k)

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
    have hc : G.connectedComponentMk (componentRepresentative G (faceComponent G σ)) =
        G.connectedComponentMk (vertexOfFace G σ) := by
      rw [componentRepresentative_spec]
      rfl
    have hpath := signed_path_boundary G k
      (reachable_pair_eqvGen G (SimpleGraph.ConnectedComponent.exact hc))
    have hsingle : componentCorrection G k (Finsupp.single σ a) =
        a • (vertexChain G k (vertexOfFace G σ) -
          vertexChain G k (componentRepresentative G (faceComponent G σ))) := by
      simp only [componentCorrection, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, componentChainMap_single, componentChainSection_single]
      change Finsupp.single σ a -
          Finsupp.single (componentRepFace G (faceComponent G σ)) a =
        a • (Finsupp.single (vertex G (vertexOfFace G σ)) (1 : k) -
          Finsupp.single (vertex G (componentRepresentative G (faceComponent G σ))) 1)
      rw [← Finsupp.smul_single_one σ a,
        ← Finsupp.smul_single_one (componentRepFace G (faceComponent G σ)) a,
        ← smul_sub]
      congr 1
      rw [show Finsupp.single σ (1 : k) =
          Finsupp.single (vertex G (vertexOfFace G σ)) 1 from
            congrArg (fun τ => Finsupp.single τ (1 : k)) (vertexOfFace_eq G σ)]
      rw [show Finsupp.single (componentRepFace G (faceComponent G σ)) (1 : k) =
          Finsupp.single (vertex G (componentRepresentative G (faceComponent G σ))) 1
          from rfl]
    rw [hsingle]
    exact B.smul_mem a hpath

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

private theorem componentChainMap_exact :
    Function.Exact (boundary (complex G) k 0) (componentChainMap G k) := by
  rw [LinearMap.exact_iff]
  exact componentChainMap_ker_eq_boundary G k

private noncomputable abbrev componentShortComplex :=
  (simplicialChainComplex (complex G) k).sc 0

private noncomputable def componentCokernelMap :
    (componentShortComplex G k).X₂ ⟶ ModuleCat.of k (G.ConnectedComponent →₀ k) :=
  ModuleCat.ofHom (componentChainMap G k)

private theorem componentCokernelMap_exact :
    Function.Exact (componentShortComplex G k).f.hom (componentCokernelMap G k).hom := by
  change Function.Exact
    ((simplicialChainComplex (complex G) k).d ((ComplexShape.down ℕ).prev 0) 0).hom
    (componentChainMap G k)
  rw [ChainComplex.prev, simplicialChainComplex_d]
  exact componentChainMap_exact G k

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

/-- The dimension of graph-complex H₀ is the number of connected components. -/
theorem finrank_homology_eq_card_connectedComponent :
    Module.finrank k (simplicialHomology (complex G) k 0) =
      Fintype.card G.ConnectedComponent := by
  exact (homologyComponentEquiv G k).finrank_eq.trans
    (Module.finrank_finsupp_self (ι := G.ConnectedComponent) k)

end TDA.Simplicial.Graph
