import TDA.Persistence.DiagramBoundsOrderFree
import TDA.Persistence.SublevelDiagramOrderFreeTransport

set_option autoImplicit false

universe u v w

namespace TDA.Persistence.Cech

open TDA.Filtration TDA.Simplicial

noncomputable section

variable {X : Type w} [PseudoMetricSpace X]

private def enumLabels (V : Type u) [Fintype V] :
    ULift.{v} (Fin (Fintype.card V)) ≃ V :=
  Equiv.ulift.trans (Fintype.equivFin V).symm

private theorem radiusAt_comp_equiv {V W : Type*} [DecidableEq V]
    (e : W ≃ V) (p : V → X) (x : X) (s : Finset W) :
    Cech.radiusAt (p ∘ e) x s = Cech.radiusAt p x (s.image e) := by
  unfold Cech.radiusAt
  rw [Finset.fold_image (fun a _ b _ h => e.injective h)]
  rfl

private theorem mem_sublevel_comp_equiv {V W : Type*} [DecidableEq V]
    (e : W ≃ V) (p : V → X) (r : ℝ) (s : Finset W) :
    s ∈ (Cech.filter (p ∘ e)).sublevel r ↔
      s.image e ∈ (Cech.filter p).sublevel r := by
  rw [FilterFunction.mem_sublevel_iff, FilterFunction.mem_sublevel_iff]
  have hne : s ∈ Rips.fullComplex W ↔ s.image e ∈ Rips.fullComplex V := by
    simp only [Rips.mem_fullComplex_iff, Finset.image_nonempty]
  constructor
  · rintro ⟨hs, hval⟩
    refine ⟨hne.1 hs, ?_⟩
    simpa only [Cech.filter_value, radiusAt_comp_equiv] using hval
  · rintro ⟨hs, hval⟩
    refine ⟨hne.2 hs, ?_⟩
    simpa only [Cech.filter_value, radiusAt_comp_equiv] using hval

/-- The order-free Čech diagram is the order-free sublevel diagram of its radius filter.
This replaces the per-theorem enumeration into `ULift (Fin (Fintype.card V))`. -/
theorem diagram_eq_dgmOrderFree (k : Type v) [Field k]
    {V : Type u} [Fintype V] (p : V → X) (n : ℕ) :
    Cech.diagram k p n = dgmOrderFree k (Cech.filter p) n := by
  classical
  let e := enumLabels.{u, v} V
  let g := Cech.filter (p ∘ e)
  have htransport := TDA.Persistence.dgmOrderFree_eq_of_vertexMaps (k := k)
    (K := Rips.fullComplex V) (L := Rips.fullComplex (ULift.{v} (Fin (Fintype.card V))))
    (f := Cech.filter p) (g := g) e.symm e
    (by
      intro r s hs
      have hpe : (p ∘ e) ∘ e.symm = p := by
        funext x
        simp
      rw [← hpe] at hs
      exact (mem_sublevel_comp_equiv e.symm (p ∘ e) r s).1 hs)
    (by
      intro r t ht
      exact (mem_sublevel_comp_equiv e p r t).1 ht)
    (by
      intro s _ x _
      exact e.apply_symm_apply x)
    (by
      intro t _ y _
      exact e.symm_apply_apply y) n
  have hordered := TDA.Persistence.dgmOrderFree_eq_dgm (k := k) g n
  calc
    Cech.diagram k p n = dgm k g n := rfl
    _ = dgmOrderFree k g n := hordered.symm
    _ = dgmOrderFree k (Cech.filter p) n := htransport.symm

end

end TDA.Persistence.Cech
