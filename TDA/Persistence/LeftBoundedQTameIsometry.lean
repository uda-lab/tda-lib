import TDA.Persistence.CenteredImageSmoothingDimensions
import TDA.Persistence.CenteredImageSmoothingLeftBounded
import TDA.Persistence.CenteredImageSmoothingInterleaving
import TDA.Persistence.LeftBoundedPfdInterleaving
import TDA.Persistence.LocallyFiniteDiagramBottleneckLaws
import TDA.Persistence.QTameDiagramStability
import TDA.Persistence.RealInterleavingDistance

set_option autoImplicit false

universe u

namespace TDA.Persistence

open scoped NNReal ENNReal

variable {k : Type u} [Field k]

private theorem bottleneck_bound_of_triangle
    (D E D' E' : LocallyFiniteDecoratedDiagram) (η : ℝ≥0)
    (hD : D'.bottleneck D ≤ (η : ℝ≥0∞))
    (hE : E.bottleneck E' ≤ (η : ℝ≥0∞)) :
    D'.bottleneck E' ≤ (η : ℝ≥0∞) + D.bottleneck E + (η : ℝ≥0∞) := by
  have hTriangle : D'.bottleneck E' ≤ D'.bottleneck D + D.bottleneck E +
      E.bottleneck E' := by
    calc
      D'.bottleneck E' ≤ D'.bottleneck D + D.bottleneck E' :=
        LocallyFiniteDecoratedDiagram.bottleneck_triangle D' D E'
      _ ≤ D'.bottleneck D + (D.bottleneck E + E.bottleneck E') :=
        by
          gcongr
          exact LocallyFiniteDecoratedDiagram.bottleneck_triangle D E E'
      _ = _ := by ring
  calc
    D'.bottleneck E' ≤ D'.bottleneck D + D.bottleneck E + E.bottleneck E' :=
      hTriangle
    _ = D'.bottleneck D + (D.bottleneck E + E.bottleneck E') := by ring
    _ ≤ D'.bottleneck D + (D.bottleneck E + (η : ℝ≥0∞)) :=
      by gcongr
    _ =
        (D'.bottleneck D + D.bottleneck E) + (η : ℝ≥0∞) := by
      rw [add_assoc]
    _ ≤ ((η : ℝ≥0∞) + D.bottleneck E) + (η : ℝ≥0∞) :=
      by gcongr
    _ = (η : ℝ≥0∞) + D.bottleneck E + (η : ℝ≥0∞) := by
      ring

private theorem realInterleavingDistance_le_bottleneck_add_four
    {M N : PModule.{u,0,u} k ℝ} (hM : M.QTame) (hN : N.QTame)
    (hLM : M.IsLeftBounded) (hLN : N.IsLeftBounded)
    (η : ℝ≥0) (hη : 0 < η) :
    realInterleavingDistance M N ≤
      LocallyFiniteDecoratedDiagram.bottleneck
        (LocallyFiniteDecoratedDiagram.ofQModule hM)
        (LocallyFiniteDecoratedDiagram.ofQModule hN) +
          ((4 * η : ℝ≥0) : ℝ≥0∞) := by
  let Mη : PModule.{u,0,u} k ℝ := CenteredImageSmoothing.module η M
  let Nη : PModule.{u,0,u} k ℝ := CenteredImageSmoothing.module η N
  letI : ∀ t, FiniteDimensional k (Mη.obj t) := fun t =>
    CenteredImageSmoothing.finiteDimensional_of_qTame η hη hM t
  letI : ∀ t, FiniteDimensional k (Nη.obj t) := fun t =>
    CenteredImageSmoothing.finiteDimensional_of_qTame η hη hN t
  let hMηQ : Mη.QTame :=
    PModule.qTame_of_finiteDimensional Mη (fun _ => inferInstance)
  let hNηQ : Nη.QTame :=
    PModule.qTame_of_finiteDimensional Nη (fun _ => inferInstance)
  let hMηL : Mη.IsLeftBounded :=
    CenteredImageSmoothing.isLeftBounded_of_isLeftBounded η M hLM
  let hNηL : Nη.IsLeftBounded :=
    CenteredImageSmoothing.isLeftBounded_of_isLeftBounded η N hLN
  let DM := LocallyFiniteDecoratedDiagram.ofQModule hM
  let DN := LocallyFiniteDecoratedDiagram.ofQModule hN
  let DMη := LocallyFiniteDecoratedDiagram.ofQModule hMηQ
  let DNη := LocallyFiniteDecoratedDiagram.ofQModule hNηQ

  have hMηDistance : realInterleavingDistance M Mη ≤ (η : ℝ≥0∞) :=
    CenteredImageSmoothing.distance_le η M
  have hNηDistance : realInterleavingDistance Nη N ≤ (η : ℝ≥0∞) := by
    rw [realInterleavingDistance_comm]
    exact CenteredImageSmoothing.distance_le η N
  have hPfd : realInterleavingDistance Mη Nη ≤ DMη.bottleneck DNη :=
    realInterleavingDistance_le_bottleneck_of_leftBounded_pfd
      Mη Nη hMηL hNηL

  have hMηBack : realInterleavingDistance Mη M ≤ (η : ℝ≥0∞) := by
    rw [realInterleavingDistance_comm]
    exact hMηDistance
  have hForwardM : DMη.bottleneck DM ≤ realInterleavingDistance Mη M :=
    LocallyFiniteDecoratedDiagram.qTame_bottleneck_le_realInterleavingDistance
      hMηQ hM
  have hForwardN : DN.bottleneck DNη ≤ realInterleavingDistance N Nη :=
    LocallyFiniteDecoratedDiagram.qTame_bottleneck_le_realInterleavingDistance
      hN hNηQ
  have hDiagramM : DMη.bottleneck DM ≤ (η : ℝ≥0∞) := hForwardM.trans hMηBack
  have hDiagramN : DN.bottleneck DNη ≤ (η : ℝ≥0∞) :=
    hForwardN.trans (CenteredImageSmoothing.distance_le η N)

  have hDiagramBound : DMη.bottleneck DNη ≤
      (η : ℝ≥0∞) + DM.bottleneck DN + (η : ℝ≥0∞) :=
    bottleneck_bound_of_triangle DM DN DMη DNη η hDiagramM hDiagramN

  have hDistanceTriangle : realInterleavingDistance M N ≤
      realInterleavingDistance M Mη + realInterleavingDistance Mη Nη +
        realInterleavingDistance Nη N := by
    calc
      realInterleavingDistance M N ≤
          realInterleavingDistance M Mη + realInterleavingDistance Mη N :=
        realInterleavingDistance_triangle M Mη N
      _ ≤ realInterleavingDistance M Mη +
            (realInterleavingDistance Mη Nη + realInterleavingDistance Nη N) :=
        by
          gcongr
          exact realInterleavingDistance_triangle Mη Nη N
      _ = _ := by ring
  have hDistanceError :
      realInterleavingDistance M Mη + realInterleavingDistance Mη Nη +
          realInterleavingDistance Nη N ≤
        (η : ℝ≥0∞) + realInterleavingDistance Mη Nη + (η : ℝ≥0∞) := by
    calc
      _ = realInterleavingDistance M Mη +
            (realInterleavingDistance Mη Nη + realInterleavingDistance Nη N) :=
        by ring
      _ ≤ (η : ℝ≥0∞) +
            (realInterleavingDistance Mη Nη + realInterleavingDistance Nη N) :=
        by gcongr
      _ ≤ (η : ℝ≥0∞) +
            (realInterleavingDistance Mη Nη + (η : ℝ≥0∞)) :=
        by gcongr
      _ = (η : ℝ≥0∞) + realInterleavingDistance Mη Nη + (η : ℝ≥0∞) :=
        by ring

  calc
    realInterleavingDistance M N ≤
        realInterleavingDistance M Mη + realInterleavingDistance Mη Nη +
          realInterleavingDistance Nη N := hDistanceTriangle
    _ ≤ (η : ℝ≥0∞) + realInterleavingDistance Mη Nη + (η : ℝ≥0∞) :=
      hDistanceError
    _ ≤ (η : ℝ≥0∞) + DMη.bottleneck DNη + (η : ℝ≥0∞) := by
      gcongr
    _ ≤ (η : ℝ≥0∞) + ((η : ℝ≥0∞) + DM.bottleneck DN + (η : ℝ≥0∞)) +
          (η : ℝ≥0∞) := by
      gcongr
    _ = DM.bottleneck DN + ((4 * η : ℝ≥0) : ℝ≥0∞) := by
      have hfour : ((4 * η : ℝ≥0) : ℝ≥0∞) =
          (η : ℝ≥0∞) + (η : ℝ≥0∞) + (η : ℝ≥0∞) + (η : ℝ≥0∞) := by
        exact_mod_cast (show (4 : ℝ≥0) * η = η + η + η + η by ring)
      rw [hfour]
      ac_rfl

/-- For q-tame left-bounded real persistence modules over a field, the extended
interleaving distance equals the bottleneck distance of their finite-birth decorated
diagrams. Positive centered-image smoothing reduces the reverse inequality to the
left-bounded pfd theorem. Left boundedness is essential for this finite-birth diagram;
the whole-line regression in #986 shows why it cannot be dropped. The Issue associates
this specialization with CDGO13-v3, Theorem 4.11 and §4.5; see the source register. -/
theorem realInterleavingDistance_eq_bottleneck_of_leftBounded_qTame
    {M N : PModule.{u,0,u} k ℝ} (hM : M.QTame) (hN : N.QTame)
    (hLM : M.IsLeftBounded) (hLN : N.IsLeftBounded) :
    realInterleavingDistance M N =
      LocallyFiniteDecoratedDiagram.bottleneck
        (LocallyFiniteDecoratedDiagram.ofQModule hM)
        (LocallyFiniteDecoratedDiagram.ofQModule hN) := by
  apply le_antisymm
  · let b := LocallyFiniteDecoratedDiagram.bottleneck
      (LocallyFiniteDecoratedDiagram.ofQModule hM)
      (LocallyFiniteDecoratedDiagram.ofQModule hN)
    by_cases htop : b = ⊤
    · simp [b, htop]
    · apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      let η : ℝ≥0 := (1 / 4) * ε
      have hη : 0 < η := by
        dsimp [η]
        positivity
      have herror :=
        realInterleavingDistance_le_bottleneck_add_four hM hN hLM hLN η hη
      have hscale : (4 : ℝ≥0) * η = ε := by
        dsimp [η]
        calc
          (4 : ℝ≥0) * ((1 / 4 : ℝ≥0) * ε) =
              ((4 : ℝ≥0) * (1 / 4 : ℝ≥0)) * ε := by rw [← mul_assoc]
          _ = ε := by norm_num
      simpa [b, hscale] using herror
  · exact LocallyFiniteDecoratedDiagram.qTame_bottleneck_le_realInterleavingDistance
      hM hN

end TDA.Persistence
