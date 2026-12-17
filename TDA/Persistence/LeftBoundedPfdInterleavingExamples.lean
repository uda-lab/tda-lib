import TDA.Persistence.LeftBoundedPfdInterleaving

/-!
# Examples of interleaving bounds from decorated diagrams
-/

set_option autoImplicit false

universe u

namespace TDA.Persistence.LeftBoundedPfdInterleavingExamples

/-- The public bottleneck bound applies to the two zero modules. -/
theorem zero_bottleneck_bound {k : Type u} [Field k] :
    realInterleavingDistance (0 : PModule.{u,0,u} k ℝ) 0 ≤
      LocallyFiniteDecoratedDiagram.bottleneck
        (LocallyFiniteDecoratedDiagram.ofQModule
          (PModule.qTame_of_finiteDimensional
            (0 : PModule.{u,0,u} k ℝ) (fun _ => inferInstance)))
        (LocallyFiniteDecoratedDiagram.ofQModule
          (PModule.qTame_of_finiteDimensional
            (0 : PModule.{u,0,u} k ℝ) (fun _ => inferInstance))) := by
  letI : ∀ t, FiniteDimensional k ((0 : PModule.{u,0,u} k ℝ).obj t) :=
    fun _ => inferInstance
  have hL : (0 : PModule.{u,0,u} k ℝ).IsLeftBounded :=
    PModule.isLeftBounded_of_forall_isZero fun t => Functor.zero_obj t
  exact realInterleavingDistance_le_bottleneck_of_leftBounded_pfd
    (0 : PModule.{u,0,u} k ℝ) 0 hL hL

end TDA.Persistence.LeftBoundedPfdInterleavingExamples
