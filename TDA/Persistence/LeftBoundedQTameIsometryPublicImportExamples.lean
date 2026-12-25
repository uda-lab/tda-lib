import TDA.Persistence.LeftBoundedQTameIsometry

set_option autoImplicit false

namespace TDA.Persistence.LeftBoundedQTameIsometryPublicImportExamples

universe u

example {k : Type u} [Field k] {M N : PModule.{u,0,u} k ℝ}
    (hM : M.QTame) (hN : N.QTame)
    (hLM : M.IsLeftBounded) (hLN : N.IsLeftBounded) :
    realInterleavingDistance M N =
      LocallyFiniteDecoratedDiagram.bottleneck
        (LocallyFiniteDecoratedDiagram.ofQModule hM)
        (LocallyFiniteDecoratedDiagram.ofQModule hN) :=
  realInterleavingDistance_eq_bottleneck_of_leftBounded_qTame hM hN hLM hLN

end TDA.Persistence.LeftBoundedQTameIsometryPublicImportExamples
