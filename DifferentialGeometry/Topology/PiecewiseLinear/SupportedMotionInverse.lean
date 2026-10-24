import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFiniteSupportedModification
import DifferentialGeometry.Topology.PiecewiseLinear.ModelMotionTransport
import DifferentialGeometry.Topology.PiecewiseLinear.Manifold.Supported

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.isPLOn_symm_of_supported_homeomorph {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsPLBall 3 P) (ψ : M ≃ₜ M) {K : Set M}
    (hK : IsClosed K) (hKP : K ⊆ interior (u '' P)) (hfix : EqOn ψ id Kᶜ)
    (hψ : IsPLOn 3 3 ψ (interior (u '' P))) : IsPLOn 3 3 ψ.symm (interior (u '' P)) :=
  IsPLOn.symm_of_supported_homeomorph hu hP ψ hK hKP hfix hψ

end DifferentialGeometry.Topology.PiecewiseLinear
