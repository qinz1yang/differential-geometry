import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.MeridianTop
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.LoopRegular
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology Set
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.Surgery.Topology

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

end Generic

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem PrescribedCuspMeridianTop.loop_velocity_ne_zero
    (M : PrescribedCuspMeridianTop cores)
    (s : ℝ) : mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift M.loop) s 1 ≠ 0 :=
  DifferentialGeometry.RicciFlow.LongTime.loop_velocity_ne_zero _ M.loop M.smooth M.geodesic M.embedded s

end DifferentialGeometry.RicciFlow.LongTime
