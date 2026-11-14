module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundary.Curvature
public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.Horocycle

@[expose] public section

open DifferentialGeometry.Geometry.Hyperbolic

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem PrescribedCuspMeridian.sliceBall_acceleration (M : PrescribedCuspMeridian cores)
    (t : ℝ) (ht : M.exterior.start ≤ t) (s : ℝ) :
    Real.sqrt ((cores.refMetric M.model t).inner (M.sliceBall t ht s)
        (covDerivAlong (cores.refMetric M.model t) (M.sliceBall t ht)
          (fun r => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.sliceBall t ht) r 1) s)
        (covDerivAlong (cores.refMetric M.model t) (M.sliceBall t ht)
          (fun r => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.sliceBall t ht) r 1) s)) =
      1 / 2 * (cores.refMetric M.model t).inner (M.sliceBall t ht s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.sliceBall t ht) s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.sliceBall t ht) s 1) :=
  horocycle_acceleration_restrictOpen (cores.ballOpen M.model t) M.smooth M.geodesic
    (M.slice_mem_ball t ht) s

end DifferentialGeometry.RicciFlow.LongTime
