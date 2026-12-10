module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.DiskVariation

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.PlateauMorreyFrontier

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [hT2 : T2Space Q] [hCompact : CompactSpace Q]
  [hBoundary : I.Boundaryless] [hSigma : SigmaCompactSpace Q]

omit hT2 hCompact hBoundary hSigma in
structure PlateauSpanningFrontier (g : SmoothRiemannianMetric I Q)
    (gamma : ContinuousFreeLoop Q) where
  disk : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q)
  sigma : MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap
  trace : ∀ theta, disk.map (diskBoundary theta) = gamma (sigma.map theta)
  conformal : disk.IsConformal g
  harmonic : disk.IsHarmonic g
  minimizing : ∀ v : DiskCompetitor g gamma, diskArea g disk.map ≤ diskArea g v.1.map

variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit hT2 hCompact hBoundary hSigma in
structure TransportedAreaFirstVariation (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (u : MinimalSurface.Plateau.SmoothDisk (I := I) (Q := Q))
    (Phi : ℝ → Diffeomorph I I Q Q ∞) (hid : ∀ q, Phi t₀ q = q) : Prop where
  flux_integrable : IntervalIntegrable
    (u.boundaryFluxDensity (W.family.metric t₀)
      (u.isotopyVelocity Phi (Icc a b) t₀ hid)) volume 0 1
  hasDerivWithinAt : HasDerivWithinAt (u.transportedArea W.family.metric Phi)
    ((1 / 2 : ℝ) *
      (∫ z in Metric.closedBall (0 : ℂ) 1,
        DifferentialGeometry.Geometry.Measure.diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀) z) -
      u.boundaryFlux (W.family.metric t₀) (u.isotopyVelocity Phi (Icc a b) t₀ hid))
    (Icc a b) t₀

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
protected def _root_.DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap.id : MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap where
  map := ContinuousMap.id DifferentialGeometry.Topology.Homotopy.LoopModel.Circle
  lift := fun t => t
  smooth_lift := contDiff_id
  monotone_lift := monotone_id
  increment := fun _ => rfl
  lift_eq := fun _ => rfl

end DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.PlateauMorreyFrontier
