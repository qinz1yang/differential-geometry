module

public import DifferentialGeometry.Geometry.Hyperbolic.ThinBoundaryDensity
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Metric.Pullback.Composition
public import DifferentialGeometry.Geometry.Collapse.CuspNaturality

@[expose] public section

open DifferentialGeometry.Geometry.Hyperbolic

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
  DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Topology.ThreeManifold Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem cuspMetricErrorBound_transfer {W₀ P : CompactCarrier.{u}}
    (g : SmoothRiemannianMetric W₀.model W₀.Carrier)
    (c : P.Carrier → W₀.Carrier) (hc : ContMDiff P.model W₀.model ∞ c)
    (h : SmoothRiemannianMetric P.model P.Carrier)
    (hind : ∀ (x : P.Carrier) (v w : TangentSpace P.model x), h.inner x v w =
      g.inner (c x) (mfderiv P.model W₀.model c x v) (mfderiv P.model W₀.model c x w))
    (K : ℕ) (δ : ℝ) (H : HyperbolicCusp)
    (L : CuspHalfSpace → P.Carrier) (φ : CuspHalfSpace → W₀.Carrier)
    (hL : ContMDiffOn halfCollarModel P.model ∞ L cuspDomain)
    (hb : ∀ p ∈ cuspDomain, c (L p) = φ p)
    (hbd : cuspMetricErrorBound g K δ H φ) : cuspMetricErrorBound h K δ H L := by
  intro k hk p hp
  have heq : ∀ z ∈ cuspDomain, cuspMetricError h H L z = cuspMetricError g H φ z := by
    intro z hz
    unfold cuspMetricError
    rw [DifferentialGeometry.Geometry.Metric.localPullInner_comp (I := halfCollarModel) (J := P.model) (IR := W₀.model)
      g c hc h hind L φ cuspDomain hL isOpen_cuspDomain hb hz]
  rw [iterated_norm_congr H (cuspMetricError h H L) (cuspMetricError g H φ) heq k hp]
  exact hbd k hk p hp

end DifferentialGeometry.RicciFlow.LongTime
