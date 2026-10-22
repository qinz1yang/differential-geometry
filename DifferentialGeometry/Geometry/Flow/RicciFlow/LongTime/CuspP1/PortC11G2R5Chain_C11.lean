import Mathlib
import DifferentialGeometry.Analysis.Complex.StrictRadius
import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.ConformalHarmonic
import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.HarmonicConformalOrientation
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.BoundaryArcADP
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Embeddedness.TwoMapGermClosure
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.BranchExclusion
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Restriction.ForwardPhaseScalarContinuationConsumer
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Restriction.OrientedForwardPhaseDiskConsumer
import DifferentialGeometry.Topology.Maps.ProperRelationFactor
import DifferentialGeometry.Topology.Maps.PuncturedCompactFactor
import DifferentialGeometry.Topology.Maps.TwoMapLocalCoincidentGerms

set_option autoImplicit false
noncomputable section

open Set Filter Function Manifold DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Geometry DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.RicciFlow.LongTime

theorem conformal_disk_map_strict_radius_C11 {f : ℂ → ℂ} {D Ω : Set ℂ} {x : ℂ} {r : ℝ}
    (hD : IsOpen D) (hconn : IsPreconnected D) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D)
    (hDense : D ⊆ closure Ω) (hf : ContDiffOn ℝ 2 f D)
    (hconf : ∀ z ∈ Ω, ConformalAt f z) (hx : x ∈ Ω)
    (hbound : ∀ z ∈ D, ‖f z‖ ≤ r) : ∀ z ∈ D, ‖f z‖ < r :=
  norm_lt_of_analyticOnNhd_or_conj_of_conformalAt_of_norm_le hD hconn
    (analyticOnNhd_or_conj_of_harmonicOnNhd_of_eventually_conformalAt hD hconn
      (harmonicOnNhd_of_contDiffOn_of_dense_conformalAt hD hΩ hΩD hDense hf hconf) (hΩD hx)
      (Filter.mem_of_superset (hΩ.mem_nhds hx) hconf))
    (hΩD hx) (hconf x hx) hbound

end DifferentialGeometry.RicciFlow.LongTime
