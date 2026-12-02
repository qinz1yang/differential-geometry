module

public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Geometry.Geodesic.Convergence.CoarseBorderQuotientDerivatives
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.EdgeModelCore
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Metric.UnitTangentBundle
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Geometry.Collapse.EdgeRowSlab
public import DifferentialGeometry.Geometry.Collapse.EdgeSourceSlabEnclosure
public import DifferentialGeometry.Topology.Compactness.Sublevel
public import DifferentialGeometry.Geometry.Collapse.EdgeValueComparison
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.VerticalDerivativeBridgeApplications
public import DifferentialGeometry.Geometry.Geodesic.Convergence.VerticalDirectionLimit
public import DifferentialGeometry.Geometry.Metric.Approximation.EndpointModel
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

def edgeRowHeight {X : Type*} (Δ : ℝ) (F ρ : X → ℝ) : X → ℝ :=
  fun y => Δ * edgeSublevelProfile (F y / ρ y / Δ)

theorem edgeRowHeight_le_iff {X : Type*} {Δ : ℝ} (hΔ : 0 < Δ) {F ρ : X → ℝ} {y : X} :
    edgeRowHeight Δ F ρ y ≤ 4 * Δ ↔ F y / ρ y ≤ 4 * Δ := by
  unfold edgeRowHeight
  rw [mul_comm, ← le_div_iff₀ hΔ, mul_div_assoc, div_self hΔ.ne', mul_one,
    edgeSublevelProfile_le_iff (by norm_num), div_le_iff₀ hΔ, mul_comm]

theorem edgeRowHeight_eventuallyEq {X : Type*} [TopologicalSpace X] {Δ : ℝ} (hΔ : 0 < Δ)
    {F ρ : X → ℝ} {x : X} (hc : ContinuousAt (fun y => F y / ρ y) x) (hx : 2 * Δ < F x / ρ x) :
    edgeRowHeight Δ F ρ =ᶠ[𝓝 x] fun y => F y / ρ y := by
  filter_upwards [hc.eventually (lt_mem_nhds hx)] with y hy
  unfold edgeRowHeight
  have h2 : 2 ≤ F y / ρ y / Δ := by
    rw [le_div_iff₀ hΔ]
    linarith
  rw [edgeSublevelProfile_eq_self h2]
  field_simp

end DifferentialGeometry.Geometry.Collapse
