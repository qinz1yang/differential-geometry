module

public import DifferentialGeometry.Geometry.Collapse.SublevelCore.JointWitnessConeRadial
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialFunction
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Real
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {M : Type*} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [hM : CompleteSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
  [SigmaCompactSpace M] hM in
theorem radial_original_clauses_of_rescaled {p : M} {R : ℝ} (hR : 0 < R) {F : M → ℝ} {ε : ℝ}
    (hO : letI := m.rescale R⁻¹ (inv_pos.mpr hR)
      ∃ O : Set M, IsOpen O ∧ {x : M | 3 / 40 ≤ dist x p ∧ dist x p ≤ 11} ⊆ O ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O)
    (hdiff : letI := m.rescale R⁻¹ (inv_pos.mpr hR)
      ∀ x y, |(F x - Metric.infDist x {p}) - (F y - Metric.infDist y {p})| ≤ ε * dist x y) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F {x | 3 / 40 ≤ R⁻¹ * dist x p ∧ R⁻¹ * dist x p ≤ 11} ∧
      ∀ x y, |(F x - R⁻¹ * dist p x) - (F y - R⁻¹ * dist p y)| ≤ ε * (R⁻¹ * dist x y) := by
  obtain ⟨O, -, hCO, hFO⟩ := hO
  refine ⟨hFO.mono hCO, fun x y => ?_⟩
  have h := hdiff x y
  simp only [Metric.infDist_singleton] at h
  rw [dist_comm p x, dist_comm p y]
  exact h

end DifferentialGeometry.Geometry.Collapse
