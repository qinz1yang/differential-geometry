import DifferentialGeometry.Geometry.Collapse.DistanceSmoothing.RadialFunctionAtScale
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Real
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [CompleteSpace M]

theorem exists_point_distance_core_function_at_scale (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    {p : M} {R : ℝ} (hR : 0 < R) {C : Type*} [MetricSpace C] {o : C} {δ : ℝ}
    (φ : @KleinerLottApprox M C (m.rescale R⁻¹ (inv_pos.mpr hR)) _ p o δ)
    (H : RadialConeData o)
    (hsec : ∀ y ∈ Metric.ball p (400 * R),
      SectionalBoundedBelowAt g y (-((1 / 60) ^ 2 * R⁻¹ ^ 2)))
    (hδ : δ < radialSmoothingConeError ((1 / 64) / 4)) :
    letI := m.rescale R⁻¹ (inv_pos.mpr hR)
    ∃ ζ : M → ℝ, (∀ x, |ζ x - dist p x| < 1 / 80) ∧
      LipschitzWith (Real.toNNReal (1 / 64)) (fun x => ζ x - dist p x) ∧
      ∃ W : Set M, IsOpen W ∧ (∀ x, 3 / 4 < dist p x → dist p x < 5 / 4 → x ∈ W) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ζ W := by
  obtain ⟨F, -, ⟨O, hO, hshell, hFO⟩, hclose, -, hlip, -⟩ :=
    exists_radialFunction_of_kleinerLottApprox_at_scale g hmetric hR φ H hsec
      (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num) hδ (by norm_num : (0 : ℝ) < 1 / 80)
      (by norm_num)
  let := m.rescale R⁻¹ (inv_pos.mpr hR)
  refine ⟨F, fun x => ?_, ?_, O, hO, fun x h1 h2 => hshell ⟨?_, ?_⟩, hFO⟩
  · have h := hclose x
    rwa [Metric.infDist_singleton, dist_comm] at h
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hlip x y
    rw [Metric.infDist_singleton, Metric.infDist_singleton] at h
    rw [Real.dist_eq, Real.coe_toNNReal _ (by norm_num), dist_comm p x, dist_comm p y]
    exact h
  · rw [dist_comm]; linarith
  · rw [dist_comm]; linarith

end DifferentialGeometry.Geometry.Collapse
