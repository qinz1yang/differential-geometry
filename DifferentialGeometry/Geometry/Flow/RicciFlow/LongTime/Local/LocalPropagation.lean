import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.LocalPropagation
import DifferentialGeometry.Geometry.Metric.PathLength
import DifferentialGeometry.Geometry.Comparison.ScalarGradientBallBound

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

noncomputable section

universe u uE uH

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open Bundle DifferentialGeometry.Tensor0SBundle
open Filter
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

section PathP6L

open MeasureTheory

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_path_lintegral_speed_lt_and_edist_lt_of_mem_closedBall
    (g : SmoothRiemannianMetric I M) {z y : M} {r eta : Real}
    (hr : 0 ≤ r) (heta : 0 < eta)
    (hy : y ∈ riemannianClosedBallOf (I := I) g z r) :
    ∃ gamma : Real → M, ContMDiff 𝓘(Real, Real) I 1 gamma ∧ gamma 0 = z ∧ gamma 1 = y ∧
      (∫⁻ tau in Set.Icc (0 : Real) 1, ENNReal.ofReal (Real.sqrt
        (g.inner (gamma tau) (mfderiv 𝓘(Real, Real) I gamma tau (realTangentOne tau))
          (mfderiv 𝓘(Real, Real) I gamma tau (realTangentOne tau))))) <
        ENNReal.ofReal (r + eta) ∧
      ∀ tau ∈ Set.Icc (0 : Real) 1,
        riemannianEDistOf (I := I) g z (gamma tau) < ENNReal.ofReal (r + eta) := by
  obtain ⟨gamma, hsm, h0, h1, hlen, hdist⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_path_pathELength_lt_and_edist_lt_of_mem_closedBall
      (I := I) g hr heta hy
  refine ⟨gamma, hsm, h0, h1, ?_, hdist⟩
  have hIcc : (∫⁻ tau in Set.Icc (0 : Real) 1, ENNReal.ofReal (Real.sqrt
      (g.inner (gamma tau) (mfderiv 𝓘(Real, Real) I gamma tau (realTangentOne tau))
        (mfderiv 𝓘(Real, Real) I gamma tau (realTangentOne tau))))) =
      metricPathELength g gamma 0 1 := by
    rw [metricPathELength_eq]
    exact setLIntegral_congr Ioo_ae_eq_Icc.symm
  rw [hIcc]
  exact hlen

end PathP6L

section ScalarBoundP6L

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [T2Space M]
variable {D : RealTimeInterval}

theorem scalar_le_on_ball_of_gradient_bound_on_region
    (S : SolutionOn (I := I) (M := M) D)
    {CStar Q s : ℝ} {z y : M} (hCStar : 0 ≤ CStar) (hQ : 0 < Q) (U : Set M)
    (hU : riemannianBallOf (I := I) (S.base.metric s) z
      (2 * (localPropagationRadius CStar / Real.sqrt Q)) ⊆ U)
    (hgrad : ∀ w ∈ U, 2 * Q ≤ S.scalar s w → ∀ v : TangentSpace I w,
      |scalarDifferential (I := I) S s w v| ≤
        2 * CStar * (S.scalar s w * Real.sqrt (S.scalar s w)) *
          Real.sqrt ((S.base.metric s).inner w v v))
    (hz : S.scalar s z ≤ Q)
    (hy : y ∈ riemannianClosedBallOf (S.base.metric s) z
      (localPropagationRadius CStar / Real.sqrt Q)) :
    S.scalar s y ≤ 3 * Q := by
  exact DifferentialGeometry.Geometry.Comparison.scalar_le_on_ball_of_gradient_bound
    (I := I) (S.base.metric s) (S.scalar s)
    ((scalarSmoothOfSolution (I := I) S s).of_le (by norm_num))
    hCStar hQ U hU
    (fun w hwU hw v => by
      change |scalarDifferential (I := I) S s w v| ≤
        2 * CStar * (S.scalar s w * Real.sqrt (S.scalar s w)) *
          Real.sqrt ((S.base.metric s).inner w v v)
      exact hgrad w hwU hw v)
    hz hy

end ScalarBoundP6L

end

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
