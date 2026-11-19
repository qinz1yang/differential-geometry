module

public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.ScalarSupConvergence
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.RicciFlow

section SolutionScalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M]

theorem SolutionOn.tendsto_scalar_of_metricDerivNormSupOn {D : RealTimeInterval}
    {S₀ : SolutionOn (I := I) (M := M) D} {S : ℕ → SolutionOn (I := I) (M := M) D}
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
      ∀ τ ∈ D.carrier, metricDerivNormSupOn K p ((S n).base.metric τ) (S₀.base.metric τ) R < e)
    {t : ℝ} (ht : t ∈ D.carrier) {x' : ℕ → M} {x : M} (hx' : Tendsto x' atTop (𝓝 x)) :
    Tendsto (fun n => (S n).scalar t (x' n)) atTop (𝓝 (S₀.scalar t x)) :=
  tendsto_metricScalarAt_of_metricDerivNormSupOn
    (fun K hK e he => (hconv K hK 2 e he).mono fun _ hn => hn t ht) hx'

end SolutionScalar

end DifferentialGeometry.RicciFlow

end
