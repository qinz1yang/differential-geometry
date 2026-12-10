module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve
public import DifferentialGeometry.Geometry.Geodesic.Equation.ProjectionDerivative
public import DifferentialGeometry.Geometry.Geodesic.Local

public section

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Geodesic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_geodesic_with_initial_chart_velocity_at
    (g : SmoothRiemannianMetric I M) (p q : M)
    (hq : q ∈ (chartAt H p).source) (w : E) :
    ∃ γ : ℝ → M, γ 0 = q ∧ Equation.IsGeodesicAt (I := I) g γ 0 ∧
      deriv ((extChartAt I p) ∘ γ) 0 = w := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let v : TangentSpace I q := (trivializationAt E (TangentSpace I) p).symmL ℝ q w
  obtain ⟨γ, f, hfzero, hγf, hγzero, hf, hγ⟩ :=
    Local.exists_geodesic_with_initial_velocity_at g q v
  have hvel : (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) = v := by
    have hh := Equation.IsMIntegralCurveAt.mfderiv_proj_one hf (by rw [hfzero]; exact mem_chart_source H q)
    rw [hγf]
    exact hh.trans (congrArg (fun z : TangentBundle I M => (z.snd : E)) hfzero)
  refine ⟨γ, hγzero, hγ, ?_⟩
  have hrep := Connection.ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
    ((DifferentialGeometry.Geometry.contMDiffAt_of_isGeodesicAt hγ).mdifferentiableAt
      (by simp)) p (by rwa [hγzero])
  change (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ 0)
    (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) = deriv ((extChartAt I p) ∘ γ) 0 at hrep
  rw [hvel, hγzero] at hrep
  have hbase : q ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hq
  exact hrep.symm.trans
    ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt_symmL
      (R := ℝ) hbase w)

end DifferentialGeometry.Geometry.Geodesic
