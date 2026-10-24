import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceRicciAlgebra
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Analysis.TimeInterval
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import DifferentialGeometry.Geometry.Operator.Family.Basic
import DifferentialGeometry.Geometry.Operator.Gradient.Basic
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

noncomputable section

open Bundle Filter MeasureTheory
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

section SurfaceEvolution

variable [I.Boundaryless]

omit [CompactSpace M] in
theorem surfaceScalar_hasDerivAt
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank Real E = 2) {t : Real} (ht : t ∈ D.regular) (x : M) :
    HasDerivAt (fun s => S.scalar s x)
      (ΔG (I := I) (S.family.metric t) ⟨S.scalar t, scalarSmoothOfSolution S t⟩ x +
        (S.scalar t x) ^ 2) t := by
  have he : HasDerivAt (fun s => S.scalar s x)
      (laplacianAt (I := I) (flowG S) t (S.scalar t) x +
        2 * normSq0S (I := I) (S.family.metric t) x 2 (S.ricci t x)) t :=
    ((scalar_curvature_evolution S hS) (⟨t, ht⟩ : D.RegularTime) x).hasDerivAt
      (D.regular_mem_nhds ht)
  have hlap : laplacianAt (I := I) (flowG S) t (S.scalar t) x =
      ΔG (I := I) (S.family.metric t) ⟨S.scalar t, scalarSmoothOfSolution S t⟩ x :=
    laplacianAt_eq_delta (I := I) (flowG S) t (scalarSmoothOfSolution S t) rfl x
  have hricci : S.ricci t x = metricRicciAt (I := I) (S.family.metric t) x := by
    simpa only [SolutionOn.ricci, SolutionOn.family, SolutionFamily.ricciAt] using
      SolutionFamily.ricci_apply S.base t x
  have hreaction :
      2 * normSq0S (I := I) (S.family.metric t) x 2 (S.ricci t x) =
        (S.scalar t x) ^ 2 := by
    rw [hricci]
    exact two_mul_metricRicci_normSq_eq_scalar_sq_of_finrank_two
      (S.family.metric t) hdim x
  exact he.congr_deriv (congrArg₂ (fun a b : Real => a + b) hlap hreaction)

omit [CompactSpace M] [I.Boundaryless] in
theorem surfaceDerivative_log_smooth
    (g : SmoothRiemannianMetric I M)
    (hpositive : ∀ x : M, 0 < metricScalarAt (I := I) g x) :
    ContMDiff I 𝓘(Real, Real) ∞ (fun x : M => Real.log (metricScalarAt (I := I) g x)) := by
  intro x
  exact (Real.contDiffAt_log.2 (hpositive x).ne').comp_contMDiffAt
    (x := x) ((metricScalar_smooth g) x)

theorem surfaceDerivative_log_green
    (g : SmoothRiemannianMetric I M)
    (hpositive : ∀ x : M, 0 < metricScalarAt (I := I) g x) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let R := fun x : M => metricScalarAt (I := I) g x
    (∫ x, Real.log (R x) * ΔG (I := I) g ⟨R, metricScalar_smooth g⟩ x ∂μ) =
      -(∫ x, normGradSqFun (I := I) g R x / R x ∂μ) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let R := fun x : M => metricScalarAt (I := I) g x
  have hlog := surfaceDerivative_log_smooth g hpositive
  have hg := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    (I := I) g hlog (metricScalar_smooth g) (HasCompactSupport.of_compactSpace _)
  have hpair :
      (∫ x, g.inner x (gradFun (I := I) g (fun y => Real.log (R y)) x)
        (gradFun (I := I) g R x) ∂μ) =
      ∫ x, normGradSqFun (I := I) g R x / R x ∂μ := by
    apply integral_congr_ae
    refine Eventually.of_forall (fun x => ?_)
    have hgrad : gradFun (I := I) g (fun y => Real.log (R y)) x =
        (R x)⁻¹ • gradFun (I := I) g R x := by
      simpa only [gradient_eq_gradFun] using gradientFun_log (I := I) g
        ((metricScalar_smooth g).mdifferentiableAt (by decide)) (hpositive x)
    change g.inner x (gradFun (I := I) g (fun y => Real.log (R y)) x)
        (gradFun (I := I) g R x) = normGradSqFun (I := I) g R x / R x
    rw [hgrad]
    simp only [map_smul, smul_apply, smul_eq_mul,
      normGradSqFun_def, div_eq_mul_inv]
    ring
  change (∫ x, g.inner x (gradFun (I := I) g (fun y => Real.log (R y)) x)
      (gradFun (I := I) g R x) ∂μ) =
    -(∫ x, Real.log (R x) * ΔG (I := I) g ⟨R, metricScalar_smooth g⟩ x ∂μ) at hg
  rw [hpair] at hg
  change (∫ x, Real.log (R x) * ΔG (I := I) g ⟨R, metricScalar_smooth g⟩ x ∂μ) =
    -(∫ x, normGradSqFun (I := I) g R x / R x ∂μ)
  linarith

end SurfaceEvolution

section StaticEntropyAlgebra

variable [Nonempty M]

omit [CompleteSpace E] [IsManifold I 1 M] in
theorem surfaceDerivative_area_positive
    (g : SmoothRiemannianMetric I M) : 0 < surfaceArea g := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let volumeFinite : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let volumePositive : μ.IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  exact measureReal_univ_pos

end StaticEntropyAlgebra

section EntropyDerivative

variable [I.Boundaryless] [Nonempty M]

end EntropyDerivative

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
