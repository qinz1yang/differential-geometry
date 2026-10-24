import DifferentialGeometry.Geometry.Comparison.HalfSquaredDistance.Gradient
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Field

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry
namespace Geometry
namespace Comparison

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem halfSqDist_eq_half_metric_of_sqrt_inner_eq_edist
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] [T3Space M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    {pt q : M} {v : TangentSpace I q}
    (hlen : Real.sqrt (g.inner q v v) = (riemannianEDist I q pt).toReal) :
    letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
    CenterOfMass.halfSqDist pt q = (1 / 2 : ℝ) * g.inner q v v := by
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hnonneg : 0 ≤ g.inner q v v := gInner_self_nonneg (I := I) g q v
  have hdist : dist q pt = Real.sqrt (g.inner q v v) := by
    rw [HopfRinow.riemMetric_dist_eq (I := I) (M := M) q pt, hlen]
  unfold CenterOfMass.halfSqDist
  rw [hdist, Real.sq_sqrt hnonneg]

theorem halfSqDist_eq_half_metric_of_exp_eq_and_grad_hess
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] [T3Space M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {pt : M} {S : Set M} (hS : IsOpen S) (V : (q : M) → TangentSpace I q)
    (hV : ContMDiffOn I I.tangent ∞
      (fun q : M => (⟨q, V q⟩ : TangentBundle I M)) S)
    (hexp : ∀ q ∈ S, expMapIntrinsic (I := I) g hEnorm q (V q) = pt)
    (hlen : ∀ q ∈ S,
      Real.sqrt (g.inner q (V q) (V q)) = (riemannianEDist I q pt).toReal) :
    letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
    (∀ q ∈ S, CenterOfMass.halfSqDist pt q =
      (1 / 2 : ℝ) * g.inner q (V q) (V q)) ∧
    (∀ q ∈ S, gradientFun (I := I) g (CenterOfMass.halfSqDist pt) q = -V q) ∧
    (∀ q ∈ S, ∀ v w : TangentSpace I q,
      hessFun (I := I) g (CenterOfMass.halfSqDist pt) q v w =
        g.inner q ((LeviCivita (I := I) g).toFun (fun z => -V z) q v) w) := by
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hinner : ContMDiffOn I 𝓘(ℝ) ∞
      (fun z : M => g.inner z (V z) (V z)) S := by
    intro z hz
    exact (CovariantDerivative.metric_inner_contMDiffAt (I := I) g
      (hV.contMDiffAt (hS.mem_nhds hz))
      (hV.contMDiffAt (hS.mem_nhds hz)) le_rfl).contMDiffWithinAt
  have hsmooth : ContMDiffOn I 𝓘(ℝ) ∞ (CenterOfMass.halfSqDist pt) S := by
    have hscaled : ContMDiffOn I 𝓘(ℝ) ∞
        (fun z : M => (1 / 2 : ℝ) * g.inner z (V z) (V z)) S :=
      ContMDiffOn.mul contMDiff_const.contMDiffOn hinner
    exact hscaled.congr (fun z hz =>
      halfSqDist_eq_half_metric_of_sqrt_inner_eq_edist (I := I) g (hlen z hz))
  have hhalf : ∀ q ∈ S, CenterOfMass.halfSqDist pt q =
      (1 / 2 : ℝ) * g.inner q (V q) (V q) :=
    fun q hq => halfSqDist_eq_half_metric_of_sqrt_inner_eq_edist (I := I) g
      (hlen q hq)
  have hgrad : ∀ q ∈ S, gradientFun (I := I) g (CenterOfMass.halfSqDist pt) q = -V q := by
    intro q hq
    have hdiff : MDifferentiableAt I 𝓘(ℝ, ℝ) (CenterOfMass.halfSqDist pt) q :=
      (hsmooth.contMDiffAt (hS.mem_nhds hq)).mdifferentiableAt (by simp)
    exact grad_halfSqDist_min (I := I) g hEnorm q pt (V q) (hexp q hq) (hlen q hq) hdiff
  refine ⟨hhalf, hgrad, ?_⟩
  intro q hq v w
  have hneg_at : MDifferentiableAt I I.tangent (T% (fun z : M => -V z)) q := by
    have hVq : MDifferentiableAt I I.tangent
        (T% (fun z : M => V z)) q :=
      (hV.contMDiffAt (hS.mem_nhds hq)).mdifferentiableAt (by simp)
    exact mdifferentiableAt_neg_section hVq
  have hgrad_eventually :
      (fun z : M => gradientFun (I := I) g (CenterOfMass.halfSqDist pt) z)
        =ᶠ[𝓝 q] (fun z : M => -V z) := by
    filter_upwards [hS.mem_nhds hq] with z hz
    exact hgrad z hz
  have hgrad_total :
      (T% (fun z : M => gradientFun (I := I) g (CenterOfMass.halfSqDist pt) z))
        =ᶠ[𝓝 q] (T% (fun z : M => -V z)) := by
    filter_upwards [hgrad_eventually] with z hz
    change TotalSpace.mk' E z
        (gradientFun (I := I) g (CenterOfMass.halfSqDist pt) z) =
      TotalSpace.mk' E z (-V z)
    rw [hz]
  have hgrad_at := hneg_at.congr_of_eventuallyEq hgrad_total
  have hcov :
      (LeviCivita (I := I) g).toFun
          (fun z => gradientFun (I := I) g (CenterOfMass.halfSqDist pt) z) q =
        (LeviCivita (I := I) g).toFun (fun z => -V z) q :=
    (LeviCivita (I := I) g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hgrad_at hneg_at Filter.univ_mem hgrad_eventually
  rw [hessFun_eq_cov_local (I := I) g hS hsmooth hq v w]
  have hcov' := hcov
  simp only [gradient_eq_gradFun] at hcov'
  rw [hcov']

end Comparison
end Geometry
end DifferentialGeometry
