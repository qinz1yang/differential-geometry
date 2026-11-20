module

public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Analysis.InnerProductSpace.OneAddInner

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold Topology ContDiff ENNReal NNReal Matrix BigOperators

namespace DifferentialGeometry
namespace SmoothRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma metric_inner_smul_self
    (g : SmoothRiemannianMetric I M) (x : M) (c : Real)
    (v : TangentSpace I x) :
    g.inner x (c • v) (c • v) = c ^ 2 * g.inner x v v := by
  rw [(g.inner x).map_smul, smul_apply,
    (g.inner x v).map_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma metric_inner_cauchy_schwarz_sq
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    (g.inner x v w) ^ 2 ≤ g.inner x v v * g.inner x w w := by
  let : InnerProductSpace.Core ℝ (TangentSpace I x) :=
    g.toRiemannianMetric.toCore x
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℝ)
    (F := TangentSpace I x) v w
  rw [Real.norm_eq_abs, Real.norm_eq_abs, RCLike.re_to_real,
    RCLike.re_to_real] at h
  change |g.inner x v w| * |g.inner x w v| ≤
    g.inner x v v * g.inner x w w at h
  rw [g.symm x w v] at h
  rwa [← sq_abs, sq]

lemma abs_metric_inner_le_sqrt_metric_quadratic
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    |g.inner x v w| ≤ Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by
  have ha_nn : 0 ≤ g.inner x v v := metric_inner_self_nonneg (I := I) (M := M) g x v
  have hb_nn : 0 ≤ g.inner x w w := metric_inner_self_nonneg (I := I) (M := M) g x w
  have hCS_sq := _root_.DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq (I := I) (M := M) g x v w
  have h_abs_sq : |g.inner x v w| ^ 2 ≤ g.inner x v v * g.inner x w w := by
    rw [sq_abs]; exact hCS_sq
  have hsqrt_mul : Real.sqrt (g.inner x v v * g.inner x w w) =
      Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) :=
    Real.sqrt_mul ha_nn _
  have h_abs_nn : 0 ≤ |g.inner x v w| := abs_nonneg _
  have h_le_sqrt : |g.inner x v w| ≤ Real.sqrt (g.inner x v v * g.inner x w w) := by
    rw [show |g.inner x v w| = Real.sqrt (|g.inner x v w| ^ 2) from
      (Real.sqrt_sq h_abs_nn).symm]
    exact Real.sqrt_le_sqrt h_abs_sq
  rw [hsqrt_mul] at h_le_sqrt
  exact h_le_sqrt

lemma sqrt_inner_sub_lt_of_one_add_inner_lt_finite {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (x : M) {v v' w : TangentSpace I x} {c : ℝ}
    (hv : g.inner x v v = 1) (hv' : g.inner x v' v' = 1) (hw : g.inner x w w = 1)
    (h : 1 + g.inner x v w < c) (h' : 1 + g.inner x v' w < c) :
    Real.sqrt (g.inner x (v - v') (v - v')) < 2 * Real.sqrt (2 * c) := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedAddCommGroup (TangentSpace I x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := fun y : M => TangentSpace I y) x
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    Bundle.instInnerProductSpaceReal (E := fun y : M => TangentSpace I y) x
  have hn (z : TangentSpace I x) (hz : g.inner x z z = 1) : ‖z‖ = 1 := by
    rw [norm_eq_sqrt_real_inner]
    exact (congrArg Real.sqrt hz).trans Real.sqrt_one
  have hk := Analysis.norm_sub_lt_of_one_add_inner_lt (hn v hv) (hn v' hv') (hn w hw) h h'
  rwa [norm_eq_sqrt_real_inner] at hk

lemma gNorm_add_le
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    Real.sqrt (g.inner x (v + w) (v + w)) ≤
      Real.sqrt (g.inner x v v) + Real.sqrt (g.inner x w w) := by
  have hv : 0 ≤ g.inner x v v := metric_inner_self_nonneg (I := I) (M := M) g x v
  have hw : 0 ≤ g.inner x w w := metric_inner_self_nonneg (I := I) (M := M) g x w
  have hvw : g.inner x v w ≤
      Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) :=
    (le_abs_self _).trans
      (abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g x v w)
  have hexpand : g.inner x (v + w) (v + w) =
      g.inner x v v + 2 * g.inner x v w + g.inner x w w := by
    rw [map_add (g.inner x), add_apply,
      map_add (g.inner x v), map_add (g.inner x w), g.symm x w v]
    ring
  have hsum : 0 ≤ Real.sqrt (g.inner x v v) + Real.sqrt (g.inner x w w) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [show Real.sqrt (g.inner x v v) + Real.sqrt (g.inner x w w) =
      Real.sqrt ((Real.sqrt (g.inner x v v) + Real.sqrt (g.inner x w w)) ^ 2) from
    (Real.sqrt_sq hsum).symm]
  refine Real.sqrt_le_sqrt ?_
  rw [hexpand, add_sq, Real.sq_sqrt hv, Real.sq_sqrt hw]
  linarith

noncomputable def metricInnerOpNorm
    (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  letI : NormedAddCommGroup (TangentSpace I x) :=
    DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
  letI : NormedSpace ℝ (TangentSpace I x) :=
    DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
  ContinuousLinearMap.opNorm (g.inner x)

lemma metricInnerOpNorm_nonneg
    (g : SmoothRiemannianMetric I M) (x : M) :
    0 ≤ metricInnerOpNorm (I := I) (M := M) g x := by
  unfold metricInnerOpNorm
  exact ContinuousLinearMap.opNorm_nonneg _

lemma abs_metric_inner_le_metricInnerOpNorm
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    |g.inner x v w| ≤ metricInnerOpNorm (I := I) (M := M) g x * ‖v‖ * ‖w‖ := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
  let : NormedSpace ℝ (TangentSpace I x) :=
    DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
  have h := ContinuousLinearMap.le_opNorm₂ (g.inner x) v w
  change |g.inner x v w| ≤ ContinuousLinearMap.opNorm (g.inner x) * ‖v‖ * ‖w‖
  rwa [Real.norm_eq_abs] at h

end SmoothRiemannianMetric
end DifferentialGeometry

end
