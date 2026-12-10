module

public import DifferentialGeometry.Geometry.Neck.StandardCap.Distance
public import DifferentialGeometry.Geometry.Metric.InterpolationNorm

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] [T2Space M] in
theorem SmoothRiemannianMetric.convexComb_inner_lower
    (g h : SmoothRiemannianMetric I M)
    (chi : M → ℝ) (hchi : ContMDiff I 𝓘(ℝ, ℝ) ∞ chi)
    (hchi01 : ∀ x, chi x ∈ Set.Icc 0 1) {eps : ℝ}
    (hlower : ∀ (x : M) (v : TangentSpace I x), eps * h.inner x v v ≤ g.inner x v v)
    (x : M) (v : TangentSpace I x) :
    min eps 1 * h.inner x v v ≤ (g.convexComb h chi hchi hchi01).inner x v v := by
  have hnonneg : 0 ≤ h.inner x v v := metric_inner_self_nonneg h x v
  have hχ := hchi01 x
  have hleft : min eps 1 * h.inner x v v ≤ eps * h.inner x v v :=
    mul_le_mul_of_nonneg_right (min_le_left eps 1) hnonneg
  have hright : min eps 1 * h.inner x v v ≤ 1 * h.inner x v v :=
    mul_le_mul_of_nonneg_right (min_le_right eps 1) hnonneg
  rw [convexComb_inner]
  simp only [smul_eq_mul]
  calc
    min eps 1 * h.inner x v v =
        chi x * (min eps 1 * h.inner x v v) +
          (1 - chi x) * (min eps 1 * h.inner x v v) := by ring
    _ ≤ chi x * (eps * h.inner x v v) + (1 - chi x) * (1 * h.inner x v v) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hleft hχ.1)
        (mul_le_mul_of_nonneg_left hright (sub_nonneg.mpr hχ.2))
    _ ≤ chi x * g.inner x v v + (1 - chi x) * h.inner x v v := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hlower x v) hχ.1)
        (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using le_refl (h.inner x v v))
          (sub_nonneg.mpr hχ.2))

theorem SmoothRiemannianMetric.metricTruncation_complete
    (g h : SmoothRiemannianMetric I M)
    (chi : M → ℝ) (hchi : ContMDiff I 𝓘(ℝ, ℝ) ∞ chi)
    (hchi01 : ∀ x, chi x ∈ Set.Icc 0 1)
    (hcomplete : RiemannianMetricComplete h) {eps : ℝ} (heps : 0 < eps)
    (hlower : ∀ (x : M) (v : TangentSpace I x), eps * h.inner x v v ≤ g.inner x v v) :
    RiemannianMetricComplete (g.convexComb h chi hchi hchi01) := by
  apply RiemannianMetricComplete.of_lower hcomplete (lt_min heps zero_lt_one)
  intro x v
  exact SmoothRiemannianMetric.convexComb_inner_lower g h chi hchi hchi01 hlower x v
end DifferentialGeometry

namespace DifferentialGeometry.Geometry.Neck.StandardCap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

open DifferentialGeometry.Geometry.Metric.Convergence

theorem exists_uniform_metricDerivNorm_convexComb_bound
    (h : SmoothRiemannianMetric I M) (k : ℕ) {K : Set M} (hK : IsCompact K)
    (chi : M → ℝ) (hchi : ContMDiff I 𝓘(ℝ, ℝ) ∞ chi)
    (hchi01 : ∀ x, chi x ∈ Set.Icc 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : SmoothRiemannianMetric I M) {B : ℝ}, 0 ≤ B →
      (∀ j ≤ k, ∀ x ∈ K, metricDerivNorm j g h h x ≤ B) →
      ∀ j ≤ k, ∀ x ∈ K,
        metricDerivNorm j (g.convexComb h chi hchi hchi01) h h x ≤ C * B := by
  obtain ⟨C, hC, hbound⟩ := DifferentialGeometry.Geometry.Metric.exists_metricDerivENormSupOn_conformal_convexComb_bound
    h h (fun _ => 0) contMDiff_const chi hchi hchi01 hK k
  refine ⟨C, hC, ?_⟩
  intro g B hB hg j hj x hx
  have hscale : scaleMetric 1 zero_lt_one h = h := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    simp only [scaleMetric_inner, one_mul]
  have hbase := hbound g 1 zero_lt_one
  rw [hscale, DifferentialGeometry.Geometry.Metric.conformalMetricOfContDiff_zero, DifferentialGeometry.Geometry.Metric.conformalMetricOfContDiff_zero,
    sub_self, abs_zero, ENNReal.ofReal_zero, add_zero] at hbase
  have hsup : DifferentialGeometry.Geometry.Metric.metricDerivENormSupOn K k g h h ≤ ENNReal.ofReal B :=
    (DifferentialGeometry.Geometry.Metric.metricDerivENormSupOn_le_iff _ _ _ _ _ _).mpr
      (fun i hi y hy => ENNReal.ofReal_le_ofReal (hg i hi y hy))
  have hsup' : DifferentialGeometry.Geometry.Metric.metricDerivENormSupOn K k (g.convexComb h chi hchi hchi01) h h ≤
      ENNReal.ofReal (C * B) := by
    calc
      _ ≤ ENNReal.ofReal C * DifferentialGeometry.Geometry.Metric.metricDerivENormSupOn K k g h h := hbase
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal B := by
        exact mul_le_mul' le_rfl hsup
      _ = ENNReal.ofReal (C * B) := (ENNReal.ofReal_mul hC.le).symm
  have hp := (DifferentialGeometry.Geometry.Metric.ofReal_metricDerivNorm_le_sup K k
    (g.convexComb h chi hchi hchi01) h h hj hx).trans hsup'
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le hB)).mp hp

end DifferentialGeometry.Geometry.Neck.StandardCap

namespace DifferentialGeometry.Geometry.Neck.StandardCap

abbrev Truncation.E3 := EuclideanSpace ℝ (Fin 3)

def truncationCutoff (R : ℝ) (x : Truncation.E3) : ℝ :=
  1 - Real.smoothTransition (‖x‖ - (R - 2))

theorem truncationCutoff_mem (R : ℝ) (x : Truncation.E3) :
    truncationCutoff R x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
  · exact sub_le_self _ (Real.smoothTransition.nonneg _)

theorem truncationCutoff_eq_one (R : ℝ) {x : Truncation.E3} (hx : ‖x‖ ≤ R - 2) :
    truncationCutoff R x = 1 := by
  rw [truncationCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx), sub_zero]

theorem truncationCutoff_eq_zero (R : ℝ) {x : Truncation.E3} (hx : R - 1 ≤ ‖x‖) :
    truncationCutoff R x = 0 := by
  rw [truncationCutoff, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem truncationCutoff_contMDiff (R : ℝ) (hR : 2 < R) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (truncationCutoff R) := by
  apply ContDiff.contMDiff
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Truncation.E3 => (1 : ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0 : Truncation.E3)‖ < R - 2 by simpa using sub_pos.mpr hR)] with y hy
    exact truncationCutoff_eq_one R hy.le
  · exact contDiffAt_const.sub
      (Real.smoothTransition.contDiff.contDiffAt.comp x
        ((contDiffAt_norm ℝ hx).sub contDiffAt_const))

def metricTruncation (g : SmoothRiemannianMetric (𝓡 3) Truncation.E3) (R : ℝ) (hR : 2 < R) :
    SmoothRiemannianMetric (𝓡 3) Truncation.E3 :=
  g.convexComb metric (truncationCutoff R) (truncationCutoff_contMDiff R hR)
    (truncationCutoff_mem R)

theorem metricTruncation_inner (g : SmoothRiemannianMetric (𝓡 3) Truncation.E3)
    (R : ℝ) (hR : 2 < R) (x : Truncation.E3) (v w : TangentSpace (𝓡 3) x) :
    (metricTruncation g R hR).inner x v w =
      truncationCutoff R x * g.inner x v w +
        (1 - truncationCutoff R x) * metric.inner x v w := by
  exact convexComb_inner _ _ _ _ _ _ _ _

theorem metricTruncation_inner_core (g : SmoothRiemannianMetric (𝓡 3) Truncation.E3)
    (R : ℝ) (hR : 2 < R) {x : Truncation.E3} (hx : ‖x‖ ≤ R - 2)
    (v w : TangentSpace (𝓡 3) x) :
    (metricTruncation g R hR).inner x v w = g.inner x v w := by
  rw [metricTruncation_inner, truncationCutoff_eq_one R hx]
  ring

theorem metricTruncation_inner_end (g : SmoothRiemannianMetric (𝓡 3) Truncation.E3)
    (R : ℝ) (hR : 2 < R) {x : Truncation.E3} (hx : R - 1 ≤ ‖x‖)
    (v w : TangentSpace (𝓡 3) x) :
    (metricTruncation g R hR).inner x v w = metric.inner x v w := by
  rw [metricTruncation_inner, truncationCutoff_eq_zero R hx]
  ring

theorem metricTruncation_lower (g : SmoothRiemannianMetric (𝓡 3) Truncation.E3)
    (R : ℝ) (hR : 2 < R) (ell : ℝ)
    (hlower : ∀ (x : Truncation.E3) (v : TangentSpace (𝓡 3) x),
      ell * metric.inner x v v ≤ g.inner x v v)
    (x : Truncation.E3) (v : TangentSpace (𝓡 3) x) :
    min ell 1 * metric.inner x v v ≤ (metricTruncation g R hR).inner x v v :=
  DifferentialGeometry.SmoothRiemannianMetric.convexComb_inner_lower g metric (truncationCutoff R)
    (truncationCutoff_contMDiff R hR) (truncationCutoff_mem R) hlower x v

theorem metricTruncation_complete (g : SmoothRiemannianMetric (𝓡 3) Truncation.E3)
    (R : ℝ) (hR : 2 < R) (ell : ℝ) (hell : 0 < ell)
    (hlower : ∀ (x : Truncation.E3) (v : TangentSpace (𝓡 3) x),
      ell * metric.inner x v v ≤ g.inner x v v) :
    RiemannianMetricComplete (metricTruncation g R hR) :=
  DifferentialGeometry.SmoothRiemannianMetric.metricTruncation_complete g metric
    (truncationCutoff R) (truncationCutoff_contMDiff R hR) (truncationCutoff_mem R)
    metric_complete hell hlower

end DifferentialGeometry.Geometry.Neck.StandardCap
