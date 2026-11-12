module

public import DifferentialGeometry.Geometry.Comparison.MetricDistanceTransfer
public import DifferentialGeometry.Geometry.Metric.Distance.Ball

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

omit [FiniteDimensional ℝ E] in
theorem image_ball_subset_ball_of_metric_upper
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric I M)
    (F : PartialDiffeomorph I I N M ∞) (p : N) {R L : ℝ} (hL : 0 < L)
    (hsource : riemannianBallOf h p R ⊆ F.source)
    (hupper : ∀ y ∈ riemannianBallOf h p R, ∀ v : TangentSpace I y,
      g.inner (F y) (mfderiv I I F y v) (mfderiv I I F y v) ≤
        L ^ 2 * h.inner y v v) :
    F '' riemannianBallOf h p R ⊆ riemannianBallOf g (F p) (L * R) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨gamma, hstart, hend, hgamma, hlen⟩ := exists_lt_of_edistOf_lt h hy
  have hstay : ∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ riemannianBallOf h p R := by
    intro s hs
    have hd := edistOf_le_metricPathELength h hs.1
      (hgamma.mono (Icc_subset_Icc le_rfl hs.2))
    rw [hstart] at hd
    exact (hd.trans (metricPathELength_mono h gamma le_rfl hs.2)).trans_lt hlen
  have hFgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (F ∘ gamma) (Icc 0 1) :=
    (F.contMDiffOn_toFun.of_le (by simp)).comp hgamma
      (fun s hs => hsource (hstay s hs))
  have hlength := metricPathELength_map_le h g (F : N → M) hL.le hgamma
    (fun s hs => F.mdifferentiableAt (by simp) (hsource (hstay s ⟨hs.1.le, hs.2.le⟩)))
    (fun s hs => hupper (gamma s) (hstay s ⟨hs.1.le, hs.2.le⟩))
  have hd := edistOf_le_metricPathELength g (by norm_num : (0 : ℝ) ≤ 1) hFgamma
  simp only [Function.comp_apply, hstart, hend] at hd
  change riemannianEDistOf g (F p) (F y) < ENNReal.ofReal (L * R)
  calc
    _ ≤ ENNReal.ofReal L * metricPathELength h gamma 0 1 := hd.trans hlength
    _ < ENNReal.ofReal L * ENNReal.ofReal R :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_ne_zero_iff.mpr hL)
        ENNReal.ofReal_ne_top hlen
    _ = _ := (ENNReal.ofReal_mul hL.le).symm

end DifferentialGeometry.Geometry.Metric

end
