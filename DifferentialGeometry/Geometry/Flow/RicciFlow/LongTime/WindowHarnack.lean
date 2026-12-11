module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingMaximalWindow
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CurvatureOperatorStability
public import DifferentialGeometry.Analysis.Asymptotics.SqrtStepBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.WindowDrift

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open Perelman.CanonicalNeighborhood in
theorem scalar_shift_mul_le_of_window_harnack
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {T : ℝ} (hT : 0 < T)
    {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M}
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩))
    (hcomplete : ∀ t ∈ Ioo (-T) 0, RiemannianMetricComplete (G t))
    (hcone : ∀ t ∈ Ioo (-T) 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (hbd : ∀ a b : ℝ, Icc a b ⊆ Ioo (-T) 0 → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : P.M,
      metricScalarAt (G t) x ≤ C)
    {t₁ t₂ : ℝ} (h₁ : -T < t₁) (h12 : t₁ ≤ t₂) (h₂ : t₂ ≤ 0) (x : P.M) :
    (t₁ + T) * metricScalarAt (G t₁) x ≤ (t₂ + T) * metricScalarAt (G t₂) x := by
  have : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 P.M := inferInstance
  let D : Analysis.TimeInterval.RealTimeInterval := Analysis.TimeInterval.RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M) := { metric := G }
  have hreg : D.regular = Ioo (-T) 0 := rfl
  have hcurv : ∀ a b : ℝ, Icc a b ⊆ D.regular →
      ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ y : P.M,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) y 4 (S.rm04 t y) ≤ C := by
    intro a b hab
    obtain ⟨C, hC⟩ := hbd a b (by simpa only [hreg] using hab)
    refine ⟨3 * C ^ 2, fun t ht y => ?_⟩
    have htr : t ∈ Ioo (-T) 0 := by simpa only [hreg] using hab ht
    have hnn : curvatureOperatorLowerBoundAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) y
        ⟨S.rm04 t y, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) y⟩ 0 := by
      intro n c v w
      have h := (mem_algebraicCurvatureOperatorNonnegativeCone.mp (hcone t htr y)) n c v w
      rw [zero_mul, add_zero]
      exact h
    have hsq := sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S (by simp) t y hnn
    have hR0 : 0 ≤ metricScalarAt (G t) y :=
      metricScalarAt_nonnegative_of_curvatureOperator_nonnegative (G t) y (hcone t htr y)
    have hRC : metricScalarAt (G t) y ≤ C := hC t ht y
    have hnorm0 : 0 ≤ Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S t y :=
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) y 4 (S.rm04 t y)
    have hscal : S.scalar t y = metricScalarAt (G t) y := rfl
    rw [hscal] at hsq
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq2 : Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S t y ≤
        (Real.sqrt 3 * metricScalarAt (G t) y) ^ 2 := by
      calc Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S t y
          = (Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S t y)) ^ 2 :=
            (Real.sq_sqrt hnorm0).symm
        _ ≤ (Real.sqrt 3 * metricScalarAt (G t) y) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    have hfin : (Real.sqrt 3 * metricScalarAt (G t) y) ^ 2 ≤ 3 * C ^ 2 := by
      rw [mul_pow, h3]
      have : metricScalarAt (G t) y ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hR0 hRC 2
      linarith
    exact hsq2.trans hfin
  have hcompS : ∀ t ∈ D.regular, RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) :=
    fun t ht => hcomplete t (by simpa only [hreg] using ht)
  have hconeS : ∀ t ∈ D.regular, ∀ y : P.M,
      metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M) (S.metric t) y ∈
        algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M) :=
    fun t ht y => hcone t (by simpa only [hreg] using ht) y
  have hinterior : ∀ s : ℝ, t₁ ≤ s → s < 0 →
      (t₁ + T) * metricScalarAt (G t₁) x ≤ (s + T) * metricScalarAt (G s) x := by
    intro s h1s hs0
    have hshift : ∀ a : ℝ, -T < a → a < t₁ →
        (t₁ - a) * metricScalarAt (G t₁) x ≤ (s - a) * metricScalarAt (G s) x := by
      intro a ha hat
      have hregA : Icc a s ⊆ D.regular := by
        intro r hr
        rw [hreg]
        exact ⟨ha.trans_le hr.1, hr.2.trans_lt hs0⟩
      have hmono := hamilton_scalar_clock_monotoneOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S hGsol hcompS hcurv hconeS
        hat hregA x
      exact hmono ⟨le_rfl, h1s⟩ ⟨h1s, le_rfl⟩ h1s
    have hleft : Tendsto (fun a : ℝ => (t₁ - a) * metricScalarAt (G t₁) x)
        (𝓝[>] (-T)) (𝓝 ((t₁ + T) * metricScalarAt (G t₁) x)) := by
      have hc : Continuous (fun a : ℝ => (t₁ - a) * metricScalarAt (G t₁) x) :=
        (continuous_const.sub continuous_id).mul continuous_const
      simpa only [sub_neg_eq_add] using (hc.continuousAt (x := -T)).continuousWithinAt.tendsto
    have hright : Tendsto (fun a : ℝ => (s - a) * metricScalarAt (G s) x)
        (𝓝[>] (-T)) (𝓝 ((s + T) * metricScalarAt (G s) x)) := by
      have hc : Continuous (fun a : ℝ => (s - a) * metricScalarAt (G s) x) :=
        (continuous_const.sub continuous_id).mul continuous_const
      simpa only [sub_neg_eq_add] using (hc.continuousAt (x := -T)).continuousWithinAt.tendsto
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h₁)]
      with a ha hat
    exact hshift a ha hat
  rcases h₂.lt_or_eq with h2lt | h2eq
  · exact hinterior t₂ h12 h2lt
  · subst h2eq
    rcases h12.lt_or_eq with h1lt | h1eq
    · have hcont : ContinuousOn (fun s : ℝ => metricScalarAt (G s) x) (Ioc (-T) 0) := by
        have hmap : Continuous (fun s : ℝ => (s, x)) := continuous_id.prodMk continuous_const
        have h := hGsol.scalarCont.comp hmap.continuousOn
          (fun s (hs : s ∈ Ioc (-T) (0 : ℝ)) => ⟨hs, mem_univ x⟩)
        exact h
      have hcw : ContinuousWithinAt (fun s : ℝ => metricScalarAt (G s) x) (Ioo (-T) 0) 0 :=
        (hcont 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩).mono Ioo_subset_Ioc_self
      have hlim : Tendsto (fun s : ℝ => (s + T) * metricScalarAt (G s) x)
          (𝓝[<] (0 : ℝ)) (𝓝 ((0 + T) * metricScalarAt (G 0) x)) := by
        have ht1 : Tendsto (fun s : ℝ => metricScalarAt (G s) x) (𝓝[<] (0 : ℝ))
            (𝓝 (metricScalarAt (G 0) x)) := by
          have h := hcw.tendsto
          rwa [nhdsWithin_Ioo_eq_nhdsLT (neg_lt_zero.mpr hT)] at h
        have ht2 : Tendsto (fun s : ℝ => s + T) (𝓝[<] (0 : ℝ)) (𝓝 (0 + T)) :=
          ((continuous_id.add continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
        exact ht2.mul ht1
      apply ge_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1lt)]
        with s hs0 hs1
      exact hinterior s hs1.le hs0
    · subst h1eq
      exact le_rfl

theorem scalar_le_div_of_window_harnack
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {T : ℝ} (hT : 0 < T)
    {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M}
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩))
    (hcomplete : ∀ t ∈ Ioo (-T) 0, RiemannianMetricComplete (G t))
    (hcone : ∀ t ∈ Ioo (-T) 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (hbd : ∀ a b : ℝ, Icc a b ⊆ Ioo (-T) 0 → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : P.M,
      metricScalarAt (G t) x ≤ C)
    {t : ℝ} (ht : t ∈ Ioc (-T) 0) (x : P.M) :
    metricScalarAt (G t) x ≤ T * metricScalarAt (G 0) x / (t + T) := by
  have hpos : 0 < t + T := by linarith [ht.1]
  have h := scalar_shift_mul_le_of_window_harnack hT hGsol hcomplete hcone hbd
    ht.1 ht.2 le_rfl x
  rw [zero_add] at h
  rw [le_div_iff₀ hpos]
  linarith

theorem neg_scalar_div_le_deriv_of_window_harnack
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {T : ℝ} (hT : 0 < T)
    {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M}
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩))
    (hcomplete : ∀ t ∈ Ioo (-T) 0, RiemannianMetricComplete (G t))
    (hcone : ∀ t ∈ Ioo (-T) 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (hbd : ∀ a b : ℝ, Icc a b ⊆ Ioo (-T) 0 → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : P.M,
      metricScalarAt (G t) x ≤ C)
    {t : ℝ} (ht : t ∈ Ioo (-T) 0) (x : P.M) :
    -metricScalarAt (G t) x / (t + T) ≤ deriv (fun s : ℝ => metricScalarAt (G s) x) t := by
  have : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 P.M := inferInstance
  have hpos : 0 < t + T := by linarith [ht.1]
  let D : Analysis.TimeInterval.RealTimeInterval := Analysis.TimeInterval.RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩
  have hreg : D.regular = Ioo (-T) 0 := rfl
  have hdiff : HasDerivAt (fun s : ℝ => metricScalarAt (G s) x)
      (deriv (fun s : ℝ => metricScalarAt (G s) x) t) t := by
    have htr : t ∈ D.regular := by rw [hreg]; exact ht
    exact ((hGsol.scalarTime (K := D.carrier) (D.regular_subset htr) (fun _ hs => hs) x
      ).differentiableAt (D.regular_mem_nhds htr)).hasDerivAt
  have hφ : HasDerivAt (fun s : ℝ => (s + T) * metricScalarAt (G s) x)
      (1 * metricScalarAt (G t) x + (t + T) * deriv (fun s : ℝ => metricScalarAt (G s) x) t) t :=
    ((hasDerivAt_id t).add_const T).mul hdiff
  have hmono : MonotoneOn (fun s : ℝ => (s + T) * metricScalarAt (G s) x) (Ioo (-T) 0) := by
    intro a ha b hb hab
    exact scalar_shift_mul_le_of_window_harnack hT hGsol hcomplete hcone hbd
      ha.1 hab hb.2.le x
  have hφnonneg : 0 ≤ 1 * metricScalarAt (G t) x +
      (t + T) * deriv (fun s : ℝ => metricScalarAt (G s) x) t := by
    apply ge_of_tendsto hφ.tendsto_slope_zero_right
    have hneg : 0 < -t := neg_pos.mpr ht.2
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hneg)]
      with h (hh : 0 < h) (hh' : h < -t)
    have hmem : t + h ∈ Ioo (-T) 0 := ⟨by linarith [ht.1], by linarith⟩
    have hle := hmono ht hmem (by linarith)
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr hle)
  rw [div_le_iff₀ hpos]
  linarith

theorem edist_step_of_window_harnack
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {T : ℝ} (hT : 0 < T)
    {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M}
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩))
    (hcomplete : ∀ t ∈ Ioc (-T) 0, RiemannianMetricComplete (G t))
    (hcone : ∀ t ∈ Ioo (-T) 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    {K : ℝ} (hK : 0 < K)
    (hRK : ∀ t ∈ Ioo (-T) 0, ∀ x : P.M, metricScalarAt (G t) x ≤ K / (t + T))
    {a b : ℝ} (ha : -T < a) (hab : a ≤ b) (hb : b ≤ 0) (h4 : b + T ≤ 4 * (a + T))
    (p x : P.M) (hfin : riemannianEDistOf (G b) p x ≠ ⊤) :
    (∀ s ∈ Icc a b, riemannianEDistOf (G s) p x ≠ ⊤) ∧
      riemannianEDistOf (G a) p x ≤ riemannianEDistOf (G b) p x +
        ENNReal.ofReal (24 * Real.sqrt K * (Real.sqrt (b + T) - Real.sqrt (a + T))) := by
  have hcompl : ∀ s ∈ Icc a b, RiemannianMetricComplete (G s) :=
    fun s hs => hcomplete s ⟨ha.trans_le hs.1, hs.2.trans hb⟩
  have hRic : ∀ s ∈ Ioo a b, ∀ z : P.M, ∀ ξ : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      ricciTensor (G s) z ξ ξ ≤ (3 * K / (s + T)) * (G s).inner z ξ ξ := by
    intro s hs z ξ
    have hsreg : s ∈ Ioo (-T) 0 := ⟨ha.trans hs.1, hs.2.trans_le hb⟩
    have hsp : 0 < s + T := by linarith [hs.1]
    have hup := metricRicciAt_le_half_scalar_mul_inner_of_curvatureOperator_nonnegative
      (G s) z (hcone s hsreg z) ξ
    rw [metricRicciAt_apply_eq_ricciTensor] at hup
    have hg : 0 ≤ (G s).inner z ξ ξ := metric_inner_self_nonneg (G s) z ξ
    have hhalf : metricScalarAt (G s) z / 2 ≤ K / (2 * (s + T)) := by
      calc metricScalarAt (G s) z / 2 ≤ (K / (s + T)) / 2 :=
            div_le_div_of_nonneg_right (hRK s hsreg z) (by norm_num)
        _ = K / (2 * (s + T)) := by
            field_simp [hsp.ne']
    have hcoef : metricScalarAt (G s) z / 2 ≤ 3 * K / (s + T) := by
      refine hhalf.trans ?_
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * (s + T)) hsp).mpr
      nlinarith [hK.le]
    exact hup.trans (mul_le_mul_of_nonneg_right hcoef hg)
  exact DifferentialGeometry.RicciFlow.edist_le_add_of_ricci_upper_bound_on_window
    hT hK hGsol ha hab hb h4 hcompl hRic p x hfin

theorem edist_le_add_of_window_harnack
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {T : ℝ} (hT : 0 < T)
    {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M}
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩))
    (hcomplete : ∀ t ∈ Ioc (-T) 0, RiemannianMetricComplete (G t))
    (hcone : ∀ t ∈ Ioo (-T) 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    {K : ℝ} (hK : 0 < K)
    (hRK : ∀ t ∈ Ioo (-T) 0, ∀ x : P.M, metricScalarAt (G t) x ≤ K / (t + T))
    (p x : P.M) (hfin : riemannianEDistOf (G 0) p x ≠ ⊤) {t : ℝ} (ht : t ∈ Ioc (-T) 0) :
    riemannianEDistOf (G t) p x ≤ riemannianEDistOf (G 0) p x +
      ENNReal.ofReal (24 * Real.sqrt K * Real.sqrt T) := by
  have hstep : ∀ a b : ℝ, -T < a → a ≤ b → b ≤ 0 → b + T ≤ 4 * (a + T) →
      riemannianEDistOf (G a) p x ≤ riemannianEDistOf (G b) p x +
        ENNReal.ofReal
          (24 * Real.sqrt K * (Real.sqrt (b + T) - Real.sqrt (a + T))) := by
    intro a b ha hab hb h4
    by_cases hfb : riemannianEDistOf (G b) p x = ⊤
    · simp [hfb]
    · exact (edist_step_of_window_harnack hT hGsol hcomplete hcone hK hRK
        ha hab hb h4 p x hfb).2
  exact DifferentialGeometry.Analysis.le_add_of_local_sqrt_step_bound
    hT hK.le hstep ht hfin

theorem harnack_window_limit
    {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), TopologicalSpace.Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    (F : Convergence.PointedRiemannianConvergenceMaps X P f) (Cd : Convergence.MetricConvergenceData F)
    (hcan : ∀ n, Cd.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hPc : MetricComplete P) (hconn : ConnectedSpace P.M) {V : ℕ → TopologicalSpace.Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} (hVF : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j)
    {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (φ k j hj)}
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    (hWF : ∀ k, ∀ᶠ j in atTop, ((W k (f j) : Set (X.obj (f j)).M)) ⊆ F.target j)
    {T : ℝ} (hT : 0 < T) {c τ : ℕ → ℝ} (hτ : ∀ k, 0 < τ k) (hcτ : ∀ k, c k < τ k)
    (hcmono : Monotone c) (hcT : ∀ s ∈ Ioc (-T) 0, ∃ k, -c k < s)
    {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M} (hG0 : G 0 = P.metric)
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-c k) 0,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ metric := h k n } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W k n)) (Analysis.TimeInterval.RealTimeInterval.closed (-τ k) 0 (neg_nonpos.mpr (hτ k).le)))
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-c k) 0, ∀ x : W k n,
      curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x)))
    (hLip : ∀ k p : ℕ, ∃ L : ℝ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-c k) 0,
      ∀ σ' ∈ Icc (-c k) 0,
        ∀ z : W k n, (z : (X.obj n).M) ∈
            riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 2 : ℕ) : ℝ) →
          ∀ a : ℕ, a ≤ p → DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a (h k n σ) (h k n σ') (h k n 0) z ≤ L * |σ - σ'|)
    {E : ℕ → Set ℝ} {ζ : ℕ → ℝ} (hζ : Tendsto ζ atTop (𝓝 0))
    (hE : ∀ n, (E n \ Icc (-(ζ n)) 0).Finite)
    {eps qW C2 qD Ctime κ : ℝ} (heps : eps ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u}) (hC2 : 1 ≤ C2)
    (hκ : 0 < κ)
    (hW : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-c k) 0, s ∉ E n → ∀ z : W k n,
      (z : (X.obj n).M) ∈
        riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
      qW < metricScalarAt (h k n s) z →
      Nonempty (Geometry.Neck.SpatialNeck (h k n s) eps z) ∨
        (∃ w : W k n, Nonempty (Geometry.Neck.SpatialNeck (h k n s) eps w) ∧
          metricScalarAt (h k n s) z ≤ C2 * metricScalarAt (h k n s) w ∧
          metricScalarAt (h k n s) w ≤ C2 * metricScalarAt (h k n s) z ∧
          riemannianEDistOf (h k n s) z w <
            ENNReal.ofReal (C2 / Real.sqrt (metricScalarAt (h k n s) z))) ∨
        IsCompact (connectedComponent z))
    (hderiv : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Ioo (-τ k) 0, s ∉ E n →
      ∀ z : W k n, qD < metricScalarAt (h k n s) z →
        |derivWithin (fun v => metricScalarAt (h k n v) z) (Iic s) s| ≤
          Ctime * metricScalarAt (h k n s) z ^ 2)
    (hpar : (∀ t ∈ Ioc (-T) 0, RiemannianMetricComplete (G t)) →
      Perelman.ParabolicallyKappaNoncollapsedBelowScale ({ metric := G } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩) κ 1)
    (happrox : ∀ A Dd : ℝ, ∃ C : ℝ, ∀ k : ℕ, ∀ τ ∈ Icc (-c k) 0, τ < 0 → ∀ᶠ n in atTop,
      ∀ z x : W k n, metricScalarAt (h k n τ) z ≤ A →
        riemannianEDistOf (h k n τ) z x < ENNReal.ofReal Dd →
        metricScalarAt (h k n τ) x ≤ C) :
    ∃ C : ℝ, (∀ t ∈ Ioc (-T) 0, ∀ x : P.M, metricScalarAt (G t) x ≤ C) ∧
      (∀ t₁ t₂ : ℝ, -T < t₁ → t₁ ≤ t₂ → t₂ ≤ 0 → ∀ x : P.M,
        (t₁ + T) * metricScalarAt (G t₁) x ≤ (t₂ + T) * metricScalarAt (G t₂) x) ∧
      (∀ t ∈ Ioc (-T) 0, ∀ x : P.M,
        metricScalarAt (G t) x ≤ T * metricScalarAt (G 0) x / (t + T)) ∧
      (∀ t ∈ Ioo (-T) 0, ∀ x : P.M,
        -metricScalarAt (G t) x / (t + T) ≤ deriv (fun s : ℝ => metricScalarAt (G s) x) t) := by
  obtain ⟨C, hC⟩ := Surgery.Topology.exists_uniform_scalar_bound_of_local_flow_limit_on_window hf F Cd hcan hPc
    hconn hV hVF hφF hWF hT hτ hcτ hcmono hcT hG0 hGsol hψ hconv hsol hQ hPhi hpinch hLip hζ hE
    heps hC2 hκ hW hderiv hpar happrox
  obtain ⟨hVmono, hVcover⟩ := Geometry.Metric.monotone_and_cover_of_riemannianBallOf_eq hconn hV
  have hcone := DifferentialGeometry.Geometry.Compactness.CheegerGromov.curvatureOperator_nonnegative_of_local_pinching_limit_on_window hf hVmono hVcover
    hcmono hcT hψ hconv hQ hPhi hpinch
  have hcompl0 : RiemannianMetricComplete (G 0) := by
    rw [hG0]
    exact ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete P hPc⟩
  have hcomplete : ∀ t ∈ Ioc (-T) 0, RiemannianMetricComplete (G t) := fun t ht =>
    complete_at_earlier_time_of_ricci_nonnegative
      ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) hGsol
      (a := t) (b := 0) (fun r hr => ⟨ht.1.trans_le hr.1, hr.2⟩)
      (fun r hr => ⟨ht.1.trans hr.1, hr.2⟩)
      (fun r hr x v => metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
        (G r) x (hcone r ⟨ht.1.trans hr.1, hr.2.le⟩ x) v) hcompl0 ⟨le_rfl, ht.2⟩
  have hcompI : ∀ t ∈ Ioo (-T) 0, RiemannianMetricComplete (G t) :=
    fun t ht => hcomplete t (Ioo_subset_Ioc_self ht)
  have hconeI : ∀ t ∈ Ioo (-T) 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone :=
    fun t ht x => hcone t (Ioo_subset_Ioc_self ht) x
  have hbd : ∀ a b : ℝ, Icc a b ⊆ Ioo (-T) 0 → ∃ C' : ℝ, ∀ t ∈ Icc a b, ∀ x : P.M,
      metricScalarAt (G t) x ≤ C' :=
    fun a b hab => ⟨C, fun t ht x => hC t (Ioo_subset_Ioc_self (hab ht)) x⟩
  exact ⟨C, hC,
    fun t₁ t₂ h₁ h12 h₂ x =>
      scalar_shift_mul_le_of_window_harnack hT hGsol hcompI hconeI hbd h₁ h12 h₂ x,
    fun t ht x => scalar_le_div_of_window_harnack hT hGsol hcompI hconeI hbd ht x,
    fun t ht x => neg_scalar_div_le_deriv_of_window_harnack hT hGsol hcompI hconeI hbd ht x⟩

theorem drift_window_limit
    {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), TopologicalSpace.Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    (F : Convergence.PointedRiemannianConvergenceMaps X P f) (Cd : Convergence.MetricConvergenceData F)
    (hcan : ∀ n, Cd.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hPc : MetricComplete P) (hconn : ConnectedSpace P.M) {V : ℕ → TopologicalSpace.Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} (hVF : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j)
    {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (φ k j hj)}
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    (hWF : ∀ k, ∀ᶠ j in atTop, ((W k (f j) : Set (X.obj (f j)).M)) ⊆ F.target j)
    {T : ℝ} (hT : 0 < T) {c τ : ℕ → ℝ} (hτ : ∀ k, 0 < τ k) (hcτ : ∀ k, c k < τ k)
    (hcmono : Monotone c) (hcT : ∀ s ∈ Ioc (-T) 0, ∃ k, -c k < s)
    {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M} (hG0 : G 0 = P.metric)
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-c k) 0,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ metric := h k n } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W k n)) (Analysis.TimeInterval.RealTimeInterval.closed (-τ k) 0 (neg_nonpos.mpr (hτ k).le)))
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-c k) 0, ∀ x : W k n,
      curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x)))
    (hLip : ∀ k p : ℕ, ∃ L : ℝ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-c k) 0,
      ∀ σ' ∈ Icc (-c k) 0,
        ∀ z : W k n, (z : (X.obj n).M) ∈
            riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 2 : ℕ) : ℝ) →
          ∀ a : ℕ, a ≤ p → DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a (h k n σ) (h k n σ') (h k n 0) z ≤ L * |σ - σ'|)
    {E : ℕ → Set ℝ} {ζ : ℕ → ℝ} (hζ : Tendsto ζ atTop (𝓝 0))
    (hE : ∀ n, (E n \ Icc (-(ζ n)) 0).Finite)
    {eps qW C2 qD Ctime κ : ℝ} (heps : eps ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u}) (hC2 : 1 ≤ C2)
    (hκ : 0 < κ)
    (hW : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-c k) 0, s ∉ E n → ∀ z : W k n,
      (z : (X.obj n).M) ∈
        riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
      qW < metricScalarAt (h k n s) z →
      Nonempty (Geometry.Neck.SpatialNeck (h k n s) eps z) ∨
        (∃ w : W k n, Nonempty (Geometry.Neck.SpatialNeck (h k n s) eps w) ∧
          metricScalarAt (h k n s) z ≤ C2 * metricScalarAt (h k n s) w ∧
          metricScalarAt (h k n s) w ≤ C2 * metricScalarAt (h k n s) z ∧
          riemannianEDistOf (h k n s) z w <
            ENNReal.ofReal (C2 / Real.sqrt (metricScalarAt (h k n s) z))) ∨
        IsCompact (connectedComponent z))
    (hderiv : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Ioo (-τ k) 0, s ∉ E n →
      ∀ z : W k n, qD < metricScalarAt (h k n s) z →
        |derivWithin (fun v => metricScalarAt (h k n v) z) (Iic s) s| ≤
          Ctime * metricScalarAt (h k n s) z ^ 2)
    (hpar : (∀ t ∈ Ioc (-T) 0, RiemannianMetricComplete (G t)) →
      Perelman.ParabolicallyKappaNoncollapsedBelowScale ({ metric := G } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩) κ 1)
    (happrox : ∀ A Dd : ℝ, ∃ C : ℝ, ∀ k : ℕ, ∀ τ ∈ Icc (-c k) 0, τ < 0 → ∀ᶠ n in atTop,
      ∀ z x : W k n, metricScalarAt (h k n τ) z ≤ A →
        riemannianEDistOf (h k n τ) z x < ENNReal.ofReal Dd →
        metricScalarAt (h k n τ) x ≤ C) :
    ∃ C : ℝ, (∀ t ∈ Ioc (-T) 0, ∀ x : P.M, metricScalarAt (G t) x ≤ C) ∧
      ∀ p x : P.M, riemannianEDistOf (G 0) p x ≠ ⊤ → ∀ t ∈ Ioc (-T) 0,
        riemannianEDistOf (G t) p x ≤ riemannianEDistOf (G 0) p x +
          ENNReal.ofReal (24 * Real.sqrt (T * max C 1) * Real.sqrt T) := by
  obtain ⟨C, hC, -, hdiv, -⟩ := harnack_window_limit
    (X := X) (P := P) (W := W) (h := h) (f := f) (V := V) (N := N) (φ := φ) (hφ := hφ)
    (T := T) (c := c) (τ := τ) (G := G) (ψ := ψ) (Q := Q) (Phi := Phi) (E := E) (ζ := ζ)
    (eps := eps) (qW := qW) (C2 := C2) (qD := qD) (Ctime := Ctime) (κ := κ)
    hf F Cd hcan hPc hconn hV hVF hφF hWF hT hτ hcτ hcmono hcT hG0 hGsol hψ hconv hsol hQ
    hPhi hpinch hLip hζ hE heps hC2 hκ hW hderiv hpar happrox
  obtain ⟨hVmono, hVcover⟩ := Geometry.Metric.monotone_and_cover_of_riemannianBallOf_eq hconn hV
  have hcone : ∀ t ∈ Ioc (-T) 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.curvatureOperator_nonnegative_of_local_pinching_limit_on_window hf hVmono hVcover
      hcmono hcT hψ hconv hQ hPhi hpinch
  have hcompl0 : RiemannianMetricComplete (G 0) :=
    hG0.symm ▸ ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete P hPc⟩
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M) := { metric := G }
  have hcomplete : ∀ t ∈ Ioc (-T) 0, RiemannianMetricComplete (G t) := fun t ht =>
    complete_at_earlier_time_of_ricci_nonnegative S hGsol
      (a := t) (b := 0) (fun r hr => ⟨ht.1.trans_le hr.1, hr.2⟩)
      (fun r hr => ⟨ht.1.trans hr.1, hr.2⟩)
      (fun r hr x v => metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
        (G r) x (hcone r ⟨ht.1.trans hr.1, hr.2.le⟩ x) v) hcompl0 ⟨le_rfl, ht.2⟩
  have hconeI : ∀ t ∈ Ioo (-T) 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone :=
    fun t ht x => hcone t (Ioo_subset_Ioc_self ht) x
  have hK : 0 < T * max C 1 := mul_pos hT (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hRK : ∀ t ∈ Ioo (-T) 0, ∀ x : P.M,
      metricScalarAt (G t) x ≤ T * max C 1 / (t + T) := by
    intro t ht x
    have htT : 0 < t + T := by simpa only [sub_neg_eq_add] using sub_pos.mpr ht.1
    refine (hdiv t (Ioo_subset_Ioc_self ht) x).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hT.le) htT.le)
    exact (hC 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩ x).trans (le_max_left _ _)
  exact ⟨C, hC, fun p x hfin t ht =>
    edist_le_add_of_window_harnack (P := P) (T := T) (G := G) (K := T * max C 1)
      hT hGsol hcomplete hconeI hK hRK p x hfin ht⟩

end DifferentialGeometry.RicciFlow.LongTime
