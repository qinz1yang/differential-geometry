module

public import DifferentialGeometry.Geometry.Comparison.LocalDistanceComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Parabolic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Noncollapsing.VolumeDistortion
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Perelman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.isKappaNoncollapsed_of_forall_time_lt
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} (hS : IsSolutionOn (I := I) S D)
    (hreg : interior D.carrier ⊆ D.regular) {κ ρ : ℝ} {T : D.FlowTime}
    (hlt : ∀ (t : D.FlowTime) (B : Noncollapsing.FlowMetricBall S t), (t : ℝ) < T → B.radius ≤ ρ →
      B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed κ)
    (B : Noncollapsing.FlowMetricBall S T) (hρ : B.radius ≤ ρ) (hB : B.IsParabolicallyRmControlled) :
    B.IsKappaNoncollapsed κ := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  set t₀ : ℝ := (T : ℝ)
  set r : ℝ := B.radius
  set x : M := B.center
  set n : ℕ := Module.finrank ℝ E
  have hr : 0 < r := B.radius_pos
  obtain ⟨hwin, hcurv⟩ := hB
  have hslabreg : Ioo (t₀ - r ^ 2) t₀ ⊆ D.regular := fun u hu =>
    hreg (interior_mono hwin (by rw [interior_Icc]; exact hu))
  set V : Set M := riemannianBallOf (S.metric t₀) x r
  have hVmeas : MeasurableSet V :=
    (isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (S.metric t₀) x)
      continuous_const).measurableSet
  have htI : t₀ ∈ Icc (t₀ - r ^ 2) t₀ := ⟨sub_le_self _ (sq_nonneg r), le_rfl⟩
  have hkey : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      0 < κ ∧ ENNReal.ofReal (κ * (Real.exp (-((n : ℝ) ^ 2 / r ^ 2 * (r ^ 2 * δ ^ 2))) *
        (r * (1 - δ))) ^ n * Real.exp (-((n : ℝ) ^ 3 / r ^ 2 * (r ^ 2 * δ ^ 2)))) ≤
        B.volume := by
    intro δ hδ hδ2
    set s : ℝ := t₀ - r ^ 2 * δ ^ 2 with hsdef
    have hrδ : 0 < r ^ 2 * δ ^ 2 := by positivity
    have hδ1 : δ ^ 2 ≤ 1 := by nlinarith only [hδ, hδ2]
    have hsI : s ∈ Icc (t₀ - r ^ 2) t₀ :=
      ⟨sub_le_sub_left (mul_le_of_le_one_right (sq_nonneg r) hδ1) t₀,
        sub_le_self _ hrδ.le⟩
    have hsT : s < t₀ := sub_lt_self _ hrδ
    have habs1 : |t₀ - s| = r ^ 2 * δ ^ 2 := by
      rw [hsdef, sub_sub_cancel, abs_of_pos hrδ]
    have habs2 : |s - t₀| = r ^ 2 * δ ^ 2 := by rw [abs_sub_comm]; exact habs1
    set a : ℝ := (n : ℝ) ^ 2 / r ^ 2 * (r ^ 2 * δ ^ 2)
    set b : ℝ := (n : ℝ) ^ 3 / r ^ 2 * (r ^ 2 * δ ^ 2)
    set c : ℝ := Real.exp (-a) with hcdef
    set R : ℝ := r * (1 - δ)
    set r' : ℝ := c * R
    have ha : 0 ≤ a := by positivity
    have hc : 0 < c := Real.exp_pos _
    have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    have hR : 0 < R := mul_pos hr (by linarith only [hδ2])
    have hRr : R < r := mul_lt_of_lt_one_right hr (sub_lt_self _ hδ)
    have hr' : 0 < r' := mul_pos hc hR
    have hr'R : r' ≤ R := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hR.le
    have hsub : riemannianBallOf (S.metric s) x r' ⊆ V := by
      intro y hy
      have hbound : ∀ z : M, riemannianEDistOf (S.metric t₀) x z ≤ ENNReal.ofReal R →
          ∀ v : TangentSpace I z,
            c ^ 2 * (S.metric t₀).inner z v v ≤ (S.metric s).inner z v v := by
        intro z hz v
        have hzV : z ∈ V := lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hRr)
        have hcmp := Noncollapsing.inner_le_exp_mul_inner_of_rmNormSq_le hS hr hwin hslabreg
          (fun u hu => hcurv u hu z hzV) htI hsI v
        rw [habs1] at hcmp
        have hc2 : c ^ 2 * Real.exp (2 * a) = 1 := by
          rw [hcdef, sq, ← Real.exp_add, ← Real.exp_add]
          ring_nf
          exact Real.exp_zero
        calc
          c ^ 2 * (S.metric t₀).inner z v v ≤
              c ^ 2 * (Real.exp (2 * a) * (S.metric s).inner z v v) :=
            mul_le_mul_of_nonneg_left hcmp (by positivity)
          _ = (S.metric s).inner z v v := by rw [← mul_assoc, hc2, one_mul]
      have hdist := DifferentialGeometry.Geometry.Comparison.riemannianEDistOf_le_of_metric_lower_on_ball
        (S.metric t₀) (S.metric s) x y hc hbound hy
      have hlt' : (riemannianEDistOf (S.metric s) x y).toReal < c * R :=
        ENNReal.toReal_lt_of_lt_ofReal hy
      have hdiv : (riemannianEDistOf (S.metric s) x y).toReal / c < r := by
        rw [div_lt_iff₀ hc]
        simpa only [mul_comm] using hlt'.trans (mul_lt_mul_of_pos_left hRr hc)
      exact lt_of_le_of_lt hdist ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hdiv)
    let s' : D.FlowTime := ⟨s, hwin hsI⟩
    let B' : Noncollapsing.FlowMetricBall S s' := ⟨x, r', hr'⟩
    have hwin' : Icc (s - r' ^ 2) s ⊆ Icc (t₀ - r ^ 2) t₀ := by
      intro u hu
      refine ⟨?_, hu.2.trans hsI.2⟩
      have h1 : r' ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr'.le hr'R 2
      have h2 : 0 ≤ r ^ 2 * (δ * (1 - δ)) :=
        mul_nonneg (sq_nonneg r) (mul_nonneg hδ.le (by linarith only [hδ2]))
      have hleft : t₀ - r ^ 2 ≤ s - r' ^ 2 := by
        dsimp only [s, R] at h1 ⊢
        nlinarith only [h1, h2]
      exact hleft.trans hu.1
    have hB' : B'.IsParabolicallyRmControlled := by
      refine ⟨hwin'.trans hwin, fun u hu y hy => ?_⟩
      have h1 := hcurv u (hwin' hu) y (hsub hy)
      have hr4 : r' ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ hr'.le (hr'R.trans hRr.le) 4
      change r' ^ 4 * Noncollapsing.FlowMetricBall.rmNormSq S u y ≤ 1
      rcases le_or_gt (Noncollapsing.FlowMetricBall.rmNormSq S u y) 0 with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr'.le 4) h).trans zero_le_one
      · exact (mul_le_mul_of_nonneg_right hr4 h.le).trans h1
    obtain ⟨hκ, hvol⟩ := hlt s' B' hsT ((hr'R.trans hRr.le).trans hρ) hB'
    have hvolcmp := Noncollapsing.riemannianVolumeMeasure_le_exp_mul_of_rmNormSq_le hS hr hwin hslabreg hVmeas
      (fun u hu y hy => hcurv u hu y hy) (subset_refl V) hsI htI
    rw [habs2] at hvolcmp
    have hmono : B'.volume ≤ riemannianVolumeMeasure I M (S.metric s) V :=
      measure_mono hsub
    have hchain : ENNReal.ofReal κ * ENNReal.ofReal r' ^ n ≤
        ENNReal.ofReal (Real.exp b) * B.volume :=
      hvol.trans (hmono.trans hvolcmp)
    refine ⟨hκ, ?_⟩
    calc
      ENNReal.ofReal (κ * r' ^ n * Real.exp (-b)) =
          ENNReal.ofReal (Real.exp (-b)) * (ENNReal.ofReal κ * ENNReal.ofReal r' ^ n) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hκ.le,
          ENNReal.ofReal_pow hr'.le, mul_comm]
      _ ≤ ENNReal.ofReal (Real.exp (-b)) * (ENNReal.ofReal (Real.exp b) * B.volume) :=
        mul_le_mul' le_rfl hchain
      _ = B.volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  let f : ℝ → ℝ := fun δ => κ * (Real.exp (-((n : ℝ) ^ 2 / r ^ 2 * (r ^ 2 * δ ^ 2))) *
    (r * (1 - δ))) ^ n * Real.exp (-((n : ℝ) ^ 3 / r ^ 2 * (r ^ 2 * δ ^ 2)))
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = κ * r ^ n := by simp [f]
  have hδ : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) / 2) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 : ℝ)
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (f (1 / ((k : ℝ) + 1) / 2))) atTop
      (𝓝 (ENNReal.ofReal (κ * r ^ n))) := by
    have h := (hf.tendsto 0).comp hδ
    rw [hf0] at h
    exact (ENNReal.continuous_ofReal.tendsto _).comp h
  have hδpos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) / 2 := fun k => by positivity
  have hδle : ∀ k : ℕ, 1 / ((k : ℝ) + 1) / 2 ≤ 1 / 2 := fun k => by
    have h : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith only [k.cast_nonneg (α := ℝ)]
    linarith only [h]
  have hκ : 0 < κ := (hkey (1 / 2) (by norm_num) le_rfl).1
  refine ⟨hκ, ?_⟩
  have hle := le_of_tendsto' hlim (fun k => (hkey _ (hδpos k) (hδle k)).2)
  rwa [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow hr.le] at hle

theorem parabolicallyKappaNoncollapsedBelowScale_of_forall_time_lt
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} (hS : IsSolutionOn (I := I) S D)
    (hreg : interior D.carrier ⊆ D.regular) {κ ρ T : ℝ} (hρ : 0 < ρ)
    (hT : D.carrier ⊆ Iic T)
    (hlt : ∀ (t : D.FlowTime) (B : Noncollapsing.FlowMetricBall S t), (t : ℝ) < T → B.radius ≤ ρ →
      B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed κ) :
    ParabolicallyKappaNoncollapsedBelowScale S D κ ρ := by
  refine ⟨hρ, fun t B hr hB => ?_⟩
  rcases (show (t : ℝ) ≤ T from hT t.2).lt_or_eq with ht | ht
  · exact hlt t B ht hr hB
  · exact B.isKappaNoncollapsed_of_forall_time_lt hS hreg
      (fun t' B' ht' => hlt t' B' (ht ▸ ht')) hr hB

end DifferentialGeometry.RicciFlow.Perelman
