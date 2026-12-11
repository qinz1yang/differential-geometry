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

theorem _root_.DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall.volume_ge_of_isKappaNoncollapsed_at_earlier_time
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} (hS : IsSolutionOn (I := I) S D)
    (hreg : interior D.carrier ⊆ D.regular) {κ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    {T : D.FlowTime} (B : Noncollapsing.FlowMetricBall S T) (hB : B.IsParabolicallyRmControlled)
    (hlt : ∀ (t : D.FlowTime) (B' : Noncollapsing.FlowMetricBall S t),
      (t : ℝ) = (T : ℝ) - B.radius ^ 2 * δ ^ 2 → B'.center = B.center →
      B'.radius ≤ B.radius → B'.IsParabolicallyRmControlled → B'.IsKappaNoncollapsed κ) :
    0 < κ ∧ ENNReal.ofReal (κ * (Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 / B.radius ^ 2 *
        (B.radius ^ 2 * δ ^ 2))) * (B.radius * (1 - δ))) ^ Module.finrank ℝ E *
        Real.exp (-((Module.finrank ℝ E : ℝ) ^ 3 / B.radius ^ 2 * (B.radius ^ 2 * δ ^ 2)))) ≤
      B.volume := by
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
  have htI : t₀ ∈ Icc (t₀ - r ^ 2) t₀ := ⟨sub_le_self t₀ (sq_nonneg r), le_rfl⟩
  set s : ℝ := t₀ - r ^ 2 * δ ^ 2 with hsdef
  have hrδ : 0 < r ^ 2 * δ ^ 2 := by positivity
  have hδ1 : δ ^ 2 ≤ 1 := by nlinarith only [hδ, hδ2]
  have hsI : s ∈ Icc (t₀ - r ^ 2) t₀ :=
    ⟨sub_le_sub_left (mul_le_of_le_one_right (sq_nonneg r) hδ1) t₀,
      sub_le_self t₀ hrδ.le⟩
  have hsT : s < t₀ := sub_lt_self t₀ hrδ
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
  have hRr : R < r := by nlinarith only [hr, hδ]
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
      exact hlt'.trans (by simpa only [mul_comm] using mul_lt_mul_of_pos_left hRr hc)
    exact lt_of_le_of_lt hdist ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hdiv)
  let s' : D.FlowTime := ⟨s, hwin hsI⟩
  let B' : Noncollapsing.FlowMetricBall S s' := ⟨x, r', hr'⟩
  have hwin' : Icc (s - r' ^ 2) s ⊆ Icc (t₀ - r ^ 2) t₀ := by
    intro u hu
    refine ⟨?_, hu.2.trans hsI.2⟩
    have h1 : r' ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr'.le hr'R 2
    have h2 : 0 ≤ r ^ 2 * (δ * (1 - δ)) :=
      mul_nonneg (sq_nonneg r) (mul_nonneg hδ.le (by linarith only [hδ2]))
    nlinarith only [hu.1, h1, h2]
  have hB' : B'.IsParabolicallyRmControlled := by
    refine ⟨hwin'.trans hwin, fun u hu y hy => ?_⟩
    have h1 := hcurv u (hwin' hu) y (hsub hy)
    have hr4 : r' ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ hr'.le (hr'R.trans hRr.le) 4
    change r' ^ 4 * Noncollapsing.FlowMetricBall.rmNormSq S u y ≤ 1
    rcases le_or_gt (Noncollapsing.FlowMetricBall.rmNormSq S u y) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr'.le 4) h).trans zero_le_one
    · exact (mul_le_mul_of_nonneg_right hr4 h.le).trans h1
  obtain ⟨hκ, hvol⟩ := hlt s' B' rfl rfl (hr'R.trans hRr.le) hB'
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

end DifferentialGeometry.RicciFlow.Perelman
