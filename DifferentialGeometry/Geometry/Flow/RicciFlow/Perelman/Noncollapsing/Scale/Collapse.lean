module

public import DifferentialGeometry.Geometry.Comparison.Volume.SmallBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Noncollapsing.Defs
public import DifferentialGeometry.Geometry.Comparison.Volume.DyadicBall
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison

@[expose] public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall

noncomputable section

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric Set MeasureTheory
open scoped _root_.Manifold ContDiff ENNReal _root_.Bundle

open DifferentialGeometry.Analysis.Integration.Measure.Family

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}



variable {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
variable {time : Analysis.TimeInterval.RealTimeInterval.FlowTime D}

def shrink (B : FlowMetricBall S time) (q : ℝ) (hq : 0 < q) :
    FlowMetricBall S time where
  center := B.center
  radius := q * B.radius
  radius_pos := mul_pos hq B.radius_pos

def dyadic (B : FlowMetricBall S time) (j : ℕ) : FlowMetricBall S time :=
  B.shrink ((1 / 2 : ℝ) ^ j) (by positivity)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I 1 M] in
@[simp] theorem dyadic_radius (B : FlowMetricBall S time) (j : ℕ) :
    (B.dyadic j).radius = (1 / 2 : ℝ) ^ j * B.radius := rfl

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I 1 M] in
theorem dyadic_succ_radius (B : FlowMetricBall S time) (j : ℕ) :
    (B.dyadic (j + 1)).radius = (B.dyadic j).radius / 2 := by
  simp only [dyadic_radius, pow_succ]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I 1 M] in
theorem shrink_setAt
    (B : FlowMetricBall S time) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (t : ℝ) :
    (B.shrink q hq).setAt t ⊆ B.setAt t := by
  intro x hx
  have hqr : q * B.radius ≤ B.radius := by
    nlinarith [B.radius_pos]
  exact lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hqr)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I 1 M] in
theorem shrink_nested
    (B : FlowMetricBall S time) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (B.shrink q hq).Nested B :=
  shrink_setAt B hq hq1 time

omit [SigmaCompactSpace M] in
theorem shrink_rm
    (B : FlowMetricBall S time) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hB : B.IsRmControlled) :
    (B.shrink q hq).IsRmControlled := by
  have hq0 : 0 ≤ q := hq.le
  have hqr0 : 0 ≤ q * B.radius := mul_nonneg hq0 B.radius_pos.le
  have hqr : q * B.radius ≤ B.radius := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq1 B.radius_pos.le
  have hsq : (q * B.radius) ^ 2 ≤ B.radius ^ 2 := by
    exact pow_le_pow_left₀ hqr0 hqr 2
  constructor
  · intro t ht
    apply hB.1
    constructor
    · exact le_trans (by nlinarith : (time : ℝ) - B.radius ^ 2 ≤
          (time : ℝ) - (q * B.radius) ^ 2) ht.1
    · exact ht.2
  · intro t ht x hx
    have ht' : t ∈ Set.Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) := by
      constructor
      · exact le_trans (by nlinarith : (time : ℝ) - B.radius ^ 2 ≤
            (time : ℝ) - (q * B.radius) ^ 2) ht.1
      · exact ht.2
    have hx' : x ∈ B.setAt t := shrink_setAt B hq hq1 t hx
    have hcurv := hB.2 t ht' x hx'
    have hrpow : (q * B.radius) ^ 4 ≤ B.radius ^ 4 := by
      exact pow_le_pow_left₀ hqr0 hqr 4
    have hRm0 : 0 ≤ rmNormSq S t x := by
      exact normSq0S_nonneg (I := I) (S.metric t) x 4 (S.rm04 t x)
    exact (mul_le_mul_of_nonneg_right hrpow hRm0).trans hcurv

theorem exists_coll_scale
    [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless]
    [T2Space (TangentBundle I M)] [T3Space M] [ConnectedSpace M]
    [CompactSpace M]
    (B : FlowMetricBall S time) (hB : B.IsRmControlled) :
    ∃ B' : FlowMetricBall S time,
      B'.Nested B ∧ B'.radius ≤ B.radius ∧ B'.IsRmControlled ∧
      B'.volume.toReal / B'.radius ^ Module.finrank ℝ E ≤
        B.volume.toReal / B.radius ^ Module.finrank ℝ E ∧
      B'.volume.toReal < (2 : ℝ) ^ (Module.finrank ℝ E + 1) *
        (volumeMeasureOn (I := I) (M := M) (S.family D) time
          {x : M | DifferentialGeometry.riemannianEDistOf
            (I := I) (S.metric (time : ℝ)) B'.center x <
              ENNReal.ofReal (B'.radius / 2)}).toReal := by
  let n : ℕ := Module.finrank ℝ E
  let g : SmoothRiemannianMetric I M := S.metric (time : ℝ)
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let mu : Measure M := volumeMeasureOn (I := I) (M := M) (S.family D) time
  let p : M := B.center
  let r : ℝ := B.radius
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := fun x =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := fun y : M => TangentSpace I y) x
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := fun x =>
    Bundle.instInnerProductSpaceReal (E := fun y : M => TangentSpace I y) x
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := inferInstance
  have hball : ∀ s : ℝ, Metric.eball p (ENNReal.ofReal s) =
      {x : M | riemannianEDistOf g p x < ENNReal.ofReal s} := by
    intro s
    ext x
    simp only [Metric.mem_eball]
    change Manifold.riemannianEDist I x p < ENNReal.ofReal s ↔
      Manifold.riemannianEDist I p x < ENNReal.ofReal s
    rw [Manifold.riemannianEDist_comm]
  have : IsFiniteMeasure mu :=
    DifferentialGeometry.Analysis.Integration.Measure.Family.volumeMeasureOn_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) (S.family D) time
  obtain ⟨ε, ρ, hε, hρ, hvol⟩ :=
    DifferentialGeometry.Geometry.Comparison.Volume.exists_edist_vol
      (I := I) (g := g) p
  have hr : 0 < r := by simpa only [r] using B.radius_pos
  have ha_tend : Filter.Tendsto (fun j : ℕ => r / (2 : ℝ) ^ j) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) := by
      simpa only [one_div] using
        tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa only [div_eq_mul_inv, inv_pow, mul_comm, mul_zero] using hpow.mul_const r
  have ha_small : ∀ᶠ j : ℕ in Filter.atTop, r / (2 : ℝ) ^ j ≤ ρ := by
    filter_upwards [ha_tend.eventually_lt_const hρ] with j hj
    exact hj.le
  have hlowW : ∀ᶠ j : ℕ in Filter.atTop,
      ε * (r / (2 : ℝ) ^ j) ^ n ≤
        (mu (Metric.eball p (ENNReal.ofReal (r / (2 : ℝ) ^ j)))).toReal := by
    filter_upwards [ha_small] with j hj
    have hjpos : 0 < r / (2 : ℝ) ^ j := div_pos hr (pow_pos (by norm_num) j)
    have h := hvol (r / (2 : ℝ) ^ j) hjpos hj
    rw [hball]
    simpa only [n, g, mu, p, volumeMeasureOn_eq_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using h
  obtain ⟨j, hjbase, hjdrop⟩ :=
    DifferentialGeometry.Geometry.Comparison.Volume.exists_dyadic_ball_volume_drop
      mu p hr n
      ⟨ε, hε, hlowW⟩
  have hrad : ∀ k : ℕ, (B.dyadic k).radius = r / (2 : ℝ) ^ k := by
    intro k
    simp only [dyadic_radius, r, div_eq_mul_inv, one_mul, inv_pow, mul_comm]
  have hvol : ∀ k : ℕ, (B.dyadic k).volume =
      mu (Metric.eball p (ENNReal.ofReal (r / (2 : ℝ) ^ k))) := by
    intro k
    simp only [FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt, mu,
      dyadic, shrink, p, g, hball, r, div_eq_mul_inv, one_mul, inv_pow, mul_comm]
  have hvolB : B.volume = mu (Metric.eball p (ENNReal.ofReal r)) := by
    simp only [FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt, mu,
      p, g, hball, r]
  have hjbase' : (B.dyadic j).volume.toReal / (B.dyadic j).radius ^ n ≤
      B.volume.toReal / B.radius ^ n := by
    rw [hvol j, hvolB, hrad j]
    simpa only [n, r] using hjbase
  have hjdrop' : (B.dyadic j).volume.toReal <
      (2 : ℝ) ^ (n + 1) * (B.dyadic (j + 1)).volume.toReal := by
    rw [hvol j, hvol (j + 1)]
    simpa only [n] using hjdrop
  refine ⟨B.dyadic j, ?_, ?_, ?_, ?_, ?_⟩
  · apply shrink_nested B (by positivity)
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · rw [dyadic_radius]
    exact mul_le_of_le_one_left B.radius_pos.le
      (pow_le_one₀ (by norm_num) (by norm_num))
  · exact shrink_rm B (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) hB
  · exact hjbase'
  · rw [show (B.dyadic j).radius / 2 = r / (2 : ℝ) ^ (j + 1) by
      rw [hrad j]
      field_simp
      ring]
    change (B.dyadic j).volume.toReal <
      (2 : ℝ) ^ (n + 1) *
        (volumeMeasureOn (I := I) (M := M) (S.family D) time
          {x : M | riemannianEDistOf g p x <
            ENNReal.ofReal (r / (2 : ℝ) ^ (j + 1))}).toReal
    rw [← hball (r / (2 : ℝ) ^ (j + 1))]
    rw [← hvol (j + 1)]
    exact hjdrop'



end

end DifferentialGeometry.RicciFlow.Noncollapsing.FlowMetricBall
