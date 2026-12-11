module

public import DifferentialGeometry.Geometry.Comparison.Volume.Family.SmallBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Span
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FlowBall.Functional

@[expose] public section

section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman

noncomputable section

open _root_.Bundle MeasureTheory Set
open scoped _root_.Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Entropy

universe u uE uH

variable {M : Type u}
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [T3Space M] [ConnectedSpace M] [CompactSpace M]
variable [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem noncollapse_after
    [T2Space (TangentBundle I M)]
    {omega : Real} (h0omega : 0 < omega)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega))
    (hDim : Module.finrank Real E = 3)
    {a0 a rho : Real} (h0a0 : 0 < a0) (ha0a : a0 < a)
    (hrho : 0 < rho) :
    ∃ kappa : Real, 0 < kappa ∧
      ∀ (t : Analysis.TimeInterval.RealTimeInterval.FlowTime (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega)),
        a ≤ (t : Real) →
        ∀ B : Noncollapsing.FlowMetricBall S t, B.radius ≤ rho → B.IsRmControlled →
          B.IsKappaNoncollapsed kappa := by
  classical
  let tauMax : Real := rho ^ 2 + (omega - a) + 1
  obtain ⟨L, hL⟩ := w_span_uniform (I := I) (M := M) S hS hDim
    (tauMax := tauMax) ha0a
  let kappa : Real :=
    Real.exp (L - collapseWConst (Module.finrank Real E) - 1)
  have hkappa : 0 < kappa := Real.exp_pos _
  refine ⟨kappa, hkappa, ?_⟩
  intro t hta B hBrho hB
  refine ⟨hkappa, ?_⟩
  have htomega : (t : Real) < omega := t.2.2
  let b : Real := ((t : Real) + omega) / 2
  have htb : (t : Real) ≤ b := by
    dsimp only [b]
    linarith
  have hbomega : b < omega := by
    dsimp only [b]
    linarith
  have hab : a ≤ b := hta.trans htb
  have hreg : Set.Icc a0 b ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega).regular := by
    intro s hs
    exact ⟨h0a0.trans_le hs.1, hs.2.trans_lt hbomega⟩
  have htIcc : (t : Real) ∈ Set.Icc a b := ⟨hta, htb⟩
  obtain ⟨B', w, _hnest, hB'radius, _hB'curv, _hnorm,
      hw, hwpos, hwmass, hwupper⟩ :=
    exists_sel_w_bound (I := I) (M := M) B hB
      (δ := 1) (hδ := by norm_num)
  have hB'rho : B'.radius ≤ rho := hB'radius.trans hBrho
  have hB'sq : B'.radius ^ 2 ≤ rho ^ 2 :=
    (sq_le_sq₀ B'.radius_pos.le hrho.le).2 hB'rho
  have htheta : 0 < B'.radius ^ 2 := sq_pos_of_pos B'.radius_pos
  have hbudget : B'.radius ^ 2 + ((t : Real) - a) < tauMax := by
    dsimp only [tauMax]
    linarith [hB'sq, htomega]
  have hwsq : ContMDiff I 𝓘(Real) ∞ (fun x : M => w x * w x) := by
    change ContMDiff I 𝓘(Real) ∞ (w * w)
    exact hw.mul hw
  have hwsq_pos : ∀ x : M, 0 < w x * w x := by
    intro x
    exact mul_pos (hwpos x) (hwpos x)
  have hwsq_mass :
      (∫ x, w x * w x
        ∂(riemannianVolumeMeasure (I := I) (M := M)
          (S.metric (t : Real)))) = 1 := by
    simpa only [pow_two, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using hwmass
  have hwlower :
      L ≤ flowW (I := I) (M := M) S (t : Real) (B'.radius ^ 2)
        (fun x => w x * w x) :=
    hL hab hreg (t : Real) htIcc htheta hbudget hwsq hwsq_pos hwsq_mass
  have hwupper' :
      flowW (I := I) (M := M) S (t : Real) (B'.radius ^ 2)
          (fun x => w x * w x) ≤
        collapseWConst (Module.finrank Real E) +
          Real.log (B.volume.toReal /
            B.radius ^ Module.finrank Real E) + 1 := by
    have hscalar : S.scalar (t : Real) =
        fun x => metricScalarAt (I := I) (M := M) (S.metric (t : Real)) x := by
      funext x
      rfl
    let g := S.metric (t : Real)
    let f := perelmanPotential (Module.finrank Real E) (B'.radius ^ 2)
      (fun x => w x * w x)
    have hwupper_flow :
        wFunctional (riemannianVolumeMeasure (I := I) (M := M) g)
          (Module.finrank Real E) (B'.radius ^ 2) (S.scalar (t : Real))
          (fun x => g.inner x
            (DifferentialGeometry.Geometry.Operator.gradientFun (I := I) g f x)
            (DifferentialGeometry.Geometry.Operator.gradientFun (I := I) g f x)) f ≤
          collapseWConst (Module.finrank Real E) +
            Real.log (B.volume.toReal / B.radius ^ Module.finrank Real E) + 1 := by
      simpa only [g, f, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, hscalar] using hwupper
    simpa only [flowW, g, f] using hwupper_flow
  have hlog :
      L - collapseWConst (Module.finrank Real E) - 1 ≤
        Real.log (B.volume.toReal / B.radius ^ Module.finrank Real E) := by
    linarith [hwlower.trans hwupper']
  have hBvol : 0 < B.volume.toReal := by
    simpa only [Noncollapsing.FlowMetricBall.volume, Noncollapsing.FlowMetricBall.set, Noncollapsing.FlowMetricBall.setAt,
      Analysis.Integration.Measure.Family.volumeMeasureOn_eq_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
        edist_vol_pos (I := I) (M := M)
          (S.metric t) B.center B.radius_pos
  have hratio :
      0 < B.volume.toReal / B.radius ^ Module.finrank Real E :=
    div_pos hBvol (pow_pos B.radius_pos _)
  have hkappa_ratio :
      kappa ≤ B.volume.toReal / B.radius ^ Module.finrank Real E := by
    dsimp only [kappa]
    rw [← Real.exp_log hratio]
    exact Real.exp_le_exp.mpr hlog
  have hkappa_real :
      kappa * B.radius ^ Module.finrank Real E ≤ B.volume.toReal :=
    (le_div_iff₀ (pow_pos B.radius_pos _)).1 hkappa_ratio
  calc
    ENNReal.ofReal kappa *
          ENNReal.ofReal B.radius ^ Module.finrank Real E =
        ENNReal.ofReal
          (kappa * B.radius ^ Module.finrank Real E) := by
      rw [ENNReal.ofReal_mul hkappa.le,
        ENNReal.ofReal_pow B.radius_pos.le]
    _ ≤ ENNReal.ofReal B.volume.toReal :=
      ENNReal.ofReal_le_ofReal hkappa_real
    _ ≤ B.volume := ENNReal.ofReal_toReal_le

end

end DifferentialGeometry.RicciFlow.Perelman

end

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman

noncomputable section

open _root_.Bundle MeasureTheory Set
open scoped _root_.Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Comparison.Volume

universe u uE uH

variable {M : Type u}
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [T3Space M] [ConnectedSpace M] [CompactSpace M]
variable [I.Boundaryless] [BoundarylessManifold I M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
omit [ConnectedSpace M] [BoundarylessManifold I M] in
theorem early_vol_low
    [T2Space (TangentBundle I M)]
    {omega : Real} (h0omega : 0 < omega)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega))
    {rho : Real} :
    ∃ tau kappa : Real, 0 < tau ∧ tau < omega ∧ 0 < kappa ∧
      ∀ (t : Analysis.TimeInterval.RealTimeInterval.FlowTime (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega)),
        (t : Real) ≤ tau →
        ∀ (p : M) {r : Real}, 0 < r → r ≤ rho → r ^ 2 ≤ (t : Real) →
          ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank Real E ≤
            DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
              (I := I) (M := M) (S.metric t)
              {x : M | DifferentialGeometry.riemannianEDistOf
                (I := I) (S.metric t) p x < ENNReal.ofReal r} := by
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
    Family.family_vol_low (I := I) (M := M) (rho := rho) h0omega S.metric hS.smoothMetric

omit [NeZero (Module.finrank ℝ E)] in
omit [ConnectedSpace M] [BoundarylessManifold I M] in
theorem early_ball_low
    [T2Space (TangentBundle I M)]
    {omega : Real} (h0omega : 0 < omega)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega))
    {rho : Real} :
    ∃ tau kappa : Real, 0 < tau ∧ tau < omega ∧ 0 < kappa ∧
      ∀ (t : Analysis.TimeInterval.RealTimeInterval.FlowTime (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega)),
        (t : Real) ≤ tau →
        ∀ B : Noncollapsing.FlowMetricBall S t, B.radius ≤ rho → B.radius ^ 2 ≤ (t : Real) →
          B.IsKappaNoncollapsed kappa := by
  classical
  obtain ⟨tau, kappa, htau0, htauomega, hkappa, hvol⟩ :=
    early_vol_low (I := I) (M := M) (rho := rho) h0omega S hS
  refine ⟨tau, kappa, htau0, htauomega, hkappa, ?_⟩
  intro t ht B hBrho hsq
  refine ⟨hkappa, ?_⟩
  simpa only [Noncollapsing.FlowMetricBall.volume, Noncollapsing.FlowMetricBall.set, Noncollapsing.FlowMetricBall.setAt,
    DifferentialGeometry.Analysis.Integration.Measure.Family.volumeMeasureOn_eq_metric,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
      hvol t ht B.center B.radius_pos hBrho hsq

omit [NeZero (Module.finrank Real E)] [ConnectedSpace M]
  [I.Boundaryless] [BoundarylessManifold I M] in
private theorem kappa_mono
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {t : Analysis.TimeInterval.RealTimeInterval.FlowTime D} {B : Noncollapsing.FlowMetricBall S t}
    {kappa kappa' : Real} (hkappa : 0 < kappa) (hle : kappa ≤ kappa')
    (hB : B.IsKappaNoncollapsed kappa') :
    B.IsKappaNoncollapsed kappa := by
  rcases hB with ⟨_, hvol⟩
  refine ⟨hkappa, ?_⟩
  exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl).trans hvol

theorem no_local_open
    [T2Space (TangentBundle I M)]
    {omega : Real} (h0omega : 0 < omega)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega))
    (hDim : Module.finrank Real E = 3)
    {rho : Real} (hrho : 0 < rho) :
    Noncollapsing.NoLocalCollapsing S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega) rho := by
  classical
  obtain ⟨tau, kappa0, htau0, htauomega, hkappa0, hearly⟩ :=
    early_ball_low (I := I) (M := M) (rho := rho) h0omega S hS
  have htau2 : 0 < tau / 2 := half_pos htau0
  have htau2tau : tau / 2 < tau := half_lt_self htau0
  obtain ⟨kappa1, hkappa1, hafter⟩ :=
    noncollapse_after (I := I) (M := M) h0omega S hS hDim
      htau2 htau2tau hrho
  let kappa : Real := min kappa0 kappa1
  have hkappa : 0 < kappa := lt_min hkappa0 hkappa1
  refine ⟨kappa, hkappa, hrho, ?_⟩
  intro t B hBrho hB
  by_cases ht : (t : Real) ≤ tau
  · have hsq : B.radius ^ 2 ≤ (t : Real) := by
      have hleft_mem :
          (t : Real) - B.radius ^ 2 ∈
            (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega).carrier := by
        exact hB.1 ⟨le_rfl, by nlinarith [sq_nonneg B.radius]⟩
      have hleft_nonneg : 0 ≤ (t : Real) - B.radius ^ 2 := by
        simpa [Analysis.TimeInterval.RealTimeInterval.closedOpen] using hleft_mem.1
      nlinarith
    exact kappa_mono (I := I) (M := M) hkappa (min_le_left _ _)
      (hearly t ht B hBrho hsq)
  · have htau_le : tau ≤ (t : Real) := le_of_not_ge ht
    exact kappa_mono (I := I) (M := M) hkappa (min_le_right _ _)
      (hafter t htau_le B hBrho hB)

end

end DifferentialGeometry.RicciFlow.Perelman
