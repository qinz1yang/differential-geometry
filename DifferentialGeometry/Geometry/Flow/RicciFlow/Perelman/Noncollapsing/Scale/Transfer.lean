module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Noncollapsing.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle MeasureTheory Set
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]

def parabolicFlowTime
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (tau R : Real) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime) : D.FlowTime :=
  ⟨parabolicTime tau R (s : Real), s.2⟩

@[simp] theorem parabolicFlowTime_coe
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (tau R : Real) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime) :
    (parabolicFlowTime tau R htau s : Real) = parabolicTime tau R (s : Real) := by
  rfl

namespace Perelman

variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

def parabolicBall
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall S (parabolicFlowTime tau R htau s)) :
    Noncollapsing.FlowMetricBall (parabolicSolution (I := I) S tau R hR) s where
  center := B.center
  radius := Real.sqrt R * B.radius
  radius_pos := mul_pos (Real.sqrt_pos.2 hR) B.radius_pos

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [T2Space M]
    [SigmaCompactSpace M] in
theorem parabolicBall_setAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall S (parabolicFlowTime tau R htau s))
    (q : Real) :
    (parabolicBall S tau R hR htau s B).setAt q =
      B.setAt (parabolicTime tau R q) := by
  simpa only [Noncollapsing.FlowMetricBall.setAt, parabolicBall, parabolicSolution_metric] using
    (_root_.DifferentialGeometry.edistBall_scale (I := I) R hR
      (S.metric (parabolicTime tau R q)) B.center B.radius)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [T2Space M]
    [SigmaCompactSpace M] in
theorem parabolicBall_set
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall S (parabolicFlowTime tau R htau s)) :
    (parabolicBall S tau R hR htau s B).set = B.set := by
  unfold Noncollapsing.FlowMetricBall.set
  simpa only [parabolicFlowTime_coe] using
    parabolicBall_setAt (I := I) S tau R hR htau s B (s : Real)

omit [CompleteSpace E] in
theorem parabolicBall_volume
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall S (parabolicFlowTime tau R htau s)) :
    (parabolicBall S tau R hR htau s B).volume =
      ENNReal.ofReal (Real.sqrt R) ^ Module.finrank Real E * B.volume := by
  change
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
        (I := I) (M := M)
        (scaleMetric (I := I) R hR
          (S.metric (parabolicTime tau R (s : Real))))
        (parabolicBall S tau R hR htau s B).set =
      ENNReal.ofReal (Real.sqrt R) ^ Module.finrank Real E *
        DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
          (I := I) (M := M)
          (S.metric (parabolicTime tau R (s : Real))) B.set
  rw [parabolicBall_set (I := I) S tau R hR htau s B]
  exact DifferentialGeometry.Analysis.Integration.Measure.Riemannian.volume_scale_apply
    (I := I) (M := M) R hR
      (S.metric (parabolicTime tau R (s : Real))) B.set

omit [CompleteSpace E] in
theorem parabolicBall_kappa
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall S (parabolicFlowTime tau R htau s))
    (kappa : Real) (hB : B.IsKappaNoncollapsed kappa) :
    (parabolicBall S tau R hR htau s B).IsKappaNoncollapsed kappa := by
  refine ⟨hB.1, ?_⟩
  change
    ENNReal.ofReal kappa *
        ENNReal.ofReal (Real.sqrt R * B.radius) ^ Module.finrank Real E ≤
      (parabolicBall S tau R hR htau s B).volume
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg R), mul_pow]
  rw [parabolicBall_volume (I := I) S tau R hR htau s B]
  calc
    ENNReal.ofReal kappa *
          (ENNReal.ofReal (Real.sqrt R) ^ Module.finrank Real E *
            ENNReal.ofReal B.radius ^ Module.finrank Real E) =
        ENNReal.ofReal (Real.sqrt R) ^ Module.finrank Real E *
          (ENNReal.ofReal kappa *
            ENNReal.ofReal B.radius ^ Module.finrank Real E) := by
      ac_rfl
    _ ≤ ENNReal.ofReal (Real.sqrt R) ^ Module.finrank Real E * B.volume :=
      mul_le_mul_right hB.2 _

theorem parabolicTime_mapsTo_Icc
    (tau R : Real) (hR : 0 < R) (s q r : Real)
    (hq : q ∈ Set.Icc (s - (Real.sqrt R * r) ^ 2) s) :
    parabolicTime tau R q ∈
      Set.Icc (parabolicTime tau R s - r ^ 2) (parabolicTime tau R s) := by
  have hrad : (Real.sqrt R * r) ^ 2 = R * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hR.le]
  have hlo : s - R * r ^ 2 ≤ q := by
    simpa only [hrad] using hq.1
  have hlo_div : (s - R * r ^ 2) / R ≤ q / R :=
    (div_le_div_iff_of_pos_right hR).2 hlo
  have hsplit : (s - R * r ^ 2) / R = s / R - r ^ 2 := by
    field_simp [ne_of_gt hR]
  rw [hsplit] at hlo_div
  have hhi_div : q / R ≤ s / R :=
    (div_le_div_iff_of_pos_right hR).2 hq.2
  unfold parabolicTime
  constructor <;> linarith

omit [SigmaCompactSpace M] in
theorem parabolicBall_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall S (parabolicFlowTime tau R htau s))
    (hB : B.IsRmControlled) :
    (parabolicBall S tau R hR htau s B).IsRmControlled := by
  rcases hB with ⟨hwindow, hcurv⟩
  constructor
  · intro q hq
    have hq_old := parabolicTime_mapsTo_Icc tau R hR (s : Real) q B.radius hq
    exact hwindow hq_old
  · intro q hq x hx
    have hq_old := parabolicTime_mapsTo_Icc tau R hR (s : Real) q B.radius hq
    have hx_old : x ∈ B.setAt (parabolicTime tau R q) := by
      rw [← parabolicBall_setAt (I := I) S tau R hR htau s B q]
      exact hx
    have hold := hcurv (parabolicTime tau R q) hq_old x hx_old
    unfold Noncollapsing.FlowMetricBall.rmNormSq
    rw [parabolicRmNormSq]
    have hscale :
        (Real.sqrt R * B.radius) ^ 4 * R⁻¹ ^ 2 = B.radius ^ 4 := by
      rw [mul_pow]
      calc
        Real.sqrt R ^ 4 * B.radius ^ 4 * R⁻¹ ^ 2 =
            (Real.sqrt R ^ 2) ^ 2 * B.radius ^ 4 * R⁻¹ ^ 2 := by ring
        _ = R ^ 2 * B.radius ^ 4 * R⁻¹ ^ 2 := by
          rw [Real.sq_sqrt hR.le]
        _ = B.radius ^ 4 := by field_simp [ne_of_gt hR]
    calc
      (Real.sqrt R * B.radius) ^ 4 *
          (R⁻¹ ^ 2 *
            DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
              (S.metric (parabolicTime tau R q)) x 4
              (S.rm04 (parabolicTime tau R q) x)) =
          ((Real.sqrt R * B.radius) ^ 4 * R⁻¹ ^ 2) *
            DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
              (S.metric (parabolicTime tau R q)) x 4
              (S.rm04 (parabolicTime tau R q) x) := by ring
      _ = B.radius ^ 4 *
            DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
              (S.metric (parabolicTime tau R q)) x 4
              (S.rm04 (parabolicTime tau R q) x) := by rw [hscale]
      _ ≤ 1 := hold

def backBall
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall (parabolicSolution (I := I) S tau R hR) s) :
    Noncollapsing.FlowMetricBall S (parabolicFlowTime tau R htau s) where
  center := B.center
  radius := B.radius / Real.sqrt R
  radius_pos := div_pos B.radius_pos (Real.sqrt_pos.2 hR)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [T2Space M]
    [SigmaCompactSpace M] in
theorem parabolicBall_back
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall (parabolicSolution (I := I) S tau R hR) s) :
    parabolicBall S tau R hR htau s (backBall S tau R hR htau s B) = B := by
  cases B with
  | mk center radius radius_pos =>
      simp only [parabolicBall, backBall]
      congr
      field_simp [ne_of_gt (Real.sqrt_pos.2 hR)]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [T2Space M]
    [SigmaCompactSpace M] in
theorem backBall_setAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall (parabolicSolution (I := I) S tau R hR) s)
    (q : Real) :
    (backBall S tau R hR htau s B).setAt (parabolicTime tau R q) =
      B.setAt q := by
  have h := parabolicBall_setAt (I := I) S tau R hR htau s
    (backBall S tau R hR htau s B) q
  rw [parabolicBall_back (I := I) S tau R hR htau s B] at h
  exact h.symm

omit [CompleteSpace E] in
theorem backBall_volume
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall (parabolicSolution (I := I) S tau R hR) s) :
    B.volume = ENNReal.ofReal (Real.sqrt R) ^ Module.finrank Real E *
      (backBall S tau R hR htau s B).volume := by
  have h := parabolicBall_volume (I := I) S tau R hR htau s
    (backBall S tau R hR htau s B)
  rw [parabolicBall_back (I := I) S tau R hR htau s B] at h
  exact h

omit [CompleteSpace E] in
theorem backBall_kappa
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall (parabolicSolution (I := I) S tau R hR) s)
    (kappa : Real) (hB : B.IsKappaNoncollapsed kappa) :
    (backBall S tau R hR htau s B).IsKappaNoncollapsed kappa := by
  refine ⟨hB.1, ?_⟩
  let a : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt R)
  let n : Nat := Module.finrank Real E
  have ha0 : a ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 hR))
  have hatop : a ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hfac0 : a ^ n ≠ 0 := pow_ne_zero n ha0
  have hfactop : a ^ n ≠ (∞ : ℝ≥0∞) := ENNReal.pow_ne_top hatop
  have hradius :
      B.radius = Real.sqrt R * (backBall S tau R hR htau s B).radius := by
    dsimp [backBall]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hR)]
  have hscaled := hB.2
  rw [hradius, ENNReal.ofReal_mul (Real.sqrt_nonneg R), mul_pow,
    backBall_volume (I := I) S tau R hR htau s B] at hscaled
  have hscaled' :
      a ^ n *
          (ENNReal.ofReal kappa *
            ENNReal.ofReal (backBall S tau R hR htau s B).radius ^ n) ≤
        a ^ n * (backBall S tau R hR htau s B).volume := by
    simpa only [a, n, mul_assoc, mul_left_comm, mul_comm] using hscaled
  exact (ENNReal.mul_le_mul_iff_right hfac0 hfactop).mp hscaled'

theorem parabolicBackward_mapsTo_Icc
    (tau R : Real) (hR : 0 < R) (s q r : Real)
    (hq : q ∈ Set.Icc
      (parabolicTime tau R s - (r / Real.sqrt R) ^ 2) (parabolicTime tau R s)) :
    parabolicBackward tau R q ∈ Set.Icc (s - r ^ 2) s := by
  have hrad : (r / Real.sqrt R) ^ 2 = r ^ 2 / R := by
    rw [div_pow, Real.sq_sqrt hR.le]
  have hlo0 := hq.1
  rw [hrad] at hlo0
  unfold parabolicTime at hlo0
  have hlo_div : (s - r ^ 2) / R ≤ q - tau := by
    rw [sub_div]
    linarith
  have hlo := (div_le_iff₀ hR).1 hlo_div
  have hhi0 := hq.2
  unfold parabolicTime at hhi0
  have hhi_div : q - tau ≤ s / R := by linarith
  have hhi := (le_div_iff₀ hR).1 hhi_div
  constructor
  · simpa [parabolicBackward, mul_comm] using hlo
  · simpa [parabolicBackward, mul_comm] using hhi

omit [SigmaCompactSpace M] in
theorem backBall_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall (parabolicSolution (I := I) S tau R hR) s)
    (hB : B.IsRmControlled) :
    (backBall S tau R hR htau s B).IsRmControlled := by
  rcases hB with ⟨hwindow, hcurv⟩
  constructor
  · intro q hq
    let q' : Real := parabolicBackward tau R q
    have hq_new : q' ∈ Set.Icc (s - B.radius ^ 2) (s : Real) :=
      parabolicBackward_mapsTo_Icc tau R hR (s : Real) q B.radius hq
    have hmem := hwindow hq_new
    change parabolicTime tau R q' ∈ D.carrier at hmem
    simpa only [q', parabolicTime_back (ne_of_gt hR)] using hmem
  · intro q hq x hx
    let q' : Real := parabolicBackward tau R q
    have hq_new : q' ∈ Set.Icc (s - B.radius ^ 2) (s : Real) :=
      parabolicBackward_mapsTo_Icc tau R hR (s : Real) q B.radius hq
    have hset := backBall_setAt (I := I) S tau R hR htau s B q'
    rw [parabolicTime_back (ne_of_gt hR)] at hset
    have hx_new : x ∈ B.setAt q' := by
      rw [← hset]
      exact hx
    have hold := hcurv q' hq_new x hx_new
    unfold Noncollapsing.FlowMetricBall.rmNormSq at hold ⊢
    rw [parabolicRmNormSq, parabolicTime_back (ne_of_gt hR)] at hold
    change (B.radius / Real.sqrt R) ^ 4 *
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric q) x 4
        (S.rm04 q x) ≤ 1
    have hscale :
        (B.radius / Real.sqrt R) ^ 4 = B.radius ^ 4 * R⁻¹ ^ 2 := by
      rw [div_pow]
      have hsqrt : Real.sqrt R ^ 4 = R ^ 2 := by
        calc
          Real.sqrt R ^ 4 = (Real.sqrt R ^ 2) ^ 2 := by ring
          _ = R ^ 2 := by rw [Real.sq_sqrt hR.le]
      rw [hsqrt, div_eq_mul_inv, inv_pow]
    rw [hscale]
    simpa only [mul_assoc] using hold

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [T2Space M]
    [SigmaCompactSpace M] in
theorem backBall_parabolic
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall S (parabolicFlowTime tau R htau s)) :
    backBall S tau R hR htau s (parabolicBall S tau R hR htau s B) = B := by
  cases B with
  | mk center radius radius_pos =>
      simp only [parabolicBall, backBall]
      congr
      field_simp [ne_of_gt (Real.sqrt_pos.2 hR)]

omit [SigmaCompactSpace M] in
theorem parabolicBall_rm_iff
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall S (parabolicFlowTime tau R htau s)) :
    (parabolicBall S tau R hR htau s B).IsRmControlled ↔ B.IsRmControlled := by
  constructor
  · intro h
    have hback := backBall_rm (I := I) S tau R hR htau s
      (parabolicBall S tau R hR htau s B) h
    rw [backBall_parabolic (I := I) S tau R hR htau s B] at hback
    exact hback
  · exact parabolicBall_rm (I := I) S tau R hR htau s B

omit [CompleteSpace E] in
theorem parabolicBall_kappa_iff
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (s : (parabolicInterval D tau R htau).FlowTime)
    (B : Noncollapsing.FlowMetricBall S (parabolicFlowTime tau R htau s))
    (kappa : Real) :
    (parabolicBall S tau R hR htau s B).IsKappaNoncollapsed kappa ↔
      B.IsKappaNoncollapsed kappa := by
  constructor
  · intro h
    have hback := backBall_kappa (I := I) S tau R hR htau s
      (parabolicBall S tau R hR htau s B) kappa h
    rw [backBall_parabolic (I := I) S tau R hR htau s B] at hback
    exact hback
  · exact parabolicBall_kappa (I := I) S tau R hR htau s B kappa

theorem parabolic_noncollapse
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (kappa rho : Real)
    (hS : Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho) :
    Noncollapsing.KappaNoncollapsedBelowScale
      (parabolicSolution (I := I) S tau R hR) (DifferentialGeometry.RicciFlow.parabolicInterval D tau R htau) kappa
      (Real.sqrt R * rho) := by
  refine ⟨mul_pos (Real.sqrt_pos.2 hR) hS.1, ?_⟩
  intro s B hscale hRm
  let B₀ := backBall S tau R hR htau s B
  have hradius : B₀.radius ≤ rho := by
    dsimp [B₀, backBall]
    apply (div_le_iff₀ (Real.sqrt_pos.2 hR)).2
    simpa only [mul_comm] using hscale
  have hRm₀ : B₀.IsRmControlled :=
    backBall_rm (I := I) S tau R hR htau s B hRm
  have hk₀ := hS.2 (parabolicFlowTime tau R htau s) B₀ hradius hRm₀
  have hk := parabolicBall_kappa (I := I) S tau R hR htau s B₀ kappa hk₀
  rw [parabolicBall_back (I := I) S tau R hR htau s B] at hk
  exact hk

theorem parabolic_no_local
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau R : Real) (hR : 0 < R) (htau : tau ∈ D.carrier)
    (rho : Real) (hS : Noncollapsing.NoLocalCollapsing S D rho) :
    Noncollapsing.NoLocalCollapsing (parabolicSolution (I := I) S tau R hR) (DifferentialGeometry.RicciFlow.parabolicInterval D tau R htau)
      (Real.sqrt R * rho) := by
  rcases hS with ⟨kappa, hkappa, hbelow⟩
  exact ⟨kappa, hkappa,
    parabolic_noncollapse (I := I) S tau R hR htau kappa rho hbelow⟩

end Perelman

end DifferentialGeometry.RicciFlow

end
