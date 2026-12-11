module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ShortTime.EndpointInjectivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ShortTime.ReducedLengthLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CutAlternativeComplete
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialVectorBound
public import DifferentialGeometry.Geometry.Metric.Family.CurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ReducedVolumeBounds

@[expose] public section
@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lRegInit_shrink_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (K T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (x : M) (Z : ℕ → TangentSpace I x) (B : ℕ → ℝ)
    (R A : ℝ)
    (hB : ∀ n, 0 < B n) (hBR : ∀ n, B n ≤ R)
    (hslab : Icc (T - R ^ 2) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (T - R ^ 2) T, ∀ y : M,
      normSq0S (I := I) (S.metric t) y 4
        (S.rm04 t y) ≤ K)
    (hdom : ∀ n, B n ∈ lRegularizedDomain S D T x (Z n))
    (hact : ∀ n,
      lRegularizedAction S T (lRegularizedCurve S D T x (Z n)) 0 (B n) ≤ A * B n) :
    Bornology.IsBounded (range Z) := by
  classical
  have hR : 0 ≤ R := (hB 0).le.trans (hBR 0)
  let alpha : ℕ → ℝ → M := fun n ↦ lRegularizedCurve S D T x (Z n)
  let P : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt K
  have hP : 0 ≤ P := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg K)
  let Hkin : ℝ := 2 * (|A| + 2 * R ^ 2 * P)
  have hHkin : 0 ≤ Hkin := by
    dsimp only [Hkin]
    exact mul_nonneg (by norm_num)
      (add_nonneg (abs_nonneg A)
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg R)) hP))
  let F : ℝ := Real.exp (2 * P * R ^ 2)
  have hF : 0 < F := Real.exp_pos _
  have hback (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (B n)) :
      T - s ^ 2 ∈ Icc (T - R ^ 2) T := by
    have hs2 : s ^ 2 ≤ R ^ 2 :=
      (sq_le_sq₀ hs.1 hR).2 (hs.2.trans (hBR n))
    exact ⟨sub_le_sub_left hs2 T, sub_le_self T (sq_nonneg s)⟩
  have hclock (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (B n)) :
      T - s ^ 2 ∈ D.regular := hslab (hback n s hs)
  have hcurve (n : ℕ) :
      IsLRegularizedCurveOn S D T (alpha n) (Icc (0 : ℝ) (B n)) x (Z n) := by
    simpa only [alpha, uIcc_of_le (hB n).le] using
      lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x (Z n) (hB n) (hdom n)
  have hc1 (n : ℕ) :
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 (alpha n) (Icc (0 : ℝ) (B n)) :=
    lRegularizedCurve_c1On (I := I) S hS T x (Z n) (hdom n)
  have hE (n : ℕ) : IntegrableOn
      (fun s ↦ (S.metric T).inner (alpha n s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s))
      (Icc (0 : ℝ) (B n)) :=
    lRegCurve_reference_integrable (S.metric T) (hcurve n)
  have hkinInt (n : ℕ) :
      IntervalIntegrable (lRegularizedSpeedSq S T (alpha n)) volume 0 (B n) :=
    intervalIntegrable_lRegularizedSpeedSq_of_contMDiffOn_one (I := I) S hS.smoothMetric ⟨hS.scalarCont⟩
      T 0 (B n) (hB n).le (alpha n) (hc1 n) (hclock n)
  have hLag (n : ℕ) :
      IntervalIntegrable (lRegularizedLagrangian S T (alpha n)) volume 0 (B n) :=
    intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hS.smoothMetric ⟨hS.scalarCont⟩
      T 0 (B n) (hB n).le (alpha n) (hc1 n) (hclock n)
  have hpot (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (B n)) :
      -2 * R ^ 2 * P ≤ 2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha n s) :=
    lRegularizedPot_lower_rm (I := I) S K T R hR hRm s
      ⟨hs.1, hs.2.trans (hBR n)⟩ (alpha n s)
  have hbudget (n : ℕ) :
      2 * (A * B n - (-2 * R ^ 2 * P) * (B n - 0)) ≤ Hkin * B n := by
    have hAbs := mul_le_mul_of_nonneg_right (le_abs_self A) (hB n).le
    dsimp only [Hkin]
    nlinarith only [hAbs]
  have hkinBound (n : ℕ) :
      (∫ s in 0..B n, lRegularizedSpeedSq S T (alpha n) s) ≤ Hkin * B n := by
    exact (lRegularizedKinetic_le (I := I) S T (alpha n) 0 (B n) (A * B n)
      (-2 * R ^ 2 * P) (hB n).le (hpot n)
      (hkinInt n) (hLag n) (hact n)).trans (hbudget n)
  have henergy (n : ℕ) :
      curveEnergy (I := I) (S.metric T) (alpha n) 0 (B n) ≤
        F * (Hkin * B n) := by
    have hraw := lRegularizedEnergy_le (I := I) S (S.metric T) T (alpha n)
      0 (B n) (A * B n) (-2 * R ^ 2 * P) F (hB n).le hF.le
      (fun s hs v ↦ lRegularizedMetric_le_rm (I := I) S hS K T R hR hslab hRm
        s ⟨hs.1, hs.2.trans (hBR n)⟩ (alpha n s) v)
      (hpot n) (hE n) (hkinInt n) (hLag n) (hact n)
    exact hraw.trans (mul_le_mul_of_nonneg_left (hbudget n) hF.le)
  let Qenergy : ℝ := F * (Hkin * R)
  let radius : ℝ := Real.sqrt R * Real.sqrt Qenergy
  let Cpt : Set M :=
    {y : M | riemannianEDistOf (I := I) (S.metric T) x y ≤
      ENNReal.ofReal radius}
  have hCpt : IsCompact Cpt :=
    RiemannianMetricComplete.closedEBall_isCompact (I := I) hg x radius
  have himage (n : ℕ) : alpha n '' Icc (0 : ℝ) (B n) ⊆ Cpt := by
    rintro y ⟨s, hs, rfl⟩
    have hsub : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) (B n) :=
      fun t ht ↦ ⟨ht.1, ht.2.trans hs.2⟩
    have henergyTotal :
        curveEnergy (I := I) (S.metric T) (alpha n) 0 (B n) ≤ Qenergy :=
      (henergy n).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hBR n) hHkin) hF.le)
    have hdist := edistOf_le_budget (I := I) (S.metric T) hs.1
      ((hc1 n).mono hsub) ((hE n).mono_set hsub)
      ((curveEnergy_mono (I := I) (S.metric T)
        le_rfl hs.1 hs.2 (hE n)).trans henergyTotal)
    have hstart : alpha n 0 = x := by simp only [alpha, lRegularizedCurve_zero]
    rw [hstart, sub_zero] at hdist
    exact hdist.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (hs.2.trans (hBR n))) (Real.sqrt_nonneg Qenergy)))
  obtain ⟨Cg, hCg, hgrad⟩ :=
    lScalarGradient_bound_on_compact S hS hslab hCpt
  let C : ℝ := max Cg P
  have hC : 0 ≤ C := hCg.trans (le_max_left Cg P)
  have hquad := DifferentialGeometry.Geometry.Metric.Family.twoTensorQuadBound_of_solutions (I := I)
    (fun _ : ℕ ↦ S) univ (T - R ^ 2) T K
    (fun _ t ht y _ ↦ hRm t ht y)
  let e : ℝ := Real.exp ((1 + 2 * C * R ^ 2 + 4 * C * R) * R)
  have he : 0 < e := Real.exp_pos _
  let Qinit : ℝ := e * (Hkin + 1)
  have hmetric (n : ℕ) :
      4 * (S.metric T).inner x (Z n) (Z n) ≤ Qinit := by
    let b : ℝ := B n
    have hb : 0 < b := hB n
    have hbR : b ≤ R := hBR n
    have hinit :
        4 * b * (S.metric T).inner x (Z n) (Z n) ≤
          Real.exp ((1 + 2 * C * b ^ 2 + 4 * C * b) * b) *
            (Hkin * b + b * ((1 + 2 * C * b ^ 2) /
              (1 + 2 * C * b ^ 2 + 4 * C * b))) := by
      apply lRegularizedInitialVector_inner_le_of_integral_speedSq_le (I := I) S hS T b b C b (Hkin * b)
        hb le_rfl le_rfl hC (hcurve n)
      · intro s hs
        have hy : alpha n s ∈ Cpt := himage n ⟨s, hs, rfl⟩
        have h := hgrad (T - s ^ 2) (hback n s hs) (alpha n s) hy
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s)
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left Cg P)
          (Real.sqrt_nonneg _))
      · intro s hs
        have h := hquad.2 0 (T - s ^ 2) (hback n s hs)
          (alpha n s) (mem_univ _) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (alpha n) s)
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_right Cg P)
          (lRegularizedSpeedSq_nonneg (I := I) S T (alpha n) s))
      · exact hkinBound n
    let d : ℝ := 1 + 2 * C * b ^ 2
    let k : ℝ := d + 4 * C * b
    have hd : 0 < d := by
      dsimp only [d]
      nlinarith [mul_nonneg hC (sq_nonneg b)]
    have hk : 0 < k := by
      dsimp only [k]
      nlinarith [hd, mul_nonneg hC hb.le]
    have hratio0 : 0 ≤ d / k := (div_pos hd hk).le
    have hratio1 : d / k ≤ 1 := by
      rw [div_le_one hk]
      dsimp only [k]
      exact le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (by norm_num) hC) hb.le)
    have hexp :
        Real.exp ((1 + 2 * C * b ^ 2 + 4 * C * b) * b) ≤ e := by
      apply Real.exp_le_exp.mpr
      have hb2 : b ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hb.le hR).2 hbR
      have hquadle : 2 * C * b ^ 2 ≤ 2 * C * R ^ 2 :=
        mul_le_mul_of_nonneg_left hb2 (mul_nonneg (by norm_num) hC)
      have hlinle : 4 * C * b ≤ 4 * C * R :=
        mul_le_mul_of_nonneg_left hbR (mul_nonneg (by norm_num) hC)
      have hcoef :
          1 + 2 * C * b ^ 2 + 4 * C * b ≤
            1 + 2 * C * R ^ 2 + 4 * C * R := by
        linarith only [hquadle, hlinle]
      have hcoefR : 0 ≤ 1 + 2 * C * R ^ 2 + 4 * C * R := by
        nlinarith [mul_nonneg hC (sq_nonneg R), mul_nonneg hC hR]
      exact mul_le_mul hcoef hbR hb.le hcoefR
    have hterm0 : 0 ≤ Hkin * b + b * (d / k) :=
      add_nonneg (mul_nonneg hHkin hb.le) (mul_nonneg hb.le hratio0)
    have hterm1 : Hkin * b + b * (d / k) ≤ b * (Hkin + 1) := by
      calc
        Hkin * b + b * (d / k) ≤ Hkin * b + b * 1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hratio1 hb.le)
        _ = b * (Hkin + 1) := by ring
    apply (mul_le_mul_iff_of_pos_left hb).mp
    calc
      b * (4 * (S.metric T).inner x (Z n) (Z n)) =
          4 * b * (S.metric T).inner x (Z n) (Z n) := by ring
      _ ≤ Real.exp ((1 + 2 * C * b ^ 2 + 4 * C * b) * b) *
          (Hkin * b + b * (d / k)) := by
        simpa only [d, k] using hinit
      _ ≤ e * (b * (Hkin + 1)) :=
        mul_le_mul hexp hterm1 hterm0 he.le
      _ = b * Qinit := by
        dsimp only [Qinit]
        ring
  let c : ℝ := DifferentialGeometry.Geometry.Exponential.GaussLemma.metricCoerciveConst (I := I) (S.metric T) x
  have hc : 0 < c := DifferentialGeometry.Geometry.Exponential.GaussLemma.metricCoerciveConst_pos (I := I) (S.metric T) x
  let den : ℝ := 4 * c
  have hden : 0 < den := mul_pos (by norm_num) hc
  have hnorm (n : ℕ) : ‖(Z n : E)‖ ≤ Real.sqrt (Qinit / den) := by
    have hcoerc : c * ‖(Z n : E)‖ ^ 2 ≤
        (S.metric T).inner x (Z n) (Z n) :=
      DifferentialGeometry.Geometry.Exponential.GaussLemma.metricCoerciveConst_le (I := I) (S.metric T) x (Z n)
    have hscaled : den * ‖(Z n : E)‖ ^ 2 ≤ Qinit := by
      calc
        den * ‖(Z n : E)‖ ^ 2 = 4 * (c * ‖(Z n : E)‖ ^ 2) := by
          dsimp only [den]
          ring
        _ ≤ 4 * (S.metric T).inner x (Z n) (Z n) :=
          mul_le_mul_of_nonneg_left hcoerc (by norm_num)
        _ ≤ Qinit := hmetric n
    have hsq : ‖(Z n : E)‖ ^ 2 ≤ Qinit / den := by
      apply (le_div_iff₀ hden).2
      simpa only [mul_comm] using hscaled
    have h := Real.sqrt_le_sqrt hsq
    simpa only [Real.sqrt_sq (norm_nonneg (Z n : E))] using h
  refine (Metric.isBounded_iff_subset_closedBall (0 : TangentSpace I x)).2
    ⟨Real.sqrt (Qinit / den), ?_⟩
  rintro z ⟨n, rfl⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm n

end DifferentialGeometry.RicciFlow

end
end

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bornology Bundle Filter Set Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lInj_eventually_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (I := I) (S.metric t) y 4
          (S.rm04 t y) ≤ K)
    (Z : TangentSpace I x) (hT : T ∈ D.regular) :
    ∀ᶠ tau in 𝓝[>] (0 : ℝ),
      Z ∈ lInjDomain (E := E) S D T x tau := by
  let P : Set Real := {tau | Z ∈ lInjDomain (E := E) S D T x tau}
  change P ∈ 𝓝[>] (0 : Real)
  by_contra hP
  have hbad : ∀ n : Nat, ∃ tau : Real,
      tau ∈ Metric.ball 0 (1 / ((n : Real) + 1)) ∧ tau ∈ Ioi 0 ∧ tau ∉ P := by
    intro n
    have hr : 0 < (1 / ((n : Real) + 1) : Real) := by positivity
    by_contra hnone
    push Not at hnone
    apply hP
    filter_upwards
      [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr),
        self_mem_nhdsWithin] with tau htau htau0
    exact hnone tau htau htau0
  choose tau htauBall htauPos htauBad using hbad
  have htauLim : Tendsto tau atTop (𝓝 (0 : Real)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall fun n ↦ dist_nonneg
    · exact Filter.Eventually.of_forall fun n ↦ (htauBall n).le
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
  let sigma : Nat → Real := fun n ↦ 2 * tau n
  let B : Nat → Real := fun n ↦ Real.sqrt (sigma n)
  have hsigmaPos (n : Nat) : 0 < sigma n := by
    dsimp only [sigma]
    have ht := htauPos n
    change 0 < tau n at ht
    linarith
  have hBPos (n : Nat) : 0 < B n := by
    exact Real.sqrt_pos.2 (hsigmaPos n)
  have hBsq (n : Nat) : (B n) ^ 2 = sigma n := by
    exact Real.sq_sqrt (hsigmaPos n).le
  have hsigmaLim : Tendsto sigma atTop (𝓝 (0 : Real)) := by
    simpa only [sigma, mul_zero] using
      (tendsto_const_nhds.mul htauLim :
        Tendsto (fun n : Nat ↦ (2 : Real) * tau n) atTop (𝓝 ((2 : Real) * 0)))
  have hBLim : Tendsto B atTop (𝓝 (0 : Real)) := by
    change Tendsto (Real.sqrt ∘ sigma) atTop (𝓝 (0 : Real))
    simpa only [Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsigmaLim
  have hBLimGT : Tendsto B atTop (𝓝[>] (0 : Real)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hBLim, ?_⟩
    exact Filter.Eventually.of_forall hBPos
  let qact : Nat → Real := fun n ↦
    lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 (B n) / (2 * B n)
  have hqactLim : Tendsto qact atTop
      (𝓝 ((S.metric T).inner x Z Z)) := by
    simpa only [qact, Function.comp_def] using
      (tendsto_lRegularizedAction_div_at_zero S hS T x Z hT).comp hBLimGT
  obtain ⟨A, hA⟩ := (Metric.isBounded_range_of_tendsto qact hqactLim).bddAbove
  let A0 : Real := 2 * A
  have hZact (n : Nat) :
      lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 (B n) ≤ A0 * B n := by
    have hq := hA (Set.mem_range_self n)
    rw [div_le_iff₀ (mul_pos (by norm_num) (hBPos n))] at hq
    dsimp only [A0]
    nlinarith
  obtain ⟨r, hr, hrreg⟩ := Metric.isOpen_iff.mp D.regular_isOpen T hT
  let R : Real := Real.sqrt (r / 2)
  have hR : 0 < R := Real.sqrt_pos.2 (div_pos hr (by norm_num))
  have hRsq : R ^ 2 = r / 2 := by
    exact Real.sq_sqrt (div_nonneg hr.le (by norm_num))
  have hslab : Icc (T - R ^ 2) T ⊆ D.regular := by
    intro t ht
    apply hrreg
    rw [Metric.mem_ball, Real.dist_eq]
    have hsub : 0 ≤ T - t := sub_nonneg.mpr ht.2
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    have hle : T - t ≤ R ^ 2 := by linarith [ht.1]
    rw [hRsq] at hle
    linarith
  have hBR : ∀ᶠ n in atTop, B n ≤ R :=
    (tendsto_order.1 hBLim).2 R hR |>.mono fun _ h ↦ h.le
  obtain ⟨K, hK⟩ := hRm (R ^ 2) (sq_pos_of_pos hR) hslab
  let z : E := Z
  have hZzero : (z, (0 : Real)) ∈ lRegularizedJointDom S D T x :=
    zero_mem_lRegularizedDomain S hS T x Z hT
  have hZpair : Tendsto (fun n : Nat ↦ (z, B n)) atTop
      (𝓝 (z, (0 : Real))) :=
    tendsto_const_nhds.prodMk_nhds hBLim
  have hBZ : ∀ᶠ n in atTop, B n ∈ lRegularizedDomain S D T x Z :=
    hZpair.eventually ((lRegularizedJointDom_open S hS T x).mem_nhds hZzero)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hBR.and hBZ)
  let Bt : Nat → Real := fun n ↦ B (n + N)
  let taut : Nat → Real := fun n ↦ tau (n + N)
  let sigmat : Nat → Real := fun n ↦ sigma (n + N)
  have hBtPos (n : Nat) : 0 < Bt n := hBPos (n + N)
  have hBtR (n : Nat) : Bt n ≤ R := (hN (n + N) (by omega)).1
  have hsigmatPos (n : Nat) : 0 < sigmat n := hsigmaPos (n + N)
  have hBtSq (n : Nat) : (Bt n) ^ 2 = sigmat n := hBsq (n + N)
  have hslabBt (n : Nat) : Icc (T - (Bt n) ^ 2) T ⊆ D.regular := by
    intro t ht
    apply hslab
    have hsq : (Bt n) ^ 2 ≤ R ^ 2 :=
      (sq_le_sq₀ (hBtPos n).le hR.le).2 (hBtR n)
    exact ⟨by linarith [ht.1], ht.2⟩
  have hKslabBt (n : Nat) : ∀ t ∈ Icc (T - (Bt n) ^ 2) T, ∀ y : M,
      normSq0S (I := I) (S.metric t) y 4
        (S.rm04 t y) ≤ K := by
    intro t ht y
    have hsq : (Bt n) ^ 2 ≤ R ^ 2 :=
      (sq_le_sq₀ (hBtPos n).le hR.le).2 (hBtR n)
    exact hK t ⟨by linarith only [ht.1, hsq], ht.2⟩ y
  have hZdom (n : Nat) : Bt n ∈ lRegularizedDomain S D T x Z :=
    (hN (n + N) (by omega)).2
  have hZexp (n : Nat) : (Z, sigmat n) ∈ lExpPosDom S D T x := by
    apply (mem_lExpPosDom S T x Z (sigmat n)).2
    refine ⟨hsigmatPos n, (hsigmatPos n).le, ?_⟩
    simpa only [Bt, sigmat, B, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (hsigmatPos n).le] using hZdom n
  have hWexists (n : Nat) : ∃ W : TangentSpace I x,
      (W, sigmat n) ∈ lMinDomain S D T x ∧
        lExp S D T x W (sigmat n) = lExp S D T x Z (sigmat n) :=
    exists_lMinVec_ray_of_rm S hS K T hg x Z (sigmat n) (hZexp n)
      (by simpa only [hBtSq n] using hslabBt n)
      (by simpa only [hBtSq n] using hKslabBt n)
  let W : Nat → TangentSpace I x := fun n ↦ (hWexists n).choose
  have hWmin (n : Nat) : (W n, sigmat n) ∈ lMinDomain S D T x :=
    (hWexists n).choose_spec.1
  have hWend (n : Nat) :
      lExp S D T x (W n) (sigmat n) = lExp S D T x Z (sigmat n) :=
    (hWexists n).choose_spec.2
  have hWdom (n : Nat) : Bt n ∈ lRegularizedDomain S D T x (W n) := by
    have hdata := (mem_lExpPosDom S T x (W n) (sigmat n)).1
      ((mem_lMinDomain S T x (W n) (sigmat n)).1 (hWmin n)).1
    simpa only [Bt, sigmat, B, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (hsigmatPos n).le] using hdata.2.2
  have hWact (n : Nat) :
      lRegularizedAction S T (lRegularizedCurve S D T x (W n)) 0 (Bt n) ≤ A0 * Bt n := by
    have hminEq := ((mem_lMinDomain S T x (W n) (sigmat n)).1 (hWmin n)).2
    have hcostEq :
        lRegularizedAction S T (lRegularizedCurve S D T x (W n)) 0 (Bt n) =
          lCost S T x (lExp S D T x (W n) (sigmat n)) (sigmat n) := by
      calc
        lRegularizedAction S T (lRegularizedCurve S D T x (W n)) 0 (Bt n) =
            lLength S T (squareRootReparametrization (lRegularizedCurve S D T x (W n))) 0 (sigmat n) := by
          rw [← hBtSq n]
          simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (hBtPos n).le] using
            (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T (lRegularizedCurve S D T x (W n))
              ((Bt n) ^ 2) (sq_nonneg (Bt n))).symm
        _ = lCost S T x (lExp S D T x (W n) (sigmat n)) (sigmat n) := by
          change lLength S T
            (fun r : Real ↦ lRegularizedCurve S D T x (W n) (Real.sqrt r))
              0 (sigmat n) =
            lCost S T x (lRegularizedCurve S D T x (W n) (Real.sqrt (sigmat n)))
              (sigmat n)
          exact hminEq
    have hbdd := lRegularizedCosts_bdd_rm (I := I) S hS K T 0 (Bt n)
      (by norm_num) (hBtPos n).le (hslabBt n) (hKslabBt n) x
      (lRegularizedCurve S D T x Z (Bt n))
    have hcostLe := lCost_le_ray_bdd (I := I) S hS T x Z (Bt n)
      (hBtPos n) (hZdom n) hbdd
    have hcostLe' :
        lCost S T x (lExp S D T x Z (sigmat n)) (sigmat n) ≤
          lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 (Bt n) := by
      rw [← hBtSq n]
      simpa only [lExp, Real.sqrt_sq_eq_abs, abs_of_nonneg (hBtPos n).le] using hcostLe
    calc
      lRegularizedAction S T (lRegularizedCurve S D T x (W n)) 0 (Bt n) =
          lCost S T x (lExp S D T x (W n) (sigmat n)) (sigmat n) := hcostEq
      _ = lCost S T x (lExp S D T x Z (sigmat n)) (sigmat n) := by rw [hWend n]
      _ ≤ lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 (Bt n) := hcostLe'
      _ ≤ A0 * Bt n := hZact (n + N)
  have hWbounded : Bornology.IsBounded (Set.range W) :=
    lRegInit_shrink_of_rm (I := I) S hS K T hg x W Bt R A0
      hBtPos hBtR hslab hK hWdom hWact
  obtain ⟨L, hWL⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : TangentSpace I x)).1 hWbounded
  let C : Real := max L (dist Z (0 : TangentSpace I x))
  have hWC (n : Nat) : W n ∈ Metric.closedBall (0 : TangentSpace I x) C := by
    exact Metric.mem_closedBall.mpr ((hWL (Set.mem_range_self n)).trans (le_max_left _ _))
  have hZC : Z ∈ Metric.closedBall (0 : TangentSpace I x) C := by
    exact Metric.mem_closedBall.mpr (le_max_right _ _)
  obtain ⟨epsC, hepsC, hCinj⟩ :=
    lRegularizedCurve_endpoint_injOn_closedBall_of_small_time S hS T x C hT
  have hBC : ∀ᶠ n in atTop, Bt n < epsC := by
    have hBtLim : Tendsto Bt atTop (𝓝 (0 : Real)) := by
      simpa only [Bt, Function.comp_def] using hBLim.comp (tendsto_add_atTop_nat N)
    exact (tendsto_order.1 hBtLim).2 epsC hepsC
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hBC
  let n : Nat := N2
  have hEq : W n = Z := by
    apply hCinj (Bt n) (hBtPos n) (hN2 n le_rfl) (hWC n) hZC
    have hend := hWend n
    rw [← hBtSq n] at hend
    simpa only [lExp, Real.sqrt_sq_eq_abs, abs_of_nonneg (hBtPos n).le] using hend
  have hZmin : (Z, sigmat n) ∈ lMinDomain S D T x := by
    simpa only [hEq] using hWmin n
  have hmem : Z ∈ lInjDomain (E := E) S D T x (taut n) := by
    refine ⟨sigmat n, ?_, hZmin⟩
    dsimp only [sigmat, sigma, taut]
    have ht := htauPos (n + N)
    change 0 < tau (n + N) at ht
    linarith
  exact htauBad (n + N) hmem

end DifferentialGeometry.RicciFlow

end
end


set_option autoImplicit false

noncomputable section

open Bundle Filter Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] in
private theorem original_inj_min_nonconj
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (I := I) (S.metric t) y 4
          (S.rm04 t y) ≤ K)
    (tau : ℝ) (htau : 0 < tau) {Z : E}
    (hZ : Z ∈ lInjDomain S D T x tau) :
    (Z, tau) ∈ lMinDomain S D T x ∧ ¬ IsLConjugate S D T x Z tau := by
  obtain ⟨sigma, hlt, hmin⟩ := hZ
  obtain ⟨K, hK⟩ := exists_rm_bound_on_slab_of_mem_lMinDomain S T x hRm hmin
  exact ⟨lMinDomain_down_of_rm S hS K T x Z hmin htau hlt.le hK,
    lMinVec_nconj_lt_of_rm S hS K T x hmin hlt hK⟩

theorem lRedJac_mul_src_contOn_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (I := I) (S.metric t) y 4
          (S.rm04 t y) ≤ K)
    (tau : ℝ) (htau : 0 < tau) :
    ContinuousOn
      (fun Z : E ↦ lReducedJacobian S D T x Z tau * lSourceDensity S T x)
      (lInjDomain S D T x tau) := by
  let U : Set E := lInjDomain S D T x tau
  obtain ⟨Φ, hsource, _himage, hmap⟩ :=
    exists_lExpPartial_of_rm S hS T hg x hRm tau htau
  let Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 :=
    { toPartialEquiv := Φ.toPartialEquiv
      open_source := Φ.open_source
      open_target := Φ.open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le (by norm_num)
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le (by norm_num) }
  have hΨsource : Ψ.source = U := hsource
  have hΨmap : EqOn Ψ (fun Z : E ↦ lExp S D T x Z tau) Ψ.source := by
    intro Z hZ
    apply hmap
    change Z ∈ U
    rw [← hΨsource]
    exact hZ
  have hmin (Z : E) (hZ : Z ∈ U) :
      (Z, tau) ∈ lMinDomain S D T x ∧ ¬ IsLConjugate S D T x Z tau :=
    original_inj_min_nonconj S hS T x hRm tau htau hZ
  have hdom (Z : E) (hZ : Z ∈ U) :
      (Z, tau) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x Z tau).mp (hmin Z hZ).1).1
  have hden : ContinuousOn (fun Z : E ↦ lExpDensity S D T x Z tau) U := by
    have hpd : ContinuousOn
        (Analysis.Integration.Measure.Parametric.paramDensity (I := I) (S.metric (T - tau)) Ψ) U := by
      simpa only [hΨsource] using
        Analysis.Integration.Measure.Parametric.paramDensity_contOn (I := I) (S.metric (T - tau)) Ψ
    apply hpd.congr
    intro Z hZ
    exact (paramDensity_eq_lExpDensity_of_eqOn S T x tau Ψ hΨmap Z
      (by simpa only [hΨsource] using hZ)).symm
  have hact : ContinuousOn
      (fun Z : E ↦ lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 (Real.sqrt tau)) U := by
    intro Z hZ
    have hreg : Real.sqrt tau ∈ lRegularizedDomain S D T x Z :=
      ((mem_lExpPosDom S T x Z tau).mp (hdom Z hZ)).2.2
    have hjoint := continuousAt_lRegularizedAction_lRegularizedCurve
      (I := I) S hS T x (Real.sqrt_pos.mpr htau) hreg
    change ContinuousWithinAt
      ((fun p : E × ℝ ↦
        lRegularizedAction S T (lRegularizedCurve S D T x p.1) 0 p.2) ∘
          fun W : E ↦ (W, Real.sqrt tau)) U Z
    exact (ContinuousAt.comp (f := fun W : E ↦ (W, Real.sqrt tau))
      hjoint (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hl : ContinuousOn
      (fun Z : E ↦ redLength S T x (lExp S D T x Z tau) tau) U := by
    apply (hact.div_const (2 * Real.sqrt tau)).congr
    intro Z hZ
    have hcost := ((mem_lMinDomain S T x Z tau).mp (hmin Z hZ).1).2
    have hlen : lLength S T (fun r : ℝ ↦ lExp S D T x Z r) 0 tau =
        lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 (Real.sqrt tau) := by
      change lLength S T (squareRootReparametrization (lRegularizedCurve S D T x Z)) 0 tau = _
      exact lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T (lRegularizedCurve S D T x Z) tau htau.le
    change lCost S T x (lExp S D T x Z tau) tau / (2 * Real.sqrt tau) = _
    exact congrArg (fun q : ℝ ↦ q / (2 * Real.sqrt tau))
      (hcost.symm.trans hlen)
  have hcore : ContinuousOn
      (fun Z : E ↦
        -redLength S T x (lExp S D T x Z tau) tau -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) U :=
    (hl.neg.sub continuousOn_const).sub continuousOn_const
  have hred : ContinuousOn
      (fun Z : E ↦ redDensity S T x (lExp S D T x Z tau) tau) U := by
    change ContinuousOn
      (Real.exp ∘ fun Z : E ↦
        -redLength S T x (lExp S D T x Z tau) tau -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) U
    exact Real.continuous_exp.comp_continuousOn hcore
  exact (hden.mul hred).congr fun Z hZ ↦
    lRedJac_mul_src_of_nonconj S T x Z tau (hdom Z hZ) (hmin Z hZ).2

variable [ConnectedSpace M]

theorem redVolume_zero_lim_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (I := I) (S.metric t) y 4
          (S.rm04 t y) ≤ K)
    (hT : T ∈ D.regular) :
    Tendsto (fun tau : ℝ ↦ DifferentialGeometry.RicciFlow.redVolume S T x tau)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ≥0∞)) := by
  classical
  let F : ℝ → E → ℝ≥0∞ := fun tau Z ↦
    (lInjDomain S D T x tau).indicator
      (fun W ↦ ENNReal.ofReal
        (lReducedJacobian S D T x W tau * lSourceDensity S T x)) Z
  let G : E → ℝ≥0∞ := fun Z ↦ ENNReal.ofReal (lSourceGaussian S T x Z)
  obtain ⟨a, b, hTab, hreg⟩ := D.exists_Icc_regular hT
  have hsmall : ∀ᶠ tau in 𝓝[>] (0 : ℝ), tau < T - a := by
    have hTa : 0 < T - a := sub_pos.mpr hTab.1
    exact (tendsto_order.1
      (tendsto_id.mono_left nhdsWithin_le_nhds)).2 (T - a) hTa
  have hslab : ∀ᶠ tau in 𝓝[>] (0 : ℝ), Icc (T - tau) T ⊆ D.regular := by
    filter_upwards [hsmall] with tau htau
    exact (Icc_subset_Icc (by linarith only [htau]) hTab.2.le).trans hreg
  have hmeas : ∀ᶠ tau in 𝓝[>] (0 : ℝ), Measurable (F tau) := by
    filter_upwards [self_mem_nhdsWithin] with tau htau
    have hU := (lInj_isOpen_of_rm S hS T hg x hRm tau).measurableSet
    have hcont := lRedJac_mul_src_contOn_of_rm S hS T hg x hRm tau htau
    change Measurable ((lInjDomain S D T x tau).piecewise
      (ENNReal.ofReal ∘ fun Z ↦ lReducedJacobian S D T x Z tau * lSourceDensity S T x) 0)
    exact ContinuousOn.measurable_piecewise
      (ENNReal.continuous_ofReal.comp_continuousOn hcont)
      continuous_zero.continuousOn hU
  have hbound : ∀ᶠ tau in 𝓝[>] (0 : ℝ),
      ∀ᵐ Z ∂modelHaar (E := E), F tau Z ≤ G Z := by
    filter_upwards [self_mem_nhdsWithin] with tau htau
    apply ae_of_all
    intro Z
    by_cases hZ : Z ∈ lInjDomain (E := E) (I := I) S D T x tau
    · simp only [F, G, Set.indicator_of_mem hZ]
      exact lRedJac_src_le_of_rm S hS T x hRm tau htau hZ
    · simp only [F, Set.indicator_of_notMem hZ, zero_le]
  have hfin : ∫⁻ Z : E, G Z ∂modelHaar (E := E) ≠ (⊤ : ℝ≥0∞) := by
    rw [show (∫⁻ Z : E, G Z ∂modelHaar (E := E)) = 1 by
      simpa only [G] using lSourceGaussian_mass S T x]
    simp
  have hlim : ∀ᵐ Z ∂modelHaar (E := E),
      Tendsto (fun tau : ℝ ↦ F tau Z)
        (𝓝[>] (0 : ℝ)) (𝓝 (G Z)) := by
    apply ae_of_all
    intro Z
    have hZev := lInj_eventually_of_rm S hS T hg x hRm Z hT
    obtain ⟨rho, hZrho⟩ := hZev.exists
    obtain ⟨sigma, _hrhosigma, hminSigma⟩ := hZrho
    obtain ⟨K, hK⟩ := exists_rm_bound_on_slab_of_mem_lMinDomain S T x hRm hminSigma
    have hraw := (lRedJac_tau_lim_of_rm S hS K T x Z hminSigma hK).mul_const
      (lSourceDensity S T x)
    have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hraw
    have hFeq : (fun tau : ℝ ↦ F tau Z) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun tau ↦ ENNReal.ofReal
          (lReducedJacobian S D T x Z tau * lSourceDensity S T x)) := by
      filter_upwards [hZev] with tau hZ
      change (lInjDomain S D T x tau).indicator
          (fun W ↦ ENNReal.ofReal
            (lReducedJacobian S D T x W tau * lSourceDensity S T x)) Z = _
      exact Set.indicator_of_mem hZ _
    simpa only [G, lSourceGaussian_eq_metric_norm, Function.comp_apply, mul_assoc,
      mul_comm, mul_left_comm] using hof.congr' hFeq.symm
  have hDCT : Tendsto (fun tau : ℝ ↦ ∫⁻ Z : E, F tau Z ∂modelHaar (E := E))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫⁻ Z : E, G Z ∂modelHaar (E := E))) :=
    tendsto_lintegral_filter_of_dominated_convergence G hmeas hbound hfin hlim
  have hmass : (∫⁻ Z : E, G Z ∂modelHaar (E := E)) = 1 :=
    by simpa only [G] using lSourceGaussian_mass S T x
  rw [hmass] at hDCT
  apply hDCT.congr'
  filter_upwards [self_mem_nhdsWithin, hslab] with tau htau hslab_tau
  rw [redVolume_lint_of_rm S hS T hg x hRm tau htau hslab_tau]
  exact lintegral_indicator (lInj_isOpen_of_rm S hS T hg x hRm tau).measurableSet _

end DifferentialGeometry.RicciFlow

end
