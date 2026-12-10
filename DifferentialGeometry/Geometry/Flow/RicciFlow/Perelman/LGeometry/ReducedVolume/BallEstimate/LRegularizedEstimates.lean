module

public import DifferentialGeometry.Geometry.Metric.Family.CurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobian.SourceGaussian
public import DifferentialGeometry.Analysis.ODE.InnerProductComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FlowBall.Functional

public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle MeasureTheory Set
open scoped ENNReal _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Analysis.Parabolic.Euclidean

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
theorem lGrad_scale [CompactSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    {t₀ t₁ rho : Real} (hreg : Icc t₀ t₁ ⊆ D.regular)
    (hrho : 0 < rho) :
    ∃ A : Real, 0 ≤ A ∧ ∀ r : Real, 0 < r → r ≤ rho →
      ∀ t ∈ Icc t₀ t₁, ∀ x (v : TangentSpace I x),
        |(S.metric t).inner x
            (gradientFun (I := I) (S.metric t) (S.scalar t) x) v| ≤
          (A / r ^ 3) * Real.sqrt ((S.metric t).inner x v v) := by
  obtain ⟨C, hC, hgrad⟩ := lGrad_bound (I := I) S hS hreg
  refine ⟨C * rho ^ 3, mul_nonneg hC (by positivity), ?_⟩
  intro r hr hrle t ht x v
  have hrpow : r ^ 3 ≤ rho ^ 3 :=
    pow_le_pow_left₀ hr.le hrle 3
  have hscale : C ≤ C * rho ^ 3 / r ^ 3 := by
    rw [le_div_iff₀ (pow_pos hr 3)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hrpow hC
  exact (hgrad t ht x v).trans
    (mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg _))

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank Real E)] in
omit [SigmaCompactSpace M] in
theorem lRegularizedRicci_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (time : Analysis.TimeInterval.RealTimeInterval.FlowTime D) (B : Noncollapsing.FlowMetricBall S time)
    (hB : B.IsRmControlled) {alpha : Real → M} {s : Real}
    (htime : (time : Real) - s ^ 2 ∈
      Icc ((time : Real) - B.radius ^ 2) (time : Real))
    (hpoint : alpha s ∈ B.setAt ((time : Real) - s ^ 2)) :
    |S.ricciAt ((time : Real) - s ^ 2) (alpha s)
        (vec2 (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s))| ≤
      (Module.finrank Real E : Real) ^ 2 *
        Real.sqrt (1 / B.radius ^ 4) *
          lRegularizedSpeedSq S (time : Real) alpha s := by
  have hcurv : Noncollapsing.FlowMetricBall.rmNormSq S ((time : Real) - s ^ 2) (alpha s) ≤
      1 / B.radius ^ 4 := by
    apply (le_div_iff₀ (pow_pos B.radius_pos 4)).2
    simpa only [mul_comm] using
      hB.2 ((time : Real) - s ^ 2) htime (alpha s) hpoint
  have hquad := DifferentialGeometry.Geometry.Metric.Family.ricci_quadratic_form_bound_of_solution_curvature_bound
    (I := I) S (alpha s)
    (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) hcurv
  rw [← metricRicciAt_apply_eq_ricciTensor] at hquad
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, lRegularizedSpeedSq] using hquad

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] in
omit [SigmaCompactSpace M] in
theorem lRegularizedSpeed_ball [CompactSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (time : Analysis.TimeInterval.RealTimeInterval.FlowTime D) (B : Noncollapsing.FlowMetricBall S time)
    (hB : B.IsRmControlled) {rho t₀ t₁ : Real}
    (hrho : 0 < rho) (hBrho : B.radius ≤ rho)
    (hreg : Icc t₀ t₁ ⊆ D.regular)
    {alpha : Real → M} {J : Set Real}
    {Z : TangentSpace I B.center}
    (halpha : IsLRegularizedCurveOn S D (time : Real) alpha J B.center Z)
    (a b R : Real) (hJ : uIcc a b ⊆ J)
    (hsR : ∀ s ∈ uIcc a b, |s| ≤ R)
    (htime : ∀ s ∈ uIcc a b,
      (time : Real) - s ^ 2 ∈ Icc t₀ t₁ ∩
        Icc ((time : Real) - B.radius ^ 2) (time : Real))
    (hpoint : ∀ s ∈ uIcc a b,
      alpha s ∈ B.setAt ((time : Real) - s ^ 2)) :
    ∃ C : Real, 0 ≤ C ∧
      lRegularizedSpeedSq S (time : Real) alpha b ≤
        Real.exp ((1 + 2 * C * R ^ 2 + 4 * C * R) * |b - a|) *
          (lRegularizedSpeedSq S (time : Real) alpha a +
            (1 + 2 * C * R ^ 2) /
              (1 + 2 * C * R ^ 2 + 4 * C * R)) := by
  obtain ⟨A, hA, hgradA⟩ := lGrad_scale (I := I) S hS hreg hrho
  let Cgrad : Real := A / B.radius ^ 3
  let Cric : Real := (Module.finrank Real E : Real) ^ 2 *
    Real.sqrt (1 / B.radius ^ 4)
  let C : Real := max Cgrad Cric
  have hCgrad : 0 ≤ Cgrad := by
    exact div_nonneg hA (pow_nonneg B.radius_pos.le 3)
  have hCric : 0 ≤ Cric := by
    exact mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hC : 0 ≤ C := le_max_of_le_left hCgrad
  refine ⟨C, hC, ?_⟩
  apply lRegularizedSpeedSq_le_of_gradient_ricci_bounds (I := I) S hS (time : Real) halpha
    a b C C R hC hC hJ hsR
  · intro s hs
    have hgrad := hgradA B.radius B.radius_pos hBrho
      ((time : Real) - s ^ 2) (htime s hs).1 (alpha s)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)
    exact hgrad.trans (mul_le_mul_of_nonneg_right
      (le_max_left Cgrad Cric) (Real.sqrt_nonneg _))
  · intro s hs
    have hric := lRegularizedRicci_le (I := I) S time B hB
      (htime s hs).2 (hpoint s hs)
    exact hric.trans (mul_le_mul_of_nonneg_right
      (le_max_right Cgrad Cric)
      (lRegularizedSpeedSq_nonneg (I := I) S (time : Real) alpha s))

private theorem div_one_sub_le {x : Real} (hx : x ≤ 1 / 4) :
    1 / (1 - x) ≤ 4 / 3 := by
  apply (div_le_iff₀ (by linarith [hx])).2
  nlinarith [hx]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem lRegularizedSpeed_fixed
    {F : Type uE} [NormedAddCommGroup F] [InnerProductSpace Real F]
    [FiniteDimensional Real F]
    {G : Type uH} [TopologicalSpace G]
    {J : ModelWithCorners Real F G} [J.Boundaryless]
    {N : Type u} [PseudoMetricSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N] [T2Space N] [CompactSpace N]
    {D' : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (hS : IsSolutionOn (I := J) S D')
    (time : Analysis.TimeInterval.RealTimeInterval.FlowTime D') {rho : Real} (hrho : 0 < rho)
    (hreg : Icc ((time : Real) - rho ^ 2) (time : Real) ⊆ D'.regular)
    (A : Real) (hA : 0 ≤ A)
    (hgrad : ∀ r : Real, 0 < r → r ≤ rho →
      ∀ t ∈ Icc ((time : Real) - rho ^ 2) (time : Real),
        ∀ x : N, ∀ v : TangentSpace J x,
          |(S.metric t).inner x
              (gradientFun (I := J) (S.metric t) (S.scalar t) x) v| ≤
            (A / r ^ 3) * Real.sqrt ((S.metric t).inner x v v))
    {eps : Real} (heps : 0 < eps) (heps32 : eps ≤ 1 / 32)
    (hsqrtC : Real.sqrt eps *
      (rho + 2 * A + 4 * (Module.finrank Real F : Real) ^ 2 + 1) ≤ 1 / 4)
    (B : Noncollapsing.FlowMetricBall S time) (hBrho : B.radius ≤ rho)
    (hB : B.IsRmControlled) (Z : TangentSpace J B.center)
    (hZ : Real.sqrt ((S.metric (time : Real)).inner B.center Z Z) ≤
      1 / (8 * Real.sqrt eps)) {s : Real}
    (hs : s ∈ Icc (0 : Real) (Real.sqrt eps * B.radius))
    (hpoint : ∀ q ∈ Icc (0 : Real) s,
      lRegularizedCurve S D' (time : Real) B.center Z q ∈
        B.setAt ((time : Real) - q ^ 2)) :
    lRegularizedSpeedSq S (time : Real)
      (lRegularizedCurve S D' (time : Real) B.center Z) s ≤ 1 / (8 * eps) := by
  let n : Real := Module.finrank Real F
  let C : Real := rho + 2 * A + 4 * n ^ 2 + 1
  let b : Real := Real.sqrt eps * B.radius
  have heps1 : eps ≤ 1 := by linarith
  have hsqrtC' : Real.sqrt eps * C ≤ 1 / 4 := by
    simpa only [C, n] using hsqrtC
  have heps_le_sqrt : eps ≤ Real.sqrt eps := by
    nlinarith [Real.sq_sqrt heps.le, Real.sqrt_nonneg eps]
  have hsqrteps : 0 < Real.sqrt eps := Real.sqrt_pos.2 heps
  have hbpos : 0 < b := mul_pos hsqrteps B.radius_pos
  have hbRho : b ≤ rho := by
    have hsqrt1 : Real.sqrt eps ≤ 1 := by
      nlinarith [Real.sq_sqrt heps.le, Real.sqrt_nonneg eps]
    dsimp only [b]
    calc
      Real.sqrt eps * B.radius ≤ 1 * B.radius :=
        mul_le_mul_of_nonneg_right hsqrt1 B.radius_pos.le
      _ ≤ rho := by simpa only [one_mul] using hBrho
  have hbSq : b ^ 2 = eps * B.radius ^ 2 := by
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt heps.le]
  have hslab : Icc ((time : Real) - b ^ 2) (time : Real) ⊆ D'.regular := by
    intro t ht
    apply hreg
    constructor
    · have hbSqLe : b ^ 2 ≤ rho ^ 2 :=
        (sq_le_sq₀ hbpos.le hrho.le).2 hbRho
      linarith [ht.1]
    · exact ht.2
  have hbdom : b ∈ lRegularizedDomain S D' (time : Real) B.center Z :=
    mem_lRegularizedDomain_of_time_slab S hS (time : Real) B.center Z b hbpos.le hslab
  have halpha : IsLRegularizedCurveOn S D' (time : Real)
      (lRegularizedCurve S D' (time : Real) B.center Z) (Icc (0 : Real) b)
      B.center Z := by
    simpa only [Set.uIcc_of_le hbpos.le] using
      lRegularizedCurve_isLRegularizedCurveOn (I := J) S hS (time : Real) B.center Z hbpos hbdom
  let a : Real := A / B.radius ^ 3
  let K : Real := n ^ 2 * Real.sqrt (1 / B.radius ^ 4)
  have ha : 0 ≤ a := div_nonneg hA (pow_nonneg B.radius_pos.le 3)
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg n) (Real.sqrt_nonneg _)
  have hsle : s ≤ b := hs.2
  have hsub : Set.uIcc (0 : Real) s ⊆ Icc (0 : Real) b := by
    intro q hq
    have hq' : q ∈ Icc (0 : Real) s := by
      simpa only [Set.uIcc_of_le hs.1] using hq
    exact ⟨hq'.1, hq'.2.trans hsle⟩
  have htime : ∀ q ∈ Icc (0 : Real) b,
      (time : Real) - q ^ 2 ∈
        Icc ((time : Real) - rho ^ 2) (time : Real) ∩
          Icc ((time : Real) - B.radius ^ 2) (time : Real) := by
    intro q hq
    have hqb : q ^ 2 ≤ b ^ 2 :=
      (sq_le_sq₀ hq.1 hbpos.le).2 hq.2
    have hbeps : b ^ 2 ≤ B.radius ^ 2 := by
      rw [hbSq]
      nlinarith [sq_nonneg B.radius]
    have hbrho : b ^ 2 ≤ rho ^ 2 :=
      (sq_le_sq₀ hbpos.le hrho.le).2 hbRho
    exact ⟨⟨by linarith, by nlinarith [sq_nonneg q]⟩,
      ⟨by linarith, by nlinarith [sq_nonneg q]⟩⟩
  have hgr := lRegularizedSpeedSq_le_of_gradient_ricci_bounds (I := J) S hS (time : Real) halpha
    0 s a K b ha hK (fun _ hq ↦ hsub hq)
    (fun q hq ↦ by
      have hqI := hsub hq
      rw [abs_of_nonneg hqI.1]
      exact hqI.2)
    (fun q hq ↦ by
      have hqI := hsub hq
      simpa only [a, lRegularizedSpeedSq] using hgrad B.radius B.radius_pos hBrho
        ((time : Real) - q ^ 2) (htime q hqI).1
        (lRegularizedCurve S D' (time : Real) B.center Z q)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) (lRegularizedCurve S D' (time : Real) B.center Z) q))
    (fun q hq ↦ by
      have hqS : q ∈ Icc (0 : Real) s := by
        simpa only [Set.uIcc_of_le hs.1] using hq
      have hqI := hsub hq
      simpa only [K, n] using lRegularizedRicci_le (I := J) S time B hB
        (htime q hqI).2 (hpoint q hqS))
  have hU0 : lRegularizedSpeedSq S (time : Real)
      (lRegularizedCurve S D' (time : Real) B.center Z) 0 =
        4 * (S.metric (time : Real)).inner B.center Z Z := by
    dsimp only [lRegularizedSpeedSq]
    norm_num only [zero_pow, sub_zero]
    rw [lRegularizedCurve_zero, lRegularizedCurve_velocity_zero S hS (time : Real) B.center Z
      (hreg ⟨by nlinarith [sq_nonneg rho], le_rfl⟩)]
    calc
      (S.metric (time : Real)).inner B.center ((2 : Real) • Z)
          ((2 : Real) • Z) =
        (2 : Real) * 2 *
          (S.metric (time : Real)).inner B.center Z Z :=
            metric_smul2 (I := J) (S.metric (time : Real)) (2 : Real) Z
      _ = 4 * (S.metric (time : Real)).inner B.center Z Z := by ring
  have hZsq : (S.metric (time : Real)).inner B.center Z Z ≤
      (1 / (8 * Real.sqrt eps)) ^ 2 := by
    have hq0 : 0 ≤ (S.metric (time : Real)).inner B.center Z Z := by
      by_cases hzero : Z = 0
      · subst Z
        rw [((S.metric (time : Real)).inner B.center).map_zero,
          zero_apply]
      · exact ((S.metric (time : Real)).pos B.center Z hzero).le
    rw [← Real.sq_sqrt hq0]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).2 hZ
  have hU0le : lRegularizedSpeedSq S (time : Real)
      (lRegularizedCurve S D' (time : Real) B.center Z) 0 ≤ 1 / (16 * eps) := by
    rw [hU0]
    calc
      4 * (S.metric (time : Real)).inner B.center Z Z ≤
          4 * (1 / (8 * Real.sqrt eps)) ^ 2 :=
        mul_le_mul_of_nonneg_left hZsq (by norm_num)
      _ = 1 / (16 * eps) := by
        rw [div_pow, mul_pow, Real.sq_sqrt heps.le]
        field_simp [heps.ne']
        ring
  have hscaleK : B.radius ^ 2 * K = n ^ 2 := by
    simpa only [K, n] using sq_mul_sq_mul_sqrt_inv_pow_four (Module.finrank Real F) B.radius_pos
  have hb3a : a * b ^ 2 * b = A * eps * Real.sqrt eps := by
    dsimp only [a, b]
    rw [mul_pow, Real.sq_sqrt heps.le]
    field_simp [B.radius_pos.ne']
  have hb2K : K * b * b = n ^ 2 * eps := by
    calc
      K * b * b = B.radius ^ 2 * K * (Real.sqrt eps) ^ 2 := by
        dsimp only [b]
        ring
      _ = B.radius ^ 2 * K * eps := by rw [Real.sq_sqrt heps.le]
      _ = n ^ 2 * eps := by rw [hscaleK]
  let k : Real := 1 + 2 * a * b ^ 2 + 4 * K * b
  let d₁ : Real := 1 + 2 * a * b ^ 2
  have hk : 0 < k := by
    dsimp only [k]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (mul_nonneg (by norm_num) ha) (sq_nonneg b)))
      (mul_nonneg (mul_nonneg (by norm_num) hK) hbpos.le)
  have hd₁ : 0 < d₁ := by
    dsimp only [d₁]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg (by norm_num) ha) (sq_nonneg b))
  have hratio : d₁ / k ≤ 1 := by
    rw [div_le_one hk]
    dsimp only [d₁, k]
    exact le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) hK) hbpos.le)
  have hsabs : |s - 0| ≤ b := by
    rw [sub_zero, abs_of_nonneg hs.1]
    exact hs.2
  have hepssqrt : eps * Real.sqrt eps ≤ Real.sqrt eps :=
    mul_le_of_le_one_left (Real.sqrt_nonneg eps) heps1
  have hexpArg : k * |s - 0| ≤ 1 / 4 := by
    have hkb : k * |s - 0| ≤ k * b :=
      mul_le_mul_of_nonneg_left hsabs hk.le
    have hcore : k * b = b + 2 * (a * b ^ 2 * b) + 4 * (K * b * b) := by
      dsimp only [k]
      ring
    calc
      k * |s - 0| ≤ k * b := hkb
      _ = b + 2 * (a * b ^ 2 * b) + 4 * (K * b * b) := hcore
      _ = Real.sqrt eps * B.radius +
          2 * (A * eps * Real.sqrt eps) + 4 * (n ^ 2 * eps) := by
        rw [hb3a, hb2K]
      _ ≤ Real.sqrt eps * (rho + 2 * A + 4 * n ^ 2) := by
        have h₁ : Real.sqrt eps * B.radius ≤ Real.sqrt eps * rho :=
          mul_le_mul_of_nonneg_left hBrho (Real.sqrt_nonneg eps)
        have h₂ : A * eps * Real.sqrt eps ≤ A * Real.sqrt eps := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hepssqrt hA
        have h₃ : n ^ 2 * eps ≤ n ^ 2 * Real.sqrt eps :=
          mul_le_mul_of_nonneg_left heps_le_sqrt (sq_nonneg n)
        calc
          Real.sqrt eps * B.radius + 2 * (A * eps * Real.sqrt eps) +
                4 * (n ^ 2 * eps) ≤
              Real.sqrt eps * rho + 2 * (A * Real.sqrt eps) +
                4 * (n ^ 2 * Real.sqrt eps) :=
            add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
              (mul_le_mul_of_nonneg_left h₃ (by norm_num))
          _ = Real.sqrt eps * (rho + 2 * A + 4 * n ^ 2) := by ring
      _ ≤ Real.sqrt eps * C := by
        dsimp only [C]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
          (Real.sqrt_nonneg eps)
      _ ≤ 1 / 4 := hsqrtC'
  have hexp : Real.exp (k * |s - 0|) ≤ 4 / 3 := by
    have harg0 : 0 ≤ k * |s - 0| :=
      mul_nonneg hk.le (abs_nonneg _)
    calc
      Real.exp (k * |s - 0|) ≤ 1 / (1 - k * |s - 0|) :=
        Real.exp_bound_div_one_sub_of_interval harg0 (by linarith [hexpArg])
      _ ≤ 4 / 3 := div_one_sub_le hexpArg
  have hterm : 0 ≤ lRegularizedSpeedSq S (time : Real)
        (lRegularizedCurve S D' (time : Real) B.center Z) 0 + d₁ / k :=
    add_nonneg (lRegularizedSpeedSq_nonneg (I := J) S (time : Real)
      (lRegularizedCurve S D' (time : Real) B.center Z) 0) (div_nonneg hd₁.le hk.le)
  calc
    lRegularizedSpeedSq S (time : Real)
        (lRegularizedCurve S D' (time : Real) B.center Z) s ≤
      Real.exp (k * |s - 0|) *
        (lRegularizedSpeedSq S (time : Real)
          (lRegularizedCurve S D' (time : Real) B.center Z) 0 + d₁ / k) := by
        simpa only [k, d₁] using hgr
    _ ≤ (4 / 3 : Real) *
        (lRegularizedSpeedSq S (time : Real)
          (lRegularizedCurve S D' (time : Real) B.center Z) 0 + d₁ / k) :=
      mul_le_mul_of_nonneg_right hexp hterm
    _ ≤ (4 / 3 : Real) * (1 / (16 * eps) + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add hU0le hratio
    _ ≤ 1 / (8 * eps) := by
      field_simp [heps.ne']
      nlinarith [heps32]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lRegularizedSpeed_scale
    {F : Type uE} [NormedAddCommGroup F] [InnerProductSpace Real F]
    [FiniteDimensional Real F]
    {G : Type uH} [TopologicalSpace G]
    {J : ModelWithCorners Real F G} [J.Boundaryless]
    {N : Type u} [PseudoMetricSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N] [T2Space N] [CompactSpace N]
    {D' : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (hS : IsSolutionOn (I := J) S D')
    (time : Analysis.TimeInterval.RealTimeInterval.FlowTime D') {rho : Real} (hrho : 0 < rho)
    (hreg : Icc ((time : Real) - rho ^ 2) (time : Real) ⊆ D'.regular) :
    ∃ eps₀ : Real, 0 < eps₀ ∧
      ∀ eps : Real, 0 < eps → eps ≤ eps₀ →
        ∀ B : Noncollapsing.FlowMetricBall S time, B.radius ≤ rho → B.IsRmControlled →
          ∀ Z : TangentSpace J B.center,
            Real.sqrt ((S.metric (time : Real)).inner B.center Z Z) ≤
                1 / (8 * Real.sqrt eps) →
              let b := Real.sqrt eps * B.radius
              ∀ s ∈ Icc (0 : Real) b,
                (∀ q ∈ Icc (0 : Real) s,
                  lRegularizedCurve S D' (time : Real) B.center Z q ∈
                    B.setAt ((time : Real) - q ^ 2)) →
                lRegularizedSpeedSq S (time : Real)
                  (lRegularizedCurve S D' (time : Real) B.center Z) s ≤ 1 / (8 * eps) := by
  obtain ⟨A, hA, hgrad⟩ := lGrad_scale (I := J) S hS hreg hrho
  let n : Real := Module.finrank Real F
  let C : Real := rho + 2 * A + 4 * n ^ 2 + 1
  have hC : 0 < C := by
    dsimp only [C, n]
    nlinarith [hrho, hA, sq_nonneg (Module.finrank Real F : Real)]
  let d : Real := 1 / (4 * C)
  have hd : 0 < d := one_div_pos.mpr (mul_pos (by norm_num) hC)
  let eps₀ : Real := min (1 / 32 : Real) (d ^ 2)
  have heps₀ : 0 < eps₀ := lt_min (by norm_num) (sq_pos_of_pos hd)
  refine ⟨eps₀, heps₀, ?_⟩
  intro eps heps heps₀ B hBrho hB Z hZ
  dsimp only
  intro s hs hpoint
  have heps32 : eps ≤ 1 / 32 :=
    heps₀.trans (min_le_left (1 / 32 : Real) (d ^ 2))
  have hepsd : eps ≤ d ^ 2 :=
    heps₀.trans (min_le_right (1 / 32 : Real) (d ^ 2))
  have hsqrteps_le : Real.sqrt eps ≤ d := by
    rw [Real.sqrt_le_iff]
    exact ⟨hd.le, hepsd⟩
  have hsqrtC : Real.sqrt eps * C ≤ 1 / 4 := by
    calc
      Real.sqrt eps * C ≤ d * C :=
        mul_le_mul_of_nonneg_right hsqrteps_le hC.le
      _ = 1 / 4 := by
        dsimp only [d]
        field_simp [hC.ne']
  exact lRegularizedSpeed_fixed S hS time hrho hreg A hA hgrad heps heps32
    (by simpa only [C, n] using hsqrtC) B hBrho hB Z hZ hs hpoint

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
theorem lMetric_slab [CompactSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    {t₀ t₁ T : Real} (hreg : Icc t₀ t₁ ⊆ D.regular)
    (hT : T ∈ Icc t₀ t₁) :
    ∃ Q : Real, 1 ≤ Q ∧ ∀ t ∈ Icc t₀ t₁, ∀ x (v : TangentSpace I x),
      (S.metric T).inner x v v ≤
          Q * (S.metric t).inner x v v ∧
        (S.metric t).inner x v v ≤
          Q * (S.metric T).inner x v v := by
  let : CompleteSpace E := FiniteDimensional.completeSpace Real E
  obtain ⟨A, hA, hRic⟩ := lRicci_bound (I := I) S hS hreg
  refine ⟨Real.exp (2 * A * (t₁ - t₀)), ?_, ?_⟩
  · rw [show (1 : Real) = Real.exp 0 by simp]
    exact Real.exp_le_exp.mpr
      (mul_nonneg (mul_nonneg (by norm_num) hA) (by linarith [hT.1, hT.2]))
  · intro t ht x v
    have hderiv : ∀ s ∈ Icc t₀ t₁, ∀ w : TangentSpace I x,
        HasDerivAt (fun r : Real => (S.metric r).inner x w w)
          (deriv (fun r : Real => (S.metric r).inner x w w) s) s := by
      intro s hs w
      have hd : HasDerivAt (fun r : Real => (S.metric r).inner x w w)
          ((-2 : Real) * S.ricciAt s x (vec2 w w)) s :=
        (hS.equation ⟨s, hreg hs⟩ x w w).hasDerivAt (D.regular_mem_nhds (hreg hs))
      exact hd.congr_deriv hd.deriv.symm
    have hbound : ∀ s ∈ Icc t₀ t₁, ∀ w : TangentSpace I x,
        |deriv (fun r : Real => (S.metric r).inner x w w) s| ≤
          2 * A * (S.metric s).inner x w w := by
      intro s hs w
      have hd : HasDerivAt (fun r : Real => (S.metric r).inner x w w)
          ((-2 : Real) * S.ricciAt s x (vec2 w w)) s :=
        (hS.equation ⟨s, hreg hs⟩ x w w).hasDerivAt (D.regular_mem_nhds (hreg hs))
      rw [hd.deriv]
      have hric := hRic s hs x w
      calc
        |(-2 : Real) * S.ricciAt s x (vec2 w w)|
            = 2 * |S.ricciAt s x (vec2 w w)| := by
          rw [abs_mul]
          norm_num
        _ ≤ 2 * (A * (S.metric s).inner x w w) :=
          mul_le_mul_of_nonneg_left hric (by norm_num)
        _ = 2 * A * (S.metric s).inner x w w := by
          ring
    have hpair :=
      DifferentialGeometry.Analysis.ODE.metric_equivalent_of_deriv_bound
        (g := fun r => (S.metric r).inner x) A T hT hderiv hbound t ht v
    have hpair' : Real.exp (-(2 * A * |t - T|)) * (S.metric T).inner x v v ≤
          (S.metric t).inner x v v ∧
        (S.metric t).inner x v v ≤
          Real.exp (2 * A * |t - T|) * (S.metric T).inner x v v := by
      simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using hpair
    have hTnn : 0 ≤ (S.metric T).inner x v v := by
      by_cases hv : v = 0
      · subst v
        simp
      · exact ((S.metric T).pos x v hv).le
    have htnn : 0 ≤ (S.metric t).inner x v v := by
      by_cases hv : v = 0
      · subst v
        simp
      · exact ((S.metric t).pos x v hv).le
    have hQ : Real.exp (2 * A * |t - T|) ≤ Real.exp (2 * A * (t₁ - t₀)) := by
      apply Real.exp_le_exp.mpr
      have hcoef : 0 ≤ 2 * A := mul_nonneg (by norm_num) hA
      have habs : |t - T| ≤ t₁ - t₀ := by
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2, hT.1, hT.2]
      exact mul_le_mul_of_nonneg_left habs hcoef
    constructor
    · calc
        (S.metric T).inner x v v =
            Real.exp (2 * A * |t - T|) *
              (Real.exp (-(2 * A * |t - T|)) * (S.metric T).inner x v v) := by
          rw [← mul_assoc, ← Real.exp_add]
          have harg : 2 * A * |t - T| + -(2 * A * |t - T|) = 0 := by ring
          rw [harg, Real.exp_zero, one_mul]
        _ ≤ Real.exp (2 * A * |t - T|) * (S.metric t).inner x v v :=
          mul_le_mul_of_nonneg_left hpair'.1 (Real.exp_pos _).le
        _ ≤ Real.exp (2 * A * (t₁ - t₀)) * (S.metric t).inner x v v :=
          mul_le_mul_of_nonneg_right hQ htnn
    · exact hpair'.2.trans (mul_le_mul_of_nonneg_right hQ hTnn)

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
theorem lMetric_scale [CompactSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) {rho : Real} (hrho : 0 < rho)
    (hreg : Icc (T - rho ^ 2) T ⊆ D.regular) :
    ∃ A : Real, 0 ≤ A ∧ ∀ eps : Real, 0 ≤ eps → eps ≤ 1 →
      ∀ r : Real, 0 < r → r ≤ rho →
        ∀ t ∈ Icc (T - eps * r ^ 2) T, ∀ x (v : TangentSpace I x),
          (S.metric T).inner x v v ≤
              Real.exp (2 * A * eps * r ^ 2) *
                (S.metric t).inner x v v ∧
            (S.metric t).inner x v v ≤
              Real.exp (2 * A * eps * r ^ 2) *
                (S.metric T).inner x v v := by
  let : CompleteSpace E := FiniteDimensional.completeSpace Real E
  obtain ⟨A, hA, hRic⟩ := lRicci_bound (I := I) S hS hreg
  refine ⟨A, hA, ?_⟩
  intro eps heps heps1 r hr hrho' t ht x v
  have hr2 : r ^ 2 ≤ rho ^ 2 :=
    (sq_le_sq₀ hr.le hrho.le).2 hrho'
  have hepsr : eps * r ^ 2 ≤ rho ^ 2 := by
    calc
      eps * r ^ 2 ≤ 1 * r ^ 2 :=
        mul_le_mul_of_nonneg_right heps1 (sq_nonneg r)
      _ = r ^ 2 := one_mul _
      _ ≤ rho ^ 2 := hr2
  have hsub : Icc (T - eps * r ^ 2) T ⊆ Icc (T - rho ^ 2) T := by
    intro s hs
    exact ⟨by linarith [hs.1, hepsr], hs.2⟩
  have hT : T ∈ Icc (T - eps * r ^ 2) T :=
    ⟨by linarith [mul_nonneg heps (sq_nonneg r)], le_rfl⟩
  have hderiv : ∀ s ∈ Icc (T - eps * r ^ 2) T, ∀ w : TangentSpace I x,
      HasDerivAt (fun q : Real => (S.metric q).inner x w w)
        (deriv (fun q : Real => (S.metric q).inner x w w) s) s := by
    intro s hs w
    have hs' := hsub hs
    have hd : HasDerivAt (fun q : Real => (S.metric q).inner x w w)
        ((-2 : Real) * S.ricciAt s x (vec2 w w)) s :=
      (hS.equation ⟨s, hreg hs'⟩ x w w).hasDerivAt (D.regular_mem_nhds (hreg hs'))
    exact hd.congr_deriv hd.deriv.symm
  have hbound : ∀ s ∈ Icc (T - eps * r ^ 2) T, ∀ w : TangentSpace I x,
      |deriv (fun q : Real => (S.metric q).inner x w w) s| ≤
        2 * A * (S.metric s).inner x w w := by
    intro s hs w
    have hs' := hsub hs
    have hd : HasDerivAt (fun q : Real => (S.metric q).inner x w w)
        ((-2 : Real) * S.ricciAt s x (vec2 w w)) s :=
      (hS.equation ⟨s, hreg hs'⟩ x w w).hasDerivAt (D.regular_mem_nhds (hreg hs'))
    rw [hd.deriv]
    have hric := hRic s hs' x w
    calc
      |(-2 : Real) * S.ricciAt s x (vec2 w w)|
          = 2 * |S.ricciAt s x (vec2 w w)| := by
        rw [abs_mul]
        norm_num
      _ ≤ 2 * (A * (S.metric s).inner x w w) :=
        mul_le_mul_of_nonneg_left hric (by norm_num)
      _ = 2 * A * (S.metric s).inner x w w := by
        ring
  have hpair :=
    DifferentialGeometry.Analysis.ODE.metric_equivalent_of_deriv_bound
      (g := fun q => (S.metric q).inner x) A T hT hderiv hbound t ht v
  have hpair' : Real.exp (-(2 * A * |t - T|)) * (S.metric T).inner x v v ≤
        (S.metric t).inner x v v ∧
      (S.metric t).inner x v v ≤
        Real.exp (2 * A * |t - T|) * (S.metric T).inner x v v := by
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using hpair
  have hTnn : 0 ≤ (S.metric T).inner x v v := by
    by_cases hv : v = 0
    · subst v
      simp
    · exact ((S.metric T).pos x v hv).le
  have htnn : 0 ≤ (S.metric t).inner x v v := by
    by_cases hv : v = 0
    · subst v
      simp
    · exact ((S.metric t).pos x v hv).le
  have habs : |t - T| ≤ eps * r ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [ht.1]
  have hQ : Real.exp (2 * A * |t - T|) ≤ Real.exp (2 * A * eps * r ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hcoef : 0 ≤ 2 * A := mul_nonneg (by norm_num) hA
    calc
      2 * A * |t - T| ≤ 2 * A * (eps * r ^ 2) :=
        mul_le_mul_of_nonneg_left habs hcoef
      _ = 2 * A * eps * r ^ 2 := by ring
  constructor
  · calc
      (S.metric T).inner x v v =
          Real.exp (2 * A * |t - T|) *
            (Real.exp (-(2 * A * |t - T|)) * (S.metric T).inner x v v) := by
        rw [← mul_assoc, ← Real.exp_add]
        have harg : 2 * A * |t - T| + -(2 * A * |t - T|) = 0 := by ring
        rw [harg, Real.exp_zero, one_mul]
      _ ≤ Real.exp (2 * A * |t - T|) * (S.metric t).inner x v v :=
        mul_le_mul_of_nonneg_left hpair'.1 (Real.exp_pos _).le
      _ ≤ Real.exp (2 * A * eps * r ^ 2) * (S.metric t).inner x v v :=
        mul_le_mul_of_nonneg_right hQ htnn
  · exact hpair'.2.trans (mul_le_mul_of_nonneg_right hQ hTnn)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lExp_edist_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    (Z : TangentSpace I x) (tau C : Real)
    (hdom : Real.sqrt tau ∈ lRegularizedDomain S D T x Z)
    (hE : IntegrableOn (fun s ↦
      (S.metric T).inner (lRegularizedCurve S D T x Z s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (lRegularizedCurve S D T x Z) s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (lRegularizedCurve S D T x Z) s))
      (Icc 0 (Real.sqrt tau)))
    (hEC : curveEnergy (I := I) (S.metric T)
      (lRegularizedCurve S D T x Z) 0 (Real.sqrt tau) ≤ C) :
    riemannianEDistOf (I := I) (S.metric T) x
        (lExp S D T x Z tau) ≤
      ENNReal.ofReal (Real.sqrt (Real.sqrt tau) * Real.sqrt C) := by
  have hsqrt : (0 : Real) ≤ Real.sqrt tau := Real.sqrt_nonneg tau
  have hE' : IntegrableOn (fun s ↦
      (S.metric T).inner (lRegularizedCurve S D T x Z s)
        (mfderiv (modelWithCornersSelf Real Real) I
          (lRegularizedCurve S D T x Z) s (1 : Real))
        (mfderiv (modelWithCornersSelf Real Real) I
          (lRegularizedCurve S D T x Z) s (1 : Real)))
      (Icc 0 (Real.sqrt tau)) := by
    simpa only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity] using hE
  have hdist := edistOf_le_budget (I := I) (S.metric T) hsqrt
    (lRegularizedCurve_c1On S hS T x Z hdom) hE' hEC
  simpa only [lRegularizedCurve_zero, lExp, sub_zero] using hdist

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lExp_mem_ball
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (time : Analysis.TimeInterval.RealTimeInterval.FlowTime D) (B : Noncollapsing.FlowMetricBall S time)
    (Z : TangentSpace I B.center) (tau C : Real)
    (hdom : Real.sqrt tau ∈ lRegularizedDomain S D (time : Real) B.center Z)
    (hE : IntegrableOn (fun s ↦
      (S.metric (time : Real)).inner
        (lRegularizedCurve S D (time : Real) B.center Z s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (lRegularizedCurve S D (time : Real) B.center Z) s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (lRegularizedCurve S D (time : Real) B.center Z) s))
      (Icc 0 (Real.sqrt tau)))
    (hEC : curveEnergy (I := I) (S.metric (time : Real))
      (lRegularizedCurve S D (time : Real) B.center Z) 0 (Real.sqrt tau) ≤ C)
    (hreach : Real.sqrt (Real.sqrt tau) * Real.sqrt C < B.radius) :
    lExp S D (time : Real) B.center Z tau ∈ B.set := by
  have hdist := lExp_edist_le (I := I) S hS (time : Real) B.center Z tau C
    hdom hE hEC
  exact hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff B.radius_pos).2 hreach)

private theorem regularized_metric_argument_le {A rho eps r : Real}
    (hA : 0 ≤ A) (heps : 0 ≤ eps)
    (hepsM : eps ≤ 1 / (8 * (A * rho ^ 2 + 1)))
    (hrSq : r ^ 2 ≤ rho ^ 2) :
    2 * A * eps * r ^ 2 ≤ 1 / 4 := by
  have hden : 0 < A * rho ^ 2 + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hA (sq_nonneg rho)) zero_lt_one
  have hscale : eps * (A * rho ^ 2 + 1) ≤ 1 / 8 := by
    calc
      eps * (A * rho ^ 2 + 1) ≤
          (1 / (8 * (A * rho ^ 2 + 1))) * (A * rho ^ 2 + 1) :=
        mul_le_mul_of_nonneg_right hepsM hden.le
      _ = 1 / 8 := by field_simp [hden.ne']
  have hAr : A * r ^ 2 ≤ A * rho ^ 2 :=
    mul_le_mul_of_nonneg_left hrSq hA
  have hsmall : eps * (A * r ^ 2) ≤ 1 / 8 := by
    calc
      eps * (A * r ^ 2) ≤ eps * (A * rho ^ 2) :=
        mul_le_mul_of_nonneg_left hAr heps
      _ ≤ eps * (A * rho ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) heps
      _ ≤ 1 / 8 := hscale
  nlinarith only [hsmall]

private theorem sqrt_lt_two_of_le_four_thirds {Q : Real}
    (hQ : 0 ≤ Q) (hQle : Q ≤ 4 / 3) : Real.sqrt Q < 2 := by
  have hsq := Real.sq_sqrt hQ
  nlinarith only [hQle, hsq, Real.sqrt_nonneg Q]

private theorem regularized_energy_reach_lt_half {eps r t : Real}
    (heps : 0 < eps) (hr : 0 < r) (ht : 0 < t)
    (htSq : t ^ 2 ≤ eps * r ^ 2) :
    Real.sqrt (Real.sqrt (t ^ 2)) * Real.sqrt (t / (6 * eps)) < r / 2 := by
  have hC0 : 0 ≤ t / (6 * eps) :=
    div_nonneg ht.le (mul_nonneg (by norm_num) heps.le)
  have hepsr : 0 < eps * r ^ 2 := mul_pos heps (sq_pos_of_pos hr)
  have hleft0 : 0 ≤ Real.sqrt (Real.sqrt (t ^ 2)) * Real.sqrt (t / (6 * eps)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (sq_lt_sq₀ hleft0 (half_pos hr).le).1
  rw [mul_pow, Real.sqrt_sq_eq_abs, abs_of_pos ht,
    Real.sq_sqrt ht.le, Real.sq_sqrt hC0]
  field_simp [heps.ne']
  nlinarith only [htSq, hepsr]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lRegularizedRange_scale
    {F : Type uE} [NormedAddCommGroup F] [InnerProductSpace Real F]
    [FiniteDimensional Real F]
    {G : Type uH} [TopologicalSpace G]
    {J : ModelWithCorners Real F G} [J.Boundaryless]
    {N : Type u} [PseudoMetricSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N] [T2Space N] [CompactSpace N]
    {D' : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (hS : IsSolutionOn (I := J) S D')
    (time : Analysis.TimeInterval.RealTimeInterval.FlowTime D') {rho : Real} (hrho : 0 < rho)
    (hreg : Icc ((time : Real) - rho ^ 2) (time : Real) ⊆ D'.regular) :
    ∃ eps₀ : Real, 0 < eps₀ ∧
      ∀ eps : Real, 0 < eps → eps ≤ eps₀ →
        ∀ B : Noncollapsing.FlowMetricBall S time, B.radius ≤ rho → B.IsRmControlled →
          ∀ Z : TangentSpace J B.center,
            Real.sqrt ((S.metric (time : Real)).inner B.center Z Z) ≤
                1 / (8 * Real.sqrt eps) →
              let b := Real.sqrt eps * B.radius
              ∀ s ∈ Icc (0 : Real) b,
                riemannianEDistOf (I := J) (S.metric (time : Real))
                    B.center (lRegularizedCurve S D' (time : Real) B.center Z s) ≤
                    ENNReal.ofReal (B.radius / 2) ∧
                  lRegularizedCurve S D' (time : Real) B.center Z s ∈
                    B.setAt ((time : Real) - s ^ 2) := by
  obtain ⟨epsS, hepsS, hspeed⟩ :=
    lRegularizedSpeed_scale (J := J) S hS time hrho hreg
  obtain ⟨A, hA, hmetric⟩ :=
    lMetric_scale (I := J) S hS (time : Real) hrho hreg
  let epsM : Real := 1 / (8 * (A * rho ^ 2 + 1))
  have hden : 0 < A * rho ^ 2 + 1 := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg hA (sq_nonneg rho)) zero_lt_one
  have hepsM : 0 < epsM :=
    one_div_pos.mpr (mul_pos (by norm_num) hden)
  let eps₀ : Real := min epsS (min 1 epsM)
  have heps₀ : 0 < eps₀ := lt_min hepsS (lt_min zero_lt_one hepsM)
  refine ⟨eps₀, heps₀, ?_⟩
  intro eps heps heps₀ B hBrho hB Z hZ
  dsimp only
  have hepsS' : eps ≤ epsS := heps₀.trans (min_le_left epsS (min 1 epsM))
  have hepsOne : eps ≤ 1 :=
    heps₀.trans ((min_le_right epsS (min 1 epsM)).trans (min_le_left 1 epsM))
  have hepsM' : eps ≤ epsM :=
    heps₀.trans ((min_le_right epsS (min 1 epsM)).trans (min_le_right 1 epsM))
  have hrSq : B.radius ^ 2 ≤ rho ^ 2 :=
    (sq_le_sq₀ B.radius_pos.le hrho.le).2 hBrho
  let b : Real := Real.sqrt eps * B.radius
  have hsqrteps : 0 < Real.sqrt eps := Real.sqrt_pos.2 heps
  have hbpos : 0 < b := mul_pos hsqrteps B.radius_pos
  have hbSq : b ^ 2 = eps * B.radius ^ 2 := by
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt heps.le]
  have hepsr : eps * B.radius ^ 2 ≤ rho ^ 2 := by
    calc
      eps * B.radius ^ 2 ≤ 1 * B.radius ^ 2 :=
        mul_le_mul_of_nonneg_right hepsOne (sq_nonneg B.radius)
      _ ≤ rho ^ 2 := by simpa only [one_mul] using hrSq
  have hslab : Icc ((time : Real) - b ^ 2) (time : Real) ⊆ D'.regular := by
    intro t ht
    apply hreg
    rw [hbSq] at ht
    exact ⟨(sub_le_sub_left hepsr (time : Real)).trans ht.1, ht.2⟩
  have hbdom : b ∈ lRegularizedDomain S D' (time : Real) B.center Z :=
    mem_lRegularizedDomain_of_time_slab S hS (time : Real) B.center Z b hbpos.le hslab
  let alpha : Real → N := lRegularizedCurve S D' (time : Real) B.center Z
  have halpha : ContinuousOn alpha (Icc (0 : Real) b) := by
    exact (lRegularizedCurve_c1On S hS (time : Real) B.center Z hbdom).continuousOn
  let Q : Real := Real.exp (2 * A * eps * B.radius ^ 2)
  have harg0 : 0 ≤ 2 * A * eps * B.radius ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) heps.le)
      (sq_nonneg B.radius)
  have harg : 2 * A * eps * B.radius ^ 2 ≤ 1 / 4 :=
    regularized_metric_argument_le hA heps.le hepsM' hrSq
  have hQpos : 0 < Q := by
    dsimp only [Q]
    exact Real.exp_pos _
  have hQle : Q ≤ 4 / 3 := by
    calc
      Q ≤ 1 / (1 - 2 * A * eps * B.radius ^ 2) :=
        by
          dsimp only [Q]
          exact Real.exp_bound_div_one_sub_of_interval harg0
            (harg.trans_lt (by norm_num))
      _ ≤ 4 / 3 := div_one_sub_le harg
  have hsqrtQ : Real.sqrt Q < 2 :=
    sqrt_lt_two_of_le_four_thirds hQpos.le hQle
  let : RiemannianBundle (fun x : N ↦ TangentSpace J x) :=
    ⟨(S.metric (time : Real)).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle F
      (fun x : N ↦ TangentSpace J x) :=
    ⟨(S.metric (time : Real)).inner,
      (S.metric (time : Real)).contMDiff.continuous,
      fun _ _ _ ↦ rfl⟩
  let K : Set N := {y | riemannianEDistOf (I := J)
    (S.metric (time : Real)) B.center y ≤ ENNReal.ofReal (B.radius / 2)}
  let O : Set N := {y | riemannianEDistOf (I := J)
    (S.metric (time : Real)) B.center y < ENNReal.ofReal (B.radius / 2)}
  have hKclosed : IsClosed K := by
    dsimp only [K]
    exact isClosed_le
      (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (S.metric (time : Real)) B.center)
      continuous_const
  have hOopen : IsOpen O := by
    dsimp only [O]
    exact isOpen_lt
      (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (S.metric (time : Real)) B.center)
      continuous_const
  have hOK : O ⊆ K := by
    intro y hy
    change riemannianEDistOf (I := J) (S.metric (time : Real))
      B.center y < ENNReal.ofReal (B.radius / 2) at hy
    change riemannianEDistOf (I := J) (S.metric (time : Real))
      B.center y ≤ ENNReal.ofReal (B.radius / 2)
    exact hy.le
  have hcenterO : B.center ∈ O := by
    change riemannianEDistOf (I := J) (S.metric (time : Real))
      B.center B.center < ENNReal.ofReal (B.radius / 2)
    simpa only [riemannianEDistOf_self] using
      ENNReal.ofReal_pos.2 (half_pos B.radius_pos)
  have hcenterK : B.center ∈ interior K :=
    (interior_maximal hOK hOopen) hcenterO
  have hKmove : ∀ q ∈ Icc (0 : Real) b, alpha q ∈ K →
      alpha q ∈ B.setAt ((time : Real) - q ^ 2) := by
    intro q hq hqK
    change riemannianEDistOf (I := J) (S.metric (time : Real))
      B.center (alpha q) ≤ ENNReal.ofReal (B.radius / 2) at hqK
    have hqSq : q ^ 2 ≤ eps * B.radius ^ 2 := by
      rw [← hbSq]
      exact (sq_le_sq₀ hq.1 hbpos.le).2 hq.2
    have hqt : (time : Real) - q ^ 2 ∈
        Icc ((time : Real) - eps * B.radius ^ 2) (time : Real) :=
      ⟨sub_le_sub_left hqSq (time : Real), sub_le_self _ (sq_nonneg q)⟩
    have hquad : ∀ x (v : TangentSpace J x),
        (S.metric ((time : Real) - q ^ 2)).inner x v v ≤
          Q * (S.metric (time : Real)).inner x v v := by
      intro x v
      exact (hmetric eps heps.le hepsOne B.radius B.radius_pos
        hBrho ((time : Real) - q ^ 2) hqt x v).2
    have hdist := DifferentialGeometry.edistOf_le_of_quad (I := J)
      (S.metric (time : Real))
      (S.metric ((time : Real) - q ^ 2)) hQpos hquad
      B.center (alpha q)
    change riemannianEDistOf (I := J)
      (S.metric ((time : Real) - q ^ 2)) B.center (alpha q) <
        ENNReal.ofReal B.radius
    calc
      riemannianEDistOf (I := J)
          (S.metric ((time : Real) - q ^ 2)) B.center (alpha q) ≤
          ENNReal.ofReal (Real.sqrt Q) *
            riemannianEDistOf (I := J) (S.metric (time : Real))
              B.center (alpha q) := hdist
      _ ≤ ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal (B.radius / 2) :=
        by simpa only [mul_comm] using
          mul_le_mul_right hqK (ENNReal.ofReal (Real.sqrt Q))
      _ = ENNReal.ofReal (Real.sqrt Q * (B.radius / 2)) := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
      _ < ENNReal.ofReal B.radius :=
        (ENNReal.ofReal_lt_ofReal_iff B.radius_pos).2 (by
          calc
            Real.sqrt Q * (B.radius / 2) < 2 * (B.radius / 2) :=
              mul_lt_mul_of_pos_right hsqrtQ (half_pos B.radius_pos)
            _ = B.radius := by ring)
  intro s hs
  have hsK : alpha s ∈ K := by
    by_contra hsK
    have hsne : s ≠ 0 := by
      intro hs0
      apply hsK
      simpa only [hs0, alpha, lRegularizedCurve_zero] using interior_subset hcenterK
    have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hsne)
    have halpha0 : alpha 0 ∈ interior K := by
      simpa only [alpha, lRegularizedCurve_zero] using hcenterK
    have halphaS : ContinuousOn alpha (Icc (0 : Real) s) :=
      halpha.mono fun q hq ↦ ⟨hq.1, hq.2.trans hs.2⟩
    obtain ⟨t, ht, hstay, hfront⟩ :=
      exists_first_exit_frontier hKclosed hspos halphaS halpha0 hsK
    have hfrontNot : alpha t ∉ interior K := by
      rw [frontier, hKclosed.closure_eq] at hfront
      exact hfront.2
    have hmove : ∀ q ∈ Icc (0 : Real) t,
        alpha q ∈ B.setAt ((time : Real) - q ^ 2) := by
      intro q hq
      exact hKmove q ⟨hq.1, hq.2.trans (ht.2.trans hs.2)⟩ (hstay q hq)
    have htDom : t ∈ lRegularizedDomain S D' (time : Real) B.center Z := by
      have htslab : Icc ((time : Real) - t ^ 2) (time : Real) ⊆ D'.regular := by
        intro q hq
        apply hslab
        constructor
        · have htSq : t ^ 2 ≤ b ^ 2 :=
            (sq_le_sq₀ ht.1.le hbpos.le).2 (ht.2.trans hs.2)
          exact (sub_le_sub_left htSq (time : Real)).trans hq.1
        · exact hq.2
      exact mem_lRegularizedDomain_of_time_slab S hS (time : Real) B.center Z t ht.1.le htslab
    have hE := integrableOn_inner_lVelocity_lRegularizedCurve (I := J)
      S hS (time : Real) B.center Z (S.metric time) fun s hs ↦
        lRegularizedDomain_segment S (time : Real) B.center Z htDom hs.1 hs.2
    have hterm : ∀ q ∈ Icc (0 : Real) t,
        (S.metric (time : Real)).inner (alpha q)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) alpha q) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) alpha q) ≤
            1 / (6 * eps) := by
      intro q hq
      have hqSq : q ^ 2 ≤ eps * B.radius ^ 2 := by
        rw [← hbSq]
        exact (sq_le_sq₀ hq.1 hbpos.le).2
          (hq.2.trans (ht.2.trans hs.2))
      have hqt : (time : Real) - q ^ 2 ∈
          Icc ((time : Real) - eps * B.radius ^ 2) (time : Real) :=
        ⟨sub_le_sub_left hqSq (time : Real), sub_le_self _ (sq_nonneg q)⟩
      have hqSpeed := hspeed eps heps hepsS' B hBrho hB Z hZ q
        ⟨hq.1, hq.2.trans (ht.2.trans hs.2)⟩ (fun u hu ↦
          hmove u ⟨hu.1, hu.2.trans hq.2⟩)
      have hquad :
          (S.metric (time : Real)).inner (alpha q)
              (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) alpha q) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) alpha q) ≤
            Q * (S.metric ((time : Real) - q ^ 2)).inner (alpha q)
              (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) alpha q) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) alpha q) := by
        exact (hmetric eps heps.le hepsOne B.radius B.radius_pos
          hBrho ((time : Real) - q ^ 2) hqt (alpha q)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) alpha q)).1
      calc
        (S.metric (time : Real)).inner (alpha q)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) alpha q) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) alpha q) ≤
          Q * (S.metric ((time : Real) - q ^ 2)).inner (alpha q)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) alpha q) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) alpha q) := hquad
        _ ≤ Q * (1 / (8 * eps)) :=
          mul_le_mul_of_nonneg_left hqSpeed hQpos.le
        _ ≤ (4 / 3 : Real) * (1 / (8 * eps)) :=
          mul_le_mul_of_nonneg_right hQle (by positivity)
        _ = 1 / (6 * eps) := by
          field_simp [heps.ne']
          norm_num
    have hEint : IntervalIntegrable (fun q ↦
        (S.metric (time : Real)).inner (alpha q)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) alpha q) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := J) alpha q))
        volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le]
      exact hE
    have hEC : curveEnergy (I := J) (S.metric (time : Real)) alpha 0 t ≤
        t / (6 * eps) := by
      calc
        curveEnergy (I := J) (S.metric (time : Real)) alpha 0 t ≤
            ∫ _q in (0 : Real)..t, 1 / (6 * eps) := by
          unfold curveEnergy
          exact intervalIntegral.integral_mono_on ht.1.le hEint
            intervalIntegrable_const hterm
        _ = t / (6 * eps) := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          ring
    let Bhalf : Noncollapsing.FlowMetricBall S time :=
      ⟨B.center, B.radius / 2, half_pos B.radius_pos⟩
    have hreach : Real.sqrt (Real.sqrt (t ^ 2)) *
        Real.sqrt (t / (6 * eps)) < Bhalf.radius := by
      have htSq : t ^ 2 ≤ eps * B.radius ^ 2 := by
        rw [← hbSq]
        exact (sq_le_sq₀ ht.1.le hbpos.le).2 (ht.2.trans hs.2)
      exact regularized_energy_reach_lt_half heps B.radius_pos ht.1 htSq
    have hsqrtt : Real.sqrt (t ^ 2) = t := by
      rw [Real.sqrt_sq_eq_abs, abs_of_pos ht.1]
    have hhalf := lExp_mem_ball (I := J) S hS time Bhalf Z (t ^ 2)
      (t / (6 * eps)) (by rw [hsqrtt]; exact htDom)
      (by rw [hsqrtt]; exact hE)
      (by rw [hsqrtt]; exact hEC)
      hreach
    have halphaHalf : alpha t ∈ Bhalf.set := by
      change lRegularizedCurve S D' (time : Real) B.center Z (Real.sqrt (t ^ 2)) ∈
        Bhalf.set at hhalf
      rw [hsqrtt] at hhalf
      exact hhalf
    have hhalfO : Bhalf.set ⊆ O := by
      intro y hy
      exact hy
    exact hfrontNot ((interior_maximal hOK hOopen) (hhalfO halphaHalf))
  constructor
  · change riemannianEDistOf (I := J) (S.metric (time : Real)) B.center
        (lRegularizedCurve S D' (time : Real) B.center Z s) ≤
      ENNReal.ofReal (B.radius / 2) at hsK ⊢
    exact hsK
  · exact hKmove s hs hsK

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lExp_scale_ball
    {F : Type uE} [NormedAddCommGroup F] [InnerProductSpace Real F]
    [FiniteDimensional Real F]
    {G : Type uH} [TopologicalSpace G]
    {J : ModelWithCorners Real F G} [J.Boundaryless]
    {N : Type u} [PseudoMetricSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N] [T2Space N] [CompactSpace N]
    {D' : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (hS : IsSolutionOn (I := J) S D')
    (time : Analysis.TimeInterval.RealTimeInterval.FlowTime D') {rho : Real} (hrho : 0 < rho)
    (hreg : Icc ((time : Real) - rho ^ 2) (time : Real) ⊆ D'.regular) :
    ∃ eps₀ : Real, 0 < eps₀ ∧
      ∀ eps : Real, 0 < eps → eps ≤ eps₀ →
        ∀ B : Noncollapsing.FlowMetricBall S time, B.radius ≤ rho → B.IsRmControlled →
          ∀ Z : TangentSpace J B.center,
            Real.sqrt ((S.metric (time : Real)).inner B.center Z Z) ≤
                1 / (8 * Real.sqrt eps) →
              lExp S D' (time : Real) B.center Z (eps * B.radius ^ 2) ∈ B.set := by
  obtain ⟨eps₀, heps₀, hrange⟩ :=
    lRegularizedRange_scale (J := J) S hS time hrho hreg
  refine ⟨eps₀, heps₀, ?_⟩
  intro eps heps heps₀ B hBrho hB Z hZ
  let b : Real := Real.sqrt eps * B.radius
  have hbpos : 0 < b := mul_pos (Real.sqrt_pos.2 heps) B.radius_pos
  have hb : Real.sqrt (eps * B.radius ^ 2) = b := by
    dsimp only [b]
    rw [Real.sqrt_mul heps.le, Real.sqrt_sq_eq_abs, abs_of_pos B.radius_pos]
  have hrangeB := hrange eps heps heps₀ B hBrho hB Z hZ b
    ⟨hbpos.le, le_rfl⟩
  change riemannianEDistOf (I := J) (S.metric (time : Real)) B.center
      (lExp S D' (time : Real) B.center Z (eps * B.radius ^ 2)) <
        ENNReal.ofReal B.radius
  rw [lExp, hb]
  exact hrangeB.1.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff B.radius_pos).2 (by
      linarith [B.radius_pos]))

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lRegularized_small_ball
    {F : Type uE} [NormedAddCommGroup F] [InnerProductSpace Real F]
    [FiniteDimensional Real F]
    {G : Type uH} [TopologicalSpace G]
    {J : ModelWithCorners Real F G} [J.Boundaryless]
    {N : Type u} [PseudoMetricSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N] [T2Space N]
    {D' : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N))
    (hS : IsSolutionOn (I := J) S D')
    (time : Analysis.TimeInterval.RealTimeInterval.FlowTime D') (B : Noncollapsing.FlowMetricBall S time)
    (R : Real) (hT : (time : Real) ∈ D'.regular) :
    ∃ eps : Real, 0 < eps ∧
      ∀ Z : TangentSpace J B.center,
        Real.sqrt ((S.metric (time : Real)).inner B.center Z Z) ≤ R →
        ∀ b : Real, |b| < eps →
          b ∈ lRegularizedDomain S D' (time : Real) B.center Z ∧
            lRegularizedCurve S D' (time : Real) B.center Z b ∈ B.set := by
  classical
  let A := lSourceGram S (time : Real) B.center
  let L := spdSqrtEquiv A (lSourceGram_posDef S (time : Real) B.center)
  let K : Set F :=
    (fun y ↦ (toEuclidean (E := F)).symm (L.symm y)) ''
      Metric.closedBall 0 R
  let curve : F × Real → N := fun p ↦
    lRegularizedCurve S D' (time : Real) B.center p.1 p.2
  let U : Set (F × Real) :=
    lRegularizedJointDom S D' (time : Real) B.center ∩ curve ⁻¹' B.set
  have hKcpt : IsCompact K := by
    exact (isCompact_closedBall (0 : EuclideanSpace Real
      (Fin (Module.finrank Real F))) R).image
        ((toEuclidean (E := F)).symm.continuous.comp L.symm.continuous)
  have hBopen : IsOpen B.set := by
    let : RiemannianBundle (fun x : N ↦ TangentSpace J x) :=
      ⟨(S.metric (time : Real)).toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle F
        (fun x : N ↦ TangentSpace J x) :=
      ⟨(S.metric (time : Real)).inner,
        (S.metric (time : Real)).contMDiff.continuous,
        fun _ _ _ ↦ rfl⟩
    change IsOpen {y : N |
      Manifold.riemannianEDist J B.center y < ENNReal.ofReal B.radius}
    exact isOpen_lt
      (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (S.metric (time : Real)) B.center)
      continuous_const
  have hFcont : ContinuousOn curve (lRegularizedJointDom S D' (time : Real) B.center) := by
    simpa only [curve] using
      (lRegularizedCurve_smoothOn S hS (time : Real) B.center).continuousOn
  have hUopen : IsOpen U := by
    exact hFcont.isOpen_inter_preimage
      (lRegularizedJointDom_open S hS (time : Real) B.center) hBopen
  have hK0 : K ×ˢ ({0} : Set Real) ⊆ U := by
    rintro ⟨Z, _⟩ ⟨hZ, rfl⟩
    change TangentSpace J B.center at Z
    refine ⟨zero_mem_lRegularizedDomain S hS (time : Real) B.center Z hT, ?_⟩
    simpa only [curve, Set.mem_preimage, lRegularizedCurve_zero] using
      (show B.center ∈ B.set by
        change riemannianEDistOf (I := J) (S.metric (time : Real))
          B.center B.center < ENNReal.ofReal B.radius
        simpa only [riemannianEDistOf_self] using
          ENNReal.ofReal_pos.2 B.radius_pos)
  have hK0compact : IsCompact (K ×ˢ ({0} : Set Real)) :=
    hKcpt.prod isCompact_singleton
  obtain ⟨eps, heps, hepsU⟩ :=
    hK0compact.exists_thickening_subset_open hUopen hK0
  refine ⟨eps, heps, ?_⟩
  intro Z hZR b hb
  change F at Z
  have hnorm : ‖L (toEuclidean Z)‖ =
      Real.sqrt ((S.metric (time : Real)).inner B.center Z Z) := by
    rw [← Real.sqrt_sq (norm_nonneg _), spdSqrt_norm_sq]
    exact congrArg Real.sqrt (lSourceGram_quadraticForm S (time : Real) B.center Z)
  have hZK : Z ∈ K := by
    refine ⟨L (toEuclidean Z), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, hnorm]
      exact hZR
    · simp only [ContinuousLinearEquiv.symm_apply_apply]
  have hUb : (Z, b) ∈ U := by
    apply hepsU
    rw [Metric.mem_thickening_iff]
    refine ⟨(Z, (0 : Real)), ⟨hZK, rfl⟩, ?_⟩
    calc
      dist (Z, b) (Z, (0 : Real)) = dist b 0 := dist_prod_same_left
      _ = |b| := by rw [Real.dist_eq, sub_zero]
      _ < eps := hb
  change (Z, b) ∈ lRegularizedJointDom S D' (time : Real) B.center ∧
    lRegularizedCurve S D' (time : Real) B.center Z b ∈ B.set at hUb
  change b ∈ lRegularizedDomain S D' (time : Real) B.center Z ∧
    lRegularizedCurve S D' (time : Real) B.center Z b ∈ B.set
  exact hUb

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lExp_small_ball
    {F : Type uE} [NormedAddCommGroup F] [InnerProductSpace Real F]
    [FiniteDimensional Real F]
    {G : Type uH} [TopologicalSpace G]
    {J : ModelWithCorners Real F G} [J.Boundaryless]
    {N : Type u} [PseudoMetricSpace N] [ChartedSpace G N]
    [IsManifold J ∞ N] [T2Space N]
    {D' : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N))
    (hS : IsSolutionOn (I := J) S D')
    (time : Analysis.TimeInterval.RealTimeInterval.FlowTime D') (B : Noncollapsing.FlowMetricBall S time)
    (R : Real) (hT : (time : Real) ∈ D'.regular) :
    ∃ eps : Real, 0 < eps ∧
      ∀ Z : TangentSpace J B.center,
        Real.sqrt ((S.metric (time : Real)).inner B.center Z Z) ≤ R →
        ∀ tau : Real, Real.sqrt tau < eps →
          lExp S D' (time : Real) B.center Z tau ∈ B.set := by
  obtain ⟨eps, heps, hmem⟩ :=
    lRegularized_small_ball (J := J) S hS time B R hT
  refine ⟨eps, heps, ?_⟩
  intro Z hZR tau htau
  exact (hmem Z hZR (Real.sqrt tau) (by
    rw [abs_of_nonneg (Real.sqrt_nonneg tau)]
    exact htau)).2

end DifferentialGeometry.RicciFlow.Perelman
