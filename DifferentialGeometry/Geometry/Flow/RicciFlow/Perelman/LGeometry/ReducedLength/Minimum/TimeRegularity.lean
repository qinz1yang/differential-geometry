module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ChartLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.LowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Minimum.Attainment
public import DifferentialGeometry.Analysis.Calculus.Variation.MinimalActionLipschitz

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Function _root_.Manifold MeasureTheory Set
open scoped ContDiff ENNReal _root_.Manifold NNReal _root_.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

def redMinVal (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : Real) (x : M) (tau : Real) : Real :=
  sInf (range fun y : M ↦ redLength S T x y tau)

def redMinAct (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : Real) (x : M) (b : Real) : Real :=
  2 * b * redMinVal S T x (b ^ 2)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem redMinVal_eq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x y : M)
    (tau : Real)
    (hmin : ∀ z : M, redLength S T x y tau ≤ redLength S T x z tau) :
    redMinVal S T x tau = redLength S T x y tau := by
  apply le_antisymm
  · apply csInf_le
    · refine ⟨redLength S T x y tau, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact hmin z
    · exact mem_range_self y
  · apply le_csInf
    · exact ⟨redLength S T x y tau, mem_range_self y⟩
    · rintro _ ⟨z, rfl⟩
      exact hmin z

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_redMin_vec [ConnectedSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (K T : Real)
    (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (tau : Real) (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - tau) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K)
    (x : M) :
    ∃ (y : M) (Z : TangentSpace I x),
      (Z, tau) ∈ lMinDomain S D T x ∧ lExp S D T x Z tau = y ∧
      redMinVal S T x tau = redLength S T x y tau ∧
      ∀ z : M, redLength S T x y tau ≤ redLength S T x z tau := by
  obtain ⟨y, hy⟩ := exists_redMin_rm (I := I) S hS K T hg tau htau hreg hRm x
  let b : Real := Real.sqrt tau
  have hb : 0 < b := by simpa only [b] using Real.sqrt_pos.2 htau
  obtain ⟨alpha0, halpha0, halpha00, halpha0b⟩ :
      ∃ alpha0 : Real → M, ContMDiff 𝓘(Real, Real) I 1 alpha0 ∧
        alpha0 0 = x ∧ alpha0 (Real.sqrt tau) = y := by
    let g := S.metric T
    let : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E
        (TangentSpace I : M → Type _) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    have hxy : Manifold.riemannianEDist I x y < (⊤ : ENNReal) :=
      lt_of_le_of_ne le_top
        (DifferentialGeometry.Geometry.Exponential.riemannianEDist_ne_top
          (I := I) x y)
    obtain ⟨path, hpath, _hlen⟩ :=
      Manifold.exists_path_isContMDiffWithSittingInstants_of_riemannianEDist_lt
        (I := I) hxy
    let alpha0 : Real → M := fun s ↦ path.extend (s / b)
    have halpha0 : ContMDiff 𝓘(Real, Real) I 1 alpha0 := by
      apply hpath.contMDiff.comp
      rw [contMDiff_iff_contDiff]
      fun_prop
    refine ⟨alpha0, halpha0, ?_, ?_⟩
    · simp only [alpha0, zero_div, Path.extend_zero]
    · simp only [alpha0, b, div_self hb.ne', Path.extend_one]
  obtain ⟨Z, hZmin, hZend⟩ :=
    exists_lMinimizingVector_rm (I := I) S hS K T hg tau htau hreg hRm
      x y alpha0 halpha0 halpha00 halpha0b
  exact ⟨y, Z, hZmin, hZend, redMinVal_eq S T x y tau hy, hy⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank Real E)] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] in
theorem redMinAct_eq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x y : M)
    (b : Real) (hb : 0 < b) (Z : TangentSpace I x)
    (hZmin : (Z, b ^ 2) ∈ lMinDomain S D T x)
    (hZend : lExp S D T x Z (b ^ 2) = y)
    (hmin : ∀ z : M,
      redLength S T x y (b ^ 2) ≤ redLength S T x z (b ^ 2)) :
    lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 b = redMinAct S T x b := by
  have hlen : lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 b =
      lLength S T (fun r : Real ↦ lExp S D T x Z r) 0 (b ^ 2) := by
    change lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 b =
      lLength S T (squareRootReparametrization (lRegularizedCurve S D T x Z)) 0 (b ^ 2)
    simpa only [Real.sqrt_sq hb.le] using
      (lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T (lRegularizedCurve S D T x Z)
        (b ^ 2) (sq_nonneg b)).symm
  have hcost := ((mem_lMinDomain S T x Z (b ^ 2)).1 hZmin).2
  have hact : lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 b =
      lCost S T x y (b ^ 2) := by
    rw [hlen, hcost, hZend]
  rw [redMinAct, redMinVal_eq S T x y (b ^ 2) hmin, redLength,
    Real.sqrt_sq hb.le, ← hact]
  field_simp [hb.ne']

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem exists_contMDiff_curve_of_connected [ConnectedSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real) (x y : M)
    {b : Real} (hb : 0 < b) :
    ∃ γ : Real → M, ContMDiff 𝓘(Real, Real) I 1 γ ∧ γ 0 = x ∧ γ b = y := by
  let g := S.metric T
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hxy : Manifold.riemannianEDist I x y < (⊤ : ENNReal) :=
    lt_of_le_of_ne le_top
      (DifferentialGeometry.Geometry.Exponential.riemannianEDist_ne_top
        (I := I) x y)
  obtain ⟨path, hpath, _hlen⟩ :=
    Manifold.exists_path_isContMDiffWithSittingInstants_of_riemannianEDist_lt
      (I := I) hxy
  let γ : Real → M := fun s ↦ path.extend (s / b)
  have hγ : ContMDiff 𝓘(Real, Real) I 1 γ := by
    apply hpath.contMDiff.comp
    rw [contMDiff_iff_contDiff]
    fun_prop
  refine ⟨γ, hγ, ?_, ?_⟩
  · simp only [γ, zero_div, Path.extend_zero]
  · simp only [γ, div_self hb.ne', Path.extend_one]

private def redPotBound (E : Type uE) [NormedAddCommGroup E]
    [NormedSpace Real E]
    (K sigma : Real) : Real :=
  2 * sigma * ((Module.finrank Real E : Real) ^ 2 * Real.sqrt K)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)] in
omit [SigmaCompactSpace M] in
private theorem scalar_abs_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (K T sigma : Real)
    (hsigma : 0 ≤ sigma)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K)
    (y : M) (s : Real)
    (hs : s ∈ Icc (0 : Real) (Real.sqrt sigma)) :
    |S.scalar (T - s ^ 2) y| ≤
      (Module.finrank Real E : Real) ^ 2 * Real.sqrt K := by
  have hs2 : s ^ 2 ≤ sigma := by
    rw [← Real.sq_sqrt hsigma]
    exact (sq_le_sq₀ hs.1 (Real.sqrt_nonneg sigma)).2 hs.2
  have ht : T - s ^ 2 ∈ Icc (T - sigma) T := by
    constructor <;> linarith [sq_nonneg s]
  have hscalar := scalar_abs_le_rm (I := I) (S.metric (T - s ^ 2)) y
  have hout := hscalar.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hRm _ ht y)) (sq_nonneg _))
  rw [show Module.finrank Real (TangentSpace I y) =
    Module.finrank Real E from rfl] at hout
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
    metricRm04_apply] using hout

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)] in
omit [SigmaCompactSpace M] in
private theorem lRegularizedLag_ge_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (K T sigma : Real)
    (hsigma : 0 ≤ sigma)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K)
    (alpha : Real → M) (s : Real)
    (hs : s ∈ Icc (0 : Real) (Real.sqrt sigma)) :
    -redPotBound E K sigma ≤ lRegularizedLagrangian S T alpha s := by
  let F : Real := (Module.finrank Real E : Real) ^ 2 * Real.sqrt K
  have hF : 0 ≤ F := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg K)
  have hs2 : s ^ 2 ≤ sigma := by
    rw [← Real.sq_sqrt hsigma]
    exact (sq_le_sq₀ hs.1 (Real.sqrt_nonneg sigma)).2 hs.2
  have hscalar := scalar_abs_rm (I := I) S K T sigma hsigma hRm (alpha s) s hs
  have hlow : -F ≤ S.scalar (T - s ^ 2) (alpha s) := by
    simpa only [F] using neg_le_of_abs_le hscalar
  have hpot : -redPotBound E K sigma ≤
      2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha s) := by
    have hmul : 2 * s ^ 2 * (-F) ≤
        2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha s) :=
      mul_le_mul_of_nonneg_left hlow (mul_nonneg (by norm_num) (sq_nonneg s))
    have hsq : 2 * s ^ 2 * F ≤ 2 * sigma * F :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs2 (by norm_num)) hF
    dsimp only [redPotBound, F]
    linarith
  have hspeed := lRegularizedSpeedSq_nonneg (I := I) S T alpha s
  dsimp only [lRegularizedLagrangian]
  change 0 ≤ (S.metric (T - s ^ 2)).inner (alpha s)
    (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) at hspeed
  linarith

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)] in
omit [SigmaCompactSpace M] in
private theorem lRegularizedLag_const_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (K T sigma : Real)
    (hsigma : 0 ≤ sigma)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K)
    (y : M) (s : Real)
    (hs : s ∈ Icc (0 : Real) (Real.sqrt sigma)) :
    lRegularizedLagrangian S T (fun _ : Real ↦ y) s ≤ redPotBound E K sigma := by
  let F : Real := (Module.finrank Real E : Real) ^ 2 * Real.sqrt K
  have hF : 0 ≤ F := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg K)
  have hs2 : s ^ 2 ≤ sigma := by
    rw [← Real.sq_sqrt hsigma]
    exact (sq_le_sq₀ hs.1 (Real.sqrt_nonneg sigma)).2 hs.2
  have hscalar := scalar_abs_rm (I := I) S K T sigma hsigma hRm y s hs
  have hupp : S.scalar (T - s ^ 2) y ≤ F := by
    simpa only [F] using le_of_abs_le hscalar
  have hpot : 2 * s ^ 2 * S.scalar (T - s ^ 2) y ≤
      redPotBound E K sigma := by
    have hmul : 2 * s ^ 2 * S.scalar (T - s ^ 2) y ≤ 2 * s ^ 2 * F :=
      mul_le_mul_of_nonneg_left hupp (mul_nonneg (by norm_num) (sq_nonneg s))
    have hsq : 2 * s ^ 2 * F ≤ 2 * sigma * F :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs2 (by norm_num)) hF
    exact hmul.trans (by simpa only [redPotBound, F] using hsq)
  dsimp only [lRegularizedLagrangian, redPotBound]
  have hvel : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun _ : Real ↦ y) s = 0 := by
    simp only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity, mfderiv_const]
    rfl
  rw [hvel]
  simp only [map_zero, mul_zero, zero_add]
  simpa only [redPotBound] using hpot

omit [NeZero (Module.finrank Real E)]
  [T2Space (TangentBundle I M)] in
omit [SigmaCompactSpace M] in
private theorem lRegularizedAct_const_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (K T sigma b c : Real) (hsigma : 0 ≤ sigma)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ Real.sqrt sigma)
    (hreg : Icc (T - sigma) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K)
    (y : M) :
    lRegularizedAction S T (fun _ : Real ↦ y) b c ≤
      redPotBound E K sigma * (c - b) := by
  have hseg : Icc b c ⊆ Icc (0 : Real) (Real.sqrt sigma) := by
    intro s hs
    exact ⟨hb.trans hs.1, hs.2.trans hc⟩
  have hregBack : ∀ s ∈ Icc b c, T - s ^ 2 ∈ D.regular := by
    intro s hs
    apply hreg
    have hs' := hseg hs
    have hs2 : s ^ 2 ≤ sigma := by
      rw [← Real.sq_sqrt hsigma]
      exact (sq_le_sq₀ hs'.1 (Real.sqrt_nonneg sigma)).2 hs'.2
    constructor <;> linarith [sq_nonneg s]
  have hint := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hS.smoothMetric
    ⟨hS.scalarCont⟩ T b c hbc (fun _ : Real ↦ y)
      contMDiff_const.contMDiffOn hregBack
  have hmono : lRegularizedAction S T (fun _ : Real ↦ y) b c ≤
      ∫ _s in b..c, redPotBound E K sigma := by
    exact intervalIntegral.integral_mono_on hbc hint intervalIntegrable_const
      (fun s hs ↦ lRegularizedLag_const_le (I := I) S K T sigma hsigma hRm y s (hseg hs))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, lRegularizedAction,
    mul_comm] using hmono

omit [NeZero (Module.finrank Real E)]
  [T2Space (TangentBundle I M)] in
omit [SigmaCompactSpace M] in
private theorem lRegularizedAct_tail_ge
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (K T sigma b c : Real) (hsigma : 0 ≤ sigma)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ Real.sqrt sigma)
    (hreg : Icc (T - sigma) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K)
    (alpha : Real → M)
    (halpha : ContMDiffOn (modelWithCornersSelf Real Real) I 1 alpha (Icc b c)) :
    -redPotBound E K sigma * (c - b) ≤ lRegularizedAction S T alpha b c := by
  have hseg : Icc b c ⊆ Icc (0 : Real) (Real.sqrt sigma) := by
    intro s hs
    exact ⟨hb.trans hs.1, hs.2.trans hc⟩
  have hregBack : ∀ s ∈ Icc b c, T - s ^ 2 ∈ D.regular := by
    intro s hs
    apply hreg
    have hs' := hseg hs
    have hs2 : s ^ 2 ≤ sigma := by
      rw [← Real.sq_sqrt hsigma]
      exact (sq_le_sq₀ hs'.1 (Real.sqrt_nonneg sigma)).2 hs'.2
    constructor <;> linarith [sq_nonneg s]
  have hint := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one (I := I) S hS.smoothMetric
    ⟨hS.scalarCont⟩ T b c hbc alpha halpha hregBack
  have hmono : (∫ _s in b..c, -redPotBound E K sigma) ≤
      lRegularizedAction S T alpha b c := by
    exact intervalIntegral.integral_mono_on hbc intervalIntegrable_const hint
      (fun s hs ↦ lRegularizedLag_ge_rm (I := I) S K T sigma hsigma hRm alpha s (hseg hs))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, lRegularizedAction,
    mul_comm] using hmono

private theorem redMinAct_eq_sInf_action [ConnectedSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (K T sigma : Real) (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (hsigma : 0 < sigma)
    (hreg : Icc (T - sigma) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K)
    (x : M) {b : Real} (hb : 0 < b) (hbs : b < Real.sqrt sigma) :
    redMinAct S T x b =
      sInf {r : Real | ∃ γ : Real → M,
        ContMDiff 𝓘(Real, Real) I 1 γ ∧ γ 0 = x ∧
        r = ∫ s in (0 : Real)..b, lRegularizedLagrangian S T γ s} := by
  let Sset : Set Real := {r : Real | ∃ γ : Real → M,
    ContMDiff 𝓘(Real, Real) I 1 γ ∧ γ 0 = x ∧
    r = ∫ s in (0 : Real)..b, lRegularizedLagrangian S T γ s}
  have hb2sigma : b ^ 2 ≤ sigma := by
    rw [← Real.sq_sqrt hsigma.le]
    exact (sq_le_sq₀ hb.le (Real.sqrt_nonneg sigma)).2 hbs.le
  have hregB : Icc (T - b ^ 2) T ⊆ D.regular := by
    intro q hq
    exact hreg ⟨(sub_le_sub_left hb2sigma T).trans hq.1, hq.2⟩
  have hRmB : ∀ q ∈ Icc (T - b ^ 2) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K := by
    intro q hq z
    exact hRm q ⟨(sub_le_sub_left hb2sigma T).trans hq.1, hq.2⟩ z
  let P : Real := redPotBound E K sigma
  have hP : 0 ≤ P := by
    change 0 ≤ redPotBound E K sigma
    exact mul_nonneg (mul_nonneg (by norm_num) hsigma.le)
      (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg K))
  let Sy : M → Set Real := fun y ↦ {r : Real | ∃ γ : Real → M,
    ContMDiff 𝓘(Real, Real) I 1 γ ∧ γ 0 = x ∧ γ b = y ∧
    lRegularizedAction S T γ 0 b = r}
  have hLag_lower : ∀ γ : Real → M, ContMDiff 𝓘(Real, Real) I 1 γ →
      -P * b ≤ lRegularizedAction S T γ 0 b := by
    intro γ hγ
    have h := lRegularizedAct_tail_ge (I := I) S hS K T sigma 0 b hsigma.le
      le_rfl hb.le hbs.le hreg hRm γ hγ.contMDiffOn
    simpa only [P, sub_zero] using h
  have hlCost_lower : ∀ y : M, -P * b ≤ lCost S T x y (b ^ 2) := by
    intro y
    by_cases hne : (Sy y).Nonempty
    · rw [lCost_eq_regularity S T x y (b ^ 2) (sq_nonneg b),
        Real.sqrt_sq hb.le]
      change -P * b ≤ sInf (Sy y)
      exact le_csInf hne (by
        rintro r ⟨γ, hγ, hγ0, hγb, rfl⟩
        exact hLag_lower γ hγ)
    · have hempty : Sy y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [lCost_eq_regularity S T x y (b ^ 2) (sq_nonneg b),
        Real.sqrt_sq hb.le]
      change -P * b ≤ sInf (Sy y)
      rw [hempty, Real.sInf_empty]
      nlinarith [mul_nonneg hP hb.le]
  have hbdd_red : BddBelow (range fun y : M ↦ redLength S T x y (b ^ 2)) := by
    refine ⟨-P / 2, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hlow := hlCost_lower y
    unfold redLength
    rw [Real.sqrt_sq hb.le]
    have h2b : 0 < 2 * b := by positivity
    rw [le_div_iff₀ h2b]
    nlinarith
  have hred_le_lcost : ∀ y : M,
      redMinAct S T x b ≤ lCost S T x y (b ^ 2) := by
    intro y
    have hle : redMinVal S T x (b ^ 2) ≤ redLength S T x y (b ^ 2) := by
      change sInf (range fun y : M ↦ redLength S T x y (b ^ 2)) ≤
        redLength S T x y (b ^ 2)
      exact csInf_le hbdd_red (mem_range_self y)
    have hmul := mul_le_mul_of_nonneg_left hle
      (mul_nonneg (by norm_num : (0 : Real) ≤ 2) hb.le)
    calc
      redMinAct S T x b = 2 * b * redMinVal S T x (b ^ 2) := rfl
      _ ≤ 2 * b * redLength S T x y (b ^ 2) := hmul
      _ = lCost S T x y (b ^ 2) := by
        rw [redLength, Real.sqrt_sq hb.le]
        field_simp [hb.ne']
  have hcost_eq : ∀ y : M, lCost S T x y (b ^ 2) = sInf (Sy y) := by
    intro y
    rw [lCost_eq_regularity S T x y (b ^ 2) (sq_nonneg b), Real.sqrt_sq hb.le]
    rfl
  have hcost_le_action : ∀ γ : Real → M, ContMDiff 𝓘(Real, Real) I 1 γ →
      γ 0 = x →
      lCost S T x (γ b) (b ^ 2) ≤
        ∫ s in (0 : Real)..b, lRegularizedLagrangian S T γ s := by
    intro γ hγ hγ0
    rw [hcost_eq (γ b)]
    exact csInf_le
      (lRegularizedCosts_bdd_rm (I := I) S hS K T 0 b le_rfl hb.le hregB hRmB x (γ b))
      ⟨γ, hγ, hγ0, rfl, rfl⟩
  obtain ⟨y0, Z0, hZ0min, hZ0end, hval, hmin⟩ :=
    exists_redMin_vec (I := I) S hS K T hg (b ^ 2) (sq_pos_of_pos hb)
      hregB hRmB x
  have hred : redMinAct S T x b = lCost S T x y0 (b ^ 2) := by
    rw [redMinAct, hval]
    unfold redLength
    rw [Real.sqrt_sq hb.le]
    field_simp [hb.ne']
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · refine ⟨∫ s in (0 : Real)..b,
          lRegularizedLagrangian S T (fun _ : Real ↦ x) s, ?_⟩
      exact ⟨fun _ : Real ↦ x, contMDiff_const, rfl, rfl⟩
    · rintro r ⟨γ, hγ, hγ0, rfl⟩
      exact (hred_le_lcost (γ b)).trans (hcost_le_action γ hγ hγ0)
  · rw [hred]
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hne_y : (Sy y0).Nonempty := by
      obtain ⟨γ, hγ, hγ0, hγb⟩ := exists_contMDiff_curve_of_connected S T x y0 hb
      exact ⟨_, γ, hγ, hγ0, hγb, rfl⟩
    rw [hcost_eq y0]
    have hlt : sInf (Sy y0) < sInf (Sy y0) + ε := by
      linarith
    obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt hne_y hlt
    have hrS : r ∈ Sset := by
      obtain ⟨γ, hγ, hγ0, hγb, rfl⟩ := hr
      exact ⟨γ, hγ, hγ0, rfl⟩
    have hbdd_Sset : BddBelow Sset := by
      refine ⟨-P * b, ?_⟩
      rintro r ⟨γ, hγ, hγ0, rfl⟩
      exact hLag_lower γ hγ
    have hle := csInf_le hbdd_Sset hrS
    linarith

omit [NeZero (Module.finrank Real E)] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] in
private theorem redMinAct_le_lCost
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (K T sigma : Real)
    (hsigma : 0 < sigma)
    (hreg : Icc (T - sigma) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K)
    (x : M) {b : Real} (hb : 0 < b) (hbs : b < Real.sqrt sigma) (y : M) :
    redMinAct S T x b ≤ lCost S T x y (b ^ 2) := by
  have hb2sigma : b ^ 2 ≤ sigma := by
    rw [← Real.sq_sqrt hsigma.le]
    exact (sq_le_sq₀ hb.le (Real.sqrt_nonneg sigma)).2 hbs.le
  have hregB : Icc (T - b ^ 2) T ⊆ D.regular := by
    intro q hq
    exact hreg ⟨(sub_le_sub_left hb2sigma T).trans hq.1, hq.2⟩
  have hRmB : ∀ q ∈ Icc (T - b ^ 2) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K := by
    intro q hq z
    exact hRm q ⟨(sub_le_sub_left hb2sigma T).trans hq.1, hq.2⟩ z
  let P : Real := redPotBound E K sigma
  have hP : 0 ≤ P := by
    change 0 ≤ redPotBound E K sigma
    exact mul_nonneg (mul_nonneg (by norm_num) hsigma.le)
      (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg K))
  let Sy : M → Set Real := fun y ↦ {r : Real | ∃ γ : Real → M,
    ContMDiff 𝓘(Real, Real) I 1 γ ∧ γ 0 = x ∧ γ b = y ∧
    lRegularizedAction S T γ 0 b = r}
  have hLag_lower : ∀ γ : Real → M, ContMDiff 𝓘(Real, Real) I 1 γ →
      -P * b ≤ lRegularizedAction S T γ 0 b := by
    intro γ hγ
    have h := lRegularizedAct_tail_ge (I := I) S hS K T sigma 0 b hsigma.le
      le_rfl hb.le hbs.le hreg hRm γ hγ.contMDiffOn
    simpa only [P, sub_zero] using h
  have hlCost_lower : ∀ y : M, -P * b ≤ lCost S T x y (b ^ 2) := by
    intro y
    by_cases hne : (Sy y).Nonempty
    · rw [lCost_eq_regularity S T x y (b ^ 2) (sq_nonneg b),
        Real.sqrt_sq hb.le]
      change -P * b ≤ sInf (Sy y)
      exact le_csInf hne (by
        rintro r ⟨γ, hγ, hγ0, hγb, rfl⟩
        exact hLag_lower γ hγ)
    · have hempty : Sy y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [lCost_eq_regularity S T x y (b ^ 2) (sq_nonneg b),
        Real.sqrt_sq hb.le]
      change -P * b ≤ sInf (Sy y)
      rw [hempty, Real.sInf_empty]
      nlinarith [mul_nonneg hP hb.le]
  have hbdd_red : BddBelow (range fun y : M ↦ redLength S T x y (b ^ 2)) := by
    refine ⟨-P / 2, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hlow := hlCost_lower y
    unfold redLength
    rw [Real.sqrt_sq hb.le]
    have h2b : 0 < 2 * b := by positivity
    rw [le_div_iff₀ h2b]
    nlinarith
  have hle : redMinVal S T x (b ^ 2) ≤ redLength S T x y (b ^ 2) := by
    change sInf (range fun y : M ↦ redLength S T x y (b ^ 2)) ≤
      redLength S T x y (b ^ 2)
    exact csInf_le hbdd_red (mem_range_self y)
  have hmul := mul_le_mul_of_nonneg_left hle
    (mul_nonneg (by norm_num : (0 : Real) ≤ 2) hb.le)
  calc
    redMinAct S T x b = 2 * b * redMinVal S T x (b ^ 2) := rfl
    _ ≤ 2 * b * redLength S T x y (b ^ 2) := hmul
    _ = lCost S T x y (b ^ 2) := by
      unfold redLength
      rw [Real.sqrt_sq hb.le]
      field_simp [hb.ne']

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem redMinAct_ord [ConnectedSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (K T sigma : Real)
    (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (hsigma : 0 < sigma)
    (hreg : Icc (T - sigma) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K)
    (x : M) {a b : Real} (ha : 0 < a) (hab : a < b)
    (hb : b < Real.sqrt sigma) :
    |redMinAct S T x b - redMinAct S T x a| ≤
      redPotBound E K sigma * (b - a) := by
  let C : (Real → M) → Prop := fun γ ↦ ContMDiff 𝓘(Real, Real) I 1 γ
  let L : (Real → M) → Real → Real := fun γ s ↦ lRegularizedLagrangian S T γ s
  let A : Real → Real := redMinAct S T x
  let P : Real := redPotBound E K sigma
  have hne : ∀ b' : Real, 0 < b' → b' < Real.sqrt sigma →
      ∃ γ : Real → M, C γ ∧ γ 0 = x := by
    intro b' _ _
    exact ⟨fun _ : Real ↦ x, contMDiff_const, rfl⟩
  have hA : ∀ b' : Real, 0 < b' → b' < Real.sqrt sigma →
      A b' = sInf {r : Real | ∃ γ : Real → M, C γ ∧ γ 0 = x ∧
        r = ∫ s in (0 : Real)..b', L γ s} := by
    intro b' hb' hbs'
    exact redMinAct_eq_sInf_action S hS K T sigma hg hsigma hreg hRm x hb' hbs'
  have hext : ∀ (a' b' : Real) (γ : Real → M), 0 < a' → a' < b' →
      b' < Real.sqrt sigma → C γ → γ 0 = x →
      A b' ≤ (∫ s in (0 : Real)..a', L γ s) + P * (b' - a') := by
    intro a' b' γ ha' hab' hbs' hγ hγ0
    have hb'0 : 0 < b' := ha'.trans hab'
    have hb'2sigma : b' ^ 2 ≤ sigma := by
      rw [← Real.sq_sqrt hsigma.le]
      exact (sq_le_sq₀ hb'0.le (Real.sqrt_nonneg sigma)).2 hbs'.le
    have hregB' : Icc (T - b' ^ 2) T ⊆ D.regular := by
      intro q hq
      exact hreg ⟨(sub_le_sub_left hb'2sigma T).trans hq.1, hq.2⟩
    have hRmB' : ∀ q ∈ Icc (T - b' ^ 2) T, ∀ z : M,
        normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K := by
      intro q hq z
      exact hRm q ⟨(sub_le_sub_left hb'2sigma T).trans hq.1, hq.2⟩ z
    have hbdd' := lRegularizedCosts_bdd_rm (I := I) S hS K T 0 b' le_rfl hb'0.le
      hregB' hRmB' x (γ a')
    have hjoin : lCost S T x (γ a') (b' ^ 2) ≤
        lRegularizedAction S T γ 0 a' +
          lRegularizedAction S T (fun _ : Real ↦ γ a') a' b' :=
      lCost_le_join_bdd (I := I) S hS T b' hb'0 x (γ a') ha' hab' hbdd'
        (fun s hs ↦ by
          apply hreg
          have hs2 : s ^ 2 ≤ b' ^ 2 := (sq_le_sq₀ hs.1 hb'0.le).2 hs.2
          constructor <;> nlinarith [sq_nonneg s])
        γ (fun _ : Real ↦ γ a') hγ.contMDiffOn contMDiff_const.contMDiffOn
        rfl hγ0 rfl
    have hconst : lRegularizedAction S T (fun _ : Real ↦ γ a') a' b' ≤
        P * (b' - a') :=
      lRegularizedAct_const_le (I := I) S hS K T sigma a' b' hsigma.le
        ha'.le hab'.le hbs'.le hreg hRm (γ a')
    have hmin : A b' ≤ lCost S T x (γ a') (b' ^ 2) :=
      redMinAct_le_lCost (I := I) S hS K T sigma hsigma hreg hRm x hb'0 hbs' (γ a')
    change A b' ≤ lRegularizedAction S T γ 0 a' + P * (b' - a')
    linarith
  have hres : ∀ (a' b' : Real) (γ : Real → M), 0 < a' → a' < b' →
      b' < Real.sqrt sigma → C γ → γ 0 = x →
      A a' ≤ (∫ s in (0 : Real)..b', L γ s) + P * (b' - a') := by
    intro a' b' γ ha' hab' hbs' hγ hγ0
    have hb'0 : 0 < b' := ha'.trans hab'
    have ha'sigma : a' < Real.sqrt sigma := hab'.trans hbs'
    have ha'2sigma : a' ^ 2 ≤ sigma := by
      rw [← Real.sq_sqrt hsigma.le]
      exact (sq_le_sq₀ ha'.le (Real.sqrt_nonneg sigma)).2 ha'sigma.le
    have hb'2sigma : b' ^ 2 ≤ sigma := by
      rw [← Real.sq_sqrt hsigma.le]
      exact (sq_le_sq₀ hb'0.le (Real.sqrt_nonneg sigma)).2 hbs'.le
    have hregHead : ∀ s ∈ Icc (0 : Real) a', T - s ^ 2 ∈ D.regular := by
      intro s hs
      apply hreg
      have hs2 : s ^ 2 ≤ a' ^ 2 := (sq_le_sq₀ hs.1 ha'.le).2 hs.2
      constructor <;> nlinarith [sq_nonneg s]
    have hregTail : ∀ s ∈ Icc a' b', T - s ^ 2 ∈ D.regular := by
      intro s hs
      apply hreg
      have hs2 : s ^ 2 ≤ b' ^ 2 :=
        (sq_le_sq₀ (ha'.le.trans hs.1) hb'0.le).2 hs.2
      constructor <;> nlinarith [sq_nonneg s]
    have hmin : A a' ≤ lCost S T x (γ a') (a' ^ 2) :=
      redMinAct_le_lCost (I := I) S hS K T sigma hsigma hreg hRm x ha' ha'sigma (γ a')
    have hcost_le : lCost S T x (γ a') (a' ^ 2) ≤
        lRegularizedAction S T γ 0 a' := by
      rw [lCost_eq_regularity S T x (γ a') (a' ^ 2) (sq_nonneg a'),
        Real.sqrt_sq ha'.le]
      exact csInf_le
        (lRegularizedCosts_bdd_rm (I := I) S hS K T 0 a' le_rfl ha'.le
          (fun q hq => hreg ⟨(sub_le_sub_left ha'2sigma T).trans hq.1, hq.2⟩)
          (fun q hq z => hRm q ⟨(sub_le_sub_left ha'2sigma T).trans hq.1, hq.2⟩ z)
          x (γ a'))
        ⟨γ, hγ, hγ0, rfl, rfl⟩
    have hheadInt := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one
      (I := I) S hS.smoothMetric ⟨hS.scalarCont⟩ T 0 a' ha'.le γ hγ.contMDiffOn hregHead
    have htailInt := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one
      (I := I) S hS.smoothMetric ⟨hS.scalarCont⟩ T a' b' hab'.le γ hγ.contMDiffOn hregTail
    have hadd := lRegularizedAction_add (I := I) S T γ 0 a' b' hheadInt htailInt
    have htail := lRegularizedAct_tail_ge (I := I) S hS K T sigma a' b' hsigma.le
      ha'.le hab'.le hbs'.le hreg hRm γ hγ.contMDiffOn
    change A a' ≤ lRegularizedAction S T γ 0 b' + P * (b' - a')
    linarith
  exact DifferentialGeometry.Analysis.Calculus.minimalAction_lipschitzOn
    C L x A P (Real.sqrt sigma) hne hA hext hres ha hab.le hb

theorem redMinAct_lip [ConnectedSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (K T sigma : Real)
    (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (hsigma : 0 < sigma)
    (hreg : Icc (T - sigma) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K)
    (x : M) :
    ∃ C : NNReal, LipschitzOnWith C (redMinAct S T x)
      (Ioo 0 (Real.sqrt sigma)) := by
  let P : Real := redPotBound E K sigma
  refine ⟨Real.toNNReal P,
    LipschitzOnWith.of_dist_le' (K := P) ?_⟩
  intro a ha b hb
  rcases lt_trichotomy a b with hab | hab | hab
  · have hord := redMinAct_ord (I := I) S hS K T sigma hg hsigma hreg hRm x
      ha.1 hab hb.2
    simpa only [P, Real.dist_eq, abs_sub_comm,
      abs_of_nonpos (sub_nonpos.mpr hab.le), neg_sub] using hord
  · subst b
    simp only [dist_self, mul_zero, le_refl]
  · rw [dist_comm (redMinAct S T x a) (redMinAct S T x b), dist_comm a b]
    have hord := redMinAct_ord (I := I) S hS K T sigma hg hsigma hreg hRm x
      hb.1 hab ha.2
    simpa only [P, Real.dist_eq, abs_sub_comm,
      abs_of_nonpos (sub_nonpos.mpr hab.le), neg_sub] using hord

theorem redMinVal_cont [ConnectedSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (K T sigma : Real)
    (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (hsigma : 0 < sigma)
    (hreg : Icc (T - sigma) T ⊆ D.regular)
    (hRm : ∀ q ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K)
    (x : M) :
    ContinuousOn (redMinVal S T x) (Ioo 0 sigma) := by
  obtain ⟨C, hC⟩ := redMinAct_lip (I := I) S hS K T sigma hg hsigma hreg hRm x
  have hsqrt : MapsTo Real.sqrt (Ioo (0 : Real) sigma)
      (Ioo 0 (Real.sqrt sigma)) := by
    intro tau htau
    exact ⟨Real.sqrt_pos.2 htau.1,
      Real.sqrt_lt_sqrt htau.1.le htau.2⟩
  have hnum : ContinuousOn
      (fun tau : Real ↦ redMinAct S T x (Real.sqrt tau)) (Ioo 0 sigma) :=
    hC.continuousOn.comp' continuousOn_id.sqrt hsqrt
  have hden : ContinuousOn (fun tau : Real ↦ 2 * Real.sqrt tau)
      (Ioo 0 sigma) :=
    continuousOn_const.mul continuousOn_id.sqrt
  have hquot : ContinuousOn
      (fun tau : Real ↦ redMinAct S T x (Real.sqrt tau) /
        (2 * Real.sqrt tau)) (Ioo 0 sigma) :=
    hnum.div₀ hden fun tau htau ↦
      mul_ne_zero (by norm_num) (Real.sqrt_pos.2 htau.1).ne'
  refine hquot.congr ?_
  intro tau htau
  change redMinVal S T x tau =
    redMinAct S T x (Real.sqrt tau) / (2 * Real.sqrt tau)
  rw [redMinAct, Real.sq_sqrt htau.1.le]
  field_simp [(Real.sqrt_pos.2 htau.1).ne']

end DifferentialGeometry.RicciFlow.Perelman

end
