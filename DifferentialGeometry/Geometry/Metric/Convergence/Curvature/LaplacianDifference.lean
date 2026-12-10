module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
public import DifferentialGeometry.Geometry.Connection.ConnectionDifferenceNorm
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Metric.Convergence.Curvature


open _root_.Bundle

open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [CompactSpace M] [NeZero (Module.finrank Real E)]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    [NeZero (Module.finrank ℝ E)] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private theorem mtf_eq_mt0S
    (g : SmoothRiemannianMetric I M) (x : M) :
    MetricCompatibility.Tensor.metricTensorField (I := I) g x =
      metricTensor0S (I := I) g x := by
  ext v
  rw [MetricCompatibility.Tensor.metricTensorField_apply, metricTensor0S_apply]

omit [I.Boundaryless] [CompactSpace M] [NeZero (Module.finrank ℝ E)] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
private theorem diffZero_eq
    (h g gRef : SmoothRiemannianMetric I M) (x : M) :
    metricDiffCovDerivAt (I := I) 0 h g gRef x =
      metricTensor0S (I := I) h x - metricTensor0S (I := I) g x := by
  unfold metricDiffCovDerivAt
  change MetricCompatibility.Tensor.metricTensorField (I := I) h x -
      MetricCompatibility.Tensor.metricTensorField (I := I) g x = _
  rw [mtf_eq_mt0S, mtf_eq_mt0S]

omit [I.Boundaryless] [CompactSpace M] [NeZero (Module.finrank ℝ E)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
private theorem covSelfOneAt
    (g : SmoothRiemannianMetric I M) (x : M) :
    Convergence.CovariantDerivative.metricCovDeriv (I := I) g g 1 x = 0 := by
  apply ContinuousMultilinearMap.ext
  intro slots
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) x (slots 0)
  have hcons : Fin.cons (X x) (Fin.tail slots) = slots := by
    rw [hX]
    exact Fin.cons_self_tail slots
  have hstep := Convergence.CovariantDerivative.metricCovDeriv_one_apply_section
    (I := I) g g X x (Fin.tail slots)
  have hzero :
      TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) 2
        (leviCivitaConnection (I := I) g) X
        (Convergence.CovariantDerivative.metricCovDeriv (I := I) g g 0) x = 0 := by
    have hbase : Convergence.CovariantDerivative.metricCovDeriv (I := I) g g 0 =
        MetricCompatibility.Tensor.metricTensorField (I := I) g := rfl
    rw [hbase]
    exact MetricCompatibility.Tensor.nabla_metric_zero (I := I)
      (leviCivitaConnection (I := I) g) g
      (leviCivitaConnection_isMetricCompatible (I := I) g) X x
  calc
    Convergence.CovariantDerivative.metricCovDeriv (I := I) g g 1 x slots =
        Convergence.CovariantDerivative.metricCovDeriv (I := I) g g 1 x
          (Fin.cons (X x) (Fin.tail slots)) := by rw [hcons]
    _ = TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M) 2
          (leviCivitaConnection (I := I) g) X
          (Convergence.CovariantDerivative.metricCovDeriv (I := I) g g 0) x (Fin.tail slots) := hstep
    _ = 0 := by rw [hzero]; rfl
    _ = (0 : TensorField.Tensor0SSpace 3 I x) slots := rfl

omit [I.Boundaryless] [CompactSpace M] [NeZero (Module.finrank ℝ E)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
private theorem covOne_eq_deriv
    (h g : SmoothRiemannianMetric I M) (x : M) :
    Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) 1 h g x =
      metricDerivNorm (I := I) 1 h g g x := by
  unfold Convergence.CovariantDerivative.Bounds.metricCovDerivNorm metricDerivNorm metricDiffCovDerivAt
  rw [covSelfOneAt (I := I) g x]
  exact (congrArg
    (fun A : TensorField.Tensor0SSpace (1 + 2) I x =>
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g x (1 + 2) A))
    (sub_zero (Convergence.CovariantDerivative.metricCovDeriv (I := I) h g 1 x))).symm

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    [NeZero (Module.finrank ℝ E)] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [IsManifold I 1 M] in
private theorem normSq0S_nonneg'
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A : TensorField.Tensor0SSpace s I x) :
    0 <= TensorInner.FiberMetric.normSq0S (I := I) g x s A := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    intro i j
    constructor <;> simp [TensorInner.Tensor0S.Coordinates.identityInvMetric,
      TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON]
  rw [TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq
    (I := I) g x s basis hinv A]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    [NeZero (Module.finrank ℝ E)] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private theorem normSqRS_nonneg'
    (g : SmoothRiemannianMetric I M) (x : M) (r s : Nat)
    (A : TensorField.TensorRSSpace r s I x) :
    0 <= TensorInner.FiberMetric.normSqRS (I := I) (g := g) (x := x) r s A := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    intro i j
    constructor <;> simp [TensorInner.Tensor0S.Coordinates.identityInvMetric,
      TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON]
  rw [TensorInner.TensorRS.normSqRS_identity_eq_componentL2SqRS
    (I := I) g x r s basis hinv A]
  unfold TensorInner.TensorRS.componentL2SqRS
  exact Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    [NeZero (Module.finrank ℝ E)] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [IsManifold I 1 M] in
private theorem trace_sq_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : TensorField.Tensor0SSpace 2 I x) :
    (metricTracePair0SAt (I := I) g A) ^ 2 <=
      (Module.finrank Real (TangentSpace I x) : Real) *
        TensorInner.FiberMetric.normSq0S (I := I) g x 2 A := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    intro i j
    constructor <;> simp [TensorInner.Tensor0S.Coordinates.identityInvMetric,
      TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON]
  simpa using metricTracePair0SAt_sq_le_card_mul_normSq0S
    (I := I) g basis
    (TensorInner.Tensor0S.Coordinates.identityInvMetric
      (Idx := Fin (Module.finrank Real (TangentSpace I x))))
    hinv A

omit [I.Boundaryless] [CompactSpace M] [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lcDiff_norm_le
    {K : Set M} (g h : SmoothRiemannianMetric I M) {C : Real}
    (hEq : Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) K g h C)
    {x : M} (hx : x ∈ K) :
    Real.sqrt
        (TensorInner.FiberMetric.normSqRS
          (I := I) (g := h) (x := x) 1 2
          (TensorNabla.Tensor0S.connectionDifferenceTensorAt
            (I := I)
            (leviCivitaConnection (I := I) h)
            (leviCivitaConnection (I := I) g) x)) <=
      (3 / 2 : Real) *
        (Real.sqrt (C ^ 3) *
          metricDerivNorm (I := I) 1 h g g x) := by
  classical
  obtain ⟨_, basis, hhinv, _, _, _⟩ :=
    Convergence.CovariantDerivative.exists_diagInv_of_metricUniformEquivalentOn
      (I := I) (Convergence.CovariantDerivative.metricUniformEquivalentOn_symm (I := I) hEq) hx
  have hdiff := Convergence.CovariantDerivative.diff_le_covOne_basis_ref_lc
    (I := I) h g hx C hEq basis hhinv
  simpa only [covOne_eq_deriv] using hdiff

omit [NeZero (Module.finrank ℝ E)] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [CompactSpace M] in
omit [SigmaCompactSpace M] [CompleteSpace E] in
private theorem delta_eq_lap
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} (hf : ContMDiff I 𝓘(Real, Real) ∞ f) (x : M) :
    ΔG (I := I) g ⟨_, hf⟩ x =
      laplacian (I := I) (leviCivitaConnection (I := I) g) g f x := by
  exact (laplacian_levi_eq (E := E) (H := H) (I := I) (M := M)
    (g := g) (f := f) hf x).symm

private theorem lapDiff_sq_core_scalar
    (a b n rho z t H D U V B : Real)
    (hn : 0 <= n) (hrho : 0 <= rho)
    (hH : 0 <= H) (hD : 0 <= D) (hU : 0 <= U) (hB : 0 <= B)
    (hz : z <= rho) (ht : t <= rho)
    (ha0 : |a| <= n * 2 * z * Real.sqrt H)
    (hconn0 : Real.sqrt D <= (3 / 2 : Real) * (Real.sqrt ((2 : Real) ^ 3) * t))
    (hdu : U <= 2 * V)
    (hout0 : Real.sqrt B <= Real.sqrt D * Real.sqrt U)
    (hb0 : b ^ 2 <= n * B) :
    (a - b) ^ 2 <= 8 * n ^ 2 * rho ^ 2 * H + 72 * n * rho ^ 2 * V := by
  have ha : |a| <= 2 * n * rho * Real.sqrt H := by
    calc
      |a| <= n * 2 * z * Real.sqrt H := ha0
      _ <= n * 2 * rho * Real.sqrt H :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hz (mul_nonneg hn (by norm_num)))
          (Real.sqrt_nonneg _)
      _ = 2 * n * rho * Real.sqrt H := by ring
  have ha_sq : a ^ 2 <= 4 * n ^ 2 * rho ^ 2 * H := by
    have hR : 0 <= 2 * n * rho * Real.sqrt H := by positivity
    have hsquare := (sq_le_sq₀ (abs_nonneg a) hR).2 ha
    calc
      a ^ 2 = |a| ^ 2 := by rw [sq_abs]
      _ <= (2 * n * rho * Real.sqrt H) ^ 2 := hsquare
      _ = 4 * n ^ 2 * rho ^ 2 * (Real.sqrt H) ^ 2 := by ring
      _ = 4 * n ^ 2 * rho ^ 2 * H := by rw [Real.sq_sqrt hH]
  have hconn : Real.sqrt D <= (3 / 2 : Real) *
      (Real.sqrt ((2 : Real) ^ 3) * rho) :=
    hconn0.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)) (by norm_num))
  have hconn_sq : D <= 18 * rho ^ 2 := by
    have hR : 0 <= (3 / 2 : Real) * (Real.sqrt ((2 : Real) ^ 3) * rho) := by
      positivity
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg _) hR).2 hconn
    calc
      D = (Real.sqrt D) ^ 2 := by rw [Real.sq_sqrt hD]
      _ <= ((3 / 2 : Real) * (Real.sqrt ((2 : Real) ^ 3) * rho)) ^ 2 := hsquare
      _ = 18 * rho ^ 2 := by
        have hsqrt : (Real.sqrt ((2 : Real) ^ 3)) ^ 2 = 8 := by norm_num
        rw [mul_pow, mul_pow, hsqrt]
        ring
  have hout : B <= D * U := by
    have hR : 0 <= Real.sqrt D * Real.sqrt U := by positivity
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg _) hR).2 hout0
    calc
      B = (Real.sqrt B) ^ 2 := by rw [Real.sq_sqrt hB]
      _ <= (Real.sqrt D * Real.sqrt U) ^ 2 := hsquare
      _ = D * U := by rw [mul_pow, Real.sq_sqrt hD, Real.sq_sqrt hU]
  have hout' : B <= 36 * rho ^ 2 * V := by
    calc
      B <= D * U := hout
      _ <= (18 * rho ^ 2) * U := mul_le_mul_of_nonneg_right hconn_sq hU
      _ <= (18 * rho ^ 2) * (2 * V) :=
        mul_le_mul_of_nonneg_left hdu (by positivity)
      _ = 36 * rho ^ 2 * V := by ring
  have hb_sq : b ^ 2 <= 36 * n * rho ^ 2 * V := by
    calc
      b ^ 2 <= n * B := hb0
      _ <= n * (36 * rho ^ 2 * V) := mul_le_mul_of_nonneg_left hout' hn
      _ = 36 * n * rho ^ 2 * V := by ring
  have hsub : (a - b) ^ 2 <= 2 * a ^ 2 + 2 * b ^ 2 := by
    nlinarith only [sq_nonneg (a + b)]
  calc
    (a - b) ^ 2 <= 2 * a ^ 2 + 2 * b ^ 2 := hsub
    _ <= 2 * (4 * n ^ 2 * rho ^ 2 * H) + 2 * (36 * n * rho ^ 2 * V) :=
      add_le_add
        (mul_le_mul_of_nonneg_left ha_sq (by norm_num))
        (mul_le_mul_of_nonneg_left hb_sq (by norm_num))
    _ = 8 * n ^ 2 * rho ^ 2 * H + 72 * n * rho ^ 2 * V := by ring

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem lapDiff_sq_core
    (g h : SmoothRiemannianMetric I M)
    {f : M -> Real} (hf : ContMDiff I 𝓘(Real, Real) ∞ f)
    (x : M) (rho : Real) (hrho : 0 <= rho)
    (hEq : Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) Set.univ g h 2)
    (hzero :
      Real.sqrt
        (TensorInner.FiberMetric.normSq0S (I := I) g x 2
          (metricTensor0S (I := I) h x - metricTensor0S (I := I) g x)) <= rho)
    (hone : metricDerivNorm (I := I) 1 h g g x <= rho) :
    (ΔG (I := I) h ⟨_, hf⟩ x - ΔG (I := I) g ⟨_, hf⟩ x) ^ 2 <=
      8 * (Module.finrank Real E : Real) ^ 2 * rho ^ 2 *
          TensorInner.FiberMetric.normSq0S (I := I) g x 2
            (leviHessSec (I := I) g f hf x) +
        72 * (Module.finrank Real E : Real) * rho ^ 2 *
          TensorInner.FiberMetric.normSq0S (I := I) g x 1
            (duSec (I := I) f hf x) := by
  classical
  let covH := leviCivitaConnection (I := I) h
  let covG := leviCivitaConnection (I := I) g
  let Hess := leviHessSec (I := I) g f hf x
  let du := duSec (I := I) f hf x
  let D := TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) covH covG x
  let B := TensorField.bilinearCovectorComp (I := I)
    (CovariantDerivative.difference covH covG x) du
  let a := metricTracePair0SAt (I := I) h Hess -
    metricTracePair0SAt (I := I) g Hess
  let b := metricTracePair0SAt (I := I) h B
  have hEqx := hEq.2 x (Set.mem_univ x)
  have ha0 :
      |a| <= (Module.finrank Real (TangentSpace I x) : Real) * 2 *
        Real.sqrt
          (TensorInner.FiberMetric.normSq0S (I := I) g x 2
            (metricTensor0S (I := I) h x - metricTensor0S (I := I) g x)) *
        Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g x 2 Hess) := by
    simpa only [a] using
      trace_sub_le_c0 (I := I) g h x (C := (2 : Real)) (by norm_num) hEqx Hess
  have hHess0 : 0 <= TensorInner.FiberMetric.normSq0S (I := I) g x 2 Hess :=
    normSq0S_nonneg' (I := I) g x 2 Hess
  have hconn0 :
      Real.sqrt (TensorInner.FiberMetric.normSqRS
        (I := I) (g := h) (x := x) 1 2 D) <=
        (3 / 2 : Real) * (Real.sqrt ((2 : Real) ^ 3) *
          metricDerivNorm (I := I) 1 h g g x) := by
    simpa only [D, covH, covG] using
      lcDiff_norm_le (I := I) (K := Set.univ) g h hEq
        (x := x) (Set.mem_univ x)
  have hD0 : 0 <= TensorInner.FiberMetric.normSqRS
      (I := I) (g := h) (x := x) 1 2 D :=
    normSqRS_nonneg' (I := I) h x 1 2 D
  have hdu0 : 0 <= TensorInner.FiberMetric.normSq0S (I := I) h x 1 du :=
    normSq0S_nonneg' (I := I) h x 1 du
  have hdu : TensorInner.FiberMetric.normSq0S (I := I) h x 1 du <=
      2 * TensorInner.FiberMetric.normSq0S (I := I) g x 1 du := by
    simpa using TensorInner.Tensor0S.Coordinates.normSq0S_upper_le_of_equiv
      (I := I) g h x 1 (C := (2 : Real)) (by norm_num) hEqx du
  have hB0 : 0 <= TensorInner.FiberMetric.normSq0S (I := I) h x 2 B :=
    normSq0S_nonneg' (I := I) h x 2 B
  have hout0 :
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) h x 2 B) <=
        Real.sqrt (TensorInner.FiberMetric.normSqRS
          (I := I) (g := h) (x := x) 1 2 D) *
          Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) h x 1 du) := by
    simpa only [B, D, covH, covG] using
      Connection.connOut_norm_le (I := I) h covH covG du
  have hb0 : b ^ 2 <= (Module.finrank Real E : Real) *
      TensorInner.FiberMetric.normSq0S (I := I) h x 2 B := by
    have hfr : Module.finrank Real (TangentSpace I x) =
        Module.finrank Real E := rfl
    simpa only [b, hfr] using trace_sq_le (I := I) h x B
  have hlap0 := lap_sub_conn (I := I) covH covG
    (leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) h)
    (leviCivitaConnection_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g)
    h g
    (leviCivitaConnection_isMetricCompatible (I := I) h)
    (leviCivitaConnection_isMetricCompatible (I := I) g)
    f hf x
  have hlap : ΔG (I := I) h ⟨_, hf⟩ x - ΔG (I := I) g ⟨_, hf⟩ x = a - b := by
    have hh := delta_eq_lap (I := I) h hf x
    have hg := delta_eq_lap (I := I) g hf x
    rw [hh, hg]
    simpa only [a, b, Hess, B, du, covH, covG, leviHessSec, scalarLapTraceAt_eq_pair] using hlap0
  rw [hlap]
  exact lapDiff_sq_core_scalar a b (Module.finrank Real E : Real) rho
    (Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g x 2
      (metricTensor0S (I := I) h x - metricTensor0S (I := I) g x)))
    (metricDerivNorm (I := I) 1 h g g x)
    (TensorInner.FiberMetric.normSq0S (I := I) g x 2 Hess)
    (TensorInner.FiberMetric.normSqRS (I := I) (g := h) (x := x) 1 2 D)
    (TensorInner.FiberMetric.normSq0S (I := I) h x 1 du)
    (TensorInner.FiberMetric.normSq0S (I := I) g x 1 du)
    (TensorInner.FiberMetric.normSq0S (I := I) h x 2 B)
    (Nat.cast_nonneg _) hrho hHess0 hD0 hdu0 hB0 hzero hone
    ha0 hconn0 hdu hout0 hb0

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lapDiff_sq_le
    (g h : SmoothRiemannianMetric I M)
    {f : M -> Real} (hf : ContMDiff I 𝓘(Real, Real) ∞ f)
    (x : M)
    (hsmall :
      (Module.finrank Real E : Real) *
        metricDerivNormSupOn (I := I) Set.univ 1 h g g <= (1 / 2 : Real)) :
    (ΔG (I := I) h ⟨_, hf⟩ x - ΔG (I := I) g ⟨_, hf⟩ x) ^ 2 <=
      8 * (Module.finrank Real E : Real) ^ 2 *
          (metricDerivNormSupOn (I := I) Set.univ 1 h g g) ^ 2 *
          TensorInner.FiberMetric.normSq0S (I := I) g x 2
            (leviHessSec (I := I) g f hf x) +
        72 * (Module.finrank Real E : Real) *
          (metricDerivNormSupOn (I := I) Set.univ 1 h g g) ^ 2 *
          TensorInner.FiberMetric.normSq0S (I := I) g x 1
            (duSec (I := I) f hf x) := by
  let rho := metricDerivNormSupOn (I := I) Set.univ 1 h g g
  have hzero0 : metricDerivNorm (I := I) 0 h g g x <= rho :=
    Convergence.CovariantDerivative.derivNorm_le_sup (I := I) (K := Set.univ) isCompact_univ
      (a := 0) (p := 1) (by omega) h g g (Set.mem_univ x)
  have hrho : 0 <= rho :=
    (Real.sqrt_nonneg _).trans hzero0
  have hpoint : forall y : M, y ∈ (Set.univ : Set M) ->
      (Module.finrank Real (TangentSpace I y) : Real) *
        metricDerivNorm (I := I) 0 h g g y <= (1 / 2 : Real) := by
    intro y _
    have hy : metricDerivNorm (I := I) 0 h g g y <= rho :=
      Convergence.CovariantDerivative.derivNorm_le_sup (I := I) (K := Set.univ) isCompact_univ
        (a := 0) (p := 1) (by omega) h g g (Set.mem_univ y)
    have hfr : Module.finrank Real (TangentSpace I y) =
        Module.finrank Real E := rfl
    calc
      (Module.finrank Real (TangentSpace I y) : Real) *
          metricDerivNorm (I := I) 0 h g g y =
        (Module.finrank Real E : Real) *
          metricDerivNorm (I := I) 0 h g g y := by rw [hfr]
      _ <= (Module.finrank Real E : Real) * rho :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      _ <= (1 / 2 : Real) := by simpa only [rho] using hsmall
  have hEq0 := metricUniformEquivalentOn_of_metricDerivNorm
    (I := I) (K := Set.univ) h g
    (δ := (1 / 2 : Real)) (by norm_num) (by norm_num) hpoint
  have hEq : Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) Set.univ g h 2 := by
    simpa only [show (1 - (1 / 2 : Real))⁻¹ = 2 by norm_num] using hEq0
  have hzero :
      Real.sqrt
        (TensorInner.FiberMetric.normSq0S (I := I) g x 2
          (metricTensor0S (I := I) h x - metricTensor0S (I := I) g x)) <= rho := by
    simpa only [metricDerivNorm, diffZero_eq] using hzero0
  have hone : metricDerivNorm (I := I) 1 h g g x <= rho :=
    Convergence.CovariantDerivative.derivNorm_le_sup (I := I) (K := Set.univ) isCompact_univ
      (a := 1) (p := 1) le_rfl h g g (Set.mem_univ x)
  simpa only [rho] using
    lapDiff_sq_core (I := I) g h hf x rho hrho hEq hzero hone


end DifferentialGeometry.Geometry.Metric.Convergence.Curvature

end
