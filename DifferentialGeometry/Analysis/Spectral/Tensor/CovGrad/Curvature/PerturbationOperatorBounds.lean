import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ConnectionBicontraction
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.RicciTrace.Basic
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Uniform.OperatorNorm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ConnectionDifference.Curvature
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Curvature.RiemannOperatorDifferenceBounds
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import DifferentialGeometry.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Positivity.PerturbedInnerProductBound
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance tensorRSRiemannianNormedAddCommGroup_local
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ Tensor0SBundle.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (Tensor0SBundle.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

private local instance tensorRSModelAdd_local (r s : ℕ) :
    Add (Tensor0SBundle.TensorRSModel r s ℝ E) :=
  ContinuousLinearMap.addCommGroup.toAddCommMonoid.toAddCommSemigroup.toAddCommMagma.toAdd

private local instance tensorRSModelSub_local (r s : ℕ) :
    Sub (Tensor0SBundle.TensorRSModel r s ℝ E) :=
  ContinuousLinearMap.sub

private local instance tensorRSModelNeg_local (r s : ℕ) :
    Neg (Tensor0SBundle.TensorRSModel r s ℝ E) :=
  ContinuousLinearMap.neg

private local instance tensorRSModelZero_local (r s : ℕ) :
    Zero (Tensor0SBundle.TensorRSModel r s ℝ E) :=
  ContinuousLinearMap.zero

private local instance tensorRSModelSMul_local (r s : ℕ) :
    SMul ℝ (Tensor0SBundle.TensorRSModel r s ℝ E) :=
  ContinuousLinearMap.mulAction.toSMul

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem gZeroInner_self_le_of_g1_self_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
    (htie : ∀ (x : M) (v w : TangentSpace I x),
      g₁.inner x v w = g₀.inner x v w +
        ccTensorBilinSymm (I := I) g₀ P x v w)
    (x : M) (v : TangentSpace I x) {c : ℝ} (hc : g₁.inner x v v ≤ c) :
    (1 - δ) * g₀.inner x v v ≤ c := by
  have hlb := perturbedInner_self_lower_bound (I := I) (M := M) g₀
    (ccTensorBilinSymm (I := I) g₀ P) hδ x v
  rw [perturbedInner_apply] at hlb
  rw [← htie x v v] at hlb
  linarith

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem gZeroInner_self_le_neumann_of_g1_unit
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
    (htie : ∀ (x : M) (v w : TangentSpace I x),
      g₁.inner x v w = g₀.inner x v w +
        ccTensorBilinSymm (I := I) g₀ P x v w)
    (x : M) (v : TangentSpace I x) (hunit : g₁.inner x v v = 1) :
    g₀.inner x v v ≤ (1 - δ)⁻¹ := by
  have hcoeff : 0 < 1 - δ := by linarith
  have hkey := gZeroInner_self_le_of_g1_self_le (I := I) (M := M) g₀ g₁ P hδ htie x v
    (le_of_eq hunit)
  rw [show (1 - δ)⁻¹ = 1 / (1 - δ) from (one_div _).symm, le_div_iff₀ hcoeff]
  linarith

private lemma inv_le_inv_of_le_of_pos {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    a⁻¹ ≤ b⁻¹ := by
  have ha : 0 < a := lt_of_lt_of_le hb hab
  rw [inv_le_inv₀ ha hb]; exact hab

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
private lemma gNorm_triangle
    (g : SmoothRiemannianMetric I M) (x : M) (a b : TangentSpace I x) :
    Real.sqrt (g.inner x (a + b) (a + b)) ≤
      Real.sqrt (g.inner x a a) + Real.sqrt (g.inner x b b) := by
  have haa : 0 ≤ g.inner x a a := metric_inner_self_nonneg (I := I) (M := M) g x a
  have hbb : 0 ≤ g.inner x b b := metric_inner_self_nonneg (I := I) (M := M) g x b
  have hcs : g.inner x a b ≤ Real.sqrt (g.inner x a a) * Real.sqrt (g.inner x b b) := by
    refine le_trans (le_abs_self _) ?_
    exact abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g x a b
  have hexpand : g.inner x (a + b) (a + b) =
      g.inner x a a + 2 * g.inner x a b + g.inner x b b := by
    have h1 : g.inner x (a + b) (a + b) =
        g.inner x a (a + b) + g.inner x b (a + b) := by
      rw [map_add (g.inner x), add_apply]
    have h2 : g.inner x a (a + b) = g.inner x a a + g.inner x a b :=
      map_add (g.inner x a) a b
    have h3 : g.inner x b (a + b) = g.inner x b a + g.inner x b b :=
      map_add (g.inner x b) a b
    have h4 : g.inner x b a = g.inner x a b := g.symm x b a
    rw [h1, h2, h3, h4]; ring
  have hsum_nn : 0 ≤ Real.sqrt (g.inner x a a) + Real.sqrt (g.inner x b b) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [show Real.sqrt (g.inner x a a) + Real.sqrt (g.inner x b b) =
      Real.sqrt ((Real.sqrt (g.inner x a a) + Real.sqrt (g.inner x b b)) ^ 2) from
    (Real.sqrt_sq hsum_nn).symm]
  refine Real.sqrt_le_sqrt ?_
  rw [hexpand]
  have hsq : (Real.sqrt (g.inner x a a) + Real.sqrt (g.inner x b b)) ^ 2 =
      g.inner x a a + 2 * (Real.sqrt (g.inner x a a) * Real.sqrt (g.inner x b b)) +
        g.inner x b b := by
    rw [add_sq, Real.sq_sqrt haa, Real.sq_sqrt hbb]; ring
  rw [hsq]
  linarith [hcs]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
private lemma gNorm_sq_sub_eq_self_le
    (g : SmoothRiemannianMetric I M) (x : M) (a b : TangentSpace I x)
    {Ka Cb : ℝ} (hKa : 0 ≤ Ka) (hCb : 0 ≤ Cb) {p : ℝ} (hp : 0 ≤ p)
    (ha : g.inner x a a ≤ Ka ^ 2 * p) (hb : g.inner x b b ≤ Cb ^ 2 * p) :
    g.inner x (a + b) (a + b) ≤ (Ka + Cb) ^ 2 * p := by
  have hsqrtp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have ha' : Real.sqrt (g.inner x a a) ≤ Ka * Real.sqrt p := by
    have : Real.sqrt (g.inner x a a) ≤ Real.sqrt (Ka ^ 2 * p) := Real.sqrt_le_sqrt ha
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hKa] at this
  have hb' : Real.sqrt (g.inner x b b) ≤ Cb * Real.sqrt p := by
    have : Real.sqrt (g.inner x b b) ≤ Real.sqrt (Cb ^ 2 * p) := Real.sqrt_le_sqrt hb
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCb] at this
  have htri := gNorm_triangle (I := I) (M := M) g x a b
  have hsum_le : Real.sqrt (g.inner x (a + b) (a + b)) ≤ (Ka + Cb) * Real.sqrt p := by
    calc Real.sqrt (g.inner x (a + b) (a + b))
        ≤ Real.sqrt (g.inner x a a) + Real.sqrt (g.inner x b b) := htri
      _ ≤ Ka * Real.sqrt p + Cb * Real.sqrt p := add_le_add ha' hb'
      _ = (Ka + Cb) * Real.sqrt p := by ring
  have hab_nn : 0 ≤ g.inner x (a + b) (a + b) :=
    metric_inner_self_nonneg (I := I) (M := M) g x (a + b)
  have hrhs_nn : 0 ≤ (Ka + Cb) * Real.sqrt p :=
    mul_nonneg (add_nonneg hKa hCb) hsqrtp
  have hsq : g.inner x (a + b) (a + b) ≤ ((Ka + Cb) * Real.sqrt p) ^ 2 := by
    have hmul := mul_le_mul hsum_le hsum_le (Real.sqrt_nonneg _) hrhs_nn
    rw [Real.mul_self_sqrt hab_nn] at hmul
    rw [sq]; exact hmul
  calc g.inner x (a + b) (a + b) ≤ ((Ka + Cb) * Real.sqrt p) ^ 2 := hsq
    _ = (Ka + Cb) ^ 2 * (Real.sqrt p ^ 2) := by ring
    _ = (Ka + Cb) ^ 2 * p := by rw [Real.sq_sqrt hp]

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
theorem exists_riemannOp_LeviCivita_perturbed_gQuadratic_le_of_jetEnvelope
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (B : ℝ)
    (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ max δ₀ 0)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (x : M) (v w : TangentSpace I x),
          g₁.inner x v w = g₀.inner x v w +
            ccTensorBilinSymm (I := I) g₀ P x v w)
        (x : M),
        (∑ j ∈ Finset.range 3,
            (letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + j) I b) :=
              Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + j)
            ‖(iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x‖)) ≤ B →
          ∀ v w u : TangentSpace I x,
            g₀.inner x (riemannOp (cov := LeviCivita (I := I) g₁) x v w u)
                (riemannOp (cov := LeviCivita (I := I) g₁) x v w u) ≤
              C ^ 2 * g₀.inner x v v * g₀.inner x w w * g₀.inner x u u := by
  classical
  obtain ⟨Kbase, hKbase_nn, hKbase⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound (I := I) (M := M) g₀
  obtain ⟨CD, hCD_nn, hCD⟩ :=
    exists_riemannOp_LeviCivita_difference_gQuadratic_le_of_jetEnvelope
      (I := I) (M := M) g₀ hδ₀ B hB
  refine ⟨Real.sqrt Kbase + CD, add_nonneg (Real.sqrt_nonneg _) hCD_nn, ?_⟩
  intro g₁ P δ hδ_le hδ htie x henv v w u
  set R0 : TangentSpace I x := riemannOp (cov := LeviCivita (I := I) g₀) x v w u with hR0
  set R1 : TangentSpace I x := riemannOp (cov := LeviCivita (I := I) g₁) x v w u with hR1
  set p : ℝ := g₀.inner x v v * g₀.inner x w w * g₀.inner x u u with hp_def
  have hp_nn : 0 ≤ p := by
    rw [hp_def]
    exact mul_nonneg (mul_nonneg (metric_inner_self_nonneg (I := I) (M := M) g₀ x v)
      (metric_inner_self_nonneg (I := I) (M := M) g₀ x w))
      (metric_inner_self_nonneg (I := I) (M := M) g₀ x u)
  have hbase : g₀.inner x R0 R0 ≤ Real.sqrt Kbase ^ 2 * p := by
    rw [Real.sq_sqrt hKbase_nn, hp_def]
    have h := hKbase x v w u
    rw [← hR0] at h
    calc g₀.inner x R0 R0 ≤ Kbase * g₀.inner x v v * g₀.inner x w w * g₀.inner x u u := h
      _ = Kbase * (g₀.inner x v v * g₀.inner x w w * g₀.inner x u u) := by ring
  have hdiff : g₀.inner x (R1 - R0) (R1 - R0) ≤ CD ^ 2 * p := by
    have h := hCD g₁ P hδ_le hδ htie x henv v w u
    rw [← hR0, ← hR1] at h
    calc g₀.inner x (R1 - R0) (R1 - R0)
        ≤ CD ^ 2 * g₀.inner x v v * g₀.inner x w w * g₀.inner x u u := h
      _ = CD ^ 2 * p := by rw [hp_def]; ring
  have hsplit : R1 = R0 + (R1 - R0) := by abel
  have hkey := gNorm_sq_sub_eq_self_le (I := I) (M := M) g₀ x R0 (R1 - R0)
    (Real.sqrt_nonneg Kbase) hCD_nn hp_nn hbase hdiff
  rw [← hsplit] at hkey
  calc g₀.inner x R1 R1 ≤ (Real.sqrt Kbase + CD) ^ 2 * p := hkey
    _ = (Real.sqrt Kbase + CD) ^ 2 * g₀.inner x v v * g₀.inner x w w * g₀.inner x u u := by
        rw [hp_def]; ring

private lemma sqrt_le_of_mul_quadratic_le {a K p q : ℝ}
    (hK : 0 ≤ K) (hp : 0 ≤ p) (h : a ≤ K ^ 2 * p * q) :
    Real.sqrt a ≤ K * Real.sqrt p * Real.sqrt q := by
  calc Real.sqrt a ≤ Real.sqrt (K ^ 2 * p * q) := Real.sqrt_le_sqrt h
    _ = K * Real.sqrt p * Real.sqrt q := by
      rw [Real.sqrt_mul (mul_nonneg (sq_nonneg K) hp),
        Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]

private lemma perturbed_quadratic_coefficient_le {m δ K p q : ℝ}
    (hm0 : 0 ≤ m) (hmpos : 0 < 1 - m) (hδm : δ ≤ m)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (1 + m) * (K ^ 2 * (1 - δ)⁻¹ * p * q) ≤
      (K * Real.sqrt ((1 + m) * (1 - m)⁻¹)) ^ 2 * p * q := by
  have hinv_le : (1 - δ)⁻¹ ≤ (1 - m)⁻¹ :=
    inv_le_inv_of_le_of_pos hmpos (sub_le_sub_left hδm 1)
  have hmplus : 0 ≤ 1 + m := add_nonneg zero_le_one hm0
  have hrad : 0 ≤ (1 + m) * (1 - m)⁻¹ :=
    mul_nonneg hmplus (inv_nonneg.mpr hmpos.le)
  rw [mul_pow, Real.sq_sqrt hrad]
  have hstep : (1 + m) * (K ^ 2 * (1 - δ)⁻¹) ≤
      K ^ 2 * ((1 + m) * (1 - m)⁻¹) := by
    calc (1 + m) * (K ^ 2 * (1 - δ)⁻¹)
        = K ^ 2 * ((1 + m) * (1 - δ)⁻¹) := by ring
      _ ≤ K ^ 2 * ((1 + m) * (1 - m)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hinv_le hmplus) (sq_nonneg K)
  calc (1 + m) * (K ^ 2 * (1 - δ)⁻¹ * p * q)
      = ((1 + m) * (K ^ 2 * (1 - δ)⁻¹)) * (p * q) := by ring
    _ ≤ (K ^ 2 * ((1 + m) * (1 - m)⁻¹)) * (p * q) :=
      mul_le_mul_of_nonneg_right hstep (mul_nonneg hp hq)
    _ = K ^ 2 * ((1 + m) * (1 - m)⁻¹) * p * q := by ring

private lemma quadratic_le_of_lower_and_trace_bound {a m δ N K p q : ℝ}
    (hmpos : 0 < 1 - m) (hδm : δ ≤ m) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hlower : (1 - δ) * q ≤ a)
    (hupper : a ≤ N * (K * Real.sqrt p * Real.sqrt q)) :
    q ≤ ((1 - m)⁻¹ * (N * K)) ^ 2 * p := by
  have hsqrt : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hrhs : 0 ≤ N * K * Real.sqrt p :=
    mul_nonneg (mul_nonneg hN hK) (Real.sqrt_nonneg p)
  have hcombined : ((1 - m) * Real.sqrt q) * Real.sqrt q ≤
      (N * K * Real.sqrt p) * Real.sqrt q := by
    calc ((1 - m) * Real.sqrt q) * Real.sqrt q
        = (1 - m) * q := by rw [mul_assoc, Real.mul_self_sqrt hq]
      _ ≤ (1 - δ) * q :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left hδm 1) hq
      _ ≤ a := hlower
      _ ≤ N * (K * Real.sqrt p * Real.sqrt q) := hupper
      _ = (N * K * Real.sqrt p) * Real.sqrt q := by ring
  have hcancel : (1 - m) * Real.sqrt q ≤ N * K * Real.sqrt p := by
    rcases eq_or_lt_of_le hsqrt with hzero | hpos
    · rw [← hzero, mul_zero]
      exact hrhs
    · exact le_of_mul_le_mul_right hcombined hpos
  have hbound : Real.sqrt q ≤ ((1 - m)⁻¹ * (N * K)) * Real.sqrt p := by
    calc
      Real.sqrt q = (1 - m)⁻¹ * ((1 - m) * Real.sqrt q) := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hmpos), one_mul]
      _ ≤ (1 - m)⁻¹ * (N * K * Real.sqrt p) :=
        mul_le_mul_of_nonneg_left hcancel (inv_nonneg.mpr hmpos.le)
      _ = ((1 - m)⁻¹ * (N * K)) * Real.sqrt p := (mul_assoc _ _ _).symm
  have hbound_nn : 0 ≤ ((1 - m)⁻¹ * (N * K)) * Real.sqrt p :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hmpos.le) (mul_nonneg hN hK))
      (Real.sqrt_nonneg p)
  have hsq := mul_le_mul hbound hbound hsqrt hbound_nn
  rw [← sq, ← sq, Real.sq_sqrt hq, mul_pow, Real.sq_sqrt hp] at hsq
  exact hsq

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
theorem exists_ricEndoRaisedFib_perturbed_gQuadratic_le_of_jetEnvelope
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) (B : ℝ)
    (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ max δ₀ 0)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (x : M) (v w : TangentSpace I x),
          g₁.inner x v w = g₀.inner x v w +
            ccTensorBilinSymm (I := I) g₀ P x v w)
        (x : M),
        (∑ j ∈ Finset.range 3,
            (letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + j) I b) :=
              Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + j)
            ‖(iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x‖)) ≤ B →
          ∀ v : TangentSpace I x,
            g₀.inner x (ricEndoRaisedFib (I := I) g₁ x v)
                (ricEndoRaisedFib (I := I) g₁ x v) ≤ C ^ 2 * g₀.inner x v v := by
  classical
  set m : ℝ := max δ₀ 0 with hm_def
  have hm0 : 0 ≤ m := le_max_right _ _
  have hm1 : m < 1 := max_lt hδ₀ (by norm_num)
  have hmpos : 0 < 1 - m := by linarith
  have hm_inv_nn : (0 : ℝ) ≤ (1 - m)⁻¹ := inv_nonneg.mpr (le_of_lt hmpos)
  set N : ℝ := (Module.finrank ℝ E : ℝ) with hN_def
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  obtain ⟨C1, hC1_nn, hC1⟩ :=
    exists_riemannOp_LeviCivita_perturbed_gQuadratic_le_of_jetEnvelope
      (I := I) (M := M) g₀ hδ₀ B hB
  refine ⟨(1 - m)⁻¹ * (N * (C1 * Real.sqrt ((1 + m) * (1 - m)⁻¹))),
      by positivity, ?_⟩
  intro g₁ P δ hδ_le hδ htie x henv v
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hm1
  have hδpos : 0 < 1 - δ := by linarith
  set Λ : TangentSpace I x := ricEndoRaisedFib (I := I) g₁ x v with hΛ
  set Bf : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i => smoothOrthoFrame (I := I) g₁ x i x with hBf
  have hBorth : ∀ i j : Fin (Module.finrank ℝ E),
      g₁.inner x (Bf i) (Bf j) = if i = j then (1 : ℝ) else 0 := by
    intro i j; exact smoothOrthoFrame_orthonormal_at_center (I := I) g₁ x i j
  have hg1δ : ∀ a : TangentSpace I x, g₁.inner x a a ≤ (1 + δ) * g₀.inner x a a := by
    intro a
    have h := gInner_self_le_of_gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ P) hδ x a
    rw [← htie x a a] at h; exact h
  have hg0v_nn : 0 ≤ g₀.inner x v v := metric_inner_self_nonneg (I := I) (M := M) g₀ x v
  have hg0Λ_nn : 0 ≤ g₀.inner x Λ Λ := metric_inner_self_nonneg (I := I) (M := M) g₀ x Λ
  have hframe_g0 : ∀ i : Fin (Module.finrank ℝ E),
      g₀.inner x (Bf i) (Bf i) ≤ (1 - δ)⁻¹ := by
    intro i
    refine gZeroInner_self_le_neumann_of_g1_unit (I := I) (M := M) g₀ g₁ P hδ_lt hδ htie x _ ?_
    rw [hBf]
    rw [show g₁.inner x (smoothOrthoFrame (I := I) g₁ x i x)
          (smoothOrthoFrame (I := I) g₁ x i x) = if i = i then (1 : ℝ) else 0 from
      smoothOrthoFrame_orthonormal_at_center (I := I) g₁ x i i]
    simp
  set Kc : ℝ := C1 * Real.sqrt ((1 + m) * (1 - m)⁻¹) with hKc
  have hKc_nn : 0 ≤ Kc := mul_nonneg hC1_nn (Real.sqrt_nonneg _)
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      |g₁.inner x (riemannOp (cov := LeviCivita (I := I) g₁) x (Bf i) v Λ) (Bf i)| ≤
        Kc * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x Λ Λ) := by
    intro i
    set R : TangentSpace I x :=
      riemannOp (cov := LeviCivita (I := I) g₁) x (Bf i) v Λ with hR
    have hCS := abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g₁ x R (Bf i)
    have hBii : g₁.inner x (Bf i) (Bf i) = 1 := by rw [hBorth i i]; simp
    rw [hBii, Real.sqrt_one, mul_one] at hCS
    have hg0RR : g₀.inner x R R ≤ C1 ^ 2 * (1 - δ)⁻¹ * g₀.inner x v v * g₀.inner x Λ Λ := by
      have hR2 := hC1 g₁ P hδ_le hδ htie x henv (Bf i) v Λ
      rw [← hR] at hR2
      have hfi := hframe_g0 i
      have hC1sq_nn : 0 ≤ C1 ^ 2 := sq_nonneg _
      calc g₀.inner x R R
          ≤ C1 ^ 2 * g₀.inner x (Bf i) (Bf i) * g₀.inner x v v * g₀.inner x Λ Λ := hR2
        _ ≤ C1 ^ 2 * (1 - δ)⁻¹ * g₀.inner x v v * g₀.inner x Λ Λ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfi hC1sq_nn) hg0v_nn) hg0Λ_nn
    have hg1RR : g₁.inner x R R ≤
        (1 + m) * (C1 ^ 2 * (1 - δ)⁻¹ * g₀.inner x v v * g₀.inner x Λ Λ) := by
      have h := hg1δ R
      have hg0RR_nn : 0 ≤ g₀.inner x R R := metric_inner_self_nonneg (I := I) (M := M) g₀ x R
      have hδm : (1 + δ) ≤ (1 + m) := by linarith
      calc g₁.inner x R R ≤ (1 + δ) * g₀.inner x R R := h
        _ ≤ (1 + m) * g₀.inner x R R := mul_le_mul_of_nonneg_right hδm hg0RR_nn
        _ ≤ (1 + m) * (C1 ^ 2 * (1 - δ)⁻¹ * g₀.inner x v v * g₀.inner x Λ Λ) :=
            mul_le_mul_of_nonneg_left hg0RR (by linarith)
    have hbnd : (1 + m) * (C1 ^ 2 * (1 - δ)⁻¹ * g₀.inner x v v * g₀.inner x Λ Λ) ≤
        Kc ^ 2 * g₀.inner x v v * g₀.inner x Λ Λ :=
      perturbed_quadratic_coefficient_le hm0 hmpos hδ_le hg0v_nn hg0Λ_nn
    have hg1RR' : g₁.inner x R R ≤ Kc ^ 2 * g₀.inner x v v * g₀.inner x Λ Λ :=
      le_trans hg1RR hbnd
    have hsqrtRR : Real.sqrt (g₁.inner x R R) ≤
        Kc * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x Λ Λ) :=
      sqrt_le_of_mul_quadratic_le hKc_nn hg0v_nn hg1RR'
    exact le_trans hCS hsqrtRR
  have htrace : g₁.inner x Λ Λ =
      ∑ i : Fin (Module.finrank ℝ E),
        g₁.inner x (riemannOp (cov := LeviCivita (I := I) g₁) x (Bf i) v Λ) (Bf i) := by
    have hric := inner_ricEndoRaisedFib (I := I) g₁ x v Λ
    rw [hΛ] at hric ⊢
    rw [hric]
    exact ricciTensor_eq_orthonormal_trace (I := I) g₁ x v Λ Bf hBorth
  have hg1ΛΛ_le : g₁.inner x Λ Λ ≤
      N * (Kc * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x Λ Λ)) := by
    rw [htrace]
    calc ∑ i : Fin (Module.finrank ℝ E),
          g₁.inner x (riemannOp (cov := LeviCivita (I := I) g₁) x (Bf i) v Λ) (Bf i)
        ≤ ∑ i : Fin (Module.finrank ℝ E),
            Kc * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x Λ Λ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact le_trans (le_abs_self _) (hterm i)
      _ = N * (Kc * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x Λ Λ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hN_def]
  have hg0lower : (1 - δ) * g₀.inner x Λ Λ ≤ g₁.inner x Λ Λ := by
    have h := gZeroInner_self_le_of_g1_self_le (I := I) (M := M) g₀ g₁ P hδ htie x Λ
      (c := g₁.inner x Λ Λ) (le_refl _)
    exact h
  have hgoal : g₀.inner x Λ Λ ≤ ((1 - m)⁻¹ * (N * Kc)) ^ 2 * g₀.inner x v v :=
    quadratic_le_of_lower_and_trace_bound hmpos hδ_le hN0 hKc_nn hg0v_nn hg0Λ_nn
      hg0lower hg1ΛΛ_le
  exact hgoal

end Curvature
end Geometry
end DifferentialGeometry

end
