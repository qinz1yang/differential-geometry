import DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.Defs
import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.L2
import DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothScalar.MulLp
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace H1

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def smoothMulH1Fun
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    SmoothScalar g where
  toFun := fun x : M => (φ : M → ℝ) x * v.toFun x
  smooth := φ.contMDiff.mul v.smooth

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
@[simp] lemma smoothMulH1Fun_toFun
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    (smoothMulH1Fun (I := I) (M := M) g φ v).toFun =
      fun x : M => (φ : M → ℝ) x * v.toFun x := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
lemma gradFun_smoothMulH1Fun
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (x : M) :
    gradFun (I := I) g (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x =
      (φ : M → ℝ) x • gradFun (I := I) g v.toFun x +
        v.toFun x • gradFun (I := I) g (φ : M → ℝ) x := by
  change gradFun (I := I) g (fun y : M => (φ : M → ℝ) y * v.toFun y) x =
    (φ : M → ℝ) x • gradFun (I := I) g v.toFun x +
      v.toFun x • gradFun (I := I) g (φ : M → ℝ) x
  exact gradientFun_mul (I := I) g
    (φ.contMDiff.mdifferentiableAt (by simp))
    (v.smooth.mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private lemma sq_smoothMulH1Fun_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    {C₀ : ℝ} (hφ : ∀ x : M, ((φ : M → ℝ) x) ^ 2 ≤ C₀) (x : M) :
    ((φ : M → ℝ) x * v.toFun x) ^ 2 ≤ C₀ * v.toFun x ^ 2 := by
  have h_eq : ((φ : M → ℝ) x * v.toFun x) ^ 2 =
      ((φ : M → ℝ) x) ^ 2 * v.toFun x ^ 2 := by ring
  rw [h_eq]
  exact mul_le_mul_of_nonneg_right (hφ x) (sq_nonneg _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private lemma inner_grad_smoothMulH1Fun_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (x : M) :
    g.inner x (gradFun (I := I) g
        (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x)
      (gradFun (I := I) g
        (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x) ≤
    2 * (((φ : M → ℝ) x) ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)) +
      2 * ((v.toFun x) ^ 2 *
        g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (φ : M → ℝ) x)) := by
  rw [gradFun_smoothMulH1Fun]
  set A : TangentSpace I x := (φ : M → ℝ) x • gradFun (I := I) g v.toFun x
  set B : TangentSpace I x := v.toFun x • gradFun (I := I) g (φ : M → ℝ) x
  have h_expand :
      g.inner x (A + B) (A + B) =
        g.inner x A A + 2 * g.inner x A B + g.inner x B B := by
    have h1 : g.inner x (A + B) (A + B) =
        g.inner x A (A + B) + g.inner x B (A + B) := by
      rw [(g.inner x).map_add]; rfl
    rw [h1]
    have h_A_split : g.inner x A (A + B) = g.inner x A A + g.inner x A B :=
      (g.inner x A).map_add A B
    have h_B_split : g.inner x B (A + B) = g.inner x B A + g.inner x B B :=
      (g.inner x B).map_add A B
    have h_BA_eq_AB : g.inner x B A = g.inner x A B := g.symm x B A
    rw [h_A_split, h_B_split, h_BA_eq_AB]
    ring
  rw [h_expand]
  have h_CS_bound : 2 * g.inner x A B ≤ g.inner x A A + g.inner x B B := by
    have h_abs_CS : |g.inner x A B| ≤
        Real.sqrt (g.inner x A A) * Real.sqrt (g.inner x B B) :=
      abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g x A B
    have h_AA_nn : 0 ≤ g.inner x A A :=
      SmoothRiemannianMetric_inner_self_nonneg g x A
    have h_BB_nn : 0 ≤ g.inner x B B :=
      SmoothRiemannianMetric_inner_self_nonneg g x B
    have h_AM : 2 * (Real.sqrt (g.inner x A A) * Real.sqrt (g.inner x B B)) ≤
        (Real.sqrt (g.inner x A A)) ^ 2 + (Real.sqrt (g.inner x B B)) ^ 2 := by
      have : 0 ≤ (Real.sqrt (g.inner x A A) - Real.sqrt (g.inner x B B)) ^ 2 :=
        sq_nonneg _
      nlinarith
    have h_sqrt_sq_A : (Real.sqrt (g.inner x A A)) ^ 2 = g.inner x A A :=
      Real.sq_sqrt h_AA_nn
    have h_sqrt_sq_B : (Real.sqrt (g.inner x B B)) ^ 2 = g.inner x B B :=
      Real.sq_sqrt h_BB_nn
    rw [h_sqrt_sq_A, h_sqrt_sq_B] at h_AM
    have h_2abs_le : 2 * |g.inner x A B| ≤
        2 * (Real.sqrt (g.inner x A A) * Real.sqrt (g.inner x B B)) := by
      have h_abs_nn : 0 ≤ |g.inner x A B| := abs_nonneg _
      linarith
    have h_le_abs : g.inner x A B ≤ |g.inner x A B| := le_abs_self _
    linarith
  have h_AA : g.inner x A A =
      ((φ : M → ℝ) x) ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x) := by
    change g.inner x ((φ : M → ℝ) x • gradFun (I := I) g v.toFun x)
        ((φ : M → ℝ) x • gradFun (I := I) g v.toFun x) =
      ((φ : M → ℝ) x) ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)
    rw [(g.inner x).map_smul, smul_apply,
      (g.inner x _).map_smul]
    change (φ : M → ℝ) x • (φ : M → ℝ) x •
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x) =
      ((φ : M → ℝ) x) ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)
    rw [smul_eq_mul, smul_eq_mul]
    ring
  have h_BB : g.inner x B B =
      (v.toFun x) ^ 2 *
        g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (φ : M → ℝ) x) := by
    change g.inner x (v.toFun x • gradFun (I := I) g (φ : M → ℝ) x)
        (v.toFun x • gradFun (I := I) g (φ : M → ℝ) x) =
      (v.toFun x) ^ 2 *
        g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (φ : M → ℝ) x)
    rw [(g.inner x).map_smul, smul_apply,
      (g.inner x _).map_smul]
    change v.toFun x • v.toFun x •
        g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (φ : M → ℝ) x) =
      (v.toFun x) ^ 2 *
        g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (φ : M → ℝ) x)
    rw [smul_eq_mul, smul_eq_mul]
    ring
  rw [h_AA, h_BB] at h_CS_bound ⊢
  linarith [h_CS_bound]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma integral_sq_smoothMulH1Fun_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    {C₀ : ℝ} (hφ : ∀ x : M, ((φ : M → ℝ) x) ^ 2 ≤ C₀) :
    (∫ x, ((φ : M → ℝ) x * v.toFun x) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
      C₀ * (∫ x, v.toFun x ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have h_phi_cont : Continuous (φ : M → ℝ) := φ.contMDiff.continuous
  have h_v_cont : Continuous v.toFun := v.smooth.continuous
  have h_LHS_cont : Continuous (fun x : M => ((φ : M → ℝ) x * v.toFun x) ^ 2) :=
    (h_phi_cont.mul h_v_cont).pow 2
  have h_RHS_cont : Continuous (fun x : M => v.toFun x ^ 2) := h_v_cont.pow 2
  have h_LHS_int : Integrable (fun x : M => ((φ : M → ℝ) x * v.toFun x) ^ 2)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    h_LHS_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_RHS_int : Integrable (fun x : M => v.toFun x ^ 2)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    h_RHS_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_RHS_cmul_int : Integrable (fun x : M => C₀ * v.toFun x ^ 2)
      (riemannianVolumeMeasure (I := I) (M := M) g) := h_RHS_int.const_mul _
  have h_pt : ∀ x : M, ((φ : M → ℝ) x * v.toFun x) ^ 2 ≤ C₀ * v.toFun x ^ 2 :=
    sq_smoothMulH1Fun_le (I := I) (M := M) g φ v hφ
  have h_int_le := integral_mono_ae h_LHS_int h_RHS_cmul_int
    (Filter.Eventually.of_forall h_pt)
  rw [integral_const_mul] at h_int_le
  exact h_int_le

omit [NeZero (Module.finrank ℝ E)] in
private lemma integral_inner_grad_smoothMulH1Fun_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    {C₀ C₁ : ℝ} (hφ : ∀ x : M, ((φ : M → ℝ) x) ^ 2 ≤ C₀)
    (hgrad : ∀ x : M, g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
      (gradFun (I := I) g (φ : M → ℝ) x) ≤ C₁) :
    (∫ x, g.inner x (gradFun (I := I) g
          (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x)
        (gradFun (I := I) g
          (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
      2 * C₀ *
        (∫ x, g.inner x (gradFun (I := I) g v.toFun x)
              (gradFun (I := I) g v.toFun x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
      2 * C₁ *
        (∫ x, v.toFun x ^ 2
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have h_phi_cont : Continuous (φ : M → ℝ) := φ.contMDiff.continuous
  have h_v_cont : Continuous v.toFun := v.smooth.continuous
  have h_inner_eq_v : ∀ x : M,
      g.inner x ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
      g.inner x (gradFun (I := I) g v.toFun x)
        (gradFun (I := I) g v.toFun x) := by
    intro x; rfl
  have h_inner_cont_v : Continuous (fun x : M => g.inner x
      (gradFun (I := I) g v.toFun x)
      (gradFun (I := I) g v.toFun x)) :=
    (TangentBundle.continuous_g_inner_of_smooth_sections (I := I) (M := M) g
      (gradG (I := I) g ⟨v.toFun, v.smooth⟩)
      (gradG (I := I) g ⟨v.toFun, v.smooth⟩)).congr h_inner_eq_v
  have h_inner_eq_phi : ∀ x : M,
      g.inner x ((gradG (I := I) g φ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g φ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
      g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
        (gradFun (I := I) g (φ : M → ℝ) x) := by
    intro x; rfl
  have h_inner_cont_phi : Continuous (fun x : M => g.inner x
      (gradFun (I := I) g (φ : M → ℝ) x)
      (gradFun (I := I) g (φ : M → ℝ) x)) :=
    (TangentBundle.continuous_g_inner_of_smooth_sections (I := I) (M := M) g
      (gradG (I := I) g φ)
        (gradG (I := I) g φ)).congr h_inner_eq_phi
  have h_inner_eq_phiv : ∀ x : M,
      g.inner x ((gradG (I := I) g ⟨(smoothMulH1Fun (I := I) (M := M) g φ v).toFun,
        (smoothMulH1Fun (I := I) (M := M) g φ v).smooth⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g ⟨(smoothMulH1Fun (I := I) (M := M) g φ v).toFun,
          (smoothMulH1Fun (I := I) (M := M) g φ v).smooth⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
      g.inner x (gradFun (I := I) g
          (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x)
        (gradFun (I := I) g
          (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x) := by
    intro x; rfl
  have h_LHS_cont : Continuous (fun x : M =>
      g.inner x (gradFun (I := I) g
          (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x)
        (gradFun (I := I) g
          (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x)) :=
    (TangentBundle.continuous_g_inner_of_smooth_sections (I := I) (M := M) g
      (gradG (I := I) g ⟨(smoothMulH1Fun (I := I) (M := M) g φ v).toFun,
        (smoothMulH1Fun (I := I) (M := M) g φ v).smooth⟩)
        (gradG (I := I) g ⟨(smoothMulH1Fun (I := I) (M := M) g φ v).toFun,
          (smoothMulH1Fun (I := I) (M := M) g φ v).smooth⟩)).congr h_inner_eq_phiv
  have h_grad_phi2_v_v_cont : Continuous (fun x : M =>
      ((φ : M → ℝ) x) ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)) :=
    (h_phi_cont.pow 2).mul h_inner_cont_v
  have h_grad_v2_phi_phi_cont : Continuous (fun x : M =>
      (v.toFun x) ^ 2 *
        g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (φ : M → ℝ) x)) :=
    (h_v_cont.pow 2).mul h_inner_cont_phi
  have h_LHS_int : Integrable _
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    h_LHS_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_RHS1_int : Integrable (fun x : M =>
      ((φ : M → ℝ) x) ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    h_grad_phi2_v_v_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_RHS2_int : Integrable (fun x : M =>
      (v.toFun x) ^ 2 *
        g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (φ : M → ℝ) x))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    h_grad_v2_phi_phi_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_RHS_int : Integrable (fun x : M =>
      2 * (((φ : M → ℝ) x) ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)) +
      2 * ((v.toFun x) ^ 2 *
        g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (φ : M → ℝ) x)))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    (h_RHS1_int.const_mul 2).add (h_RHS2_int.const_mul 2)
  have h_pt : ∀ x : M, g.inner x (gradFun (I := I) g
          (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x)
        (gradFun (I := I) g
          (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x) ≤
      2 * (((φ : M → ℝ) x) ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)) +
      2 * ((v.toFun x) ^ 2 *
        g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (φ : M → ℝ) x)) :=
    inner_grad_smoothMulH1Fun_le (I := I) (M := M) g φ v
  have h_int_le := integral_mono_ae h_LHS_int h_RHS_int
    (Filter.Eventually.of_forall h_pt)
  have h_int_eq : (∫ x, 2 * (((φ : M → ℝ) x) ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)) +
      2 * ((v.toFun x) ^ 2 *
        g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (φ : M → ℝ) x))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
    2 * (∫ x, (((φ : M → ℝ) x) ^ 2 *
          g.inner x (gradFun (I := I) g v.toFun x)
            (gradFun (I := I) g v.toFun x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
    2 * (∫ x, ((v.toFun x) ^ 2 *
          g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
            (gradFun (I := I) g (φ : M → ℝ) x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
    rw [integral_add (h_RHS1_int.const_mul 2) (h_RHS2_int.const_mul 2),
      integral_const_mul, integral_const_mul]
  rw [h_int_eq] at h_int_le
  have h_int1_le : (∫ x, (((φ : M → ℝ) x) ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
      C₀ * (∫ x, g.inner x (gradFun (I := I) g v.toFun x)
              (gradFun (I := I) g v.toFun x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
    have h_pt1 : ∀ x : M, ((φ : M → ℝ) x) ^ 2 *
        g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x) ≤
        C₀ * g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x) := by
      intro x
      exact mul_le_mul_of_nonneg_right (hφ x)
        (SmoothRiemannianMetric_inner_self_nonneg g x _)
    have h_inner_v_int : Integrable (fun x : M => g.inner x
        (gradFun (I := I) g v.toFun x) (gradFun (I := I) g v.toFun x))
        (riemannianVolumeMeasure (I := I) (M := M) g) :=
      h_inner_cont_v.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h_cmul_int := h_inner_v_int.const_mul C₀
    have := integral_mono_ae h_RHS1_int h_cmul_int (Filter.Eventually.of_forall h_pt1)
    rw [integral_const_mul] at this
    exact this
  have h_int2_le : (∫ x, ((v.toFun x) ^ 2 *
        g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (φ : M → ℝ) x))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
      C₁ * (∫ x, v.toFun x ^ 2
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
    have h_pt2 : ∀ x : M, (v.toFun x) ^ 2 *
        g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (φ : M → ℝ) x) ≤
        C₁ * v.toFun x ^ 2 := by
      intro x
      have h_v_sq_nn : (0 : ℝ) ≤ v.toFun x ^ 2 := sq_nonneg _
      have h_inner_le := hgrad x
      calc (v.toFun x) ^ 2 * g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
              (gradFun (I := I) g (φ : M → ℝ) x) ≤
          (v.toFun x) ^ 2 * C₁ :=
            mul_le_mul_of_nonneg_left h_inner_le h_v_sq_nn
        _ = C₁ * v.toFun x ^ 2 := by ring
    have h_v_sq_int : Integrable (fun x : M => v.toFun x ^ 2)
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
      have h_v_sq_cont : Continuous (fun x : M => v.toFun x ^ 2) := h_v_cont.pow 2
      exact h_v_sq_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h_cmul_int := h_v_sq_int.const_mul C₁
    have := integral_mono_ae h_RHS2_int h_cmul_int (Filter.Eventually.of_forall h_pt2)
    rw [integral_const_mul] at this
    exact this
  linarith

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_smoothMulH1Fun_sq_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hφ : ∀ x : M, ((φ : M → ℝ) x) ^ 2 ≤ C₀)
    (hgrad : ∀ x : M, g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
      (gradFun (I := I) g (φ : M → ℝ) x) ≤ C₁)
    (v : SmoothScalar g) :
    ‖smoothMulH1Fun (I := I) (M := M) g φ v‖ ^ 2 ≤
      2 * (C₀ + C₁) * ‖v‖ ^ 2 := by
  rw [SmoothScalar.norm_sq_eq_inner_self,
    SmoothScalar.norm_sq_eq_inner_self v]
  rw [smoothScalarH1Inner_def, smoothScalarH1Inner_def]
  have h_grad_v_eq :
      (∫ x, g.inner x
          ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g ⟨v.toFun, v.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
        ∫ x, g.inner x (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g v.toFun x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    rfl
  have h_grad_f_eq :
      (∫ x, g.inner x
          ((gradG (I := I) g ⟨(smoothMulH1Fun (I := I) (M := M) g φ v).toFun,
            (smoothMulH1Fun (I := I) (M := M) g φ v).smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g ⟨(smoothMulH1Fun (I := I) (M := M) g φ v).toFun,
            (smoothMulH1Fun (I := I) (M := M) g φ v).smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
        ∫ x, g.inner x
          (gradFun (I := I) g (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x)
          (gradFun (I := I) g (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    rfl
  rw [h_grad_v_eq, h_grad_f_eq]
  have h_lhs_sq :
      (∫ x, (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x *
          (smoothMulH1Fun (I := I) (M := M) g φ v).toFun x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
        ∫ x, ((φ : M → ℝ) x * v.toFun x) ^ 2
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    rw [smoothMulH1Fun_toFun]
    ring
  have h_rhs_sq :
      (∫ x, v.toFun x * v.toFun x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
        ∫ x, v.toFun x ^ 2
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    ring
  rw [h_lhs_sq, h_rhs_sq]
  set A : ℝ := ∫ x, v.toFun x ^ 2
    ∂(riemannianVolumeMeasure (I := I) (M := M) g) with hA
  set B : ℝ := ∫ x, g.inner x (gradFun (I := I) g v.toFun x)
        (gradFun (I := I) g v.toFun x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) with hB
  have h_l2 := integral_sq_smoothMulH1Fun_le (I := I) (M := M) g φ v hφ
  have h_grad := integral_inner_grad_smoothMulH1Fun_le
    (I := I) (M := M) g φ v hφ hgrad
  rw [← hA] at h_l2
  rw [← hA, ← hB] at h_grad
  have hA_nn : 0 ≤ A := by
    rw [hA]
    exact integral_nonneg fun x => sq_nonneg _
  have hB_nn : 0 ≤ B := by
    rw [hB]
    exact integral_nonneg fun x => SmoothRiemannianMetric_inner_self_nonneg g x _
  nlinarith [h_l2, h_grad, hA_nn, hB_nn, hC₀, hC₁]

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_smoothMulH1Fun_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hφ : ∀ x : M, ((φ : M → ℝ) x) ^ 2 ≤ C₀)
    (hgrad : ∀ x : M, g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
      (gradFun (I := I) g (φ : M → ℝ) x) ≤ C₁)
    (v : SmoothScalar g) :
    ‖smoothMulH1Fun (I := I) (M := M) g φ v‖ ≤
      Real.sqrt (2 * (C₀ + C₁)) * ‖v‖ := by
  have h_sq := norm_smoothMulH1Fun_sq_le
    (I := I) (M := M) g φ hC₀ hC₁ hφ hgrad v
  have h_rhs_nn : 0 ≤ Real.sqrt (2 * (C₀ + C₁)) * ‖v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have h_sq_le : ‖smoothMulH1Fun (I := I) (M := M) g φ v‖ ^ 2 ≤
      (Real.sqrt (2 * (C₀ + C₁)) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact h_sq
  exact abs_le_of_sq_le_sq' h_sq_le h_rhs_nn |>.2

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma smoothMulH1Fun_add
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v w : SmoothScalar g) :
    smoothMulH1Fun (I := I) (M := M) g φ (v + w) =
      smoothMulH1Fun (I := I) (M := M) g φ v +
        smoothMulH1Fun (I := I) (M := M) g φ w := by
  apply SmoothScalar.ext
  funext x
  rw [smoothMulH1Fun_toFun, SmoothScalar.toFun_add_apply]
  change (φ : M → ℝ) x * (v.toFun x + w.toFun x) =
    ((smoothMulH1Fun (I := I) (M := M) g φ v +
      smoothMulH1Fun (I := I) (M := M) g φ w).toFun) x
  rw [SmoothScalar.toFun_add_apply, smoothMulH1Fun_toFun, smoothMulH1Fun_toFun]
  ring

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma smoothMulH1Fun_smul
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (c : ℝ) (v : SmoothScalar g) :
    smoothMulH1Fun (I := I) (M := M) g φ (c • v) =
      c • smoothMulH1Fun (I := I) (M := M) g φ v := by
  apply SmoothScalar.ext
  funext x
  rw [smoothMulH1Fun_toFun, SmoothScalar.toFun_smul_apply]
  change (φ : M → ℝ) x * (c * v.toFun x) =
    (c • smoothMulH1Fun (I := I) (M := M) g φ v).toFun x
  rw [SmoothScalar.toFun_smul_apply, smoothMulH1Fun_toFun]
  ring

private noncomputable def smoothMulH1Lin
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    SmoothScalar g →ₗ[ℝ] SmoothScalar g where
  toFun := smoothMulH1Fun (I := I) (M := M) g φ
  map_add' := smoothMulH1Fun_add (I := I) (M := M) g φ
  map_smul' := smoothMulH1Fun_smul (I := I) (M := M) g φ

private noncomputable def smoothMulH1LinH1
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    SmoothScalar g →ₗ[ℝ] H1Compl g where
  toFun := fun v => smoothToH1Compl (I := I) (M := M) g
    (smoothMulH1Fun (I := I) (M := M) g φ v)
  map_add' := by
    intro v w
    rw [smoothMulH1Fun_add, map_add]
  map_smul' := by
    intro c v
    rw [smoothMulH1Fun_smul, map_smul]
    rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma denseRange_smoothToH1Compl (g : SmoothRiemannianMetric I M) :
    DenseRange (smoothToH1Compl (I := I) (M := M) g) := by
  rw [show (smoothToH1Compl (I := I) (M := M) g :
      SmoothScalar g → H1Compl g) =
      ((↑) : SmoothScalar g → UniformSpace.Completion (SmoothScalar g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.denseRange_coe

omit [NeZero (Module.finrank ℝ E)] in
private lemma isUniformInducing_smoothToH1Compl (g : SmoothRiemannianMetric I M) :
    IsUniformInducing (smoothToH1Compl (I := I) (M := M) g) := by
  rw [show (smoothToH1Compl (I := I) (M := M) g :
      SmoothScalar g → H1Compl g) =
      ((↑) : SmoothScalar g → UniformSpace.Completion (SmoothScalar g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.isUniformInducing_coe (SmoothScalar g)

private noncomputable def smoothMulH1OnSmoothOfBound
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (C : ℝ)
    (hbound : ∀ v : SmoothScalar g,
      ‖smoothMulH1Fun (I := I) (M := M) g φ v‖ ≤ C * ‖v‖) :
    SmoothScalar g →L[ℝ] H1Compl g :=
  (smoothMulH1LinH1 (I := I) (M := M) g φ).mkContinuous C
    (fun v => by
      change ‖smoothToH1Compl (I := I) (M := M) g
        (smoothMulH1Fun (I := I) (M := M) g φ v)‖ ≤ C * ‖v‖
      rw [smoothToH1Compl_apply, UniformSpace.Completion.norm_coe]
      exact hbound v)

private noncomputable def smoothMulH1OfBound
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (C : ℝ)
    (hbound : ∀ v : SmoothScalar g,
      ‖smoothMulH1Fun (I := I) (M := M) g φ v‖ ≤ C * ‖v‖) :
    H1Compl g →L[ℝ] H1Compl g :=
  ContinuousLinearMap.extend
    (smoothMulH1OnSmoothOfBound (I := I) (M := M) g φ C hbound)
    (smoothToH1Compl (I := I) (M := M) g)

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothMulH1OfBound_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (C : ℝ)
    (hbound : ∀ v : SmoothScalar g,
      ‖smoothMulH1Fun (I := I) (M := M) g φ v‖ ≤ C * ‖v‖)
    (v : SmoothScalar g) :
    smoothMulH1OfBound (I := I) (M := M) g φ C hbound
        (smoothToH1Compl (I := I) (M := M) g v) =
      smoothToH1Compl (I := I) (M := M) g
        (smoothMulH1Fun (I := I) (M := M) g φ v) := by
  unfold smoothMulH1OfBound
  rw [ContinuousLinearMap.extend_eq _ (denseRange_smoothToH1Compl (I := I) (M := M) g)
    (isUniformInducing_smoothToH1Compl (I := I) (M := M) g) v]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma H1ComplToLp_smoothMulH1OfBound
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (C : ℝ)
    (hbound : ∀ v : SmoothScalar g,
      ‖smoothMulH1Fun (I := I) (M := M) g φ v‖ ≤ C * ‖v‖) :
    (H1ComplToLp (I := I) (M := M) g).comp
        (smoothMulH1OfBound (I := I) (M := M) g φ C hbound) =
      (smoothMulLp (I := I) (M := M) g φ).comp
        (H1ComplToLp (I := I) (M := M) g) := by
  apply ContinuousLinearMap.ext
  intro u
  refine (denseRange_smoothToH1Compl (I := I) (M := M) g).induction_on
    (p := fun u => H1ComplToLp (I := I) (M := M) g
      (smoothMulH1OfBound (I := I) (M := M) g φ C hbound u) =
      smoothMulLp (I := I) (M := M) g φ
        (H1ComplToLp (I := I) (M := M) g u)) u ?_ ?_
  · exact isClosed_eq
      (((H1ComplToLp (I := I) (M := M) g).comp
        (smoothMulH1OfBound (I := I) (M := M) g φ C hbound)).continuous)
      (((smoothMulLp (I := I) (M := M) g φ).comp
        (H1ComplToLp (I := I) (M := M) g)).continuous)
  · intro v
    rw [smoothMulH1OfBound_smoothToH1Compl, H1ComplToLp_smoothToH1Compl,
      H1ComplToLp_smoothToH1Compl]
    apply MeasureTheory.Lp.ext
    have h_lhs : (smoothToLp (I := I) (M := M) g
          (smoothMulH1Fun (I := I) (M := M) g φ v) :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g]
        fun x : M => (φ : M → ℝ) x * v.toFun x := by
      have h := MemLp.coeFn_toLp
        (smoothMulH1Fun (I := I) (M := M) g φ v).memLp_two
      refine h.trans ?_
      exact Filter.Eventually.of_forall fun x => by rw [smoothMulH1Fun_toFun]
    have h_rhs : (smoothMulLp (I := I) (M := M) g φ
          (smoothToLp (I := I) (M := M) g v) :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g]
        fun x : M => (φ : M → ℝ) x * v.toFun x := by
      rw [smoothToLp_apply]
      filter_upwards [smoothMulLp_apply_coeFn (I := I) (M := M) g φ
          (v.memLp_two.toLp v.toFun),
        MemLp.coeFn_toLp v.memLp_two] with x hx hx'
      rw [hx, hx']
    exact h_lhs.trans h_rhs.symm

omit [NeZero (Module.finrank ℝ E)] in
private lemma norm_smoothMulH1Fun_le_sqrt
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hφ : ∀ x : M, ((φ : M → ℝ) x) ^ 2 ≤ C₀)
    (hgrad : ∀ x : M, g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
      (gradFun (I := I) g (φ : M → ℝ) x) ≤ C₁) :
    ∀ v : SmoothScalar g,
      ‖smoothMulH1Fun (I := I) (M := M) g φ v‖ ≤
        Real.sqrt (2 * (C₀ + C₁)) * ‖v‖ :=
  fun v => norm_smoothMulH1Fun_le (I := I) (M := M) g φ hC₀ hC₁ hφ hgrad v

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_norm_smoothMulH1_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hφ : ∀ x : M, ((φ : M → ℝ) x) ^ 2 ≤ C₀)
    (hgrad : ∀ x : M, g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
      (gradFun (I := I) g (φ : M → ℝ) x) ≤ C₁) :
    ∃ T : H1Compl g →L[ℝ] H1Compl g,
      (∀ u : H1Compl g,
        H1ComplToLp (I := I) (M := M) g (T u) =
          smoothMulLp (I := I) (M := M) g φ
            (H1ComplToLp (I := I) (M := M) g u)) ∧
      ‖T‖ ≤ Real.sqrt (2 * (C₀ + C₁)) := by
  let C : ℝ := Real.sqrt (2 * (C₀ + C₁))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hbound : ∀ v : SmoothScalar g,
      ‖smoothMulH1Fun (I := I) (M := M) g φ v‖ ≤ C * ‖v‖ :=
    norm_smoothMulH1Fun_le_sqrt (I := I) (M := M) g φ hC₀ hC₁ hφ hgrad
  let T : H1Compl g →L[ℝ] H1Compl g :=
    smoothMulH1OfBound (I := I) (M := M) g φ C hbound
  have hT_smooth : ∀ v : SmoothScalar g,
      T (smoothToH1Compl (I := I) (M := M) g v) =
        smoothToH1Compl (I := I) (M := M) g
          (smoothMulH1Fun (I := I) (M := M) g φ v) := by
    intro v
    exact smoothMulH1OfBound_smoothToH1Compl
      (I := I) (M := M) g φ C hbound v
  have hT_norm : ‖T‖ ≤ C := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC ?_
    intro u
    refine (denseRange_smoothToH1Compl (I := I) (M := M) g).induction_on
      (p := fun u => ‖T u‖ ≤ C * ‖u‖) u ?_ ?_
    · exact isClosed_le (by continuity) (by continuity)
    · intro v
      rw [hT_smooth v, smoothToH1Compl_apply, UniformSpace.Completion.norm_coe,
        smoothToH1Compl_apply, UniformSpace.Completion.norm_coe]
      exact hbound v
  refine ⟨T, ?_, by simpa only [C] using hT_norm⟩
  intro u
  have h := congrArg (fun f : H1Compl g →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) => f u)
    (H1ComplToLp_smoothMulH1OfBound (I := I) (M := M) g φ C hbound)
  exact h
end H1
end Sobolev
end Analysis
end DifferentialGeometry

end
