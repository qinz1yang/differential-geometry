import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.FibreBounds
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Uniform.OperatorNorm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ConnectionDifference.RicciPalatini
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.CovariantDerivativeQuadraticBounds
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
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

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
private lemma gNorm_self_triangle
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
private lemma gNorm_self_sub_triangle
    (g : SmoothRiemannianMetric I M) (x : M) (a b : TangentSpace I x) :
    Real.sqrt (g.inner x (a - b) (a - b)) ≤
      Real.sqrt (g.inner x a a) + Real.sqrt (g.inner x b b) := by
  have h := gNorm_self_triangle (I := I) (M := M) g x a (-b)
  have hnb : g.inner x (-b) (-b) = g.inner x b b := by
    rw [map_neg (g.inner x), neg_apply, map_neg, neg_neg]
  rw [hnb] at h
  rw [show a - b = a + (-b) from by abel]
  exact h

private lemma riemann_difference_composition_scalar_bound
    (C N B a b c s q : ℝ) (hC : 0 ≤ C) (hN : 0 ≤ N) (hNB : N ≤ B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : s ≤ C * N * c * b) (hq : q ≤ C * N * s * a) :
    q ≤ (C ^ 2 * B ^ 2) * a * b * c := by
  have hCN : 0 ≤ C * N := mul_nonneg hC hN
  have hN2 : N ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hN hNB 2
  have hfac : C ^ 2 * N ^ 2 ≤ C ^ 2 * B ^ 2 :=
    mul_le_mul_of_nonneg_left hN2 (sq_nonneg C)
  have habc : 0 ≤ a * b * c := mul_nonneg (mul_nonneg ha hb) hc
  calc q ≤ C * N * s * a := hq
    _ ≤ C * N * (C * N * c * b) * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hCN) ha
    _ = (C ^ 2 * N ^ 2) * (a * b * c) := by ring
    _ ≤ (C ^ 2 * B ^ 2) * (a * b * c) :=
      mul_le_mul_of_nonneg_right hfac habc
    _ = (C ^ 2 * B ^ 2) * a * b * c := by ring

private lemma riemann_difference_four_scalar_bound
    (C D a b c r a1 a2 q1 q2 : ℝ)
    (hA1 : a1 ≤ C * a * b * c) (hA2 : a2 ≤ C * b * a * c)
    (hQ1 : q1 ≤ D * a * b * c) (hQ2 : q2 ≤ D * a * b * c)
    (hr : r ≤ (a1 + a2) + (q1 + q2)) :
    r ≤ (2 * C + 2 * D) * a * b * c := by
  calc r ≤ (a1 + a2) + (q1 + q2) := hr
    _ ≤ (C * a * b * c + C * b * a * c) +
        (D * a * b * c + D * a * b * c) :=
      add_le_add (add_le_add hA1 hA2) (add_le_add hQ1 hQ2)
    _ = (2 * C + 2 * D) * a * b * c := by ring

private lemma riemann_difference_square_scalar_bound
    (r vv ww uu C : ℝ) (hr : 0 ≤ r) (hv : 0 ≤ vv) (hw : 0 ≤ ww) (hu : 0 ≤ uu)
    (hC : 0 ≤ C)
    (hbd : Real.sqrt r ≤ C * Real.sqrt vv * Real.sqrt ww * Real.sqrt uu) :
    r ≤ C ^ 2 * vv * ww * uu := by
  have hnonneg : 0 ≤ C * Real.sqrt vv * Real.sqrt ww * Real.sqrt uu :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hmul := mul_le_mul hbd hbd (Real.sqrt_nonneg _) hnonneg
  rw [Real.mul_self_sqrt hr] at hmul
  calc r ≤ (C * Real.sqrt vv * Real.sqrt ww * Real.sqrt uu) ^ 2 := by rw [sq]; exact hmul
    _ = C ^ 2 * (Real.sqrt vv) ^ 2 * (Real.sqrt ww) ^ 2 * (Real.sqrt uu) ^ 2 := by ring
    _ = C ^ 2 * vv * ww * uu := by
      rw [Real.sq_sqrt hv, Real.sq_sqrt hw, Real.sq_sqrt hu]

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [SigmaCompactSpace M] in
theorem exists_riemannOp_LeviCivita_difference_gQuadratic_le_of_jetEnvelope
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
            g₀.inner x
                (riemannOp (cov := LeviCivita (I := I) g₁) x v w u -
                  riemannOp (cov := LeviCivita (I := I) g₀) x v w u)
                (riemannOp (cov := LeviCivita (I := I) g₁) x v w u -
                  riemannOp (cov := LeviCivita (I := I) g₀) x v w u) ≤
              C ^ 2 * g₀.inner x v v * g₀.inner x w w * g₀.inner x u u := by
  classical
  set m : ℝ := max δ₀ 0 with hm_def
  have hm0 : 0 ≤ m := le_max_right _ _
  have hm1 : m < 1 := max_lt hδ₀ (by norm_num)
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_covDerivConnectionDifference_gQuadratic_le_of_jetEnvelope (I := I) (M := M) g₀ hδ₀ B hB
  obtain ⟨C0, hC0_nn, hC0⟩ :=
    connectionDifference_gFibreNorm_le_iteratedCovGrad_of_lt_one (I := I) (M := M) g₀ hm1
  refine ⟨2 * CA + 2 * (C0 ^ 2 * B ^ 2), by positivity, ?_⟩
  intro g₁ P δ hδ_le hδ htie x henv v w u
  set X : Π b : M, TangentSpace I b := smoothExtensionTangent (I := I) x v with hX_def
  set Y : Π b : M, TangentSpace I b := smoothExtensionTangent (I := I) x w with hY_def
  set Z : Π b : M, TangentSpace I b := smoothExtensionTangent (I := I) x u with hZ_def
  have hX_sm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X) := smoothExtensionTangent_contMDiff x v
  have hY_sm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y) := smoothExtensionTangent_contMDiff x w
  have hZ_sm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z) := smoothExtensionTangent_contMDiff x u
  have hXx : X x = v := smoothExtensionTangent_eq x v
  have hYx : Y x = w := smoothExtensionTangent_eq x w
  have hZx : Z x = u := smoothExtensionTangent_eq x u
  set R1 : TangentSpace I x := riemannOp (cov := LeviCivita (I := I) g₁) x v w u with hR1_def
  set R0 : TangentSpace I x := riemannOp (cov := LeviCivita (I := I) g₀) x v w u with hR0_def
  have hR1_sec : R1 = riemannSec (LeviCivita (I := I) g₁) X Y Z x := by
    rw [hR1_def, ← hXx, ← hYx, ← hZx,
      riemannOp_apply_smooth (cov := LeviCivita (I := I) g₁) hX_sm hY_sm hZ_sm]
  have hR0_sec : R0 = riemannSec (LeviCivita (I := I) g₀) X Y Z x := by
    rw [hR0_def, ← hXx, ← hYx, ← hZx,
      riemannOp_apply_smooth (cov := LeviCivita (I := I) g₀) hX_sm hY_sm hZ_sm]
  have htor : (LeviCivita (I := I) g₀).torsion = 0 := LeviCivita_torsion_eq_zero (I := I) g₀
  have hdiff := riemannSec_difference (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁)
    hX_sm hY_sm hZ_sm htor x
  set A1 : TangentSpace I x :=
    covDerivConnectionDifference (I := I) g₀ g₁ X Y Z x with hA1_def
  set A2 : TangentSpace I x :=
    covDerivConnectionDifference (I := I) g₀ g₁ Y X Z x with hA2_def
  set S1 : TangentSpace I x :=
    diffSec (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁) Y Z x with hS1_def
  set S2 : TangentSpace I x :=
    diffSec (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁) X Z x with hS2_def
  set Q1 : TangentSpace I x :=
    CovariantDerivative.difference (LeviCivita (I := I) g₁) (LeviCivita (I := I) g₀) x S1 (X x)
    with hQ1_def
  set Q2 : TangentSpace I x :=
    CovariantDerivative.difference (LeviCivita (I := I) g₁) (LeviCivita (I := I) g₀) x S2 (Y x)
    with hQ2_def
  have hRsub : R1 - R0 = (A1 - A2) + (Q1 - Q2) := by
    rw [hR1_sec, hR0_sec, hdiff]
    rw [show covDerivDiff (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁) X Y Z x = A1 from rfl,
      show covDerivDiff (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁) Y X Z x = A2 from rfl]
    abel
  let instTens3 : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 3 I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  set Np : ℝ :=
    (letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + 1) I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + 1)
    ‖(iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x‖) with hNp_def
  have hNp_nn : 0 ≤ Np := by rw [hNp_def]; exact norm_nonneg _
  have hNp_le_B : Np ≤ B := by
    have hsum_terms : ∀ j ∈ Finset.range 3, (0 : ℝ) ≤
        (letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + j) I b) :=
          Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + j)
        ‖(iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x‖) := by
      intro j _
      let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + j) I b) :=
        Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + j)
      exact norm_nonneg ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)
    have h1mem : (1 : ℕ) ∈ Finset.range 3 := by decide
    exact le_trans (Finset.single_le_sum hsum_terms h1mem) henv
  have hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
    (max δ 0) := by
    intro y a b
    refine le_trans (hδ y a b) ?_
    have hle : δ ≤ max δ 0 := le_max_left _ _
    have hnn : 0 ≤ Real.sqrt (g₀.inner y a a) * Real.sqrt (g₀.inner y b b) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc δ * Real.sqrt (g₀.inner y a a) * Real.sqrt (g₀.inner y b b)
        = δ * (Real.sqrt (g₀.inner y a a) * Real.sqrt (g₀.inner y b b)) := by ring
      _ ≤ max δ 0 * (Real.sqrt (g₀.inner y a a) * Real.sqrt (g₀.inner y b b)) :=
          mul_le_mul_of_nonneg_right hle hnn
      _ = max δ 0 * Real.sqrt (g₀.inner y a a) * Real.sqrt (g₀.inner y b b) := by ring
  have hδ'_le : max δ 0 ≤ m := max_le hδ_le hm0
  have hδ'_nn : 0 ≤ max δ 0 := le_max_right _ _
  have hconn0 : ∀ a b : TangentSpace I x,
      Real.sqrt (g₀.inner x (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x a b)
          (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x a b)) ≤
        C0 * Np * Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) := by
    intro a b
    exact hC0 g₁ P htie hδ'_le hδ'_nn hδ' x a b
  have hg0vv_nn : 0 ≤ g₀.inner x v v := metric_inner_self_nonneg (I := I) (M := M) g₀ x v
  have hg0ww_nn : 0 ≤ g₀.inner x w w := metric_inner_self_nonneg (I := I) (M := M) g₀ x w
  have hg0uu_nn : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
  set Sv : ℝ := Real.sqrt (g₀.inner x v v) with hSv_def
  set Sw : ℝ := Real.sqrt (g₀.inner x w w) with hSw_def
  set Su : ℝ := Real.sqrt (g₀.inner x u u) with hSu_def
  have hSv_nn : 0 ≤ Sv := Real.sqrt_nonneg _
  have hSw_nn : 0 ≤ Sw := Real.sqrt_nonneg _
  have hSu_nn : 0 ≤ Su := Real.sqrt_nonneg _
  have hA1_bd : Real.sqrt (g₀.inner x A1 A1) ≤ CA * Sv * Sw * Su := by
    exact hCA g₁ P hδ_le hδ htie x henv v w u
  have hA2_bd : Real.sqrt (g₀.inner x A2 A2) ≤ CA * Sw * Sv * Su := by
    exact hCA g₁ P hδ_le hδ htie x henv w v u
  have hS1_eq : S1 = RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x u w := by
    rw [hS1_def]
    change CovariantDerivative.difference (LeviCivita (I := I) g₁) (LeviCivita (I := I) g₀) x
        (Z x) (Y x) = _
    rw [hZx, hYx, ← connectionDifference_eq_difference (I := I) g₀ g₁]
  have hS2_eq : S2 = RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x u v := by
    rw [hS2_def]
    change CovariantDerivative.difference (LeviCivita (I := I) g₁) (LeviCivita (I := I) g₀) x
        (Z x) (X x) = _
    rw [hZx, hXx, ← connectionDifference_eq_difference (I := I) g₀ g₁]
  have hQ1_eq : Q1 = RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x S1 v := by
    rw [hQ1_def, ← connectionDifference_eq_difference (I := I) g₀ g₁, hXx]
  have hQ2_eq : Q2 = RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x S2 w := by
    rw [hQ2_def, ← connectionDifference_eq_difference (I := I) g₀ g₁, hYx]
  have hQ1_bd : Real.sqrt (g₀.inner x Q1 Q1) ≤ (C0 ^ 2 * B ^ 2) * Sv * Sw * Su := by
    rw [hQ1_eq]
    have hS1_bd : Real.sqrt (g₀.inner x S1 S1) ≤ C0 * Np * Su * Sw := by
      rw [hS1_eq]
      exact hconn0 u w
    exact riemann_difference_composition_scalar_bound C0 Np B Sv Sw Su _ _
      hC0_nn hNp_nn hNp_le_B hSv_nn hSw_nn hSu_nn hS1_bd (hconn0 S1 v)
  have hQ2_bd : Real.sqrt (g₀.inner x Q2 Q2) ≤ (C0 ^ 2 * B ^ 2) * Sv * Sw * Su := by
    rw [hQ2_eq]
    have hS2_bd : Real.sqrt (g₀.inner x S2 S2) ≤ C0 * Np * Su * Sv := by
      rw [hS2_eq]
      exact hconn0 u v
    calc Real.sqrt (g₀.inner x (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x S2 w)
          (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x S2 w))
        ≤ (C0 ^ 2 * B ^ 2) * Sw * Sv * Su := by
          exact riemann_difference_composition_scalar_bound C0 Np B Sw Sv Su _ _
            hC0_nn hNp_nn hNp_le_B hSw_nn hSv_nn hSu_nn hS2_bd (hconn0 S2 w)
      _ = (C0 ^ 2 * B ^ 2) * Sv * Sw * Su := by ring
  set Kc : ℝ := 2 * CA + 2 * (C0 ^ 2 * B ^ 2) with hKc_def
  have hKc_nn : 0 ≤ Kc := by rw [hKc_def]; positivity
  have hRsub_bd : Real.sqrt (g₀.inner x (R1 - R0) (R1 - R0)) ≤ Kc * Sv * Sw * Su := by
    rw [hRsub]
    apply riemann_difference_four_scalar_bound CA (C0 ^ 2 * B ^ 2) Sv Sw Su
      _ _ _ _ _ hA1_bd hA2_bd hQ1_bd hQ2_bd
    exact le_trans (gNorm_self_triangle (I := I) (M := M) g₀ x (A1 - A2) (Q1 - Q2))
      (add_le_add (gNorm_self_sub_triangle (I := I) (M := M) g₀ x A1 A2)
        (gNorm_self_sub_triangle (I := I) (M := M) g₀ x Q1 Q2))
  exact riemann_difference_square_scalar_bound
    (g₀.inner x (R1 - R0) (R1 - R0)) (g₀.inner x v v) (g₀.inner x w w) (g₀.inner x u u)
    Kc (metric_inner_self_nonneg (I := I) (M := M) g₀ x (R1 - R0))
    hg0vv_nn hg0ww_nn hg0uu_nn hKc_nn hRsub_bd

end Curvature
end Geometry
end DifferentialGeometry

end
