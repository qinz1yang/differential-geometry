module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.OrderZero.ConnectionDifferenceBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.OrderZero.Identities
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS exists_tangent_orthonormalBasis_with_norm_sum)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
  (connectionDifferenceCovDerivBiContrFib deTurckLieConnectionDifferenceDerivativeBiContrFib_contMDiff deTurckLieCovariantDerivativeInsertionFib deTurckLieCovariantDerivativeInsertionFib_contMDiff
    deTurckLieFib deTurckLieCoeffField deTurckLieCoeffField_toSection
    deTurckConnectionDifferenceCovDeriv connectionDifference_pairing_mdiffAt connectionDifferenceCovDerivOp deTurckLieConnectionDifferenceDerivativeCovKernel_apply_extend
    deTurckLieConnectionDifferenceDerivativeBiContrFibFixedFrame_toModel)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

noncomputable def covDerivConnectionDifferenceSqrt
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (v w u : TangentSpace I x) : ℝ :=
  let A := covDerivConnectionDifference (I := I) g₀ g₁
    (smoothExtensionTangent (I := I) x v)
    (smoothExtensionTangent (I := I) x w)
    (smoothExtensionTangent (I := I) x u) x
  Real.sqrt (g₀.inner x A A)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem connectionDifferenceCovDerivOp_sqrt_le_of_bounds
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (Cq Cbg CaB Cc κ CK : ℝ)
    (hCq_nn : 0 ≤ Cq) (hCbg_nn : 0 ≤ Cbg) (hCaB_nn : 0 ≤ CaB)
    (hCc_nn : 0 ≤ Cc) (hκ_nn : 0 ≤ κ)
    (hCK_def : CK = (Cq + Cbg + 3 * (CaB * (CaB + Cc))) * (κ * κ))
    (hquad : ∀ v w u : TangentSpace I x,
      covDerivConnectionDifferenceSqrt (I := I) g₀ g₁ x v w u ≤
        Cq * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) *
          Real.sqrt (g₀.inner x u u))
    (hbg : ∀ v w u : TangentSpace I x,
      covDerivConnectionDifferenceSqrt (I := I) g₀ g_bg x v w u ≤
        Cbg * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) *
          Real.sqrt (g₀.inner x u u))
    (hconn_g1 : ∀ u v : TangentSpace I x,
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v)) ≤
      CaB * (Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v)))
    (hconn_gbg : ∀ u v : TangentSpace I x,
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x u v)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x u v)) ≤
      (CaB + Cc) * (Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v)))
    (hpinch : ∀ a' : Fin (Module.finrank ℝ E),
      Real.sqrt (g₀.inner x (smoothOrthoFrame (I := I) g₁ x a' x)
        (smoothOrthoFrame (I := I) g₁ x a' x)) ≤ κ)
    (v0 : TangentSpace I x) (hv0 : g₀.inner x v0 v0 = 1)
    (a' b' : Fin (Module.finrank ℝ E)) :
    Real.sqrt (g₀.inner x
      (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x v0 (smoothOrthoFrame (I := I) g₁ x a' x)
        (smoothOrthoFrame (I := I) g₁ x b' x))
      (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x v0 (smoothOrthoFrame (I := I) g₁ x a' x)
        (smoothOrthoFrame (I := I) g₁ x b' x))) ≤ CK := by
  set Ba : TangentSpace I x := smoothOrthoFrame (I := I) g₁ x a' x with hBa
  set Bb : TangentSpace I x := smoothOrthoFrame (I := I) g₁ x b' x with hBb
  have hBa_le : Real.sqrt (g₀.inner x Ba Ba) ≤ κ := hpinch a'
  have hBb_le : Real.sqrt (g₀.inner x Bb Bb) ≤ κ := hpinch b'
  have hBa_nn : 0 ≤ Real.sqrt (g₀.inner x Ba Ba) := Real.sqrt_nonneg _
  have hBb_nn : 0 ≤ Real.sqrt (g₀.inner x Bb Bb) := Real.sqrt_nonneg _
  have hv0_sqrt : Real.sqrt (g₀.inner x v0 v0) = 1 := by rw [hv0, Real.sqrt_one]
  rw [deTurckLieConnectionDifferenceDerivativeCovKernel_backgroundSplit (I := I) g₀ g₁ g_bg x v0 Ba Bb]
  set A1 : TangentSpace I x := covDerivConnectionDifference (I := I) g₀ g₁
    (smoothExtensionTangent (I := I) x v0)
    (smoothExtensionTangent (I := I) x Bb)
    (smoothExtensionTangent (I := I) x Ba) x with hA1
  set A2 : TangentSpace I x := covDerivConnectionDifference (I := I) g₀ g_bg
    (smoothExtensionTangent (I := I) x v0)
    (smoothExtensionTangent (I := I) x Bb)
    (smoothExtensionTangent (I := I) x Ba) x with hA2
  set Q1 : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x Ba Bb) v0 with hQ1
  set Q2 : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Ba v0) Bb with hQ2
  set Q3 : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x Ba
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Bb v0) with hQ3
  have t1 := sqrt_metric_inner_sub_le (I := I) (M := M) g₀ x (A1 - A2 + Q1 - Q2) Q3
  have t2 := sqrt_metric_inner_sub_le (I := I) (M := M) g₀ x (A1 - A2 + Q1) Q2
  have t3 := SmoothRiemannianMetric.gNorm_add_le (I := I) (M := M) g₀ x (A1 - A2) Q1
  have t4 := sqrt_metric_inner_sub_le (I := I) (M := M) g₀ x A1 A2
  have hA1_le : Real.sqrt (g₀.inner x A1 A1) ≤ Cq * (κ * κ) := by
    have h := hquad v0 Bb Ba
    rw [hv0_sqrt] at h
    refine le_trans h ?_
    calc Cq * 1 * Real.sqrt (g₀.inner x Bb Bb) * Real.sqrt (g₀.inner x Ba Ba)
        ≤ Cq * 1 * κ * κ := by
          have h1 : Cq * 1 * Real.sqrt (g₀.inner x Bb Bb) ≤ Cq * 1 * κ :=
            mul_le_mul_of_nonneg_left hBb_le (by linarith [hCq_nn])
          have h2 : Cq * 1 * Real.sqrt (g₀.inner x Bb Bb) * Real.sqrt (g₀.inner x Ba Ba) ≤
              Cq * 1 * κ * Real.sqrt (g₀.inner x Ba Ba) :=
            mul_le_mul_of_nonneg_right h1 hBa_nn
          refine le_trans h2 ?_
          exact mul_le_mul_of_nonneg_left hBa_le (by positivity)
      _ = Cq * (κ * κ) := by ring
  have hA2_le : Real.sqrt (g₀.inner x A2 A2) ≤ Cbg * (κ * κ) := by
    have h := hbg v0 Bb Ba
    rw [hv0_sqrt] at h
    refine le_trans h ?_
    calc Cbg * 1 * Real.sqrt (g₀.inner x Bb Bb) * Real.sqrt (g₀.inner x Ba Ba)
        ≤ Cbg * 1 * κ * κ := by
          have h1 : Cbg * 1 * Real.sqrt (g₀.inner x Bb Bb) ≤ Cbg * 1 * κ :=
            mul_le_mul_of_nonneg_left hBb_le (by linarith [hCbg_nn])
          have h2 : Cbg * 1 * Real.sqrt (g₀.inner x Bb Bb) * Real.sqrt (g₀.inner x Ba Ba) ≤
              Cbg * 1 * κ * Real.sqrt (g₀.inner x Ba Ba) :=
            mul_le_mul_of_nonneg_right h1 hBa_nn
          refine le_trans h2 ?_
          exact mul_le_mul_of_nonneg_left hBa_le (by positivity)
      _ = Cbg * (κ * κ) := by ring
  have hin_bg : Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x Ba Bb)
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x Ba Bb)) ≤ (CaB + Cc) * (κ * κ) := by
    refine le_trans (hconn_gbg Ba Bb) ?_
    have hmul : Real.sqrt (g₀.inner x Ba Ba) * Real.sqrt (g₀.inner x Bb Bb) ≤ κ * κ := by
      have h1 : Real.sqrt (g₀.inner x Ba Ba) * Real.sqrt (g₀.inner x Bb Bb) ≤
          κ * Real.sqrt (g₀.inner x Bb Bb) := mul_le_mul_of_nonneg_right hBa_le hBb_nn
      refine le_trans h1 ?_
      exact mul_le_mul_of_nonneg_left hBb_le hκ_nn
    exact mul_le_mul_of_nonneg_left hmul (add_nonneg hCaB_nn hCc_nn)
  have hQ1_le : Real.sqrt (g₀.inner x Q1 Q1) ≤ CaB * ((CaB + Cc) * (κ * κ)) := by
    have h := hconn_g1 (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x Ba Bb) v0
    rw [hv0_sqrt, mul_one] at h
    exact le_trans h (mul_le_mul_of_nonneg_left hin_bg hCaB_nn)
  have hin2 : Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Ba v0)
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Ba v0)) ≤ CaB * κ := by
    have h := hconn_g1 Ba v0
    rw [hv0_sqrt, mul_one] at h
    exact le_trans h (mul_le_mul_of_nonneg_left hBa_le hCaB_nn)
  have hQ2_le : Real.sqrt (g₀.inner x Q2 Q2) ≤ (CaB + Cc) * (CaB * (κ * κ)) := by
    have h := hconn_gbg (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Ba v0) Bb
    refine le_trans h ?_
    have hmul : Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Ba v0)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Ba v0)) * Real.sqrt (g₀.inner x Bb Bb) ≤
        (CaB * κ) * κ := by
      have h1 := mul_le_mul_of_nonneg_right hin2 hBb_nn
      exact le_trans h1 (mul_le_mul_of_nonneg_left hBb_le (by positivity))
    refine le_trans (mul_le_mul_of_nonneg_left hmul (add_nonneg hCaB_nn hCc_nn)) ?_
    apply le_of_eq
    ring
  have hin3 : Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Bb v0)
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Bb v0)) ≤ CaB * κ := by
    have h := hconn_g1 Bb v0
    rw [hv0_sqrt, mul_one] at h
    exact le_trans h (mul_le_mul_of_nonneg_left hBb_le hCaB_nn)
  have hQ3_le : Real.sqrt (g₀.inner x Q3 Q3) ≤ (CaB + Cc) * (CaB * (κ * κ)) := by
    have h := hconn_gbg Ba (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Bb v0)
    refine le_trans h ?_
    have hmul : Real.sqrt (g₀.inner x Ba Ba) *
        Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Bb v0)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Bb v0)) ≤ κ * (CaB * κ) := by
      have h1 : Real.sqrt (g₀.inner x Ba Ba) *
          Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Bb v0)
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Bb v0)) ≤
          κ * Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Bb v0)
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Bb v0)) :=
        mul_le_mul_of_nonneg_right hBa_le (Real.sqrt_nonneg _)
      exact le_trans h1 (mul_le_mul_of_nonneg_left hin3 hκ_nn)
    refine le_trans (mul_le_mul_of_nonneg_left hmul (add_nonneg hCaB_nn hCc_nn)) ?_
    apply le_of_eq
    ring
  have hchain : Real.sqrt (g₀.inner x (A1 - A2 + Q1 - Q2 - Q3) (A1 - A2 + Q1 - Q2 - Q3)) ≤
      Real.sqrt (g₀.inner x A1 A1) + Real.sqrt (g₀.inner x A2 A2) +
        Real.sqrt (g₀.inner x Q1 Q1) + Real.sqrt (g₀.inner x Q2 Q2) +
        Real.sqrt (g₀.inner x Q3 Q3) := by
    refine le_trans t1 ?_
    have s2 := le_trans t2 (by linarith [t3, t4] :
      Real.sqrt (g₀.inner x (A1 - A2 + Q1) (A1 - A2 + Q1)) +
          Real.sqrt (g₀.inner x Q2 Q2) ≤
        Real.sqrt (g₀.inner x A1 A1) + Real.sqrt (g₀.inner x A2 A2) +
          Real.sqrt (g₀.inner x Q1 Q1) + Real.sqrt (g₀.inner x Q2 Q2))
    linarith [s2]
  refine le_trans hchain ?_
  rw [hCK_def]
  nlinarith only [hA1_le, hA2_le, hQ1_le, hQ2_le, hQ3_le]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem deTurckLieConnectionDifferenceDerivCoeffField_component_sq_le
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {δP : ℝ}
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (hδP_lt1 : δP < 1)
    (hδP_bound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ P) δP)
    (x : M) (κ CK : ℝ) (hκ_nn : 0 ≤ κ) (hCK_nn : 0 ≤ CK)
    (hpinch : ∀ a' : Fin (Module.finrank ℝ E),
      Real.sqrt (g₀.inner x (smoothOrthoFrame (I := I) g₁ x a' x)
        (smoothOrthoFrame (I := I) g₁ x a' x)) ≤ κ)
    (hkernel : ∀ (v0 : TangentSpace I x), g₀.inner x v0 v0 = 1 →
      ∀ a' b' : Fin (Module.finrank ℝ E),
      Real.sqrt (g₀.inner x
        (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x v0 (smoothOrthoFrame (I := I) g₁ x a' x)
          (smoothOrthoFrame (I := I) g₁ x b' x))
        (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x v0 (smoothOrthoFrame (I := I) g₁ x a' x)
          (smoothOrthoFrame (I := I) g₁ x b' x))) ≤ CK)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hunit : ∀ i : Fin n, g₀.inner x (e i) (e i) = 1)
    (K J : Fin 2 → Fin n) :
    (fiberNormSqComponent (I := I) (M := M) g₀ x 2 2
      ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) g₀ g₁ g_bg).toSection x) n e K J) ^ 2 ≤
      ((Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) * (4 * CK * (κ * κ)))) ^ 2 := by
  let B : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun a' => smoothOrthoFrame (I := I) g₁ x a' x
  let A : Fin n → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      TangentSpace I x :=
    fun i a' b' => connectionDifferenceCovDerivOp (I := I) g₁ g_bg x (e i) (B a') (B b')
  let c : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a' b' => Tensor0SSpace.toModel (coframeS (I := I) (M := M) g₀ x 2 e K)
      ![(B a' : E), (B b' : E)]
  let f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a' b' => (g₁.inner x (A (J 0) a' b') (e (J 1)) +
      g₁.inner x (A (J 1) a' b') (e (J 0))) * c a' b'
  have hunit_sqrt (i : Fin n) : Real.sqrt (g₀.inner x (e i) (e i)) = 1 := by
    rw [hunit i, Real.sqrt_one]
  have hpair (i j : Fin n) (a' b' : Fin (Module.finrank ℝ E)) :
      |g₁.inner x (A i a' b') (e j)| ≤ 2 * CK := by
    refine le_trans (abs_g1_inner_le_two_sqrt (I := I) (M := M) g₀ g₁ P htie
      (le_of_lt hδP_lt1) hδP_bound x _ _) ?_
    rw [hunit_sqrt j, mul_one]
    exact mul_le_mul_of_nonneg_left (hkernel (e i) (hunit i) a' b') (by norm_num)
  have hframe (i : Fin n) (a' : Fin (Module.finrank ℝ E)) :
      |g₀.inner x (e i) (B a')| ≤ κ := by
    refine le_trans (SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g₀ x _ _) ?_
    rw [hunit_sqrt i, one_mul]
    exact hpinch a'
  have hcoframe (a' b' : Fin (Module.finrank ℝ E)) : |c a' b'| ≤ κ * κ := by
    dsimp only [c]
    rw [toModel_coframeS_two (I := I) (M := M) g₀ x e K _ _, abs_mul]
    exact mul_le_mul (hframe (K 0) a') (hframe (K 1) b') (abs_nonneg _) hκ_nn
  have hsingle (a' b' : Fin (Module.finrank ℝ E)) : |f a' b'| ≤ 4 * CK * (κ * κ) := by
    dsimp only [f]
    rw [abs_mul]
    refine mul_le_mul ?_ (hcoframe a' b') (abs_nonneg _)
      (mul_nonneg (by norm_num) hCK_nn)
    exact (abs_add_le _ _).trans
      ((add_le_add (hpair (J 0) (J 1) a' b') (hpair (J 1) (J 0) a' b')).trans_eq
        (by ring))
  have hcomp_eq : fiberNormSqComponent (I := I) (M := M) g₀ x 2 2
      ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) g₀ g₁ g_bg).toSection x) n e K J =
    Tensor0SSpace.toModel
      ((connectionDifferenceCovDerivBiContrFib (I := I) g₁ g_bg x) (coframeS (I := I) (M := M) g₀ x 2 e K))
      (fun i : Fin 2 => (e (J i) : E)) := rfl
  have hmodel : Tensor0SSpace.toModel
      ((connectionDifferenceCovDerivBiContrFib (I := I) g₁ g_bg x) (coframeS (I := I) (M := M) g₀ x 2 e K))
      (fun i : Fin 2 => (e (J i) : E)) =
    (-1 : ℝ) * ∑ a' : Fin (Module.finrank ℝ E), ∑ b' : Fin (Module.finrank ℝ E),
      (g₁.inner x (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x (e (J 0))
          (smoothOrthoFrame (I := I) g₁ x a' x) (smoothOrthoFrame (I := I) g₁ x b' x))
          (e (J 1))
        + g₁.inner x (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x (e (J 1))
          (smoothOrthoFrame (I := I) g₁ x a' x) (smoothOrthoFrame (I := I) g₁ x b' x))
          (e (J 0))) *
        Tensor0SSpace.toModel (coframeS (I := I) (M := M) g₀ x 2 e K)
          ![(smoothOrthoFrame (I := I) g₁ x a' x : E),
            (smoothOrthoFrame (I := I) g₁ x b' x : E)] :=
    deTurckLieConnectionDifferenceDerivativeBiContrFibFixedFrame_toModel (I := I) g₁ g_bg (smoothOrthoFrame (I := I) g₁ x) x
      (coframeS (I := I) (M := M) g₀ x 2 e K) (fun i : Fin 2 => (e (J i) : E))
  have habs_comp : |fiberNormSqComponent (I := I) (M := M) g₀ x 2 2
      ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) g₀ g₁ g_bg).toSection x) n e K J| ≤
      (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) * (4 * CK * (κ * κ))) := by
    rw [hcomp_eq, hmodel, neg_one_mul, abs_neg]
    change |∑ a', ∑ b', f a' b'| ≤ _
    calc |∑ a', ∑ b', f a' b'| ≤ ∑ a', |∑ b', f a' b'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a', ∑ b', |f a' b'| :=
          Finset.sum_le_sum (fun a' _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _a' : Fin (Module.finrank ℝ E), ∑ _b' : Fin (Module.finrank ℝ E),
            (4 * CK * (κ * κ)) :=
          Finset.sum_le_sum (fun a' _ => Finset.sum_le_sum (fun b' _ => hsingle a' b'))
      _ = (Module.finrank ℝ E : ℝ) *
          ((Module.finrank ℝ E : ℝ) * (4 * CK * (κ * κ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs_comp 2

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem deTurckLieConnectionDifferenceDerivCoeffField_fiberNormSq_le_of_kernel_bound
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {δP : ℝ}
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (hδP_lt1 : δP < 1)
    (hδP_bound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ P) δP)
    (x : M) (κ CK : ℝ) (hκ_nn : 0 ≤ κ) (hCK_nn : 0 ≤ CK)
    (hpinch : ∀ a' : Fin (Module.finrank ℝ E),
      Real.sqrt (g₀.inner x (smoothOrthoFrame (I := I) g₁ x a' x)
        (smoothOrthoFrame (I := I) g₁ x a' x)) ≤ κ)
    (hkernel : ∀ (v0 : TangentSpace I x), g₀.inner x v0 v0 = 1 →
      ∀ a' b' : Fin (Module.finrank ℝ E),
      Real.sqrt (g₀.inner x
        (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x v0 (smoothOrthoFrame (I := I) g₁ x a' x)
          (smoothOrthoFrame (I := I) g₁ x b' x))
        (connectionDifferenceCovDerivOp (I := I) g₁ g_bg x v0 (smoothOrthoFrame (I := I) g₁ x a' x)
          (smoothOrthoFrame (I := I) g₁ x b' x))) ≤ CK) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
        ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) g₀ g₁ g_bg).toSection x) ≤
      ((Module.finrank ℝ E : ℝ) ^ 2) ^ 2 *
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) *
          (4 * CK * (κ * κ)))) ^ 2 := by
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hrepr, _hsum⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := hn
  have hunit : ∀ i : Fin n, g₀.inner x (e i) (e i) = 1 := by
    intro i
    have h := horth i i
    rw [ite_eq_left rfl] at h
    exact h
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g₀ 2 2 x
    ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) g₀ g₁ g_bg).toSection x) e bse hnE hbse horth]
  have heach : ∀ (K : Fin 2 → Fin n) (J : Fin 2 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 2 2
        ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) g₀ g₁ g_bg).toSection x) n e K J) ^ 2 ≤
      ((Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) * (4 * CK * (κ * κ)))) ^ 2 := by
    intro K J
    exact deTurckLieConnectionDifferenceDerivCoeffField_component_sq_le (I := I) (M := M)
      g₀ g₁ g_bg P htie hδP_lt1 hδP_bound x κ CK hκ_nn hCK_nn hpinch hkernel
      e hunit K J
  calc ∑ K : Fin 2 → Fin n, ∑ J : Fin 2 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 2 2
          ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) g₀ g₁ g_bg).toSection x) n e K J) ^ 2
      ≤ ∑ K : Fin 2 → Fin n, ∑ J : Fin 2 → Fin n,
          ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) * (4 * CK * (κ * κ)))) ^ 2 :=
        Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => heach K J))
    _ = ((Module.finrank ℝ E : ℝ) ^ 2) ^ 2 *
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) * (4 * CK * (κ * κ)))) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_fin]
        rw [hnE]
        push_cast
        ring

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
private theorem smoothOrthoFrame_g0Norm_le_of_perturbation
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {δP δ₁ κ : ℝ}
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (hδP_bound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ P) δP)
    (hδP_le : δP ≤ δ₁) (hcoeff : 0 < 1 - δ₁)
    (hκ_def : κ = Real.sqrt (1 / (1 - δ₁))) (x : M)
    (a' : Fin (Module.finrank ℝ E)) :
    Real.sqrt (g₀.inner x (smoothOrthoFrame (I := I) g₁ x a' x)
      (smoothOrthoFrame (I := I) g₁ x a' x)) ≤ κ := by
  set Ba : TangentSpace I x := smoothOrthoFrame (I := I) g₁ x a' x with hBa
  have hg1BB : g₁.inner x Ba Ba = 1 := by
    have h := smoothOrthoFrame_orthonormal_at_center (I := I) g₁ x a' a'
    rw [ite_eq_left rfl] at h
    exact h
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g₀.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun v : TangentSpace I x => cd.inner v v) 0 :=
    g₀.toRiemannianMetric.continuousAt x
  have hbounded : Bornology.IsVonNBounded ℝ {v : TangentSpace I x |
      RCLike.re (cd.inner v v) < 1} :=
    g₀.toRiemannianMetric.isVonNBounded x
  let : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbounded
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbounded
  have hinner_eq : ∀ v w : TangentSpace I x, (inner ℝ v w : ℝ) = g₀.inner x v w :=
    fun v w => rfl
  have hnorm_sq : ∀ v : TangentSpace I x, ‖v‖ ^ 2 = g₀.inner x v v := by
    intro v
    have hri : (inner ℝ v v : ℝ) = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    rw [hinner_eq v v] at hri
    exact hri.symm
  have hsqrt : ∀ v : TangentSpace I x, Real.sqrt (g₀.inner x v v) = ‖v‖ := by
    intro v
    rw [← hnorm_sq v, Real.sqrt_sq (norm_nonneg v)]
  have hδ0 : 0 ≤ max δP 0 := le_max_right _ _
  have hδP_nonneg : 0 ≤ δP := by
    let i : Fin (Module.finrank ℝ E) := ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩
    let v : TangentSpace I x := smoothOrthoFrame (I := I) g₀ x i x
    have hv : g₀.inner x v v = 1 := by
      have h := smoothOrthoFrame_orthonormal_at_center (I := I) g₀ x i i
      rw [ite_eq_left rfl] at h
      exact h
    have hb := hδP_bound x v v
    rw [hv, Real.sqrt_one] at hb
    nlinarith [abs_nonneg (ccTensorBilinSymm (I := I) g₀ P x v v)]
  have hδle : max δP 0 ≤ δ₁ := max_le hδP_le (le_trans hδP_nonneg hδP_le)
  have hδlt : δ₁ < 1 := by linarith
  have hbound : ∀ v w : TangentSpace I x,
      |ccTensorBilinSymm (I := I) g₀ P x v w| ≤ max δP 0 * ‖v‖ * ‖w‖ := by
    intro v w
    have h := hδP_bound x v w
    rw [hsqrt v, hsqrt w] at h
    refine h.trans ?_
    have hv : 0 ≤ ‖v‖ := norm_nonneg v
    have hw : 0 ≤ ‖w‖ := norm_nonneg w
    have hm : δP ≤ max δP 0 := le_max_left _ _
    nlinarith [mul_nonneg hv hw]
  have hg1 : ∀ v w : TangentSpace I x,
      g₁.inner x v w = (inner ℝ v w : ℝ) + ccTensorBilinSymm (I := I) g₀ P x v w := by
    intro v w
    rw [htie x v w, hinner_eq v w]
  have hsymm : ∀ v w : TangentSpace I x,
      ccTensorBilinSymm (I := I) g₀ P x v w =
        ccTensorBilinSymm (I := I) g₀ P x w v :=
    fun v w => ccTensorBilinSymm_symm (I := I) g₀ P x v w
  have hgen := DifferentialGeometry.norm_le_inv_sqrt_one_sub_of_inner_add_bilin
    (V := TangentSpace I x) (fun v w => g₁.inner x v w)
    (fun v w => ccTensorBilinSymm (I := I) g₀ P x v w)
    hg1 hδle hδlt hbound
  have hnorm := hgen Ba hg1BB
  have hright : 1 / Real.sqrt (1 - δ₁) = Real.sqrt (1 / (1 - δ₁)) := by
    rw [one_div, one_div (1 - δ₁), Real.sqrt_inv]
  rw [hright] at hnorm
  rw [hsqrt Ba, hκ_def]
  exact hnorm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem connectionDifference_sqrt_le_of_firstCovGrad_norm_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (Ca0 N1 B CaB : ℝ) (hCa0_nn : 0 ≤ Ca0) (hN1_le : N1 ≤ B)
    (hCaB_def : CaB = Ca0 * B)
    (hbase : ∀ u v : TangentSpace I x,
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v)) ≤
      Ca0 * N1 * Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v)) :
    ∀ u v : TangentSpace I x,
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v)) ≤
      CaB * (Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v)) := by
  intro u v
  refine le_trans (hbase u v) ?_
  have hsu : 0 ≤ Real.sqrt (g₀.inner x u u) := Real.sqrt_nonneg _
  have hsv : 0 ≤ Real.sqrt (g₀.inner x v v) := Real.sqrt_nonneg _
  have hmono : Ca0 * N1 ≤ Ca0 * B := mul_le_mul_of_nonneg_left hN1_le hCa0_nn
  calc Ca0 * N1 * Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v)
      ≤ Ca0 * B * Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono hsu) hsv
    _ = CaB * (Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v)) := by
        rw [hCaB_def]
        ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem connectionDifference_background_sqrt_le
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) (CaB Cc : ℝ)
    (hconn_g1 : ∀ u v : TangentSpace I x,
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v)) ≤
      CaB * (Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v)))
    (hfixed : ∀ u v : TangentSpace I x,
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x u v)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x u v)) ≤
      Cc * Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v)) :
    ∀ u v : TangentSpace I x,
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x u v)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x u v)) ≤
      (CaB + Cc) * (Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v)) := by
  intro u v
  have hcocy : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x u v =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v -
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x u v :=
    eq_sub_of_add_eq (connectionDifference_cocycle (I := I) g₁ g_bg g₀ x u v)
  rw [hcocy]
  refine le_trans (sqrt_metric_inner_sub_le (I := I) (M := M) g₀ x _ _) ?_
  calc Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v))
        + Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x u v)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x u v))
      ≤ CaB * (Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v))
        + Cc * Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v) :=
          add_le_add (hconn_g1 u v) (hfixed u v)
    _ = (CaB + Cc) * (Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v)) := by
        ring

set_option backward.isDefEq.respectTransparency true in
noncomputable def tensorRSRiemannianNorm
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (W : TensorRSSpace r s I x) : ℝ :=
  let instRS : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ r s
  letI : NormedAddCommGroup (TensorRSSpace r s I x) :=
    (instRS.g.toCore x).toNormedAddCommGroupOfTopology
      (instRS.g.continuousAt x) (instRS.g.isVonNBounded x)
  letI : NormedSpace ℝ (TensorRSSpace r s I x) :=
    (instRS.g.toCore x).toNormedSpaceOfTopology
      (instRS.g.continuousAt x) (instRS.g.isVonNBounded x)
  ‖W‖

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency true in
private theorem tensorRSRiemannianNorm_nonneg
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (W : TensorRSSpace r s I x) :
    0 ≤ tensorRSRiemannianNorm (I := I) (M := M) g₀ r s x W := by
  let instRS : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ r s
  let : NormedAddCommGroup (TensorRSSpace r s I x) :=
    (instRS.g.toCore x).toNormedAddCommGroupOfTopology
      (instRS.g.continuousAt x) (instRS.g.isVonNBounded x)
  let : NormedSpace ℝ (TensorRSSpace r s I x) :=
    (instRS.g.toCore x).toNormedSpaceOfTopology
      (instRS.g.continuousAt x) (instRS.g.isVonNBounded x)
  change 0 ≤ ‖W‖
  exact norm_nonneg W

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
private theorem firstCovGrad_fiberNorm_le_pointwiseC2Sum
    (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (x : M) {B : ℝ}
    (henv : (∑ k ∈ Finset.range 3,
      tensorRSRiemannianNorm (I := I) (M := M) g₀ 0 (2 + k) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 k P).toSection x)) ≤ B) :
    tensorRSRiemannianNorm (I := I) (M := M) g₀ 0 3 x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ≤ B := by
  classical
  have hterms : ∀ k ∈ Finset.range 3, (0 : ℝ) ≤
      tensorRSRiemannianNorm (I := I) (M := M) g₀ 0 (2 + k) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 k P).toSection x) := by
    intro k _
    exact tensorRSRiemannianNorm_nonneg (I := I) (M := M) g₀ 0 (2 + k) x _
  exact (Finset.single_le_sum hterms (by norm_num : (1 : ℕ) ∈ Finset.range 3)).trans henv

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem deTurckLieConnectionDifferenceDerivCoeffField_fiberNormSq_le_of_scalar_bounds
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (x : M) {δP δ₁ κ B Cq Cbg Cc Ca0 CaB CK : ℝ}
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    (hδP_lt1 : δP < 1)
    (hδP_bound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ P) δP)
    (hδP_le : δP ≤ δ₁) (hcoeff : 0 < 1 - δ₁)
    (hκ_def : κ = Real.sqrt (1 / (1 - δ₁))) (hκ_nn : 0 ≤ κ)
    (henv : (∑ k ∈ Finset.range 3,
      tensorRSRiemannianNorm (I := I) (M := M) g₀ 0 (2 + k) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 k P).toSection x)) ≤ B)
    (hquad : ∀ v w u : TangentSpace I x,
      covDerivConnectionDifferenceSqrt (I := I) g₀ g₁ x v w u ≤
        Cq * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) *
          Real.sqrt (g₀.inner x u u))
    (hbg : ∀ v w u : TangentSpace I x,
      covDerivConnectionDifferenceSqrt (I := I) g₀ g_bg x v w u ≤
        Cbg * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) *
          Real.sqrt (g₀.inner x u u))
    (hbase : ∀ u v : TangentSpace I x,
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v)) ≤
      Ca0 * tensorRSRiemannianNorm (I := I) (M := M) g₀ 0 3 x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) *
        Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v))
    (hfixed : ∀ u v : TangentSpace I x,
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x u v)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x u v)) ≤
      Cc * Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v))
    (hCq_nn : 0 ≤ Cq) (hCbg_nn : 0 ≤ Cbg) (hCc_nn : 0 ≤ Cc)
    (hCa0_nn : 0 ≤ Ca0) (hCaB_nn : 0 ≤ CaB)
    (hCaB_def : CaB = Ca0 * B)
    (hCK_def : CK = (Cq + Cbg + 3 * (CaB * (CaB + Cc))) * (κ * κ))
    (hCK_nn : 0 ≤ CK) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
        ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) g₀ g₁ g_bg).toSection x) ≤
      ((Module.finrank ℝ E : ℝ) ^ 2) ^ 2 *
        ((Module.finrank ℝ E : ℝ) *
          ((Module.finrank ℝ E : ℝ) * (4 * CK * (κ * κ)))) ^ 2 := by
  set N1 : ℝ := tensorRSRiemannianNorm (I := I) (M := M) g₀ 0 3 x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) with hN1_def
  have hN1_le : N1 ≤ B := by
    have h := firstCovGrad_fiberNorm_le_pointwiseC2Sum (I := I) (M := M)
      g₀ P x henv
    rw [← hN1_def] at h
    exact h
  have hbase' : ∀ u v : TangentSpace I x,
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v)) ≤
      Ca0 * N1 * Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v) := by
    intro u v
    rw [hN1_def]
    exact hbase u v
  have hconn_g1 := connectionDifference_sqrt_le_of_firstCovGrad_norm_le (I := I) (M := M)
    g₀ g₁ x Ca0 N1 B CaB hCa0_nn hN1_le hCaB_def hbase'
  have hconn_gbg := connectionDifference_background_sqrt_le (I := I) (M := M)
    g₀ g₁ g_bg x CaB Cc hconn_g1 hfixed
  have hpinch : ∀ a' : Fin (Module.finrank ℝ E),
      Real.sqrt (g₀.inner x (smoothOrthoFrame (I := I) g₁ x a' x)
        (smoothOrthoFrame (I := I) g₁ x a' x)) ≤ κ := by
    intro a'
    exact smoothOrthoFrame_g0Norm_le_of_perturbation (I := I) (M := M)
      g₀ g₁ P htie hδP_bound hδP_le hcoeff hκ_def x a'
  have hkernel := connectionDifferenceCovDerivOp_sqrt_le_of_bounds (I := I) (M := M)
    g₀ g₁ g_bg x Cq Cbg CaB Cc κ CK hCq_nn hCbg_nn hCaB_nn hCc_nn hκ_nn hCK_def
    hquad hbg hconn_g1 hconn_gbg hpinch
  exact deTurckLieConnectionDifferenceDerivCoeffField_fiberNormSq_le_of_kernel_bound
    g₀ g₁ g_bg P htie hδP_lt1 hδP_bound x κ CK hκ_nn hCK_nn hpinch hkernel

end DifferentialGeometry.Analysis.Sobolev

end
