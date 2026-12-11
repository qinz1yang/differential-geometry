module

public import DifferentialGeometry.Geometry.Connection.Convergence.DifferenceDerivativeBound
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Perturbation
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Evaluation
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.DeTurckLieBicontraction
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.Finset.BooleanAlgebra
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply exists_tangent_orthonormalBasis_with_norm_sum)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent riemannianFiberNormSq riemannianFiberNormSq_nonneg)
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
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (connectionDifferenceCovDerivBiContrFib deTurckLieConnectionDifferenceDerivativeBiContrFib_contMDiff deTurckLieCovariantDerivativeInsertionFib deTurckLieCovariantDerivativeInsertionFib_contMDiff deTurckLieFib deTurckLieCoeffField deTurckLieCoeffField_toSection deTurckConnectionDifferenceCovDeriv connectionDifference_pairing_mdiffAt connectionDifferenceCovDerivOp deTurckLieConnectionDifferenceDerivativeCovKernel_apply_extend)
open DifferentialGeometry.Geometry.Connection.CovariantGradient (covGrad)
open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM)
open DifferentialGeometry.Geometry.Metric (cotangentToDual_g0FlatCLM g0FlatCLM_apply)
open DifferentialGeometry.Analysis.FunctionalAnalysis.TensorField
  (abs_tensor_one_three_flat_eval_le_fibreNorm_mul_sqrt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem abs_g1_inner_le_two_sqrt (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    {δs : ℝ} (hδs1 : δs ≤ 1)
    (hb : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δs)
    (x : M) (u w : TangentSpace I x) :
    |g₁.inner x u w| ≤
      2 * (Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x w w)) := by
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
  have hδ0 : 0 ≤ max δs 0 := le_max_right _ _
  have hδle : max δs 0 ≤ 1 := max_le hδs1 zero_le_one
  have hbound : ∀ v w : TangentSpace I x,
      |ccTensorBilinSymm (I := I) g₀ P x v w| ≤ max δs 0 * ‖v‖ * ‖w‖ := by
    intro v w
    have h := hb x v w
    rw [hsqrt v, hsqrt w] at h
    refine h.trans ?_
    have hv : 0 ≤ ‖v‖ := norm_nonneg v
    have hw : 0 ≤ ‖w‖ := norm_nonneg w
    have hm : δs ≤ max δs 0 := le_max_left _ _
    nlinarith [mul_nonneg hv hw]
  have hg1 : ∀ v w : TangentSpace I x,
      g₁.inner x v w = (inner ℝ v w : ℝ) + ccTensorBilinSymm (I := I) g₀ P x v w := by
    intro v w
    rw [htie x v w, hinner_eq v w]
  have htwo := DifferentialGeometry.abs_inner_add_bilin_le_two_mul_norm_mul_norm
    (V := TangentSpace I x) (fun v w => g₁.inner x v w)
    (fun v w => ccTensorBilinSymm (I := I) g₀ P x v w)
    hg1 hδle hbound u w
  simpa [hsqrt u, hsqrt w, mul_assoc] using htwo

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem toModel_coframeS_two (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin 2 → Fin n)
    (p q : TangentSpace I x) :
    Tensor0SSpace.toModel (coframeS (I := I) (M := M) g₀ x 2 e K) ![(p : E), (q : E)] =
      g₀.inner x (e (K 0)) p * g₀.inner x (e (K 1)) q := by
  rw [show Tensor0SSpace.toModel (coframeS (I := I) (M := M) g₀ x 2 e K) ![(p : E), (q : E)] =
      coframeS (I := I) (M := M) g₀ x 2 e K ![p, q] from rfl]
  rw [coframeS_apply (I := I) (M := M) g₀ x 2 e K ![p, q], Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem abs_tensor12_flat_eval_le_fibreNorm_mul_sqrt_local
    (g₀ : SmoothRiemannianMetric I M) (x : M)
    (W : TensorRSSpace 1 2 I x) (d a b : TangentSpace I x) :
    |Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from W)
          (g0FlatCLM (I := I) g₀ x d))
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b]| ≤
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x W) *
        Real.sqrt (g₀.inner x d d) *
        Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) := by
  have h := DifferentialGeometry.abs_tensor_flat_eval_le_fibreNorm_mul_prod_sqrt
    (I := I) (M := M) g₀ x (r := 1) (s := 2) W
    (fun _ : Fin 1 => d) ![a, b]
  rw [DifferentialGeometry.flatTensor_one_eq_g0FlatCLM] at h
  have hfun : (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (![a, b] j)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
        tangentSpaceModelContinuousLinearEquiv (I := I) x b] := by
    funext j
    fin_cases j <;> rfl
  rw [← hfun]
  simpa [Fin.prod_univ_one, Fin.prod_univ_two, mul_assoc] using h

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem exists_fixed_connectionDifference_sqrt_bound (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (v w : TangentSpace I x),
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x v w)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x v w)) ≤
        C * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
  classical
  obtain ⟨K, hK0, hK⟩ := Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M)
    g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀)
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  intro x v w
  set cd : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x v w with hcd_def
  set W : TensorRSSpace 1 2 I x := ConnectionDifference.connectionDifferenceFib (I := I) g_bg g₀ x with hW_def
  have hval : Tensor0SSpace.toModel
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from W)
        (g0FlatCLM (I := I) g₀ x cd))
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
        tangentSpaceModelContinuousLinearEquiv (I := I) x w] = g₀.inner x cd cd := by
    rw [show ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] =
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![v, w] i)) from by
      funext i
      fin_cases i <;> rfl]
    rw [Tensor0SSpace.toModel_apply_tangent]
    change ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        ConnectionDifference.connectionDifferenceFib (I := I) g_bg g₀ x)
      (g0FlatCLM (I := I) g₀ x cd)) ![v, w] = g₀.inner x cd cd
    rw [ConnectionDifference.connectionDifferenceFib_apply_eval (I := I) g_bg g₀ x (g0FlatCLM (I := I) g₀ x cd) ![v, w]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (g0FlatCLM (I := I) g₀ x cd)
          (fun _ : Fin 1 => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x v w) =
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) (g0FlatCLM (I := I) g₀ x cd)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x v w) from
      (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply (I := I) (x := x) _ _).symm]
    rw [cotangentToDual_g0FlatCLM (I := I) g₀ x cd]
  have habs := abs_tensor12_flat_eval_le_fibreNorm_mul_sqrt_local (I := I) (M := M)
    g₀ x W cd v w
  rw [hval] at habs
  have hcdcd_nn : 0 ≤ g₀.inner x cd cd := metric_inner_self_nonneg (I := I) (M := M) g₀ x cd
  rw [abs_of_nonneg hcdcd_nn] at habs
  have hWnorm : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x W) ≤
      Real.sqrt K := by
    have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x W ≤ K := by
      have h := hK x
      rw [ConnectionDifference.connectionDifferenceSection_toSection] at h
      rw [hW_def]
      exact h
    exact Real.sqrt_le_sqrt h2
  set NA : ℝ := Real.sqrt (g₀.inner x cd cd) with hNA_def
  have hNA_nn : 0 ≤ NA := Real.sqrt_nonneg _
  have hAA_sq : g₀.inner x cd cd = NA ^ 2 := by rw [hNA_def, Real.sq_sqrt hcdcd_nn]
  set Sv : ℝ := Real.sqrt (g₀.inner x v v) with hSv_def
  set Sw : ℝ := Real.sqrt (g₀.inner x w w) with hSw_def
  have hSv_nn : 0 ≤ Sv := Real.sqrt_nonneg _
  have hSw_nn : 0 ≤ Sw := Real.sqrt_nonneg _
  set NW : ℝ := Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x W) with hNW_def
  have hNW_nn : 0 ≤ NW := Real.sqrt_nonneg _
  have hprim' : NA ^ 2 ≤ NW * NA * Sv * Sw := by
    rw [← hAA_sq]
    exact habs
  have hNA_le : NA ≤ NW * Sv * Sw := by
    rcases eq_or_lt_of_le hNA_nn with hNA0 | hNApos
    · rw [← hNA0]
      exact mul_nonneg (mul_nonneg hNW_nn hSv_nn) hSw_nn
    · have hkey : NA * NA ≤ NA * (NW * Sv * Sw) := by
        rw [show NA * NA = NA ^ 2 from by ring]
        refine le_trans hprim' ?_
        apply le_of_eq; ring
      exact le_of_mul_le_mul_left hkey hNApos
  calc NA ≤ NW * Sv * Sw := hNA_le
    _ ≤ Real.sqrt K * Sv * Sw := by
        have hprod_nn : 0 ≤ Sv * Sw := mul_nonneg hSv_nn hSw_nn
        nlinarith only [hWnorm, hprod_nn, hSv_nn, hSw_nn, hNW_nn]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
set_option backward.isDefEq.respectTransparency true in
omit [I.Boundaryless] in
theorem exists_fixed_covDerivConnectionDifference_sqrt_bound
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (v w u : TangentSpace I x),
      Real.sqrt (g₀.inner x
          (covDerivConnectionDifference (I := I) g₀ g_bg
            (smoothExtensionTangent (I := I) x v)
            (smoothExtensionTangent (I := I) x w)
            (smoothExtensionTangent (I := I) x u) x)
          (covDerivConnectionDifference (I := I) g₀ g_bg
            (smoothExtensionTangent (I := I) x v)
            (smoothExtensionTangent (I := I) x w)
            (smoothExtensionTangent (I := I) x u) x)) ≤
        C * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) *
          Real.sqrt (g₀.inner x u u) := by
  classical
  obtain ⟨K, hK0, hK⟩ := Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M)
    g₀ 1 3 (covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀))
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  intro x v w u
  set W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x :=
    (covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g_bg g₀)).toSection x
    with hW_def
  set A : TangentSpace I x :=
    covDerivConnectionDifference (I := I) g₀ g_bg
      (smoothExtensionTangent (I := I) x v)
      (smoothExtensionTangent (I := I) x w)
      (smoothExtensionTangent (I := I) x u) x with hA_def
  have hAA_nn : 0 ≤ g₀.inner x A A := metric_inner_self_nonneg (I := I) (M := M) g₀ x A
  set NA : ℝ := Real.sqrt (g₀.inner x A A) with hNA_def
  have hNA_nn : 0 ≤ NA := Real.sqrt_nonneg _
  have hbridge := Convergence.covGrad_connectionDifferenceSection_flat_eval_eq_inner (I := I) (M := M)
    g₀ g_bg x v w u
  rw [← hA_def, ← hW_def] at hbridge
  let vv : Fin 3 → TangentSpace I x := Fin.cons v (Fin.cons u ![w])
  have hprim := DifferentialGeometry.abs_tensor_flat_eval_le_fibreNorm_mul_prod_sqrt
    (I := I) (M := M) g₀ x (r := 1) (s := 3) W (fun _ : Fin 1 => A) vv
  rw [DifferentialGeometry.flatTensor_one_eq_g0FlatCLM] at hprim
  have hprodA : (∏ i : Fin 1, Real.sqrt (g₀.inner x A A)) = Real.sqrt (g₀.inner x A A) := by
    simp
  have hprodV : (∏ j : Fin 3, Real.sqrt (g₀.inner x (vv j) (vv j))) =
      Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x u u) *
        Real.sqrt (g₀.inner x w w) := by
    simp [Fin.prod_univ_three, vv]
  rw [hprodA, hprodV] at hprim
  have hbridgeE : (W (g0FlatCLM (I := I) g₀ x A)).toModel
      (fun j : Fin 3 => tangentSpaceModelContinuousLinearEquiv (I := I) x (vv j)) =
      g₀.inner x A A := by
    convert hbridge using 2
    funext j
    rfl
  rw [hbridgeE] at hprim
  rw [abs_of_nonneg hAA_nn] at hprim
  have hAA_sq : g₀.inner x A A = NA ^ 2 := by rw [hNA_def, Real.sq_sqrt hAA_nn]
  set Sv : ℝ := Real.sqrt (g₀.inner x v v) with hSv_def
  set Sw : ℝ := Real.sqrt (g₀.inner x w w) with hSw_def
  set Su : ℝ := Real.sqrt (g₀.inner x u u) with hSu_def
  have hSv_nn : 0 ≤ Sv := Real.sqrt_nonneg _
  have hSw_nn : 0 ≤ Sw := Real.sqrt_nonneg _
  have hSu_nn : 0 ≤ Su := Real.sqrt_nonneg _
  set NW : ℝ := Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 1 3 x W) with hNW_def
  have hNW_nn : 0 ≤ NW := Real.sqrt_nonneg _
  have hWnorm : NW ≤ Real.sqrt K := by
    rw [hNW_def]
    exact Real.sqrt_le_sqrt (hK x)
  have hprim' : NA ^ 2 ≤ NW * NA * Sv * Su * Sw := by
    rw [← hAA_sq]
    calc
      g₀.inner x A A ≤ (NW * NA) * (Sv * Su * Sw) := hprim
      _ = NW * NA * Sv * Su * Sw := by ring
  have hNA_le : NA ≤ NW * Sv * Sw * Su := by
    rcases eq_or_lt_of_le hNA_nn with hNA0 | hNApos
    · rw [← hNA0]
      exact mul_nonneg (mul_nonneg (mul_nonneg hNW_nn hSv_nn) hSw_nn) hSu_nn
    · have hkey : NA * NA ≤ NA * (NW * Sv * Su * Sw) := by
        rw [show NA * NA = NA ^ 2 from by ring]
        refine le_trans hprim' ?_
        apply le_of_eq; ring
      have hcancel := le_of_mul_le_mul_left hkey hNApos
      calc NA ≤ NW * Sv * Su * Sw := hcancel
        _ = NW * Sv * Sw * Su := by ring
  calc NA ≤ NW * Sv * Sw * Su := hNA_le
    _ ≤ Real.sqrt K * Sv * Sw * Su := by
        have hprod_nn : 0 ≤ Sv * Sw * Su := by positivity
        nlinarith only [hWnorm, hprod_nn, hSv_nn, hSw_nn, hSu_nn, hNW_nn]

end DifferentialGeometry.Analysis.Sobolev

end
