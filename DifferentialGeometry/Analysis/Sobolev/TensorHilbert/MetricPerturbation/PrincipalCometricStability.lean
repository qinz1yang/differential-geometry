module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseCometricMultiplier
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.Extraction
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real

public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert

open DifferentialGeometry.Geometry.Metric.Perturbation

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem sqrt_inner_metricComparisonDifferenceEndomorphism_sub_le
    (g₀ ga gb : SmoothRiemannianMetric I M)
    (ha hb : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie_a : ∀ (y : M) (v w : TangentSpace I y),
      ga.inner y v w = g₀.inner y v w + ha y v w)
    (htie_b : ∀ (y : M) (v w : TangentSpace I y),
      gb.inner y v w = g₀.inner y v w + hb y v w)
    {δa δb δab : ℝ} (hδa_lt : δa < 1) (hδa : metricCauchySchwarzBound (I := I) g₀ ha δa)
    (hδb_lt : δb < 1) (hδb_nn : 0 ≤ δb) (hδb : metricCauchySchwarzBound (I := I) g₀ hb δb)
    (hδab_nn : 0 ≤ δab)
    (hδab : metricCauchySchwarzBound (I := I) g₀ (fun y => ha y - hb y) δab)
    (x : M) (v : TangentSpace I x) :
    Real.sqrt (g₀.inner x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ ga x v - DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ gb x v)
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ ga x v - DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ gb x v))
          ≤
      (δab / ((1 - δa) * (1 - δb))) * Real.sqrt (g₀.inner x v v) := by
  classical
  have hcoeff_a : 0 < 1 - δa := by linarith
  have hcoeff_b : 0 < 1 - δb := by linarith
  set Da : TangentSpace I x := DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ ga x v with hDa
  set Db : TangentSpace I x := DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ gb x v with hDb
  set z : TangentSpace I x := Da - Db with hz
  set N : ℝ := Real.sqrt (g₀.inner x z z) with hN
  set Nv : ℝ := Real.sqrt (g₀.inner x v v) with hNv
  have hg0z_nn : 0 ≤ g₀.inner x z z := metric_inner_self_nonneg (I := I) (M := M) g₀ x z
  have hg0v_nn : 0 ≤ g₀.inner x v v := metric_inner_self_nonneg (I := I) (M := M) g₀ x v
  have hN_nn : 0 ≤ N := Real.sqrt_nonneg _
  have hNv_nn : 0 ≤ Nv := Real.sqrt_nonneg _
  have hN_sq : N * N = g₀.inner x z z := by
    rw [hN, ← Real.sqrt_mul hg0z_nn, Real.sqrt_mul_self hg0z_nn]
  have h_ga_Da : ∀ w : TangentSpace I x, ga.inner x Da w = -(ha x v w) := by
    intro w
    rw [hDa, DifferentialGeometry.Geometry.Metric.inner_g1_metricComparisonDifferenceEndomorphism (I := I) g₀ ga x v w, htie_a x v w]
    ring
  have h_gb_Db : ∀ w : TangentSpace I x, gb.inner x Db w = -(hb x v w) := by
    intro w
    rw [hDb, DifferentialGeometry.Geometry.Metric.inner_g1_metricComparisonDifferenceEndomorphism (I := I) g₀ gb x v w, htie_b x v w]
    ring
  have h_g0_Db : ∀ w : TangentSpace I x,
      g₀.inner x Db w = -(hb x v w) - hb x Db w := by
    intro w
    have h1 := h_gb_Db w
    rw [htie_b x Db w] at h1
    linarith
  have h_ga_Db : ∀ w : TangentSpace I x,
      ga.inner x Db w = -(hb x v w) - hb x Db w + ha x Db w := by
    intro w
    rw [htie_a x Db w, h_g0_Db w]
  have h_ga_zz : ga.inner x z z =
      -((ha x (Db + v) z - hb x (Db + v) z)) := by
    have hsub : ga.inner x z z = ga.inner x Da z - ga.inner x Db z := by
      rw [hz]
      rw [map_sub (ga.inner x) Da Db, sub_apply]
    rw [hsub, h_ga_Da z, h_ga_Db z]
    have hha : ha x (Db + v) z = ha x Db z + ha x v z := by
      rw [map_add (ha x) Db v, add_apply]
    have hhb : hb x (Db + v) z = hb x Db z + hb x v z := by
      rw [map_add (hb x) Db v, add_apply]
    rw [hha, hhb]
    ring
  have hraised : Db + v = metricComparisonEndomorphism (I := I) g₀ gb x v := by
    rw [hDb, metricComparisonEndomorphism_eq_diff_add_id (I := I) g₀ gb x v]
  have hbound_rb : Real.sqrt (g₀.inner x (Db + v) (Db + v)) ≤ (1 / (1 - δb)) * Nv := by
    rw [hraised, hNv]
    exact sqrt_inner_metricComparisonEndomorphism_le (I := I) g₀ gb hb htie_b hδb_lt hδb_nn hδb x v
  have habs : |ha x (Db + v) z - hb x (Db + v) z| ≤
      δab * Real.sqrt (g₀.inner x (Db + v) (Db + v)) * N := by
    have h := hδab x (Db + v) z
    have happ : (fun y => ha y - hb y) x (Db + v) z =
        ha x (Db + v) z - hb x (Db + v) z := by
      rw [show (fun y => ha y - hb y) x = ha x - hb x from rfl,
        sub_apply, sub_apply]
    rw [happ] at h
    rw [hN]
    exact h
  have h_ga_zz_le : ga.inner x z z ≤ δab * ((1 / (1 - δb)) * Nv) * N := by
    calc ga.inner x z z = -((ha x (Db + v) z - hb x (Db + v) z)) := h_ga_zz
      _ ≤ |ha x (Db + v) z - hb x (Db + v) z| := neg_le_abs _
      _ ≤ δab * Real.sqrt (g₀.inner x (Db + v) (Db + v)) * N := habs
      _ ≤ δab * ((1 / (1 - δb)) * Nv) * N := by
          refine mul_le_mul_of_nonneg_right ?_ hN_nn
          exact mul_le_mul_of_nonneg_left hbound_rb hδab_nn
  have hlow : (1 - δa) * g₀.inner x z z ≤ ga.inner x z z := by
    have h := perturbedInner_self_lower_bound (I := I) (M := M) g₀ ha hδa x z
    rw [perturbedInner_apply] at h
    rw [htie_a x z z]
    exact h
  have hkey : (1 - δa) * (N * N) ≤ δab * ((1 / (1 - δb)) * Nv) * N := by
    rw [hN_sq]
    exact le_trans hlow h_ga_zz_le
  rcases eq_or_lt_of_le hN_nn with hN0 | hNpos
  · rw [← hN0]
    have : 0 ≤ δab / ((1 - δa) * (1 - δb)) := by positivity
    exact mul_nonneg this hNv_nn
  · have hNN : (1 - δa) * N ≤ δab * ((1 / (1 - δb)) * Nv) := by
      have h1 : (1 - δa) * N * N ≤ δab * ((1 / (1 - δb)) * Nv) * N := by
        nlinarith [hkey]
      exact le_of_mul_le_mul_right h1 hNpos
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < (1 - δa) * (1 - δb))]
    have hexpand : N * ((1 - δa) * (1 - δb)) = ((1 - δa) * N) * (1 - δb) := by ring
    rw [hexpand]
    calc ((1 - δa) * N) * (1 - δb) ≤ (δab * ((1 / (1 - δb)) * Nv)) * (1 - δb) :=
          mul_le_mul_of_nonneg_right hNN hcoeff_b.le
      _ = δab * Nv := by field_simp

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert

end

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric

theorem riemannianFiberNormSq_deTurckPrincipalCometricCoeff_sub_le
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (g₀ ga gb : SmoothRiemannianMetric I M)
    (ha hb : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie_a : ∀ (y : M) (v w : TangentSpace I y),
      ga.inner y v w = g₀.inner y v w + ha y v w)
    (htie_b : ∀ (y : M) (v w : TangentSpace I y),
      gb.inner y v w = g₀.inner y v w + hb y v w)
    {δa δb δab : ℝ} (hδa_lt : δa < 1)
    (hδa : metricCauchySchwarzBound (I := I) (M := M) g₀ ha δa)
    (hδb_lt : δb < 1) (hδb_nn : 0 ≤ δb)
    (hδb : metricCauchySchwarzBound (I := I) (M := M) g₀ hb δb)
    (hδab_nn : 0 ≤ δab)
    (hδab : metricCauchySchwarzBound (I := I) (M := M) g₀ (fun y => ha y - hb y) δab)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ ga
          - deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ gb).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 * (δab / ((1 - δa) * (1 - δb))) ^ 2 := by
  classical
  set Λ : TangentSpace I x →L[ℝ] TangentSpace I x :=
    DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ ga x - DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ gb x with hΛ
  obtain ⟨n, e, hn, horth, hpar, hrepr⟩ :=
    DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor.exists_orthonormal_frame_riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
  have hnE : (n : ℝ) = (Module.finrank ℝ E : ℝ) := by rw [hn]; rfl
  have hsec : (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ ga
        - deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ gb).toSection x =
      (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ ga).toSection x
        - (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ gb).toSection x := by
    rw [SmoothCcTensor.toSection_sub]; rfl
  rw [hsec]
  rw [OrthonormalFrame.riemannianFiberNormSq_eq_sum_componentRS_sq (I := I) (M := M) g₀ x 4 2 e hrepr
    (show TensorRSSpace 4 2 I x from
      (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ ga).toSection x
        - (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ gb).toSection x)]
  have hcompsub : ∀ (K : Fin 4 → Fin n) (J : Fin 2 → Fin n),
      fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ ga).toSection x
              - (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ gb).toSection x) n e K J =
        fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ ga).toSection x) n e K J
        - fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ gb).toSection x) n e K J := by
    intro K J
    rw [show ((deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ ga).toSection x
          - (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ gb).toSection x :
            TensorRSSpace 4 2 I x)
        = (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ ga).toSection x
          + (-1 : ℝ) • (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ gb).toSection x from
      by rw [neg_one_smul]; exact sub_eq_add_neg _ _]
    rw [fiberNormSqComponent_add, fiberNormSqComponent_smul]
    ring
  have hcompsq : ∀ (K : Fin 4 → Fin n) (J : Fin 2 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ ga).toSection x
              - (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ gb).toSection x)
          n e K J) ^ 2
        = (g₀.inner x (e (K 0)) (Λ (e (K 1))) *
            ((if K 2 = J 0 then (1 : ℝ) else 0) * (if K 3 = J 1 then (1 : ℝ) else 0))) ^ 2 := by
    intro K J
    rw [hcompsub K J, deTurckPrincipalCometricCoeff_component_eq (I := I) (M := M) g₀ ga x e horth K J,
      deTurckPrincipalCometricCoeff_component_eq (I := I) (M := M) g₀ gb x e horth K J, hΛ,
      sub_apply, map_sub]
    ring
  rw [Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun J _ => hcompsq K J))]
  rw [sum_sq_mul_delta_eq_card_sq_mul_sum_sq n (fun a b => g₀.inner x (e a) (Λ (e b)))]
  have h1δa : (0 : ℝ) < 1 - δa := by linarith
  have h1δb : (0 : ℝ) < 1 - δb := by linarith
  have hr_nn : (0 : ℝ) ≤ δab / ((1 - δa) * (1 - δb)) :=
    div_nonneg hδab_nn (le_of_lt (mul_pos h1δa h1δb))
  set r : ℝ := δab / ((1 - δa) * (1 - δb)) with hr
  have hper : ∀ b : Fin n, g₀.inner x (Λ (e b)) (Λ (e b)) ≤ r ^ 2 := by
    intro b
    have hsqrt :=
      DifferentialGeometry.Analysis.Sobolev.TensorHilbert.sqrt_inner_metricComparisonDifferenceEndomorphism_sub_le
      (I := I) (M := M) g₀ ga gb ha hb htie_a htie_b hδa_lt hδa hδb_lt hδb_nn hδb
      hδab_nn hδab x (e b)
    have hΛb : Λ (e b) = DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ ga x (e b)
        - DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ gb x (e b) := by
      rw [hΛ, sub_apply]
    rw [← hΛb, ← hr] at hsqrt
    have he1 : g₀.inner x (e b) (e b) = 1 := by rw [horth b b]; simp
    rw [he1, Real.sqrt_one, mul_one] at hsqrt
    have hLnn : 0 ≤ g₀.inner x (Λ (e b)) (Λ (e b)) :=
      DifferentialGeometry.metric_inner_self_nonneg (I := I) (M := M)
        g₀ x (Λ (e b))
    have hsq := Real.sq_sqrt hLnn
    nlinarith only [Real.sqrt_nonneg (g₀.inner x (Λ (e b)) (Λ (e b))), hsqrt, hsq, hr_nn]
  have hParseval : ∀ b : Fin n,
      (∑ a : Fin n, (g₀.inner x (e a) (Λ (e b))) ^ 2) = g₀.inner x (Λ (e b)) (Λ (e b)) := by
    intro b
    have hpb := hpar (Λ (e b))
    refine hpb ▸ ?_
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [g₀.symm x (e a) (Λ (e b))]
  have hAB : (∑ a : Fin n, ∑ b : Fin n, (g₀.inner x (e a) (Λ (e b))) ^ 2)
      ≤ (n : ℝ) * r ^ 2 := by
    rw [Finset.sum_comm]
    calc (∑ b : Fin n, ∑ a : Fin n, (g₀.inner x (e a) (Λ (e b))) ^ 2)
        = ∑ b : Fin n, g₀.inner x (Λ (e b)) (Λ (e b)) :=
          Finset.sum_congr rfl (fun b _ => hParseval b)
      _ ≤ ∑ _b : Fin n, r ^ 2 := Finset.sum_le_sum (fun b _ => hper b)
      _ = (n : ℝ) * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  calc (n : ℝ) ^ 2 * ∑ a : Fin n, ∑ b : Fin n, (g₀.inner x (e a) (Λ (e b))) ^ 2
      ≤ (n : ℝ) ^ 2 * ((n : ℝ) * r ^ 2) := mul_le_mul_of_nonneg_left hAB hn_nn
    _ = (Module.finrank ℝ E : ℝ) ^ 3 * r ^ 2 := by rw [← hnE]; ring

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation
