module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.ResolventFactorization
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
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.TensorMetric
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral.DeTurck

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
    metricComparisonDifferenceEndomorphism (I := I) g₀ ga x - metricComparisonDifferenceEndomorphism (I := I) g₀ gb x with hΛ
  obtain ⟨n, e, hn, horth, hpar, hrepr⟩ :=
    exists_orthonormal_frame_riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
  have hnE : (n : ℝ) = (Module.finrank ℝ E : ℝ) := by rw [hn]; rfl
  have hsec : (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ ga
        - deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ gb).toSection x =
      (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ ga).toSection x
        - (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ gb).toSection x := by
    rw [SmoothCcTensor.toSection_sub]; rfl
  rw [hsec]
  rw [riemannianFiberNormSq_eq_sum_componentRS_sq (I := I) (M := M) g₀ x 4 2 e hrepr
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
    have hΛb : Λ (e b) = metricComparisonDifferenceEndomorphism (I := I) g₀ ga x (e b)
        - metricComparisonDifferenceEndomorphism (I := I) g₀ gb x (e b) := by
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

end DifferentialGeometry.Geometry.Curvature
