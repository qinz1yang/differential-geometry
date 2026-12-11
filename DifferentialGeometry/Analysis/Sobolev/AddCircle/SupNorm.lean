module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarNorm
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.LaplacianNorm
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleLaplacian
import all Mathlib.Algebra.CharZero.Defs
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
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

public section

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product

private theorem exists_norm_ccTensorToHs_add_two_le_parameter_derivatives
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ 2, ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ)
        ((parameterDerivativeCcTensor g)^[j] S)‖ ≤ B) →
      ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 2) S‖ ≤ C * B := by
  let A := appHs g 0 0 n (scalarCc g (laplacianPrincipalCoefficient g))
  let D := appHs g 0 0 n (scalarCc g (laplacianDriftCoefficient g))
  refine ⟨1 + ‖A‖ + ‖D‖, by positivity, ?_⟩
  intro S B hB hbound
  have hmul (a : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯)
      (W : SmoothCcTensor g 0 0) :
      ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (scalarSmul g 0 0 a W)‖ ≤
        ‖appHs g 0 0 n (scalarCc g a)‖ * ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) W‖ := by
    have hh := (appHs g 0 0 n (scalarCc g a)).le_opNorm
      (TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) W)
    rw [appHs_apply_ccTensorToHs, app_scalarCc] at hh
    exact hh
  have hsub (U V : SmoothCcTensor g 0 0) :
      TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (U - V) =
        TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) U - TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) V :=
    (ccToHsLin g 0 (n : ℝ)).map_sub U V
  have h0 := hbound 0 (by omega)
  have h1 := hbound 1 (by omega)
  have h2 := hbound 2 (by omega)
  simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply] at h0 h1 h2
  calc
    ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 2) S‖ =
        ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (oneMinusConnLapSmooth g 0 0 S)‖ :=
      ccTensorToHs_add_two_norm_eq_oneMinusConnLap g 0 (n : ℝ) S
    _ ≤ ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) S‖ +
        ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S)‖ := by
      rw [oneMinusConnLapSmooth, hsub]
      exact norm_sub_le _ _
    _ ≤ B + (‖A‖ * B + ‖D‖ * B) := by
      apply add_le_add h0
      rw [rawTensorConnLapSmooth_eq_principal_add_drift, TensorHilbert.CovariantJet.ccTensorToHs_add]
      exact (norm_add_le _ _).trans (add_le_add
        ((hmul _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg A)))
        ((hmul _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg D))))
    _ = _ := by ring

private theorem exists_norm_ccTensorToHs_even_le_parameter_derivatives
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ 2 * n, ‖(parameterDerivativeCcTensor g)^[j] S‖ ≤ B) →
      ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 ((2 * n : ℕ) : ℝ) S‖ ≤ C * B := by
  induction n with
  | zero =>
      obtain ⟨C, hC, hzero⟩ := TensorHilbert.CovariantJet.spectralNorm_le_iteratedCovGrad_sum g 0 0
      refine ⟨C, hC, ?_⟩
      intro S B hB hbound
      have hS : ‖S‖ ≤ B := by simpa using hbound 0 (by omega)
      have hz : ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 ((0 : ℕ) : ℝ) S‖ ≤ C * ‖S‖ := by
        simpa only [zero_add, Finset.sum_range_one,
          DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero] using hzero S
      exact hz.trans (mul_le_mul_of_nonneg_left hS hC)
  | succ n ih =>
      obtain ⟨C, hC, hnorm⟩ := ih
      obtain ⟨A, hA, hstep⟩ :=
        exists_norm_ccTensorToHs_add_two_le_parameter_derivatives g (2 * n)
      refine ⟨A * C, mul_nonneg hA hC, ?_⟩
      intro S B hB hbound
      have hhigh : ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (((2 * n : ℕ) : ℝ) + 2) S‖ ≤
          A * (C * B) := by
        apply hstep S (C * B) (mul_nonneg hC hB)
        intro j hj
        apply hnorm _ B hB
        intro k hk
        rw [← Function.iterate_add_apply]
        exact hbound (k + j) (by omega)
      have hexp : ((2 * (n + 1) : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) + 2 := by
        push_cast
        ring
      calc
        ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 ((2 * (n + 1) : ℕ) : ℝ) S‖ =
            ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (((2 * n : ℕ) : ℝ) + 2) S‖ :=
          congrArg (fun t : ℝ => ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 t S‖) hexp
        _ ≤ A * (C * B) := hhigh
        _ = (A * C) * B := by ring

private theorem scalar0_iterate_parameterDerivativeCcTensor_coe
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S : SmoothCcTensor g 0 0) (j : ℕ) (x : ℝ) :
    TensorRSField.scalar0 ((parameterDerivativeCcTensor g)^[j] S).toSection
        (x : AddCircle (1 : ℝ)) =
      iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
        (y : AddCircle (1 : ℝ))) x := by
  induction j generalizing x with
  | zero => simp only [Function.iterate_zero, id_eq, iteratedDeriv_zero]
  | succ j ih =>
      rw [Function.iterate_succ_apply', scalar0_parameterDerivativeCcTensor_coe,
        iteratedDeriv_succ]
      simp_rw [ih]

theorem exists_norm_sobolev_le_iteratedDeriv_sup_of_le_even
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {σ : ℝ} (n : ℕ) (hσ : σ ≤ ((2 * n : ℕ) : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ 2 * n, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
          (y : AddCircle (1 : ℝ))) x| ≤ B) →
      ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 σ S‖ ≤ C * B := by
  obtain ⟨C₁, hC₁, hspec⟩ := exists_norm_ccTensorToHs_even_le_parameter_derivatives g n
  obtain ⟨C₂, hC₂, hL2⟩ := SmoothCcTensor.exists_norm_le_mul_of_scalar0_bound g
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, ?_⟩
  intro S B hB hbound
  have hnorm (j : ℕ) (hj : j ≤ 2 * n) :
      ‖(parameterDerivativeCcTensor g)^[j] S‖ ≤ C₂ * B := by
    apply hL2 _ _ hB
    intro z
    have hz : z ∈ (fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Set.Ioc (0 : ℝ) 1 := by
      rw [show (fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Set.Ioc 0 1 = Set.univ by
        simpa only [zero_add] using coe_image_Ioc_eq (1 : ℝ) (0 : ℝ)]
      exact Set.mem_univ z
    obtain ⟨x, hx, rfl⟩ := hz
    rw [scalar0_iterate_parameterDerivativeCcTensor_coe]
    exact hbound j hj x ⟨hx.1.le, hx.2⟩
  calc
    ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 σ S‖ ≤ ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 ((2 * n : ℕ) : ℝ) S‖ :=
      TensorHilbert.CovariantJet.ccToHs_norm_mono g 0 hσ S
    _ ≤ C₁ * (C₂ * B) := hspec S (C₂ * B) (mul_nonneg hC₂ hB) hnorm
    _ = _ := by ring

theorem exists_norm_sub_sobolev_le_iteratedDeriv_sup_of_le_even
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {σ : ℝ} (n : ℕ) (hσ : σ ≤ ((2 * n : ℕ) : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S T : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ 2 * n, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
          (y : AddCircle (1 : ℝ))) x -
          iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 T.toSection
            (y : AddCircle (1 : ℝ))) x| ≤ B) →
      ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 σ S - TensorHilbert.CovariantJet.ccTensorToHs g 0 σ T‖ ≤ C * B := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_sobolev_le_iteratedDeriv_sup_of_le_even g n hσ
  refine ⟨C, hC, ?_⟩
  intro S T B hB hST
  have hsub : TensorHilbert.CovariantJet.ccTensorToHs g 0 σ (S - T) =
      TensorHilbert.CovariantJet.ccTensorToHs g 0 σ S - TensorHilbert.CovariantJet.ccTensorToHs g 0 σ T :=
    (ccToHsLin g 0 σ).map_sub S T
  rw [← hsub]
  apply hbound _ _ hB
  intro j hj x hx
  have hS : ContDiff ℝ ∞ (fun y : ℝ => TensorRSField.scalar0 S.toSection
      (y : AddCircle (1 : ℝ))) :=
    contMDiff_iff_contDiff.mp ((TensorRSField.scalar0_smooth S.toSection).comp contMDiff_coe)
  have hT : ContDiff ℝ ∞ (fun y : ℝ => TensorRSField.scalar0 T.toSection
      (y : AddCircle (1 : ℝ))) :=
    contMDiff_iff_contDiff.mp ((TensorRSField.scalar0_smooth T.toSection).comp contMDiff_coe)
  simp only [SmoothCcTensor.toSection_sub, TensorRSField.scalar0_sub, Pi.sub_apply]
  rw [iteratedDeriv_fun_sub (hS.of_le (by exact_mod_cast le_top)).contDiffAt
    (hT.of_le (by exact_mod_cast le_top)).contDiffAt]
  exact hST j hj x hx
theorem exists_norm_sobolev_le_iteratedDeriv_sup
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (σ : ℝ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ m, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
          (y : AddCircle (1 : ℝ))) x| ≤ B) →
      ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 σ S‖ ≤ C * B := by
  obtain ⟨n, hn⟩ := exists_nat_ge (σ / 2)
  have hσ : σ ≤ ((2 * n : ℕ) : ℝ) := by
    push_cast
    linarith
  exact ⟨2 * n, exists_norm_sobolev_le_iteratedDeriv_sup_of_le_even g n hσ⟩

theorem exists_norm_sub_sobolev_le_iteratedDeriv_sup
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (σ : ℝ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (S T : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ m, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
          (y : AddCircle (1 : ℝ))) x -
          iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 T.toSection
            (y : AddCircle (1 : ℝ))) x| ≤ B) →
      ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 σ S - TensorHilbert.CovariantJet.ccTensorToHs g 0 σ T‖ ≤ C * B := by
  obtain ⟨n, hn⟩ := exists_nat_ge (σ / 2)
  have hσ : σ ≤ ((2 * n : ℕ) : ℝ) := by
    push_cast
    linarith
  exact ⟨2 * n, exists_norm_sub_sobolev_le_iteratedDeriv_sup_of_le_even g n hσ⟩

end AddCircle

end
