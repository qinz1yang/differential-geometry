module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_convexPerturbation_covariantJetNormSq_le
    (g : SmoothRiemannianMetric I M) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T T' : SmoothCcTensor g 0 2) (R : ℝ), 0 ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (n : ℝ) T‖ ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (n : ℝ) T'‖ ≤ R →
        ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
          (∑ j ∈ Finset.range (n + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
              (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.convexPerturbation (I := I) g T T' s)‖ ^ 2) ≤
            (C * R) ^ 2 := by
  classical
  obtain ⟨C, hC, hjet⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g 2 n
  refine ⟨C, hC, ?_⟩
  intro T T' R hR hT hT' s hs
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := by linarith
  have hpath :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (n : ℝ)
          (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.convexPerturbation (I := I) g T T' s)‖ ≤ R := by
    rw [show DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.convexPerturbation (I := I) g T T' s =
        (1 - s) • T' + s • T from rfl,
      TensorHilbert.CovariantJet.ccTensorToHs_add, TensorHilbert.CovariantJet.ccTensorToHs_smul, TensorHilbert.CovariantJet.ccTensorToHs_smul]
    calc
      ‖(1 - s) • TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (n : ℝ) T' +
          s • TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (n : ℝ) T‖
          ≤ ‖(1 - s) • TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (n : ℝ) T'‖ +
            ‖s • TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (n : ℝ) T‖ :=
            norm_add_le _ _
      _ = (1 - s) * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (n : ℝ) T'‖ +
            s * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (n : ℝ) T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
        add_le_add (mul_le_mul_of_nonneg_left hT' h1ms)
          (mul_le_mul_of_nonneg_left hT hs0)
      _ = R := by ring
  have hsum : (∑ j ∈ Finset.range (n + 1),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
        (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.convexPerturbation (I := I) g T T' s)‖) ≤ C * R := by
    exact (hjet (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.convexPerturbation (I := I) g T T' s)).trans
      (mul_le_mul_of_nonneg_left hpath hC)
  exact (Finset.sum_sq_le_sq_sum_of_nonneg
    (fun j _ ↦ norm_nonneg
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
        (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.convexPerturbation (I := I) g T T' s)))).trans
    (pow_le_pow_left₀
      (Finset.sum_nonneg fun j _ ↦ norm_nonneg
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
          (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.convexPerturbation (I := I) g T T' s)))
      hsum 2)


end DifferentialGeometry.Analysis.Sobolev

end
