module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.Parametric.ScalarSmulJet
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section


open DifferentialGeometry.Analysis.Sobolev

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem smul_hs_uniform (g : SmoothRiemannianMetric I M)
    (zeta : ℝ → C^∞⟮I, M; ℝ⟯) {S K : Set ℝ}
    (hK : IsCompact K) (hKS : K ⊆ S)
    (hzeta : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ ↦ (zeta p.2 : M → ℝ) p.1)
      ((Set.univ : Set M) ×ˢ S)) :
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t, t ∈ K → ∀ U : SmoothCcTensor g 0 0,
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ)
            (scalarSmul (I := I) (M := M) g 0 0 (zeta t) U)‖ ≤
          C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) U‖ := by
  classical
  obtain ⟨D, hD_nn, hD⟩ :=
    smul_jet_uniform (I := I) (M := M) g zeta hK hKS hzeta
  intro n
  obtain ⟨Cout, hCout_nn, hCout⟩ := TensorHilbert.CovariantJet.spectralNorm_le_iteratedCovGrad_sum (I := I) (M := M) g 0 n
  obtain ⟨Cin, hCin_nn, hCin⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g 0 n
  let Dsum : ℝ := ∑ j ∈ Finset.range (n + 1), D j
  have hDsum_nn : 0 ≤ Dsum := by
    exact Finset.sum_nonneg fun j _ ↦ hD_nn j
  refine ⟨Cout * Dsum * Cin, by positivity, ?_⟩
  intro t ht U
  let Jin : ℝ := ∑ j ∈ Finset.range (n + 1),
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 j U‖
  have hterm (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 j
          (scalarSmul (I := I) (M := M) g 0 0 (zeta t) U)‖ ≤
        D j * Jin := by
    have hjn : j + 1 ≤ n + 1 :=
      Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hsmall :
        (∑ l ∈ Finset.range (j + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 l U‖) ≤ Jin := by
      change
        (∑ l ∈ Finset.range (j + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 l U‖) ≤
          ∑ l ∈ Finset.range (n + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 l U‖
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hjn) (fun l _ _ ↦ norm_nonneg _)
    exact (hD t ht U j).trans
      (mul_le_mul_of_nonneg_left hsmall (hD_nn j))
  have hsum :
      (∑ j ∈ Finset.range (n + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 j
            (scalarSmul (I := I) (M := M) g 0 0 (zeta t) U)‖) ≤
        Dsum * Jin := by
    calc
      (∑ j ∈ Finset.range (n + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 j
            (scalarSmul (I := I) (M := M) g 0 0 (zeta t) U)‖) ≤
          ∑ j ∈ Finset.range (n + 1), D j * Jin := by
            exact Finset.sum_le_sum fun j hj ↦ hterm j hj
      _ = Dsum * Jin := by simp only [Dsum, Finset.sum_mul]
  have hJin : Jin ≤ Cin * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) U‖ := by
    simpa only [Jin] using hCin U
  calc
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ)
        (scalarSmul (I := I) (M := M) g 0 0 (zeta t) U)‖ ≤
        Cout * (∑ j ∈ Finset.range (n + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 0 j
            (scalarSmul (I := I) (M := M) g 0 0 (zeta t) U)‖) :=
      hCout _
    _ ≤ Cout * (Dsum * Jin) :=
      mul_le_mul_of_nonneg_left hsum hCout_nn
    _ ≤ Cout *
        (Dsum * (Cin * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) U‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hJin hDsum_nn) hCout_nn
    _ = (Cout * Dsum * Cin) *
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) U‖ := by ring

end Spectral
end Analysis
end DifferentialGeometry

end
