module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.Parametric
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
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
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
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
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.Analysis.Integration.L2.Pairing
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]


theorem exists_absorption_bound_scalarMul
    (q : SmoothRiemannianMetric I M)
    (ζ : ℝ → C^∞⟮I, M; ℝ⟯) {R K : Set ℝ}
    (hK : IsCompact K) (hKR : K ⊆ R)
    (hζ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => (ζ p.2 : M → ℝ) p.1)
      ((Set.univ : Set M) ×ˢ R)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t, t ∈ K →
        ∀ U : Integration.L2.SmoothSections.SmoothCcTensor q 0 0,
          2 * tensorL2Inner (I := I) (M := M) q 0 0
              (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
              (scalarSmul (I := I) (M := M) q 0 0 (ζ t) U).toFun ≤
            ((1 : ℝ) / 4) *
                ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((n + 1 : ℕ) : ℝ) U‖ ^ 2 +
              C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (n : ℝ) U‖ ^ 2 := by
  classical
  obtain ⟨P, hP_nn, hpair⟩ :=
    iterL_smul_uniform (I := I) (M := M) q n ζ hK hKR hζ
  obtain ⟨Clo, hClo_nn, hlo⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) q 0 n
  obtain ⟨Chi, hChi_nn, hhi⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) q 0 (n + 1)
  let Q : ℝ := P * Chi * Clo
  have hQ_nn : 0 ≤ Q := by
    dsimp only [Q]
    positivity
  refine ⟨4 * Q ^ 2, by positivity, ?_⟩
  intro t ht U
  let A : Integration.L2.SmoothSections.SmoothCcTensor q 0 0 :=
    scalarSmul (I := I) (M := M) q 0 0 (ζ t) U
  let Jhi : ℝ :=
    ∑ j ∈ Finset.range (n + 2),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 j U‖
  let Jlo : ℝ :=
    ∑ j ∈ Finset.range (n + 1),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 j U‖
  let Hhi : ℝ :=
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((n + 1 : ℕ) : ℝ) U‖
  let Hlo : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (n : ℝ) U‖
  have hpairU :
      |tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun A.toFun| ≤
        P * (Jhi * Jlo) := by
    simpa only [A, Jhi, Jlo] using hpair t ht U
  have hhiU : Jhi ≤ Chi * Hhi := by
    have h := hhi U
    simpa only [Jhi, Hhi, show n + 1 + 1 = n + 2 by omega] using h
  have hloU : Jlo ≤ Clo * Hlo := by
    simpa only [Jlo, Hlo] using hlo U
  have hJhi_nn : 0 ≤ Jhi := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hJlo_nn : 0 ≤ Jlo := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hHhi_nn : 0 ≤ Hhi := norm_nonneg _
  have hHlo_nn : 0 ≤ Hlo := norm_nonneg _
  have hprod : Jhi * Jlo ≤ (Chi * Hhi) * (Clo * Hlo) :=
    mul_le_mul hhiU hloU hJlo_nn (mul_nonneg hChi_nn hHhi_nn)
  have hrem :
      |tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun A.toFun| ≤
        Q * Hhi * Hlo := by
    calc
      |tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun A.toFun| ≤
          P * (Jhi * Jlo) := hpairU
      _ ≤ P * ((Chi * Hhi) * (Clo * Hlo)) :=
        mul_le_mul_of_nonneg_left hprod hP_nn
      _ = Q * Hhi * Hlo := by simp only [Q]; ring
  have hsquare : 0 ≤ (Hhi - 4 * Q * Hlo) ^ 2 := sq_nonneg _
  have hsmooth :
      2 * tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun A.toFun ≤
        ((1 : ℝ) / 4) * Hhi ^ 2 + (4 * Q ^ 2) * Hlo ^ 2 := by
    nlinarith [le_abs_self (tensorL2Inner (I := I) (M := M) q 0 0
      (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun A.toFun)]
  simpa only [A, Hhi, Hlo] using hsmooth

end Sobolev
end Analysis
end DifferentialGeometry
