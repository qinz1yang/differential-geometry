module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.TameBound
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
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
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
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_tame_bound_scalarLaplacianDifference
    (q h : SmoothRiemannianMetric I M)
    (k : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      h.inner y v w = q.inner y v w + k y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hsmall :
      DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound
        (I := I) q k δ)
    (hδ_le : δ ≤ (1 : ℝ) / 4) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : SmoothCcTensor q 0 0,
      2 * Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
          (scalarLapDiffCc (I := I) q h U).toFun ≤
        ((5 : ℝ) / 3) *
            ‖CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((n + 1 : ℕ) : ℝ) U‖ ^ 2 +
          C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (n : ℝ) U‖ ^ 2 := by
  classical
  obtain ⟨Clap, hClap_nn, hlap⟩ :=
    cc_lap_pair (I := I) (M := M) q h k htie hδ_lt hδ_nn hsmall n
  obtain ⟨Cgap, hCgap_nn, hgap⟩ :=
    cc_dirichlet_gap (I := I) (M := M) q 0 n
  obtain ⟨Clo, hClo_nn, hlo⟩ := CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) q 0 n
  obtain ⟨Chi, hChi_nn, hhi⟩ := CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) q 0 (n + 1)
  let P : ℝ := Clap * Clo * Chi
  refine ⟨((2 : ℝ) / 3) * Cgap + P ^ 2, by positivity, ?_⟩
  intro U
  let A : SmoothCcTensor q 0 0 := scalarLapDiffCc (I := I) q h U
  let Jlo : ℝ :=
    ∑ j ∈ Finset.range (n + 1), ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 j U‖
  let Jhi : ℝ :=
    ∑ j ∈ Finset.range (n + 2), ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 j U‖
  let Hlo : ℝ := ‖CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (n : ℝ) U‖
  let Hhi : ℝ := ‖CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((n + 1 : ℕ) : ℝ) U‖
  have hcastNorm :
      ‖SmoothCcTensor.toL2
          (Calculus.CovariantDerivative.BilinearLeibniz.castCcTensorRank (I := I) (M := M) q 0
            (by omega : 0 + (n + 1) = 1 + n)
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 (n + 1) U))‖ =
        ‖SmoothCcTensor.toL2
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 (n + 1) U)‖ := by
    rw [SmoothCcTensor.norm_toL2, SmoothCcTensor.norm_toL2,
      Calculus.CovariantDerivative.BilinearLeibniz.DiffBilinOp.norm_castCcTensorRank]
  have hcoef : δ / (1 - δ) ≤ (1 : ℝ) / 3 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - δ)]
    nlinarith only [hδ_le]
  have hlapU :
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun A.toFun ≤
        ((1 : ℝ) / 3) *
            ‖SmoothCcTensor.toL2
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 (n + 1) U)‖ ^ 2 +
          Clap * (Jlo * Jhi) := by
    have h := hlap U
    rw [hcastNorm] at h
    have hle : (δ / (1 - δ)) *
        ‖SmoothCcTensor.toL2
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 (n + 1) U)‖ ^ 2 ≤
        ((1 : ℝ) / 3) *
          ‖SmoothCcTensor.toL2
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 (n + 1) U)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    calc
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun A.toFun ≤
          (δ / (1 - δ)) *
              ‖SmoothCcTensor.toL2
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 (n + 1) U)‖ ^ 2 +
            Clap * (Jlo * Jhi) := by
        simpa only [A, Jlo, Jhi] using h
      _ ≤ ((1 : ℝ) / 3) *
              ‖SmoothCcTensor.toL2
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 (n + 1) U)‖ ^ 2 +
            Clap * (Jlo * Jhi) := by linarith
  have hgapU :
      ‖SmoothCcTensor.toL2
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 (n + 1) U)‖ ^ 2 ≤
        Hhi ^ 2 + Cgap * Hlo ^ 2 := by
    have hn : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
    dsimp only [Hhi, Hlo]
    rw [hn]
    exact hgap U
  have hloU : Jlo ≤ Clo * Hlo := by
    simpa only [Jlo, Hlo] using hlo U
  have hhiU : Jhi ≤ Chi * Hhi := by
    have h := hhi U
    simpa only [Jhi, Hhi, show n + 1 + 1 = n + 2 by omega] using h
  have hJlo_nn : 0 ≤ Jlo := by
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hJhi_nn : 0 ≤ Jhi := by
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hHlo_nn : 0 ≤ Hlo := norm_nonneg _
  have hHhi_nn : 0 ≤ Hhi := norm_nonneg _
  have hprod : Jlo * Jhi ≤ (Clo * Hlo) * (Chi * Hhi) :=
    mul_le_mul hloU hhiU hJhi_nn (mul_nonneg hClo_nn hHlo_nn)
  have hrem : Clap * (Jlo * Jhi) ≤ P * Hlo * Hhi := by
    calc
      Clap * (Jlo * Jhi) ≤ Clap * ((Clo * Hlo) * (Chi * Hhi)) :=
        mul_le_mul_of_nonneg_left hprod hClap_nn
      _ = P * Hlo * Hhi := by simp only [P]; ring
  have hyoung :
      2 * (Clap * (Jlo * Jhi)) ≤ Hhi ^ 2 + P ^ 2 * Hlo ^ 2 := by
    have hsquare : 0 ≤ (Hhi - P * Hlo) ^ 2 := sq_nonneg _
    nlinarith [hrem]
  have hmain :
      2 * Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun A.toFun ≤
        ((5 : ℝ) / 3) * Hhi ^ 2 +
          (((2 : ℝ) / 3) * Cgap + P ^ 2) * Hlo ^ 2 := by
    nlinarith [hlapU, hgapU, hyoung]
  simpa only [A, Hhi, Hlo] using hmain

theorem exists_tame_bound_of_laplacianPair_le
    {alpha : Type*}
    (q : SmoothRiemannianMetric I M)
    (h : alpha → SmoothRiemannianMetric I M) (A : Set alpha)
    (n : ℕ) (Clap : ℝ) (hClap_nn : 0 ≤ Clap)
    (hlap : ∀ t, t ∈ A → ∀ U : SmoothCcTensor q 0 0,
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
          (scalarLapDiffCc (I := I) q (h t) U).toFun ≤
        ((1 : ℝ) / 3) *
            ‖SmoothCcTensor.toL2
              (Calculus.CovariantDerivative.BilinearLeibniz.castCcTensorRank (I := I) (M := M) q 0
                (by omega : 0 + (n + 1) = 1 + n)
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 (n + 1) U))‖ ^ 2 +
          Clap * ((∑ j ∈ Finset.range (n + 1),
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 j U‖) *
            (∑ j ∈ Finset.range (n + 2),
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 j U‖))) :
    ∃ Cmid : ℝ, 0 ≤ Cmid ∧
      ∀ t, t ∈ A → ∀ U : SmoothCcTensor q 0 0,
        2 * Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) q 0 0
            (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun
            (scalarLapDiffCc (I := I) q (h t) U).toFun ≤
          ((5 : ℝ) / 3) *
              ‖CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((n + 1 : ℕ) : ℝ) U‖ ^ 2 +
            Cmid * ‖CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (n : ℝ) U‖ ^ 2 := by
  classical
  obtain ⟨Cgap, hCgap_nn, hgap⟩ :=
    cc_dirichlet_gap (I := I) (M := M) q 0 n
  obtain ⟨Clo, hClo_nn, hlo⟩ := CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) q 0 n
  obtain ⟨Chi, hChi_nn, hhi⟩ := CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) q 0 (n + 1)
  let Pcoef : ℝ := Clap * Clo * Chi
  refine ⟨((2 : ℝ) / 3) * Cgap + Pcoef ^ 2,
    add_nonneg (mul_nonneg (by norm_num) hCgap_nn) (sq_nonneg Pcoef), ?_⟩
  intro t ht U
  let L : SmoothCcTensor q 0 0 := scalarLapDiffCc (I := I) q (h t) U
  let Jlo : ℝ :=
    ∑ j ∈ Finset.range (n + 1), ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 j U‖
  let Jhi : ℝ :=
    ∑ j ∈ Finset.range (n + 2), ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 j U‖
  let Hlo : ℝ := ‖CovariantJet.ccTensorToHs (I := I) (M := M) q 0 (n : ℝ) U‖
  let Hhi : ℝ := ‖CovariantJet.ccTensorToHs (I := I) (M := M) q 0 ((n + 1 : ℕ) : ℝ) U‖
  have hlapU :
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun L.toFun ≤
        ((1 : ℝ) / 3) *
            ‖SmoothCcTensor.toL2
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 (n + 1) U)‖ ^ 2 +
          Clap * (Jlo * Jhi) := by
    have hmain := hlap t ht U
    rw [show
      ‖SmoothCcTensor.toL2
          (Calculus.CovariantDerivative.BilinearLeibniz.castCcTensorRank (I := I) (M := M) q 0
            (by omega : 0 + (n + 1) = 1 + n)
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 (n + 1) U))‖ =
        ‖SmoothCcTensor.toL2
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 (n + 1) U)‖ by
      rw [SmoothCcTensor.norm_toL2, SmoothCcTensor.norm_toL2,
        Calculus.CovariantDerivative.BilinearLeibniz.DiffBilinOp.norm_castCcTensorRank]] at hmain
    simpa only [L, Jlo, Jhi] using hmain
  have hgapU :
      ‖SmoothCcTensor.toL2
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) q 0 0 (n + 1) U)‖ ^ 2 ≤
        Hhi ^ 2 + Cgap * Hlo ^ 2 := by
    have hn : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
    dsimp only [Hhi, Hlo]
    rw [hn]
    exact hgap U
  have hloU : Jlo ≤ Clo * Hlo := by
    simpa only [Jlo, Hlo] using hlo U
  have hhiU : Jhi ≤ Chi * Hhi := by
    have hmain := hhi U
    simpa only [Jhi, Hhi, show n + 1 + 1 = n + 2 by omega] using hmain
  have hJlo_nn : 0 ≤ Jlo := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hJhi_nn : 0 ≤ Jhi := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hHlo_nn : 0 ≤ Hlo := norm_nonneg _
  have hprod : Jlo * Jhi ≤ (Clo * Hlo) * (Chi * Hhi) :=
    mul_le_mul hloU hhiU hJhi_nn (mul_nonneg hClo_nn hHlo_nn)
  have hrem : Clap * (Jlo * Jhi) ≤ Pcoef * Hlo * Hhi := by
    calc
      Clap * (Jlo * Jhi) ≤ Clap * ((Clo * Hlo) * (Chi * Hhi)) :=
        mul_le_mul_of_nonneg_left hprod hClap_nn
      _ = Pcoef * Hlo * Hhi := by simp only [Pcoef]; ring
  have hyoung :
      2 * (Clap * (Jlo * Jhi)) ≤ Hhi ^ 2 + Pcoef ^ 2 * Hlo ^ 2 := by
    nlinarith only [hrem, sq_nonneg (Hhi - Pcoef * Hlo)]
  have hmain :
      2 * Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) q 0 0
          (oneMinusConnLapSmoothIter (I := I) q 0 0 n U).toFun L.toFun ≤
        ((5 : ℝ) / 3) * Hhi ^ 2 +
          (((2 : ℝ) / 3) * Cgap + Pcoef ^ 2) * Hlo ^ 2 := by
    nlinarith only [hlapU, hgapU, hyoung]
  simpa only [L, Hhi, Hlo] using hmain

end DifferentialGeometry.Analysis.Elliptic

end
