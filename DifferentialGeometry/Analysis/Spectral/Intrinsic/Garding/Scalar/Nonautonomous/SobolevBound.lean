module

public import DifferentialGeometry.Analysis.Elliptic.LaplacianDifference.Continuity
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private noncomputable def SobolevBound.lapDiffCcLin
    (q h : SmoothRiemannianMetric I M) :
    SmoothCcTensor q 0 0 →ₗ[ℝ] SmoothCcTensor q 0 0 where
  toFun := scalarLapDiffCc (I := I) q h
  map_add' := scalarLapDiff_add (I := I) (M := M) q h
  map_smul' := scalarLapDiff_smul (I := I) (M := M) q h

theorem lapDiff_hs_uniform
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular) ∧
      ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ s ∈ Set.Icc (0 : ℝ) tau,
          ∀ U : SmoothCcTensor (g_fam (T : ℝ)) 0 0,
            ‖ccTensorToHs (I := I) (M := M) (g_fam (T : ℝ)) 0 (m : ℝ)
                (scalarLapDiffCc (I := I) (g_fam (T : ℝ))
                  (g_fam ((T : ℝ) - s)) U)‖ ≤
              C * ‖ccTensorToHs (I := I) (M := M) (g_fam (T : ℝ)) 0
                ((m + 2 : ℕ) : ℝ) U‖ := by
  classical
  obtain ⟨tau, htau, htau_one, hshort⟩ :=
    lapDiff_short (I := I) (M := M) g_fam hG T
  have hreg : ∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular :=
    fun s hs => (hshort s hs).1
  refine ⟨tau, htau, htau_one, hreg, fun m => ?_⟩
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_bound_norm_lapDiffHs_on_Icc (I := I) (M := M) g_fam hG T hreg m
  refine ⟨C, hC_nn, ?_⟩
  intro s hs U
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  have hbound := hC s hs
  have hnorm :
      ‖ccTensorToHs (I := I) (M := M) q 0 (m : ℝ)
          (scalarLapDiffCc (I := I) q (g_fam ((T : ℝ) - s)) U)‖ =
        ‖lapDiffHs (I := I) (M := M) q (g_fam ((T : ℝ) - s)) m
          (ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) U)‖ := by
    rw [lapDiffHs_apply_ccTensorToHs]
  rw [hnorm]
  calc
    ‖lapDiffHs (I := I) (M := M) q (g_fam ((T : ℝ) - s)) m
        (ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) U)‖ ≤
        ‖lapDiffHs (I := I) (M := M) q (g_fam ((T : ℝ) - s)) m‖ *
          ‖ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) U‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) U‖ :=
      mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
    _ = C * ‖ccTensorToHs (I := I) (M := M) q 0 ((m + 2 : ℕ) : ℝ) U‖ := by
      rw [show ((m : ℝ) + 2) = ((m + 2 : ℕ) : ℝ) by norm_num]

theorem exists_uniform_lapDiffHs_apply_ccTensorToHs
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular) ∧
      ∀ m s, s ∈ Set.Icc (0 : ℝ) tau →
        ∀ U : SmoothCcTensor (g_fam (T : ℝ)) 0 0,
          lapDiffHs (I := I) (M := M) (g_fam (T : ℝ))
              (g_fam ((T : ℝ) - s)) m
              (ccTensorToHs (I := I) (M := M) (g_fam (T : ℝ)) 0
                ((m : ℝ) + 2) U) =
            ccTensorToHs (I := I) (M := M) (g_fam (T : ℝ)) 0 (m : ℝ)
              (scalarLapDiffCc (I := I) (g_fam (T : ℝ))
                (g_fam ((T : ℝ) - s)) U) := by
  obtain ⟨tau, htau, htau_one, hreg, _hbound⟩ :=
    lapDiff_hs_uniform (I := I) (M := M) g_fam hG T
  refine ⟨tau, htau, htau_one, hreg, ?_⟩
  intro m s _hs U
  exact lapDiffHs_apply_ccTensorToHs (I := I) (M := M)
    (g_fam (T : ℝ)) (g_fam ((T : ℝ) - s)) m U

theorem lapDiffHs_norm
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular) ∧
      ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ s ∈ Set.Icc (0 : ℝ) tau,
          ‖lapDiffHs (I := I) (M := M) (g_fam (T : ℝ))
            (g_fam ((T : ℝ) - s)) m‖ ≤ C := by
  classical
  obtain ⟨tau, htau, htau_one, hreg, hbound⟩ :=
    lapDiff_hs_uniform (I := I) (M := M) g_fam hG T
  refine ⟨tau, htau, htau_one, hreg, fun m ↦ ?_⟩
  obtain ⟨C, hC_nn, hC⟩ := hbound m
  refine ⟨C, hC_nn, ?_⟩
  intro s hs
  let q : SmoothRiemannianMetric I M := g_fam (T : ℝ)
  let h : SmoothRiemannianMetric I M := g_fam ((T : ℝ) - s)
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) q 0 ((m : ℝ) + 2)) :=
    ccToHsLin_dense (I := I) (M := M) q 0 (by positivity)
  unfold lapDiffHs
  apply LinearMap.opNorm_extendOfNorm_le hdense hC_nn
  intro W
  change
    ‖ccTensorToHs (I := I) (M := M) q 0 (m : ℝ)
        (scalarLapDiffCc (I := I) q h W)‖ ≤
      C * ‖ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) W‖
  rw [show ((m : ℝ) + 2) = ((m + 2 : ℕ) : ℝ) by norm_num]
  simpa only [q, h] using hC s hs W

theorem lapDiffHs_small
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (T : ℝ),
      ‖lapDiffHs (I := I) (M := M) (g_fam (T : ℝ))
        (g_fam t) m‖ < ε := by
  have h := tendsto_norm_laplacianDifference_zero (I := I) (M := M) g_fam hG T m
  exact (tendsto_order.1 h).2 ε hε

theorem lapDiffHs_tendsto
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) (m : ℕ) :
    Tendsto
      (fun t : ℝ => lapDiffHs (I := I) (M := M) (g_fam (T : ℝ))
        (g_fam t) m)
      (𝓝 (T : ℝ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_norm_laplacianDifference_zero (I := I) (M := M) g_fam hG T m

theorem lapHs_inc
    (q h : SmoothRiemannianMetric I M) {n m : ℕ} (hnm : n ≤ m) :
    (tensorHsInclusion (I := I) (M := M)
        (g := q) (r := 0) (s := 0)
        (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))).comp
      (lapDiffHs (I := I) (M := M) q h m) =
    (lapDiffHs (I := I) (M := M) q h n).comp
      (tensorHsInclusion (I := I) (M := M)
        (g := q) (r := 0) (s := 0)
        (by exact_mod_cast Nat.add_le_add_right hnm 2 :
          (n : ℝ) + 2 ≤ (m : ℝ) + 2)) := by
  classical
  have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have hnmR2 : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by
    exact_mod_cast Nat.add_le_add_right hnm 2
  let L :=
    (tensorHsInclusion (I := I) (M := M)
        (g := q) (r := 0) (s := 0) hnmR).comp
      (lapDiffHs (I := I) (M := M) q h m)
  let R :=
    (lapDiffHs (I := I) (M := M) q h n).comp
      (tensorHsInclusion (I := I) (M := M)
        (g := q) (r := 0) (s := 0) hnmR2)
  change L = R
  apply ContinuousLinearMap.ext
  intro v
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) q 0 ((m : ℝ) + 2)) :=
    ccToHsLin_dense (I := I) (M := M) q 0 (by positivity)
  have heq :
      L ∘ ccToHsLin (I := I) (M := M) q 0 ((m : ℝ) + 2) =
        R ∘ ccToHsLin (I := I) (M := M) q 0 ((m : ℝ) + 2) := by
    funext U
    change
      tensorHsInclusion (I := I) (M := M)
          (g := q) (r := 0) (s := 0) hnmR
          (lapDiffHs (I := I) (M := M) q h m
            (ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) U)) =
        lapDiffHs (I := I) (M := M) q h n
          (tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) hnmR2
            (ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) U))
    rw [lapDiffHs_apply_ccTensorToHs (I := I) (M := M)]
    have hin :
        tensorHsInclusion (I := I) (M := M)
            (g := q) (r := 0) (s := 0) hnmR2
            (ccTensorToHs (I := I) (M := M) q 0 ((m : ℝ) + 2) U) =
          ccTensorToHs (I := I) (M := M) q 0 ((n : ℝ) + 2) U := by
      apply TensorHs.ext
      funext i
      simp only [tensorHsInclusion_coeff_apply, ccTensorToHs_coeff]
    rw [hin, lapDiffHs_apply_ccTensorToHs (I := I) (M := M)]
    apply TensorHs.ext
    funext i
    simp only [tensorHsInclusion_coeff_apply, ccTensorToHs_coeff]
  have hfun := hdense.equalizer L.continuous R.continuous heq
  exact congr_fun hfun v

theorem lapDiffHs_inc
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (T : D.RegularTime) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) tau, (T : ℝ) - s ∈ D.regular) ∧
      ∀ {n m : ℕ} (hnm : n ≤ m) s, s ∈ Set.Icc (0 : ℝ) tau →
        (tensorHsInclusion (I := I) (M := M)
            (g := g_fam (T : ℝ)) (r := 0) (s := 0)
            (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))).comp
          (lapDiffHs (I := I) (M := M) (g_fam (T : ℝ))
            (g_fam ((T : ℝ) - s)) m) =
        (lapDiffHs (I := I) (M := M) (g_fam (T : ℝ))
            (g_fam ((T : ℝ) - s)) n).comp
          (tensorHsInclusion (I := I) (M := M)
            (g := g_fam (T : ℝ)) (r := 0) (s := 0)
            (by exact_mod_cast Nat.add_le_add_right hnm 2 :
              (n : ℝ) + 2 ≤ (m : ℝ) + 2)) := by
  obtain ⟨tau, htau, htau_one, hreg, _hcore⟩ :=
    exists_uniform_lapDiffHs_apply_ccTensorToHs (I := I) (M := M) g_fam hG T
  refine ⟨tau, htau, htau_one, hreg, ?_⟩
  intro n m hnm s _hs
  exact lapHs_inc (I := I) (M := M)
    (g_fam (T : ℝ)) (g_fam ((T : ℝ) - s)) hnm

end DifferentialGeometry.Analysis.Spectral

end
