module

public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.RankZeroInner
public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.Pointwise
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.MinMax
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (norm_eq_sqrt_tensorInnerPointwise
  riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise)
open DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.Spectral

open scoped ContDiff _root_.Manifold _root_.Topology BigOperators
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private theorem grad_jet_norm
    (g : SmoothRiemannianMetric I M) (s j : ℕ) (T : SmoothCcTensor g 0 s) :
    ‖iteratedCovGrad (I := I) g 0 (s + 1) j
        (covGrad (I := I) (M := M) g 0 s T)‖ =
      ‖iteratedCovGrad (I := I) g 0 s (j + 1) T‖ := by
  have hsq :
      ‖iteratedCovGrad (I := I) g 0 (s + 1) j
          (covGrad (I := I) (M := M) g 0 s T)‖ ^ 2 =
        ‖iteratedCovGrad (I := I) g 0 s (j + 1) T‖ ^ 2 := by
    rw [← DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm
        (I := I) (M := M) g
        (iteratedCovGrad (I := I) g 0 (s + 1) j
          (covGrad (I := I) (M := M) g 0 s T)),
      ← DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm
        (I := I) (M := M) g (iteratedCovGrad (I := I) g 0 s (j + 1) T),
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq
        (I := I) (M := M) g ((s + 1) + j)
        (iteratedCovGrad (I := I) g 0 (s + 1) j
          (covGrad (I := I) (M := M) g 0 s T)),
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq
        (I := I) (M := M) g (s + (j + 1))
        (iteratedCovGrad (I := I) g 0 s (j + 1) T)]
    refine MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall (fun x => ?_))
    exact Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db
      (I := I) (M := M) g 0 s j T x
  nlinarith [norm_nonneg
    (iteratedCovGrad (I := I) g 0 (s + 1) j
      (covGrad (I := I) (M := M) g 0 s T)),
    norm_nonneg (iteratedCovGrad (I := I) g 0 s (j + 1) T)]

theorem hsC0_fiber_sq
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : SmoothCcTensor g 0 s) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 0 s x (T.toSection x) ≤
        C ^ 2 * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s
          ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) T‖ ^ 2 := by
  simpa only using
    exists_riemannian_fiber_norm_sq_le_sobolev_norm_sq (I := I) (M := M) g s
      (Module.finrank ℝ E / 2 + 1) le_rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem scalar0_fiber_sq
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 0) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 0 x (T.toSection x) =
      TensorRSField.scalar0 T.toSection x ^ 2 := by
  let A := TensorRSField.rs0 (n := (∞ : WithTop ℕ∞)) T.toSection
  have hTx : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toTensorRSSpace (A x) = T.toSection x := by
    rw [← Tensor0SField.toRS0_eq (n := (∞ : WithTop ℕ∞)) A x]
    have hfield : A.toTensorRSField (∞ : WithTop ℕ∞) = T.toSection := by
      dsimp only [A]
      exact TensorRSField.toRS0_rs0
        (n := (∞ : WithTop ℕ∞)) T.toSection
    exact DFunLike.congr_fun hfield x
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise, ← hTx,
    inner_toRS0_zero (I := I) (M := M) g x]
  have hscalar :
      (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x) (A x) =
      TensorRSField.scalar0 T.toSection x := by
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.evalScalar_apply]
    rfl
  rw [hscalar, pow_two]

theorem scalar0_abs_le_hs
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : SmoothCcTensor g 0 0) (x : M),
      |TensorRSField.scalar0 T.toSection x| ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0
          ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) T‖ := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_riemannian_fiber_norm_sq_le_sobolev_norm_sq (I := I) (M := M) g 0
      (Module.finrank ℝ E / 2 + 1) le_rfl
  refine ⟨C, hC, ?_⟩
  intro T x
  have hsq :
      TensorRSField.scalar0 T.toSection x ^ 2 ≤
        (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0
          ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) T‖) ^ 2 := by
    rw [← scalar0_fiber_sq (I := I) (M := M) g T x]
    calc
      riemannianFiberNormSq (I := I) (M := M) g 0 0 x (T.toSection x)
          ≤ C ^ 2 * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0
              ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) T‖ ^ 2 := hbound T x
      _ = (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0
              ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) T‖) ^ 2 := by
        ring
  exact abs_le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg _))

theorem hs2_fiber_sq
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : SmoothCcTensor g 0 s) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 0 s x (T.toSection x) ≤
        C ^ 2 * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (2 : ℝ) T‖ ^ 2 := by
  have hk : Module.finrank ℝ E / 2 + 1 ≤ 2 := by
    rw [hDim]
  simpa only [Nat.cast_ofNat] using
    exists_riemannian_fiber_norm_sq_le_sobolev_norm_sq (I := I) (M := M) g s 2 hk

theorem hs2_low2
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : SmoothCcTensor g 0 s,
      ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 s j T‖ ^ 2 ≤
        (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (2 : ℝ) T‖) ^ 2 := by
  obtain ⟨C, hC, hjet⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g s 2
  refine ⟨C, hC, ?_⟩
  intro T
  have hsum : ∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 0 s j T‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (2 : ℝ) T‖ := by
    simpa using hjet T
  exact (Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)).trans
    (pow_le_pow_left₀
      (Finset.sum_nonneg (fun j _ => norm_nonneg _)) hsum 2)

theorem hs_grad_low2
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : SmoothCcTensor g 0 s,
      (∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s T).toSection x) ≤
          (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s
            ((Module.finrank ℝ E / 2 + 2 : ℕ) : ℝ) T‖) ^ 2) ∧
      (∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖iteratedCovGrad (I := I) g 0 (s + 1) j
            (covGrad (I := I) (M := M) g 0 s T)‖ ^ 2) ≤
        (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s
          ((Module.finrank ℝ E / 2 + 2 : ℕ) : ℝ) T‖) ^ 2 := by
  classical
  obtain ⟨Cpt, hCpt, hpt⟩ :=
    exists_riemannian_fiber_norm_sq_le_sobolev_norm_sq (I := I) (M := M) g (s + 1)
      (Module.finrank ℝ E / 2 + 1) le_rfl
  obtain ⟨Cgrad, hCgrad, hgrad⟩ :=
    ccGrad_le (I := I) (M := M) g s 1 (Module.finrank ℝ E / 2 + 1)
  obtain ⟨Cjet, hCjet, hjet⟩ :=
    TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g s (Module.finrank ℝ E / 2 + 2)
  let C : ℝ := max (Cpt * Cgrad) Cjet + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCptC : Cpt * Cgrad ≤ C := by dsimp [C]; nlinarith [le_max_left (Cpt * Cgrad) Cjet]
  have hCjetC : Cjet ≤ C := by dsimp [C]; nlinarith [le_max_right (Cpt * Cgrad) Cjet]
  refine ⟨C, hC, ?_⟩
  intro T
  let N : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s
    ((Module.finrank ℝ E / 2 + 2 : ℕ) : ℝ) T‖
  let V : SmoothCcTensor g 0 (s + 1) :=
    covGrad (I := I) (M := M) g 0 s T
  have hN : 0 ≤ N := norm_nonneg _
  have hkcast : (((Module.finrank ℝ E / 2 + 1) + 1 : ℕ) : ℝ) =
      ((Module.finrank ℝ E / 2 + 2 : ℕ) : ℝ) := by congr 1
  have hgradT : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g (s + 1)
      ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ)
        (iteratedCovGrad (I := I) g 0 s 1 T)‖ ≤ Cgrad * N := by
    have h := hgrad T
    rw [hkcast] at h
    simpa only [N] using h
  have hptT : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x (V.toSection x) ≤
        (C * N) ^ 2 := by
    intro x
    calc
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x (V.toSection x)
          ≤ Cpt ^ 2 * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g (s + 1)
              ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) V‖ ^ 2 := hpt V x
      _ = Cpt ^ 2 * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g (s + 1)
              ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ)
                (iteratedCovGrad (I := I) g 0 s 1 T)‖ ^ 2 := by rfl
      _ ≤ Cpt ^ 2 * (Cgrad * N) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgradT 2) (sq_nonneg Cpt)
      _ = (Cpt * Cgrad * N) ^ 2 := by ring
      _ ≤ (C * N) ^ 2 := by
        exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg hCpt hCgrad) hN)
          (mul_le_mul_of_nonneg_right hCptC hN) 2
  have hshift :
      (∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖iteratedCovGrad (I := I) g 0 (s + 1) j V‖ ^ 2) =
        ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖iteratedCovGrad (I := I) g 0 s (j + 1) T‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show V = covGrad (I := I) (M := M) g 0 s T from rfl,
      grad_jet_norm (I := I) (M := M) g s j T]
  have hwin :
      (∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖iteratedCovGrad (I := I) g 0 s (j + 1) T‖ ^ 2) ≤
        ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 3),
          ‖iteratedCovGrad (I := I) g 0 s j T‖ ^ 2 := by
    rw [Finset.sum_range_succ'
      (fun i => ‖iteratedCovGrad (I := I) g 0 s i T‖ ^ 2)
      (Module.finrank ℝ E / 2 + 2)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsq :
      (∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 3),
          ‖iteratedCovGrad (I := I) g 0 s j T‖ ^ 2) ≤
        (∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 3),
          ‖iteratedCovGrad (I := I) g 0 s j T‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)
  have hlin :
      (∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 3),
          ‖iteratedCovGrad (I := I) g 0 s j T‖) ≤ Cjet * N := by
    have h := hjet T
    simpa only [N] using h
  have hjetT :
      (∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖iteratedCovGrad (I := I) g 0 (s + 1) j V‖ ^ 2) ≤ (C * N) ^ 2 := by
    calc
      _ = ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
            ‖iteratedCovGrad (I := I) g 0 s (j + 1) T‖ ^ 2 := hshift
      _ ≤ ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 3),
            ‖iteratedCovGrad (I := I) g 0 s j T‖ ^ 2 := hwin
      _ ≤ (∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 3),
            ‖iteratedCovGrad (I := I) g 0 s j T‖) ^ 2 := hsq
      _ ≤ (Cjet * N) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => norm_nonneg _)) hlin 2
      _ ≤ (C * N) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hCjet hN)
          (mul_le_mul_of_nonneg_right hCjetC hN) 2
  constructor
  · intro x
    simpa only [V, N] using hptT x
  · simpa only [V, N] using hjetT

theorem hs3_grad_low2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : SmoothCcTensor g 0 s,
      (∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
            ((covGrad (I := I) (M := M) g 0 s T).toSection x) ≤
          (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (3 : ℝ) T‖) ^ 2) ∧
      (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 (s + 1) j
            (covGrad (I := I) (M := M) g 0 s T)‖ ^ 2) ≤
        (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (3 : ℝ) T‖) ^ 2 := by
  classical
  obtain ⟨C, hC, hbound⟩ := hs_grad_low2 (I := I) (M := M) g s
  have hcard : Module.finrank ℝ E / 2 + 2 = 3 := by rw [hDim]
  refine ⟨C, hC, ?_⟩
  intro T
  have hT := hbound T
  rw [hcard] at hT
  simpa using hT

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
theorem hs2_op_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : SmoothCcTensor g 0 2,
      DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g
        (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T)
        (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) := by
  classical
  obtain ⟨C0, hC0, hpt⟩ := hs2_fiber_sq (I := I) (M := M) hDim g 2
  refine ⟨C0 + 1, by linarith, ?_⟩
  intro T
  let N : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  have hN : 0 ≤ N := norm_nonneg _
  have hC : 0 ≤ C0 + 1 := by linarith
  have hpt' : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x (T.toSection x) ≤
        ((C0 + 1) * N) ^ 2 := by
    intro x
    calc
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x (T.toSection x)
          ≤ C0 ^ 2 * N ^ 2 := hpt T x
      _ ≤ (C0 + 1) ^ 2 * N ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg N)
      _ = ((C0 + 1) * N) ^ 2 := by ring
  intro x v w
  let _ : Bundle.RiemannianBundle
      (fun b : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g 0 2
  let _ : ∀ b : M,
      NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I b) :=
    fun b =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        (E := fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I y) b
  have hnorm : ‖(T.toSection x : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I x)‖ ≤
      (C0 + 1) * N := by
    rw [norm_eq_sqrt_tensorInnerPointwise (I := I) (M := M) g 0 2 x (T.toSection x),
      ← riemannianFiberNormSq_eq_tensorInnerPointwise
        (I := I) (M := M) g 0 2 x (T.toSection x)]
    calc
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g 0 2 x (T.toSection x))
          ≤ Real.sqrt (((C0 + 1) * N) ^ 2) := Real.sqrt_le_sqrt (hpt' x)
      _ = (C0 + 1) * N := Real.sqrt_sq (mul_nonneg hC hN)
  have hcs := ccTensorBilin_abs_le_fibreNorm_mul_sqrt
    (I := I) (M := M) g T x
  have hsv : 0 ≤ Real.sqrt (g.inner x v v) := Real.sqrt_nonneg _
  have hsw : 0 ≤ Real.sqrt (g.inner x w w) := Real.sqrt_nonneg _
  have hvw : |smoothCcTensorBilinForm (I := I) g T x v w| ≤
      ((C0 + 1) * N) * Real.sqrt (g.inner x v v) *
        Real.sqrt (g.inner x w w) := by
    exact (hcs v w).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnorm hsv) hsw)
  have hwv : |smoothCcTensorBilinForm (I := I) g T x w v| ≤
      ((C0 + 1) * N) * Real.sqrt (g.inner x w w) *
        Real.sqrt (g.inner x v v) := by
    exact (hcs w v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnorm hsw) hsv)
  rw [TensorHilbertSobolev.ccTensorBilinSymm_apply]
  calc
    |(1 / 2 : ℝ) *
        (smoothCcTensorBilinForm (I := I) g T x v w + smoothCcTensorBilinForm (I := I) g T x w v)|
        ≤ (1 / 2 : ℝ) *
          (|smoothCcTensorBilinForm (I := I) g T x v w| +
            |smoothCcTensorBilinForm (I := I) g T x w v|) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) *
          (((C0 + 1) * N) * Real.sqrt (g.inner x v v) *
              Real.sqrt (g.inner x w w) +
            ((C0 + 1) * N) * Real.sqrt (g.inner x w w) *
              Real.sqrt (g.inner x v v)) :=
      mul_le_mul_of_nonneg_left (add_le_add hvw hwv) (by norm_num)
    _ = (C0 + 1) * N * Real.sqrt (g.inner x v v) *
          Real.sqrt (g.inner x w w) := by ring

end DifferentialGeometry.Analysis.Spectral
