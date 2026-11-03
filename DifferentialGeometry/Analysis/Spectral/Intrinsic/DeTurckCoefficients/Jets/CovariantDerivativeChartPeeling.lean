module

public import DifferentialGeometry.Analysis.Sobolev.Chart.CovariantDerivativePeeling
public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SmoothCompleteness
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Nat.SuccPred
import all Mathlib.Order.Nat
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Tensor
open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise norm_eq_sqrt_tensorInnerPointwise)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [BoundarylessManifold I M] in
lemma norm_iteratedFDeriv_iteratedCovGradComponent_le_euclideanChartComponentJetNormSum_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (X : SmoothCcTensor g r s) (p l : ℕ), l + p ≤ P →
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin (s + p) → Fin (Module.finrank ℝ E)),
          ∀ y ∈ chartImagePOUTsupport (I := I) (M := M) α,
            ‖iteratedFDeriv ℝ l
                (tensorComponentEuclideanChart (I := I) (M := M) g r (s + p)
                  (iteratedCovGrad (I := I) g r s p X) α Idx Jdx) y‖ ≤
              C * euclideanChartComponentJetNormSum (I := I) (M := M) g r s X α (l + p) y := by
  simpa using
    DifferentialGeometry.Analysis.Sobolev.norm_iteratedFDeriv_iteratedCovGrad_le_chartJetNorm
      (I := I) (M := M) g r s α P

omit [BoundarylessManifold I M] in
lemma norm_iteratedFDeriv_iteratedCovGradComponent_le_euclideanChartComponentJetNormSum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (X : SmoothCcTensor g r s) (α : M) (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p l : ℕ), l + p ≤ P →
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin (s + p) → Fin (Module.finrank ℝ E)),
          ∀ y ∈ chartImagePOUTsupport (I := I) (M := M) α,
            ‖iteratedFDeriv ℝ l
                (tensorComponentEuclideanChart (I := I) (M := M) g r (s + p)
                  (iteratedCovGrad (I := I) g r s p X) α Idx Jdx) y‖ ≤
              C * euclideanChartComponentJetNormSum (I := I) (M := M) g r s X α (l + p) y := by
  obtain ⟨C, hC_nn, hC⟩ :=
    DifferentialGeometry.Analysis.Sobolev.norm_iteratedFDeriv_iteratedCovGrad_le_chartJetNorm
      (I := I) (M := M) g r s α P
  exact ⟨C, hC_nn, fun p l hlP Idx Jdx y hy => hC X p l hlP Idx Jdx y hy⟩
omit [BoundarylessManifold I M] in
theorem euclideanChartComponentJetNormSum_le_fiberNormSum_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (D : SmoothCcTensor g r s) {y : EuclN},
        y ∈ chartPouKernel (I := I) (M := M) α →
        euclideanChartComponentJetNormSum (I := I) (M := M) g r s D α N y ≤
          C * ∑ i ∈ Finset.range (N + 1),
            Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (s + i)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
              ((iteratedCovGrad (I := I) g r s i D).toSection
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) := by
  classical
  obtain ⟨Cpeel, hCpeel_nn, hCpeel⟩ :=
    iteratedFDeriv_rawPullR_le_zeroContent_sum (I := I) (M := M) g r s α N N (le_refl N)
  have h_fib : ∀ i : ℕ, ∃ Ci : ℝ, 0 ≤ Ci ∧
      ∀ (D : SmoothCcTensor g r s) {z : EuclN},
        z ∈ chartPouKernel (I := I) (M := M) α →
        tensorComponentAbsSum (I := I) (M := M) g r (s + i)
          (iteratedCovGrad (I := I) g r s i D) α z ≤
          Ci * Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (s + i)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))
            ((iteratedCovGrad (I := I) g r s i D).toSection
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)))) := by
    intro i
    obtain ⟨Ci, hCi_nn, hCi⟩ :=
      exists_zeroContentR_le_fiberNorm_on_pouKernel (I := I) (M := M) g r (s + i) α
    refine ⟨Ci, hCi_nn, fun D {z} hz => ?_⟩
    refine (hCi (iteratedCovGrad (I := I) g r s i D) hz).trans ?_
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hCi_nn
    let : Bundle.RiemannianBundle (fun w : M => TensorRSSpace r (s + i) I w) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r (s + i)
    rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r (s + i)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))
      ((iteratedCovGrad (I := I) g r s i D).toSection
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)))]
    exact norm_eq_sqrt_tensorInnerPointwise (I := I) (M := M) g r (s + i)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))
      ((iteratedCovGrad (I := I) g r s i D).toSection
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)))
  choose Cfib hCfib_nn hCfib using h_fib
  set Cfibmax : ℝ := (Finset.range (N + 1)).sup' (by simp) Cfib with hCfibmax_def
  have hCfibmax_nn : 0 ≤ Cfibmax :=
    le_trans (hCfib_nn 0) (Finset.le_sup' Cfib (by simp))
  set Npair : ℝ := (Fintype.card ((Fin r → Fin (Module.finrank ℝ E)) ×
    (Fin s → Fin (Module.finrank ℝ E))) : ℝ) with hNpair_def
  have hNpair_nn : 0 ≤ Npair := by positivity
  refine ⟨Npair * (Cpeel * (((N : ℝ) + 1) * Cfibmax)), by positivity, ?_⟩
  intro D y hyK
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  set Fib : ℕ → ℝ := fun i =>
    Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (s + i) b
      ((iteratedCovGrad (I := I) g r s i D).toSection b)) with hFib_def
  have hFib_nn : ∀ i, 0 ≤ Fib i := fun i => Real.sqrt_nonneg _
  set FibSum : ℝ := ∑ i ∈ Finset.range (N + 1), Fib i with hFibSum_def
  have hFibSum_nn : 0 ≤ FibSum := Finset.sum_nonneg fun i _ => hFib_nn i
  have hyK' : y ∈ chartImagePOUTsupport (I := I) (M := M) α := hyK
  have h_zc : ∀ i ∈ Finset.range (N + 1),
      tensorComponentAbsSum (I := I) (M := M) g r (s + i)
        (iteratedCovGrad (I := I) g r s i D) α y ≤ Cfibmax * Fib i := by
    intro i hi
    have hiN : i < N + 1 := Finset.mem_range.mp hi
    have hzc := hCfib i D hyK
    refine hzc.trans ?_
    rw [hFib_def, hb_def]
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup' Cfib (Finset.mem_range.mpr hiN)) (Real.sqrt_nonneg _)
  have h_each : ∀ q' : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
      (∑ m ∈ Finset.range (N + 1),
        ‖iteratedFDeriv ℝ m (tensorComponentEuclideanChart (I := I) (M := M) g r s D α q'.1 q'.2)
          y‖) ≤
      (Cpeel * (((N : ℝ) + 1) * Cfibmax)) * FibSum := by
    intro q'
    have h_per : ∀ m ∈ Finset.range (N + 1),
        ‖iteratedFDeriv ℝ m (tensorComponentEuclideanChart (I := I) (M := M) g r s D α q'.1 q'.2) y‖
          ≤
          Cpeel * (Cfibmax * FibSum) := by
      intro m hm
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hpeel := hCpeel D m hmN 0 (by omega) q'.1 q'.2 y hyK'
      have h0eq : (iteratedCovGrad (I := I) g r s 0 D) = D :=
        DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad_zero (I := I) g r s D
      rw [h0eq] at hpeel
      have hreindex : (∑ i ∈ Finset.range (m + 1),
            tensorComponentAbsSum (I := I) (M := M) g r (s + (0 + i))
              (iteratedCovGrad (I := I) g r s (0 + i) D) α y) =
          ∑ i ∈ Finset.range (m + 1),
            tensorComponentAbsSum (I := I) (M := M) g r (s + i)
              (iteratedCovGrad (I := I) g r s i D) α y := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        congr 1 <;> rw [Nat.zero_add]
      rw [hreindex] at hpeel
      refine hpeel.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hCpeel_nn
      calc (∑ i ∈ Finset.range (m + 1),
            tensorComponentAbsSum (I := I) (M := M) g r (s + i)
              (iteratedCovGrad (I := I) g r s i D) α y)
          ≤ ∑ i ∈ Finset.range (m + 1), Cfibmax * Fib i :=
            Finset.sum_le_sum (fun i hi => h_zc i
              (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi)
                (Nat.succ_le_succ hmN))))
        _ = Cfibmax * ∑ i ∈ Finset.range (m + 1), Fib i := by rw [Finset.mul_sum]
        _ ≤ Cfibmax * FibSum := by
            refine mul_le_mul_of_nonneg_left ?_ hCfibmax_nn
            rw [hFibSum_def]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) (fun i _ _ => hFib_nn i)
    refine (Finset.sum_le_sum h_per).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  calc euclideanChartComponentJetNormSum (I := I) (M := M) g r s D α N y
      = ∑ q' : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ m ∈ Finset.range (N + 1),
            ‖iteratedFDeriv ℝ m (tensorComponentEuclideanChart (I := I) (M := M) g r s D α q'.1
              q'.2) y‖ := rfl
    _ ≤ ∑ _q' : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          (Cpeel * (((N : ℝ) + 1) * Cfibmax)) * FibSum :=
        Finset.sum_le_sum (fun q' _ => h_each q')
    _ = Npair * ((Cpeel * (((N : ℝ) + 1) * Cfibmax)) * FibSum) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNpair_def]
    _ = (Npair * (Cpeel * (((N : ℝ) + 1) * Cfibmax))) * FibSum := by ring

omit [BoundarylessManifold I M] in
lemma bareChartJetContent_le_sqrt_fiberNormSq_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (D : SmoothCcTensor g r s) (α : M) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {y : EuclN}, y ∈ chartPouKernel (I := I) (M := M) α →
        euclideanChartComponentJetNormSum (I := I) (M := M) g r s D α N y ≤
          C * ∑ i ∈ Finset.range (N + 1),
            Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (s + i)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
              ((iteratedCovGrad (I := I) g r s i D).toSection
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) := by
  obtain ⟨C, hC, h⟩ := euclideanChartComponentJetNormSum_le_fiberNormSum_uniform (I := I) (M := M) g r s α N
  exact ⟨C, hC, h D⟩

theorem norm_iteratedFDeriv_iteratedCovGradComponent_le_euclideanChartComponentJetNormSum_uniform._proof_1_1 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (_P l : ℕ),
      ¬l ≤ l + 0 → False := by
  intros
  omega

theorem norm_iteratedFDeriv_iteratedCovGradComponent_le_euclideanChartComponentJetNormSum_uniform._proof_1_2 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s P p l : ℕ),
      l + (p + 1) ≤ P →
        ∀ (_Jdx : Fin (s + (p + 1)) → Fin (Module.finrank ℝ E)),
          ¬l + 1 + p ≤ P → False := by
  intros
  omega

theorem norm_iteratedFDeriv_iteratedCovGradComponent_le_euclideanChartComponentJetNormSum_uniform._proof_1_3 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s _P p l : ℕ)
      (_Jdx : Fin (s + (p + 1)) → Fin (Module.finrank ℝ E)),
        ¬l + 1 + p ≤ l + (p + 1) → False := by
  intros
  omega

theorem norm_iteratedFDeriv_iteratedCovGradComponent_le_euclideanChartComponentJetNormSum_uniform._proof_1_4 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s P p l : ℕ),
      l + (p + 1) ≤ P →
        ∀ (_Jdx : Fin (s + (p + 1)) → Fin (Module.finrank ℝ E)),
          ¬p ≤ P → False := by
  intros
  omega

theorem norm_iteratedFDeriv_iteratedCovGradComponent_le_euclideanChartComponentJetNormSum_uniform._proof_1_5 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s _P p l : ℕ)
      (_Jdx : Fin (s + (p + 1)) → Fin (Module.finrank ℝ E)),
        ∀ l' < l + 1, ¬l' ≤ l → False := by
  intros
  omega

theorem norm_iteratedFDeriv_iteratedCovGradComponent_le_euclideanChartComponentJetNormSum_uniform._proof_1_6 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s P p l : ℕ),
      l + (p + 1) ≤ P →
        ∀ (_Jdx : Fin (s + (p + 1)) → Fin (Module.finrank ℝ E)) (_l' : ℕ),
          ¬l ≤ P → False := by
  intros
  omega

theorem norm_iteratedFDeriv_iteratedCovGradComponent_le_euclideanChartComponentJetNormSum_uniform._proof_1_7 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s P p l : ℕ),
      l + (p + 1) ≤ P →
        ∀ (_Jdx : Fin (s + (p + 1)) → Fin (Module.finrank ℝ E)),
          ∀ l' ≤ l, ¬l - l' + p ≤ P → False := by
  intros
  omega

theorem norm_iteratedFDeriv_iteratedCovGradComponent_le_euclideanChartComponentJetNormSum_uniform._proof_1_8 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s _P p l : ℕ)
      (_Jdx : Fin (s + (p + 1)) → Fin (Module.finrank ℝ E)),
        ∀ l' ≤ l, ¬l - l' + p ≤ l + (p + 1) → False := by
  intros
  omega

theorem norm_iteratedFDeriv_iteratedCovGradComponent_le_euclideanChartComponentJetNormSum_uniform._proof_1_9 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s P p l : ℕ),
      l + (p + 1) ≤ P →
        ∀ (_Jdx : Fin (s + (p + 1)) → Fin (Module.finrank ℝ E)),
          ¬l ≤ P → False := by
  intros
  omega

theorem norm_iteratedFDeriv_iteratedCovGradComponent_le_euclideanChartComponentJetNormSum_uniform._proof_1_10 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r s P p l : ℕ),
      l + (p + 1) ≤ P →
        ∀ (_Jdx : Fin (s + (p + 1)) → Fin (Module.finrank ℝ E)),
          ¬r + (s + p) ≤ r + (s + P) → False := by
  intros
  omega

theorem norm_iteratedFDeriv_iteratedCovGradComponent_le_euclideanChartComponentJetNormSum_uniform._proof_1_11 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P p l : ℕ),
      l + p ≤ P → ¬p < P + 1 → False := by
  intros
  omega

end DifferentialGeometry.Analysis.Spectral
