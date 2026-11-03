module

public import DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.OrderDropping
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricSlotCoefficient
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M]

private local instance tensorRSRiemannianNormedAddCommGroup_local
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M => Tensor0SBundle.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (Tensor0SBundle.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
theorem exists_iteratedCovGrad_fiberNormSq_le_toHs_sq
    (g : SmoothRiemannianMetric I M) (r s q m : ℕ)
    (hm : Module.finrank ℝ E < 2 * (m - q)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g r s) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g r (s + q) x
            ((iteratedCovGrad (I := I) g r s q T).toSection x) ≤
          C ^ 2 * ‖IntrinsicSobolev.SmoothCcTensor.toHs (g := g) (r := r) (s := s)
            (m + (m - q)) T‖ ^ 2 := by
  classical
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r (s + q) I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r (s + q)
  let K : ℕ := m - q
  have hK : 2 * K > Module.finrank ℝ E := by
    dsimp [K]
    omega
  obtain ⟨Cemb, hCemb_pos, hCemb⟩ :=
    tensorPouSobolevHilbert_embedding_Ck_gNorm (I := I) (M := M)
      g r (s + q) K 0 hK
  obtain ⟨Cord, hCord_nn, hCord⟩ :=
    iteratedCovGrad_toHs_norm_le (I := I) (M := M) g r s q (2 * K)
  refine ⟨Cemb * Cord, mul_nonneg hCemb_pos.le hCord_nn, ?_⟩
  intro T x
  have hsec := hCemb (iteratedCovGrad (I := I) g r s q T) x
  have hgrad := hCord T
  have horder : 2 * K + q = m + (m - q) := by
    dsimp [K]
    omega
  have hnorm : ‖(iteratedCovGrad (I := I) g r s q T).toSection x‖ ≤
      (Cemb * Cord) * ‖IntrinsicSobolev.SmoothCcTensor.toHs (g := g) (r := r) (s := s)
        (m + (m - q)) T‖ := by
    calc
      ‖(iteratedCovGrad (I := I) g r s q T).toSection x‖
          ≤ Cemb * ‖IntrinsicSobolev.SmoothCcTensor.toHs (g := g) (r := r) (s := s + q)
              (2 * K) (iteratedCovGrad (I := I) g r s q T)‖ := hsec
      _ ≤ Cemb * (Cord * ‖IntrinsicSobolev.SmoothCcTensor.toHs (g := g) (r := r) (s := s)
              (2 * K + q) T‖) :=
            mul_le_mul_of_nonneg_left hgrad hCemb_pos.le
      _ = (Cemb * Cord) * ‖IntrinsicSobolev.SmoothCcTensor.toHs (g := g) (r := r) (s := s)
              (2 * K + q) T‖ := by ring
      _ = (Cemb * Cord) * ‖IntrinsicSobolev.SmoothCcTensor.toHs (g := g) (r := r) (s := s)
              (m + (m - q)) T‖ := by rw [horder]
  have hns : riemannianFiberNormSq (I := I) (M := M) g r (s + q) x
        ((iteratedCovGrad (I := I) g r s q T).toSection x) =
      ‖(iteratedCovGrad (I := I) g r s q T).toSection x‖ ^ 2 := by
    rw [norm_toSection_eq_sqrt_riemannianFiberNormSq (I := I) (M := M)
      g r (s + q) x (iteratedCovGrad (I := I) g r s q T),
      Real.sq_sqrt (riemannianFiberNormSq_nonneg (I := I) (M := M)
        g r (s + q) x _)]
  rw [hns]
  calc
    ‖(iteratedCovGrad (I := I) g r s q T).toSection x‖ ^ 2
        ≤ ((Cemb * Cord) * ‖IntrinsicSobolev.SmoothCcTensor.toHs (g := g) (r := r) (s := s)
            (m + (m - q)) T‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (Cemb * Cord) ^ 2 * ‖IntrinsicSobolev.SmoothCcTensor.toHs (g := g) (r := r) (s := s)
            (m + (m - q)) T‖ ^ 2 := by ring

end DifferentialGeometry.Analysis.Sobolev
