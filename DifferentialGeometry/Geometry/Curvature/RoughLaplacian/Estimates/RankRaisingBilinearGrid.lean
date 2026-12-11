module

public import DifferentialGeometry.Analysis.Calculus.CovariantDerivative.BilinearLeibniz

open DifferentialGeometry.Analysis.Calculus.CovariantDerivative.BilinearLeibniz

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq
    riemannianFiberNormSq_add_le
    riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]
variable [CompleteSpace E]

section RankCastRS

omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
theorem covGrad_heq_congr (g : SmoothRiemannianMetric I M) (c : ℕ) {a b : ℕ}
    (h : a = b) {Y : SmoothCcTensor g c a} {Z : SmoothCcTensor g c b} (hYZ : HEq Y Z) :
    HEq (covGrad g c a Y) (covGrad g c b Z) := by
  subst h; rw [eq_of_heq hYZ]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem iteratedCovGrad_covGrad_comm_heq (g : SmoothRiemannianMetric I M) (c s m : ℕ)
    (X : SmoothCcTensor g c s) :
    HEq (iteratedCovGrad g c (s + 1) m (covGrad g c s X))
      (iteratedCovGrad g c s (m + 1) X) := by
  induction m with
  | zero => rw [iteratedCovGrad_zero, iteratedCovGrad_succ, iteratedCovGrad_zero]; exact HEq.rfl
  | succ k ih =>
      rw [iteratedCovGrad_succ (g := g) (r := c) (s := s + 1) (j := k) (covGrad g c s X)]
      rw [iteratedCovGrad_succ (g := g) (r := c) (s := s) (j := k + 1) X]
      exact covGrad_heq_congr g c (by omega : (s + 1) + k = s + (k + 1)) ih

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [CompleteSpace E] in
theorem riemannianFiberNormSq_toSection_heq_congr (g : SmoothRiemannianMetric I M)
    (c : ℕ) {a b : ℕ} (h : a = b) {Y : SmoothCcTensor g c a} {Z : SmoothCcTensor g c b}
    (hYZ : HEq Y Z) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g c a x (Y.toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g c b x (Z.toSection x) := by
  subst h; rw [eq_of_heq hYZ]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_of_contravariant_rank (g : SmoothRiemannianMetric I M)
    (c s m : ℕ) (W : SmoothCcTensor g c s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g c ((s + 1) + m) x
        ((iteratedCovGrad g c (s + 1) m (covGrad g c s W)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g c (s + (m + 1)) x
        ((iteratedCovGrad g c s (m + 1) W).toSection x) :=
  riemannianFiberNormSq_toSection_heq_congr g c (by omega : (s + 1) + m = s + (m + 1))
    (iteratedCovGrad_covGrad_comm_heq g c s m W) x

end RankCastRS

structure RankRaisingDiffBilinOp (g : SmoothRiemannianMetric I M) (c : ℕ) where
  op : ∀ (p r : ℕ), SmoothCcTensor g c r → SmoothCcTensor g c (r + p)
  covGrad_op : ∀ (p r : ℕ) (W : SmoothCcTensor g c r),
    covGrad g c (r + p) (op p r W) =
      op (p + 1) r W +
        castCcTensorRank g c (by omega : (r + 1) + p = r + (p + 1)) (op p (r + 1) (covGrad g c r W))
  kappa : ℕ → ℕ → ℝ
  kappa_nonneg : ∀ p r, 0 ≤ kappa p r
  riemannianFiberNormSq_op_le : ∀ (p r : ℕ) (W : SmoothCcTensor g c r) (x : M),
    riemannianFiberNormSq (I := I) (M := M) g c (r + p) x ((op p r W).toSection x) ≤
      kappa p r * ∑ q ∈ Finset.range (p + 1),
        riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
          ((iteratedCovGrad g c r q W).toSection x)

namespace RankRaisingDiffBilinOp

variable {g : SmoothRiemannianMetric I M} {c : ℕ}

private lemma grid_step_bound_dbRS (j : ℕ) (a b d : ℝ)
    (ha : a ≤ d) (hb : b ≤ d) :
    (2 : ℝ) * ((4 : ℝ) ^ j * a) + (2 : ℝ) * ((4 : ℝ) ^ j * b) ≤
      (4 : ℝ) ^ (j + 1) * d := by
  have hpow : (0 : ℝ) ≤ (4 : ℝ) ^ j := pow_nonneg (by norm_num) j
  calc
    _ ≤ (2 : ℝ) * ((4 : ℝ) ^ j * d) + (2 : ℝ) * ((4 : ℝ) ^ j * d) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hpow) (by norm_num))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hpow) (by norm_num))
    _ = _ := by rw [pow_succ]; ring

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_grid (Φ : RankRaisingDiffBilinOp g c) (j : ℕ) :
    ∀ (p r : ℕ) (W : SmoothCcTensor g c r) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g c ((r + p) + j) x
          ((iteratedCovGrad g c (r + p) j (Φ.op p r W)).toSection x) ≤
        (4 : ℝ) ^ j * gridWindowSum Φ.kappa p r j *
          ∑ q ∈ Finset.range (p + j + 1),
            riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
              ((iteratedCovGrad g c r q W).toSection x) := by
  induction j with
  | zero =>
      intro p r W x
      simpa only [iteratedCovGrad_zero, pow_zero, one_mul, Analysis.Calculus.CovariantDerivative.gridWindowSum_zero,
        Nat.add_zero] using Φ.riemannianFiberNormSq_op_le p r W x
  | succ j ih =>
      intro p r W x
      let f : ℕ → ℝ := fun q =>
        riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
          ((iteratedCovGrad g c r q W).toSection x)
      have hf : ∀ q, 0 ≤ f q := fun q =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g c (r + q) x _
      let K : ℝ := gridWindowSum Φ.kappa p r (j + 1)
      let S : ℝ := ∑ q ∈ Finset.range (p + (j + 1) + 1), f q
      have hK_nn : 0 ≤ K := Analysis.Calculus.CovariantDerivative.gridWindowSum_nonneg Φ.kappa_nonneg p r (j + 1)
      refine (riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_of_contravariant_rank
        g c (r + p) j (Φ.op p r W) x).symm.le.trans ?_
      rw [Φ.covGrad_op p r W, iteratedCovGrad_add]
      refine (riemannianFiberNormSq_add_le (I := I) (M := M) g c (((r + p) + 1) + j) x
          ((iteratedCovGrad g c ((r + p) + 1) j (Φ.op (p + 1) r W)).toSection x)
          ((iteratedCovGrad g c ((r + p) + 1) j
            (castCcTensorRank g c (by omega : (r + 1) + p = r + (p + 1))
              (Φ.op p (r + 1) (covGrad g c r W)))).toSection x)).trans ?_
      let kA : ℝ := gridWindowSum Φ.kappa (p + 1) r j
      let kB : ℝ := gridWindowSum Φ.kappa p (r + 1) j
      let sA : ℝ := ∑ q ∈ Finset.range ((p + 1) + j + 1), f q
      let sB : ℝ := ∑ q ∈ Finset.range (p + j + 1), f (q + 1)
      have hA : riemannianFiberNormSq (I := I) (M := M) g c ((r + (p + 1)) + j) x
            ((iteratedCovGrad g c (r + (p + 1)) j (Φ.op (p + 1) r W)).toSection x) ≤
          (4 : ℝ) ^ j * (kA * sA) :=
        (ih (p + 1) r W x).trans_eq (mul_assoc _ _ _)
      have hB0 := ih p (r + 1) (covGrad g c r W) x
      have hBshift : gridWindowSum Φ.kappa p (r + 1) j *
            ∑ q ∈ Finset.range (p + j + 1),
              riemannianFiberNormSq (I := I) (M := M) g c ((r + 1) + q) x
                ((iteratedCovGrad g c (r + 1) q (covGrad g c r W)).toSection x) =
          kB * sB :=
        congrArg (fun t : ℝ => kB * t) (Finset.sum_congr rfl fun q _ =>
          riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_of_contravariant_rank g c r q W x)
      have hB : riemannianFiberNormSq (I := I) (M := M) g c (((r + 1) + p) + j) x
            ((iteratedCovGrad g c ((r + 1) + p) j
              (Φ.op p (r + 1) (covGrad g c r W))).toSection x) ≤
          (4 : ℝ) ^ j * (kB * sB) :=
        hB0.trans_eq ((mul_assoc _ _ _).trans
          (congrArg (fun t : ℝ => (4 : ℝ) ^ j * t) hBshift))
      have hkA_le : kA ≤ K :=
        Analysis.Calculus.CovariantDerivative.gridWindowSum_shift_le Φ.kappa_nonneg p r j 1 0 le_rfl (Nat.zero_le _)
      have hkB_le : kB ≤ K :=
        Analysis.Calculus.CovariantDerivative.gridWindowSum_shift_le Φ.kappa_nonneg p r j 0 1 (Nat.zero_le _) le_rfl
      have hsA_le : sA ≤ S := le_of_eq
        (congrArg (fun n : ℕ => ∑ q ∈ Finset.range n, f q)
          (by omega : (p + 1) + j + 1 = p + (j + 1) + 1))
      have hsB_le : sB ≤ S :=
        (Analysis.Calculus.CovariantDerivative.sum_range_shift_le (p + j + 1) f hf).trans_eq
          (congrArg (fun n : ℕ => ∑ q ∈ Finset.range n, f q)
            (by omega : (p + j + 1) + 1 = p + (j + 1) + 1))
      have hsA_nn : 0 ≤ sA := Finset.sum_nonneg fun q _ => hf q
      have hsB_nn : 0 ≤ sB := Finset.sum_nonneg fun q _ => hf (q + 1)
      have hprodA : kA * sA ≤ K * S := mul_le_mul hkA_le hsA_le hsA_nn hK_nn
      have hprodB : kB * sB ≤ K * S := mul_le_mul hkB_le hsB_le hsB_nn hK_nn
      have hgoal : (2 : ℝ) * ((4 : ℝ) ^ j * (kA * sA)) +
            (2 : ℝ) * ((4 : ℝ) ^ j * (kB * sB)) ≤
          (4 : ℝ) ^ (j + 1) * (K * S) :=
        grid_step_bound_dbRS j (kA * sA) (kB * sB) (K * S) hprodA hprodB
      have htarget : (4 : ℝ) ^ (j + 1) * (K * S) =
          (4 : ℝ) ^ (j + 1) * gridWindowSum Φ.kappa p r (j + 1) *
            ∑ q ∈ Finset.range (p + (j + 1) + 1),
              riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
                ((iteratedCovGrad g c r q W).toSection x) :=
        (mul_assoc _ _ _).symm
      refine (le_trans ?_ hgoal).trans_eq htarget
      have hb_eq : riemannianFiberNormSq (I := I) (M := M) g c (((r + p) + 1) + j) x
            ((iteratedCovGrad g c ((r + p) + 1) j
              (castCcTensorRank g c (by omega : (r + 1) + p = r + (p + 1))
                (Φ.op p (r + 1) (covGrad g c r W)))).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g c (((r + 1) + p) + j) x
            ((iteratedCovGrad g c ((r + 1) + p) j
              (Φ.op p (r + 1) (covGrad g c r W))).toSection x) :=
        Analysis.Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_castCcTensorRank g c
          (by omega : (r + 1) + p = r + (p + 1))
          (Φ.op p (r + 1) (covGrad g c r W)) j x
      exact add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
        (mul_le_mul_of_nonneg_left (hb_eq.le.trans hB) (by norm_num))

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_riemannianFiberNormSq_iteratedCovGrad_singleSum_le (Φ : RankRaisingDiffBilinOp g c) :
    ∃ C : ℕ → ℕ → ℝ, (∀ r j, 0 ≤ C r j) ∧
      ∀ (r : ℕ) (W : SmoothCcTensor g c r) (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g c (r + j) x
            ((iteratedCovGrad g c r j (Φ.op 0 r W)).toSection x) ≤
          C r j * ∑ q ∈ Finset.range (j + 1),
            riemannianFiberNormSq (I := I) (M := M) g c (r + q) x
              ((iteratedCovGrad g c r q W).toSection x) := by
  refine ⟨fun r j => (4 : ℝ) ^ j * gridWindowSum Φ.kappa 0 r j,
    fun r j => mul_nonneg (by positivity) (Analysis.Calculus.CovariantDerivative.gridWindowSum_nonneg Φ.kappa_nonneg 0 r j),
    fun r W j x => ?_⟩
  have hgrid := Φ.riemannianFiberNormSq_iteratedCovGrad_grid j 0 r W x
  simpa only [Nat.add_zero, Nat.zero_add] using hgrid

end RankRaisingDiffBilinOp

end Curvature
end Geometry
end DifferentialGeometry

end
