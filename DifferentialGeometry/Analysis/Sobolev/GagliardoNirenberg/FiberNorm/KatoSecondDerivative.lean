module

public import DifferentialGeometry.Geometry.Connection.Laplacian.Iterates
public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.CovariantDerivativeFrameSum
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Bridge.Cross
public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.SecondCovariantDerivativeEvaluation

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm


open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section GeneralValenceRS

open _root_.Bundle

omit [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem secondCovDeriv_frame_diag_fiberNormSq_sum_le_rs
    (g : SmoothRiemannianMetric I M) (r m : ℕ)
    (w : Integration.L2.SmoothSections.SmoothCcTensor g r m) (x : M) :
    ∑ i : Fin (Module.finrank ℝ E),
        riemannianFiberNormSq (I := I) (M := M) g r m x
          (DifferentialGeometry.Geometry.Curvature.tensorSecondCovDeriv (I := I) g r m
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x i)
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x i)
            (fun y : M => w.toSection y) x) ≤
      riemannianFiberNormSq (I := I) (M := M) g r (m + 1 + 1) x
        ((covGrad (I := I) (M := M) g r (m + 1)
            (covGrad (I := I) (M := M) g r m w)).toSection x) := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  set e : Fin n → TangentSpace I x :=
    fun a => DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x a x with he_def
  have horth : ∀ a b : Fin n, g.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0 := by
    intro a b
    rw [he_def]
    exact DifferentialGeometry.Geometry.Connection.smoothOrthoFrame_orthonormal_at_center
      (I := I) g x a b
  set T2 : DifferentialGeometry.Geometry.TensorField.TensorRSSpace r (m + 1 + 1) I x :=
    (covGrad (I := I) (M := M) g r (m + 1)
      (covGrad (I := I) (M := M) g r m w)).toSection x with hT2_def
  have hcomp : ∀ (i : Fin n) (K : Fin r → Fin n) (J : Fin m → Fin n),
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x r m
          (DifferentialGeometry.Geometry.Curvature.tensorSecondCovDeriv (I := I) g r m
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x i)
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x i)
            (fun y : M => w.toSection y) x) n e K J =
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x r
          (m + 1 + 1) T2 n e K
          (Fin.cons i (Fin.cons i J)) := by
    intro i K J
    set ωK : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace r I x :=
      (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
        (fun k => g.inner x (e (K k))) with hωK
    have htuple : (fun k : Fin (m + 1 + 1) =>
          e ((Fin.cons i (Fin.cons i J) : Fin (m + 1 + 1) → Fin n) k)) =
        Fin.cons (e i) (Fin.cons (e i) (fun k : Fin m => e (J k))) := by
      funext k
      refine Fin.cases ?_ ?_ k
      · simp
      · intro j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro l; simp
    have hbridge := secondCovGrad_eval_eq_tensorSecondCovDeriv (I := I) (M := M) g r m w
      (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame_smooth (I := I) g x i)
      (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame_smooth (I := I) g x i) x ωK
      (fun k : Fin m => e (J k))
    change ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace r I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace m I x from
          DifferentialGeometry.Geometry.Curvature.tensorSecondCovDeriv (I := I) g r m
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x i)
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x i)
            (fun y : M => w.toSection y) x) ωK) (fun k : Fin m => e (J k)) =
      ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace r I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1 + 1) I x
          from T2) ωK)
        (fun k : Fin (m + 1 + 1) =>
          e ((Fin.cons i (Fin.cons i J) : Fin (m + 1 + 1) → Fin n) k))
    rw [htuple, hT2_def]
    exact hbridge.symm
  have hdiag_term : ∀ i : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g r m x
          (DifferentialGeometry.Geometry.Curvature.tensorSecondCovDeriv (I := I) g r m
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x i)
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x i)
            (fun y : M => w.toSection y) x) =
        ∑ K : Fin r → Fin n, ∑ J : Fin m → Fin n,
          (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x r
            (m + 1 + 1) T2 n e K
            (Fin.cons i (Fin.cons i J))) ^ 2 := by
    intro i
    rw [riemannianFiberNormSq_eq_sum_fiberNormSqComponent_sq_of_orthonormalFrame (I := I) (M := M) g
      r m x _ e hn_def
      horth]
    refine Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun J _ => ?_))
    rw [hcomp i K J]
  rw [riemannianFiberNormSq_eq_sum_fiberNormSqComponent_sq_of_orthonormalFrame (I := I) (M := M) g r
    (m + 1 + 1) x T2 e
    hn_def horth]
  rw [Finset.sum_congr rfl (fun i _ => hdiag_term i)]
  have hfull : ∀ K : Fin r → Fin n,
      (∑ J : Fin (m + 1 + 1) → Fin n,
          (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x r
            (m + 1 + 1) T2 n e K
            J) ^ 2) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ J : Fin m → Fin n,
          (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x r
            (m + 1 + 1) T2 n e K
            (Fin.cons a (Fin.cons b J))) ^ 2 := by
    intro K
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1 + 1) => Fin n))
          (fun pr : Fin n × (Fin (m + 1) → Fin n) =>
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x r
              (m + 1 + 1) T2 n e K
              (Fin.cons pr.1 pr.2)) ^ 2)
          (fun J'' : Fin (m + 1 + 1) → Fin n =>
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x r
              (m + 1 + 1) T2 n e K
              J'') ^ 2)
          (fun pr => by simp [Fin.consEquiv])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Fin n))
          (fun pr : Fin n × (Fin m → Fin n) =>
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x r
              (m + 1 + 1) T2 n e K
              (Fin.cons a (Fin.cons pr.1 pr.2))) ^ 2)
          (fun J' : Fin (m + 1) → Fin n =>
            (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x r
              (m + 1 + 1) T2 n e K
              (Fin.cons a J')) ^ 2)
          (fun pr => by simp [Fin.consEquiv])]
    rw [Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun K _ => ?_)
  rw [hfull K]
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact Finset.single_le_sum (f := fun b : Fin n =>
      ∑ J : Fin m → Fin n,
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x r
          (m + 1 + 1) T2 n e K
          (Fin.cons i (Fin.cons b J))) ^ 2)
    (fun b _ => Finset.sum_nonneg (fun J _ => sq_nonneg _)) (Finset.mem_univ i)

omit [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem rawConnLap_innerWith_sqrt_finrank_bound_rs
    (g : SmoothRiemannianMetric I M) (r m : ℕ)
    (w : Integration.L2.SmoothSections.SmoothCcTensor g r m) (x : M) :
    |DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
        ((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r m w).toFun x) (w.toFun x)| ≤
      Real.sqrt (Module.finrank ℝ E : ℝ) *
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r m x (w.toSection x)) *
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (m + 1 + 1) x
          ((covGrad (I := I) (M := M) g r (m + 1)
            (covGrad (I := I) (M := M) g r m w)).toSection x)) := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  set aw : ℝ := riemannianFiberNormSq (I := I) (M := M) g r m x (w.toSection x) with haw_def
  set cw : ℝ := riemannianFiberNormSq (I := I) (M := M) g r (m + 1 + 1) x
      ((covGrad (I := I) (M := M) g r (m + 1)
        (covGrad (I := I) (M := M) g r m w)).toSection x) with hcw_def
  have haw_nn : 0 ≤ aw := riemannianFiberNormSq_nonneg (I := I) (M := M) g r m x _
  have hcw_nn : 0 ≤ cw := riemannianFiberNormSq_nonneg (I := I) (M := M) g r (m + 1 + 1) x _
  set D : Fin n → DifferentialGeometry.Geometry.TensorField.TensorRSSpace r m I x :=
    fun i => DifferentialGeometry.Geometry.Curvature.tensorSecondCovDeriv (I := I) g r m
      (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x i)
      (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x i)
      (fun y : M => w.toSection y) x with hD_def
  have htrace : (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r m w).toFun x =
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (∑ i : Fin n, D i) := by
    have h1 : (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r m w).toFun x =
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
          ((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r m w).toSection x) := rfl
    rw [h1, DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth_toSection_apply
      (I := I) (M := M) g r m w x,
      DifferentialGeometry.Geometry.Curvature.rawTensorConnLap_eq_frame_trace_secondCovDeriv
        (I := I) g r m
        (fun y : M => w.toSection y) x]
  have hsum_aux : ∀ (s' : Finset (Fin n)),
      DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (∑ i ∈ s', D i)) (w.toFun x) =
        ∑ i ∈ s', DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (D i)) (w.toFun x) := by
    intro s'
    induction s' using Finset.induction with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel_zero]
        exact DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_zero_left (I := I) (M := M) g r m x (w.toFun x)
    | insert i₀ s'' hi₀ ih =>
        rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel_add,
          DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_add_left, ih]
  have hsum : DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
        ((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r m w).toFun x) (w.toFun x) =
      ∑ i : Fin n, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (D i)) (w.toFun x) := by
    rw [htrace]
    exact hsum_aux Finset.univ
  set rr : Fin n → ℝ := fun i => riemannianFiberNormSq (I := I) (M := M) g r m x (D i) with hrr_def
  have hrr_nn : ∀ i, 0 ≤ rr i := fun i =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g r m x (D i)
  have hCSi : ∀ i, |DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (D i)) (w.toFun x)| ≤
      Real.sqrt (rr i) * Real.sqrt aw := by
    intro i
    have hsq := DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_sq_le_mul (I := I) (M := M) g r m x
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (D i)) (w.toFun x)
    have hDi_self : DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (D i))
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (D i)) = rr i := by
      rw [show rr i = riemannianFiberNormSq (I := I) (M := M) g r m x (D i) from rfl,
        riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r m x (D i)]
    have hw_self : DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
        (w.toFun x) (w.toFun x) = aw := by
      rw [show aw = riemannianFiberNormSq (I := I) (M := M) g r m x (w.toSection x) from rfl,
        riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r m x (w.toSection x)]
      rfl
    rw [hDi_self, hw_self] at hsq
    have habs : |DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (D i)) (w.toFun x)| ≤ Real.sqrt (rr i * aw) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (hrr_nn i)] at habs
    exact habs
  rw [hsum]
  have hstep1 : |∑ i : Fin n, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (D i)) (w.toFun x)| ≤
      ∑ i : Fin n, Real.sqrt (rr i) * Real.sqrt aw := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact Finset.sum_le_sum (fun i _ => hCSi i)
  have hdiscrete : (∑ i : Fin n, Real.sqrt (rr i)) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, rr i := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun i => Real.sqrt (rr i))
    have hone : ∑ _i : Fin n, (1 : ℝ) ^ 2 = (n : ℝ) := by
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    have hsqrt_sq : ∑ i : Fin n, Real.sqrt (rr i) ^ 2 = ∑ i : Fin n, rr i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Real.sq_sqrt (hrr_nn i)]
    have hlhs : (∑ i : Fin n, (1 : ℝ) * Real.sqrt (rr i)) = ∑ i : Fin n, Real.sqrt (rr i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_); rw [one_mul]
    rw [hlhs, hone, hsqrt_sq] at hcs
    exact hcs
  have hdiag : ∑ i : Fin n, rr i ≤ cw :=
    secondCovDeriv_frame_diag_fiberNormSq_sum_le_rs (I := I) (M := M) g r m w x
  have hsum_sqrt_nn : 0 ≤ ∑ i : Fin n, Real.sqrt (rr i) :=
    Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsum_r_nn : 0 ≤ ∑ i : Fin n, rr i := Finset.sum_nonneg (fun i _ => hrr_nn i)
  have hsqrt_bound : ∑ i : Fin n, Real.sqrt (rr i) ≤
      Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt cw := by
    have h1 : ∑ i : Fin n, Real.sqrt (rr i) ≤ Real.sqrt ((n : ℝ) * ∑ i : Fin n, rr i) := by
      rw [← Real.sqrt_sq hsum_sqrt_nn]
      exact Real.sqrt_le_sqrt hdiscrete
    have h2 : Real.sqrt ((n : ℝ) * ∑ i : Fin n, rr i) ≤ Real.sqrt ((n : ℝ) * cw) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiag hn_nn)
    have h3 : Real.sqrt ((n : ℝ) * cw) = Real.sqrt (n : ℝ) * Real.sqrt cw :=
      Real.sqrt_mul hn_nn cw
    calc ∑ i : Fin n, Real.sqrt (rr i)
        ≤ Real.sqrt ((n : ℝ) * ∑ i : Fin n, rr i) := h1
      _ ≤ Real.sqrt ((n : ℝ) * cw) := h2
      _ = Real.sqrt (n : ℝ) * Real.sqrt cw := h3
      _ = Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt cw := by rw [hn_def]
  calc |∑ i : Fin n, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (D i)) (w.toFun x)|
      ≤ ∑ i : Fin n, Real.sqrt (rr i) * Real.sqrt aw := hstep1
    _ = (∑ i : Fin n, Real.sqrt (rr i)) * Real.sqrt aw := by rw [← Finset.sum_mul]
    _ ≤ (Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt cw) * Real.sqrt aw := by
        exact mul_le_mul_of_nonneg_right hsqrt_bound (Real.sqrt_nonneg _)
    _ = Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt aw * Real.sqrt cw := by ring

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem mfderiv_riemannianFiberNormSq_eq_two_mul_covDeriv_inner_rs
    (g : SmoothRiemannianMetric I M) (r p : ℕ)
    (Q : Integration.L2.SmoothSections.SmoothCcTensor g r p) (x : M) (v : TangentSpace I x) :
    mvfderiv (I := I)
        (fun y : M => riemannianFiberNormSq (I := I) (M := M) g r p y (Q.toSection y)) x v =
      2 * DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r p x
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
          (tensorCovDerivAt (I := I) (M := M) g r p Q x v))
        (Q.toFun x) := by
  classical
  have hfun : (fun y : M => riemannianFiberNormSq (I := I) (M := M) g r p y (Q.toSection y)) =
      fun y : M => DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r p y
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Q.toSection y))
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Q.toSection y)) := by
    funext y
    rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r p y (Q.toSection y)]
  rw [hfun]
  rw [show mvfderiv (I := I)
        (fun y : M => DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r p y
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Q.toSection y))
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Q.toSection y))) x v =
      mfderiv I 𝓘(ℝ, ℝ)
        (fun y : M => DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r p y
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Q.toSection y))
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Q.toSection y))) x v from rfl]
  rw [DifferentialGeometry.Geometry.Connection.tensorInnerPointwise_hasMFDerivAt_metricCompatible
    (I := I) (M := M) g r p Q.toSection Q.toSection x v]
  have hbridge : DifferentialGeometry.Geometry.Metric.PointwiseInner.covariantTensorInnerPointwise (I := I) (M := M) (r + p) g x
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          (DifferentialGeometry.Geometry.Connection.loweredCovDerivAt (I := I)
            (M := M) g r p Q.toSection x v))
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          (DifferentialGeometry.Geometry.Connection.liftedTensorSection (I := I)
            (M := M) g r p Q.toSection x)) =
      DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r p x
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
          (tensorCovDerivAt (I := I) (M := M) g r p Q x v))
        (Q.toFun x) := by
    rw [show DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r p x
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
            (tensorCovDerivAt (I := I) (M := M) g r p Q x v))
          (Q.toFun x) =
        DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r p x
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
            (tensorCovDerivAt (I := I) (M := M) g r p Q x v))
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Q.toSection x)) from rfl]
    unfold DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise
    rw [show DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices (I := I) (M := M) g r p x
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
            (tensorCovDerivAt (I := I) (M := M) g r p Q x v)) =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          (DifferentialGeometry.Geometry.Connection.loweredCovDerivAt (I := I)
            (M := M) g r p Q.toSection x v) from by
      rw [tensorCovDerivAt_def (I := I) (M := M) g r p Q x v]
      exact (DifferentialGeometry.Geometry.Connection.loweredCovDerivAt_eq_lower_tensorCovDerivAt_rs
        (I := I) (M := M) g r p Q.toSection x v).symm]
    rw [show DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices (I := I) (M := M) g r p x
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Q.toSection x)) =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          (DifferentialGeometry.Geometry.Connection.liftedTensorSection (I := I)
            (M := M) g r p Q.toSection x) from
      (DifferentialGeometry.Geometry.Connection.toModel_liftedTensorSection
        (I := I) (M := M) g r p Q.toSection x).symm]
  rw [hbridge]
  rw [DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_0s_symm (I := I) (M := M) g x (r + p)
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.Connection.liftedTensorSection (I := I)
          (M := M) g r p Q.toSection x))
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.Connection.loweredCovDerivAt (I := I)
          (M := M) g r p Q.toSection x v))]
  rw [hbridge]
  ring

omit [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem kato_mfderiv_riemannianFiberNormSq_frame_sum_le_rs
    (g : SmoothRiemannianMetric I M) (r p : ℕ)
    (Q : Integration.L2.SmoothSections.SmoothCcTensor g r p) (x : M) :
    ∑ a : Fin (Module.finrank ℝ E),
        (mvfderiv (I := I)
          (fun y : M => riemannianFiberNormSq (I := I) (M := M) g r p y (Q.toSection y)) x
          (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x a x)) ^ 2 ≤
      4 * riemannianFiberNormSq (I := I) (M := M) g r p x (Q.toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g r (p + 1) x
          ((covGrad (I := I) (M := M) g r p Q).toSection x) := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  set e : Fin n → TangentSpace I x :=
    fun a => DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x a x with he_def
  have horth : ∀ a b : Fin n, g.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0 := by
    intro a b
    rw [he_def]
    exact DifferentialGeometry.Geometry.Connection.smoothOrthoFrame_orthonormal_at_center
      (I := I) g x a b
  set rQ : ℝ := riemannianFiberNormSq (I := I) (M := M) g r p x (Q.toSection x) with hrQ_def
  have hrQ_nn : 0 ≤ rQ := riemannianFiberNormSq_nonneg (I := I) (M := M) g r p x (Q.toSection x)
  set V : Fin n → DifferentialGeometry.Geometry.TensorField.TensorRSSpace r p I x :=
    fun a => tensorCovDerivAt (I := I) (M := M) g r p Q x (e a) with hV_def
  set ss : Fin n → ℝ := fun a => riemannianFiberNormSq (I := I) (M := M) g r p x (V a) with hss_def
  have hss_nn : ∀ a, 0 ≤ ss a := fun a =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g r p x (V a)
  have hterm : ∀ a : Fin n,
      (mvfderiv (I := I)
        (fun y : M => riemannianFiberNormSq (I := I) (M := M) g r p y (Q.toSection y)) x (e a)) ^ 2
          ≤
        4 * ss a * rQ := by
    intro a
    rw [mfderiv_riemannianFiberNormSq_eq_two_mul_covDeriv_inner_rs (I := I) (M := M) g r p Q x
      (e a)]
    have hsq := DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_sq_le_mul (I := I) (M := M) g r p x
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (V a)) (Q.toFun x)
    have hVself : DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r p x
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (V a))
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (V a)) = ss a := by
      rw [show ss a = riemannianFiberNormSq (I := I) (M := M) g r p x (V a) from rfl,
        riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r p x (V a)]
    have hQself : DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r p x
        (Q.toFun x) (Q.toFun x) = rQ := by
      rw [show rQ = riemannianFiberNormSq (I := I) (M := M) g r p x (Q.toSection x) from rfl,
        riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r p x (Q.toSection x)]
      rfl
    rw [hVself, hQself] at hsq
    have hVa_eq : DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (V a) =
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
          (tensorCovDerivAt (I := I) (M := M) g r p Q x (e a)) := by
      rw [hV_def]
    rw [hVa_eq] at hsq ⊢
    nlinarith only [hsq]
  have hframe : ∑ a : Fin n, ss a =
      riemannianFiberNormSq (I := I) (M := M) g r (p + 1) x
        ((covGrad (I := I) (M := M) g r p Q).toSection x) := by
    rw [covGrad_toSection_apply (I := I) (M := M) g r p Q x]
    let : (leviCivitaConnection (I := I) g).ContMDiffCovariantDerivative ∞ := by
      exact
        (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g)
    change (∑ a : Fin n, ss a) =
      riemannianFiberNormSq (I := I) (M := M) g r (p + 1) x
        (DifferentialGeometry.Geometry.TensorField.Reindexing.CovariantSlot.covGradBundleEquiv r p x
          ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r p
            (leviCivitaConnection (I := I) g)).toFun
            (fun y : M => Q.toSection y) x))
    rw [riemannianFiberNormSq_covGradBundleEquiv_eq_sum_frame_rs (I := I) (M := M) g r p x
      (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r p (leviCivitaConnection (I := I) g)
        Q.toSection x) e hn_def horth]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hss_def, hV_def]
    rfl
  calc ∑ a : Fin n,
        (mvfderiv (I := I)
          (fun y : M => riemannianFiberNormSq (I := I) (M := M) g r p y (Q.toSection y)) x
          (e a)) ^ 2
      ≤ ∑ a : Fin n, 4 * ss a * rQ := Finset.sum_le_sum (fun a _ => hterm a)
    _ = 4 * (∑ a : Fin n, ss a) * rQ := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = 4 * rQ * riemannianFiberNormSq (I := I) (M := M) g r (p + 1) x
          ((covGrad (I := I) (M := M) g r p Q).toSection x) := by rw [hframe]; ring

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem prependCovGradSlot_fiberNormSq_frame_sum_rs
    (g : SmoothRiemannianMetric I M) (r t : ℕ) (ζ : C^∞⟮I, M; ℝ⟯)
    (S : Integration.L2.SmoothSections.SmoothCcTensor g r t) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r (t + 1) x
        ((Spectral.Tensor.CovGrad.Bridge.prependCovGradSlot (I := I) (M := M) g r t ζ S).toSection x) =
      (∑ a : Fin (Module.finrank ℝ E),
          (mvfderiv (I := I) (ζ : M → ℝ) x
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x a x)) ^ 2) *
        riemannianFiberNormSq (I := I) (M := M) g r t x (S.toSection x) := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  set e : Fin n → TangentSpace I x :=
    fun a => DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x a x with he_def
  have horth : ∀ a b : Fin n, g.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0 := by
    intro a b
    rw [he_def]
    exact DifferentialGeometry.Geometry.Connection.smoothOrthoFrame_orthonormal_at_center
      (I := I) g x a b
  rw [Spectral.Tensor.CovGrad.Bridge.prependCovGradSlot_toSection_apply (I := I) (M := M) g r t ζ S x]
  rw [riemannianFiberNormSq_covGradBundleEquiv_eq_sum_frame_rs (I := I) (M := M) g r t x
    ((mvfderiv (I := I) (ζ : M → ℝ) x).smulRight (S.toSection x)) e hn_def horth]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [ContinuousLinearMap.smulRight_apply]
  rw [show ((mvfderiv (I := I) (ζ : M → ℝ) x (e a)) • S.toSection x :
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace r t I x) =
      (mvfderiv (I := I) (ζ : M → ℝ) x (e a)) • S.toSection x from rfl]
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r t x
    ((mvfderiv (I := I) (ζ : M → ℝ) x (e a)) • S.toSection x),
    riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r t x (S.toSection x)]
  rw [DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel_smul,
    DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_smul_left, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_smul_right]
  rw [he_def]
  ring

end GeneralValenceRS

end DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm

end
