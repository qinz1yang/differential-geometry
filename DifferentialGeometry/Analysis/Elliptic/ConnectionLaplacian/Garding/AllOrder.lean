module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.CurvatureCrossTerm
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.IntegratedSecondOrder
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Intrinsic.RoughLaplacianSecondDerivative
public import DifferentialGeometry.Analysis.Sobolev.Embedding.ConnectionLaplacian.OrderDropping
public import DifferentialGeometry.Analysis.Sobolev.Embedding.Reverse.Hebey
public import DifferentialGeometry.Analysis.Calculus.CovariantDerivative.HomFieldAction
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Pointwise.FirstOrder.Section
public import DifferentialGeometry.Analysis.Estimates.QuadraticBootstrap

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem exists_secondCovGrad_l2NormSq_le_rawConnLap_covariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ S : SmoothCcTensor g 0 s,
        Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 (s + 1 + 1)
            (covGrad (I := I) (M := M) g 0 (s + 1)
              (covGrad (I := I) (M := M) g 0 s S)).toFun ^ 2 ≤
          Cg *
            (Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S).toFun ^ 2 +
              Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 s S.toFun ^ 2) := by
  obtain ⟨Ccross, hCcross, hcross⟩ := exists_integrated_curvatureCrossBound (I := I) (M := M) g s
  refine ⟨2 + 2 * Ccross, by positivity, fun S => ?_⟩
  exact secondCovGrad_l2NormSq_le_of_cross_bound (I := I) (M := M) g s S Ccross hCcross (hcross S)

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem norm_iteratedCovGrad_comp
    (g : SmoothRiemannianMetric I M) (s j i : ℕ) (S : SmoothCcTensor g 0 s) :
    ‖iteratedCovGrad g 0 (s + j) i (iteratedCovGrad g 0 s j S)‖ =
      ‖iteratedCovGrad g 0 s (j + i) S‖ := by
  have hsq :
      ‖iteratedCovGrad g 0 (s + j) i (iteratedCovGrad g 0 s j S)‖ ^ 2 =
        ‖iteratedCovGrad g 0 s (j + i) S‖ ^ 2 := by
    rw [← tensorL2Norm_toFun_eq_norm (I := I) (M := M) g
        (iteratedCovGrad g 0 (s + j) i (iteratedCovGrad g 0 s j S)),
      ← tensorL2Norm_toFun_eq_norm (I := I) (M := M) g (iteratedCovGrad g 0 s (j + i) S),
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq (I := I) (M := M) g
        ((s + j) + i) (iteratedCovGrad g 0 (s + j) i (iteratedCovGrad g 0 s j S)),
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq (I := I) (M := M) g
        (s + (j + i)) (iteratedCovGrad g 0 s (j + i) S)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g 0 s j i S x
  have h1 : 0 ≤ ‖iteratedCovGrad g 0 (s + j) i (iteratedCovGrad g 0 s j S)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖iteratedCovGrad g 0 s (j + i) S‖ := norm_nonneg _
  nlinarith [hsq, h1, h2]

theorem exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ K : ℕ → ℝ, (∀ p, 0 ≤ K p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g 0 s),
        ‖iteratedCovGrad g 0 (s + 1) p (pointwiseTensorCurv (I := I) (M := M) g s S)‖ ≤
          K p * ∑ a ∈ Finset.range (p + 2), ‖iteratedCovGrad g 0 s a S‖ := by
  classical
  obtain ⟨H_R, H_dR, hsec⟩ :=
    exists_pointwiseTensorCurv_firstOrder_homField_section (I := I) (M := M) g s
  obtain ⟨ccR, hccR_nn, hccR⟩ :=
    Calculus.CovariantDerivative.exists_homTensorRSFieldApply_on_jet_iteratedCovGrad_window_bound (I := I) (M := M) g 0 s 1 (s + 1) H_R
  obtain ⟨ccdR, hccdR_nn, hccdR⟩ :=
    Calculus.CovariantDerivative.exists_homTensorRSFieldApply_on_jet_iteratedCovGrad_window_bound (I := I) (M := M) g 0 s 0 (s + 1) H_dR
  refine ⟨fun p => Real.sqrt (2 * ccR p + 2 * ccdR p), fun p => Real.sqrt_nonneg _,
    fun p S => ?_⟩
  set Kp : ℝ := Real.sqrt (2 * ccR p + 2 * ccdR p) with hKp_def
  have hKp_nn : 0 ≤ Kp := Real.sqrt_nonneg _
  have hKp_sq : Kp ^ 2 = 2 * ccR p + 2 * ccdR p := by
    rw [hKp_def, Real.sq_sqrt (by have := hccR_nn p; have := hccdR_nn p; linarith)]
  set riemannianFiberNormSqS : ℕ → M → ℝ := fun a x =>
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + a) x ((iteratedCovGrad g 0 s a S).toSection x)
    with hriemannianFiberNormSqS_def
  have hriemannianFiberNormSqS_nn : ∀ a x, 0 ≤ riemannianFiberNormSqS a x := fun a x =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s + a) x _
  set AR : SmoothCcTensor g 0 (s + 1) :=
    DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (s + 1) (s + 1) H_R
      (covGrad (I := I) (M := M) g 0 s S)
    with hAR_def
  set AdR : SmoothCcTensor g 0 (s + 1) :=
    DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 s (s + 1) H_dR S with hAdR_def
  have hgradsplit :
      iteratedCovGrad g 0 (s + 1) p (pointwiseTensorCurv (I := I) (M := M) g s S) =
        iteratedCovGrad g 0 (s + 1) p AR + iteratedCovGrad g 0 (s + 1) p AdR := by
    rw [hsec S, ← hAR_def, ← hAdR_def, iteratedCovGrad_add (I := I) (M := M) g 0 (s + 1) p]
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
          ((iteratedCovGrad g 0 (s + 1) p (pointwiseTensorCurv (I := I) (M := M) g s S)).toSection
            x) ≤
        Kp ^ 2 * ∑ a ∈ Finset.range (p + 2), riemannianFiberNormSqS a x := by
    intro x
    have happ :
        (iteratedCovGrad g 0 (s + 1) p (pointwiseTensorCurv (I := I) (M := M) g s S)).toSection x =
          (iteratedCovGrad g 0 (s + 1) p AR).toSection x +
            (iteratedCovGrad g 0 (s + 1) p AdR).toSection x := by
      rw [hgradsplit, SmoothCcTensor.toSection_add]; rfl
    rw [happ]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g 0 ((s + 1) + p) x
      ((iteratedCovGrad g 0 (s + 1) p AR).toSection x)
      ((iteratedCovGrad g 0 (s + 1) p AdR).toSection x)) ?_
    have hAR_w : riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
          ((iteratedCovGrad g 0 (s + 1) p AR).toSection x) ≤
        ccR p * ∑ i ∈ Finset.range (1 + p), riemannianFiberNormSqS (i + 1) x := by
      have h := hccR S p x
      rw [hriemannianFiberNormSqS_def]
      have hcov : iteratedCovGrad g 0 s 1 S = covGrad (I := I) (M := M) g 0 s S := by
        rfl
      rw [hcov] at h
      have hAR_eq :
          DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (s + 1) (s + 1) H_R
              (covGrad (I := I) (M := M) g 0 s S) = AR := hAR_def.symm
      rw [hAR_eq] at h
      exact h
    have hAdR_w : riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
          ((iteratedCovGrad g 0 (s + 1) p AdR).toSection x) ≤
        ccdR p * ∑ i ∈ Finset.range (1 + p), riemannianFiberNormSqS i x := by
      have h := hccdR S p x
      have hreidx : ∀ i, riemannianFiberNormSq (I := I) (M := M) g 0 (s + (i + 0)) x
            ((iteratedCovGrad g 0 s (i + 0) S).toSection x) = riemannianFiberNormSqS i x := by
        intro i; rw [hriemannianFiberNormSqS_def]; simp only [Nat.add_zero]
      rw [Finset.sum_congr rfl (fun i _ => hreidx i)] at h
      rw [iteratedCovGrad_zero] at h
      have hAdR_eq :
          DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 (s + 0) (s + 1) H_dR S = AdR := by
        change DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g 0 s (s + 1) H_dR S = AdR
        exact hAdR_def.symm
      rw [hAdR_eq] at h
      exact h
    have hsubR : ∑ i ∈ Finset.range (1 + p), riemannianFiberNormSqS (i + 1) x ≤
        ∑ a ∈ Finset.range (p + 2), riemannianFiberNormSqS a x := by
      have hIco : ∑ i ∈ Finset.range (1 + p), riemannianFiberNormSqS (i + 1) x =
          ∑ a ∈ Finset.Ico 1 (1 + (1 + p)), riemannianFiberNormSqS a x := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr (by congr 1; omega) (fun i _ => by rw [Nat.add_comm 1 i])
      rw [hIco]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hriemannianFiberNormSqS_nn a x)
      intro a ha
      rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega
    have hsubdR : ∑ i ∈ Finset.range (1 + p), riemannianFiberNormSqS i x ≤
        ∑ a ∈ Finset.range (p + 2), riemannianFiberNormSqS a x := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hriemannianFiberNormSqS_nn a x)
      intro a ha
      rw [Finset.mem_range] at ha ⊢; omega
    set FULL : ℝ := ∑ a ∈ Finset.range (p + 2), riemannianFiberNormSqS a x with hFULL_def
    have hFULL_nn : 0 ≤ FULL := Finset.sum_nonneg (fun a _ => hriemannianFiberNormSqS_nn a x)
    rw [hKp_sq]
    calc 2 * riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
              ((iteratedCovGrad g 0 (s + 1) p AR).toSection x) +
            2 * riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
              ((iteratedCovGrad g 0 (s + 1) p AdR).toSection x)
        ≤ 2 * (ccR p * ∑ i ∈ Finset.range (1 + p), riemannianFiberNormSqS (i + 1) x) +
            2 * (ccdR p * ∑ i ∈ Finset.range (1 + p), riemannianFiberNormSqS i x) :=
          add_le_add (by linarith [hAR_w]) (by linarith [hAdR_w])
      _ ≤ 2 * (ccR p * FULL) + 2 * (ccdR p * FULL) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsubR (hccR_nn p)) (by norm_num)
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsubdR (hccdR_nn p)) (by norm_num)
      _ = (2 * ccR p + 2 * ccdR p) * FULL := by ring
  have hL2 := Integration.L2.Tensor.tensorL2Norm_le_of_pointwise_fiberNormSq_bound_sum (I := I) (M := M) g
    (c := (s + 1) + p) (p + 2) (fun a => s + a) (fun a => iteratedCovGrad g 0 s a S)
    (iteratedCovGrad g 0 (s + 1) p (pointwiseTensorCurv (I := I) (M := M) g s S)) Kp hKp_nn
    (fun x => by simpa only [hriemannianFiberNormSqS_def] using hpt x)
  simpa only using hL2

private theorem iteratedRoughLapGrad_commutator_l2Norm_le
    (g : SmoothRiemannianMetric I M) (m : ℕ) :
    ∀ s : ℕ, ∃ Cfun : ℕ → ℝ, (∀ p, 0 ≤ Cfun p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g 0 s),
        ‖iteratedCovGrad g 0 (s + m) p
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) -
              iteratedCovGrad g 0 s m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S))‖ ≤
          Cfun p * ∑ a ∈ Finset.range (m + p + 1), ‖iteratedCovGrad g 0 s a S‖ := by
  induction m with
  | zero =>
    intro s
    refine ⟨fun _ => 0, fun _ => le_refl _, fun p S => ?_⟩
    have hcomm0 :
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 0) (iteratedCovGrad g 0 s 0 S) -
            iteratedCovGrad g 0 s 0 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S) =
          (0 : SmoothCcTensor g 0 (s + 0)) := by
      simp only [iteratedCovGrad_zero, Nat.add_zero, sub_self]
    rw [hcomm0]
    have hz : iteratedCovGrad g 0 (s + 0) p (0 : SmoothCcTensor g 0 (s + 0)) =
        (0 : SmoothCcTensor g 0 (s + 0 + p)) := by
      have := iteratedCovGrad_sub (I := I) (M := M) g 0 (s + 0) p
        (0 : SmoothCcTensor g 0 (s + 0)) (0 : SmoothCcTensor g 0 (s + 0))
      simpa using this
    rw [hz, norm_zero]
    exact mul_nonneg (le_refl 0) (Finset.sum_nonneg (fun a _ => norm_nonneg _))
  | succ m ih =>
    intro s
    obtain ⟨Cm, hCm_nn, hCm⟩ := ih s
    obtain ⟨K, hK_nn, hK⟩ :=
      exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le (I := I) (M := M) g (s + m)
    refine ⟨fun p => K p + Cm (p + 1), fun p => add_nonneg (hK_nn p) (hCm_nn (p + 1)),
      fun p S => ?_⟩
    have hsplit :
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + (m + 1)) (iteratedCovGrad g 0 s (m + 1) S) -
            iteratedCovGrad g 0 s (m + 1) (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S) =
          pointwiseTensorCurv (I := I) (M := M) g (s + m) (iteratedCovGrad g 0 s m S) +
            covGrad (I := I) (M := M) g 0 (s + m)
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) -
                iteratedCovGrad g 0 s m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)) := by
      rw [iteratedCovGrad_succ (I := I) (M := M) g 0 s m S,
        iteratedCovGrad_succ (I := I) (M := M) g 0 s m
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)]
      change DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + m + 1)
            (covGrad (I := I) (M := M) g 0 (s + m) (iteratedCovGrad g 0 s m S)) -
          covGrad (I := I) (M := M) g 0 (s + m)
            (iteratedCovGrad g 0 s m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)) =
        pointwiseTensorCurv (I := I) (M := M) g (s + m) (iteratedCovGrad g 0 s m S) +
          covGrad (I := I) (M := M) g 0 (s + m)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) -
              iteratedCovGrad g 0 s m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S))
      rw [pointwiseTensorCurv_commutator_eq (I := I) (M := M) g (s + m)
          (iteratedCovGrad g 0 s m S),
        covGrad_sub (I := I) (M := M) g 0 (s + m)]
      abel
    set comm_m : SmoothCcTensor g 0 (s + m) :=
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) -
        iteratedCovGrad g 0 s m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S) with hcomm_m
    set gradm : SmoothCcTensor g 0 (s + m) := iteratedCovGrad g 0 s m S with hgradm
    set fullSum : ℝ := ∑ a ∈ Finset.range (m + 1 + p + 1),
      ‖iteratedCovGrad g 0 s a S‖ with hfullSum
    have hfullSum_nn : 0 ≤ fullSum :=
      Finset.sum_nonneg (fun a _ => norm_nonneg _)
    rw [hsplit, iteratedCovGrad_add (I := I) (M := M) g 0 (s + (m + 1)) p]
    refine le_trans (norm_add_le _ _) ?_
    have harm1 :
        ‖iteratedCovGrad g 0 (s + (m + 1)) p
            (pointwiseTensorCurv (I := I) (M := M) g (s + m) gradm)‖ ≤
          K p * fullSum := by
      have hKb := hK p gradm
      have hreindex : ∀ a, ‖iteratedCovGrad g 0 (s + m) a gradm‖ =
          ‖iteratedCovGrad g 0 s (m + a) S‖ := by
        intro a
        rw [hgradm, norm_iteratedCovGrad_comp (I := I) (M := M) g s m a S]
      rw [Finset.sum_congr rfl (fun a _ => hreindex a)] at hKb
      have hsub : ∑ a ∈ Finset.range (p + 2), ‖iteratedCovGrad g 0 s (m + a) S‖ ≤ fullSum := by
        rw [hfullSum]
        have hIco : ∑ a ∈ Finset.range (p + 2), ‖iteratedCovGrad g 0 s (m + a) S‖ =
            ∑ b ∈ Finset.Ico m (m + (p + 2)), ‖iteratedCovGrad g 0 s b S‖ := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr ?_ (fun a _ => rfl)
          congr 1
          omega
        rw [hIco]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
        intro b hb
        rw [Finset.mem_Ico] at hb
        rw [Finset.mem_range]
        omega
      calc ‖iteratedCovGrad g 0 (s + (m + 1)) p
              (pointwiseTensorCurv (I := I) (M := M) g (s + m) gradm)‖
          ≤ K p * ∑ a ∈ Finset.range (p + 2), ‖iteratedCovGrad g 0 s (m + a) S‖ := hKb
        _ ≤ K p * fullSum := mul_le_mul_of_nonneg_left hsub (hK_nn p)
    have harm2 :
        ‖iteratedCovGrad g 0 (s + (m + 1)) p
            (covGrad (I := I) (M := M) g 0 (s + m) comm_m)‖ ≤
          Cm (p + 1) * fullSum := by
      have hcomp :
          ‖iteratedCovGrad g 0 (s + (m + 1)) p
              (covGrad (I := I) (M := M) g 0 (s + m) comm_m)‖ =
            ‖iteratedCovGrad g 0 (s + m) (p + 1) comm_m‖ := by
        have h := norm_iteratedCovGrad_comp (I := I) (M := M) g (s + m) 1 p comm_m
        rw [Nat.add_comm 1 p] at h
        exact h
      rw [hcomp]
      have hCmb := hCm (p + 1) S
      rw [← hcomm_m] at hCmb
      have hsum_eq : ∑ a ∈ Finset.range (m + (p + 1) + 1), ‖iteratedCovGrad g 0 s a S‖ =
        fullSum := by
        rw [hfullSum, show m + (p + 1) + 1 = m + 1 + p + 1 from by omega]
      rw [hsum_eq] at hCmb
      exact hCmb
    have hfinal : K p * fullSum + Cm (p + 1) * fullSum =
        (K p + Cm (p + 1)) * fullSum := by ring
    calc ‖iteratedCovGrad g 0 (s + (m + 1)) p
            (pointwiseTensorCurv (I := I) (M := M) g (s + m) gradm)‖ +
          ‖iteratedCovGrad g 0 (s + (m + 1)) p
            (covGrad (I := I) (M := M) g 0 (s + m) comm_m)‖
        ≤ K p * fullSum + Cm (p + 1) * fullSum := add_le_add harm1 harm2
      _ = (K p + Cm (p + 1)) * fullSum := hfinal

theorem exists_iteratedRoughLapGrad_commutator_l2Norm_le
    (g : SmoothRiemannianMetric I M) (s m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g 0 s,
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) -
            iteratedCovGrad g 0 s m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
          C * ∑ a ∈ Finset.range (m + 1), ‖iteratedCovGrad g 0 s a S‖ := by
  obtain ⟨Cfun, _hCfun_nn, hbound⟩ :=
    iteratedRoughLapGrad_commutator_l2Norm_le (I := I) (M := M) g m s
  refine ⟨Cfun 0, _hCfun_nn 0, fun S => ?_⟩
  have h := hbound 0 S
  simpa only [iteratedCovGrad_zero, Nat.add_zero, Nat.add_zero] using h

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private theorem rawTensorConnLapIter_rawTensorConnLapSmooth
    (g : SmoothRiemannianMetric I M) (s : ℕ) (i : ℕ) (S : SmoothCcTensor g 0 s) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S) =
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s (i + 1) S := by
  induction i with
  | zero => rfl
  | succ n ih =>
    rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_succ (I := I) g 0 s n
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S),
        ih, DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_succ (I := I) g 0 s (n + 1) S]

private theorem exists_iteratedCovGrad_rawConnLap_l2Norm_le
    (g : SmoothRiemannianMetric I M) (a : ℕ) :
    ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g 0 s,
        ‖iteratedCovGrad g 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
          C * ∑ b ∈ Finset.range (a + 3), ‖iteratedCovGrad g 0 s b S‖ := by
  intro s
  obtain ⟨K, hK_one, hK⟩ :=
    exists_rawConnLap_l2Norm_le_secondCovGrad_l2Norm_covariantTensor (I := I) (M := M) g
  obtain ⟨Cfun, hCfun_nn, hCfun⟩ :=
    iteratedRoughLapGrad_commutator_l2Norm_le (I := I) (M := M) g a s
  have hK_nn : 0 ≤ K := le_trans (by norm_num) hK_one
  refine ⟨K + Cfun 0, add_nonneg hK_nn (hCfun_nn 0), fun S => ?_⟩
  set FULL : ℝ := ∑ b ∈ Finset.range (a + 3), ‖iteratedCovGrad g 0 s b S‖ with hFULL
  have hFULL_nn : 0 ≤ FULL := Finset.sum_nonneg (fun b _ => norm_nonneg _)
  have hlap_second :
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S)‖ ≤
        K * ‖iteratedCovGrad g 0 s (a + 2) S‖ := by
    have hgen := hK (s + a) (iteratedCovGrad g 0 s a S)
    rw [tensorL2Norm_toFun_eq_norm (I := I) (M := M) g
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S)),
      tensorL2Norm_toFun_eq_norm (I := I) (M := M) g
        (covGrad (I := I) (M := M) g 0 (s + a + 1)
          (covGrad (I := I) (M := M) g 0 (s + a) (iteratedCovGrad g 0 s a S)))] at hgen
    have hcomp :
        ‖covGrad (I := I) (M := M) g 0 (s + a + 1)
            (covGrad (I := I) (M := M) g 0 (s + a) (iteratedCovGrad g 0 s a S))‖ =
          ‖iteratedCovGrad g 0 s (a + 2) S‖ := by
      have h := norm_iteratedCovGrad_comp (I := I) (M := M) g s a 2 S
      have heq :
          iteratedCovGrad g 0 (s + a) 2 (iteratedCovGrad g 0 s a S) =
            covGrad (I := I) (M := M) g 0 (s + a + 1)
              (covGrad (I := I) (M := M) g 0 (s + a) (iteratedCovGrad g 0 s a S)) := rfl
      rw [heq] at h
      rw [h]
    rw [hcomp] at hgen
    exact hgen
  have hcomm :
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S) -
          iteratedCovGrad g 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
        Cfun 0 * ∑ b ∈ Finset.range (a + 1), ‖iteratedCovGrad g 0 s b S‖ := by
    have h := hCfun 0 S
    simpa only [iteratedCovGrad_zero, Nat.add_zero] using h
  have htri :
      ‖iteratedCovGrad g 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S)‖ +
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S) -
            iteratedCovGrad g 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)‖ := by
    have := norm_sub_le
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S))
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S) -
        iteratedCovGrad g 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S))
    simpa using this
  have hsecond_le : ‖iteratedCovGrad g 0 s (a + 2) S‖ ≤ FULL := by
    rw [hFULL]
    refine Finset.single_le_sum (f := fun b => ‖iteratedCovGrad g 0 s b S‖)
      (fun b _ => norm_nonneg _) ?_
    rw [Finset.mem_range]; omega
  have hsub_le : ∑ b ∈ Finset.range (a + 1), ‖iteratedCovGrad g 0 s b S‖ ≤ FULL := by
    rw [hFULL]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
    intro b hb; rw [Finset.mem_range] at hb ⊢; omega
  calc ‖iteratedCovGrad g 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)‖
      ≤ ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S)‖ +
          ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + a) (iteratedCovGrad g 0 s a S) -
            iteratedCovGrad g 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)‖ := htri
    _ ≤ K * ‖iteratedCovGrad g 0 s (a + 2) S‖ +
          Cfun 0 * ∑ b ∈ Finset.range (a + 1), ‖iteratedCovGrad g 0 s b S‖ :=
        add_le_add hlap_second hcomm
    _ ≤ K * FULL + Cfun 0 * FULL :=
        add_le_add (mul_le_mul_of_nonneg_left hsecond_le hK_nn)
          (mul_le_mul_of_nonneg_left hsub_le (hCfun_nn 0))
    _ = (K + Cfun 0) * FULL := by ring

theorem exists_iteratedCovGrad_rawConnLapIter_l2Norm_le
    (g : SmoothRiemannianMetric I M) (i : ℕ) :
    ∀ s : ℕ, ∃ Cfun : ℕ → ℝ, (∀ p, 0 ≤ Cfun p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g 0 s),
        ‖iteratedCovGrad g 0 s p (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S)‖ ≤
          Cfun p * ∑ b ∈ Finset.range (2 * i + p + 1), ‖iteratedCovGrad g 0 s b S‖ := by
  classical
  induction i with
  | zero =>
    intro s
    refine ⟨fun _ => 1, fun _ => by norm_num, fun p S => ?_⟩
    rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_zero, one_mul]
    refine Finset.single_le_sum (f := fun b => ‖iteratedCovGrad g 0 s b S‖)
      (fun b _ => norm_nonneg _) ?_
    rw [Finset.mem_range]; omega
  | succ i ih =>
    intro s
    obtain ⟨Cfun, hCfun_nn, hCfun⟩ := ih s
    set coef : ℕ → ℝ := fun a =>
      (exists_iteratedCovGrad_rawConnLap_l2Norm_le (I := I) (M := M) g a s).choose
      with hcoef_def
    have hcoef_nn : ∀ a, 0 ≤ coef a := fun a =>
      (exists_iteratedCovGrad_rawConnLap_l2Norm_le (I := I) (M := M) g a s).choose_spec.1
    have hcoef_bound : ∀ a (S : SmoothCcTensor g 0 s),
        ‖iteratedCovGrad g 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
          coef a * ∑ b ∈ Finset.range (a + 3), ‖iteratedCovGrad g 0 s b S‖ := fun a S =>
      (exists_iteratedCovGrad_rawConnLap_l2Norm_le (I := I) (M := M) g a s).choose_spec.2 S
    refine ⟨fun p => Cfun p * ∑ a ∈ Finset.range (2 * i + p + 1), coef a, fun p => ?_, fun p S =>
      ?_⟩
    · exact mul_nonneg (hCfun_nn p)
        (Finset.sum_nonneg (fun a _ => hcoef_nn a))
    · set FULL : ℝ := ∑ b ∈ Finset.range (2 * (i + 1) + p + 1),
        ‖iteratedCovGrad g 0 s b S‖ with hFULL
      have hFULL_nn : 0 ≤ FULL := Finset.sum_nonneg (fun b _ => norm_nonneg _)
      have hpeel :
          DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s (i + 1) S =
            DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S) :=
        (rawTensorConnLapIter_rawTensorConnLapSmooth (I := I) (M := M) g s i S).symm
      rw [hpeel]
      have hih := hCfun p (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)
      have hinner :
          ∑ a ∈ Finset.range (2 * i + p + 1),
              ‖iteratedCovGrad g 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
            (∑ a ∈ Finset.range (2 * i + p + 1), coef a) * FULL := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun a ha => ?_)
        have haub : a ≤ 2 * i + p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hsub : ∑ b ∈ Finset.range (a + 3), ‖iteratedCovGrad g 0 s b S‖ ≤ FULL := by
          rw [hFULL]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
          intro b hb; rw [Finset.mem_range] at hb ⊢; omega
        calc ‖iteratedCovGrad g 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)‖
            ≤ coef a * ∑ b ∈ Finset.range (a + 3), ‖iteratedCovGrad g 0 s b S‖ :=
              hcoef_bound a S
          _ ≤ coef a * FULL := mul_le_mul_of_nonneg_left hsub (hcoef_nn a)
      calc ‖iteratedCovGrad g 0 s p (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S))‖
          ≤ Cfun p * ∑ a ∈ Finset.range (2 * i + p + 1),
              ‖iteratedCovGrad g 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)‖ := hih
        _ ≤ Cfun p * ((∑ a ∈ Finset.range (2 * i + p + 1), coef a) * FULL) :=
            mul_le_mul_of_nonneg_left hinner (hCfun_nn p)
        _ = (Cfun p * ∑ a ∈ Finset.range (2 * i + p + 1), coef a) * FULL := by ring

private theorem exists_rawConnLapIter_covGrad_commutator_l2Norm_le_aux
    (g : SmoothRiemannianMetric I M) (s : ℕ) (i : ℕ) :
    ∃ Cfun : ℕ → ℝ, (∀ p, 0 ≤ Cfun p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g 0 s),
        ‖iteratedCovGrad g 0 (s + 1) p
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 (s + 1) i (covGrad (I := I) (M := M) g 0 s S) -
              covGrad (I := I) (M := M) g 0 s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S))‖ ≤
          Cfun p * ∑ a ∈ Finset.range (2 * i + p), ‖iteratedCovGrad g 0 s a S‖ := by
  classical
  induction i with
  | zero =>
    refine ⟨fun _ => 0, fun _ => le_refl _, fun p S => ?_⟩
    have hzero :
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 (s + 1) 0 (covGrad (I := I) (M := M) g 0 s S) -
            covGrad (I := I) (M := M) g 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s 0 S) =
          (0 : SmoothCcTensor g 0 (s + 1)) := by
      rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_zero, DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_zero, sub_self]
    rw [hzero]
    have hgz : iteratedCovGrad g 0 (s + 1) p (0 : SmoothCcTensor g 0 (s + 1)) =
        (0 : SmoothCcTensor g 0 (s + 1 + p)) := by
      have := iteratedCovGrad_sub (I := I) (M := M) g 0 (s + 1) p
        (0 : SmoothCcTensor g 0 (s + 1)) (0 : SmoothCcTensor g 0 (s + 1))
      simpa using this
    rw [hgz, norm_zero, zero_mul]
  | succ i ih =>
    obtain ⟨Cfun, hCfun_nn, hCfun⟩ := ih
    obtain ⟨Kcurv, hKcurv_nn, hKcurv⟩ :=
      exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le (I := I) (M := M) g s
    obtain ⟨Cmaster, hCmaster_nn, hCmaster⟩ :=
      exists_iteratedCovGrad_rawConnLapIter_l2Norm_le (I := I) (M := M) g i s
    set coefB : ℕ → ℝ := fun p =>
      (exists_iteratedCovGrad_rawConnLap_l2Norm_le (I := I) (M := M) g p (s + 1)).choose
      with hcoefB_def
    have hcoefB_nn : ∀ p, 0 ≤ coefB p := fun p =>
      (exists_iteratedCovGrad_rawConnLap_l2Norm_le (I := I) (M := M) g p (s + 1)).choose_spec.1
    have hcoefB_bound : ∀ p (W : SmoothCcTensor g 0 (s + 1)),
        ‖iteratedCovGrad g 0 (s + 1) p (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1) W)‖ ≤
          coefB p * ∑ q ∈ Finset.range (p + 3), ‖iteratedCovGrad g 0 (s + 1) q W‖ := fun p W =>
      (exists_iteratedCovGrad_rawConnLap_l2Norm_le (I := I) (M := M) g p (s + 1)).choose_spec.2 W
    refine ⟨fun p =>
        Kcurv p * (∑ a ∈ Finset.range (p + 2), Cmaster a) +
          coefB p * (∑ q ∈ Finset.range (p + 3), Cfun q), fun p => ?_, fun p S => ?_⟩
    · refine add_nonneg (mul_nonneg (hKcurv_nn p)
        (Finset.sum_nonneg (fun a _ => hCmaster_nn a)))
        (mul_nonneg (hcoefB_nn p) (Finset.sum_nonneg (fun q _ => hCfun_nn q)))
    · set Di : SmoothCcTensor g 0 (s + 1) :=
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 (s + 1) i (covGrad (I := I) (M := M) g 0 s S) -
          covGrad (I := I) (M := M) g 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S)
        with hDi_def
      set FULL : ℝ := ∑ a ∈ Finset.range (2 * (i + 1) + p), ‖iteratedCovGrad g 0 s a S‖
        with hFULL
      have hFULL_nn : 0 ≤ FULL := Finset.sum_nonneg (fun a _ => norm_nonneg _)
      have hrec :
          DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 (s + 1) (i + 1) (covGrad (I := I) (M := M) g 0 s S) -
              covGrad (I := I) (M := M) g 0 s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s (i + 1) S) =
            pointwiseTensorCurv (I := I) (M := M) g s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S) +
              DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1) Di := by
        have hlapDi :
            DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1) Di =
              DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 (s + 1) (i + 1)
                  (covGrad (I := I) (M := M) g 0 s S) -
                DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1)
                  (covGrad (I := I) (M := M) g 0 s
                    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S)) := by
          rw [hDi_def, rawTensorConnLapSmooth_sub (I := I) (M := M) g 0 (s + 1)]
          rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_succ (I := I) g 0 (s + 1) i
            (covGrad (I := I) (M := M) g 0 s S)]
        have hcomm :
            DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1)
                (covGrad (I := I) (M := M) g 0 s
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S)) =
              covGrad (I := I) (M := M) g 0 s
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s (i + 1) S) +
                pointwiseTensorCurv (I := I) (M := M) g s
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S) := by
          rw [pointwiseTensorCurv_commutator_eq (I := I) (M := M) g s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S)]
          rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_succ (I := I) g 0 s i S]
        rw [hlapDi, hcomm]
        abel
      rw [hrec, iteratedCovGrad_add (I := I) (M := M) g 0 (s + 1) p]
      refine le_trans (norm_add_le _ _) ?_
      have htermA :
          ‖iteratedCovGrad g 0 (s + 1) p
              (pointwiseTensorCurv (I := I) (M := M) g s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S))‖ ≤
            Kcurv p * (∑ a ∈ Finset.range (p + 2), Cmaster a) * FULL := by
        have hcurv := hKcurv p (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S)
        have hmaster_le :
            ∑ a ∈ Finset.range (p + 2),
                ‖iteratedCovGrad g 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S)‖ ≤
              (∑ a ∈ Finset.range (p + 2), Cmaster a) * FULL := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum (fun a ha => ?_)
          have haub : a ≤ p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hmb := hCmaster a S
          have hsub :
              ∑ b ∈ Finset.range (2 * i + a + 1), ‖iteratedCovGrad g 0 s b S‖ ≤ FULL := by
            rw [hFULL]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
            intro b hb; rw [Finset.mem_range] at hb ⊢; omega
          calc ‖iteratedCovGrad g 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S)‖
              ≤ Cmaster a * ∑ b ∈ Finset.range (2 * i + a + 1),
                  ‖iteratedCovGrad g 0 s b S‖ := hmb
            _ ≤ Cmaster a * FULL := mul_le_mul_of_nonneg_left hsub (hCmaster_nn a)
        calc ‖iteratedCovGrad g 0 (s + 1) p
                (pointwiseTensorCurv (I := I) (M := M) g s
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S))‖
            ≤ Kcurv p * ∑ a ∈ Finset.range (p + 2),
                ‖iteratedCovGrad g 0 s a (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S)‖ := hcurv
          _ ≤ Kcurv p * ((∑ a ∈ Finset.range (p + 2), Cmaster a) * FULL) :=
              mul_le_mul_of_nonneg_left hmaster_le (hKcurv_nn p)
          _ = Kcurv p * (∑ a ∈ Finset.range (p + 2), Cmaster a) * FULL := by ring
      have htermB :
          ‖iteratedCovGrad g 0 (s + 1) p
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1) Di)‖ ≤
            coefB p * (∑ q ∈ Finset.range (p + 3), Cfun q) * FULL := by
        have hB := hcoefB_bound p Di
        have hih_le :
            ∑ q ∈ Finset.range (p + 3), ‖iteratedCovGrad g 0 (s + 1) q Di‖ ≤
              (∑ q ∈ Finset.range (p + 3), Cfun q) * FULL := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum (fun q hq => ?_)
          have hqub : q ≤ p + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          have hqb := hCfun q S
          rw [← hDi_def] at hqb
          have hsub :
              ∑ a ∈ Finset.range (2 * i + q), ‖iteratedCovGrad g 0 s a S‖ ≤ FULL := by
            rw [hFULL]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => norm_nonneg _)
            intro b hb; rw [Finset.mem_range] at hb ⊢; omega
          calc ‖iteratedCovGrad g 0 (s + 1) q Di‖
              ≤ Cfun q * ∑ a ∈ Finset.range (2 * i + q),
                  ‖iteratedCovGrad g 0 s a S‖ := hqb
            _ ≤ Cfun q * FULL := mul_le_mul_of_nonneg_left hsub (hCfun_nn q)
        calc ‖iteratedCovGrad g 0 (s + 1) p
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1) Di)‖
            ≤ coefB p * ∑ q ∈ Finset.range (p + 3), ‖iteratedCovGrad g 0 (s + 1) q Di‖ := hB
          _ ≤ coefB p * ((∑ q ∈ Finset.range (p + 3), Cfun q) * FULL) :=
              mul_le_mul_of_nonneg_left hih_le (hcoefB_nn p)
          _ = coefB p * (∑ q ∈ Finset.range (p + 3), Cfun q) * FULL := by ring
      calc ‖iteratedCovGrad g 0 (s + 1) p
              (pointwiseTensorCurv (I := I) (M := M) g s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S))‖ +
            ‖iteratedCovGrad g 0 (s + 1) p
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1) Di)‖
          ≤ Kcurv p * (∑ a ∈ Finset.range (p + 2), Cmaster a) * FULL +
              coefB p * (∑ q ∈ Finset.range (p + 3), Cfun q) * FULL :=
            add_le_add htermA htermB
        _ = (Kcurv p * (∑ a ∈ Finset.range (p + 2), Cmaster a) +
              coefB p * (∑ q ∈ Finset.range (p + 3), Cfun q)) * FULL := by ring

theorem exists_rawConnLapIter_covGrad_commutator_l2Norm_le
    (g : SmoothRiemannianMetric I M) (s i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g 0 s,
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 (s + 1) i (covGrad (I := I) (M := M) g 0 s S) -
            covGrad (I := I) (M := M) g 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S)‖ ≤
          C * ∑ a ∈ Finset.range (2 * i), ‖iteratedCovGrad g 0 s a S‖ := by
  obtain ⟨Cfun, hCfun_nn, hbound⟩ :=
    exists_rawConnLapIter_covGrad_commutator_l2Norm_le_aux (I := I) (M := M) g s i
  refine ⟨Cfun 0, hCfun_nn 0, fun S => ?_⟩
  have h := hbound 0 S
  simpa only [iteratedCovGrad_zero, Nat.add_zero] using h

omit [BoundarylessManifold I M] in
private theorem covGrad_norm_sq_le_rawConnLap_mul_self
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    ‖covGrad (I := I) (M := M) g 0 s S‖ ^ 2 ≤
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S‖ * ‖S‖ := by
  have h := covGrad_l2NormSq_le_rawConnLap_mul_self_covariantTensor (I := I) (M := M) g s S
  rwa [tensorL2Norm_toFun_eq_norm (I := I) (M := M) g (covGrad (I := I) (M := M) g 0 s S),
    tensorL2Norm_toFun_eq_norm (I := I) (M := M) g (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S),
    tensorL2Norm_toFun_eq_norm (I := I) (M := M) g S] at h

private theorem exists_secondCovGrad_norm_sq_le_rawConnLap
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧
      ∀ S : SmoothCcTensor g 0 s,
        ‖covGrad (I := I) (M := M) g 0 (s + 1) (covGrad (I := I) (M := M) g 0 s S)‖ ^ 2 ≤
          Cg * (‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S‖ ^ 2 + ‖S‖ ^ 2) := by
  obtain ⟨Cg, hCg, hbound⟩ := exists_secondCovGrad_l2NormSq_le_rawConnLap_covariantTensor (I := I) (M := M)
    g s
  refine ⟨Cg, hCg, fun S => ?_⟩
  have h := hbound S
  rwa [tensorL2Norm_toFun_eq_norm (I := I) (M := M) g
        (covGrad (I := I) (M := M) g 0 (s + 1) (covGrad (I := I) (M := M) g 0 s S)),
      tensorL2Norm_toFun_eq_norm (I := I) (M := M) g (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S),
      tensorL2Norm_toFun_eq_norm (I := I) (M := M) g S] at h

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem covGrad_covGrad_eq_iteratedCovGrad_two
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    covGrad (I := I) (M := M) g 0 (s + 1) (covGrad (I := I) (M := M) g 0 s S) =
      iteratedCovGrad g 0 s 2 S := rfl

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem iteratedCovGrad_add_two
    (g : SmoothRiemannianMetric I M) (s j : ℕ) (S : SmoothCcTensor g 0 s) :
    iteratedCovGrad g 0 s (j + 2) S =
      covGrad (I := I) (M := M) g 0 (s + j + 1)
        (covGrad (I := I) (M := M) g 0 (s + j) (iteratedCovGrad g 0 s j S)) := rfl

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem rawConnLap_iteratedCovGrad_eq_iteratedCovGrad_rawConnLap_add_comm
    (g : SmoothRiemannianMetric I M) (s m : ℕ) (S : SmoothCcTensor g 0 s) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) =
      iteratedCovGrad g 0 s m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S) +
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) -
          iteratedCovGrad g 0 s m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)) := by
  abel

private theorem garding_mul_sum_le
    {N : ℕ} {f : ℕ → ℝ} {B C L T : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hmono : T ≤ L)
    (hf : ∀ i, i < N → f i ≤ C * T) :
    B * ∑ i ∈ Finset.range N, f i ≤ B * (N : ℝ) * C * L := by
  have hsum : ∑ i ∈ Finset.range N, f i ≤ (N : ℝ) * (C * T) := by
    calc
      ∑ i ∈ Finset.range N, f i ≤ ∑ _i ∈ Finset.range N, C * T :=
        Finset.sum_le_sum (fun i hi => hf i (Finset.mem_range.mp hi))
      _ = (N : ℝ) * (C * T) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    B * ∑ i ∈ Finset.range N, f i ≤ B * ((N : ℝ) * (C * T)) :=
      mul_le_mul_of_nonneg_left hsum hB
    _ = B * (N : ℝ) * C * T := by rw [mul_assoc, mul_assoc]
    _ ≤ B * (N : ℝ) * C * L :=
      mul_le_mul_of_nonneg_left hmono
        (mul_nonneg (mul_nonneg hB (Nat.cast_nonneg N)) hC)

private theorem garding_shifted_sum_le
    (f : ℕ → ℝ) (N : ℕ) (hzero : 0 ≤ f 0) :
    ∑ i ∈ Finset.range N, f (i + 1) ≤ ∑ i ∈ Finset.range (N + 1), f i := by
  rw [Finset.sum_range_succ']
  exact le_add_of_nonneg_right hzero

private theorem garding_successor_bound
    {n : ℕ} {f : ℕ → ℝ} {b C P G L : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P) (hG : 0 ≤ G)
    (hL : 0 ≤ L) (hbase : ∀ i, i ≤ 2 * n → f i ≤ C * L)
    (hfnn : 0 ≤ f (2 * n)) (hbnn : 0 ≤ b) (hb : b ≤ P * L)
    (hodd : f (2 * n + 1) ^ 2 ≤ b * f (2 * n))
    (heven : f (2 * n + 2) ^ 2 ≤ G * (b ^ 2 + f (2 * n) ^ 2)) :
    ∀ j, j ≤ 2 * (n + 1) →
      f j ≤ max C (max (Real.sqrt (G * (P ^ 2 + C ^ 2))) (Real.sqrt (P * C))) * L :=
  DifferentialGeometry.Analysis.Estimates.le_of_quadratic_bootstrap
    (hC := hC) (hP := hP) (hG := hG) (hL := hL) (hbnn := hbnn) (hb := hb)
    (hfnn := hfnn) (hbase := hbase) (hodd := hodd) (heven := heven)

theorem exists_iteratedCovGrad_l2Norm_le_sum_rawConnLapIter
    (g : SmoothRiemannianMetric I M) (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : ℕ), j ≤ 2 * k → ∀ S : SmoothCcTensor g 0 s,
        Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 (s + j)
            (iteratedCovGrad g 0 s j S).toFun ≤
          C * ∑ i ∈ Finset.range (k + 1),
            Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S).toFun := by
  classical
  suffices h : ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : ℕ), j ≤ 2 * k → ∀ S : SmoothCcTensor g 0 s,
        ‖iteratedCovGrad g 0 s j S‖ ≤
          C * ∑ i ∈ Finset.range (k + 1), ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S‖ by
    obtain ⟨C, hC, hbound⟩ := h s
    refine ⟨C, hC, fun j hj S => ?_⟩
    have hb := hbound j hj S
    rw [tensorL2Norm_toFun_eq_norm (I := I) (M := M) g (iteratedCovGrad g 0 s j S)]
    refine le_trans hb (le_of_eq ?_)
    simp only [tensorL2Norm_toFun_eq_norm (I := I) (M := M) g]
  induction k with
  | zero =>
    intro s
    refine ⟨1, by norm_num, fun j hj S => ?_⟩
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    rw [iteratedCovGrad_zero, Finset.sum_range_one, DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_zero, one_mul]
  | succ n ih =>
    intro s
    set lapSum : ∀ r : ℕ, SmoothCcTensor g 0 s → ℝ :=
      fun r S => ∑ i ∈ Finset.range (r + 1), ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S‖
      with hlapSum_def
    obtain ⟨Cn, hCn_nn, hCn⟩ := ih s
    obtain ⟨Cg, hCg_nn, hgard⟩ := exists_secondCovGrad_norm_sq_le_rawConnLap (I := I) (M := M) g
      (s + 2 * n)
    obtain ⟨Ccomm, hCcomm_nn, hcomm⟩ :=
      exists_iteratedRoughLapGrad_commutator_l2Norm_le (I := I) (M := M) g s (2 * n)
    set P : ℝ := Cn + Ccomm * ((2 * n + 1 : ℕ) : ℝ) * Cn with hP_def
    have hP_nn : 0 ≤ P :=
      add_nonneg hCn_nn
        (mul_nonneg (mul_nonneg hCcomm_nn (Nat.cast_nonneg (2 * n + 1))) hCn_nn)
    set C2 : ℝ := Real.sqrt (Cg * (P ^ 2 + Cn ^ 2)) with hC2_def
    set C1 : ℝ := Real.sqrt (P * Cn) with hC1_def
    refine ⟨max Cn (max C2 C1), le_trans hCn_nn (le_max_left _ _), fun j hj S => ?_⟩
    have hlapSum_nn : ∀ r, 0 ≤ lapSum r S := fun r =>
      Finset.sum_nonneg (fun i _ => norm_nonneg _)
    have hlapSum_mono : lapSum n S ≤ lapSum (n + 1) S := by
      simp only [hlapSum_def]
      rw [Finset.sum_range_succ
        (fun i => ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S‖) (n + 1)]
      exact le_add_of_nonneg_right (norm_nonneg _)
    have hgrad_le : ∀ i : ℕ, i ≤ 2 * n → ‖iteratedCovGrad g 0 s i S‖ ≤ Cn * lapSum n S :=
      fun i hi => hCn i hi S
    have hgrad_lap_le :
        ‖iteratedCovGrad g 0 s (2 * n) (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
          Cn * lapSum (n + 1) S := by
      have hih := hCn (2 * n) (le_refl _) (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)
      simp only [rawTensorConnLapIter_rawTensorConnLapSmooth (I := I) (M := M) g s] at hih
      exact hih.trans (mul_le_mul_of_nonneg_left
        (garding_shifted_sum_le (fun i => ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i S‖)
          (n + 1) (norm_nonneg _)) hCn_nn)
    have hcomm_le :
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 2 * n) (iteratedCovGrad g 0 s (2 * n) S) -
            iteratedCovGrad g 0 s (2 * n) (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
          Ccomm * ((2 * n + 1 : ℕ) : ℝ) * Cn * lapSum (n + 1) S := by
      exact (hcomm S).trans (garding_mul_sum_le hCcomm_nn hCn_nn hlapSum_mono
        (fun a ha => hgrad_le a (Nat.lt_succ_iff.mp ha)))
    have hrawlap_grad_le :
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 2 * n) (iteratedCovGrad g 0 s (2 * n) S)‖ ≤
          P * lapSum (n + 1) S := by
      rw [rawConnLap_iteratedCovGrad_eq_iteratedCovGrad_rawConnLap_add_comm
        (I := I) (M := M) g s (2 * n) S]
      exact (norm_add_le _ _).trans
        ((add_le_add hgrad_lap_le hcomm_le).trans_eq (add_mul _ _ _).symm)
    exact garding_successor_bound (n := n) (f := fun i => ‖iteratedCovGrad g 0 s i S‖)
      hCn_nn hP_nn hCg_nn (hlapSum_nn (n + 1))
      (fun i hi => (hgrad_le i hi).trans (mul_le_mul_of_nonneg_left hlapSum_mono hCn_nn))
      (norm_nonneg _) (norm_nonneg _) hrawlap_grad_le
      (covGrad_norm_sq_le_rawConnLap_mul_self (I := I) (M := M) g (s + 2 * n)
        (iteratedCovGrad g 0 s (2 * n) S))
      (hgard (iteratedCovGrad g 0 s (2 * n) S)) j hj

theorem exists_tensorPouSobolevHsNorm_k_le_sum_rawConnLapIter
    (g : SmoothRiemannianMetric I M) (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : SmoothCcTensor g 0 s,
        (tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal ≤
          C * ∑ j ∈ Finset.range (k + 1),
            ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s j T)‖ := by
  classical
  obtain ⟨Cb, hCb, hbridge⟩ :=
    exists_tensorPouSobolevHsNorm_toReal_le_iteratedCovGrad_tensorL2Norm_sum
      (I := I) (M := M) g 0 s k
  obtain ⟨Cg, hCg, hgrad⟩ :=
    exists_iteratedCovGrad_l2Norm_le_sum_rawConnLapIter (I := I) (M := M) g s k
  refine ⟨Cb * ((2 * k + 1 : ℕ) : ℝ) * Cg, by positivity, fun T => ?_⟩
  set LapSum : ℝ := ∑ i ∈ Finset.range (k + 1),
    Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 s
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i T).toFun with hLapSum_def
  set toL2Sum : ℝ := ∑ j ∈ Finset.range (k + 1),
    ‖SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s j T)‖ with htoL2Sum_def
  have hLapSum_nn : 0 ≤ LapSum :=
    Finset.sum_nonneg (fun i _ => Integration.L2.Pairing.tensorL2Norm_nonneg (I := I) (M := M) g 0 s _)
  have hsum_eq : LapSum = toL2Sum := by
    rw [hLapSum_def, htoL2Sum_def]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [SmoothCcTensor.norm_toL2,
      tensorL2Norm_toFun_eq_norm (I := I) (M := M) g (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 s i T)]
  set Gsum : ℝ := ∑ j ∈ Finset.range (2 * k + 1),
    Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 (s + j) (iteratedCovGrad g 0 s j T).toFun with hGsum_def
  have hbridge_T : (tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal ≤ Cb * Gsum :=
    hbridge T
  have hterm_le : ∀ j ∈ Finset.range (2 * k + 1),
      Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g 0 (s + j) (iteratedCovGrad g 0 s j T).toFun ≤
        Cg * LapSum := by
    intro j hj
    have hjle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hLapSum_def]
    exact hgrad j hjle T
  have hGsum_le : Gsum ≤ ((2 * k + 1 : ℕ) : ℝ) * (Cg * LapSum) := by
    calc Gsum ≤ ∑ _j ∈ Finset.range (2 * k + 1), (Cg * LapSum) :=
            Finset.sum_le_sum hterm_le
      _ = (Finset.range (2 * k + 1)).card • (Cg * LapSum) := by rw [Finset.sum_const]
      _ = ((2 * k + 1 : ℕ) : ℝ) * (Cg * LapSum) := by
            rw [Finset.card_range, nsmul_eq_mul]
  calc (tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal
      ≤ Cb * Gsum := hbridge_T
    _ ≤ Cb * (((2 * k + 1 : ℕ) : ℝ) * (Cg * LapSum)) :=
        mul_le_mul_of_nonneg_left hGsum_le hCb
    _ = Cb * ((2 * k + 1 : ℕ) : ℝ) * Cg * LapSum := by ring
    _ = Cb * ((2 * k + 1 : ℕ) : ℝ) * Cg * toL2Sum := by rw [hsum_eq]

end Elliptic
end Analysis
end DifferentialGeometry

end
