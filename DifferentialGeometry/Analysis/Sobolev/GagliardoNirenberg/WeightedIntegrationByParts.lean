module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Mixed
public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.HolderIntegrability
public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.KatoSecondDerivative

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg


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


omit [CompactSpace M] [SigmaCompactSpace M] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] in
private theorem mvfderiv_add_const_rpow
    (f : M → ℝ) (x : M) (ε q : ℝ)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hne : f x + ε ≠ 0)
    (v : TangentSpace I x) :
    mvfderiv (I := I) (fun y => (f y + ε) ^ q) x v =
      (q * (f x + ε) ^ (q - 1)) * mvfderiv (I := I) f x v := by
  have hshift : HasDerivAt (fun t : ℝ => t + ε) 1 (f x) :=
    (hasDerivAt_id' (f x)).add_const ε
  have houterReal : HasDerivAt (fun t : ℝ => (t + ε) ^ q)
      (1 * q * (f x + ε) ^ (q - 1)) (f x) :=
    hshift.rpow_const (Or.inl hne)
  have houter : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (t + ε) ^ q) (f x)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (1 * q * (f x + ε) ^ (q - 1))) :=
    houterReal.hasFDerivAt.hasMFDerivAt
  have hcomp : HasMFDerivAt I 𝓘(ℝ, ℝ) ((fun t : ℝ => (t + ε) ^ q) ∘ f) x
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (1 * q * (f x + ε) ^ (q - 1))).comp (mfderiv I 𝓘(ℝ, ℝ) f x)) :=
    HasMFDerivAt.comp x houter hf.hasMFDerivAt
  change (mfderiv I 𝓘(ℝ, ℝ) ((fun t : ℝ => (t + ε) ^ q) ∘ f) x) v = _
  rw [hcomp.mfderiv]
  change mvfderiv (I := I) f x v * (1 * q * (f x + ε) ^ (q - 1)) = _
  rw [one_mul, mul_comm]

private theorem weightedCovIBP_regularizedSqrt_bound
    (a b c ε q t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hε : 0 < ε) (hq : 0 ≤ q)
    (ht : t ≤ q ^ 2 * ((b + ε) ^ (q - 1)) ^ 2 * (4 * b * c) * a) :
    Real.sqrt b * Real.sqrt t ≤
      2 * q * (a ^ (1 / 2 : ℝ) * (b + ε) ^ q * c ^ (1 / 2 : ℝ)) := by
  have hbε_pos : 0 < b + ε := add_pos_of_nonneg_of_pos hb hε
  have hRHS_nn : 0 ≤ 2 * q * (a ^ (1 / 2 : ℝ) * (b + ε) ^ q * c ^ (1 / 2 : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) hq)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hbε_pos.le _))
        (Real.rpow_nonneg hc _))
  rw [← Real.sqrt_mul hb t,
    show 2 * q * (a ^ (1 / 2 : ℝ) * (b + ε) ^ q * c ^ (1 / 2 : ℝ)) =
        Real.sqrt ((2 * q * (a ^ (1 / 2 : ℝ) * (b + ε) ^ q * c ^ (1 / 2 : ℝ))) ^ 2)
      from (Real.sqrt_sq hRHS_nn).symm]
  apply Real.sqrt_le_sqrt
  have hsa : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt ha
  have hsc : (c ^ (1 / 2 : ℝ)) ^ 2 = c := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt hc
  have htarget_eq : (2 * q * (a ^ (1 / 2 : ℝ) * (b + ε) ^ q * c ^ (1 / 2 : ℝ))) ^ 2 =
      q ^ 2 * (4 * a * c) * ((b + ε) ^ q) ^ 2 := by
    simp only [mul_pow]
    rw [hsa, hsc]
    ring
  rw [htarget_eq]
  have hp2_nn : 0 ≤ (b + ε) ^ (q - 1) := Real.rpow_nonneg hbε_pos.le _
  have hfac1 : b * (b + ε) ^ (q - 1) ≤ (b + ε) ^ q := by
    have habsorb : (b + ε) ^ q = (b + ε) * (b + ε) ^ (q - 1) := by
      rw [mul_comm, ← Real.rpow_add_one (ne_of_gt hbε_pos) (q - 1), sub_add_cancel]
    rw [habsorb]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) hp2_nn
  have hfac0_nn : 0 ≤ b * (b + ε) ^ (q - 1) := mul_nonneg hb hp2_nn
  calc b * t
      ≤ b * (q ^ 2 * ((b + ε) ^ (q - 1)) ^ 2 * (4 * b * c) * a) :=
        mul_le_mul_of_nonneg_left ht hb
    _ = q ^ 2 * (4 * a * c) * (b * (b + ε) ^ (q - 1)) ^ 2 := by ring
    _ ≤ q ^ 2 * (4 * a * c) * ((b + ε) ^ q) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfac0_nn hfac1 2)
        (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) ha) hc))


omit [BoundarylessManifold I M] in
private theorem weightedCovIBP_lpFiberJet_arbitraryExponent_regularityIneq_rs
    (g : SmoothRiemannianMetric I M) (p : ℝ) (_hp : 1 < p) (m r : ℕ)
    (w : Integration.L2.SmoothSections.SmoothCcTensor g r m) (ε : ℝ) (_hε : 0 < ε) :
    (∫ x, (riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x
            ((covGrad (I := I) (M := M) g r m w).toSection x)) *
          ((riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x
            ((covGrad (I := I) (M := M) g r m w).toSection x)) + ε) ^ (p - 1)
        ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g)) ≤
      (2 * (p - 1) + Real.sqrt (Module.finrank ℝ E : ℝ)) *
        ∫ x, (riemannianFiberNormSq (I := I) (M := M) g r m x (w.toSection x)) ^ (1 / 2 : ℝ) *
            ((riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x
              ((covGrad (I := I) (M := M) g r m w).toSection x)) + ε) ^ (p - 1) *
            (riemannianFiberNormSq (I := I) (M := M) g r (m + 1 + 1) x
              ((covGrad (I := I) (M := M) g r (m + 1)
                (covGrad (I := I) (M := M) g r m w)).toSection x)) ^ (1 / 2 : ℝ)
          ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) := by
  classical
  have : MeasureTheory.IsFiniteMeasure
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  set μ : MeasureTheory.Measure M :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g with hμ
  set n : ℕ := Module.finrank ℝ E with hn_def
  set pm1 : ℝ := p - 1 with hpm1_def
  have hpm1_pos : 0 < pm1 := sub_pos.mpr _hp
  have hpm1_nn : 0 ≤ pm1 := le_of_lt hpm1_pos
  set gw : Integration.L2.SmoothSections.SmoothCcTensor g r (m + 1) := covGrad (I := I) (M := M) g r m w with hgw
  set ggw : Integration.L2.SmoothSections.SmoothCcTensor g r (m + 1 + 1) :=
    covGrad (I := I) (M := M) g r (m + 1) gw with hggw
  set Lw : Integration.L2.SmoothSections.SmoothCcTensor g r m :=
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r m w with hLw
  set a : M → ℝ := fun y => riemannianFiberNormSq (I := I) (M := M) g r m y (w.toSection y) with ha
  set b : M → ℝ := fun y => riemannianFiberNormSq (I := I) (M := M) g r (m + 1) y (gw.toSection y)
    with hb
  set c : M → ℝ := fun y =>
    riemannianFiberNormSq (I := I) (M := M) g r (m + 1 + 1) y (ggw.toSection y) with hc
  have ha_nonneg : ∀ y, 0 ≤ a y := fun y =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g r m y (w.toSection y)
  have hb_nonneg : ∀ y, 0 ≤ b y := fun y =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g r (m + 1) y (gw.toSection y)
  have hc_nonneg : ∀ y, 0 ≤ c y := fun y =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g r (m + 1 + 1) y (ggw.toSection y)
  have hb_eq_scalar : b = DifferentialGeometry.Analysis.Elliptic.tensorInnerScalar (I := I)
    (M := M) g r (m + 1)
      gw.toSection gw.toSection := by
    funext y
    exact riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r (m + 1) y
      (gw.toSection y)
  have hb_smooth : ContMDiff I 𝓘(ℝ) ∞ b := by
    rw [hb_eq_scalar]
    exact DifferentialGeometry.Analysis.Elliptic.tensorInnerScalar_contMDiff (I := I)
      (M := M) g r (m + 1)
      gw.toSection gw.toSection
  set bε : M → ℝ := fun y => b y + ε with hbε
  have hbε_smooth : ContMDiff I 𝓘(ℝ) ∞ bε := hb_smooth.add contMDiff_const
  have hbε_pos : ∀ y, 0 < bε y := fun y =>
    add_pos_of_nonneg_of_pos (hb_nonneg y) _hε
  have hbε_ne : ∀ y, bε y ≠ 0 := fun y => ne_of_gt (hbε_pos y)
  have hbε_nonneg : ∀ y, 0 ≤ bε y := fun y => le_of_lt (hbε_pos y)
  have hζ_smooth : ContMDiff I 𝓘(ℝ) ∞ (fun y => bε y ^ pm1) := by
    intro y
    exact (Real.contDiffAt_rpow_const_of_ne (p := pm1) (hbε_ne y)).comp_contMDiffAt
      hbε_smooth.contMDiffAt
  set ζ : C^∞⟮I, M; ℝ⟯ := ⟨fun y => bε y ^ pm1, hζ_smooth⟩ with hζ
  have hζ_apply : (ζ : M → ℝ) = fun y => bε y ^ pm1 := rfl
  have hζ_nonneg : ∀ y, 0 ≤ (ζ : M → ℝ) y := by
    intro y; rw [hζ_apply]; exact Real.rpow_nonneg (hbε_nonneg y) _
  set v : Integration.L2.SmoothSections.SmoothCcTensor g r m :=
    Spectral.Tensor.CovGrad.Product.scalarSmul (I := I) (M := M) g r m ζ w with hv
  have hdiag : ∀ x, Spectral.Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r m w w x = b x := by
    intro x
    rw [Spectral.Tensor.CovGrad.Bridge.tensorCovDerivPointwiseInner_eq_tensorInnerPointwise_grad (I := I) (M := M) g r m w w x,
      ← riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r (m + 1) x
        ((covGrad (I := I) (M := M) g r m w).toSection x)]
  have hsplit : ∀ x, Spectral.Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r m w v x =
      (ζ : M → ℝ) x * b x + Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r m ζ w w x := by
    intro x
    rw [Spectral.Tensor.Variational.tensorCovDerivPointwiseInner_def, Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft_def, ← hdiag,
      Spectral.Tensor.Variational.tensorCovDerivPointwiseInner_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hv, Spectral.Tensor.CovGrad.Product.tensorCovDerivAt_scalarSmul (I := I) (M := M) g r m ζ w x
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)]
    have hwx : DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (w.toSection x) = w.toFun x := rfl
    simp only [DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel_add, DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel_smul,
      hwx, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_add_right, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_smul_right]
    simp only [mul_add, mul_left_comm]
  have hpull : ∀ x, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
        (Lw.toFun x) (v.toFun x) =
      (ζ : M → ℝ) x * DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
        (Lw.toFun x) (w.toFun x) := by
    intro x
    rw [hv, Spectral.Tensor.CovGrad.Product.scalarSmul_toFun_apply, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_smul_right]
  have hcentral : ∫ x, Spectral.Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r m w v x ∂μ =
      - ∫ x, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
          (Lw.toFun x) (v.toFun x) ∂μ := by
    have hgreen := tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawTensorConnLapSmooth_rs
      (I := I) (M := M) g r m w v
    have hdir := tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner
      (I := I) (M := M) g r m w v
    rw [hdir] at hgreen
    rw [hgreen, Integration.L2.Pairing.tensorL2Inner, hLw]
  have hb_cont : Continuous b := hb_smooth.continuous
  have ha_cont : Continuous a := FiberNorm.continuous_riemannianFiberNormSq_section (I := I) (M := M) g r m w
  have hc_cont : Continuous c := FiberNorm.continuous_riemannianFiberNormSq_section (I := I) (M := M) g r
    (m + 1 + 1) ggw
  have hbε_cont : Continuous bε := hbε_smooth.continuous
  have hζ_cont : Continuous (ζ : M → ℝ) := by
    rw [hζ_apply]; exact hbε_cont.rpow_const (fun y => Or.inl (hbε_ne y))
  have htcdpi_cont : Continuous (Spectral.Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r m w v) :=
    Spectral.Tensor.Variational.tensorCovDerivPointwiseInner_continuous (I := I) (M := M) g r m w v
  have hζb_cont : Continuous (fun x => (ζ : M → ℝ) x * b x) := hζ_cont.mul hb_cont
  have hcrossL_cont : Continuous (Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r m ζ w w) := by
    have heq : Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r m ζ w w =
        fun x => Spectral.Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r m w v x -
          (ζ : M → ℝ) x * b x := by
      funext x
      rw [hsplit x, add_sub_cancel_left]
    rw [heq]; exact htcdpi_cont.sub hζb_cont
  set dw : M → ℝ := fun x => DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
    (Lw.toFun x) (w.toFun x) with hdw
  have hdw_eq : dw = DifferentialGeometry.Analysis.Elliptic.tensorInnerScalar (I := I)
    (M := M) g r m
      Lw.toSection w.toSection := rfl
  have hdw_cont : Continuous dw := by
    rw [hdw_eq]
    exact (DifferentialGeometry.Analysis.Elliptic.tensorInnerScalar_contMDiff (I := I)
      (M := M) g r m
      Lw.toSection w.toSection).continuous
  have hζdw_cont : Continuous (fun x => (ζ : M → ℝ) x * dw x) := hζ_cont.mul hdw_cont
  have hint : ∀ f : M → ℝ, Continuous f → MeasureTheory.Integrable f μ := by
    intro f hf
    exact (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (p := 1)).integrable
      (le_refl 1)
  set F : M → ℝ := fun x => (a x) ^ (1 / 2 : ℝ) * (ζ : M → ℝ) x * (c x) ^ (1 / 2 : ℝ) with hF
  have hF_nonneg : ∀ x, 0 ≤ F x := fun x => by
    rw [hF]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (ha_nonneg x) _) (hζ_nonneg x))
      (Real.rpow_nonneg (hc_nonneg x) _)
  have hF_cont : Continuous F := by
    rw [hF]
    exact ((ha_cont.rpow_const (fun x => Or.inr (by norm_num))).mul hζ_cont).mul
      (hc_cont.rpow_const (fun x => Or.inr (by norm_num)))
  have hLHS_eq : (∫ x, b x * (b x + ε) ^ pm1 ∂μ) = ∫ x, (ζ : M → ℝ) x * b x ∂μ := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only [hζ_apply, hbε]
    exact mul_comm _ _
  have hLHS_split : (∫ x, Spectral.Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r m w v x ∂μ) =
      (∫ x, (ζ : M → ℝ) x * b x ∂μ) +
        ∫ x, Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r m ζ w w x ∂μ := by
    rw [← MeasureTheory.integral_add (hint _ hζb_cont) (hint _ hcrossL_cont)]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsplit)
  have hRHS_pull : (∫ x, DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r m x
        (Lw.toFun x) (v.toFun x) ∂μ) = ∫ x, (ζ : M → ℝ) x * dw x ∂μ :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpull)
  have hmaster : (∫ x, (ζ : M → ℝ) x * b x ∂μ) +
      (∫ x, Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r m ζ w w x ∂μ) =
      - ∫ x, (ζ : M → ℝ) x * dw x ∂μ := by
    rw [← hLHS_split, ← hRHS_pull]; exact hcentral
  have hcrossB : ∀ x, |Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r m ζ w w x| ≤
      2 * pm1 * F x := by
    intro x
    set Q : Integration.L2.SmoothSections.SmoothCcTensor g r (m + 1) := covGrad (I := I) (M := M) g r m w with hQ_def
    set bfun : M → ℝ := fun y =>
      riemannianFiberNormSq (I := I) (M := M) g r (m + 1) y (Q.toSection y) with hbfun_def
    set bv : ℝ := bfun x with hbv_def
    set cv : ℝ := riemannianFiberNormSq (I := I) (M := M) g r (m + 1 + 1) x
        ((covGrad (I := I) (M := M) g r (m + 1) Q).toSection x) with hcv_def
    set av : ℝ := riemannianFiberNormSq (I := I) (M := M) g r m x (w.toSection x) with hav_def
    have hbv_nn : 0 ≤ bv := riemannianFiberNormSq_nonneg (I := I) (M := M) g r (m + 1) x
      (Q.toSection x)
    have hcv_nn : 0 ≤ cv := riemannianFiberNormSq_nonneg (I := I) (M := M) g r (m + 1 + 1) x _
    have hav_nn : 0 ≤ av := riemannianFiberNormSq_nonneg (I := I) (M := M) g r m x (w.toSection x)
    have hbεx_pos : 0 < bv + ε := add_pos_of_nonneg_of_pos hbv_nn _hε
    have hFx : F x = av ^ (1 / 2 : ℝ) * (bv + ε) ^ pm1 * cv ^ (1 / 2 : ℝ) := rfl
    set P : Integration.L2.SmoothSections.SmoothCcTensor g r (m + 1) :=
      Spectral.Tensor.CovGrad.Bridge.prependCovGradSlot (I := I) (M := M) g r m ζ w with hP_def
    have hcross_eq : Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r m ζ w w x =
        DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r (m + 1) x
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Q.toSection x))
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (P.toSection x)) :=
      Spectral.Tensor.CovGrad.Bridge.tensorCovDerivCrossLeft_eq_tensorInnerPointwise_grad (I := I) (M := M) g r m ζ w w x
    set rP : ℝ := riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x (P.toSection x) with hrP_def
    have hrP_nn : 0 ≤ rP := riemannianFiberNormSq_nonneg (I := I) (M := M) g r (m + 1) x _
    have hCS2 : |Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r m ζ w w x| ≤
        Real.sqrt bv * Real.sqrt rP := by
      rw [hcross_eq]
      have hsq := DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_sq_le_mul (I := I) (M := M) g r (m + 1) x
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Q.toSection x))
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (P.toSection x))
      have hQself : DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r (m + 1) x
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Q.toSection x))
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Q.toSection x)) = bv := by
        exact (riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r (m + 1) x
          (Q.toSection x)).symm
      have hPself : DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r (m + 1) x
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (P.toSection x))
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (P.toSection x)) = rP := by
        exact (riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r (m + 1) x
          (P.toSection x)).symm
      rw [hQself, hPself] at hsq
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hbv_nn]
      exact Real.sqrt_le_sqrt hsq
    have hrP_eq : rP = (∑ a : Fin n,
          (mvfderiv (I := I) (ζ : M → ℝ) x
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame
              (I := I) g x a x)) ^ 2) * av :=
      FiberNorm.prependCovGradSlot_fiberNormSq_frame_sum_rs (I := I) (M := M) g r m ζ w x
    have hbfun_mdiff : MDifferentiableAt I 𝓘(ℝ, ℝ) bfun x :=
      hb_smooth.mdifferentiableAt (by norm_num)
    have hbεbfun_ne : bfun x + ε ≠ 0 := ne_of_gt hbεx_pos
    have hchain : ∀ v : TangentSpace I x,
        mvfderiv (I := I) (ζ : M → ℝ) x v =
          (pm1 * (bv + ε) ^ (pm1 - 1)) * mvfderiv (I := I) bfun x v := by
      intro v
      exact mvfderiv_add_const_rpow bfun x ε pm1 hbfun_mdiff hbεbfun_ne v
    have hkato : ∑ a : Fin n,
        (mvfderiv (I := I) bfun x (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame
          (I := I) g x a x)) ^ 2 ≤
          4 * bv * cv :=
      FiberNorm.kato_mfderiv_riemannianFiberNormSq_frame_sum_le_rs (I := I) (M := M) g r (m + 1) Q x
    have hdζsum : (∑ a : Fin n,
        (mvfderiv (I := I) (ζ : M → ℝ) x
          (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x a x)) ^ 2) ≤
          pm1 ^ 2 * ((bv + ε) ^ (pm1 - 1)) ^ 2 * (4 * bv * cv) := by
      have hrw : (∑ a : Fin n,
          (mvfderiv (I := I) (ζ : M → ℝ) x
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x a x)) ^ 2) =
          (pm1 * (bv + ε) ^ (pm1 - 1)) ^ 2 *
            ∑ a : Fin n,
              (mvfderiv (I := I) bfun x
                (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame
                  (I := I) g x a x)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [hchain (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g x a x),
          mul_pow]
      rw [hrw, mul_pow]
      exact mul_le_mul_of_nonneg_left hkato
        (mul_nonneg (sq_nonneg pm1) (sq_nonneg ((bv + ε) ^ (pm1 - 1))))
    have hrP_bound : rP ≤ pm1 ^ 2 * ((bv + ε) ^ (pm1 - 1)) ^ 2 * (4 * bv * cv) * av := by
      rw [hrP_eq]
      calc (∑ a : Fin n,
              (mvfderiv (I := I) (ζ : M → ℝ) x
                (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame
                  (I := I) g x a x)) ^ 2) * av
          ≤ (pm1 ^ 2 * ((bv + ε) ^ (pm1 - 1)) ^ 2 * (4 * bv * cv)) * av :=
            mul_le_mul_of_nonneg_right hdζsum hav_nn
        _ = pm1 ^ 2 * ((bv + ε) ^ (pm1 - 1)) ^ 2 * (4 * bv * cv) * av := rfl
    refine le_trans hCS2 ?_
    rw [hFx]
    exact weightedCovIBP_regularizedSqrt_bound av bv cv ε pm1 rP
      hav_nn hbv_nn hcv_nn _hε hpm1_nn hrP_bound
  have hA_bound : ∀ x, (ζ : M → ℝ) x * |dw x| ≤
      Real.sqrt (Module.finrank ℝ E : ℝ) * F x := by
    intro x
    have hcA : |dw x| ≤ Real.sqrt (Module.finrank ℝ E : ℝ) *
        Real.sqrt (a x) * Real.sqrt (c x) :=
      FiberNorm.rawConnLap_innerWith_sqrt_finrank_bound_rs (I := I) (M := M) g r m w x
    have hζF : (ζ : M → ℝ) x * (Real.sqrt (Module.finrank ℝ E : ℝ) *
        Real.sqrt (a x) * Real.sqrt (c x)) = Real.sqrt (Module.finrank ℝ E : ℝ) * F x := by
      rw [hF, Real.sqrt_eq_rpow (a x), Real.sqrt_eq_rpow (c x)]
      ac_rfl
    calc (ζ : M → ℝ) x * |dw x|
        ≤ (ζ : M → ℝ) x * (Real.sqrt (Module.finrank ℝ E : ℝ) *
            Real.sqrt (a x) * Real.sqrt (c x)) :=
          mul_le_mul_of_nonneg_left hcA (hζ_nonneg x)
      _ = Real.sqrt (Module.finrank ℝ E : ℝ) * F x := hζF
  have hintF : MeasureTheory.Integrable F μ := hint _ hF_cont
  have hcrossL_int_bound_neg :
      -(∫ x, Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r m ζ w w x ∂μ) ≤
        2 * pm1 * ∫ x, F x ∂μ := by
    calc -(∫ x, Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r m ζ w w x ∂μ)
        ≤ |∫ x, Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r m ζ w w x ∂μ| := neg_le_abs _
      _ ≤ ∫ x, |Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r m ζ w w x| ∂μ :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ x, 2 * pm1 * F x ∂μ :=
          MeasureTheory.integral_mono (hint _ hcrossL_cont.abs)
            ((hintF.const_mul _)) hcrossB
      _ = 2 * pm1 * ∫ x, F x ∂μ := MeasureTheory.integral_const_mul _ _
  have hLap_int_bound :
      -(∫ x, (ζ : M → ℝ) x * dw x ∂μ) ≤
        Real.sqrt (Module.finrank ℝ E : ℝ) * ∫ x, F x ∂μ := by
    calc -(∫ x, (ζ : M → ℝ) x * dw x ∂μ)
        ≤ |∫ x, (ζ : M → ℝ) x * dw x ∂μ| := neg_le_abs _
      _ ≤ ∫ x, |(ζ : M → ℝ) x * dw x| ∂μ := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ x, Real.sqrt (Module.finrank ℝ E : ℝ) * F x ∂μ := by
          refine MeasureTheory.integral_mono (hint _ hζdw_cont.abs) ((hintF.const_mul _))
            (fun x => ?_)
          rw [abs_mul, abs_of_nonneg (hζ_nonneg x)]
          exact hA_bound x
      _ = Real.sqrt (Module.finrank ℝ E : ℝ) * ∫ x, F x ∂μ :=
          MeasureTheory.integral_const_mul _ _
  have hζb_eq : (∫ x, (ζ : M → ℝ) x * b x ∂μ) =
      -(∫ x, (ζ : M → ℝ) x * dw x ∂μ) -
        (∫ x, Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r m ζ w w x ∂μ) :=
    eq_sub_of_add_eq hmaster
  have hassembled : (∫ x, (ζ : M → ℝ) x * b x ∂μ) ≤
      (2 * pm1 + Real.sqrt (Module.finrank ℝ E : ℝ)) * ∫ x, F x ∂μ := by
    rw [hζb_eq]
    calc -(∫ x, (ζ : M → ℝ) x * dw x ∂μ) -
            (∫ x, Spectral.Tensor.CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r m ζ w w x ∂μ)
        ≤ Real.sqrt (Module.finrank ℝ E : ℝ) * (∫ x, F x ∂μ) +
            2 * pm1 * (∫ x, F x ∂μ) := by
          simpa only [sub_eq_add_neg] using
            add_le_add hLap_int_bound hcrossL_int_bound_neg
      _ = (2 * pm1 + Real.sqrt (Module.finrank ℝ E : ℝ)) * (∫ x, F x ∂μ) := by
        rw [add_mul, add_comm]
  change (∫ x, b x * (b x + ε) ^ pm1 ∂μ) ≤
      (2 * pm1 + Real.sqrt (Module.finrank ℝ E : ℝ)) * ∫ x, F x ∂μ
  rw [hLHS_eq]
  exact hassembled

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem weightedCovIBP_lpFiberJet_arbitraryExponent_regularityLimit_rs
    (g : SmoothRiemannianMetric I M) (p : ℝ) (_hp : 1 < p) (m r : ℕ)
    (w : Integration.L2.SmoothSections.SmoothCcTensor g r m) :
    Filter.Tendsto
        (fun n : ℕ => ∫ x, (riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x
              ((covGrad (I := I) (M := M) g r m w).toSection x)) *
            ((riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x
              ((covGrad (I := I) (M := M) g r m w).toSection x)) + 1 / ((n : ℝ) + 1))
              ^ (p - 1)
          ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g))
        Filter.atTop
        (𝓝 (∫ x, (riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x
              ((covGrad (I := I) (M := M) g r m w).toSection x)) ^ p
          ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g))) ∧
      Filter.Tendsto
        (fun n : ℕ => ∫ x, (riemannianFiberNormSq (I := I) (M := M) g r m x (w.toSection x))
              ^ (1 / 2 : ℝ) *
            ((riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x
              ((covGrad (I := I) (M := M) g r m w).toSection x)) + 1 / ((n : ℝ) + 1))
              ^ (p - 1) *
            (riemannianFiberNormSq (I := I) (M := M) g r (m + 1 + 1) x
              ((covGrad (I := I) (M := M) g r (m + 1)
                (covGrad (I := I) (M := M) g r m w)).toSection x)) ^ (1 / 2 : ℝ)
          ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g))
        Filter.atTop
        (𝓝 (∫ x, (riemannianFiberNormSq (I := I) (M := M) g r m x (w.toSection x)) ^ (1 / 2 : ℝ) *
            (riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x
              ((covGrad (I := I) (M := M) g r m w).toSection x)) ^ (p - 1) *
            (riemannianFiberNormSq (I := I) (M := M) g r (m + 1 + 1) x
              ((covGrad (I := I) (M := M) g r (m + 1)
                (covGrad (I := I) (M := M) g r m w)).toSection x)) ^ (1 / 2 : ℝ)
          ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g))) := by
  classical
  have : MeasureTheory.IsFiniteMeasure
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  set μ : MeasureTheory.Measure M :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g with hμ
  have hp0 : 0 < p := lt_trans one_pos _hp
  have hpm1_pos : (0 : ℝ) < p - 1 := by linarith
  have hpm1_nn : (0 : ℝ) ≤ p - 1 := le_of_lt hpm1_pos
  set a : M → ℝ := fun x => riemannianFiberNormSq (I := I) (M := M) g r m x (w.toSection x) with ha
  set b : M → ℝ := fun x => riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x
    ((covGrad (I := I) (M := M) g r m w).toSection x) with hb
  set c : M → ℝ := fun x => riemannianFiberNormSq (I := I) (M := M) g r (m + 1 + 1) x
    ((covGrad (I := I) (M := M) g r (m + 1) (covGrad (I := I) (M := M) g r m w)).toSection x)
    with hc
  have ha0 : ∀ x, 0 ≤ a x := fun x => riemannianFiberNormSq_nonneg (I := I) (M := M) g r m x _
  have hb0 : ∀ x, 0 ≤ b x := fun x =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g r (m + 1) x _
  have hc0 : ∀ x, 0 ≤ c x := fun x =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g r (m + 1 + 1) x _
  have hac : Continuous a := FiberNorm.continuous_riemannianFiberNormSq_section (I := I) (M := M) g r m w
  have hbc : Continuous b :=
    FiberNorm.continuous_riemannianFiberNormSq_section (I := I) (M := M) g r (m + 1)
      (covGrad (I := I) (M := M) g r m w)
  have hcc : Continuous c :=
    FiberNorm.continuous_riemannianFiberNormSq_section (I := I) (M := M) g r (m + 1 + 1)
      (covGrad (I := I) (M := M) g r (m + 1) (covGrad (I := I) (M := M) g r m w))
  have hε_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hε_le_one : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    intro n
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hε_tendsto : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hrpow_lim : ∀ x : M, Filter.Tendsto
      (fun n : ℕ => (b x + 1 / ((n : ℝ) + 1)) ^ (p - 1)) Filter.atTop (𝓝 ((b x) ^ (p - 1))) := by
    intro x
    have hbase : Filter.Tendsto (fun n : ℕ => b x + 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (b x)) := by
      have := hε_tendsto
      simpa using (tendsto_const_nhds.add this)
    exact hbase.rpow_const (Or.inr hpm1_nn)
  have hbεn_base_nn : ∀ (n : ℕ) (x : M), 0 ≤ b x + 1 / ((n : ℝ) + 1) := fun n x => by
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith [hb0 x]
  have hdom_rpow : ∀ (n : ℕ) (x : M),
      (b x + 1 / ((n : ℝ) + 1)) ^ (p - 1) ≤ (b x + 1) ^ (p - 1) := by
    intro n x
    apply Real.rpow_le_rpow (hbεn_base_nn n x) _ hpm1_nn
    linarith [hε_le_one n]
  have hbε1_nn : ∀ x : M, 0 ≤ (b x + 1) ^ (p - 1) := fun x =>
    Real.rpow_nonneg (by linarith [hb0 x]) _
  have hbεn_nn : ∀ (n : ℕ) (x : M), 0 ≤ (b x + 1 / ((n : ℝ) + 1)) ^ (p - 1) := fun n x =>
    Real.rpow_nonneg (hbεn_base_nn n x) _
  have hint : ∀ f : M → ℝ, Continuous f → MeasureTheory.Integrable f μ := by
    intro f hf
    exact (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (p := 1)).integrable
      (le_refl 1)
  have hbε1_cont : Continuous (fun x => (b x + 1) ^ (p - 1)) :=
    (hbc.add continuous_const).rpow_const (fun x => Or.inr hpm1_nn)
  have ha12_cont : Continuous (fun x => (a x) ^ (1 / 2 : ℝ)) :=
    hac.rpow_const (fun x => Or.inr (by norm_num))
  have hc12_cont : Continuous (fun x => (c x) ^ (1 / 2 : ℝ)) :=
    hcc.rpow_const (fun x => Or.inr (by norm_num))
  have ha12_nn : ∀ x, 0 ≤ (a x) ^ (1 / 2 : ℝ) := fun x => Real.rpow_nonneg (ha0 x) _
  have hc12_nn : ∀ x, 0 ≤ (c x) ^ (1 / 2 : ℝ) := fun x => Real.rpow_nonneg (hc0 x) _
  have hbp : (∫ x, b x * (b x) ^ (p - 1) ∂μ) = ∫ x, (b x) ^ p ∂μ := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    have hadd := Real.rpow_one_add' (hb0 x) (show (1 : ℝ) + (p - 1) ≠ 0 by linarith)
    rw [show (1 : ℝ) + (p - 1) = p from by ring] at hadd
    exact hadd.symm
  refine ⟨?_, ?_⟩
  · have hconv : Filter.Tendsto
        (fun n : ℕ => ∫ x, b x * (b x + 1 / ((n : ℝ) + 1)) ^ (p - 1) ∂μ) Filter.atTop
        (𝓝 (∫ x, b x * (b x) ^ (p - 1) ∂μ)) :=
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (bound := fun x => b x * (b x + 1) ^ (p - 1))
        (fun n => (hbc.mul ((hbc.add continuous_const).rpow_const
          (fun x => Or.inr hpm1_nn))).aestronglyMeasurable)
        (hint _ (hbc.mul hbε1_cont))
        (fun n => Filter.Eventually.of_forall (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb0 x) (hbεn_nn n x))]
          exact mul_le_mul_of_nonneg_left (hdom_rpow n x) (hb0 x)))
        (Filter.Eventually.of_forall (fun x => tendsto_const_nhds.mul (hrpow_lim x)))
    rw [hbp] at hconv
    exact hconv
  · exact MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun x => (a x) ^ (1 / 2 : ℝ) * (b x + 1) ^ (p - 1) * (c x) ^ (1 / 2 : ℝ))
      (fun n => ((ha12_cont.mul ((hbc.add continuous_const).rpow_const
        (fun x => Or.inr hpm1_nn))).mul hc12_cont).aestronglyMeasurable)
      (hint _ ((ha12_cont.mul hbε1_cont).mul hc12_cont))
      (fun n => Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (mul_nonneg (ha12_nn x) (hbεn_nn n x)) (hc12_nn x))]
        apply mul_le_mul_of_nonneg_right _ (hc12_nn x)
        exact mul_le_mul_of_nonneg_left (hdom_rpow n x) (ha12_nn x)))
      (Filter.Eventually.of_forall (fun x =>
        (tendsto_const_nhds.mul (hrpow_lim x)).mul tendsto_const_nhds))

omit [BoundarylessManifold I M] in
private theorem weightedCovIBP_lpFiberJet_arbitraryExponent_rs
    (g : SmoothRiemannianMetric I M) (p : ℝ) (_hp : 1 < p) (m r : ℕ)
    (w : Integration.L2.SmoothSections.SmoothCcTensor g r m) :
    (∫ x, (riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x
            ((covGrad (I := I) (M := M) g r m w).toSection x)) ^ p
        ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g)) ≤
      (2 * (p - 1) + Real.sqrt (Module.finrank ℝ E : ℝ)) *
        ∫ x, (riemannianFiberNormSq (I := I) (M := M) g r m x (w.toSection x)) ^ (1 / 2 : ℝ) *
            (riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x
              ((covGrad (I := I) (M := M) g r m w).toSection x)) ^ (p - 1) *
            (riemannianFiberNormSq (I := I) (M := M) g r (m + 1 + 1) x
              ((covGrad (I := I) (M := M) g r (m + 1)
                (covGrad (I := I) (M := M) g r m w)).toSection x)) ^ (1 / 2 : ℝ)
          ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) := by
  set D' : ℝ := 2 * (p - 1) + Real.sqrt (Module.finrank ℝ E : ℝ) with hD'
  obtain ⟨hLlim, hRlim⟩ :=
    weightedCovIBP_lpFiberJet_arbitraryExponent_regularityLimit_rs (I := I) (M := M) g p _hp m r w
  have hreg : ∀ n : ℕ, (∫ x, (riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x
              ((covGrad (I := I) (M := M) g r m w).toSection x)) *
            ((riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x
              ((covGrad (I := I) (M := M) g r m w).toSection x)) + 1 / ((n : ℝ) + 1))
              ^ (p - 1)
          ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g)) ≤
        D' * ∫ x, (riemannianFiberNormSq (I := I) (M := M) g r m x (w.toSection x)) ^ (1 / 2 : ℝ) *
            ((riemannianFiberNormSq (I := I) (M := M) g r (m + 1) x
              ((covGrad (I := I) (M := M) g r m w).toSection x)) + 1 / ((n : ℝ) + 1))
              ^ (p - 1) *
            (riemannianFiberNormSq (I := I) (M := M) g r (m + 1 + 1) x
              ((covGrad (I := I) (M := M) g r (m + 1)
                (covGrad (I := I) (M := M) g r m w)).toSection x)) ^ (1 / 2 : ℝ)
          ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) := by
    intro n
    have hεpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact weightedCovIBP_lpFiberJet_arbitraryExponent_regularityIneq_rs (I := I) (M := M) g p _hp m r w
      (1 / ((n : ℝ) + 1)) hεpos
  exact le_of_tendsto_of_tendsto' hLlim (hRlim.const_mul D') hreg

end GeneralValenceRS

end DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg

namespace DifferentialGeometry.Analysis.Sobolev

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Connection.CovariantGradient (covGrad)

omit [BoundarylessManifold I M] in
theorem integral_covGrad_rpow_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (p : ℝ) (hp : 1 < p)
    (u : Integration.L2.SmoothSections.SmoothCcTensor g r s) :
    (∫ x, (riemannianFiberNormSq (I := I) (M := M) g r (s + 1) x
            ((covGrad (I := I) (M := M) g r s u).toSection x)) ^ p
        ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g)) ≤
      (2 * (p - 1) + Real.sqrt (Module.finrank ℝ E : ℝ)) *
        ∫ x, (riemannianFiberNormSq (I := I) (M := M) g r s x (u.toSection x)) ^ (1 / 2 : ℝ) *
            (riemannianFiberNormSq (I := I) (M := M) g r (s + 1) x
              ((covGrad (I := I) (M := M) g r s u).toSection x)) ^ (p - 1) *
            (riemannianFiberNormSq (I := I) (M := M) g r (s + 1 + 1) x
              ((covGrad (I := I) (M := M) g r (s + 1)
                (covGrad (I := I) (M := M) g r s u)).toSection x)) ^ (1 / 2 : ℝ)
          ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) :=
  DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.weightedCovIBP_lpFiberJet_arbitraryExponent_rs
    (I := I) (M := M) g p hp s r u

end DifferentialGeometry.Analysis.Sobolev

end
