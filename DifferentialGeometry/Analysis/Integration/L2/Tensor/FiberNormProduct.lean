module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormProduct.Defs
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormIdentity
public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise
  riemannianFiberNormSq_nonneg)

namespace DifferentialGeometry.Analysis.Integration.L2.Tensor

open scoped ContDiff _root_.Manifold _root_.Topology ENNReal
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
private theorem l2_sq_eq_fiber_int
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    Pairing.tensorL2Norm (I := I) (M := M) g r s S.toFun ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g r s x
          (S.toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hfun : S.toFun = fun x =>
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (𝕜 := ℝ) (E := E)
        (I := I) (M := M)
        (r := r) (s := s) (x := x) (S.toSection x) := rfl
  rw [hfun]
  exact tensorL2Norm_sq_eq_integral_riemannianFiberNormSq
    (I := I) (M := M) g r s _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
theorem fiberLpFun_continuous
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) : Continuous (FiberNormProduct.fiberLpFun g r s S) := by
  apply Real.continuous_sqrt.comp
  have h := SmoothCcTensor.continuous_inner_self (I := I) (M := M) S
  refine h.congr (fun x => ?_)
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise
    (I := I) (M := M) g r s x (S.toSection x),
    ← SmoothCcTensor.toFun_apply (I := I) (M := M) S x]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
theorem fiberLpFun_nonneg
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (x : M) : 0 ≤ FiberNormProduct.fiberLpFun g r s S x :=
  Real.sqrt_nonneg _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem fiber_lp2_eq_l2
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    lpNorm (FiberNormProduct.fiberLpFun g r s S) 2
        (riemannianVolumeMeasure (I := I) (M := M) g) = ‖S‖ := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have hcont := fiberLpFun_continuous (I := I) (M := M) g r s S
  have hmeas : AEStronglyMeasurable (FiberNormProduct.fiberLpFun g r s S) μ :=
    hcont.aestronglyMeasurable
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hmeas]
  have hpoint : ∀ x : M,
      ‖FiberNormProduct.fiberLpFun g r s S x‖ ^ ((2 : ENNReal).toReal) =
        riemannianFiberNormSq (I := I) (M := M) g r s x
          (S.toSection x) := by
    intro x
    rw [show ((2 : ENNReal).toReal) = (2 : ℝ) by norm_num,
      Real.norm_eq_abs, abs_of_nonneg (fiberLpFun_nonneg g r s S x),
      Real.rpow_two]
    exact Real.sq_sqrt
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x _)
  simp_rw [hpoint]
  rw [show ((2 : ENNReal).toReal)⁻¹ = (1 / 2 : ℝ) by norm_num,
    ← Real.sqrt_eq_rpow]
  rw [← l2_sq_eq_fiber_int
    (I := I) (M := M) g r s S,
    Real.sqrt_sq (Pairing.tensorL2Norm_nonneg (I := I) (M := M) g r s S.toFun),
    ← SmoothCcTensor.norm_def (I := I) (M := M) S]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem integral_fiberLpFun_mul_three_le_lpNorm
    (g : SmoothRiemannianMetric I M)
    (r6 s6 r3 s3 r2 s2 : ℕ)
    (A : SmoothCcTensor g r6 s6)
    (B : SmoothCcTensor g r3 s3)
    (C : SmoothCcTensor g r2 s2)
    {p q : ℝ≥0∞} (hpq : ENNReal.HolderTriple p q 2) :
    ∫ x, FiberNormProduct.fiberLpFun g r6 s6 A x * FiberNormProduct.fiberLpFun g r3 s3 B x *
          FiberNormProduct.fiberLpFun g r2 s2 C x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      lpNorm (FiberNormProduct.fiberLpFun g r6 s6 A) p
          (riemannianVolumeMeasure (I := I) (M := M) g) *
        lpNorm (FiberNormProduct.fiberLpFun g r3 s3 B) q
          (riemannianVolumeMeasure (I := I) (M := M) g) *
        lpNorm (FiberNormProduct.fiberLpFun g r2 s2 C) 2
          (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := by
    dsimp [μ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  let f6 : M → ℝ := FiberNormProduct.fiberLpFun g r6 s6 A
  let f3 : M → ℝ := FiberNormProduct.fiberLpFun g r3 s3 B
  let f2 : M → ℝ := FiberNormProduct.fiberLpFun g r2 s2 C
  have hf6c : Continuous f6 :=
    fiberLpFun_continuous (I := I) (M := M) g r6 s6 A
  have hf3c : Continuous f3 :=
    fiberLpFun_continuous (I := I) (M := M) g r3 s3 B
  have hf2c : Continuous f2 :=
    fiberLpFun_continuous (I := I) (M := M) g r2 s2 C
  have hf6mem : MemLp f6 p μ :=
    hf6c.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf3mem : MemLp f3 q μ :=
    hf3c.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2mem : MemLp f2 2 μ :=
    hf2c.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfc : Continuous (fun x => f6 x * f3 x * f2 x) :=
    (hf6c.mul hf3c).mul hf2c
  have h63 :
      eLpNorm (fun x => f6 x * f3 x) 2 μ ≤
        eLpNorm f6 p μ * eLpNorm f3 q μ := by
    simpa using
      (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
        (p := p) (q := q) (r := 2) (μ := μ)
        (fun a b : ℝ => a * b) 1 (by fun_prop)
        hf6c.aestronglyMeasurable hf3c.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun _ => by
          rw [Real.norm_eq_abs, abs_mul]
          norm_num)) (hpqr := hpq))
  have h221 :
      eLpNorm (fun x => (f6 x * f3 x) * f2 x) 1 μ ≤
        eLpNorm (fun x => f6 x * f3 x) 2 μ * eLpNorm f2 2 μ := by
    have h :=
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
        (p := (2 : ENNReal)) (q := 2) (r := 1) (μ := μ)
        (fun a b : ℝ => a * b) 1 (by fun_prop)
        (hf6c.mul hf3c).aestronglyMeasurable hf2c.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun _ => by
          rw [Real.norm_eq_abs, abs_mul]
          norm_num))
    have hmul : f6 * f3 = fun x => f6 x * f3 x := by
      funext x
      rfl
    rw [hmul] at h
    simpa only [ENNReal.coe_one, one_mul] using h
  have hENN :
      eLpNorm (fun x => f6 x * f3 x * f2 x) 1 μ ≤
        (eLpNorm f6 p μ * eLpNorm f3 q μ) * eLpNorm f2 2 μ :=
    h221.trans (mul_le_mul_left h63 _)
  have hfinite :
      (eLpNorm f6 p μ * eLpNorm f3 q μ) * eLpNorm f2 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hf6mem.eLpNorm_ne_top hf3mem.eLpNorm_ne_top)
      hf2mem.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfinite hENN
  rw [toReal_eLpNorm,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    toReal_eLpNorm,
    toReal_eLpNorm,
    toReal_eLpNorm] at hreal
  rw [lpNorm_one_eq_integral_norm hfc.aestronglyMeasurable] at hreal
  have hnonneg : ∀ x : M, 0 ≤ f6 x * f3 x * f2 x := fun x =>
    mul_nonneg
      (mul_nonneg (fiberLpFun_nonneg g r6 s6 A x)
        (fiberLpFun_nonneg g r3 s3 B x))
      (fiberLpFun_nonneg g r2 s2 C x)
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)] at hreal
  simpa only [μ, f6, f3, f2, mul_assoc] using hreal

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem integral_fiberLpFun_mul_three_le_linf_l2_l2
    (g : SmoothRiemannianMetric I M)
    (rInf sInf r2a s2a r2b s2b : ℕ)
    (A : SmoothCcTensor g rInf sInf)
    (B : SmoothCcTensor g r2a s2a)
    (C : SmoothCcTensor g r2b s2b)
    (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ x : M, FiberNormProduct.fiberLpFun g rInf sInf A x ≤ K) :
    ∫ x, FiberNormProduct.fiberLpFun g rInf sInf A x * FiberNormProduct.fiberLpFun g r2a s2a B x *
          FiberNormProduct.fiberLpFun g r2b s2b C x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      K * ‖B‖ * ‖C‖ := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := by
    dsimp [μ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  let fInf : M → ℝ := FiberNormProduct.fiberLpFun g rInf sInf A
  let f2a : M → ℝ := FiberNormProduct.fiberLpFun g r2a s2a B
  let f2b : M → ℝ := FiberNormProduct.fiberLpFun g r2b s2b C
  have hfInfc : Continuous fInf :=
    fiberLpFun_continuous (I := I) (M := M) g rInf sInf A
  have hf2ac : Continuous f2a :=
    fiberLpFun_continuous (I := I) (M := M) g r2a s2a B
  have hf2bc : Continuous f2b :=
    fiberLpFun_continuous (I := I) (M := M) g r2b s2b C
  have hf2amem : MemLp f2a 2 μ :=
    hf2ac.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2bmem : MemLp f2b 2 μ :=
    hf2bc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfc : Continuous (fun x => f2a x * f2b x) := hf2ac.mul hf2bc
  have : ENNReal.HolderTriple (2 : ENNReal) 2 1 := by
    exact ENNReal.HolderTriple.of_toReal (by
      rw [Real.holderTriple_iff]
      norm_num)
  have h22 :
      eLpNorm (fun x => f2a x * f2b x) 1 μ ≤
        eLpNorm f2a 2 μ * eLpNorm f2b 2 μ := by
    simpa using
      (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
        (p := (2 : ENNReal)) (q := 2) (r := 1) (μ := μ)
        (fun a b : ℝ => a * b) 1 (by fun_prop)
        hf2ac.aestronglyMeasurable hf2bc.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun _ => by
          rw [Real.norm_eq_abs, abs_mul]
          norm_num)))
  have hfinite : eLpNorm f2a 2 μ * eLpNorm f2b 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top hf2amem.eLpNorm_ne_top hf2bmem.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfinite h22
  rw [toReal_eLpNorm,
    ENNReal.toReal_mul,
    toReal_eLpNorm,
    toReal_eLpNorm] at hreal
  rw [lpNorm_one_eq_integral_norm hfc.aestronglyMeasurable] at hreal
  have hprod_nonneg : ∀ x : M, 0 ≤ f2a x * f2b x := fun x =>
    mul_nonneg (fiberLpFun_nonneg g r2a s2a B x)
      (fiberLpFun_nonneg g r2b s2b C x)
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hprod_nonneg _)] at hreal
  rw [fiber_lp2_eq_l2 (I := I) (M := M) g r2a s2a B,
    fiber_lp2_eq_l2 (I := I) (M := M) g r2b s2b C] at hreal
  have hleft : Integrable (fun x => fInf x * f2a x * f2b x) μ :=
    ((hfInfc.mul hf2ac).mul hf2bc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hright : Integrable (fun x => K * (f2a x * f2b x)) μ :=
    (continuous_const.mul (hf2ac.mul hf2bc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    ∫ x, FiberNormProduct.fiberLpFun g rInf sInf A x * FiberNormProduct.fiberLpFun g r2a s2a B x *
          FiberNormProduct.fiberLpFun g r2b s2b C x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ x, fInf x * f2a x * f2b x ∂μ := by rfl
    _ ≤ ∫ x, K * (f2a x * f2b x) ∂μ := by
      exact integral_mono hleft hright (fun x => by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hA x) (hprod_nonneg x))
    _ = K * ∫ x, f2a x * f2b x ∂μ := by
      rw [integral_const_mul]
    _ ≤ K * (‖B‖ * ‖C‖) := mul_le_mul_of_nonneg_left hreal hK
    _ = K * ‖B‖ * ‖C‖ := by ring


end DifferentialGeometry.Analysis.Integration.L2.Tensor

namespace DifferentialGeometry.Analysis.Integration.L2.Tensor

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq
  riemannianFiberNormSq_nonneg)

open scoped ContDiff _root_.Manifold _root_.Topology ENNReal
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem operatorFieldApply_l2_le_lp_mul_lq
    {p q : ℝ≥0∞} (hpq : p⁻¹ + q⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W‖ ≤
      lpNorm (FiberNormProduct.fiberLpFun g r s Φ) p
          (riemannianVolumeMeasure (I := I) (M := M) g) *
        lpNorm (FiberNormProduct.fiberLpFun g 0 r W) q
          (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := by
    dsimp [μ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  let Y : SmoothCcTensor g 0 s :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W
  have hΦc := fiberLpFun_continuous (I := I) (M := M) g r s Φ
  have hWc := fiberLpFun_continuous (I := I) (M := M) g 0 r W
  have hYc := fiberLpFun_continuous (I := I) (M := M) g 0 s Y
  have hΦmem : MemLp (FiberNormProduct.fiberLpFun g r s Φ) p μ :=
    hΦc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWmem : MemLp (FiberNormProduct.fiberLpFun g 0 r W) q μ :=
    hWc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hYmem : MemLp (FiberNormProduct.fiberLpFun g 0 s Y) 2 μ :=
    hYc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpqr : ENNReal.HolderTriple p q 2 := ⟨hpq⟩
  have hpt : ∀ x : M,
      FiberNormProduct.fiberLpFun g 0 s Y x ≤
        FiberNormProduct.fiberLpFun g r s Φ x * FiberNormProduct.fiberLpFun g 0 r W x := by
    intro x
    dsimp [FiberNormProduct.fiberLpFun, Y]
    have h := DifferentialGeometry.Geometry.Connection.OperatorField.riemannianFiberNormSq_compRS_le_mul
      (I := I) (M := M) g 0 r s x (Φ.toSection x) (W.toSection x)
    refine (Real.sqrt_le_sqrt h).trans_eq ?_
    rw [Real.sqrt_mul
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x _)]
  have hmono :
      eLpNorm (FiberNormProduct.fiberLpFun g 0 s Y) 2 μ ≤
        eLpNorm (fun x => FiberNormProduct.fiberLpFun g r s Φ x * FiberNormProduct.fiberLpFun g 0 r W x) 2 μ := by
    apply eLpNorm_mono hYmem.aestronglyMeasurable
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (fiberLpFun_nonneg g 0 s Y x),
      Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (fiberLpFun_nonneg g r s Φ x)
          (fiberLpFun_nonneg g 0 r W x))]
    exact hpt x
  have hholder :
      eLpNorm (fun x => FiberNormProduct.fiberLpFun g r s Φ x * FiberNormProduct.fiberLpFun g 0 r W x) 2 μ ≤
        eLpNorm (FiberNormProduct.fiberLpFun g r s Φ) p μ *
          eLpNorm (FiberNormProduct.fiberLpFun g 0 r W) q μ := by
    simpa using
      (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
        (p := p) (q := q) (r := 2) (μ := μ)
        (fun a b : ℝ => a * b) 1 (by fun_prop)
        hΦc.aestronglyMeasurable hWc.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          norm_num)) (hpqr := ⟨hpq⟩))
  have hENN := hmono.trans hholder
  have hfinite :
      eLpNorm (FiberNormProduct.fiberLpFun g r s Φ) p μ *
          eLpNorm (FiberNormProduct.fiberLpFun g 0 r W) q μ ≠ ⊤ :=
    ENNReal.mul_ne_top hΦmem.eLpNorm_ne_top hWmem.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfinite hENN
  rw [toReal_eLpNorm,
    ENNReal.toReal_mul, toReal_eLpNorm,
    toReal_eLpNorm] at hreal
  rw [← fiber_lp2_eq_l2 (I := I) (M := M) g 0 s Y]
  exact hreal

end DifferentialGeometry.Analysis.Integration.L2.Tensor
