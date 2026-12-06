module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
public import DifferentialGeometry.Analysis.Integration.L2.Pairing.PointwiseDomination
public import DifferentialGeometry.Geometry.Metric.Volume.UniformComparison
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.ENNReal.Holder
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise
  riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Analysis.Spectral

open scoped ContDiff _root_.Manifold _root_.Topology ENNReal
open MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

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
theorem fiber_mul3_l632
    (g : SmoothRiemannianMetric I M)
    (r6 s6 r3 s3 r2 s2 : ℕ)
    (A : SmoothCcTensor g r6 s6)
    (B : SmoothCcTensor g r3 s3)
    (C : SmoothCcTensor g r2 s2) :
    ∫ x, fiberLpFun g r6 s6 A x * fiberLpFun g r3 s3 B x *
          fiberLpFun g r2 s2 C x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      lpNorm (fiberLpFun g r6 s6 A) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) *
        lpNorm (fiberLpFun g r3 s3 B) 3
          (riemannianVolumeMeasure (I := I) (M := M) g) * ‖C‖ := by
  have h := DifferentialGeometry.Analysis.Spectral.integral_fiberLpFun_mul_three_le_lpNorm
    (I := I) (M := M) (p := 6) (q := 3) g r6 s6 r3 s3 r2 s2 A B C
    (hpq := by
      exact ENNReal.HolderTriple.of_toReal (by
        rw [Real.holderTriple_iff]
        norm_num))
  simpa only [fiber_lp2_eq_l2 (I := I) (M := M) g r2 s2 C] using h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem abs_inner_le_lpNorm_six_mul_three_mul_two
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Q B : SmoothCcTensor g r s)
    (rA sA rC sC : ℕ)
    (A : SmoothCcTensor g rA sA) (C : SmoothCcTensor g rC sC)
    (K : ℝ) (hK : 0 ≤ K)
    (hQ : ∀ x : M,
      fiberLpFun g r s Q x ≤
        K * fiberLpFun g rA sA A x * fiberLpFun g rC sC C x) :
    |Inner.inner ℝ Q B| ≤
      K * (lpNorm (fiberLpFun g rA sA A) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) *
        lpNorm (fiberLpFun g rC sC C) 3
          (riemannianVolumeMeasure (I := I) (M := M) g) * ‖B‖) := by
  have hdom :=
    DifferentialGeometry.Analysis.Integral.L2.abs_inner_le_integral_of_pointwise_fiberNorm_le
      (I := I) (M := M) g r s Q B rA sA rC sC A C K hQ
  have hholder := fiber_mul3_l632 (I := I) (M := M) g
    rA sA rC sC r s A C B
  calc
    |Inner.inner ℝ Q B| ≤
        K * ∫ x, fiberLpFun g rA sA A x * fiberLpFun g r s B x *
          fiberLpFun g rC sC C x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := hdom
    _ = K * ∫ x, fiberLpFun g rA sA A x * fiberLpFun g rC sC C x *
          fiberLpFun g r s B x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      congr 1
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by ring)
    _ ≤ K * (lpNorm (fiberLpFun g rA sA A) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) *
        lpNorm (fiberLpFun g rC sC C) 3
          (riemannianVolumeMeasure (I := I) (M := M) g) * ‖B‖) :=
      mul_le_mul_of_nonneg_left hholder hK

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem abs_inner_le_of_pointwise_fiberNorm_le_mul_linf
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Q B : SmoothCcTensor g r s)
    (rA sA rC sC : ℕ)
    (A : SmoothCcTensor g rA sA) (C : SmoothCcTensor g rC sC)
    (K KA : ℝ) (hK : 0 ≤ K) (hKA : 0 ≤ KA)
    (hQ : ∀ x : M,
      fiberLpFun g r s Q x ≤
        K * fiberLpFun g rA sA A x * fiberLpFun g rC sC C x)
    (hA : ∀ x : M, fiberLpFun g rA sA A x ≤ KA) :
    |Inner.inner ℝ Q B| ≤ K * (KA * ‖B‖ * ‖C‖) := by
  have hdom :=
    DifferentialGeometry.Analysis.Integral.L2.abs_inner_le_integral_of_pointwise_fiberNorm_le
      (I := I) (M := M) g r s Q B rA sA rC sC A C K hQ
  have hholder := DifferentialGeometry.Analysis.Spectral.integral_fiberLpFun_mul_three_le_linf_l2_l2 (I := I) (M := M) g
    rA sA r s rC sC A B C KA hKA hA
  calc
    |Inner.inner ℝ Q B| ≤
        K * ∫ x, fiberLpFun g rA sA A x * fiberLpFun g r s B x *
          fiberLpFun g rC sC C x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := hdom
    _ ≤ K * (KA * ‖B‖ * ‖C‖) :=
      mul_le_mul_of_nonneg_left hholder hK

omit [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem fiberLp_slotExtend
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (p : ℝ≥0∞) :
    lpNorm (fiberLpFun g (r + 1) (s + 1)
        (slotExtend (I := I) (M := M) g r s S)) p
        (riemannianVolumeMeasure (I := I) (M := M) g) =
      Real.sqrt (Module.finrank ℝ E) *
        lpNorm (fiberLpFun g r s S) p
          (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let k : ℝ := Real.sqrt (Module.finrank ℝ E)
  have hfun :
      fiberLpFun g (r + 1) (s + 1)
          (slotExtend (I := I) (M := M) g r s S) =
        k • fiberLpFun g r s S := by
    funext x
    change Real.sqrt
        (riemannianFiberNormSq (I := I) (M := M) g (r + 1) (s + 1) x
          ((slotExtend (I := I) (M := M) g r s S).toSection x)) =
      k * Real.sqrt
        (riemannianFiberNormSq (I := I) (M := M) g r s x
          (S.toSection x))
    rw [riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g r s S x,
      Real.sqrt_mul (Nat.cast_nonneg (Module.finrank ℝ E))]
  rw [hfun, lpNorm_const_smul]
  rw [coe_nnNorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem fiberNorm_eLpNorm_three_le_six
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
      lpNorm (fiberLpFun g r s S) 3
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤
        (((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ) ^
            (1 / 6 : ℝ)).toReal *
          lpNorm (fiberLpFun g r s S) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := by
    dsimp [μ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  have hcont := fiberLpFun_continuous (I := I) (M := M) g r s S
  have hmem : MemLp (fiberLpFun g r s S) 6 μ :=
    hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := μ) (f := fiberLpFun g r s S) (p := (3 : ℝ≥0∞)) (q := 6)
    (by norm_num) hcont.aestronglyMeasurable
  have hpow : μ Set.univ ^
      (1 / (3 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
  have htop : eLpNorm (fiberLpFun g r s S) 6 μ * μ Set.univ ^
      (1 / (3 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hmem.eLpNorm_ne_top hpow
  have hreal := ENNReal.toReal_mono htop hcmp
  rw [toReal_eLpNorm, ENNReal.toReal_mul,
    toReal_eLpNorm,
    show 1 / (3 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal =
      (1 / 6 : ℝ) by norm_num] at hreal
  simpa only [μ, mul_comm] using hreal

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem fiberLp3_le_lp6
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g r s,
      lpNorm (fiberLpFun g r s S) 3
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤
        C * lpNorm (fiberLpFun g r s S) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := by
    dsimp [μ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  let V : ℝ := (μ Set.univ ^ (1 / 6 : ℝ)).toReal
  refine ⟨V, ENNReal.toReal_nonneg, ?_⟩
  intro S
  have hcont := fiberLpFun_continuous (I := I) (M := M) g r s S
  have hmem : MemLp (fiberLpFun g r s S) 6 μ :=
    hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := μ) (f := fiberLpFun g r s S) (p := (3 : ℝ≥0∞)) (q := 6)
    (by norm_num) hcont.aestronglyMeasurable
  have hpow : μ Set.univ ^
      (1 / (3 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
  have htop : eLpNorm (fiberLpFun g r s S) 6 μ * μ Set.univ ^
      (1 / (3 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hmem.eLpNorm_ne_top hpow
  have hreal := ENNReal.toReal_mono htop hcmp
  rw [toReal_eLpNorm, ENNReal.toReal_mul,
    toReal_eLpNorm,
    show 1 / (3 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal =
      (1 / 6 : ℝ) by norm_num] at hreal
  simpa only [V, mul_comm] using hreal

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem operatorFieldApplication_l2_right
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r)
    (B : ℝ) (hB : 0 ≤ B)
    (hW : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 r x
        (W.toSection x) ≤ B ^ 2) :
    ‖operatorFieldApply (I := I) (M := M) g r s Φ W‖ ≤ ‖Φ‖ * B := by
  classical
  set F : M → ℝ := fun x => B ^ 2 *
    riemannianFiberNormSq (I := I) (M := M) g r s x
      (Φ.toSection x) with hF_def
  have hF_int : Integrable F
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [hF_def]
    exact (integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g r s Φ).const_mul _
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
          ((operatorFieldApply (I := I) (M := M) g r s Φ W).toSection x) ≤ F x := by
    intro x
    rw [operatorFieldApplication_toSection]
    refine le_trans (riemannianFiberNormSq_compRS_le_mul
      (I := I) (M := M) g 0 r s x (Φ.toSection x) (W.toSection x)) ?_
    rw [hF_def]
    calc
      riemannianFiberNormSq (I := I) (M := M) g r s x (Φ.toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g 0 r x (W.toSection x)
          ≤ riemannianFiberNormSq (I := I) (M := M) g r s x
              (Φ.toSection x) * B ^ 2 :=
        mul_le_mul_of_nonneg_left (hW x)
          (riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x _)
      _ = B ^ 2 * riemannianFiberNormSq (I := I) (M := M) g r s x
          (Φ.toSection x) := by ring
  have hsq : ‖operatorFieldApply (I := I) (M := M) g r s Φ W‖ ^ 2 ≤
      ‖Φ‖ ^ 2 * B ^ 2 := by
    have h1 := Sobolev.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
      (I := I) (M := M) g 0 s
      (operatorFieldApply (I := I) (M := M) g r s Φ W) F hF_int hpt
    rw [hF_def, integral_const_mul] at h1
    have hbridge :=
      Sobolev.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g r s Φ
    rw [← hbridge, ← SmoothCcTensor.norm_def (I := I) (M := M)] at h1
    nlinarith [h1]
  have hrhs : 0 ≤ ‖Φ‖ * B := mul_nonneg (norm_nonneg _) hB
  refine le_of_sq_le_sq ?_ hrhs
  rw [mul_pow]
  exact hsq

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem operatorFieldApplication_l6_l3_l2
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    ‖operatorFieldApply (I := I) (M := M) g r s Φ W‖ ≤
      lpNorm (fiberLpFun g r s Φ) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) *
        lpNorm (fiberLpFun g 0 r W) 3
          (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := by
    dsimp [μ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  let Y : SmoothCcTensor g 0 s :=
    operatorFieldApply (I := I) (M := M) g r s Φ W
  have hΦc := fiberLpFun_continuous (I := I) (M := M) g r s Φ
  have hWc := fiberLpFun_continuous (I := I) (M := M) g 0 r W
  have hYc := fiberLpFun_continuous (I := I) (M := M) g 0 s Y
  have hΦmem : MemLp (fiberLpFun g r s Φ) 6 μ :=
    hΦc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWmem : MemLp (fiberLpFun g 0 r W) 3 μ :=
    hWc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hYmem : MemLp (fiberLpFun g 0 s Y) 2 μ :=
    hYc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have : ENNReal.HolderTriple (6 : ENNReal) 3 2 := by
    exact ENNReal.HolderTriple.of_toReal (by
      rw [Real.holderTriple_iff]
      norm_num)
  have hpt : ∀ x : M,
      fiberLpFun g 0 s Y x ≤
        fiberLpFun g r s Φ x * fiberLpFun g 0 r W x := by
    intro x
    dsimp [fiberLpFun, Y]
    have h := riemannianFiberNormSq_compRS_le_mul
      (I := I) (M := M) g 0 r s x (Φ.toSection x) (W.toSection x)
    refine (Real.sqrt_le_sqrt h).trans_eq ?_
    rw [Real.sqrt_mul
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x _)]
  have hmono :
      eLpNorm (fiberLpFun g 0 s Y) 2 μ ≤
        eLpNorm (fun x => fiberLpFun g r s Φ x * fiberLpFun g 0 r W x) 2 μ := by
    apply eLpNorm_mono hYmem.aestronglyMeasurable
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (fiberLpFun_nonneg g 0 s Y x),
      Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (fiberLpFun_nonneg g r s Φ x)
          (fiberLpFun_nonneg g 0 r W x))]
    exact hpt x
  have hholder :
      eLpNorm (fun x => fiberLpFun g r s Φ x * fiberLpFun g 0 r W x) 2 μ ≤
        eLpNorm (fiberLpFun g r s Φ) 6 μ *
          eLpNorm (fiberLpFun g 0 r W) 3 μ := by
    simpa using
      (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
        (p := (6 : ENNReal)) (q := 3) (r := 2) (μ := μ)
        (fun a b : ℝ => a * b) 1 (by fun_prop)
        hΦc.aestronglyMeasurable hWc.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          norm_num)))
  have hENN := hmono.trans hholder
  have hfinite :
      eLpNorm (fiberLpFun g r s Φ) 6 μ *
          eLpNorm (fiberLpFun g 0 r W) 3 μ ≠ ⊤ :=
    ENNReal.mul_ne_top hΦmem.eLpNorm_ne_top hWmem.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfinite hENN
  rw [toReal_eLpNorm,
    ENNReal.toReal_mul, toReal_eLpNorm,
    toReal_eLpNorm] at hreal
  rw [← fiber_lp2_eq_l2 (I := I) (M := M) g 0 s Y]
  exact hreal

end DifferentialGeometry.Analysis.Spectral

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric.Volume
open MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open scoped ContDiff _root_.Manifold _root_.Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem fiber_lp_three_le_uniform_constant_mul_lp_six
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        ∀ (r s : ℕ) (S : SmoothCcTensor g r s),
          lpNorm (fiberLpFun g r s S) 3
              (riemannianVolumeMeasure (I := I) (M := M) g) ≤
            C * lpNorm (fiberLpFun g r s S) 6
              (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let VBase : ℝ :=
    ((riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ).toReal
  let C : ℝ :=
    (volCompareC (E := E) Λ * VBase) ^ (1 / 6 : ℝ)
  have hbase : 0 ≤ VBase := by
    dsimp [VBase]
    exact ENNReal.toReal_nonneg
  have hvolC : 0 ≤ volCompareC (E := E) Λ := by
    exact Real.sqrt_nonneg _
  have hC : 0 ≤ C := by
    dsimp [C]
    exact Real.rpow_nonneg (mul_nonneg hvolC hbase) _
  refine ⟨C, hC, ?_⟩
  intro g hEq r s S
  have hroot :
      (((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ) ^
          (1 / 6 : ℝ)).toReal ≤ C := by
    rw [← ENNReal.toReal_rpow]
    dsimp only [C, VBase]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (volumeReal_cross (I := I) (M := M) gBase g hEq).1 (by norm_num)
  calc
    lpNorm (fiberLpFun g r s S) 3
        (riemannianVolumeMeasure (I := I) (M := M) g) ≤
      (((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ) ^
          (1 / 6 : ℝ)).toReal *
        lpNorm (fiberLpFun g r s S) 6
          (riemannianVolumeMeasure (I := I) (M := M) g) :=
      fiberNorm_eLpNorm_three_le_six (I := I) (M := M) g r s S
    _ ≤ C * lpNorm (fiberLpFun g r s S) 6
        (riemannianVolumeMeasure (I := I) (M := M) g) :=
      mul_le_mul_of_nonneg_right hroot lpNorm_nonneg

end DifferentialGeometry.Analysis.Spectral
