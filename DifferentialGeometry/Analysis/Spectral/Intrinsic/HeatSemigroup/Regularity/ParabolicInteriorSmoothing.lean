module

public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Operator.Basic

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a : ℝ} {T : ℝ}

def forcingMass (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) (c : ℝ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) : ℝ :=
  Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i c *
    ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2

def solutionFieldMass (hT : 0 ≤ T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) (c : ℝ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) : ℝ :=
  Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i c *
    ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2

omit [NeZero (Module.finrank ℝ E)] in
lemma forcingMass_nonneg (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (c : ℝ) (i : TensorEigenIdx (I := I) (M := M) g r s) :
    0 ≤ forcingMass (I := I) (M := M) f c i :=
  mul_nonneg (Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i c) (sq_nonneg _)

omit [NeZero (Module.finrank ℝ E)] in
lemma solutionFieldMass_nonneg (hT : 0 ≤ T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) (c : ℝ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    0 ≤ solutionFieldMass (I := I) (M := M) hT f c i :=
  mul_nonneg (Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i c) (sq_nonneg _)

omit [NeZero (Module.finrank ℝ E)] in
theorem solutionFieldMass_le_forcingMass (hT : 0 ≤ T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) (c : ℝ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    solutionFieldMass (I := I) (M := M) hT f (c + 2) i ≤
      (1 + T) ^ 2 * forcingMass (I := I) (M := M) f c i := by
  have hbound :
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (c + 2) *
          ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2 ≤
        (1 + T) ^ 2 * (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i c *
          ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) := by
    have hperMode := one_add_lambda_mul_norm_solutionModeCoeff_le (I := I) (M := M)
      (a := a) hT f i
    set lam := TensorEigenIdx.lambda (I := I) (M := M) i with hlam_def
    have hlam_nn : 0 ≤ lam := tensor_lambda_nonneg (I := I) (M := M) i
    have hbase_pos : (0 : ℝ) < 1 + lam :=
      add_pos_of_pos_of_nonneg zero_lt_one hlam_nn
    have hwc_nn : 0 ≤ Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i c :=
      Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i c
    have hsol_nn : 0 ≤ ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ :=
      norm_nonneg _
    have hweight_split :
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (c + 2) =
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i c * (1 + lam) ^ 2 := by
      rw [Tensor.SobolevScale.tensorSobolevWeight, Tensor.SobolevScale.tensorSobolevWeight, hlam_def,
        Real.rpow_add hbase_pos,
        show ((2 : ℝ)) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
    have hsq : ((1 + lam) *
          ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖) ^ 2 ≤
        ((1 + T) * ‖timeModeCoeff (I := I) (M := M) f i‖) ^ 2 := by
      have hlhs_nn : 0 ≤ (1 + lam) *
          ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ :=
        mul_nonneg hbase_pos.le hsol_nn
      have hrhs_nn : 0 ≤ (1 + T) * ‖timeModeCoeff (I := I) (M := M) f i‖ :=
        mul_nonneg (add_nonneg zero_le_one hT) (norm_nonneg _)
      simpa only [pow_two] using mul_le_mul hperMode hperMode hlhs_nn hrhs_nn
    calc Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (c + 2) *
            ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖ ^ 2
        = Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i c *
            (((1 + lam) *
              ‖solutionModeCoeff (I := I) (M := M) (a := a) hT f i‖) ^ 2) := by
          rw [hweight_split, mul_pow, mul_assoc]
      _ ≤ Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i c *
            (((1 + T) * ‖timeModeCoeff (I := I) (M := M) f i‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hwc_nn
      _ = (1 + T) ^ 2 * (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i c *
            ‖timeModeCoeff (I := I) (M := M) f i‖ ^ 2) := by
          rw [mul_pow, mul_left_comm]
  simpa [solutionFieldMass, forcingMass] using hbound

omit [NeZero (Module.finrank ℝ E)] in
theorem solutionFieldMass_summable_of_forcingMass_summable (hT : 0 ≤ T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) (c : ℝ)
    (hf : Summable (forcingMass (I := I) (M := M) f c)) :
    Summable (solutionFieldMass (I := I) (M := M) hT f (c + 2)) := by
  refine Summable.of_nonneg_of_le
    (fun i => solutionFieldMass_nonneg (I := I) (M := M) hT f (c + 2) i)
    (fun i => solutionFieldMass_le_forcingMass (I := I) (M := M) hT f c i)
    (hf.mul_left ((1 + T) ^ 2))

omit [NeZero (Module.finrank ℝ E)] in
theorem solutionFieldMass_summable_succ (hT : 0 ≤ T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) (c : ℝ)
    (hcouple : ∀ d : ℝ,
      Summable (solutionFieldMass (I := I) (M := M) hT f (d + 1)) →
        Summable (forcingMass (I := I) (M := M) f d))
    (hc : Summable (solutionFieldMass (I := I) (M := M) hT f (c + 1))) :
    Summable (solutionFieldMass (I := I) (M := M) hT f (c + 2)) :=
  solutionFieldMass_summable_of_forcingMass_summable (I := I) (M := M) hT f c
    (hcouple c hc)

omit [NeZero (Module.finrank ℝ E)] in
theorem solutionFieldMass_summable_bootstrap (hT : 0 ≤ T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) {b : ℝ}
    (hcouple : ∀ d : ℝ,
      Summable (solutionFieldMass (I := I) (M := M) hT f (d + 1)) →
        Summable (forcingMass (I := I) (M := M) f d))
    (hbase : Summable (solutionFieldMass (I := I) (M := M) hT f b)) :
    ∀ n : ℕ, Summable (solutionFieldMass (I := I) (M := M) hT f (b + n)) := by
  intro n
  induction n with
  | zero => simpa using hbase
  | succ k ih =>
    have hstep := solutionFieldMass_summable_succ (I := I) (M := M) hT f (b + k - 1)
      hcouple
    have hrw1 : (b + (k : ℝ) - 1) + 1 = b + (k : ℝ) := by ring
    have hrw2 : (b + (k : ℝ) - 1) + 2 = b + ((k : ℕ) + 1 : ℕ) := by push_cast; ring
    rw [hrw1] at hstep
    rw [hrw2] at hstep
    exact hstep ih

omit [NeZero (Module.finrank ℝ E)] in
theorem solutionFieldMass_summable_all (hT : 0 ≤ T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) {b : ℝ}
    (hcouple : ∀ d : ℝ,
      Summable (solutionFieldMass (I := I) (M := M) hT f (d + 1)) →
        Summable (forcingMass (I := I) (M := M) f d))
    (hbase : Summable (solutionFieldMass (I := I) (M := M) hT f b)) :
    ∀ σ : ℝ, Summable (solutionFieldMass (I := I) (M := M) hT f σ) := by
  intro σ
  obtain ⟨n, hn⟩ := exists_nat_ge (σ - b)
  have hσ_le : σ ≤ b + n := by linarith
  have hgain := solutionFieldMass_summable_bootstrap (I := I) (M := M) hT f
    hcouple hbase n
  refine Summable.of_nonneg_of_le
    (fun i => solutionFieldMass_nonneg (I := I) (M := M) hT f σ i)
    (fun i => ?_) hgain
  have hbase_ge : (1 : ℝ) ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i :=
    Tensor.SobolevScale.one_le_one_add_lambda (I := I) (M := M) i
  have hwle : Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ ≤
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (b + n) :=
    Real.rpow_le_rpow_of_exponent_le hbase_ge hσ_le
  simpa only [solutionFieldMass] using
    mul_le_mul_of_nonneg_right hwle (sq_nonneg _)

def solutionFieldAtOrder (hT : 0 ≤ T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) (σ : ℝ)
    :
    timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ) T :=
  timeL2OfModes (I := I) (M := M) (σ := σ)
    (fun i => solutionModeCoeff (I := I) (M := M) (a := a) hT f i)

omit [NeZero (Module.finrank ℝ E)] in
theorem solutionFieldAtOrder_timeModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) (σ : ℝ)
    (hσ : Summable (solutionFieldMass (I := I) (M := M) hT f σ))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (solutionFieldAtOrder (I := I) (M := M) hT f σ) i =
      solutionModeCoeff (I := I) (M := M) (a := a) hT f i :=
  timeL2OfModes_timeModeCoeff (I := I) (M := M) (σ := σ)
    (fun i => solutionModeCoeff (I := I) (M := M) (a := a) hT f i) hσ i

omit [NeZero (Module.finrank ℝ E)] in
theorem solutionField_into_all_tensorHs_interior (hT : 0 ≤ T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) {b : ℝ}
    (hcouple : ∀ d : ℝ,
      Summable (solutionFieldMass (I := I) (M := M) hT f (d + 1)) →
        Summable (forcingMass (I := I) (M := M) f d))
    (hbase : Summable (solutionFieldMass (I := I) (M := M) hT f b)) :
    ∀ σ : ℝ,
      ∃ v : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s σ) T,
        ∀ i, timeModeCoeff (I := I) (M := M) v i =
          solutionModeCoeff (I := I) (M := M) (a := a) hT f i :=
  fun σ =>
    let hσ := solutionFieldMass_summable_all (I := I) (M := M) hT f hcouple hbase σ
    ⟨solutionFieldAtOrder (I := I) (M := M) hT f σ,
      solutionFieldAtOrder_timeModeCoeff (I := I) (M := M) hT f σ hσ⟩

end Spectral
end Analysis
end DifferentialGeometry

end

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a : ℝ} {T : ℝ}

omit [NeZero (Module.finrank ℝ E)] in
private theorem forcingMass_summable_of_couple (hT : 0 ≤ T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) {b : ℝ}
    (hcouple : ∀ d : ℝ,
      Summable (solutionFieldMass (I := I) (M := M) hT f (d + 1)) →
        Summable (forcingMass (I := I) (M := M) f d))
    (hbase : Summable (solutionFieldMass (I := I) (M := M) hT f b)) (σ : ℝ) :
    Summable (forcingMass (I := I) (M := M) f σ) :=
  hcouple σ
    (solutionFieldMass_summable_all (I := I) (M := M) hT f hcouple hbase (σ + 1))

omit [NeZero (Module.finrank ℝ E)] in
theorem spectralMass_sup_le_of_timeL2_allHs (hT : 0 < T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) {b : ℝ}
    (hcouple : ∀ d : ℝ,
      Summable (solutionFieldMass (I := I) (M := M) hT.le f (d + 1)) →
        Summable (forcingMass (I := I) (M := M) f d))
    (hbase : Summable (solutionFieldMass (I := I) (M := M) hT.le f b)) :
    ∀ σ : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun i => Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
          (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2) ∧
        ∑' i, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
            (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
              (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2 ≤ C := by
  intro σ
  have hforce : Summable (forcingMass (I := I) (M := M) f σ) :=
    forcingMass_summable_of_couple (I := I) (M := M) hT.le f hcouple hbase σ
  have hforce_int : Summable (fun i => Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
      ∫ s in (0 : ℝ)..T,
        (timeModeCoeff (I := I) (M := M) f i s) ^ 2) := by
    convert hforce using 1
    funext i
    rw [forcingMass]
    congr 1
    rw [TimeSobolev.norm_sq_eq_integral]
    rw [intervalIntegral.integral_of_le hT.le,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc (fun x _ => by
      rw [Real.norm_eq_abs, sq_abs])
  have hfmem : ∀ i, MemLp
      (fun s => (timeModeCoeff (I := I) (M := M) f i s))
      2 (volume.restrict (Set.Icc (0 : ℝ) T)) := by
    intro i
    simpa [TimeSobolev.timeMeasure] using
      (Lp.memLp (timeModeCoeff (I := I) (M := M) f i))
  exact ⟨T * (∑' i, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
      ∫ s in (0 : ℝ)..T,
        (timeModeCoeff (I := I) (M := M) f i s) ^ 2),
    tsum_weighted_perModeConvolution_sq_le
      (fun i => TensorEigenIdx.lambda (I := I) (M := M) i)
      (fun i => tensor_lambda_nonneg (I := I) (M := M) i)
      (fun i => Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ)
      (fun i => Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i σ)
      hT.le (fun i s => timeModeCoeff (I := I) (M := M) f i s)
      hfmem hforce_int⟩


end Spectral
end Analysis
end DifferentialGeometry

end
