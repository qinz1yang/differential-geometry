module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Regularity.ParabolicInteriorSmoothing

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

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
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
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) {b : ℝ}
    (hcouple : ∀ d : ℝ,
      Summable (solutionFieldMass (I := I) (M := M) hT f (d + 1)) →
        Summable (forcingMass (I := I) (M := M) f d))
    (hbase : Summable (solutionFieldMass (I := I) (M := M) hT f b)) (σ : ℝ) :
    Summable (forcingMass (I := I) (M := M) f σ) :=
  hcouple σ
    (solutionFieldMass_summable_all (I := I) (M := M) hT f hcouple hbase (σ + 1))

omit [NeZero (Module.finrank ℝ E)] in
theorem spectralMass_sup_le_of_timeL2_allHs (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) {b : ℝ}
    (hcouple : ∀ d : ℝ,
      Summable (solutionFieldMass (I := I) (M := M) hT.le f (d + 1)) →
        Summable (forcingMass (I := I) (M := M) f d))
    (hbase : Summable (solutionFieldMass (I := I) (M := M) hT.le f b)) :
    ∀ σ : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
          (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2) ∧
        ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
            (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
              (fun u => (timeModeCoeff (I := I) (M := M) f i) u) t) ^ 2 ≤ C := by
  intro σ
  have hforce : Summable (forcingMass (I := I) (M := M) f σ) :=
    forcingMass_summable_of_couple (I := I) (M := M) hT.le f hcouple hbase σ
  have hforce_int : Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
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
  exact ⟨T * (∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
      ∫ s in (0 : ℝ)..T,
        (timeModeCoeff (I := I) (M := M) f i s) ^ 2),
    tsum_weighted_perModeConvolution_sq_le
      (fun i => TensorEigenIdx.lambda (I := I) (M := M) i)
      (fun i => tensor_lambda_nonneg (I := I) (M := M) i)
      (fun i => tensorSobolevWeight (I := I) (M := M) i σ)
      (fun i => tensorSobolevWeight_nonneg (I := I) (M := M) i σ)
      hT.le (fun i s => timeModeCoeff (I := I) (M := M) f i s)
      hfmem hforce_int⟩


end Spectral
end Analysis
end DifferentialGeometry

end
