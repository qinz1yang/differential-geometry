module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.HaarBasis

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace DifferentialGeometry
namespace Integral
namespace Measure

open MeasureTheory Set Module
open scoped Manifold ContDiff ENNReal Matrix

section MeasureReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem riemannianMeasure_eq_sum_support
    (g : SmoothRiemannianMetric I M) (ρ : SmoothPartitionOfUnity M I M univ) :
    riemannianMeasure (I := I) g ρ =
      MeasureTheory.Measure.sum (fun α : {α : M | (Function.support (ρ α)).Nonempty} =>
        (chartLocalMeasure (I := I) g α.val).withDensity
          (fun x => ENNReal.ofReal (ρ α.val x))) := by
  rw [riemannianMeasure_def]
  set s : Set M := {α : M | (Function.support (ρ α)).Nonempty} with hs
  have h := Measure.sum_add_sum_compl s
    (fun α : M => (chartLocalMeasure (I := I) g α).withDensity
      (fun x : M => ENNReal.ofReal (ρ α x)))
  rw [← h]
  have hzero : Measure.sum (fun i : ↥sᶜ =>
      (chartLocalMeasure (I := I) g i.val).withDensity
        (fun x : M => ENNReal.ofReal (ρ i.val x))) = 0 := by
    rw [Measure.sum_eq_zero]
    intro i
    have hρ : ∀ x : M, ρ i.val x = 0 := by
      intro x
      by_contra hne
      exact i.2 (Set.nonempty_iff_ne_empty.mpr (fun hempty => by
        have : x ∈ Function.support (ρ i.val) := hne
        rw [hempty] at this
        exact this.elim))
    have hfun : (fun x : M => ENNReal.ofReal (ρ i.val x)) = 0 := by
      funext x; rw [hρ x, ENNReal.ofReal_zero]; rfl
    rw [hfun, withDensity_zero]
  rw [hzero, add_zero]

end MeasureReduction

section EuclideanVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local instance Euclidean.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace E := borel E
local instance instBorelSpaceEuclidean : BorelSpace E := ⟨rfl⟩

open Tensor.Coordinates

omit [FiniteDimensional ℝ E] in
theorem extChartAt_modelWithCornersSelf (x₀ : E) :
    extChartAt 𝓘(ℝ, E) x₀ = PartialEquiv.refl E := by
  ext x <;> simp [chartAt_self_eq]

theorem chartBasisVecFiber_modelWithCornersSelf (x₀ x : E) (i : Fin (Module.finrank ℝ E)) :
    chartBasisVecFiber (I := 𝓘(ℝ, E)) x₀ i x = chartModelBasis E i := by
  rw [chartBasisVecFiber, TangentBundle.symmL_model_space]
  rfl

theorem chartDensity_euclideanMetric (x₀ x : E) :
    chartDensity (I := 𝓘(ℝ, E)) (euclideanMetric (E := E)) x₀ x =
      Real.sqrt (Matrix.det (Matrix.of fun i j => inner ℝ (chartModelBasis E i)
        (chartModelBasis E j))) := by
  have hgram : chartGramMatrix (I := 𝓘(ℝ, E)) (euclideanMetric (E := E)) x₀ x =
      Matrix.of (fun i j => inner ℝ (chartModelBasis E i) (chartModelBasis E j)) := by
    ext i j
    rw [chartGramMatrix_apply, euclideanMetric_inner,
      chartBasisVecFiber_modelWithCornersSelf x₀ x i,
      chartBasisVecFiber_modelWithCornersSelf x₀ x j]
    rfl
  rw [chartDensity, hgram]

theorem addHaar_withDensity_sqrt_det_gramMatrix_eq_volume
    (b : Basis (Fin (Module.finrank ℝ E)) ℝ E) :
    b.addHaar.withDensity (fun _ => ENNReal.ofReal (Real.sqrt
      (Matrix.det (Matrix.of fun i j => inner ℝ (b i) (b j))))) =
      (volume : Measure E) := by
  classical
  have hgram : LinearMap.BilinForm.toMatrix b (innerₗ E) =
      Matrix.of (fun i j => inner ℝ (b i) (b j)) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have horth : LinearMap.BilinForm.toMatrix
      ((stdOrthonormalBasis ℝ E).toBasis) (innerₗ E) = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply]
    exact (stdOrthonormalBasis ℝ E).inner_eq_ite i j
  have h := LinearMap.BilinForm.sqrt_det_smul_addHaar_eq
    (B := innerₗ E) b ((stdOrthonormalBasis ℝ E).toBasis)
  rw [hgram, horth, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one,
    one_smul, (stdOrthonormalBasis ℝ E).addHaar_eq_volume] at h
  rw [← h, withDensity_const]

theorem chartLocalMeasure_euclideanMetric (x₀ : E) :
    chartLocalMeasure (I := 𝓘(ℝ, E)) (M := E) (euclideanMetric (E := E)) x₀ =
      (volume : Measure E) := by
  rw [chartLocalMeasure_def, extChartAt_modelWithCornersSelf x₀]
  simp only [PartialEquiv.refl_symm, PartialEquiv.refl_target, PartialEquiv.refl_coe,
    Measure.restrict_univ, Measure.map_id, id_eq]
  have hdens : (fun y : E => ENNReal.ofReal
      (chartDensity (I := 𝓘(ℝ, E)) (euclideanMetric (E := E)) x₀ y)) =
      (fun _ : E => ENNReal.ofReal (Real.sqrt (Matrix.det (Matrix.of fun i j =>
        inner ℝ (chartModelBasis E i) (chartModelBasis E j))))) := by
    funext y
    rw [chartDensity_euclideanMetric]
  rw [hdens, modelHaar]
  exact addHaar_withDensity_sqrt_det_gramMatrix_eq_volume (chartModelBasis E)

end EuclideanVolume

section ModelSpaceVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local instance Euclidean.instMeasurableSpace_differentialGeometry_2 : MeasurableSpace E := borel E
local instance instBorelSpaceEuclidean2 : BorelSpace E := ⟨rfl⟩

theorem riemannianVolumeMeasure_euclideanMetric
    [T2Space E] [SigmaCompactSpace E] :
    riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := E) (euclideanMetric (E := E)) =
      (volume : Measure E) := by
  classical
  set ρ : SmoothPartitionOfUnity E 𝓘(ℝ, E) E univ := chartAtlasPOU 𝓘(ℝ, E) E with hρ
  set T : Set E := {α : E | (Function.support (ρ α)).Nonempty} with hT
  have hC : Countable T :=
    (countable_nonempty_support_of_pou (I := 𝓘(ℝ, E)) ρ).to_subtype
  rw [riemannianVolumeMeasure_def, riemannianMeasure_eq_sum_support (I := 𝓘(ℝ, E)) _ ρ]
  have hp : (fun α : T => (chartLocalMeasure (I := 𝓘(ℝ, E)) (M := E)
        (euclideanMetric (E := E)) α.val).withDensity
        (fun x => ENNReal.ofReal (ρ α.val x))) =
      (fun α : T => (volume : Measure E).withDensity
        (fun x => ENNReal.ofReal (ρ α.val x))) :=
    funext fun α => by rw [chartLocalMeasure_euclideanMetric]
  rw [hp, ← @withDensity_tsum E _ (volume : Measure E) T hC
    (fun α : T => fun x : E => ENNReal.ofReal (ρ α.val x))
    (fun α => measurable_ofReal_pou_weight (I := 𝓘(ℝ, E)) ρ α.val)]
  have hsum : (∑' α : T, (fun x : E => ENNReal.ofReal (ρ α.val x))) = 1 := by
    funext x
    rw [ENNReal.tsum_apply]
    have hsupp : Function.support (fun α : E => ENNReal.ofReal (ρ α x)) ⊆ T := by
      intro α hα
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hα
      refine Set.nonempty_iff_ne_empty.mpr ?_
      intro hempty
      have hzero : ρ α x = 0 := by
        by_contra hne
        have : x ∈ Function.support (ρ α) := hne
        rw [hempty] at this
        exact this.elim
      linarith
    rw [← Measure.tsum_subtype_eq_of_support_subset hsupp]
    exact tsum_ofReal_pou_eq_one (I := 𝓘(ℝ, E)) ρ x
  rw [hsum, withDensity_one]

end ModelSpaceVolume

end Measure
end Integral
end DifferentialGeometry
