module

public import Mathlib.Topology.UniformSpace.UniformApproximation
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ChartConvergence

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence


open DifferentialGeometry.Geometry.Coordinates
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators
open DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance tensorNormChartC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem tensor_norm_tendsto_zero_of_chart_components {r : ℕ}
    (g : ℕ → SmoothRiemannianMetric I M)
    (A : ℕ → TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) r)
    (p : M) (x : ℕ → M) (hx : ∀ n, x n ∈ (chartAt H p).source)
    (Q : CoordinateIdx (𝕜 := ℝ) E → CoordinateIdx (𝕜 := ℝ) E → ℝ)
    (hinv : ∀ i j, Tendsto (fun n => chartInvGramMatrix (I := I) (g n) p (x n) i j)
      atTop (𝓝 (Q i j)))
    (hA : ∀ slots : Fin r → CoordinateIdx (𝕜 := ℝ) E,
      Tendsto (fun n => A n (x n) (fun j => Coordinates.Frame.chartBasisVecFiber (I := I) p (slots j) (x n)))
        atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (normSq0S (I := I) (g n) (x n) r (A n (x n))))
      atTop (𝓝 0) := by
  classical
  have heq (n : ℕ) : normSq0S (I := I) (g n) (x n) r (A n (x n)) =
      ∑ s : Fin r → CoordinateIdx (𝕜 := ℝ) E, ∑ t : Fin r → CoordinateIdx (𝕜 := ℝ) E,
        (∏ j : Fin r, chartInvGramMatrix (I := I) (g n) p (x n) (s j) (t j)) *
          A n (x n) (fun j => Coordinates.Frame.chartBasisVecFiber (I := I) p (s j) (x n)) *
          A n (x n) (fun j => Coordinates.Frame.chartBasisVecFiber (I := I) p (t j) (x n)) := by
    have hb : x n ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      exact hx n
    rw [normSq0S_eq_coord (I := I) (g n) (x n) r
      (Coordinates.Frame.chartBasisFamily (I := I) p hb) _ (chartInvGram_inverse (g n) p hb)]
    simp only [coordInner0S, tensor0SComponent, Coordinates.Frame.chartBasisFamily_apply]
  have hs := tendsto_finsetSum Finset.univ fun s (_ : s ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun t (_ : t ∈ Finset.univ) =>
      ((tendsto_finsetProd Finset.univ fun j (_ : j ∈ Finset.univ) =>
        hinv (s j) (t j)).mul (hA s)).mul (hA t)
  have hn : Tendsto (fun n => normSq0S (I := I) (g n) (x n) r (A n (x n)))
      atTop (𝓝 0) := by
    simpa only [heq, mul_zero, Finset.sum_const_zero] using hs
  simpa only [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hn

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem tensor_norm_tendsto_zero_of_smooth_chart_convergence {r : ℕ}
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M)
    (A : ℕ → TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) r) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => Coordinates.chartGramOnE (I := I) (g n) p i j) (Coordinates.chartGramOnE (I := I) g₀ p i j))
    (hA : ∀ slots : Fin r → CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n y => A n ((extChartAt I p).symm y)
        (fun j => Coordinates.Frame.chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y)))
      (fun _ => 0))
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (z : ℕ → E) (hzK : ∀ n, z n ∈ K) {z₀ : E} (hz₀ : z₀ ∈ K)
    (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n => Real.sqrt (normSq0S (I := I) (g n) ((extChartAt I p).symm (z n)) r
      (A n ((extChartAt I p).symm (z n))))) atTop (𝓝 0) := by
  have hzn : Tendsto z atTop (𝓝[K] z₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, Filter.Eventually.of_forall hzK⟩
  apply tensor_norm_tendsto_zero_of_chart_components g A p
    (fun n => (extChartAt I p).symm (z n))
    (fun n => by
      have hh := (extChartAt I p).map_target (hWt (hKW (hzK n)))
      rwa [extChartAt_source_eq_chartAt_source] at hh)
    (fun i j => chartInvGramOnE (I := I) g₀ p i j z₀)
  · intro i j
    have hu := tendstoUniformlyOn_of_cPConvergence
      ((Coordinates.mapCInfConvergence_chartInvGram_of_gram g g₀ p hW hWt hgram i j) K hK hKW 0)
    exact hu.tendsto_comp
      (((chartInvGramOnE_contDiffOn (I := I) g₀ p i j).continuousOn.mono
        (hKW.trans hWt)) z₀ hz₀) hzn
  · intro slots
    exact (tendstoUniformlyOn_of_cPConvergence ((hA slots) K hK hKW 0)).tendsto_comp
      continuousWithinAt_const hzn

theorem tensor02_covariant_norm_tendsto_zero_of_smooth_chart_convergence
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M)
    (A : ℕ → TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => Coordinates.chartGramOnE (I := I) (g n) p i j) (Coordinates.chartGramOnE (I := I) g₀ p i j))
    (hA : ∀ slots : Fin 2 → CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n y => A n ((extChartAt I p).symm y)
        (fun j => Coordinates.Frame.chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y)))
      (fun _ => 0))
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (z : ℕ → E) (hzK : ∀ n, z n ∈ K) {z₀ : E} (hz₀ : z₀ ∈ K)
    (hz : Tendsto z atTop (𝓝 z₀)) (a : ℕ) :
    Tendsto (fun n => Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a (A n) (g n) (g n)
      ((extChartAt I p).symm (z n))) atTop (𝓝 0) := by
  have h := Convergence.CovariantDerivative.Norm.tensor02_covariant_norm_tendsto_of_smooth_chart_convergence
    g g₀ A 0 p hW hWt hgram hA hK hKW z hzK hz₀ hz a
  have hzero : Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a
      (0 : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2) g₀ g₀
      ((extChartAt I p).symm z₀) = 0 := by
    rw [Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith, Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
      Convergence.CovariantDerivative.covDerivOfField_zero_tensor]
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply, normSq0S, inner0S,
      MetricFiberData.inner, map_zero, Real.sqrt_zero]
  rw [hzero] at h
  exact h

end DifferentialGeometry.Geometry.Metric.Convergence
