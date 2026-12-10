module

public import DifferentialGeometry.Geometry.Metric.InverseTimeDerivative
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv

public section

noncomputable section

open Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem hasDerivWithinAt_normSq0S_of_metric_derivative {s : ℕ} {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ → TensorField.Tensor0SSpace s I x)
    (Tdot : TensorField.Tensor0SSpace s I x) (Q : TangentSpace I x → TangentSpace I x → ℝ)
    (J : Set ℝ) (t : ℝ) (b : Module.Basis ι ℝ (TangentSpace I x)) (B : ι → ι → ℝ)
    (hB : MetricInverseInBasis (g t) x b B)
    (hg : ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun r => (g r).inner x v w) (-2 * Q v w) J t)
    (hT : ∀ v : Fin s → TangentSpace I x,
      HasDerivWithinAt (fun r => T r v) (Tdot v) J t) :
    HasDerivWithinAt (fun r => TensorInner.FiberMetric.normSq0S (g r) x s (T r))
      (2 * TensorInner.FiberMetric.inner0S (g t) x s Tdot (T t) +
        TensorInner.FiberMetric.metricVariationContract B (fun p q => Q (b p) (b q))
          (fun m => TensorField.Coordinates.component0S b (T t) m) (fun m => TensorField.Coordinates.component0S b (T t) m)) J t := by
  classical
  let gInv : ℝ → ι → ι → ℝ := fun r => InverseMetric.basisInvMetric (g r) x b
  let ric : ι → ι → ℝ := fun p q => Q (b p) (b q)
  let gInvDt : ι → ι → ℝ := fun i j =>
    -(∑ a : ι, ∑ c : ι, gInv t i a * (-2 * ric a c) * gInv t c j)
  have hinvAll (r : ℝ) : MetricInverseInBasis (g r) x b (gInv r) :=
    basisInvMetric_isInverse (g r) x b
  have hB_eq : B = gInv t :=
    MetricInverseInBasis.unique (g t) x b B (gInv t) hB (hinvAll t)
  have hgInv (i j : ι) : HasDerivWithinAt (fun r => gInv r i j) (gInvDt i j) J t := by
    have h := basisInvMetric_hasDerivWithinAt (I := I) g x b
      (fun p q => -2 * ric p q) J t (fun p q => by simpa [ric] using hg (b p) (b q)) i j
    simpa only [gInv, gInvDt] using h
  have hflow (i j : ι) :
      gInvDt i j = 2 * (∑ p : ι, ∑ q : ι, gInv t i p * gInv t j q * ric p q) := by
    have hterm : (∑ a : ι, ∑ c : ι, gInv t i a * (-2 * ric a c) * gInv t c j) =
        ∑ a : ι, ∑ c : ι, (-2 : ℝ) * (gInv t i a * gInv t j c * ric a c) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [gInv]
      rw [basisInvMetric_symm (g t) x b c j]
      ring
    have hfactor : (∑ a : ι, ∑ c : ι, (-2 : ℝ) * (gInv t i a * gInv t j c * ric a c)) =
        (-2 : ℝ) * (∑ a : ι, ∑ c : ι, gInv t i a * gInv t j c * ric a c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    simp only [gInvDt]
    rw [hterm, hfactor]
    ring
  have hmain := TensorInner.FiberMetric.hasDerivWithinAt_normSq0S_of_metric_variation (I := I) (u := J) (t := t) (s := s)
    g gInv gInvDt ric T (fun m => Tdot (fun i => b (m i))) Tdot b hinvAll hgInv
    (fun m => hT (fun i => b (m i))) (fun _ => rfl) hflow
  rw [← hB_eq] at hmain
  simpa only [ric, TensorField.Coordinates.component0S, TensorInner.FiberMetric.tensor0SComponent, add_comm] using hmain

end DifferentialGeometry.Geometry.Metric
