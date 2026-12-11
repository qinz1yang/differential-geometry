module

public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciQuadraticForm
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Curvature.DifferenceFields
public import DifferentialGeometry.Geometry.Curvature.RicciAction
public import DifferentialGeometry.Geometry.Metric.Family.MetricDifference
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.LowerTriNorm
public import DifferentialGeometry.Geometry.Curvature.Metric.Relowering

public section

noncomputable section

open _root_.Bundle _root_.Filter _root_.Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Coordinates.Frame
open _root_.DifferentialGeometry.Geometry.Curvature
open _root_.DifferentialGeometry.Geometry.Connection
open _root_.DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold _root_.Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem continuous_tensor_eval_time
    {s : ℕ} {K : Set ℝ}
    (A : (t : ℝ) → (x : M) → TensorField.Tensor0SSpace s I x)
    (hA : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet s K A)
    (x : M) (v : Fin s → TangentSpace I x) :
    Continuous (fun t : K => A t x v) := by
  exact hA.eval_continuous continuous_subtype_val (fun t => t.2) continuous_const
    (fun _ => continuous_const)

private theorem continuous_metric_inner_time
    {K : Set ℝ} (g : ℝ → SmoothRiemannianMetric I M)
    (hg : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 2 K (fun t x => MetricCompatibility.Tensor.metricTensorField (g t) x))
    (x : M) (v w : TangentSpace I x) :
    Continuous (fun t : K => (g t).inner x v w) := by
  simpa only [MetricCompatibility.Tensor.metricTensorField_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using
    continuous_tensor_eval_time (fun t x => MetricCompatibility.Tensor.metricTensorField (g t) x) hg x ![v, w]

private theorem continuous_chartInvGram_time
    {K : Set ℝ} (g : ℝ → SmoothRiemannianMetric I M)
    (hg : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 2 K (fun t x => MetricCompatibility.Tensor.metricTensorField (g t) x))
    (x : M) :
    Continuous (fun t : K => chartInvGramMatrix (g t) x x) := by
  let G : K → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g t) x x
  have hG : Continuous G := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_metric_inner_time g hg x
      (chartBasisVecFiber (I := I) x i x) (chartBasisVecFiber (I := I) x j x)
  have hd : ∀ t : K, (G t).det ≠ 0 := by
    intro t
    exact ne_of_gt (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (g t) x
      (mem_baseSet_trivializationAt E (TangentSpace I) x))
  rw [continuous_iff_continuousAt]
  intro t
  have hinv : ContinuousAt Inv.inv (G t) :=
    continuousAt_matrix_inv (G t) (by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hd t))
  have hcont : ContinuousAt (fun t : K => (G t)⁻¹) t := by
    change ContinuousAt (Inv.inv ∘ G) t
    exact hinv.comp hG.continuousAt
  simpa only [chartInvGramMatrix, G] using hcont

private theorem continuous_normSq0S_time
    {s : ℕ} {K : Set ℝ} (g : ℝ → SmoothRiemannianMetric I M)
    (hg : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 2 K (fun t x => MetricCompatibility.Tensor.metricTensorField (g t) x))
    (x : M) (A : ℝ → TensorField.Tensor0SSpace s I x)
    (hA : ∀ v : Fin s → TangentSpace I x, Continuous (fun t : K => A t v)) :
    Continuous (fun t : K => normSq0S (g t) x s (A t)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  apply DifferentialGeometry.Geometry.Metric.Family.tendsto_normSq0S_of_chart_components
    (fun t : K => g t) (g t₀) x (fun t : K => A t) (A t₀)
  · intro i j
    exact (continuous_metric_inner_time g hg x
      (chartBasisVecFiber (I := I) x i x)
      (chartBasisVecFiber (I := I) x j x)).continuousAt
  · intro slots
    exact (hA _).continuousAt

theorem continuous_rmDiffSq
    {K : Set ℝ} (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (hg₁ : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 2 K (fun t x => MetricCompatibility.Tensor.metricTensorField (g₁ t) x))
    (hg₂ : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 2 K (fun t x => MetricCompatibility.Tensor.metricTensorField (g₂ t) x))
    (hR₁ : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 4 K (fun t x => metricRm04At (g₁ t) x))
    (hR₂ : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 4 K (fun t x => metricRm04At (g₂ t) x))
    (x : M) :
    Continuous (fun t : K => rmDiffSq (g₁ t) (g₂ t) x) := by
  classical
  change Continuous (fun t : K =>
    normSq0S (g₁ t) x 4 (rmDiffLowAt (g₁ t) (g₂ t) x))
  refine continuous_normSq0S_time g₁ hg₁ x
    (fun t => rmDiffLowAt (g₁ t) (g₂ t) x) ?_
  intro v
  let hx := mem_baseSet_trivializationAt E (TangentSpace I) x
  let b := chartBasisFamily (I := I) x hx
  have hcross : Continuous (fun t : K =>
      CovariantDerivative.riemannCurvature04At (g₁ t) (metricCov (g₂ t))
        (metricCov_smooth (g₂ t)) x v) := by
    have heq (t : K) := riemannCurvature04At_eq_sum_metricRm04At (g₁ t) (g₂ t) b
      (chartInvGramMatrix (g₂ t) x x) (chartInvGram_inverse (g₂ t) x hx) v
    simp_rw [heq]
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (((continuous_apply j).comp
      ((continuous_apply i).comp (continuous_chartInvGram_time g₂ hg₂ x))).mul
        ((continuous_tensor_eval_time (fun t x => metricRm04At (g₂ t) x) hR₂ x _).mul
          (continuous_metric_inner_time g₁ hg₁ x _ _)))
  exact ((continuous_tensor_eval_time
    (fun t x => metricRm04At (g₁ t) x) hR₁ x v).sub hcross).congr
      (fun t => (rmDiffLowAt_apply (g₁ t) (g₂ t) x v).symm)

theorem tendsto_rmDiffSq_of_metricTensor_continuous
    {K : Set ℝ} (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (hg₁ : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 2 K (fun t x => MetricCompatibility.Tensor.metricTensorField (g₁ t) x))
    (hg₂ : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 2 K (fun t x => MetricCompatibility.Tensor.metricTensorField (g₂ t) x))
    (hR₁ : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 4 K (fun t x => metricRm04At (g₁ t) x))
    (hR₂ : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 4 K (fun t x => metricRm04At (g₂ t) x))
    {a : ℝ} (ha : a ∈ K) (hinit : g₁ a = g₂ a) (x : M) :
    Tendsto (fun t => rmDiffSq (g₁ t) (g₂ t) x) (𝓝[K] a) (𝓝 0) := by
  have hc : ContinuousOn (fun t => rmDiffSq (g₁ t) (g₂ t) x) K :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_rmDiffSq g₁ g₂ hg₁ hg₂ hR₁ hR₂ x)
  have hzero : rmDiffSq (g₁ a) (g₂ a) x = 0 := by
    rw [hinit, rmDiffSq_def, rmDiffLowAt_self]
    exact (normSq0S_eq_zero_iff (g₂ a) x 4 0).2 rfl
  rw [← hzero]
  exact hc a ha

section RicciBound

variable [IsManifold I 1 M] [T2Space M]

theorem metric_ricci_bound_of_curvature_bound
    (g : SmoothRiemannianMetric I M) (K : Real)
    (hRm : ∀ x : M,
      normSq0S (I := I) g x 4 (metricRm04At (I := I) g x) ≤ K) :
    ∃ C : Real, C = (Module.finrank Real E : Real) ^ 2 * Real.sqrt K ∧
      0 ≤ C ∧ ∀ (x : M) (v : TangentSpace I x),
      |metricRicciAt (I := I) g x (vec2 (I := I) v v)| ≤ C * g.inner x v v := by
  classical
  let C : Real := (Module.finrank Real E : Real) ^ 2 * Real.sqrt K
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨C, rfl, hC_nonneg, fun x v => ?_⟩
  have hric := abs_ricciTensor_le_finrank_sq_mul_sqrt_normSq
    (I := I) (M := M) (g := g) (x := x) v v
  have hvv : 0 ≤ g.inner x v v :=
    DifferentialGeometry.metric_inner_self_nonneg g x v
  have hsqrt : Real.sqrt (normSq0S (I := I) g x 4
      (metricRm04At (I := I) g x)) ≤ Real.sqrt K := Real.sqrt_le_sqrt (hRm x)
  calc
    |metricRicciAt (I := I) g x (vec2 (I := I) v v)| ≤
        (Module.finrank Real E : Real) ^ 2 *
          Real.sqrt (normSq0S (I := I) g x 4
            (metricRm04At (I := I) g x)) *
            Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x v v) := hric
    _ = (Module.finrank Real E : Real) ^ 2 *
          Real.sqrt (normSq0S (I := I) g x 4
            (metricRm04At (I := I) g x)) *
            (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x v v)) := by ring
    _ = (Module.finrank Real E : Real) ^ 2 *
          Real.sqrt (normSq0S (I := I) g x 4
            (metricRm04At (I := I) g x)) * g.inner x v v := by
      rw [Real.mul_self_sqrt hvv]
    _ ≤ (Module.finrank Real E : Real) ^ 2 * Real.sqrt K * g.inner x v v := by
      apply mul_le_mul_of_nonneg_right _ hvv
      exact mul_le_mul_of_nonneg_left hsqrt (sq_nonneg _)
    _ = C * g.inner x v v := rfl

variable [BoundarylessManifold I M]

theorem ricci_bound_of_curvature_bound
    (g : SmoothRiemannianMetric I M) (K : Real)
    (hRm : ∀ x : M,
      normSq0S (I := I) g x 4 (metricRm04At (I := I) g x) ≤ K) :
    ∃ C : Real, 0 ≤ C ∧ ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (I := I) g x v v| ≤ C * g.inner x v v := by
  obtain ⟨C, -, hC, hbound⟩ := metric_ricci_bound_of_curvature_bound (I := I) g K hRm
  refine ⟨C, hC, fun x v => ?_⟩
  simpa only [metricRicciAt_apply_eq_ricciTensor (I := I) g x v v] using hbound x v

end RicciBound

section RicciDrift

variable [T2Space M] [I.Boundaryless]

theorem normSq_ricciDrift_le (g : SmoothRiemannianMetric I M) (x : M) :
    normSq0S (I := I) g x 4 (ricciDrift (I := I) g x) ≤
      16 * (Module.finrank Real E : Real) ^ 6 *
        (normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x) *
          normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) := by
  let L :=
    TensorField.lowerTri (I := I) (metricRicciAt (I := I) g x)
      (riemannOp (metricCov (I := I) g) x)
  have hL0 := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.normSq0S_lowerTri_le (I := I) g
    (metricRicciAt (I := I) g x)
    (riemannOp (metricCov (I := I) g) x)
  rw [lowerTri_riemannOp_self_eq_metricRm04At] at hL0
  have hL :
      normSq0S (I := I) g x 4 L ≤
        (Module.finrank Real E : Real) ^ 6 *
          (normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x) *
            normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) := by
    simpa only [L] using hL0
  have hslots := driftSlotsSq_le (I := I) g L
  rw [ricciDrift]
  change normSq0S (I := I) g x 4 (driftSlots (I := I) L) ≤ _
  calc
    normSq0S (I := I) g x 4 (driftSlots (I := I) L) ≤
        16 * normSq0S (I := I) g x 4 L := hslots
    _ ≤ 16 * ((Module.finrank Real E : Real) ^ 6 *
        (normSq0S (I := I) g x 2 (metricRicciAt (I := I) g x) *
          normSq0S (I := I) g x 4 (metricRm04At (I := I) g x))) :=
      mul_le_mul_of_nonneg_left hL (by norm_num)
    _ = _ := by ring

end RicciDrift

end DifferentialGeometry.Geometry

end
