module

public import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
public import DifferentialGeometry.Geometry.Curvature.MetricDifference
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

public section

noncomputable section


namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle _root_.Manifold
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metricRmNorm_le_of_relative_two_jets
    (g h : SmoothRiemannianMetric I M) (x : M) {delta K : ℝ}
    (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1)
    (hsmall : (Module.finrank ℝ E : ℝ) * delta ≤ 1 / 2)
    (hK : normSq0S g x 4 (metricRm04At g x) ≤ K)
    (hjet : ∀ a : ℕ, a ≤ 2 → metricDerivNorm a h g g x ≤ delta) :
    Real.sqrt (normSq0S h x 4 (metricRm04At h x)) ≤
      ((1 - (Module.finrank ℝ E : ℝ) * delta)⁻¹) ^ 2 *
        (Real.sqrt K + (Module.finrank ℝ E : ℝ) ^ 2 * delta * (Real.sqrt K + 864)) := by
  classical
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis g x
  have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal g basis hON
  let A := metricRm04At h x - metricRm04At g x
  let B := delta * (Real.sqrt K + 864)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hunit (i) : g.inner x (basis i) (basis i) = 1 := by simp [hON]
  have hcomponent (slots : Fin 4 → Fin (Module.finrank ℝ (TangentSpace I x))) :
      |TensorField.Coordinates.component0S basis A slots| ≤ B := by
    have hR := riemannOp_normSq_le_of_rmNormSq_le g x hK
      (basis (slots 0)) (basis (slots 1)) (basis (slots 2))
    simp only [hunit, mul_one] at hR
    have hRroot := Real.sqrt_le_sqrt hR
    have hd := metricRm04_difference_le_of_metricDerivNorm_le g h x hd0 hd1 hsmall
      hjet (basis (slots 0)) (basis (slots 1)) (basis (slots 2)) (basis (slots 3))
    simp only [hunit, Real.sqrt_one, one_mul, mul_one] at hd
    have heval : TensorField.Coordinates.component0S basis A slots =
        metricRm04StandardAt h x (basis (slots 0)) (basis (slots 1))
          (basis (slots 2)) (basis (slots 3)) -
        metricRm04StandardAt g x (basis (slots 0)) (basis (slots 1))
          (basis (slots 2)) (basis (slots 3)) := by
      change A (fun i => basis (slots i)) = _
      have hs : (fun i : Fin 4 => basis (slots i)) =
          vec4 (basis (slots 0)) (basis (slots 1)) (basis (slots 2)) (basis (slots 3)) := by
        funext i
        fin_cases i <;> rfl
      rw [hs]
      rfl
    rw [heval]
    exact hd.trans (mul_le_mul_of_nonneg_left (add_le_add_left hRroot 864) hd0)
  have hdiff := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_le_card_of_component_bound g x 4 basis hinv A B hB hcomponent
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  have hcard : (Fintype.card (Fin 4 → Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      n ^ 4 := by simp [n, hdim]
  rw [hcard] at hdiff
  have hdiffroot : Real.sqrt (normSq0S g x 4 A) ≤ n ^ 2 * B := by
    have hs : n ^ 4 * B ^ 2 = (n ^ 2 * B) ^ 2 := by ring
    rw [hs] at hdiff
    exact (Real.sqrt_le_sqrt hdiff).trans_eq (Real.sqrt_sq (by positivity))
  have hsum := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.sqrt_normSq0S_add_le g x 4 A (metricRm04At g x)
  have hadd : A + metricRm04At g x = metricRm04At h x := sub_add_cancel _ _
  rw [hadd] at hsum
  have hfixed : Real.sqrt (normSq0S g x 4 (metricRm04At h x)) ≤
      Real.sqrt K + n ^ 2 * B := by
    have ht := hsum.trans (add_le_add hdiffroot (Real.sqrt_le_sqrt hK))
    linarith
  have hquad (v : TangentSpace I x) :
      |h.inner x v v - g.inner x v v| ≤ (n * delta) * g.inner x v v := by
    have ht := metricQuadFormDiff_le_metricDerivNorm h g g x v
    have hc := mul_le_mul_of_nonneg_left (hjet 0 (by norm_num)) hn
    exact ht.trans (mul_le_mul_of_nonneg_right hc
      (DifferentialGeometry.metric_inner_self_nonneg g x v))
  have heq := metricUniformEquivalentOn_of_quadFormDiff (I := I)
    (K := {x}) (g := g) (h := h) (mul_nonneg hn hd0)
    (by change n * delta < 1; linarith)
    (fun y hy v => by rcases Set.mem_singleton_iff.mp hy with rfl; exact hquad v)
  have hnrm := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.sqrt_normSq0S_le_of_metric_equiv g h x 4 heq.1
    (heq.2 x (Set.mem_singleton x)) (metricRm04At h x)
  have hsquare : Real.sqrt (((1 - n * delta)⁻¹) ^ 4) =
      ((1 - n * delta)⁻¹) ^ 2 := by
    have hp : ((1 - n * delta)⁻¹) ^ 4 = (((1 - n * delta)⁻¹) ^ 2) ^ 2 := by ring
    rw [hp, Real.sqrt_sq (sq_nonneg _)]
  calc
    _ ≤ ((1 - n * delta)⁻¹) ^ 2 *
        Real.sqrt (normSq0S g x 4 (metricRm04At h x)) := by
      simpa only [hsquare] using hnrm
    _ ≤ ((1 - n * delta)⁻¹) ^ 2 * (Real.sqrt K + n ^ 2 * B) :=
      mul_le_mul_of_nonneg_left hfixed (sq_nonneg _)
    _ = _ := by dsimp only [B, n]; ring

end DifferentialGeometry.Geometry.Curvature

end
