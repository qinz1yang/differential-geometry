module

public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Topology.Manifold.FineChartCover
public import DifferentialGeometry.Geometry.Metric.Convergence.UniformChartBounds

public section

open DifferentialGeometry.RicciFlow

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence

open scoped ContDiff Manifold _root_.Topology BigOperators
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [I.Boundaryless]
      [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem bufferGram3_bnd
    {ι : Type*}
    (gRef : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (α : M) {K : Set M} (hK : IsCompact K)
    (hKsrc : K ⊆ (extChartAt I α).source)
    (B : ℝ)
    (hbdd : ∀ k : ι, ∀ q : ℕ, q ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ q (gSeq k) gRef B) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∃ C : ℝ, 0 ≤ C ∧
        Metric.cthickening r₀ ((extChartAt I α) '' K) ⊆
            (extChartAt I α).target ∧
          IsCompact (DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀) ∧
          DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀ ⊆ (chartAt H α).source ∧
          ∀ q : ℕ, q ≤ 3 → ∀ k : ι,
            ∀ y ∈ DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀,
              ∀ i j : Fin (Module.finrank ℝ E),
                ‖iteratedFDeriv ℝ q
                  (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE
                    (I := I) (gSeq k) α i j) (extChartAt I α y)‖ ≤ C := by
  classical
  obtain ⟨r₀, hr₀, hcollar, hbufferCpt, hbufferSource⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_chartBuffer_of_continuousOn (extChartAt I α)
      (continuousOn_extChartAt α) (continuousOn_extChartAt_symm α)
      (isOpen_extChartAt_target α) hK hKsrc
  have hbufferChart :
      DifferentialGeometry.Topology.Manifold.chartBuffer (extChartAt I α) K r₀ ⊆ (chartAt H α).source := by
    intro y hy
    have hy' : y ∈ (extChartAt I α).source := hbufferSource hy
    simpa only [extChartAt_source] using hy'
  choose Cq hCq hbound using fun q : Fin 4 =>
    exists_uniform_iteratedFDeriv_chartGram_le (I := I) gRef gSeq α hbufferCpt
      hbufferSource q.val B
      (fun k m hm y _hy => hbdd k m (by omega) y (Set.mem_univ y))
  let C : ℝ := ∑ q : Fin 4, Cq q
  have hC : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg fun q _ => hCq q
  refine ⟨r₀, hr₀, C, hC, hcollar, hbufferCpt, hbufferChart, ?_⟩
  intro q hq k y hy i j
  let q' : Fin 4 := ⟨q, by omega⟩
  exact (hbound q' k y hy i j).trans
    (Finset.single_le_sum (fun m _ => hCq m) (Finset.mem_univ q'))

omit [NeZero (Module.finrank ℝ E)] in
theorem fineGram_of_orders
    {ι : Type*}
    (gRef : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (α : M) {K : Set M} (S : Finset K) (ε : ℝ)
    (houter : ∀ z : S,
      Metric.closedBall ((extChartAt I α) (z.1 : K)) (2 * ε) ⊆
        (extChartAt I α).target)
    (r : ℕ) (B : ℝ)
    (hbdd : ∀ k : ι, ∀ q : ℕ, q ≤ r →
      MetricCovDerivOrderBoundOn (I := I) Set.univ q (gSeq k) gRef B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : S, ∀ k : ι,
        ∀ y ∈ DifferentialGeometry.Topology.Manifold.chartClosedBall (extChartAt I α)
          ((extChartAt I α) (z.1 : K)) (2 * ε),
          ∀ i j : Fin (Module.finrank ℝ E),
            ‖iteratedFDeriv ℝ r
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE
                (I := I) (gSeq k) α i j) (extChartAt I α y)‖ ≤ C := by
  classical
  have hper : ∀ z : S, ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ι,
        ∀ y ∈ DifferentialGeometry.Topology.Manifold.chartClosedBall (extChartAt I α)
          ((extChartAt I α) (z.1 : K)) (2 * ε),
          ∀ i j : Fin (Module.finrank ℝ E),
            ‖iteratedFDeriv ℝ r
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE
                (I := I) (gSeq k) α i j) (extChartAt I α y)‖ ≤ C := by
    intro z
    let Kc : Set M := DifferentialGeometry.Topology.Manifold.chartClosedBall (extChartAt I α)
      ((extChartAt I α) (z.1 : K)) (2 * ε)
    have hKc : IsCompact Kc :=
      (isCompact_closedBall ((extChartAt I α) (z.1 : K)) (2 * ε)).image_of_continuousOn
        ((continuousOn_extChartAt_symm α).mono (houter z))
    have hKsrc : Kc ⊆ (extChartAt I α).source :=
      DifferentialGeometry.Topology.Manifold.chartClosedBall_source (extChartAt I α)
        ((extChartAt I α) (z.1 : K)) (2 * ε) (houter z)
    exact exists_uniform_iteratedFDeriv_chartGram_le (I := I) gRef gSeq α hKc hKsrc r B
      (fun k q hq y _hy => hbdd k q hq y (Set.mem_univ y))
  choose Cz hCz hbound using hper
  let C : ℝ := ∑ z : S, Cz z
  have hC : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg fun z _ => hCz z
  refine ⟨C, hC, ?_⟩
  intro z k y hy i j
  exact (hbound z k y hy i j).trans
    (Finset.single_le_sum (fun w _ => hCz w) (Finset.mem_univ z))

omit [NeZero (Module.finrank ℝ E)] in
theorem fineGram3_bnd
    {ι : Type*}
    (gRef : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (α : M) {K : Set M} (S : Finset K) (ε : ℝ)
    (houter : ∀ z : S,
      Metric.closedBall ((extChartAt I α) (z.1 : K)) (2 * ε) ⊆
        (extChartAt I α).target)
    (B : ℝ)
    (hbdd : ∀ k : ι, ∀ q : ℕ, q ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ q (gSeq k) gRef B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ q : ℕ, q ≤ 3 → ∀ z : S, ∀ k : ι,
        ∀ y ∈ DifferentialGeometry.Topology.Manifold.chartClosedBall (extChartAt I α)
          ((extChartAt I α) (z.1 : K)) (2 * ε),
          ∀ i j : Fin (Module.finrank ℝ E),
            ‖iteratedFDeriv ℝ q
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE
                (I := I) (gSeq k) α i j) (extChartAt I α y)‖ ≤ C := by
  classical
  choose Cq hCq hbound using fun q : Fin 4 =>
    fineGram_of_orders (I := I) gRef gSeq α S ε houter q.val B
      (fun k m hm => hbdd k m (by omega))
  let C : ℝ := ∑ q : Fin 4, Cq q
  have hC : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg fun q _ => hCq q
  refine ⟨C, hC, ?_⟩
  intro q hq z k y hy i j
  let q' : Fin 4 := ⟨q, by omega⟩
  exact (hbound q' z k y hy i j).trans
    (Finset.single_le_sum (fun m _ => hCq m) (Finset.mem_univ q'))

end DifferentialGeometry.Geometry.Metric.Convergence

namespace DifferentialGeometry.Geometry.Metric.Convergence

open Set _root_.Bundle Manifold
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem chartGramBound_contOn
    (gRef : SmoothRiemannianMetric I M) (x₀ : M)
    (i j : Fin (Module.finrank Real E)) :
    ContinuousOn (fun x : M =>
      Real.sqrt (gRef.inner x (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i x))
        * Real.sqrt (gRef.inner x (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j x)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j x)))
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  have hii : ContinuousOn (fun x : M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) gRef x₀ x i i)
      (trivializationAt E (TangentSpace I) x₀).baseSet :=
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_entry_contMDiffOn (I := I) gRef x₀ i i).continuousOn
  have hjj : ContinuousOn (fun x : M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) gRef x₀ x j j)
      (trivializationAt E (TangentSpace I) x₀).baseSet :=
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_entry_contMDiffOn (I := I) gRef x₀ j j).continuousOn
  exact (Real.continuous_sqrt.comp_continuousOn hii).mul
    (Real.continuous_sqrt.comp_continuousOn hjj)

omit [SigmaCompactSpace M] in
theorem chartGram_sub_le
    (gRef u u' : SmoothRiemannianMetric I M) (x₀ x : M)
    (i j : Fin (Module.finrank Real E)) :
    |DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) u x₀ x i j - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) u' x₀ x i j|
      ≤ metricDerivNorm (I := I) 0 u u' gRef x
        * (Real.sqrt (gRef.inner x (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i x)
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i x))
          * Real.sqrt (gRef.inner x (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j x)
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j x))) := by
  classical
  have hentry : DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) u x₀ x i j - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) u' x₀ x i j
      = (metricDiffCovDerivAt (I := I) 0 u u' gRef x)
          ![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i x, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j x] := by
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
    have hu := Connection.MetricCompatibility.Tensor.metricTensorField_apply (I := I) u x
      (fun a => (![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i x,
        DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j x] : Fin 2 → TangentSpace I x) a)
    have hu' := Connection.MetricCompatibility.Tensor.metricTensorField_apply (I := I) u' x
      (fun a => (![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i x,
        DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j x] : Fin 2 → TangentSpace I x) a)
    simp only [metricDiffCovDerivAt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu hu'
    change u.inner x _ _ - u'.inner x _ _
      = (Convergence.CovariantDerivative.metricCovDeriv (I := I) u gRef 0 x) _ - (Convergence.CovariantDerivative.metricCovDeriv (I := I) u' gRef 0 x) _
    rw [show (Convergence.CovariantDerivative.metricCovDeriv (I := I) u gRef 0 x)
          = Connection.MetricCompatibility.Tensor.metricTensorField (I := I) u x from rfl,
      show (Convergence.CovariantDerivative.metricCovDeriv (I := I) u' gRef 0 x)
          = Connection.MetricCompatibility.Tensor.metricTensorField (I := I) u' x from rfl,
      hu, hu']
  rw [hentry]
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) gRef x
  have h := abs_apply_le_sqrt_normSq0S (I := I) (g := gRef) (x := x) (s := 2)
    basis hON (metricDiffCovDerivAt (I := I) 0 u u' gRef x)
    ![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i x, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j x]
  refine h.trans (le_of_eq ?_)
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

end DifferentialGeometry.Geometry.Metric.Convergence
