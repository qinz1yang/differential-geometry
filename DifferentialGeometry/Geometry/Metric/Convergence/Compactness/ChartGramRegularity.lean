module

public import DifferentialGeometry.Geometry.Metric.Convergence.GramBounds

public section

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff _root_.Topology BigOperators
namespace DifferentialGeometry.Geometry.Metric.Convergence.Compactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M]

omit [SigmaCompactSpace M] in
theorem chartGramLim_contOn
    [LocallyCompactSpace M]
    (gSeq : ℕ → ℝ → SmoothRiemannianMetric I M)
    (gInf : ℝ → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (β ψ : ℝ)
    (hconv : ∀ K : Set M, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      ∀ t ∈ Set.Icc β ψ, ∀ x ∈ K,
        metricDerivNorm (I := I) 0 (gSeq k t) (gInf t) gRef x < ε)
    (x₀ : M) (i j : Fin (Module.finrank Real E))
    (hkcont : ∀ k : ℕ, ContinuousOn
      (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gSeq k p.1) x₀ p.2 i j)
      (Set.Icc β ψ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContinuousOn (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gInf p.1) x₀ p.2 i j)
      (Set.Icc β ψ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  classical
  intro p₀ hp₀
  obtain ⟨hp₀t, hp₀x⟩ := hp₀
  obtain ⟨K, hKc, hKint, hKsub⟩ := exists_compact_subset
    (trivializationAt E (TangentSpace I) x₀).open_baseSet hp₀x
  have hKne : K.Nonempty := ⟨p₀.2, interior_subset hKint⟩
  set c : M → ℝ := fun x =>
    Real.sqrt (gRef.inner x (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ i x))
      * Real.sqrt (gRef.inner x (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ j x)) with hc
  have hcnonneg : ∀ x : M, 0 ≤ c x := fun x =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨z, hzK, hz⟩ := hKc.exists_isMaxOn hKne
    ((chartGramBound_contOn (I := I) gRef x₀ i j).mono hKsub)
  set Cb : ℝ := c z with hCb
  have hCb0 : 0 ≤ Cb := hcnonneg z
  have hzle : ∀ x ∈ K, c x ≤ Cb := fun x hx => isMaxOn_iff.mp hz x hx
  have htu : TendstoUniformlyOn
      (fun (k : ℕ) (p : ℝ × M) => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gSeq k p.1) x₀ p.2 i j)
      (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gInf p.1) x₀ p.2 i j)
      atTop (Set.Icc β ψ ×ˢ K) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨k0, hk0⟩ := hconv K hKc (ε / (Cb + 1)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop k0] with k hk
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have hd : metricDerivNorm (I := I) 0 (gSeq k t) (gInf t) gRef x ≤ ε / (Cb + 1) :=
      (hk0 k hk t ht x hx).le
    have hcs := chartGram_sub_le (I := I) gRef (gSeq k t) (gInf t) x₀ x i j
    calc dist (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gInf t) x₀ x i j)
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gSeq k t) x₀ x i j)
        = |DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gSeq k t) x₀ x i j
            - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gInf t) x₀ x i j| := by
          rw [Real.dist_eq, abs_sub_comm]
      _ ≤ metricDerivNorm (I := I) 0 (gSeq k t) (gInf t) gRef x * c x := hcs
      _ ≤ (ε / (Cb + 1)) * Cb := by
          exact mul_le_mul hd (hzle x hx) (hcnonneg x) (by positivity)
      _ < (ε / (Cb + 1)) * (Cb + 1) := by
          have hpos : 0 < ε / (Cb + 1) := by positivity
          exact mul_lt_mul_of_pos_left (by linarith) hpos
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hcOn : ContinuousOn
      (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gInf p.1) x₀ p.2 i j)
      (Set.Icc β ψ ×ˢ K) :=
    htu.continuousOn (Filter.Eventually.of_forall (fun k =>
      (hkcont k).mono (Set.prod_mono le_rfl hKsub))).frequently
  have hmem : Set.Icc β ψ ×ˢ K
      ∈ 𝓝[Set.Icc β ψ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet] p₀ := by
    have hnhds : (Set.univ ×ˢ interior K : Set (ℝ × M)) ∈ 𝓝 p₀ :=
      prod_mem_nhds Filter.univ_mem (isOpen_interior.mem_nhds hKint)
    refine Filter.mem_of_superset
      (inter_mem_nhdsWithin _ hnhds) ?_
    rintro ⟨t, x⟩ ⟨⟨ht, _⟩, _, hxK⟩
    exact ⟨ht, interior_subset hxK⟩
  exact (hcOn.continuousWithinAt
    ⟨hp₀t, interior_subset hKint⟩).mono_of_mem_nhdsWithin hmem

end DifferentialGeometry.Geometry.Metric.Convergence.Compactness
