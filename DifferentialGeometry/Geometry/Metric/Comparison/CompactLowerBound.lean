module

public import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
public import DifferentialGeometry.Analysis.FiniteDimensional.Coercivity
public import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Compact

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open scoped Manifold ContDiff Topology
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem metric_lower_on
    {K : Set M} (hK : IsCompact K)
    (h gRef : SmoothRiemannianMetric I M) :
    ∃ c : Real, 0 < c ∧
      ∀ (x : M), x ∈ K → ∀ v : TangentSpace I x,
        c * gRef.inner x v v ≤ h.inner x v v := by
  obtain ⟨c, hc, hbound⟩ :=
    tensor02_lower_on_of_positive_definite (I := I) (M := M) hK gRef
      (DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (I := I) h)
      (fun x _ v hv => by
        simpa only [tensorQuadraticForm, DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply] using
          h.pos x v hv)
  refine ⟨c, hc, ?_⟩
  intro x hx v
  simpa only [tensorQuadraticForm, DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply] using hbound x hx v

omit [SigmaCompactSpace M] in
theorem metric_lower_bound_of_compact [CompactSpace M]
    (h gRef : SmoothRiemannianMetric I M) :
    ∃ c : Real, 0 < c ∧
      ∀ (x : M) (v : TangentSpace I x), c * gRef.inner x v v ≤ h.inner x v v := by
  obtain ⟨c, hc, hbound⟩ :=
    metric_lower_on (I := I) (M := M) isCompact_univ h gRef
  exact ⟨c, hc, fun x v => hbound x (Set.mem_univ x) v⟩

namespace Geometry.Metric.Family.MetricFamilySmoothOn

open _root_.Bundle

omit [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_chart_inner_bounds_on_compact
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (hJc : IsCompact J)
    (α : M) {K : Set E} (hK : K ⊆ (extChartAt I α).target)
    (hKc : IsCompact K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p ∈ J ×ˢ K, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ (g p.1).inner ((extChartAt I α).symm p.2)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ ((extChartAt I α).symm p.2) v)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ ((extChartAt I α).symm p.2) v) ∧
      (g p.1).inner ((extChartAt I α).symm p.2)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ ((extChartAt I α).symm p.2) v)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ ((extChartAt I α).symm p.2) v) ≤
          C * ‖v‖ ^ 2 := by
  classical
  let e := trivializationAt E (TangentSpace I) α
  let b : ℝ × E → M := fun p => (extChartAt I α).symm p.2
  let A : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ := fun p =>
    ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
      (fun y : M => TangentSpace I y →L[ℝ] ℝ) α (b p) α (b p) ((g p.1).inner (b p))
  have hb (p : ℝ × E) (hp : p ∈ J ×ˢ K) : b p ∈ e.baseSet := by
    have hs := (extChartAt I α).map_target (hK hp.2)
    rwa [extChartAt_source] at hs
  have hAeval (p : ℝ × E) (hp : p ∈ J ×ˢ K) (v w : E) :
      A p v w = (g p.1).inner (b p) (e.symmL ℝ (b p) v) (e.symmL ℝ (b p) w) := by
    dsimp only [A]
    have hR : b p ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) α).baseSet := mem_univ _
    rw [inCoordinates_apply_eq₂ (𝕜 := ℝ)
      (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
      (x₀ := α) (x := b p) (ϕ := (g p.1).inner (b p)) (v := v) (w := w)
      (hb p hp) (hb p hp) hR]
    rw [(trivializationAt ℝ (Bundle.Trivial M ℝ) α).coe_linearMapAt_of_mem hR]
    simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    rw [← Bundle.Trivialization.symmL_apply (R := ℝ) e (hb p hp) v,
      ← Bundle.Trivialization.symmL_apply (R := ℝ) e (hb p hp) w]
  have hA : ContinuousOn A (J ×ˢ K) := by
    intro p hp
    let em := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) α
    have hbc : ContinuousWithinAt b (J ×ˢ K) p :=
      ((continuousOn_extChartAt_symm (I := I) α).comp continuousOn_snd
        (fun q (hq : q ∈ J ×ˢ K) => hK hq.2)) p hp
    have ht : D.regular ∈ 𝓝 p.1 := D.regular_isOpen.mem_nhds (hJ hp.1)
    have hmc := (hG.metricCLMSmoothAt (x := b p) ht).continuousAt.comp_continuousWithinAt
      (f := fun q : ℝ × E => (q.1, b q)) (continuousWithinAt_fst.prodMk hbc)
    have hsrc : (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) (b p) ((g p.1).inner (b p))) ∈
        em.source := by
      simpa only [em, e, Trivialization.mem_source, hom_trivializationAt_baseSet,
        TangentBundle.trivializationAt_baseSet, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_baseSet, mem_inter_iff, mem_univ, and_true, and_self]
        using hb p hp
    have hc := em.toOpenPartialHomeomorph.continuousAt hsrc
    have hcoord : ContinuousWithinAt (fun q : ℝ × E => em
        (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          (b q) ((g q.1).inner (b q)))) (J ×ˢ K) p :=
      hc.comp_continuousWithinAt (f := fun q : ℝ × E =>
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          (b q) ((g q.1).inner (b q))) hmc
    exact hcoord.snd
  have hpos : ∀ p ∈ J ×ˢ K, ∀ v : E, v ≠ 0 → 0 < A p v v := by
    intro p hp v hv
    rw [hAeval p hp]
    apply (g p.1).pos
    intro hz
    have hleft := e.continuousLinearMapAt_symmL (R := ℝ) (hb p hp) v
    rw [hz, map_zero] at hleft
    exact hv hleft.symm
  obtain ⟨C, hC1, hbound⟩ := hA.exists_uniform_bilin_quadratic_bounds
    (hJc.prod hKc) hpos
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  refine ⟨C⁻¹, C, inv_pos.mpr hCpos, hCpos, ?_⟩
  intro p hp v
  constructor
  · simpa only [hAeval p hp] using (hbound p hp v).1
  · simpa only [hAeval p hp] using (hbound p hp v).2

omit [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_pos_mul_norm_sq_le_chart_inner
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (hJc : IsCompact J)
    (α : M) {K : Set E} (hK : K ⊆ (extChartAt I α).target)
    (hKc : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ J ×ˢ K, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ (g p.1).inner ((extChartAt I α).symm p.2)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ ((extChartAt I α).symm p.2) v)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ ((extChartAt I α).symm p.2) v) := by
  obtain ⟨c, _, hc, _, hbound⟩ := hG.exists_chart_inner_bounds_on_compact hJ hJc α hK hKc
  exact ⟨c, hc, fun p hp v => (hbound p hp v).1⟩

omit [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_chart_norm_comparison_on_compact
    {D : Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    {J : Set ℝ} (hJ : J ⊆ D.regular) (hJc : IsCompact J)
    {ι : Type*} [Finite ι] (α : ι → M) (K : ι → Set E)
    (hK : ∀ i, K i ⊆ (extChartAt I (α i)).target) (hKc : ∀ i, IsCompact (K i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i t, t ∈ J → ∀ x ∈ K i, ∀ v : E,
      Real.sqrt ((g t).inner ((extChartAt I (α i)).symm x)
        ((trivializationAt E (TangentSpace I) (α i)).symmL ℝ ((extChartAt I (α i)).symm x) v)
        ((trivializationAt E (TangentSpace I) (α i)).symmL ℝ ((extChartAt I (α i)).symm x) v)) ≤
          C * ‖v‖ ∧
      ‖v‖ ≤ C * Real.sqrt ((g t).inner ((extChartAt I (α i)).symm x)
        ((trivializationAt E (TangentSpace I) (α i)).symmL ℝ ((extChartAt I (α i)).symm x) v)
        ((trivializationAt E (TangentSpace I) (α i)).symmL ℝ ((extChartAt I (α i)).symm x) v)) := by
  classical
  choose c B hc hB hbound using fun i =>
    hG.exists_chart_inner_bounds_on_compact hJ hJc (α i) (hK i) (hKc i)
  let C₀ : ι → ℝ := fun i => max (Real.sqrt (B i)) (Real.sqrt (c i))⁻¹
  obtain ⟨C, hC, hCbound⟩ := (finite_range C₀).isCompact.isBounded.exists_pos_norm_le
  have hCi (i : ι) : C₀ i ≤ C := (le_abs_self _).trans (hCbound (C₀ i) (mem_range_self i))
  refine ⟨C, hC, fun i t ht x hx v => ?_⟩
  obtain ⟨hlower, hupper⟩ := hbound i (t, x) ⟨ht, hx⟩ v
  have hlow := Real.sqrt_le_sqrt hlower
  have hupp := Real.sqrt_le_sqrt hupper
  rw [Real.sqrt_mul (hc i).le, Real.sqrt_sq_eq_abs, abs_norm] at hlow
  rw [Real.sqrt_mul (hB i).le, Real.sqrt_sq_eq_abs, abs_norm] at hupp
  refine ⟨hupp.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (hCi i))
    (norm_nonneg v)), ?_⟩
  have hlow' := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr (Real.sqrt_nonneg (c i)))
  rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hc i)).ne', one_mul] at hlow'
  exact hlow'.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (hCi i))
    (Real.sqrt_nonneg _))

end Geometry.Metric.Family.MetricFamilySmoothOn

end DifferentialGeometry
