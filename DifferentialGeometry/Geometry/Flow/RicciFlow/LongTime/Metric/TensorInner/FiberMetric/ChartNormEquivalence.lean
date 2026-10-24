import DifferentialGeometry.Geometry.Connection.TensorNabla.FixedChart.JetNormEquivalence
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.ChartNormEquivalence

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.TensorLieDeriv Bundle Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem compact_homogeneous_norm_bounds_O43
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Set X} (hK : IsCompact K) (f : X × V → ℝ)
    (hf : ContinuousOn f (K ×ˢ univ))
    (hhom : ∀ y ∈ K, ∀ (t : ℝ) (v : V), f (y, t • v) = |t| * f (y, v))
    (hpos : ∀ z ∈ K ×ˢ sphere (0 : V) 1, 0 < f z) :
    ∃ m C : ℝ, 0 < m ∧ 0 ≤ C ∧ ∀ y ∈ K, ∀ v : V,
      m * ‖v‖ ≤ f (y, v) ∧ f (y, v) ≤ C * ‖v‖ := by
  have hS : IsCompact (K ×ˢ sphere (0 : V) 1) := hK.prod (isCompact_sphere 0 1)
  have hSsub : K ×ˢ sphere (0 : V) 1 ⊆ K ×ˢ univ := prod_mono (Subset.refl _) (subset_univ _)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hf.mono hSsub)
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ K ×ˢ sphere (0 : V) 1, m ≤ f z := by
    rcases (K ×ˢ sphere (0 : V) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by simp [h] at hz⟩
    · obtain ⟨z0, hz0, hmin⟩ := hS.exists_isMinOn h (hf.mono hSsub)
      exact ⟨f z0, hpos z0 hz0, fun z hz => hmin hz⟩
  refine ⟨m, max C 0, hm0, le_max_right _ _, fun y hy v => ?_⟩
  by_cases hv : v = 0
  · have hf0 : f (y, 0) = 0 := by
      simpa only [zero_smul, abs_zero, zero_mul] using hhom y hy 0 (0 : V)
    simp only [hv, norm_zero, mul_zero, hf0, le_refl, and_self]
  · let r : ℝ := ‖v‖
    have hr0 : 0 < r := norm_pos_iff.2 hv
    let u : V := r⁻¹ • v
    have humem : (y, u) ∈ K ×ˢ sphere (0 : V) 1 := by
      refine ⟨hy, ?_⟩
      rw [mem_sphere_zero_iff_norm]
      change ‖r⁻¹ • v‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne']
    have hvu : v = r • u := by
      change v = r • (r⁻¹ • v)
      rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    have hfv : f (y, v) = r * f (y, u) := by
      calc f (y, v) = f (y, r • u) := congrArg (fun w => f (y, w)) hvu
        _ = r * f (y, u) := by rw [hhom y hy, abs_of_pos hr0]
    have hCu : f (y, u) ≤ C := by
      have h := hC (y, u) humem
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h
    change m * r ≤ f (y, v) ∧ f (y, v) ≤ max C 0 * r
    rw [hfv]
    constructor
    · rw [mul_comm m r]
      exact mul_le_mul_of_nonneg_left (hm _ humem) hr0.le
    · rw [mul_comm (max C 0) r]
      exact mul_le_mul_of_nonneg_left (hCu.trans (le_max_left _ _)) hr0.le

omit [I.Boundaryless] in
private theorem compact_tensor_fiber_norm_bounds_O43
    (g : SmoothRiemannianMetric I M) (s : ℕ) {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (b : X → M)
    (e : Trivialization (Tensor0SModel s ℝ E)
      (π (Tensor0SModel s ℝ E) (fun p : M => Tensor0SSpace s I p))) [e.IsLinear ℝ]
    (hbase : ∀ y ∈ K, b y ∈ e.baseSet) (hb : ContinuousOn b K) :
    ∃ m C : ℝ, 0 < m ∧ 0 ≤ C ∧ ∀ y (hy : y ∈ K), ∀ A : Tensor0SSpace s I (b y),
      m * ‖e.continuousLinearEquivAt ℝ (b y) (hbase y hy) A‖ ≤
          tensor0SFiberNorm g (b y) s A ∧
        tensor0SFiberNorm g (b y) s A ≤
          C * ‖e.continuousLinearEquivAt ℝ (b y) (hbase y hy) A‖ := by
  let f : X × Tensor0SModel s ℝ E → ℝ := fun z =>
    tensor0SFiberNorm g (b z.1) s (e.symm (b z.1) z.2)
  have hmap : ContinuousOn (fun z : X × Tensor0SModel s ℝ E =>
      (TotalSpace.mk' (Tensor0SModel s ℝ E) (b z.1) (e.symm (b z.1) z.2) :
        TotalSpace (Tensor0SModel s ℝ E) (fun p : M => Tensor0SSpace s I p)))
      (K ×ˢ univ) := by
    have h1 : ContinuousOn (fun z : X × Tensor0SModel s ℝ E => (b z.1, z.2))
        (K ×ˢ univ) :=
      (hb.comp continuousOn_fst (fun z (hz : z ∈ K ×ˢ univ) => hz.1)).prodMk continuousOn_snd
    exact e.continuousOn_symm.comp h1 (fun z hz => ⟨hbase z.1 hz.1, mem_univ _⟩)
  have hf_aux :=
    Real.continuous_sqrt.comp_continuousOn
      ((normSq0S_total_cont (I := I) (s := s) g).comp_continuousOn hmap)
  have hf : ContinuousOn f (K ×ˢ univ) := hf_aux
  have hsy : ∀ (p : M) (hp : p ∈ e.baseSet) (v : Tensor0SModel s ℝ E),
      e.symm p v = (e.continuousLinearEquivAt ℝ p hp).symm v := by
    intro p hp v
    rw [e.symm_continuousLinearEquivAt_eq hp, e.symmL_apply hp]
  have hpos : ∀ z ∈ K ×ˢ sphere (0 : Tensor0SModel s ℝ E) 1, 0 < f z := by
    intro z hz
    have hz2 : z.2 ≠ 0 := ne_zero_of_mem_unit_sphere ⟨z.2, hz.2⟩
    have hne : e.symm (b z.1) z.2 ≠ 0 := by
      rw [hsy _ (hbase z.1 hz.1)]
      intro h0
      have h1 := congrArg (e.continuousLinearEquivAt ℝ _ (hbase z.1 hz.1)) h0
      rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
      exact hz2 h1
    have h0 := normSq0S_nonneg g (b z.1) s (e.symm (b z.1) z.2)
    have h1 : normSq0S g (b z.1) s (e.symm (b z.1) z.2) ≠ 0 :=
      fun h => hne ((normSq0S_eq_zero_iff g _ s _).1 h)
    exact Real.sqrt_pos.2 (lt_of_le_of_ne h0 (Ne.symm h1))
  have hhom : ∀ y ∈ K, ∀ (t : ℝ) (v : Tensor0SModel s ℝ E),
      f (y, t • v) = |t| * f (y, v) := by
    intro y hy t v
    simp only [f, hsy _ (hbase y hy), map_smul, fiberNorm_smul]
  obtain ⟨m, C, hm, hC, hbound⟩ := compact_homogeneous_norm_bounds_O43 hK f hf hhom hpos
  refine ⟨m, C, hm, hC, fun y hy A => ?_⟩
  have hA : e.symm (b y) (e.continuousLinearEquivAt ℝ (b y) (hbase y hy) A) = A := by
    rw [hsy _ (hbase y hy)]
    exact ContinuousLinearEquiv.symm_apply_apply _ A
  have h := hbound y hy (e.continuousLinearEquivAt ℝ (b y) (hbase y hy) A)
  dsimp only [f] at h
  rw [hA] at h
  exact h

omit [I.Boundaryless] in
theorem chartFiberNorm_equiv (g : SmoothRiemannianMetric I M) (c : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I c).target) (s : ℕ) :
    ∃ m C : ℝ, 0 < m ∧ 0 ≤ C ∧ ∀ y ∈ K, ∀ A : Tensor0SSpace s I ((extChartAt I c).symm y),
      m * ‖tensor0SModelAt s c ((extChartAt I c).symm y) A‖ ≤
          tensor0SFiberNorm g ((extChartAt I c).symm y) s A ∧
        tensor0SFiberNorm g ((extChartAt I c).symm y) s A ≤
          C * ‖tensor0SModelAt s c ((extChartAt I c).symm y) A‖ := by
  let e := trivializationAt (Tensor0SModel s ℝ E) (fun p : M => Tensor0SSpace s I p) c
  have hbase : ∀ y ∈ (extChartAt I c).target, (extChartAt I c).symm y ∈ e.baseSet := by
    intro y hy
    change (extChartAt I c).symm y ∈
      (trivializationAt E (TangentSpace I : M → Type _) c).baseSet
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I c).map_target hy
  obtain ⟨m, C, hm, hC, h⟩ := compact_tensor_fiber_norm_bounds_O43 g s hK
    (extChartAt I c).symm e (fun y hy => hbase y (hKt hy))
    ((continuousOn_extChartAt_symm c).mono hKt)
  exact ⟨m, C, hm, hC, fun y hy A => h y hy A⟩

omit [I.Boundaryless] in
theorem chartCovNorm (g : SmoothRiemannianMetric I M) (c : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I c).target) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ A : Tensor0SSpace s I ((extChartAt I c).symm y),
      ‖tensor0SModelAt s c ((extChartAt I c).symm y) A‖ ≤
        C * tensor0SFiberNorm g ((extChartAt I c).symm y) s A := by
  obtain ⟨m, C, hm, -, h⟩ := chartFiberNorm_equiv g c hK hKt s
  refine ⟨m⁻¹, inv_nonneg.2 hm.le, fun y hy A => ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
  exact (h y hy A).1

omit [I.Boundaryless] in
theorem chartCovNormRev (g : SmoothRiemannianMetric I M) (c : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I c).target) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ A : Tensor0SSpace s I ((extChartAt I c).symm y),
      tensor0SFiberNorm g ((extChartAt I c).symm y) s A ≤
        C * ‖tensor0SModelAt s c ((extChartAt I c).symm y) A‖ := by
  obtain ⟨m, C, -, hC, h⟩ := chartFiberNorm_equiv g c hK hKt s
  exact ⟨C, hC, fun y hy A => (h y hy A).2⟩

variable [T2Space M]

theorem chartCov (g : SmoothRiemannianMetric I M) (c : M) {W : Set M} (hW : IsOpen W)
    {K : Set E} (hK : IsCompact K)
    (hKW : K ⊆ (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' W) (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : (p : M) → Tensor0SSpace s I p,
      ContMDiffOn I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
        (fun p => (⟨p, T p⟩ : TotalSpace (Tensor0SModel s ℝ E)
          (fun q => Tensor0SSpace s I q))) W →
      ∀ y ∈ K, ∀ k' ≤ k, ‖iteratedFDeriv ℝ k' (tensor0SModelInChart s c T) y‖ ≤
        C * ∑ i ∈ Finset.range (k + 1), tensor0SFiberNorm g ((extChartAt I c).symm y) (s + i)
          (iteratedMetricCovariantDerivative g s T i ((extChartAt I c).symm y)) := by
  obtain ⟨CA, hCA, hA⟩ := chartCovModel g c hW hK hKW s k
  have hKt : K ⊆ (extChartAt I c).target := fun y hy => (hKW hy).1
  choose CN hCN hN using fun i : ℕ => chartCovNorm g c hK hKt (s + i)
  set B := ∑ i ∈ Finset.range (k + 1), CN i with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun i _ => hCN i)
  refine ⟨CA * B, mul_nonneg hCA hB0, fun T hT y hy k' hk' => ?_⟩
  refine (hA T hT y hy k' hk').trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCA
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hfib : 0 ≤ tensor0SFiberNorm g ((extChartAt I c).symm y) (s + i)
      (iteratedMetricCovariantDerivative g s T i ((extChartAt I c).symm y)) := Real.sqrt_nonneg _
  have hCi : CN i ≤ B := Finset.single_le_sum (fun i _ => hCN i) hi
  exact (hN i y hy _).trans (mul_le_mul_of_nonneg_right hCi hfib)

theorem chartCovRev (g : SmoothRiemannianMetric I M) (c : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I c).target) (s j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Set M, IsOpen W → K ⊆ (extChartAt I c).symm ⁻¹' W →
      ∀ T : (p : M) → Tensor0SSpace s I p,
      ContMDiffOn I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
        (fun p => (⟨p, T p⟩ : TotalSpace (Tensor0SModel s ℝ E)
          (fun q => Tensor0SSpace s I q))) W →
      ∀ y ∈ K, tensor0SFiberNorm g ((extChartAt I c).symm y) (s + j)
          (iteratedMetricCovariantDerivative g s T j ((extChartAt I c).symm y)) ≤
        C * ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i (tensor0SModelInChart s c T) y‖ := by
  obtain ⟨CA, hCA, hA⟩ := chartCovModelRevUnif g c hK hKt s j
  obtain ⟨CN, hCN, hN⟩ := chartCovNormRev g c hK hKt (s + j)
  refine ⟨CN * CA, mul_nonneg hCN hCA, fun W hW hKW T hT y hy => ?_⟩
  refine (hN y hy _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA W hW hKW T hT y hy) hCN

end DifferentialGeometry.RicciFlow.LongTime
