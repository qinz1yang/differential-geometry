import DifferentialGeometry.Geometry.Metric.Pullback.PullbackModel
import DifferentialGeometry.Geometry.Exponential.TransferField
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.ChartNormEquivalence
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import DifferentialGeometry.Geometry.Connection.TensorNabla.FixedChart.JetNormEquivalence
import DifferentialGeometry.Analysis.Calculus.HadamardJets

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.TensorLieDeriv
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.Manifold
open Bundle Set Metric Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev localPullMetricErrorSection (g : SmoothRiemannianMetric I M) (F : M → M) :
    (p : M) → Tensor0SSpace 2 I p := fun p =>
  ((continuousMultilinearCurryFin1 ℝ (TangentSpace I p) ℝ).symm.toContinuousLinearMap.comp
    (localPullInner g F p - g.inner p)).uncurryLeft

private def chartErrorModel (P' : E → (E →L[ℝ] E →L[ℝ] ℝ)) :
    E × (E × (E →L[ℝ] E)) → Tensor0SModel 2 ℝ E := fun p =>
  bilinearTensor02 (pullbackForm (P' (p.1 + p.2.1),
    ContinuousLinearMap.id ℝ E + p.2.2) - P' p.1)

private theorem chartErrorModel_contDiff
    {P' : E → (E →L[ℝ] E →L[ℝ] ℝ)} (hP' : ContDiff ℝ ∞ P') :
    ContDiff ℝ ∞ (chartErrorModel P') := by
  unfold chartErrorModel
  refine bilinearTensor02_contDiff.comp (ContDiff.sub ?_ (hP'.comp contDiff_fst))
  refine pullbackForm.contDiff.comp (ContDiff.prodMk ?_ ?_)
  · exact hP'.comp (contDiff_fst.add (contDiff_fst.comp contDiff_snd))
  · exact contDiff_const.add (contDiff_snd.comp contDiff_snd)

private theorem chartErrorModel_zero (P' : E → (E →L[ℝ] E →L[ℝ] ℝ)) (y : E) :
    chartErrorModel P' (y, 0) = 0 := by
  have h : pullbackForm (P' (y + 0), ContinuousLinearMap.id ℝ E + 0) = P' y := by
    ext v w
    simp [pullbackForm_apply]
  change bilinearTensor02 (pullbackForm (P' (y + 0), ContinuousLinearMap.id ℝ E + 0) -
    P' y) = 0
  rw [h, sub_self]
  unfold bilinearTensor02
  rw [ContinuousLinearMap.comp_zero]
  ext m
  simp [ContinuousLinearMap.uncurryLeft_apply]

private theorem exists_cutoff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {P : E → W}
    (hP : ContDiffOn ℝ ∞ P U) :
    ∃ (r : ℝ) (P' : E → W), 0 < r ∧ cthickening r K ⊆ U ∧ ContDiff ℝ ∞ P' ∧
      ∀ y ∈ cthickening r K, P' y = P y := by
  obtain ⟨d, hd, hdU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hr : 0 < d / 3 := by positivity
  have hts : cthickening (d / 3) K ⊆ thickening (2 * (d / 3)) K :=
    cthickening_subset_thickening' (by positivity) (by linarith) K
  obtain ⟨χ, hχ, -, hsupp, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_thickening (δ := 2 * (d / 3)) (E := K)) isClosed_cthickening hts
  have htsupp : tsupport χ ⊆ U := by
    rw [tsupport, hsupp]
    exact (closure_thickening_subset_cthickening _ _).trans
      ((cthickening_mono (by linarith) K).trans hdU)
  refine ⟨d / 3, fun y => χ y • P y, hr, (cthickening_mono (by linarith) K).trans hdU, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact hχ.contDiffAt.smul ((hP.contDiffAt (hU.mem_nhds hy)))
    · have hyχ : y ∉ tsupport χ := fun h => hy (htsupp h)
      have heq : (fun y => χ y • P y) =ᶠ[𝓝 y] (fun _ => (0 : W)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hyχ] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  · intro y hy
    change χ y • P y = P y
    rw [(hχ1 y).1 hy, one_smul]

omit [FiniteDimensional ℝ E] in
private theorem exists_jet_bound {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [ProperSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W] {Θ : E × Z → W}
    (hΘ : ContDiff ℝ ∞ Θ) {K : Set E} (hK : IsCompact K) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ k + 1, ∀ y ∈ K, ∀ z : Z, ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ i Θ (y, z)‖ ≤ M := by
  have hS : IsCompact (K ×ˢ closedBall (0 : Z) 1) := hK.prod (isCompact_closedBall _ _)
  have hb : ∀ i : ℕ, ∃ B : ℝ, ∀ p ∈ K ×ˢ closedBall (0 : Z) 1, ‖iteratedFDeriv ℝ i Θ p‖ ≤ B :=
    fun i => hS.exists_bound_of_continuousOn
      (hΘ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose B hB using hb
  refine ⟨∑ i ∈ Finset.range (k + 2), |B i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun i hi y hy z hz => ?_⟩
  have h1 := hB i (y, z) ⟨hy, by simpa using hz⟩
  refine h1.trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega))

omit [FiniteDimensional ℝ E] in
private theorem norm_iteratedFDeriv_pair_le {u : E → E} {x : E} (hu : ContDiffAt ℝ ∞ u x)
    (hdu : ContDiffAt ℝ ∞ (fderiv ℝ u) x) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y => (u y, fderiv ℝ u y)) x‖ ≤
      ‖iteratedFDeriv ℝ i u x‖ + ‖iteratedFDeriv ℝ (i + 1) u x‖ := by
  refine (norm_iteratedFDeriv_prodMk_le hu hdu i).trans ?_
  rw [norm_iteratedFDeriv_fderiv]

private theorem sum_pair_le (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) {l k : ℕ} (hl : l ≤ k) :
    ∑ i ∈ Finset.range (l + 1), (a i + a (i + 1)) ≤ 2 * ∑ j ∈ Finset.range (k + 2), a j := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ i ∈ Finset.range (l + 1), a i ≤ ∑ j ∈ Finset.range (k + 2), a j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun j _ _ => ha j)
  have h2 : ∑ i ∈ Finset.range (l + 1), a (i + 1) ≤ ∑ j ∈ Finset.range (k + 2), a j := by
    have h3 : ∑ j ∈ Finset.range (l + 2), a j = ∑ i ∈ Finset.range (l + 1), a (i + 1) + a 0 :=
      Finset.sum_range_succ' a (l + 1)
    have h4 : ∑ j ∈ Finset.range (l + 2), a j ≤ ∑ j ∈ Finset.range (k + 2), a j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun j _ _ => ha j)
    linarith [ha 0]
  linarith

private theorem chartErrorModel_eq
    (g : SmoothRiemannianMetric I M) (c : M)
    {F : M → M} {O : Set M} (hO : IsOpen O) (hF : ContMDiffOn I I ∞ F O)
    {y : E} (hy : y ∈ (extChartAt I c).target)
    (hyO : (extChartAt I c).symm y ∈ O)
    (hFy : F ((extChartAt I c).symm y) ∈ (extChartAt I c).source)
    (hu : DifferentiableAt ℝ (chartDisplacement (I := I) c F) y)
    (P' : E → (E →L[ℝ] E →L[ℝ] ℝ))
    (h1 : P' y = pullbackMetricCoefficients g (interiorChart I ∞ c).symm y)
    (h2 : P' (y + chartDisplacement (I := I) c F y) =
      pullbackMetricCoefficients g (interiorChart I ∞ c).symm
        (y + chartDisplacement (I := I) c F y)) :
    tensor0SModelInChart (I := I) 2 c (fun q : M =>
        ((continuousMultilinearCurryFin1 ℝ (TangentSpace I q) ℝ).symm.toContinuousLinearMap.comp
          (localPullInner g F q - g.inner q)).uncurryLeft) y =
      chartErrorModel P' (y, (chartDisplacement (I := I) c F y,
        fderiv ℝ (chartDisplacement (I := I) c F) y)) := by
  have hF' : MDifferentiableAt I I F ((extChartAt I c).symm y) := by
    exact (hF.contMDiffAt (hO.mem_nhds hyO)).mdifferentiableAt (by simp)
  have hy' : y ∈ (interiorChart I ∞ c).target := by
    rw [interiorChart_target, (isOpen_extChartAt_target c).interior_eq]
    exact hy
  have hFy' : F ((extChartAt I c).symm y) ∈ (interiorChart I ∞ c).source := by
    rw [interiorChart_source, (isOpen_extChartAt_target c).interior_eq]
    exact ⟨by rwa [extChartAt_source] at hFy, (extChartAt I c).map_source hFy⟩
  rw [pullbackError_model_eq g g F c c hy' hF' hFy']
  have hfd : fderiv ℝ (extChartAt I c ∘ F ∘ (extChartAt I c).symm) y =
      ContinuousLinearMap.id ℝ E + fderiv ℝ (chartDisplacement (I := I) c F) y := by
    have hcomp : (extChartAt I c ∘ F ∘ (extChartAt I c).symm) =
        fun z => z + chartDisplacement (I := I) c F z := by
      funext z
      simp [chartDisplacement]
    rw [hcomp]
    exact ((hasFDerivAt_id y).add hu.hasFDerivAt).fderiv
  have hu' : (extChartAt I c ∘ F ∘ (extChartAt I c).symm) y =
      y + chartDisplacement (I := I) c F y := by
    simp [chartDisplacement]
  rw [hfd, hu']
  change bilinearTensor02 (pullbackForm
      (pullbackMetricCoefficients g (interiorChart I ∞ c).symm
          (y + chartDisplacement (I := I) c F y),
        ContinuousLinearMap.id ℝ E + fderiv ℝ (chartDisplacement (I := I) c F) y) -
      pullbackMetricCoefficients g (interiorChart I ∞ c).symm y) =
    chartErrorModel P' (y, (chartDisplacement (I := I) c F y,
      fderiv ℝ (chartDisplacement (I := I) c F) y))
  unfold chartErrorModel
  rw [h1, h2]

private theorem compact_homogeneous_norm_bounds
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
private theorem compact_tensor_fiber_norm_bounds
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
  obtain ⟨m, C, hm, hC, hbound⟩ := compact_homogeneous_norm_bounds hK f hf hhom hpos
  refine ⟨m, C, hm, hC, fun y hy A => ?_⟩
  have hA : e.symm (b y) (e.continuousLinearEquivAt ℝ (b y) (hbase y hy) A) = A := by
    rw [hsy _ (hbase y hy)]
    exact ContinuousLinearEquiv.symm_apply_apply _ A
  have h := hbound y hy (e.continuousLinearEquivAt ℝ (b y) (hbase y hy) A)
  dsimp only [f] at h
  rw [hA] at h
  exact h

omit [I.Boundaryless] in
private theorem chartFiberNorm_equiv (g : SmoothRiemannianMetric I M) (c : M) {K : Set E}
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
  obtain ⟨m, C, hm, hC, h⟩ := compact_tensor_fiber_norm_bounds g s hK
    (extChartAt I c).symm e (fun y hy => hbase y (hKt hy))
    ((continuousOn_extChartAt_symm c).mono hKt)
  exact ⟨m, C, hm, hC, fun y hy A => h y hy A⟩

omit [I.Boundaryless] in
private theorem chartCovNormRevLow (g : SmoothRiemannianMetric I M) (c : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I c).target) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ A : Tensor0SSpace s I ((extChartAt I c).symm y),
      tensor0SFiberNorm g ((extChartAt I c).symm y) s A ≤
        C * ‖tensor0SModelAt s c ((extChartAt I c).symm y) A‖ := by
  obtain ⟨m, C, -, hC, h⟩ := chartFiberNorm_equiv g c hK hKt s
  exact ⟨C, hC, fun y hy A => (h y hy A).2⟩

private theorem chartCovRevLow [T2Space M] (g : SmoothRiemannianMetric I M) (c : M) {K : Set E}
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
  obtain ⟨CN, hCN, hN⟩ := chartCovNormRevLow g c hK hKt (s + j)
  refine ⟨CN * CA, mul_nonneg hCN hCA, fun W hW hKW T hT y hy => ?_⟩
  refine (hN y hy _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA W hW hKW T hT y hy) hCN

private theorem exists_chart_error_jet_bound
    (g : SmoothRiemannianMetric I M) (c : M) (K : Set E) (k : ℕ)
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I c).target) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ (F : M → M) (O : Set M), IsOpen O → ContMDiffOn I I ∞ F O →
        ∀ x ∈ K, (extChartAt I c).symm x ∈ O →
          F ((extChartAt I c).symm x) ∈ (extChartAt I c).source →
          (∀ l ≤ k + 1, ‖iteratedFDeriv ℝ l (chartDisplacement (I := I) c F) x‖ < δ) →
          ∀ l ≤ k, ‖iteratedFDeriv ℝ l (tensor0SModelInChart (I := I) 2 c
            (localPullMetricErrorSection g F)) x‖ ≤
            C * ∑ l' ∈ Finset.range (k + 2),
              ‖iteratedFDeriv ℝ l' (chartDisplacement (I := I) c F) x‖ := by
  have hdt : (interiorChart I ∞ c).target = (extChartAt I c).target := by
    rw [interiorChart_target, (isOpen_extChartAt_target c).interior_eq]
  have hKU : K ⊆ (interiorChart I ∞ c).target := hdt ▸ hKt
  have hP : ContDiffOn ℝ ∞ (pullbackMetricCoefficients g (interiorChart I ∞ c).symm)
      (interiorChart I ∞ c).target :=
    contDiffOn_pullback_metric_coefficients g (interiorChart I ∞ c).open_target
      (interiorChart I ∞ c).contMDiffOn_invFun
  obtain ⟨r, P', hr, hrU, hP'c, hP'eq⟩ :=
    exists_cutoff hK (interiorChart I ∞ c).open_target hKU hP
  have hΘ := chartErrorModel_contDiff hP'c
  obtain ⟨Mb, hM0, hM⟩ := exists_jet_bound (Z := E × (E →L[ℝ] E)) hΘ hK k
  choose Cl hCl0 hCl using fun l =>
    hadamard_jets (E := E) (Z := E × (E →L[ℝ] E)) K Mb hM0 l
  refine ⟨min (r / 2) (1 / 2), 2 * ∑ l ∈ Finset.range (k + 1), Cl l,
    lt_min (by positivity) (by norm_num),
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ => hCl0 l), ?_⟩
  intro F O hO hF x hxK hxO hxs hjet l hl
  set u := chartDisplacement (I := I) c F with hu_def
  have hxt : x ∈ (extChartAt I c).target := hKt hxK
  have hO' : IsOpen (O ∩ F ⁻¹' (extChartAt I c).source) :=
    hF.continuousOn.isOpen_inter_preimage hO (isOpen_extChartAt_source c)
  have hV₀ : IsOpen ((extChartAt I c).target ∩
      (extChartAt I c).symm ⁻¹' (O ∩ F ⁻¹' (extChartAt I c).source)) :=
    (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c) hO'
  set V₀ := (extChartAt I c).target ∩
      (extChartAt I c).symm ⁻¹' (O ∩ F ⁻¹' (extChartAt I c).source) with hV₀def
  have hxV₀ : x ∈ V₀ := ⟨hxt, hxO, hxs⟩
  have hu : ContDiffOn ℝ ∞ u V₀ := fun y hy =>
    (chartDisplacement_contDiffAt c hO hF hy.1 hy.2.1 hy.2.2).contDiffWithinAt
  have hdu : ContDiffOn ℝ ∞ (fderiv ℝ u) V₀ := hu.fderiv_of_isOpen hV₀ (by simp)
  have hu0 : ‖u x‖ < min (r / 2) (1 / 2) := by
    simpa [norm_iteratedFDeriv_zero] using hjet 0 (Nat.zero_le _)
  have hδr : min (r / 2) (1 / 2) ≤ r / 2 := min_le_left _ _
  have hδ1 : min (r / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hV₁ : IsOpen (V₀ ∩ (fun y => y + u y) ⁻¹' ball (x + u x) (r / 2)) :=
    (continuousOn_id.add hu.continuousOn).isOpen_inter_preimage hV₀ isOpen_ball
  set V := (V₀ ∩ (fun y => y + u y) ⁻¹' ball (x + u x) (r / 2)) ∩ ball x r with hVdef
  have hV : IsOpen V := hV₁.inter isOpen_ball
  have hxV : x ∈ V := ⟨⟨hxV₀, by simpa using half_pos hr⟩, mem_ball_self hr⟩
  have hVV₀ : V ⊆ V₀ := fun y hy => hy.1.1
  have huAt : ContDiffAt ℝ ∞ u x := (hu x hxV₀).contDiffAt (hV₀.mem_nhds hxV₀)
  have hduAt : ContDiffAt ℝ ∞ (fderiv ℝ u) x := (hdu x hxV₀).contDiffAt (hV₀.mem_nhds hxV₀)
  let ζ : E → E × (E →L[ℝ] E) := fun y => (u y, fderiv ℝ u y)
  have hζ : ContDiffOn ℝ ∞ ζ V := (hu.mono hVV₀).prodMk (hdu.mono hVV₀)
  have hζ1 : ∀ i ≤ l, ‖iteratedFDeriv ℝ i ζ x‖ ≤ 1 := by
    intro i hi
    refine (norm_iteratedFDeriv_pair_le huAt hduAt i).trans ?_
    have h1 := hjet i (by omega)
    have h2 := hjet (i + 1) (by omega)
    calc
      _ ≤ (1 / 2 : ℝ) + 1 / 2 := add_le_add (h1.le.trans hδ1) (h2.le.trans hδ1)
      _ = 1 := by norm_num
  have heq : tensor0SModelInChart (I := I) 2 c (localPullMetricErrorSection g F) =ᶠ[𝓝 x]
      fun y => chartErrorModel P' (y, ζ y) := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    have hycth : y ∈ cthickening r K :=
      mem_cthickening_of_dist_le y x r K hxK (mem_ball.1 hy.2).le
    have hΨcth : y + u y ∈ cthickening r K := by
      refine mem_cthickening_of_dist_le _ x r K hxK ?_
      have h1 : dist (y + u y) (x + u x) < r / 2 := hy.1.2
      have h2 : dist (x + u x) x = ‖u x‖ := by rw [dist_eq_norm]; congr 1; abel
      calc dist (y + u y) x ≤ dist (y + u y) (x + u x) + dist (x + u x) x := dist_triangle _ _ _
        _ ≤ r / 2 + r / 2 := add_le_add h1.le (h2.le.trans (hu0.le.trans hδr))
        _ = r := add_halves r
    exact chartErrorModel_eq g c hO hF hy.1.1.1 hy.1.1.2.1 hy.1.1.2.2
      ((hu.differentiableOn (by simp)).differentiableAt (hV₀.mem_nhds hy.1.1)) P'
      (hP'eq y hycth) (hP'eq _ hΨcth)
  rw [(heq.iteratedFDeriv ℝ l).eq_of_nhds]
  have hmain := hCl l (Tensor0SModel 2 ℝ E) (chartErrorModel P') hΘ (chartErrorModel_zero P')
    (fun i hi y hy z hz => hM i (by omega) y hy z hz) ζ V hV hζ x hxV hxK hζ1
  refine hmain.trans ?_
  set A : ℝ := ∑ j ∈ Finset.range (k + 2), ‖iteratedFDeriv ℝ j u x‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsum : ∑ i ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ i ζ x‖ ≤ 2 * A :=
    (Finset.sum_le_sum fun i _ => norm_iteratedFDeriv_pair_le huAt hduAt i).trans
      (sum_pair_le (fun j => ‖iteratedFDeriv ℝ j u x‖) (fun _ => norm_nonneg _) hl)
  have hCle : Cl l ≤ ∑ l' ∈ Finset.range (k + 1), Cl l' :=
    Finset.single_le_sum (f := Cl) (fun _ _ => hCl0 _) (Finset.mem_range.2 (by omega))
  calc Cl l * ∑ i ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ i ζ x‖ ≤ Cl l * (2 * A) :=
        mul_le_mul_of_nonneg_left hsum (hCl0 l)
    _ ≤ (∑ l' ∈ Finset.range (k + 1), Cl l') * (2 * A) :=
        mul_le_mul_of_nonneg_right hCle (by positivity)
    _ = 2 * (∑ l' ∈ Finset.range (k + 1), Cl l') * A := by ring

theorem exists_ck_err_lt_of_ck_close [T2Space M]
    (g : SmoothRiemannianMetric I M) (A : CkAtlas I M) {D : Set M}
    (hD : IsCompact D) (hDA : D ⊆ A.cover) (k : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (F : M → M) (O : Set M), IsOpen O → D ⊆ O →
        ContMDiffOn I I ∞ F O → CkCloseInAtlas A D (k + 1) δ F →
        ∀ j : ℕ, j ≤ k → ∀ q ∈ D,
          tensor0SFiberNorm g q (2 + j)
            (iteratedMetricCovariantDerivative g 2
              (localPullMetricErrorSection g F) j q) ≤ ε := by
  intro ε hε
  let K : Fin A.n → Set E := fun i =>
    closedBall (extChartAt I (A.ctr i) (A.ctr i)) (A.rad i) ∩
      (extChartAt I (A.ctr i)).symm ⁻¹' D
  have hKt : ∀ i, K i ⊆ (extChartAt I (A.ctr i)).target :=
    fun i => inter_subset_left.trans (A.closedBall_sub i)
  have hKc : ∀ i, IsCompact (K i) := fun i =>
    (isCompact_closedBall _ _).of_isClosed_subset
      (((continuousOn_extChartAt_symm (A.ctr i)).mono (A.closedBall_sub i)).preimage_isClosed_of_isClosed
        isClosed_closedBall hD.isClosed) inter_subset_left
  choose δm Cm hδm hCm hm using fun i =>
    exists_chart_error_jet_bound g (A.ctr i) (K i) k (hKc i) (hKt i)
  choose Cr hCr hr using fun (i : Fin A.n) (j : ℕ) =>
    chartCovRevLow g (A.ctr i) (hKc i) (hKt i) 2 j
  let τ : Fin A.n → ℕ → ℝ := fun i j => Cr i j * ((j + 1 : ℝ) * (Cm i * (k + 2 : ℝ)))
  have hτ : τ = fun i j => Cr i j * ((j + 1 : ℝ) * (Cm i * (k + 2 : ℝ))) := rfl
  have hτ0 : ∀ i j, 0 ≤ τ i j := fun i j => by
    have := hCr i j; have := hCm i; positivity
  let Q : ℝ := 1 + ∑ i, ∑ j ∈ Finset.range (k + 1), τ i j
  have hQ : Q = 1 + ∑ i, ∑ j ∈ Finset.range (k + 1), τ i j := rfl
  have hτQ : ∀ i, ∀ j ≤ k, τ i j ≤ Q := by
    intro i j hj
    have h1 : τ i j ≤ ∑ j' ∈ Finset.range (k + 1), τ i j' :=
      Finset.single_le_sum (f := τ i) (fun j' _ => hτ0 i j') (Finset.mem_range.2 (by omega))
    have h2 : ∑ j' ∈ Finset.range (k + 1), τ i j' ≤ ∑ i', ∑ j' ∈ Finset.range (k + 1), τ i' j' :=
      Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (k + 1), τ i' j')
        (fun i' _ => Finset.sum_nonneg fun j' _ => hτ0 i' j') (Finset.mem_univ i)
    exact h1.trans (h2.trans (le_add_of_nonneg_left zero_le_one))
  have hQ0 : 0 < Q := by
    have : 0 ≤ ∑ i, ∑ j ∈ Finset.range (k + 1), τ i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hτ0 i j
    exact add_pos_of_pos_of_nonneg zero_lt_one this
  let P : ℝ := ∏ i, min 1 (δm i)
  have hP : P = ∏ i, min 1 (δm i) := rfl
  have hP0 : 0 < P := Finset.prod_pos fun i _ => lt_min one_pos (hδm i)
  have hPle : ∀ i, P ≤ δm i := by
    intro i
    have h1 : P ≤ min 1 (δm i) := by
      rw [hP, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      exact mul_le_of_le_one_right (le_min zero_le_one (hδm i).le)
        (Finset.prod_le_one₀ (fun j _ => le_min zero_le_one (hδm j).le)
          (fun j _ => min_le_left _ _))
    exact h1.trans (min_le_right _ _)
  let δ : ℝ := min (ε / Q) P
  have hδ : δ = min (ε / Q) P := rfl
  have hδ0 : 0 < δ := lt_min (div_pos hε hQ0) hP0
  refine ⟨δ, hδ0, ?_⟩
  intro F O hO hDO hF hjets j hj q hq
  obtain ⟨i, hqi⟩ := mem_iUnion.1 (hDA hq)
  have hqs : q ∈ (extChartAt I (A.ctr i)).source := hqi.1
  have hxq : (extChartAt I (A.ctr i)).symm (extChartAt I (A.ctr i) q) = q :=
    (extChartAt I (A.ctr i)).left_inv hqs
  have hxB : extChartAt I (A.ctr i) q ∈
      closedBall (extChartAt I (A.ctr i) (A.ctr i)) (A.rad i) := ball_subset_closedBall hqi.2
  have hxD : (extChartAt I (A.ctr i)).symm (extChartAt I (A.ctr i) q) ∈ D := by
    rw [hxq]; exact hq
  have hxK : extChartAt I (A.ctr i) q ∈ K i := ⟨hxB, hxD⟩
  obtain ⟨hsrc, hjet⟩ := hjets i _ hxB hxD
  have hjet' : ∀ l ≤ k + 1, ‖iteratedFDeriv ℝ l (chartDisplacement (I := I) (A.ctr i) F)
      (extChartAt I (A.ctr i) q)‖ < δm i :=
    fun l hl => (hjet l hl).trans_le ((min_le_right _ _).trans (hPle i))
  have hAerr : ContMDiffOn I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun y : M => (⟨y, localPullMetricErrorSection g F y⟩ :
          TotalSpace (Tensor0SModel 2 ℝ E) (fun y : M => Tensor0SSpace 2 I y))) O := by
    intro p hp
    have hFp : ContMDiffAt I I ∞ F p := hF.contMDiffAt (hO.mem_nhds hp)
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_infty]
    intro n
    exact DifferentialGeometry.contMDiffAt_localPullMetricError_of_contMDiffAt g g
      (n := n) (hFp.of_le (by exact_mod_cast le_top))
  have hmod := hm i F O hO hF _ hxK (hDO hxD) hsrc hjet'
  have hsum : ∑ l' ∈ Finset.range (k + 2),
      ‖iteratedFDeriv ℝ l' (chartDisplacement (I := I) (A.ctr i) F)
        (extChartAt I (A.ctr i) q)‖ ≤ (k + 2 : ℝ) * δ := by
    calc _ ≤ ∑ _ ∈ Finset.range (k + 2), δ :=
          Finset.sum_le_sum fun l hl =>
            (hjet l (by rw [Finset.mem_range] at hl; omega)).le
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
  have hmodsum : ∑ l ∈ Finset.range (j + 1),
      ‖iteratedFDeriv ℝ l (tensor0SModelInChart (I := I) 2 (A.ctr i) (fun q : M =>
        ((continuousMultilinearCurryFin1 ℝ (TangentSpace I q) ℝ).symm.toContinuousLinearMap.comp
          (localPullInner g F q - g.inner q)).uncurryLeft))
      (extChartAt I (A.ctr i) q)‖ ≤ (j + 1 : ℝ) * (Cm i * ((k + 2 : ℝ) * δ)) := by
    calc _ ≤ ∑ l ∈ Finset.range (j + 1), Cm i * ((k + 2 : ℝ) * δ) :=
          Finset.sum_le_sum fun l hl =>
            (hmod l (by rw [Finset.mem_range] at hl; omega)).trans
              (mul_le_mul_of_nonneg_left hsum (hCm i))
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have h2 : tensor0SFiberNorm g q (2 + j)
      (iteratedMetricCovariantDerivative g 2 (localPullMetricErrorSection g F) j q) ≤ τ i j * δ := by
    have hcov := (hr i j) O hO (fun y hy => hDO hy.2) (localPullMetricErrorSection g F) hAerr
      (extChartAt I (A.ctr i) q) hxK
    rw [hxq] at hcov
    calc _ ≤ Cr i j * ∑ l ∈ Finset.range (j + 1),
          ‖iteratedFDeriv ℝ l (tensor0SModelInChart (I := I) 2 (A.ctr i)
            (localPullMetricErrorSection g F))
          (extChartAt I (A.ctr i) q)‖ := hcov
      _ ≤ Cr i j * ((j + 1 : ℝ) * (Cm i * ((k + 2 : ℝ) * δ))) :=
          mul_le_mul_of_nonneg_left hmodsum (hCr i j)
      _ = τ i j * δ := by simp only [τ]; ring
  refine h2.trans ?_
  calc τ i j * δ ≤ Q * (ε / Q) :=
        mul_le_mul (hτQ i j hj) (min_le_left _ _) hδ0.le hQ0.le
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hQ0)

end DifferentialGeometry.Geometry.Riemannian
