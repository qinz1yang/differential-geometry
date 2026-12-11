module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Localized
public import DifferentialGeometry.Geometry.Comparison.DistanceCutoff
public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.LocalCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.LocalRicciBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier

public section

noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Analysis.Parabolic
open scoped _root_.Manifold _root_.ContDiff _root_.Topology

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

private theorem scalar_trace_norm_bound
    [NeZero (Module.finrank ℝ E)]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : ℝ) (x : M) :
    (1 / (Module.finrank ℝ E : ℝ)) * S.scalar t x ^ 2 ≤
      normSq0S (I := I) (S.metric t) x 2 (S.ricci t x) := by
  classical
  let : Nonempty (CoordinateIdx (𝕜 := ℝ) E) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
  let basis := coordinateFrameAtToBasis (I := I) x
  let gInv := fun k l => MetricCompatibility.inverseMetricFlatModelInChartComponent
    (I := I) (S.metric t) x k l (extChartAt I x x)
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric t) x basis gInv :=
    MetricCompatibility.inverseMetricFlatModelInChart_metricInverseInBasis_center (I := I) (S.metric t) x
  have h := metricTracePair_sq_div_finrank_le_normSq
    (I := I) (S.metric t) basis gInv hinv (S.ricci t x)
  rw [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar_apply]
  simpa only [CoordinateIdx, Fintype.card_fin, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using h

theorem scalar_parabolic_inequality_of_isSolution
    [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {t : ℝ} (ht : 0 < t) (hregular : t ∈ D.regular)
    (hslab : Icc 0 t ⊆ D.carrier) (x : M) :
    (2 / (Module.finrank ℝ E : ℝ)) * S.scalar t x ^ 2 ≤
      parabolicOperatorWithDrift (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
        (fun _ y => (0 : TangentSpace I y)) S.scalar t x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞)) (by decide)
  have hderiv := ((scalar_curvature_evolution (I := I) S hS
    (⟨t, hregular⟩ : D.RegularTime) x).mono hslab).derivWithin
      ((uniqueDiffOn_Icc ht) t ⟨ht.le, le_rfl⟩)
  have htrace := scalar_trace_norm_bound S t x
  unfold parabolicOperatorWithDrift Family.heatOperatorWithDrift
  rw [hderiv]
  have hzero : Family.driftTerm (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
      (fun y => (0 : TangentSpace I y)) (S.scalar t) x = 0 := by
    simp [Family.driftTerm]
  rw [hzero]
  have hscaled := mul_le_mul_of_nonneg_left htrace (show (0 : ℝ) ≤ 2 by norm_num)
  change _ ≤ Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t (S.scalar t) x +
    2 * normSq0S (I := I) (S.metric t) x 2 (S.ricci t x) -
    (Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t (S.scalar t) x + 0)
  rw [show (2 : ℝ) / (Module.finrank ℝ E : ℝ) =
    2 * (1 / (Module.finrank ℝ E : ℝ)) by ring]
  nlinarith only [hscaled]

private theorem scalar_curvature_lower_bound_of_compactly_supported_cutoff
    [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {T δ ε : ℝ} (hT : 0 ≤ T) (herror : 0 ≤ δ + 2 * ε)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioc 0 T ⊆ D.regular)
    (χ : ℝ → M → ℝ) (K : Set M) (hK : IsCompact K)
    (hχ : ∀ t ∈ Icc 0 T, ∀ x, χ t x ∈ Icc 0 1)
    (hsupport : ∀ t ∈ Icc 0 T, ∀ x ∉ K, χ t x = 0)
    (hcont : ContinuousOn (fun p : ℝ × M => χ p.1 p.2) (Icc 0 T ×ˢ K))
    (hcut : ∀ t ∈ Ioc 0 T, ∀ x, 0 < χ t x → S.scalar t x < 0 →
      ∃ φ : ℝ → M → ℝ,
        φ t x = χ t x ∧
        (∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x), φ p.1 p.2 ≤ χ p.1 p.2) ∧
        DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 t) t ∧
        (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y) ∧
        MDiffAt (T% fun y => gradientFun (I := I) (S.metric t) (φ t) y) x ∧
        parabolicOperatorWithDrift (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t
          (fun _ y => (0 : TangentSpace I y)) φ t x ≤ δ ∧
        (S.metric t).inner x (gradientFun (I := I) (S.metric t) (φ t) x)
          (gradientFun (I := I) (S.metric t) (φ t) x) ≤ ε * φ t x) :
    ∀ t ∈ Icc 0 T, ∀ x,
      -((Module.finrank ℝ E : ℝ) / 2) * (1 + T * (δ + 2 * ε)) ≤
        t * (χ t x * S.scalar t x) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞)) (by decide)
  have hn : 0 < (Module.finrank ℝ E : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hureg := scalarRegularityOfSolution (I := I) S hS
  have hucont := hureg.scalar_continuousOn.mono (Set.prod_mono hslab Set.Subset.rfl)
  have hcontprod : ContinuousOn
      (fun p : ℝ × M => p.1 * (χ p.1 p.2 * S.scalar p.1 p.2)) (Icc 0 T ×ˢ K) :=
    continuous_fst.continuousOn.mul (hcont.mul
      (hucont.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ K))))
  have hsmall : ∀ t ∈ Icc 0 T, Icc 0 t ⊆ D.carrier := by
    intro t ht s hs
    exact hslab ⟨hs.1, hs.2.trans ht.2⟩
  have hbound := cutoff_quadratic_lower_bound_on_compact_support
    (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) (fun _ y => (0 : TangentSpace I y)) hT (div_pos two_pos hn)
    herror χ S.scalar K hK hχ hsupport hcontprod hucont
    (fun t ht x => hureg.scalar_time_within (K := Icc 0 t) (show t ∈ Icc 0 t from ⟨ht.1.le, le_rfl⟩) (hsmall t (show t ∈ Icc 0 T from ⟨ht.1.le, ht.2⟩)) x)
    (fun t ht x => hureg.scalar_space t (hslab ⟨ht.1.le, ht.2⟩) x)
    (fun t ht x => hureg.scalar_grad t (hslab ⟨ht.1.le, ht.2⟩) x)
    (fun t ht x => scalar_parabolic_inequality_of_isSolution S hS ht.1
      (hregular ht) (hsmall t ⟨ht.1.le, ht.2⟩) x) hcut
  intro t ht x
  have hcoef : -(1 + T * (δ + 2 * ε)) / (2 / (Module.finrank ℝ E : ℝ)) =
      -((Module.finrank ℝ E : ℝ) / 2) * (1 + T * (δ + 2 * ε)) := by
    field_simp
  rw [← hcoef]
  exact hbound t ht x

end DifferentialGeometry.RicciFlow

end

noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Analysis.Parabolic
open scoped _root_.Manifold _root_.ContDiff _root_.Topology

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

private theorem scalar_curvature_distance_cutoff_bound
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {T R K C a : ℝ} (hT : 0 ≤ T)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.metric t))
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ t ∈ Ioc 0 T, ∀ y : M,
      riemannianEDistOf (I := I) (S.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (S.metric t) y v v ≤
        K * (S.metric t).inner y v v)
    (ha : 0 < a) (haR : a * R < 1) (hC : 0 ≤ C)
    (hprofile : ∀ s : ℝ, (deriv Analysis.Calculus.Cutoff.Profile.value s) ^ 2 ≤ C * Analysis.Calculus.Cutoff.Profile.value s) :
    -((Module.finrank ℝ E : ℝ) / 2) *
      (1 + T * (Analysis.Calculus.Cutoff.Profile.derivBound *
        (a * (2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 / R +
          K * R) + a ^ 2) + 2 * (C * a ^ 2))) ≤ T * S.scalar T O := by
  let χ : ℝ → M → ℝ := fun s y => Analysis.Calculus.Cutoff.Profile.evalue
    (ENNReal.ofReal a * riemannianEDistOf (I := I) (S.metric s) O y)
  let δ := Analysis.Calculus.Cutoff.Profile.derivBound *
    (a * (2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 / R +
      K * R) + a ^ 2)
  let ε := C * a ^ 2
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hδ : 0 ≤ δ := by
    apply mul_nonneg Analysis.Calculus.Cutoff.Profile.derivBound_nonneg
    apply add_nonneg _ (sq_nonneg a)
    exact mul_nonneg ha.le (add_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hn))
        (sq_nonneg _)) hR.le) (mul_nonneg hK hR.le))
  have hε : 0 ≤ ε := mul_nonneg hC (sq_nonneg a)
  obtain ⟨L, hL, hsupport⟩ := exists_compact_distance_cutoff_support S.metric
    hS.smoothMetric.metricTensor_cont isCompact_Icc hslab hcomplete O ha
  have hcont := continuousOn_distance_cutoff S.metric ordConnected_Icc
    (hS.smoothMetric.metricTensor_cont.mono hslab) hcomplete O a
  have hbound := scalar_curvature_lower_bound_of_compactly_supported_cutoff S hS hT
    (show 0 ≤ δ + 2 * ε from add_nonneg hδ (mul_nonneg (by norm_num) hε))
    hslab hregular χ L hL (fun s hs y => Analysis.Calculus.Cutoff.Profile.evalue_mem_Icc _)
    hsupport (hcont.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ L)))
    (fun s hs y _ _ => distance_cutoff_lower_support_with_gradient_ratio S hS (hregular hs)
      hs.1 (hcomplete s ⟨hs.1.le, hs.2⟩) O hR hK (hRic s hs) ha.le haR hprofile y)
  have hself : χ T O = 1 := by
    simp only [χ, riemannianEDistOf_self, mul_zero]
    exact Analysis.Calculus.Cutoff.Profile.evalue_one_of_le (by norm_num)
  simpa only [hself, one_mul, δ, ε] using hbound T ⟨hT, le_rfl⟩ O

private theorem scalar_curvature_lower_bound_of_local_ricci_bound
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {T R K : ℝ} (hT : 0 ≤ T)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.metric t))
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ t ∈ Ioc 0 T, ∀ y : M,
      riemannianEDistOf (I := I) (S.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (S.metric t) y v v ≤
        K * (S.metric t).inner y v v) :
    -((Module.finrank ℝ E : ℝ) / 2) ≤ T * S.scalar T O := by
  obtain ⟨C, hC, hprofile⟩ := Analysis.Calculus.Cutoff.Profile.exists_deriv_sq
  let F : ℝ → ℝ := fun a => -((Module.finrank ℝ E : ℝ) / 2) *
    (1 + T * (Analysis.Calculus.Cutoff.Profile.derivBound *
      (a * (2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.Calculus.Cutoff.Profile.derivBound ^ 2 / R +
        K * R) + a ^ 2) + 2 * (C * a ^ 2)))
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a * R < 1 := by
    have hmul : ∀ᶠ a : ℝ in 𝓝 0, a * R < 1 :=
      (continuousAt_id.mul continuousAt_const).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) * R < 1))
    filter_upwards [self_mem_nhdsWithin, hmul.filter_mono nhdsWithin_le_nhds] with a ha hamul
    exact ⟨ha, hamul⟩
  have hbound : ∀ᶠ a : ℝ in 𝓝[>] 0, F a ≤ T * S.scalar T O := by
    filter_upwards [hsmall] with a ha
    exact scalar_curvature_distance_cutoff_bound S hS hT hslab hregular hcomplete
      O hR hK hRic ha.1 ha.2 hC hprofile
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (-((Module.finrank ℝ E : ℝ) / 2))) := by
    simpa only [F, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, mul_zero,
      mul_one] using (hF.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  exact le_of_tendsto hlim hbound

omit [NeZero (Module.finrank ℝ E)] in
private theorem scalar_curvature_lower_bound_of_regular_endpoint
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {T : ℝ} (hT : 0 ≤ T)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.metric t))
    (x : M) :
    -((Module.finrank ℝ E : ℝ) / 2) ≤ T * S.scalar T x := by
  by_cases hn : Module.finrank ℝ E = 0
  · have hscalar : S.scalar T x = 0 := metricScalarAt_eq_zero_of_finrank_eq_zero
      (I := I) (S.metric T) hn x
    simp only [hn, Nat.cast_zero, zero_div, neg_zero, hscalar, mul_zero, le_refl]
  · let _ : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    obtain ⟨K, hK, hRic⟩ := exists_ricci_bound_on_distance_ball_on_compact S hS
      isCompact_Icc hslab hcomplete x 1
    exact scalar_curvature_lower_bound_of_local_ricci_bound S hS hT hslab hregular hcomplete
      x (show (0 : ℝ) < 1 by norm_num) hK
      (fun t ht y hy v => (le_abs_self _).trans (hRic t ⟨ht.1.le, ht.2⟩ y hy.le v))

private theorem scalar_product_bound_at_right_endpoint
    {M : Type*} [TopologicalSpace M] (u : ℝ → M → ℝ)
    {J : Set ℝ}
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (J ×ˢ (univ : Set M)))
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ J) (x : M) (c : ℝ)
    (hbound : ∀ t ∈ Ioo 0 T, c ≤ t * u t x) :
    c ≤ T * u T x := by
  have hmap : Continuous (fun t : ℝ => (t, x)) :=
    continuous_id.prodMk continuous_const
  have hcont : ContinuousOn (fun t : ℝ => u t x) (Icc 0 T) :=
    hu.comp hmap.continuousOn (fun t ht => ⟨hslab ht, Set.mem_univ x⟩)
  have hclosure : closure (Ioo 0 T) = Icc 0 T := closure_Ioo hT.ne
  have hprod : ContinuousOn (fun t : ℝ => t * u t x) (closure (Ioo 0 T)) := by
    rw [hclosure]
    exact continuousOn_id.mul hcont
  have hmem : T ∈ closure (Ioo 0 T) := by
    rw [hclosure]
    exact ⟨hT.le, le_rfl⟩
  exact le_on_closure hbound continuousOn_const hprod hmem

omit [NeZero (Module.finrank ℝ E)] in
theorem scalar_curvature_lower_bound_of_complete
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {T : ℝ} (hT : 0 ≤ T)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioo 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.metric t))
    (x : M) :
    -((Module.finrank ℝ E : ℝ) / 2) ≤ T * S.scalar T x := by
  by_cases hzero : T = 0
  · rw [hzero, zero_mul]
    exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (by norm_num))
  have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
  have hbound : ∀ t ∈ Ioo 0 T,
      -((Module.finrank ℝ E : ℝ) / 2) ≤ t * S.scalar t x := by
    intro t ht
    exact scalar_curvature_lower_bound_of_regular_endpoint (I := I) S hS ht.1.le
      (fun s hs => hslab ⟨hs.1, hs.2.trans ht.2.le⟩)
      (fun s hs => hregular ⟨hs.1, hs.2.trans_lt ht.2⟩)
      (fun s hs => hcomplete s ⟨hs.1, hs.2.trans ht.2.le⟩) x
  exact scalar_product_bound_at_right_endpoint S.scalar hS.scalarCont hTpos hslab x _ hbound

omit [NeZero (Module.finrank ℝ E)] in
theorem scalar_curvature_lower_bound_on_interval_of_complete
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {a b : ℝ} (hab : a ≤ b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (S.metric t))
    (x : M) :
    -((Module.finrank ℝ E : ℝ) / 2) ≤ (b - a) * S.scalar b x := by
  have hslab' : Icc 0 (b - a) ⊆ (D.timeShift a).carrier := by
    intro t ht
    apply hslab
    constructor <;> linarith [ht.1, ht.2]
  have hreg' : Ioo 0 (b - a) ⊆ (D.timeShift a).regular := by
    intro t ht
    apply hregular
    constructor <;> linarith [ht.1, ht.2]
  have hcomplete' : ∀ t ∈ Icc 0 (b - a),
      RiemannianMetricComplete (I := I) ((S.timeShift a).metric t) := by
    intro t ht
    apply hcomplete
    constructor <;> linarith [ht.1, ht.2]
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_scalar, sub_add_cancel] using
    scalar_curvature_lower_bound_of_complete (S.timeShift a) (isSolutionOn_timeShift hS a)
      (sub_nonneg.mpr hab) hslab' hreg' hcomplete' x

omit [NeZero (Module.finrank ℝ E)] in
theorem scalar_curvature_ge_neg_dim_div_two_time_of_complete
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {a b : ℝ} (hab : a < b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (S.metric t))
    (x : M) :
    -(Module.finrank ℝ E : ℝ) / (2 * (b - a)) ≤ S.scalar b x := by
  have h := scalar_curvature_lower_bound_on_interval_of_complete S hS hab.le hslab hregular hcomplete x
  apply (div_le_iff₀ (mul_pos two_pos (sub_pos.mpr hab))).2
  linarith only [h]


end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Analysis.Parabolic
open scoped _root_.Manifold _root_.ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [CompactSpace M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]

private theorem scalarLowerBarrier_neg_finrank
    {n c t : ℝ} (hn : n ≠ 0) (hc : c ≠ 0) (htc : t + c ≠ 0) :
    DifferentialGeometry.RicciFlow.scalarLowerBarrier n (-(n / (2 * c))) t =
      -(n / (2 * (t + c))) := by
  unfold DifferentialGeometry.RicciFlow.scalarLowerBarrier
  have hden : 1 - (2 / n) * (-(n / (2 * c))) * t = (t + c) / c := by
    field_simp [hn, hc]
    ring
  rw [hden]
  field_simp [hc, htc]

omit [SigmaCompactSpace M] in
theorem scalar_ge_of_initial_scalar_ge_on_Ico
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : DifferentialGeometry.RicciFlow.IsSolutionOn (I := I) S D)
    {T c : ℝ} (hc : 0 < c)
    (hslab : Set.Ico 0 T ⊆ D.carrier) (hregular : Set.Ioo 0 T ⊆ D.regular)
    (hinit : ∀ x : M,
      -((Module.finrank ℝ E : ℝ) / (2 * c)) ≤ S.scalar 0 x) :
    ∀ t ∈ Set.Ico 0 T, ∀ x : M,
      -((Module.finrank ℝ E : ℝ) / (2 * (t + c))) ≤ S.scalar t x := by
  classical
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  let c0 : ℝ := -(n / (2 * c))
  have hn : n ≠ 0 := by
    dsimp only [n]
    exact_mod_cast NeZero.ne (Module.finrank ℝ E)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞)) (by decide)
  intro t ht x
  obtain ⟨t₁, htt₁, ht₁T⟩ := exists_between ht.2
  have ht₁pos : 0 < t₁ := lt_of_le_of_lt ht.1 htt₁
  have hslab₁ : Set.Icc 0 t₁ ⊆ D.carrier := by
    intro s hs
    exact hslab ⟨hs.1, lt_of_le_of_lt hs.2 ht₁T⟩
  have hregular₁ : ∀ s : ℝ, s ∈ Set.Icc 0 t₁ → 0 < s → s ∈ D.regular := by
    intro s hs hs0
    exact hregular ⟨hs0, lt_of_le_of_lt hs.2 ht₁T⟩
  have hden : ∀ s : ℝ, s ∈ Set.Icc 0 t₁ → 0 < 1 - (2 / n) * c0 * s := by
    intro s hs
    have hpos : 0 < 1 + s / c := by
      have hs0 : 0 ≤ s / c := div_nonneg hs.1 hc.le
      linarith
    have heq : 1 - (2 / n) * c0 * s = 1 + s / c := by
      dsimp only [n, c0]
      have hnr : (Module.finrank ℝ E : ℝ) ≠ 0 := hn
      field_simp [hnr, hc.ne']
      ring
    rw [heq]
    exact hpos
  have hinit' : DifferentialGeometry.RicciFlow.InitialScalarLowerBound
      (M := M) S.scalar c0 := by
    intro y
    simpa only [c0, n] using hinit y
  have hcont_scalar : ContinuousOn (fun p : ℝ × M => S.scalar p.1 p.2)
      (spacetimeSlab (M := M) t₁) :=
    hS.scalarCont.mono (Set.prod_mono hslab₁ Set.Subset.rfl)
  have hcont_barrier : ContinuousOn
      (DifferentialGeometry.RicciFlow.scalarLowerBarrier n c0) (Set.Icc 0 t₁) := by
    have hden_cont : ContinuousOn (fun s : ℝ => 1 - (2 / n) * c0 * s)
        (Set.Icc 0 t₁) := by fun_prop
    have hne : ∀ s ∈ Set.Icc 0 t₁, 1 - (2 / n) * c0 * s ≠ 0 :=
      fun s hs => (hden s hs).ne' 
    unfold DifferentialGeometry.RicciFlow.scalarLowerBarrier
    exact (continuousOn_const (c := c0)).div hden_cont hne
  obtain ⟨K, hK⟩ :=
    DifferentialGeometry.RicciFlow.exists_scalarLowerReaction_lipschitzOn_valueSet
      (M := M) n t₁ S.scalar
      (DifferentialGeometry.RicciFlow.scalarLowerBarrier n c0)
      (DifferentialGeometry.Analysis.Parabolic.scalarWeakMaximumPrincipleValueSet_isCompact
        (M := M) t₁ S.scalar
        (DifferentialGeometry.RicciFlow.scalarLowerBarrier n c0)
        hcont_scalar hcont_barrier)
  have hsm : DifferentialGeometry.RicciFlow.IsSmoothSolutionOn (I := I) (M := M) S D :=
    DifferentialGeometry.RicciFlow.smoothOfSolution (I := I) (M := M) S hS
  have hreg : DifferentialGeometry.RicciFlow.ScalarLowerBoundWeakMaximumPrincipleRegularity
      (I := I) (G := DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
      t₁ n c0 S.scalar K :=
    DifferentialGeometry.RicciFlow.scalarRegularityOfSmooth
      (I := I) (M := M) S hsm (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
      t₁ n c0 K hslab₁ (fun _ _ => rfl) (fun s hs => (hden s hs).ne')
  have hevol : DifferentialGeometry.RicciFlow.ScalarEvolutionEquationOn
      (D := D) S.scalar
      (fun s y => Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
        s (S.scalar s) y)
      (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) := by
    intro s y
    simpa only [DifferentialGeometry.Geometry.Metric.Family.ricciNorm] using
      hsm.scalarEvolution (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
        (fun _ => rfl) (fun _ => rfl) s y
  have hlap : DifferentialGeometry.RicciFlow.ScalarLaplacianRealizesHeatOperatorOn
      (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) t₁ S.scalar
      (fun s y => Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
        s (S.scalar s) y) :=
    DifferentialGeometry.RicciFlow.ScalarLaplacianRealizesHeatOperatorOn.of_laplacianAt
      (I := I) (M := M) (fun _ _ _ => rfl)
  have hricci : ∀ s : ℝ, s ∈ Set.Icc 0 t₁ → ∀ y : M,
      (1 / n) * S.scalar s y ^ 2 ≤
        DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S s y := by
    intro s _ y
    have h := DifferentialGeometry.RicciFlow.ricciNorm_ge_scalar_sq_div_finrank
      (I := I) (M := M) S s y
    simpa only [n] using h
  have hF_lip : ∀ s : ℝ, s ∈ Set.Icc 0 t₁ →
      LipschitzOnWith K (fun a : ℝ => DifferentialGeometry.RicciFlow.scalarLowerReaction n a)
        (DifferentialGeometry.Analysis.Parabolic.scalarWeakMaximumPrincipleValueSet
          (M := M) t₁ S.scalar
          (DifferentialGeometry.RicciFlow.scalarLowerBarrier n c0)) :=
    fun s hs => hK s hs
  have hmain :=
    DifferentialGeometry.RicciFlow.scalar_curvature_lower_bound_of_scalarEvolution_of_regularity
      (I := I) (M := M) (D := D)
      (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
      t₁ n c0 ht₁pos hn S.scalar
      (fun s y => Family.laplacianAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S)
        s (S.scalar s) y)
      (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S) K
      hslab₁ hregular₁ hden hreg hevol hlap hricci hinit' hF_lip
  have hb := hmain t ⟨ht.1, le_of_lt htt₁⟩ x
  have hbar := scalarLowerBarrier_neg_finrank
    (n := n) (c := c) (t := t) hn hc.ne' (by linarith [ht.1, hc])
  rw [hbar] at hb
  simpa only [n] using hb

omit [SigmaCompactSpace M] in
theorem scalar_ge_of_initial_scalar_ge
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : DifferentialGeometry.RicciFlow.IsSolutionOn (I := I) S D)
    {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (hslab : Set.Icc 0 T ⊆ D.carrier) (hregular : Set.Ioo 0 T ⊆ D.regular)
    (hinit : ∀ x : M,
      -((Module.finrank ℝ E : ℝ) / (2 * c)) ≤ S.scalar 0 x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      -((Module.finrank ℝ E : ℝ) / (2 * (t + c))) ≤ S.scalar t x := by
  classical
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  intro t ht x
  rcases eq_or_lt_of_le ht.2 with htT | htT
  · subst t
    by_cases hT0 : T = 0
    · subst T
      simpa only [zero_add] using hinit x
    · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
      have hcont : ContinuousOn (fun s : ℝ => (s + c) * S.scalar s x) (Set.Icc 0 T) := by
        have hmap : Continuous (fun s : ℝ => (s, x)) :=
          continuous_id.prodMk continuous_const
        have hscont : ContinuousOn (fun s : ℝ => S.scalar s x) (Set.Icc 0 T) := by
          have h := hS.scalarCont.comp hmap.continuousOn
            (fun s hs => ⟨hslab hs, Set.mem_univ x⟩)
          simpa only [Function.comp_def] using h
        exact (continuous_id.add continuous_const).continuousOn.mul hscont
      have hclosure : closure (Set.Ioo 0 T) = Set.Icc 0 T := closure_Ioo hTpos.ne
      have hmem : T ∈ closure (Set.Ioo 0 T) := by
        rw [hclosure]
        exact ⟨hTpos.le, le_rfl⟩
      have hbound : ∀ s ∈ Set.Ioo 0 T, -(n / 2) ≤ (s + c) * S.scalar s x := by
        intro s hs
        have hsIco : s ∈ Set.Ico 0 T := ⟨hs.1.le, hs.2⟩
        have hb := scalar_ge_of_initial_scalar_ge_on_Ico
          (I := I) (M := M) S hS hc
          (Set.Ico_subset_Icc_self.trans hslab)
          (fun r hr => hregular hr) hinit s hsIco x
        have hpos : 0 < s + c := by linarith [hs.1, hc]
        have hmul := mul_le_mul_of_nonneg_left hb hpos.le
        have hcancel : (s + c) * (-(n / (2 * (s + c)))) = -(n / 2) := by
          field_simp [hpos.ne']
        rw [hcancel] at hmul
        exact hmul
      have hcont' : ContinuousOn (fun s : ℝ => (s + c) * S.scalar s x)
          (closure (Set.Ioo 0 T)) := by
        rw [hclosure]
        exact hcont
      have hlim := le_on_closure hbound continuousOn_const hcont' hmem
      have hpos : 0 < T + c := by linarith
      have hgoal : -(n / (2 * (T + c))) = (-(n / 2)) / (T + c) := by
        field_simp [hpos.ne']
      rw [hgoal]
      exact (div_le_iff₀ hpos).2 (by simpa only [mul_comm] using hlim)
  · have hb := scalar_ge_of_initial_scalar_ge_on_Ico
      (I := I) (M := M) S hS hc
      (Set.Ico_subset_Icc_self.trans hslab) hregular hinit t
      ⟨ht.1, htT⟩ x
    simpa only [n] using hb

end DifferentialGeometry.RicciFlow

end
