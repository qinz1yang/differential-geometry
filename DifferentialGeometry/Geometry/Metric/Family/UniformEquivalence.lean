module

public import DifferentialGeometry.Geometry.Metric.Family.Stationary

public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Family

open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem exists_metric_equivalence_bound_on_compact_time
    [CompactSpace M] [T2Space M]
    (G : Real → SmoothRiemannianMetric I M)
    {K : Set Real} (hK : IsCompact K)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K
      (fun t x => metricTensorField (I := I) (G t) x))
    (gRef : SmoothRiemannianMetric I M) :
    ∃ C : Real, 1 ≤ C ∧
      ∀ t ∈ K, ∀ x : M, ∀ v : TangentSpace I x,
        C⁻¹ * gRef.inner x v v ≤ (G t).inner x v v ∧
          (G t).inner x v v ≤ C * gRef.inner x v v := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace Real E
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hsource : IsCompact
      (Set.univ : Set (K × MetricUnitTangent (I := I) (M := M) gRef)) := by
    convert
      (isCompact_univ.prod (metricUnit_compact (I := I) (M := M) gRef) :
        IsCompact
          ((Set.univ : Set K) ×ˢ
            (Set.univ : Set (MetricUnitTangent (I := I) (M := M) gRef)))) using 1
    ext q
    simp
  let DRef := Analysis.TimeInterval.RealTimeInterval.univ 0
  let GRef := (stationaryMetricFamily (I := I) (M := M) gRef).metric
  have hGRef : MetricFamilySmoothOn (I := I) (M := M) DRef GRef := by
    simpa only [GRef] using
      metricFamilySmoothOn_stationary (I := I) (M := M) gRef DRef
  have hGReft : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K
      (fun t x => metricTensorField (I := I) (GRef t) x) :=
    metricTensor_cont_restrict_of_metricFamilySmoothOn
      (I := I) (M := M) GRef hGRef (fun _ _ => Set.mem_univ _)
  have hquadG : Continuous
      (metricTimeBundleQuad (I := I) (M := M) G K) := by
    have hquad := tensor0SFamily_quadCont (I := I) (M := M) hG
    exact hquad.congr fun _ => rfl
  have hquadRef : Continuous
      (metricTimeBundleQuad (I := I) (M := M) GRef K) := by
    have hquad := tensor0SFamily_quadCont (I := I) (M := M) hGReft
    exact hquad.congr fun _ => rfl
  have hcompactG : IsCompact
      (Set.univ : Set (MetricUnitTangentTimeSlab (I := I) (M := M) G K)) :=
    metricUnitTimeSlab_compact_of_param_cont
      (I := I) (M := M) G K gRef hsource
      (metricUnitTimeSlabParam_cont_of_bundle
        (I := I) (M := M) G K gRef hquadG)
  have hcompactRef : IsCompact
      (Set.univ : Set (MetricUnitTangentTimeSlab (I := I) (M := M) GRef K)) :=
    metricUnitTimeSlab_compact_of_param_cont
      (I := I) (M := M) GRef K gRef hsource
      (metricUnitTimeSlabParam_cont_of_bundle
        (I := I) (M := M) GRef K gRef hquadRef)
  have habsG := timeSlabAbsQuadCont (I := I) (M := M)
    (G := GRef)
    (A := fun t x => metricTensorField (I := I) (G t) x)
    K (tensor0SFamilyContinuousOnSet.tangentBundle
      (I := I) (M := M) hG)
  have habsRef := timeSlabAbsQuadCont (I := I) (M := M)
    (G := G)
    (A := fun t x => metricTensorField (I := I) (GRef t) x)
    K (tensor0SFamilyContinuousOnSet.tangentBundle
      (I := I) (M := M) hGReft)
  obtain ⟨C₁, -, hupper⟩ := compactUnitTimeSlab_absBound
    (I := I) (M := M) GRef
    (fun t x => metricTensorField (I := I) (G t) x)
    K hcompactRef habsG
  obtain ⟨C₂, -, hlower⟩ := compactUnitTimeSlab_absBound
    (I := I) (M := M) G
    (fun t x => metricTensorField (I := I) (GRef t) x)
    K hcompactG habsRef
  let C : Real := max 1 (max C₁ C₂)
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨C, hC, ?_⟩
  intro t ht x v
  have href : 0 ≤ gRef.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (gRef.pos x v hv).le
  have hGt_nonneg : 0 ≤ (G t).inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact ((G t).pos x v hv).le
  have huAbs := hupper t ht x v
  have hlAbs := hlower t ht x v
  simp only [tensorQuadraticForm, metricTensorField_apply, GRef, stationaryMetricFamily] at huAbs hlAbs
  have hu : (G t).inner x v v ≤ C₁ * gRef.inner x v v :=
    (le_abs_self _).trans huAbs
  have hl : gRef.inner x v v ≤ C₂ * (G t).inner x v v :=
    (le_abs_self _).trans hlAbs
  have hC₁C : C₁ ≤ C :=
    le_trans (le_max_left C₁ C₂) (le_max_right 1 _)
  have hC₂C : C₂ ≤ C :=
    le_trans (le_max_right C₁ C₂) (le_max_right 1 _)
  have hlC : gRef.inner x v v ≤ C * (G t).inner x v v :=
    hl.trans (mul_le_mul_of_nonneg_right hC₂C hGt_nonneg)
  constructor
  · calc
      C⁻¹ * gRef.inner x v v ≤ C⁻¹ * (C * (G t).inner x v v) :=
        mul_le_mul_of_nonneg_left hlC (inv_nonneg.mpr hCpos.le)
      _ = (G t).inner x v v := by simp [hCpos.ne']
  · exact hu.trans (mul_le_mul_of_nonneg_right hC₁C href)

theorem exists_metric_equivalence_bound_on_compact_time_of_metricFamilySmoothOn
    [CompactSpace M] [T2Space M]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (G : Real → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G)
    {K : Set Real} (hK : IsCompact K) (hKD : K ⊆ D.carrier)
    (gRef : SmoothRiemannianMetric I M) :
    ∃ C : Real, 1 ≤ C ∧
      ∀ t ∈ K, ∀ x : M, ∀ v : TangentSpace I x,
        C⁻¹ * gRef.inner x v v ≤ (G t).inner x v v ∧
          (G t).inner x v v ≤ C * gRef.inner x v v :=
  exists_metric_equivalence_bound_on_compact_time
    (I := I) (M := M) G hK
    (metricTensor_cont_restrict_of_metricFamilySmoothOn
      (I := I) (M := M) G hG hKD) gRef

theorem exists_metric_equivalence_bound_on_icc
    [CompactSpace M] [T2Space M]
    (G : Real → SmoothRiemannianMetric I M)
    {t₀ t₁ : Real}
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 (Icc t₀ t₁)
      (fun t x => metricTensorField (I := I) (G t) x))
    (gRef : SmoothRiemannianMetric I M) :
    ∃ C : Real, 1 ≤ C ∧
      ∀ t ∈ Icc t₀ t₁, ∀ x : M, ∀ v : TangentSpace I x,
        C⁻¹ * gRef.inner x v v ≤ (G t).inner x v v ∧
          (G t).inner x v v ≤ C * gRef.inner x v v :=
  exists_metric_equivalence_bound_on_compact_time
    (I := I) (M := M) G isCompact_Icc hG gRef

theorem exists_metric_equivalence_bound_on_icc_of_metricFamilySmoothOn
    [CompactSpace M] [T2Space M]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (G : Real → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G)
    {t₀ t₁ : Real} (hIcc : Icc t₀ t₁ ⊆ D.carrier)
    (gRef : SmoothRiemannianMetric I M) :
    ∃ C : Real, 1 ≤ C ∧
      ∀ t ∈ Icc t₀ t₁, ∀ x : M, ∀ v : TangentSpace I x,
        C⁻¹ * gRef.inner x v v ≤ (G t).inner x v v ∧
          (G t).inner x v v ≤ C * gRef.inner x v v :=
  exists_metric_equivalence_bound_on_icc (I := I) (M := M) G
    (metricTensor_cont_restrict_of_metricFamilySmoothOn
      (I := I) (M := M) G hG hIcc) gRef

end DifferentialGeometry.Geometry.Metric.Family

end

namespace DifferentialGeometry.Geometry.Metric

open scoped Manifold ContDiff

theorem exists_uniform_metricEquiv_on_compact
    {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : X → E →L[ℝ] E →L[ℝ] ℝ) (A : ℝ → X → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ∀ x v, v ≠ 0 → 0 < G x v v) (hGc : Continuous G)
    (hA : ∀ t x v, v ≠ 0 → 0 < A t x v v)
    (hAc : Continuous (fun p : ℝ × X => A p.1 p.2)) {a c : ℝ} :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ t ∈ Set.Icc a c, ∀ x v,
      Λ⁻¹ * G x v v ≤ A t x v v ∧ A t x v v ≤ Λ * G x v v := by
  classical
  by_cases hab : a ≤ c
  · by_cases hX : Nonempty X
    · let S : Set E := {v | ‖v‖ = 1}
      have hS : IsCompact S := by
        simpa [S, Metric.sphere, dist_eq_norm] using isCompact_sphere (0 : E) 1
      let : CompactSpace (Set.Icc a c) := isCompact_iff_compactSpace.mp isCompact_Icc
      let : CompactSpace S := isCompact_iff_compactSpace.mp hS
      let f : (Set.Icc a c) × X × S → ℝ := fun p =>
        A (p.1.1 : ℝ) p.2.1 p.2.2 p.2.2 / G p.2.1 p.2.2 p.2.2
      have hf : Continuous f := by
        have htx : Continuous (fun p : (Set.Icc a c) × X × S =>
            ((p.1.1 : ℝ), p.2.1)) :=
          (continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_snd)
        have hu : Continuous (fun p : (Set.Icc a c) × X × S =>
            (p.2.2 : E)) :=
          continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
        have hnum : Continuous (fun p : (Set.Icc a c) × X × S =>
            A (p.1.1 : ℝ) p.2.1 p.2.2 p.2.2) :=
          ((hAc.comp htx).clm_apply hu).clm_apply hu
        have hGx : Continuous (fun p : (Set.Icc a c) × X × S => G p.2.1) :=
          hGc.comp (continuous_fst.comp continuous_snd)
        have hden : Continuous (fun p : (Set.Icc a c) × X × S =>
            G p.2.1 p.2.2 p.2.2) :=
          (hGx.clm_apply hu).clm_apply hu
        refine hnum.div hden ?_
        intro p
        exact ne_of_gt (hG p.2.1 p.2.2 (by
          intro hv
          have h1 : (p.2.2 : E) ∈ S := p.2.2.property
          simp only [S, Set.mem_ofPred_eq] at h1
          rw [hv] at h1
          norm_num at h1))
      by_cases hne : S.Nonempty
      · obtain ⟨x₀⟩ := hX
        obtain ⟨u₀, hu₀⟩ := hne
        have hPne : (Set.univ : Set ((Set.Icc a c) × X × S)).Nonempty :=
          ⟨(⟨a, le_rfl, hab⟩, x₀, ⟨u₀, hu₀⟩), Set.mem_univ _⟩
        obtain ⟨pmin, -, hmin⟩ := isCompact_univ.exists_isMinOn hPne hf.continuousOn
        obtain ⟨pmax, -, hmax⟩ := isCompact_univ.exists_isMaxOn hPne hf.continuousOn
        let m : ℝ := f pmin
        let M : ℝ := f pmax
        have hmpos : 0 < m := by
          have hden : 0 < G pmin.2.1 pmin.2.2 pmin.2.2 := hG _ _ (by
            intro hv
            have h1 : (pmin.2.2 : E) ∈ S := pmin.2.2.property
            simp only [S, Set.mem_ofPred_eq] at h1
            rw [hv] at h1
            norm_num at h1)
          have hnum : 0 < A (pmin.1.1 : ℝ) pmin.2.1 pmin.2.2 pmin.2.2 := hA _ _ _ (by
            intro hv
            have h1 : (pmin.2.2 : E) ∈ S := pmin.2.2.property
            simp only [S, Set.mem_ofPred_eq] at h1
            rw [hv] at h1
            norm_num at h1)
          exact div_pos hnum hden
        let Λ : ℝ := max 1 (max M m⁻¹)
        have hΛ1 : 1 ≤ Λ := le_max_left _ _
        have hΛM : M ≤ Λ := le_trans (le_max_left _ _) (le_max_right _ _)
        have hΛm : m⁻¹ ≤ Λ := le_trans (le_max_right _ _) (le_max_right _ _)
        have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ1
        have hΛinv : Λ⁻¹ ≤ m := by
          rw [inv_le_comm₀ hΛpos hmpos]
          exact hΛm
        refine ⟨Λ, hΛ1, ?_⟩
        intro t ht x v
        by_cases hv : v = 0
        · subst v
          simp
        · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          let u : S := ⟨(‖v‖⁻¹ : ℝ) • v, by
            change ‖(‖v‖⁻¹ : ℝ) • v‖ = 1
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']⟩
          have hp : ((⟨t, ht⟩ : Set.Icc a c), x, u) ∈ Set.univ := Set.mem_univ _
          have hminu : m ≤ A t x u u / G x u u := by
            simpa [f, m] using hmin hp
          have hmaxu : A t x u u / G x u u ≤ M := by
            simpa [f, M] using hmax hp
          have hGpos : 0 < G x u u := hG x u (by
            intro hu
            have h1 : (u : E) ∈ S := u.property
            simp only [S, Set.mem_ofPred_eq] at h1
            rw [hu] at h1
            norm_num at h1)
          have hAu : m * G x u u ≤ A t x u u := by
            exact (le_div_iff₀ hGpos).mp hminu
          have hAu' : A t x u u ≤ M * G x u u := by
            exact (div_le_iff₀ hGpos).mp hmaxu
          have huval : (‖v‖ : ℝ) • (u : E) = v := by
            change (‖v‖ : ℝ) • ((‖v‖⁻¹ : ℝ) • v) = v
            rw [smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
          have hscaleA : A t x v v = (‖v‖ * ‖v‖) * A t x u u := by
            have h := congrArg (fun z => A t x z z) huval
            rw [← h]
            simp only [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
            ring
          have hscaleG : G x v v = (‖v‖ * ‖v‖) * G x u u := by
            have h := congrArg (fun z => G x z z) huval
            rw [← h]
            simp only [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
            ring
          have hsq : 0 ≤ ‖v‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
          constructor
          · rw [hscaleA, hscaleG]
            calc
              Λ⁻¹ * ((‖v‖ * ‖v‖) * G x u u) ≤ m * ((‖v‖ * ‖v‖) * G x u u) :=
                mul_le_mul_of_nonneg_right hΛinv (mul_nonneg hsq hGpos.le)
              _ = (‖v‖ * ‖v‖) * (m * G x u u) := by ring
              _ ≤ (‖v‖ * ‖v‖) * A t x u u := mul_le_mul_of_nonneg_left hAu hsq
          · rw [hscaleA, hscaleG]
            calc
              (‖v‖ * ‖v‖) * A t x u u ≤ (‖v‖ * ‖v‖) * (M * G x u u) :=
                mul_le_mul_of_nonneg_left hAu' hsq
              _ = M * ((‖v‖ * ‖v‖) * G x u u) := by ring
              _ ≤ Λ * ((‖v‖ * ‖v‖) * G x u u) :=
                mul_le_mul_of_nonneg_right hΛM (mul_nonneg hsq hGpos.le)
      · have hzero : ∀ v : E, v = 0 := by
          intro v
          by_contra hv
          have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          have : (‖v‖⁻¹ : ℝ) • v ∈ S := by
            simp only [S, Set.mem_ofPred_eq]
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
          exact hne ⟨_, this⟩
        refine ⟨1, le_rfl, ?_⟩
        intro t ht x v
        have hv : v = 0 := hzero v
        subst hv
        simp
    · have hEmpty : IsEmpty X := not_nonempty_iff.mp hX
      refine ⟨1, le_rfl, ?_⟩
      intro t ht x
      exact hEmpty.elim x
  · refine ⟨1, le_rfl, ?_⟩
    intro t ht
    exact absurd ht.1 (by linarith [not_le.mp hab, ht.2])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem exists_metric_equivalence_bound_of_chartGram_continuousOn
    [CompactSpace M] [T2Space M]
    (g : ℝ → SmoothRiemannianMetric I M) {a b c : ℝ}
    (hcb : c < b)
    (hcont : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ico a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧
      ∀ t ∈ Set.Icc a c, ∀ x : M, ∀ v : TangentSpace I x,
        Λ⁻¹ * (g a).inner x v v ≤ (g t).inner x v v ∧
          (g t).inner x v v ≤ Λ * (g a).inner x v v := by
  have hG : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
      (Set.Ico a b)
      (fun t x => DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (g t) x) := by
    apply DifferentialGeometry.Geometry.Metric.Family.metricTensorCont_of_chartGram (K := Set.Ico a b) g
    intro x₀ i j
    have hincl : Continuous
        (fun q : {t : ℝ // t ∈ Set.Ico a b} × M => ((q.1 : ℝ), q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hcomp : ContinuousOn
        ((fun p : ℝ × M =>
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j) ∘
          (fun q : {t : ℝ // t ∈ Set.Ico a b} × M => ((q.1 : ℝ), q.2)))
        {q : {t : ℝ // t ∈ Set.Ico a b} × M |
          q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet} :=
      (hcont x₀ i j).comp hincl.continuousOn (fun q hq => ⟨q.1.2, hq⟩)
    exact hcomp.congr fun _ _ => rfl
  have hK : Set.Icc a c ⊆ Set.Ico a b := by
    intro t ht
    exact ⟨ht.1, lt_of_le_of_lt ht.2 hcb⟩
  have hGt : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
      (Set.Icc a c)
      (fun t x => DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (g t) x) :=
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.mono (I := I) (M := M) hG hK
  exact DifferentialGeometry.Geometry.Metric.Family.exists_metric_equivalence_bound_on_compact_time
    (I := I) (M := M) g isCompact_Icc hGt (g a)
end DifferentialGeometry.Geometry.Metric
