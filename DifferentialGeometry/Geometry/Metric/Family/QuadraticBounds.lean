module

public import DifferentialGeometry.Geometry.Metric.Family.Basic

public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_tensor_quadratic_bound_on_compact
    [T2Space M]
    (g : ℝ → SmoothRiemannianMetric I M)
    (A : (t : ℝ) → (x : M) → TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2 x)
    {J : Set ℝ} (hJ : IsCompact J) {K : Set M} (hK : IsCompact K)
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (g t) x))
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ J, ∀ x ∈ K, ∀ v : TangentSpace I x,
      |tensorQuadraticForm (I := I) (M := M) (A t x) v| ≤ C * (g t).inner x v v := by
  let U := MetricUnitTangent (I := I) (M := M) (g 0)
  let S : Set U := {p | MetricUnitTangent.base (I := I) (M := M) p ∈ K}
  have hS : IsCompact S := metricUnitOn_compact (I := I) (g 0) hK
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let f : J × U → ℝ := fun p => |tensorQuadraticForm (I := I) (M := M) (A p.1.1 p.2.1.proj) p.2.1.2|
  let q : J × U → ℝ := fun p => (g p.1.1).inner p.2.1.proj p.2.1.2 p.2.1.2
  have hpull : Continuous (fun p : J × U => (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hf : Continuous f := by
    exact ((tensor0SFamily_quadCont (I := I) (M := M) hA).comp hpull).abs
  have hq : Continuous q := by
    have hcont := (tensor0SFamily_quadCont (I := I) (M := M) hg).comp hpull
    simpa only [q, tensorQuadraticForm, Connection.MetricCompatibility.Tensor.metricTensorField_apply, Function.comp_def] using hcont
  have hqpos (p : J × U) : 0 < q p := by
    apply (g p.1.1).pos
    intro hv
    have hunit := p.2.2
    rw [hv] at hunit
    simp at hunit
  have hratio : Continuous (fun p : J × U => f p / q p) :=
    hf.div hq (fun p => (hqpos p).ne')
  have hsource : IsCompact ((univ : Set J) ×ˢ S) := isCompact_univ.prod hS
  obtain ⟨B, hB⟩ := hsource.bddAbove_image hratio.continuousOn
  let C : ℝ := max B 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro t ht x hx v
  by_cases hv : v = 0
  · subst v
    have hzero : tensorQuadraticForm (I := I) (M := M) (A t x) (0 : TangentSpace I x) = 0 := by
      with_unfolding_all exact (A t x).map_coord_zero (0 : Fin 2) rfl
    simp only [hzero, abs_zero, map_zero, mul_zero, le_refl]
  have hvpos : 0 < (g 0).inner x v v := (g 0).pos x v hv
  let s : ℝ := Real.sqrt ((g 0).inner x v v)
  have hspos : 0 < s := Real.sqrt_pos.mpr hvpos
  have hsne : s ≠ 0 := hspos.ne'
  have hss : s * s = (g 0).inner x v v := by
    simpa only [s, sq] using Real.sq_sqrt hvpos.le
  have hunit : (g 0).inner x (s⁻¹ • v) (s⁻¹ • v) = 1 := by
    rw [metric_smul2]
    field_simp [hsne]
    linarith [hss]
  let p : U := ⟨(⟨x, s⁻¹ • v⟩ : TangentBundle I M), hunit⟩
  let z : J × U := (⟨t, ht⟩, p)
  have hz : z ∈ (univ : Set J) ×ˢ S := ⟨mem_univ _, hx⟩
  have hratioBound : f z / q z ≤ C :=
    (hB (mem_image_of_mem (fun z => f z / q z) hz)).trans (le_max_left _ _)
  have hbound := (div_le_iff₀ (hqpos z)).1 hratioBound
  have hfz : f z = (s⁻¹ * s⁻¹) * |tensorQuadraticForm (I := I) (M := M) (A t x) v| := by
    dsimp [f, z, p]
    rw [tensor02_smul2, abs_mul, abs_of_nonneg (mul_self_nonneg _)]
  have hqz : q z = s⁻¹ * s⁻¹ * (g t).inner x v v := metric_smul2 (g t) s⁻¹ v
  rw [hfz, hqz] at hbound
  have hm := mul_le_mul_of_nonneg_right hbound (mul_self_nonneg s)
  have hleft : (s⁻¹ * s⁻¹ * |tensorQuadraticForm (I := I) (M := M) (A t x) v|) * (s * s) =
      |tensorQuadraticForm (I := I) (M := M) (A t x) v| := by field_simp
  have hright : (C * (s⁻¹ * s⁻¹ * (g t).inner x v v)) * (s * s) =
      C * (g t).inner x v v := by field_simp
  rwa [hleft, hright] at hm

end DifferentialGeometry.Geometry.Metric.Family

end

set_option autoImplicit false
noncomputable section
open Set Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metric_lower_on_compact_time
    (G : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsCompact J)
    {K : Set M} (hK : IsCompact K) (gRef : SmoothRiemannianMetric I M)
    (hquad : Continuous (metricTimeBundleQuad G J)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ J, ∀ x ∈ K, ∀ v : TangentSpace I x,
      c * gRef.inner x v v ≤ (G t).inner x v v := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let U : Set (MetricUnitTangent gRef) := {p | MetricUnitTangent.base p ∈ K}
  let B : Set (J × MetricUnitTangent gRef) := univ ×ˢ U
  let F := metricUnitTimeSlabRefQuad G J gRef
  have hF : Continuous F := metricUnitTimeSlabRefQuad_cont_of_bundle G J gRef hquad
  have hB : IsCompact B := isCompact_univ.prod (metricUnitOn_compact gRef hK)
  have hnormalize (t : ℝ) (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
      ∃ p : MetricUnitTangent gRef,
        MetricUnitTangent.base p = x ∧
        (G t).inner x v v = gRef.inner x v v *
          (G t).inner (MetricUnitTangent.base p) (MetricUnitTangent.vec p) (MetricUnitTangent.vec p) := by
    let s := Real.sqrt (gRef.inner x v v)
    have hs : 0 < s := Real.sqrt_pos.mpr (gRef.pos x v hv)
    have hss : s * s = gRef.inner x v v := by
      simpa only [s, sq] using Real.sq_sqrt (gRef.pos x v hv).le
    have hunit : gRef.inner x (s⁻¹ • v) (s⁻¹ • v) = 1 := by
      rw [metric_smul2, ← hss]
      field_simp [hs.ne']
    refine ⟨⟨(⟨x, s⁻¹ • v⟩ : TangentBundle I M), hunit⟩, rfl, ?_⟩
    change (G t).inner x v v = gRef.inner x v v * (G t).inner x (s⁻¹ • v) (s⁻¹ • v)
    rw [metric_smul2, ← hss]
    field_simp [hs.ne']
  by_cases hne : B.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hB.exists_isMinOn hne hF.continuousOn
    refine ⟨F p, metricUnitTimeSlabRefQuad_pos G J gRef p, ?_⟩
    intro t ht x hx v
    by_cases hv : v = 0
    · subst v
      simp
    obtain ⟨q, hqx, hq⟩ := hnormalize t x v hv
    have hqB : ((⟨t, ht⟩ : J), q) ∈ B := by
      exact ⟨mem_univ _, by change MetricUnitTangent.base q ∈ K; rw [hqx]; exact hx⟩
    have hminq := hmin hqB
    change F p ≤ (G t).inner (MetricUnitTangent.base q) (MetricUnitTangent.vec q) (MetricUnitTangent.vec q) at hminq
    have hh := mul_le_mul_of_nonneg_left hminq (gRef.pos x v hv).le
    rw [← hq] at hh
    simpa only [mul_comm] using hh
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t ht x hx v
    by_cases hv : v = 0
    · subst v
      simp
    obtain ⟨q, hqx, _⟩ := hnormalize t x v hv
    exact False.elim (hne ⟨((⟨t, ht⟩ : J), q), mem_univ _, by
      change MetricUnitTangent.base q ∈ K
      rw [hqx]
      exact hx⟩)

theorem Geometry.Metric.Family.MetricFamilySmoothOn.metric_lower_on_compact_time
    {D : Analysis.TimeInterval.RealTimeInterval} {G : ℝ → SmoothRiemannianMetric I M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G)
    {J : Set ℝ} (hJ : IsCompact J) (hJD : J ⊆ D.carrier)
    {K : Set M} (hK : IsCompact K) (gRef : SmoothRiemannianMetric I M) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ J, ∀ x ∈ K, ∀ v : TangentSpace I x,
      c * gRef.inner x v v ≤ (G t).inner x v v :=
  DifferentialGeometry.metric_lower_on_compact_time G hJ hK gRef
    (DifferentialGeometry.Geometry.Metric.Family.metricTimeBundleQuad_cont_of_metricFamilySmoothOn G hG hJD)

end DifferentialGeometry
