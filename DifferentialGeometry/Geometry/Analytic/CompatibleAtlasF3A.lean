import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Geometry.Manifold.Instances.Sphere
import DifferentialGeometry.Geometry.Metric.Basic

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Analytic

section Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M]

structure IsAnalyticCompatibleAtlas_F3A (P : Set M) (𝒜 : Set (OpenPartialHomeomorph M E)) :
    Prop where
  mem_maximalAtlas : ∀ e ∈ 𝒜, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M
  subset_iUnion_source : P ⊆ ⋃ e ∈ 𝒜, e.source
  analyticOn_transition : ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜,
    AnalyticOn ℝ (e' ∘ e.symm) (e '' (P ∩ e.source ∩ e'.source))

theorem isAnalyticCompatibleAtlas_F3A_iff {P : Set M} {𝒜 : Set (OpenPartialHomeomorph M E)} :
    IsAnalyticCompatibleAtlas_F3A P 𝒜 ↔
      (∀ e ∈ 𝒜, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) ∧ (P ⊆ ⋃ e ∈ 𝒜, e.source) ∧
        ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, AnalyticOn ℝ (e' ∘ e.symm) (e '' (P ∩ e.source ∩ e'.source)) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

namespace IsAnalyticCompatibleAtlas_F3A

variable {P Q : Set M} {𝒜 𝒜' : Set (OpenPartialHomeomorph M E)}

theorem exists_mem_source (h : IsAnalyticCompatibleAtlas_F3A P 𝒜) {x : M} (hx : x ∈ P) :
    ∃ e ∈ 𝒜, x ∈ e.source := by
  simpa only [mem_iUnion, exists_prop] using h.subset_iUnion_source hx

theorem mono_atlas (h : IsAnalyticCompatibleAtlas_F3A P 𝒜) (hsub : 𝒜' ⊆ 𝒜)
    (hcov : P ⊆ ⋃ e ∈ 𝒜', e.source) : IsAnalyticCompatibleAtlas_F3A P 𝒜' where
  mem_maximalAtlas e he := h.mem_maximalAtlas e (hsub he)
  subset_iUnion_source := hcov
  analyticOn_transition e he e' he' := h.analyticOn_transition e (hsub he) e' (hsub he')

theorem mono_set (h : IsAnalyticCompatibleAtlas_F3A P 𝒜) (hQ : Q ⊆ P) :
    IsAnalyticCompatibleAtlas_F3A Q 𝒜 where
  mem_maximalAtlas := h.mem_maximalAtlas
  subset_iUnion_source := hQ.trans h.subset_iUnion_source
  analyticOn_transition e he e' he' :=
    (h.analyticOn_transition e he e' he').mono
      (image_mono (inter_subset_inter_left _ (inter_subset_inter_left _ hQ)))

theorem analyticOnNhd_transition (h : IsAnalyticCompatibleAtlas_F3A P 𝒜) (hP : IsOpen P)
    {e e' : OpenPartialHomeomorph M E} (he : e ∈ 𝒜) (he' : e' ∈ 𝒜) :
    AnalyticOnNhd ℝ (e' ∘ e.symm) (e '' (P ∩ e.source ∩ e'.source)) := by
  have hopen : IsOpen (e '' (P ∩ e.source ∩ e'.source)) :=
    e.isOpen_image_of_subset_source ((hP.inter e.open_source).inter e'.open_source)
      (inter_subset_left.trans inter_subset_right)
  exact hopen.analyticOn_iff_analyticOnNhd.mp (h.analyticOn_transition e he e' he')

theorem analyticAt_transition (h : IsAnalyticCompatibleAtlas_F3A P 𝒜) (hP : IsOpen P)
    {e e' : OpenPartialHomeomorph M E} (he : e ∈ 𝒜) (he' : e' ∈ 𝒜) {x : M} (hx : x ∈ P)
    (hxe : x ∈ e.source) (hxe' : x ∈ e'.source) : AnalyticAt ℝ (e' ∘ e.symm) (e x) :=
  h.analyticOnNhd_transition hP he he' (e x) ⟨x, ⟨⟨hx, hxe⟩, hxe'⟩, rfl⟩

theorem analyticOn_transition_of_source_subset (h : IsAnalyticCompatibleAtlas_F3A P 𝒜)
    {e e' : OpenPartialHomeomorph M E} (he : e ∈ 𝒜) (he' : e' ∈ 𝒜) (hsrc : e.source ⊆ P) :
    AnalyticOn ℝ (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source) := by
  have hset : e '' (P ∩ e.source ∩ e'.source) = e.target ∩ e.symm ⁻¹' e'.source := by
    rw [inter_assoc, inter_eq_right.mpr (inter_subset_left.trans hsrc), e.image_source_inter_eq']
  rw [← hset]
  exact h.analyticOn_transition e he e' he'

end IsAnalyticCompatibleAtlas_F3A

def restrOpenAtlas_F3A (𝒜 : Set (OpenPartialHomeomorph M E)) (U : Set M) :
    Set (OpenPartialHomeomorph M E) :=
  (fun e => e.restr U) '' 𝒜

omit [NormedSpace ℝ E] [ChartedSpace E M] in
theorem source_subset_of_mem_restrOpenAtlas_F3A {𝒜 : Set (OpenPartialHomeomorph M E)}
    {U : Set M} (hU : IsOpen U) {e : OpenPartialHomeomorph M E}
    (he : e ∈ restrOpenAtlas_F3A 𝒜 U) : e.source ⊆ U := by
  obtain ⟨e₀, -, rfl⟩ := he
  rw [e₀.restr_source' U hU]
  exact inter_subset_right

theorem IsAnalyticCompatibleAtlas_F3A.restrOpen {P U : Set M}
    {𝒜 : Set (OpenPartialHomeomorph M E)} (h : IsAnalyticCompatibleAtlas_F3A P 𝒜)
    (hU : IsOpen U) : IsAnalyticCompatibleAtlas_F3A (P ∩ U) (restrOpenAtlas_F3A 𝒜 U) where
  mem_maximalAtlas := by
    rintro _ ⟨e, he, rfl⟩
    exact restr_mem_maximalAtlas _ (h.mem_maximalAtlas e he) hU
  subset_iUnion_source := by
    rintro x ⟨hxP, hxU⟩
    obtain ⟨e, he, hxe⟩ := h.exists_mem_source hxP
    refine mem_iUnion₂.mpr ⟨e.restr U, ⟨e, he, rfl⟩, ?_⟩
    rw [e.restr_source' U hU]
    exact ⟨hxe, hxU⟩
  analyticOn_transition := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    refine (h.analyticOn_transition e he e' he').mono ?_
    rintro _ ⟨x, ⟨⟨⟨hxP, -⟩, hxe⟩, hxe'⟩, rfl⟩
    rw [e.restr_source' U hU] at hxe
    rw [e'.restr_source' U hU] at hxe'
    exact ⟨x, ⟨⟨hxP, hxe.1⟩, hxe'.1⟩, rfl⟩

theorem IsAnalyticCompatibleAtlas_F3A.restrOpen_self {P : Set M}
    {𝒜 : Set (OpenPartialHomeomorph M E)} (h : IsAnalyticCompatibleAtlas_F3A P 𝒜)
    (hP : IsOpen P) :
    IsAnalyticCompatibleAtlas_F3A P (restrOpenAtlas_F3A 𝒜 P) ∧
      ∀ e ∈ restrOpenAtlas_F3A 𝒜 P, ∀ e' ∈ restrOpenAtlas_F3A 𝒜 P,
        AnalyticOn ℝ (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source) := by
  have h' : IsAnalyticCompatibleAtlas_F3A P (restrOpenAtlas_F3A 𝒜 P) := by
    simpa only [inter_self] using h.restrOpen hP
  exact ⟨h', fun e he e' he' => h'.analyticOn_transition_of_source_subset he he'
    (source_subset_of_mem_restrOpenAtlas_F3A hP he)⟩

theorem analyticOn_transition_of_mem_maximalAtlas_omega_F3A {e e' : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ω M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ω M) :
    AnalyticOn ℝ (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source) := by
  have hc := IsManifold.compatible_of_mem_maximalAtlas he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hc
  have h1 := hc.1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, preimage_id_eq, id_eq, inter_univ, Function.id_comp, Function.comp_id,
    OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.coe_trans] at h1
  exact h1.analyticOn

variable (M) in
theorem isAnalyticCompatibleAtlas_maximalAtlas_omega_F3A [IsManifold 𝓘(ℝ, E) ω M] (P : Set M) :
    IsAnalyticCompatibleAtlas_F3A P (IsManifold.maximalAtlas 𝓘(ℝ, E) ω M) where
  mem_maximalAtlas _ he := IsManifold.maximalAtlas_subset_of_le le_top he
  subset_iUnion_source x _ :=
    mem_iUnion₂.mpr ⟨chartAt E x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x⟩
  analyticOn_transition e he e' he' :=
    (analyticOn_transition_of_mem_maximalAtlas_omega_F3A he he').mono (by
      rintro _ ⟨x, ⟨⟨-, hxe⟩, hxe'⟩, rfl⟩
      exact ⟨e.map_source hxe, by simpa only [mem_preimage, e.left_inv hxe] using hxe'⟩)

variable (M) in
theorem isAnalyticCompatibleAtlas_atlas_omega_F3A [IsManifold 𝓘(ℝ, E) ω M] (P : Set M) :
    IsAnalyticCompatibleAtlas_F3A P (atlas E M) :=
  (isAnalyticCompatibleAtlas_maximalAtlas_omega_F3A M P).mono_atlas
    IsManifold.subset_maximalAtlas fun x _ =>
      mem_iUnion₂.mpr ⟨chartAt E x, chart_mem_atlas E x, mem_chart_source E x⟩

theorem isManifold_omega_of_isAnalyticCompatibleAtlas_F3A
    (h : IsAnalyticCompatibleAtlas_F3A (univ : Set M) (atlas E M)) :
    IsManifold 𝓘(ℝ, E) ω M := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have hset : e '' (univ ∩ e.source ∩ e'.source) = e.target ∩ e.symm ⁻¹' e'.source := by
    rw [univ_inter, e.image_source_inter_eq']
  have ha := h.analyticOn_transition e he e' he'
  rw [hset] at ha
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
    e.isOpen_inter_preimage_symm e'.open_source
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id_eq,
    inter_univ, Function.id_comp, Function.comp_id, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.coe_trans]
  exact ha.contDiffOn hopen.uniqueDiffOn

theorem isManifold_omega_iff_isAnalyticCompatibleAtlas_F3A :
    IsManifold 𝓘(ℝ, E) ω M ↔ IsAnalyticCompatibleAtlas_F3A (univ : Set M) (atlas E M) :=
  ⟨fun _ => isAnalyticCompatibleAtlas_atlas_omega_F3A M univ,
    isManifold_omega_of_isAnalyticCompatibleAtlas_F3A⟩

end Atlas

section Metric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M]

def IsAnalyticFunOn_F3A {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (𝒜 : Set (OpenPartialHomeomorph M E)) (P : Set M) (f : M → F) : Prop :=
  ∀ e ∈ 𝒜, AnalyticOn ℝ (f ∘ e.symm) (e '' (P ∩ e.source))

variable [IsManifold 𝓘(ℝ, E) ∞ M]

def metricCoeff_F3A (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (e : OpenPartialHomeomorph M E)
    (ξ η : E) (y : E) : ℝ :=
  G.inner (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y η)

def IsAnalyticMetricOn_F3A (𝒜 : Set (OpenPartialHomeomorph M E)) (P : Set M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ e ∈ 𝒜, ∀ ξ η : E, AnalyticOn ℝ (metricCoeff_F3A G e ξ η) (e '' (P ∩ e.source))

def MetricTendstoCInftyOn_F3A (Gn : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (C : Set M) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, ∀ C' : Set E, IsCompact C' →
    C' ⊆ e.target ∩ e.symm ⁻¹' C → ∀ (k : ℕ) (ξ η : E),
      TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (metricCoeff_F3A (Gn n) e ξ η))
        (iteratedFDeriv ℝ k (metricCoeff_F3A G e ξ η)) atTop C'

theorem IsAnalyticMetricOn_F3A.mono_atlas {𝒜 𝒜' : Set (OpenPartialHomeomorph M E)} {P : Set M}
    {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} (h : IsAnalyticMetricOn_F3A 𝒜 P G) (hsub : 𝒜' ⊆ 𝒜) :
    IsAnalyticMetricOn_F3A 𝒜' P G :=
  fun e he => h e (hsub he)

theorem IsAnalyticMetricOn_F3A.mono_set {𝒜 : Set (OpenPartialHomeomorph M E)} {P Q : Set M}
    {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} (h : IsAnalyticMetricOn_F3A 𝒜 P G) (hQ : Q ⊆ P) :
    IsAnalyticMetricOn_F3A 𝒜 Q G :=
  fun e he ξ η => (h e he ξ η).mono (image_mono (inter_subset_inter_left _ hQ))

theorem MetricTendstoCInftyOn_F3A.mono {Gn : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} {C D : Set M} (h : MetricTendstoCInftyOn_F3A Gn G C)
    (hD : D ⊆ C) : MetricTendstoCInftyOn_F3A Gn G D :=
  fun e he C' hC' hsub k ξ η =>
    h e he C' hC' (hsub.trans (inter_subset_inter_right _ (preimage_mono hD))) k ξ η

theorem metricTendstoCInftyOn_const_F3A (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (C : Set M) :
    MetricTendstoCInftyOn_F3A (fun _ => G) G C :=
  fun _ _ _ _ _ _ _ _ _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu

end Metric

end DifferentialGeometry.Geometry.Analytic
