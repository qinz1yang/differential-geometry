module

public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaFormula

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry Manifold MeasureTheory Set Bundle
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Analysis.Integration.Measure.Riemannian

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [T2Space M]
  [IsManifold J ∞ N] in
private theorem mfderiv_apply_symm_comp (ψ : M ≃ₘ⟮I, J⟯ N) (f : X → N) (x : X)
    (a : TangentSpace I' x) :
    mfderiv I J ψ ((ψ.symm ∘ f) x) (mfderiv I' I (ψ.symm ∘ f) x a) = mfderiv I' J f x a := by
  by_cases hd : MDifferentiableAt I' I (ψ.symm ∘ f) x
  · have hc := mfderiv_comp x (ψ.contMDiff.mdifferentiableAt (by simp)) hd
    have hfun : (ψ : M → N) ∘ (ψ.symm ∘ f) = f := by
      funext y
      simp
    rw [hfun] at hc
    rw [hc]
    rfl
  · have hf : ¬ MDifferentiableAt I' J f x := fun h =>
      hd ((ψ.symm.contMDiff.mdifferentiableAt (by simp)).comp x h)
    rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hf]
    simp only [zero_apply, map_zero]
    rfl

omit [FiniteDimensional ℝ F] in
private theorem localPullInner_pullbackMetricCross_symm_comp (g : SmoothRiemannianMetric J N)
    (ψ : M ≃ₘ⟮I, J⟯ N) (f : X → N) (x : X) :
    localPullInner (I := I') (J := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ) (ψ.symm ∘ f) x =
      localPullInner (I := I') (J := J) g f x := by
  ext a b
  rw [localPullInner_apply, localPullInner_apply, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
    mfderiv_apply_symm_comp, mfderiv_apply_symm_comp]
  have hx : ψ ((ψ.symm ∘ f) x) = f x := by simp
  rw [hx]

end Generic

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E H₀}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] [T2Space M₀]
  [SigmaCompactSpace M₀]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

private local instance measurableModelSpace : MeasurableSpace E := borel E
private local instance borelModelSpace : BorelSpace E := ⟨rfl⟩
private local instance measurableSource : MeasurableSpace M₀ := borel M₀
private local instance borelSource : BorelSpace M₀ := ⟨rfl⟩
local instance borelMeasurableSpace : MeasurableSpace M := borel M
private local instance borelTarget : BorelSpace M := ⟨rfl⟩

private theorem riemannianVolumeMeasure_preimage_patch (g : SmoothRiemannianMetric I M)
    (ψ : M₀ ≃ₘ⟮I₀, I⟯ M) (α : M) {B : Set M} (hB : MeasurableSet B)
    (hBs : B ⊆ (chartAt H α).source ∩ I.interior M) :
    riemannianVolumeMeasure I₀ M₀ (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ) (ψ ⁻¹' B) =
      riemannianVolumeMeasure I M g B := by
  have hUo : IsOpen (interior (extChartAt I α).target) := isOpen_interior
  have hUt : interior (extChartAt I α).target ⊆ (extChartAt I α).target := interior_subset
  have hf : ContMDiffOn 𝓘(ℝ, E) I 1 (extChartAt I α).symm (interior (extChartAt I α).target) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) α).mono hUt).of_le (by exact_mod_cast le_top)
  obtain ⟨K, hKdef⟩ : ∃ K : Set E, K = interior (extChartAt I α).target ∩
      (extChartAt I α).symm ⁻¹' B := ⟨_, rfl⟩
  have hK : MeasurableSet K := by
    rw [hKdef, ← Subtype.image_preimage_coe]
    exact hUo.measurableSet.subtype_image (hf.continuousOn.domRestrict.measurable hB)
  have hKU : K ⊆ interior (extChartAt I α).target := hKdef ▸ inter_subset_left
  have hinj : InjOn (extChartAt I α).symm K := (extChartAt I α).symm.injOn.mono (hKU.trans hUt)
  have himg : (extChartAt I α).symm '' K = B := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hKdef] at hz
      exact hz.2
    · intro hx
      obtain ⟨hxs, hxi⟩ := hBs hx
      have hxs' : x ∈ (extChartAt I α).source := by rwa [extChartAt_source]
      refine ⟨extChartAt I α x, ?_, (extChartAt I α).left_inv hxs'⟩
      rw [hKdef]
      refine ⟨(I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H α)
        hxs).mp hxi, ?_⟩
      change (extChartAt I α).symm (extChartAt I α x) ∈ B
      rw [(extChartAt I α).left_inv hxs']
      exact hx
  have hf₀ : ContMDiffOn 𝓘(ℝ, E) I₀ 1 (ψ.symm ∘ (extChartAt I α).symm)
      (interior (extChartAt I α).target) :=
    (ψ.symm.contMDiff.of_le (by exact_mod_cast le_top)).comp_contMDiffOn hf
  have hinj₀ : InjOn (ψ.symm ∘ (extChartAt I α).symm) K := ψ.symm.injective.comp_injOn hinj
  have himg₀ : (ψ.symm ∘ (extChartAt I α).symm) '' K = ψ ⁻¹' B := by
    rw [image_comp, himg]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, Diffeomorph.apply_symm_apply] using hy
    · intro hx
      exact ⟨ψ x, hx, ψ.symm_apply_apply x⟩
  have hparam : Parametric.paramDensity (I := I₀) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ)
        (ψ.symm ∘ (extChartAt I α).symm) =
      Parametric.paramDensity (I := I) g (extChartAt I α).symm := by
    funext w
    have hG : Parametric.paramGramMatrix (I := I₀) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ)
          (ψ.symm ∘ (extChartAt I α).symm) w =
        Parametric.paramGramMatrix (I := I) g (extChartAt I α).symm w := by
      ext i j
      have h := congrArg (fun L : TangentSpace 𝓘(ℝ, E) w →L[ℝ] TangentSpace 𝓘(ℝ, E) w →L[ℝ] ℝ =>
        L (Multilinear.Coordinates.chartModelBasis E i) (Multilinear.Coordinates.chartModelBasis E j))
        (localPullInner_pullbackMetricCross_symm_comp (I' := 𝓘(ℝ, E)) g ψ
          (extChartAt I α).symm w)
      rw [Parametric.paramGramMatrix_apply, Parametric.paramGramMatrix_apply]
      exact h
    rw [Parametric.paramDensity_apply, Parametric.paramDensity_apply, hG]
  have h1 := Parametric.riemannianVolumeMeasure_image_eq g hUo hK hKU hf hinj
  have h2 := Parametric.riemannianVolumeMeasure_image_eq (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ) hUo hK hKU
    hf₀ hinj₀
  rw [himg] at h1
  rw [himg₀, hparam] at h2
  rw [h1, h2]

theorem map_riemannianVolumeMeasure_pullbackMetricCross
    (g : SmoothRiemannianMetric I M) (ψ : M₀ ≃ₘ⟮I₀, I⟯ M)
    (hM : riemannianVolumeMeasure I M g (I.boundary M) = 0)
    (hM₀ : riemannianVolumeMeasure I₀ M₀ (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ)
      (I₀.boundary M₀) = 0) :
    Measure.map ψ (riemannianVolumeMeasure I₀ M₀
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ)) = riemannianVolumeMeasure I M g := by
  let μ₀ : Measure M₀ := riemannianVolumeMeasure I₀ M₀
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ)
  let μ : Measure M := riemannianVolumeMeasure I M g
  change Measure.map ψ μ₀ = μ
  obtain ⟨S, hSc, hS⟩ : ∃ S : Set M, S.Countable ∧
      ⋃ x ∈ S, (chartAt H x).source = univ :=
    countable_cover_nhds_of_sigmaCompact (fun x => chart_source_mem_nhds H x)
  have : Countable S := hSc.to_subtype
  refine Measure.ext_of_iUnion_eq_univ (s := fun o : Option S =>
    o.elim (I.boundary M)
      (fun α => (chartAt H α.1).source ∩ I.interior M)) ?_ ?_
  · refine eq_univ_of_forall fun x => ?_
    rcases I.isInteriorPoint_or_isBoundaryPoint x with hx | hx
    · have hxS : x ∈ ⋃ α ∈ S, (chartAt H α).source := hS ▸ mem_univ x
      obtain ⟨α, hα, hxα⟩ : ∃ α ∈ S, x ∈ (chartAt H α).source := by
        simpa only [mem_iUnion, exists_prop] using hxS
      exact mem_iUnion.mpr ⟨some ⟨α, hα⟩, hxα, hx⟩
    · exact mem_iUnion.mpr ⟨none, hx⟩
  · rintro (_ | α)
    · have hb : MeasurableSet (I.boundary M) :=
        (I.isClosed_boundary (by simp : (∞ : WithTop ℕ∞) ≠ 0)).measurableSet
      change (Measure.map ψ μ₀).restrict (I.boundary M) = μ.restrict (I.boundary M)
      have htarget : μ (I.boundary M) = 0 := hM
      have hsource : Measure.map ψ μ₀ (I.boundary M) = 0 := by
        rw [Measure.map_apply ψ.continuous.measurable hb, ψ.preimage_boundary (by simp)]
        exact hM₀
      exact (Measure.restrict_eq_zero.mpr hsource).trans
        (Measure.restrict_eq_zero.mpr htarget).symm
    · apply Measure.ext
      intro B hB
      have hs : MeasurableSet ((chartAt H α.1).source ∩ I.interior M) :=
        ((chartAt H α.1).open_source.inter
          (I.isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0))).measurableSet
      change (Measure.map ψ μ₀).restrict ((chartAt H α.1).source ∩ I.interior M) B =
        μ.restrict ((chartAt H α.1).source ∩ I.interior M) B
      rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
        Measure.map_apply ψ.continuous.measurable (hB.inter hs)]
      exact riemannianVolumeMeasure_preimage_patch g ψ α.1 (hB.inter hs) inter_subset_right

end Volume

end DifferentialGeometry.Analysis.Integration.Measure.Riemannian
