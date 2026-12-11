module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Instances.Matrix
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Density

public section

noncomputable section

open Set Bundle Manifold Filter
open scoped Manifold ContDiff Matrix Topology

namespace DifferentialGeometry.Analysis.Integration.Measure

open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open DifferentialGeometry.Geometry.Metric.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem continuousWithinAt_paramDensity
    (g : ℝ → SmoothRiemannianMetric I M) {β : E × ℝ → M} {V : Set E} {K S : Set ℝ}
    {τ : ℝ → ℝ} {s₀ : ℝ} {w : E} {y₀ : M}
    (hmetric : ContinuousWithinAt (fun s : ℝ =>
      chartGramMatrix (g (τ s)) y₀ (β (w, s))) S s₀)
    (hβ : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I ∞ β (V ×ˢ K))
    (hV : IsOpen V) (hK : IsOpen K) (hw : w ∈ V) (hs₀ : s₀ ∈ K)
    (hbase : β (w, s₀) ∈ (trivializationAt E (TangentSpace I) y₀).baseSet) :
    ContinuousWithinAt (fun s => paramDensity (g (τ s)) (fun z => β (z, s)) w) S s₀ := by
  classical
  let Φ : E × ℝ → E := fun q => extChartAt I y₀ (β q)
  let O : Set (E × ℝ) := (V ×ˢ K) ∩ β ⁻¹' (chartAt H y₀).source
  have hO : IsOpen O := hβ.continuousOn.isOpen_inter_preimage (hV.prod hK)
    (chartAt H y₀).open_source
  have hbase_src : β (w, s₀) ∈ (chartAt H y₀).source := by
    have h := hbase
    rwa [TangentBundle.trivializationAt_baseSet] at h
  have hws : (w, s₀) ∈ O := ⟨⟨hw, hs₀⟩, hbase_src⟩
  have hβ' : ContMDiffOn 𝓘(ℝ, E × ℝ) I ∞ β (V ×ˢ K) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hβ
  have hΦ : ContDiffOn ℝ ∞ Φ O := by
    have h1 : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ Φ O :=
      (contMDiffOn_extChartAt (I := I) (x := y₀) (n := ∞)).comp
        (hβ'.mono inter_subset_left) fun q hq => hq.2
    exact contMDiffOn_iff_contDiffOn.1 h1
  have hΦd : ContinuousOn (fderiv ℝ Φ) O := hΦ.continuousOn_fderiv_of_isOpen hO (by simp)
  let inlL : (E × ℝ →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) E).flip
      (ContinuousLinearMap.inl ℝ E ℝ)
  have hpair : Continuous fun s : ℝ => ((w, s) : E × ℝ) := by fun_prop
  have hDc : ContinuousAt (fun s : ℝ => |(inlL (fderiv ℝ Φ (w, s))).det|) s₀ := by
    have h1 : ContinuousAt (fun s : ℝ => fderiv ℝ Φ (w, s)) s₀ :=
      (hΦd.continuousAt (hO.mem_nhds hws)).comp hpair.continuousAt
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      (inlL.continuous.continuousAt.comp h1)).abs
  have hβw : ContinuousAt (fun s : ℝ => β (w, s)) s₀ :=
    (hβ.continuousOn.continuousAt ((hV.prod hK).mem_nhds ⟨hw, hs₀⟩)).comp hpair.continuousAt
  have hchartc : ContinuousWithinAt (fun s : ℝ =>
      Real.sqrt (chartGramMatrix (g (τ s)) y₀ (β (w, s))).det) S s₀ :=
    Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
      ((continuous_id.matrix_det (X := Matrix (Fin (Module.finrank ℝ E))
        (Fin (Module.finrank ℝ E)) ℝ)).continuousAt.comp_continuousWithinAt hmetric)
  have hbase' : ∀ᶠ s in 𝓝 s₀,
      β (w, s) ∈ (trivializationAt E (TangentSpace I) y₀).baseSet :=
    hβw.preimage_mem_nhds ((trivializationAt E (TangentSpace I) y₀).open_baseSet.mem_nhds hbase)
  have hws' : ∀ᶠ s in 𝓝 s₀, (w, s) ∈ O := by
    filter_upwards [hK.mem_nhds hs₀, hβw.preimage_mem_nhds
      ((chartAt H y₀).open_source.mem_nhds hbase_src)] with s hsK hssrc
    exact ⟨⟨hw, hsK⟩, hssrc⟩
  have hev : (fun s => paramDensity (g (τ s)) (fun z => β (z, s)) w) =ᶠ[𝓝 s₀]
      (fun s => |(inlL (fderiv ℝ Φ (w, s))).det| *
        Real.sqrt (chartGramMatrix (g (τ s)) y₀ (β (w, s))).det) := by
    filter_upwards [hbase', hws'] with s hbs hOs
    have hmd : MDifferentiableAt 𝓘(ℝ, E) I (fun z => β (z, s)) w :=
      (((hβ.contMDiffAt ((hV.prod hK).mem_nhds hOs.1)).comp w
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp))
    have hfd : fderiv ℝ (fun z : E => extChartAt I y₀ (β (z, s))) w =
        inlL (fderiv ℝ Φ (w, s)) := by
      have hdiff : DifferentiableAt ℝ Φ (w, s) :=
        (hΦ.contDiffAt (hO.mem_nhds hOs)).differentiableAt (by simp)
      exact (hdiff.hasFDerivAt.comp w (hasFDerivAt_prodMk_left (𝕜 := ℝ) w s)).fderiv
    rw [paramDensity_eq_abs_det_mul_chartDensity_of_mdifferentiableAt (I := I) (g (τ s))
      (fun z => β (z, s)) hmd y₀ hbs, hfd]
    rfl
  exact ((hDc.continuousWithinAt.mul hchartc)).congr_of_eventuallyEq
    (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds

end DifferentialGeometry.Analysis.Integration.Measure
