module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.SmoothInequality
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Derivative.SobolevNorm
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Subcritical
public import DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.Defs
public import DifferentialGeometry.Geometry.Coordinates.ChartExtension

@[expose] public section

section ChartExtension

noncomputable section

open MeasureTheory Set Filter Topology Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary.Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem contDiff_chartSmoothExt_of_tsupport_subset_interior
    [CompactSpace M] (α : M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hsrc : tsupport f ⊆ (chartAt H α).source)
    (hint : tsupport f ⊆ I.interior M) :
    ContDiff ℝ ∞ (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α f) := by
  classical
  set K : Set EuclN :=
    toEuclidean '' (extChartAt I α '' tsupport f) with hK_def
  have hf_compact : IsCompact (tsupport f) := (isClosed_tsupport f).isCompact
  have hsource_ext : tsupport f ⊆ (extChartAt I α).source := by
    intro x hx
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source]
    exact hsrc hx
  have hK_compact : IsCompact K := by
    have hcont : ContinuousOn (extChartAt I α) (tsupport f) :=
      (continuousOn_extChartAt α).mono hsource_ext
    exact (hf_compact.image_of_continuousOn hcont).image toEuclidean.continuous
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_interior : K ⊆ interior (Chart.chartTargetEuclid (I := I) (M := M) α) := by
    rintro y ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    have hzsrc : z ∈ (chartAt H α).source := hsrc hz
    have hzint : I.IsInteriorPoint z := hint hz
    have hextint : extChartAt I α z ∈ interior (extChartAt I α).target := by
      have h := (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (e := chartAt H α)
        (x := z) (by simp) (chart_mem_atlas H α) hzsrc).mp hzint
      simpa only [extChartAt] using h
    have hto : toEuclidean (E := E) (extChartAt I α z) ∈
        interior ((toEuclidean (E := E)).toHomeomorph '' (extChartAt I α).target) := by
      rw [← (toEuclidean (E := E)).toHomeomorph.image_interior]
      exact ⟨extChartAt I α z, hextint, rfl⟩
    simpa only [Chart.chartTargetEuclid, ContinuousLinearEquiv.coe_toHomeomorph] using hto
  have hformula : ContDiffOn ℝ ∞
      (fun y : EuclN => f ((extChartAt I α).symm (toEuclidean.symm y)))
      (Chart.chartTargetEuclid (I := I) (M := M) α) := by
    have hscalar : ContDiffOn ℝ ∞
        (fun y : E => f ((extChartAt I α).symm y)) (extChartAt I α).target :=
      DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_contDiffOn (I := I) α hf
    have hto : ContDiff ℝ ∞ (toEuclidean.symm : EuclN → E) :=
      ContinuousLinearEquiv.contDiff _
    refine hscalar.comp hto.contDiffOn ?_
    rintro y ⟨z, hz, rfl⟩
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      using hz
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hyK : y ∈ K
  · have hyint : y ∈ interior (Chart.chartTargetEuclid (I := I) (M := M) α) :=
      hK_interior hyK
    have hyT : y ∈ Chart.chartTargetEuclid (I := I) (M := M) α := interior_subset hyint
    have hAt : ContDiffAt ℝ ∞
        (fun y : EuclN => f ((extChartAt I α).symm (toEuclidean.symm y))) y :=
      (hformula y hyT).contDiffAt
        (mem_of_superset (isOpen_interior.mem_nhds hyint) interior_subset)
    refine hAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds hyint] with z hz
    have hzT : toEuclidean.symm z ∈ (extChartAt I α).target := by
      have hz' : z ∈ toEuclidean '' (extChartAt I α).target := interior_subset hz
      rcases hz' with ⟨w, hw, hwz⟩
      rw [← hwz]
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hw
    simp only [Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension, ite_eq_left hzT]
  · have hzero : (fun y : EuclN => Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I) (M := M) α f y) =ᶠ[𝓝 y]
        fun _ => (0 : ℝ) := by
      filter_upwards [hK_closed.isOpen_compl.mem_nhds hyK] with z hz
      by_cases hzT : toEuclidean.symm z ∈ (extChartAt I α).target
      · rw [Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension, ite_eq_left hzT]
        by_contra hne
        apply hz
        let w : M := (extChartAt I α).symm (toEuclidean.symm z)
        have hw : w ∈ tsupport f := subset_tsupport _ (Function.mem_support.mpr hne)
        refine ⟨extChartAt I α w, ⟨w, hw, rfl⟩, ?_⟩
        rw [(extChartAt I α).right_inv hzT, ContinuousLinearEquiv.apply_symm_apply]
      · rw [Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension, ite_eq_right hzT]
    exact ContDiffAt.congr_of_eventuallyEq contDiffAt_const hzero

end WithBoundary.Embedding
end Sobolev
end Analysis
end DifferentialGeometry
end

end ChartExtension

section Subcritical

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary

variable {n : ℕ} [NeZero n]

local notation "EuN" => EuclideanSpace ℝ (Fin n)

theorem eLpNorm_p_star_le_const_mul_wkpNormHalfSpace_of_memWkpHalfSpace
    {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) {Ω : Set EuN}
    (hΩ : DifferentialGeometry.Analysis.Sobolev.Euclidean.IsHalfSpaceRelOpen
      (d := n) Ω)
    {f : EuN → ℝ}
    (hf : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
      (d := n) 1 (ENNReal.ofReal p) f Ω)
    (hf_compact : HasCompactSupport f)
    (hf_support : tsupport f ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω) :
    eLpNorm f
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω)) ≤
      ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p) f Ω := by
  have hΩ_int_open :
      IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (d := n) Ω) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ
  have h_main :=
    Analysis.Sobolev.Manifold.Embedding.eLpNorm_p_star_le_const_mul_wkpNorm_of_memWkp
      (d := n) hp_one hp_dim hΩ_int_open hf hf_compact hf_support
  exact h_main

theorem eLpNorm_p_star_smooth_le_const_mul_wkpNormHalfSpace
    {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) {Ω : Set EuN}
    (hΩ : DifferentialGeometry.Analysis.Sobolev.Euclidean.IsHalfSpaceRelOpen
      (d := n) Ω)
    {f : EuN → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_compact : HasCompactSupport f)
    (hf_support : tsupport f ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω) :
    eLpNorm f
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω)) ≤
      ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p) f Ω := by
  have hΩ_int_open :
      IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (d := n) Ω) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen hΩ
  have hp_pos : 0 < p := by linarith
  have hp_enn_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  have hf_mem :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
        (d := n) 1 (ENNReal.ofReal p) f Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
      (d := n) hΩ_int_open hf_smooth hf_compact hf_support hp_enn_one 1
  exact eLpNorm_p_star_le_const_mul_wkpNormHalfSpace_of_memWkpHalfSpace
    (n := n) hp_one hp_dim hΩ hf_mem hf_compact hf_support

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

omit [IsManifold (𝓡∂ n) ∞ M] in
theorem interiorHalfSpace_chartTargetEuclid_eq (α : M) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α) =
      (extChartAt (modelWithCornersEuclideanHalfSpace n) α).target ∩
        DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace := by
  unfold DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
  unfold chartTargetEuclid
  rfl

omit [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M] in
theorem interiorHalfSpace_chartTargetEuclid_isOpen (α : M) :
    IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) α)) :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen
    (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)

omit [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M] in
theorem chartTargetEuclid_eLpNorm_p_star_smooth_le_const_mul_wkpNormHalfSpace
    {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) (α : M)
    {f : EuN → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_compact : HasCompactSupport f)
    (hf_support : tsupport f ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) :
    eLpNorm f
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) ≤
      ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p) f
          (chartTargetEuclid (n := n) (M := M) α) :=
  eLpNorm_p_star_smooth_le_const_mul_wkpNormHalfSpace
    (n := n) hp_one hp_dim
    (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
    hf_smooth hf_compact hf_support

omit [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M] in
theorem chartTargetEuclid_eLpNorm_p_star_le_const_mul_wkpNormHalfSpace_of_memWkpHalfSpace
    {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) (α : M)
    {f : EuN → ℝ}
    (hf : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
      (d := n) 1 (ENNReal.ofReal p) f
      (chartTargetEuclid (n := n) (M := M) α))
    (hf_compact : HasCompactSupport f)
    (hf_support : tsupport f ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) :
    eLpNorm f
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) ≤
      ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p) f
          (chartTargetEuclid (n := n) (M := M) α) :=
  eLpNorm_p_star_le_const_mul_wkpNormHalfSpace_of_memWkpHalfSpace
    (n := n) hp_one hp_dim
    (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
    hf hf_compact hf_support

theorem chartPushed_eLpNorm_p_star_smooth_le_const_mul_wkpNormHalfSpace
    [T2Space M] [SigmaCompactSpace M]
    {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) (α : M)
    {u : M → ℝ}
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u))
    (hf_compact : HasCompactSupport
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u))
    (hf_support : tsupport
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u) ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) :
    eLpNorm
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α u)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) ≤
      ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) := by
  exact chartTargetEuclid_eLpNorm_p_star_smooth_le_const_mul_wkpNormHalfSpace
    (n := n) (M := M) hp_one hp_dim α hf_smooth hf_compact hf_support

theorem chartPushed_eLpNorm_p_star_le_const_mul_wkpNormHalfSpace_of_memWkpChart
    [T2Space M] [SigmaCompactSpace M]
    {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ)) (α : M)
    {u : M → ℝ}
    (hu : MemWkpChart (n := n) (M := M) 1 (ENNReal.ofReal p) u)
    (hf_compact : HasCompactSupport
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u))
    (hf_support : tsupport
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
          (modelWithCornersEuclideanHalfSpace n) M) α u) ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) :
    eLpNorm
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α u)
        (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) ≤
      ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) :=
  chartTargetEuclid_eLpNorm_p_star_le_const_mul_wkpNormHalfSpace_of_memWkpHalfSpace
    (n := n) (M := M) hp_one hp_dim α (hu α) hf_compact hf_support

theorem chartPushed_sum_eLpNorm_p_star_smooth_le_const_mul_wkpNormChart
    [T2Space M] [SigmaCompactSpace M]
    {p : ℝ} (hp_one : 1 ≤ p) (hp_dim : p < (n : ℝ))
    {u : M → ℝ}
    (h_smooth : ∀ α : M,
      ContDiff ℝ (⊤ : ℕ∞)
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α u))
    (h_compact : ∀ α : M,
      HasCompactSupport
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α u))
    (h_support : ∀ α : M,
      tsupport
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
            (modelWithCornersEuclideanHalfSpace n) M) α u) ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) :
    ∑' α : M,
      eLpNorm
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
          (volume.restrict
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) α))) ≤
      ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) *
        wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u := by
  classical
  set C : ℝ≥0∞ := ENNReal.ofReal (DeGiorgi.CGns n p) * (n : ℝ≥0∞) with hC_def
  have h_per : ∀ α : M,
      eLpNorm
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
          (volume.restrict
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) α))) ≤
        C *
          DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
            (d := n) 1 (ENNReal.ofReal p)
            (chartPushed (n := n) (M := M)
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
                (modelWithCornersEuclideanHalfSpace n) M) α u)
            (chartTargetEuclid (n := n) (M := M) α) := fun α =>
    chartPushed_eLpNorm_p_star_smooth_le_const_mul_wkpNormHalfSpace
      (n := n) (M := M) hp_one hp_dim α (h_smooth α) (h_compact α) (h_support α)
  have h_sum := tsum_le_tsum h_per
  have h_factor : ∑' α : M, C *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
          (d := n) 1 (ENNReal.ofReal p)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
              (modelWithCornersEuclideanHalfSpace n) M) α u)
          (chartTargetEuclid (n := n) (M := M) α) =
      C * wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u := by
    rw [ENNReal.tsum_mul_left]
    rfl
  rw [h_factor] at h_sum
  exact h_sum

end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry
end

end Subcritical

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def chartSmoothExt (α : M) (f : M → ℝ) : EuN → ℝ := by
  classical
  exact fun y =>
    if y ∈ (extChartAt I_hs α).target then
      f ((extChartAt I_hs α).symm y)
    else 0

omit [IsManifold I_hs ∞ M] in
private lemma chartSmoothExt_apply_of_mem_target
    (α : M) (f : M → ℝ) {y : EuN}
    (hy : y ∈ (extChartAt I_hs α).target) :
    chartSmoothExt (n := n) (M := M) α f y =
      f ((extChartAt I_hs α).symm y) := by
  classical
  change (if y ∈ (extChartAt I_hs α).target then
      f ((extChartAt I_hs α).symm y)
    else 0) = f ((extChartAt I_hs α).symm y)
  rw [ite_eq_left hy]

omit [IsManifold I_hs ∞ M] in
lemma chartSmoothExt_eq_zero_of_notMem_target
    (α : M) (f : M → ℝ) {y : EuN}
    (hy : y ∉ (extChartAt I_hs α).target) :
    chartSmoothExt (n := n) (M := M) α f y = 0 := by
  classical
  change (if y ∈ (extChartAt I_hs α).target then
      f ((extChartAt I_hs α).symm y)
    else 0) = 0
  rw [ite_eq_right hy]

omit [IsManifold I_hs ∞ M] in
private lemma chartSmoothExt_eq_chartPushed_on_target
    (ρ : SmoothPartitionOfUnity M I_hs M Set.univ)
    (α : M) (u : M → ℝ) {y : EuN}
    (hy : y ∈ (extChartAt I_hs α).target) :
    chartSmoothExt (n := n) (M := M) α
        (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x) y =
      chartPushed (n := n) (M := M) ρ α u y := by
  classical
  rw [chartSmoothExt_apply_of_mem_target (n := n) (M := M) α _ hy]
  unfold chartPushed
  rfl

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma image_extChartAt_tsupport_compact_subset_target
    [CompactSpace M] {f : M → ℝ} {α : M}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source) :
    IsCompact ((extChartAt I_hs α) '' (tsupport f)) ∧
      (extChartAt I_hs α) '' (tsupport f) ⊆ (extChartAt I_hs α).target := by
  classical
  have h_support_compact : IsCompact (tsupport f) := (isClosed_tsupport _).isCompact
  have h_support_ext_source : tsupport f ⊆ (extChartAt I_hs α).source := by
    intro x hx
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
      (I := I_hs) (M := M)]
    exact hf_support hx
  have h_cont : ContinuousOn (extChartAt I_hs α) (tsupport f) :=
    (continuousOn_extChartAt α).mono h_support_ext_source
  refine ⟨h_support_compact.image_of_continuousOn h_cont, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact (extChartAt I_hs α).map_source (h_support_ext_source hx)

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma chartSmoothExt_eq_zero_off_image_tsupport
    (α : M) {f : M → ℝ} {y : EuN}
    (hy_off : y ∉ (extChartAt I_hs α) '' (tsupport f)) :
    chartSmoothExt (n := n) (M := M) α f y = 0 := by
  classical
  by_cases hy_target : y ∈ (extChartAt I_hs α).target
  · rw [chartSmoothExt_apply_of_mem_target (n := n) (M := M) α f hy_target]
    by_contra hne
    apply hy_off
    have hsymm_in_support : (extChartAt I_hs α).symm y ∈ tsupport f :=
      subset_tsupport _ (Function.mem_support.mpr hne)
    have hy_eq : (extChartAt I_hs α) ((extChartAt I_hs α).symm y) = y :=
      (extChartAt I_hs α).right_inv hy_target
    refine ⟨(extChartAt I_hs α).symm y, hsymm_in_support, hy_eq⟩
  · exact chartSmoothExt_eq_zero_of_notMem_target (n := n) (M := M) α f hy_target

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma hasCompactSupport_chartSmoothExt
    [CompactSpace M] (α : M) {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source) :
    HasCompactSupport (chartSmoothExt (n := n) (M := M) α f) := by
  classical
  set K : Set EuN := (extChartAt I_hs α) '' (tsupport f) with hK_def
  have hK_compact : IsCompact K :=
    (image_extChartAt_tsupport_compact_subset_target (n := n) (M := M)
      (f := f) (α := α) hf_support).1
  apply HasCompactSupport.of_support_subset_isCompact hK_compact
  intro y hy_support
  by_contra hyK
  apply hy_support
  exact chartSmoothExt_eq_zero_off_image_tsupport
    (n := n) (M := M) α (f := f) hyK

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma tsupport_chartSmoothExt_subset
    [CompactSpace M] (α : M) {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source) :
    tsupport (chartSmoothExt (n := n) (M := M) α f) ⊆
      (extChartAt I_hs α) '' (tsupport f) := by
  classical
  set K : Set EuN := (extChartAt I_hs α) '' (tsupport f) with hK_def
  have hK_compact : IsCompact K :=
    (image_extChartAt_tsupport_compact_subset_target (n := n) (M := M)
      (f := f) (α := α) hf_support).1
  have hK_closed : IsClosed K := hK_compact.isClosed
  have h_support_sub : Function.support (chartSmoothExt (n := n) (M := M) α f) ⊆ K := by
    intro y hy
    by_contra hyK
    apply hy
    exact chartSmoothExt_eq_zero_off_image_tsupport
      (n := n) (M := M) α (f := f) hyK
  rw [tsupport]
  exact hK_closed.closure_subset_iff.mpr h_support_sub

lemma contDiffOn_comp_extChartAt_symm
    (α : M) {f : M → ℝ} (hf : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞
        (fun y : EuN => f ((extChartAt I_hs α).symm y))
        (extChartAt I_hs α).target := by
  classical
  exact DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_contDiffOn
    (I := I_hs) α hf

def chartSmoothExtInteriorSupport
    (α : M) (f : M → ℝ) : Prop :=
  (extChartAt I_hs α) '' (tsupport f) ⊆
    DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace (d := n)

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma chartSmoothExtInteriorSupport_image_subset_interior
    {α : M} {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source)
    (h_int : chartSmoothExtInteriorSupport (n := n) (M := M) α f) :
    (extChartAt I_hs α) '' (tsupport f) ⊆
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α) := by
  rintro y ⟨x, hx, rfl⟩
  refine ⟨?_, h_int ⟨x, hx, rfl⟩⟩
  have h_source : x ∈ (extChartAt I_hs α).source := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
      (I := I_hs) (M := M)]
    exact hf_support hx
  exact (extChartAt I_hs α).map_source h_source

private lemma contDiffAt_chartSmoothExt_of_mem_interior_target
    (α : M) {f : M → ℝ} (hf : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ f) {y : EuN}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) :
    ContDiffAt ℝ ∞ (chartSmoothExt (n := n) (M := M) α f) y := by
  classical
  have hOpen : IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (d := n) (chartTargetEuclid (n := n) (M := M) α)) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_isOpen
      (chartTargetEuclid_isHalfSpaceRelOpen (n := n) (M := M) α)
  have hy_target : y ∈ (extChartAt I_hs α).target := hy.1
  have hContDiffOn := contDiffOn_comp_extChartAt_symm (n := n) (M := M) α hf
  have h_within : ContDiffWithinAt ℝ ∞
      (fun y : EuN => f ((extChartAt I_hs α).symm y))
      (extChartAt I_hs α).target y := hContDiffOn y hy_target
  have hInt_sub : DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (d := n) (chartTargetEuclid (n := n) (M := M) α) ⊆ (extChartAt I_hs α).target := by
    intro z hz
    exact hz.1
  have h_within_int : ContDiffWithinAt ℝ ∞
      (fun y : EuN => f ((extChartAt I_hs α).symm y))
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) α)) y :=
    h_within.mono hInt_sub
  have h_contDiffAt : ContDiffAt ℝ ∞
      (fun y : EuN => f ((extChartAt I_hs α).symm y)) y :=
    h_within_int.contDiffAt (hOpen.mem_nhds hy)
  apply h_contDiffAt.congr_of_eventuallyEq
  filter_upwards [hOpen.mem_nhds hy] with z hz
  rw [chartSmoothExt_apply_of_mem_target (n := n) (M := M) α f hz.1]

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma contDiffAt_chartSmoothExt_of_notMem_image_tsupport
    (α : M) {f : M → ℝ}
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source)
    (hf_compact : IsCompact (tsupport f)) {y : EuN}
    (hy_off : y ∉ (extChartAt I_hs α) '' (tsupport f)) :
    ContDiffAt ℝ ∞ (chartSmoothExt (n := n) (M := M) α f) y := by
  classical
  set K : Set EuN := (extChartAt I_hs α) '' (tsupport f) with hK_def
  have hK_compact : IsCompact K := by
    have hsub : tsupport f ⊆ (extChartAt I_hs α).source := by
      intro x hx
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
        (I := I_hs) (M := M)]
      exact hf_support hx
    have hcont : ContinuousOn (extChartAt I_hs α) (tsupport f) :=
      (continuousOn_extChartAt α).mono hsub
    exact hf_compact.image_of_continuousOn hcont
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_compl_open : IsOpen Kᶜ := hK_closed.isOpen_compl
  have hy_compl : y ∈ Kᶜ := hy_off
  apply ContDiffAt.congr_of_eventuallyEq (f := fun _ : EuN => (0 : ℝ)) contDiffAt_const
  filter_upwards [hK_compl_open.mem_nhds hy_compl] with z hz
  exact chartSmoothExt_eq_zero_off_image_tsupport
    (n := n) (M := M) α (f := f) hz

private lemma contDiff_chartSmoothExt
    [CompactSpace M] (α : M) {f : M → ℝ} (hf : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ f)
    (hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source)
    (h_int : chartSmoothExtInteriorSupport (n := n) (M := M) α f) :
    ContDiff ℝ ∞ (chartSmoothExt (n := n) (M := M) α f) := by
  classical
  have hf_int : tsupport f ⊆ (modelWithCornersEuclideanHalfSpace n).interior M := by
    intro x hx
    have hxsrc : x ∈ (chartAt (EuclideanHalfSpace n) α).source := hf_support hx
    have hxhalf : extChartAt I_hs α x ∈
        DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace (d := n) :=
      h_int ⟨x, hx, rfl⟩
    have hxsource : extChartAt I_hs α x ∈ (extChartAt I_hs α).target :=
      (extChartAt I_hs α).map_source (by
        rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source]
        exact hxsrc)
    have hxsource' : extChartAt I_hs α x ∈
        I_hs '' (chartAt (EuclideanHalfSpace n) α).target := by
      simpa only [extChartAt, (chartAt (EuclideanHalfSpace n) α).extend_target'] using hxsource
    rcases hxsource' with ⟨y, hy, hyz⟩
    have hzint : extChartAt I_hs α x ∈ interior (extChartAt I_hs α).target := by
      rw [← hyz]
      refine (chartAt (EuclideanHalfSpace n) α).mem_interior_extend_target hy ?_
      rw [hyz, interior_range_modelWithCornersEuclideanHalfSpace]
      exact hxhalf
    exact ((modelWithCornersEuclideanHalfSpace n).isInteriorPoint_iff_of_mem_atlas (n := ∞)
      (e := chartAt (EuclideanHalfSpace n) α) (x := x) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace n) α) hxsrc).mpr hzint
  have hgen : ContDiff ℝ ∞
      (Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension
        (I := I_hs) (M := M) α f) :=
    DifferentialGeometry.Analysis.Sobolev.WithBoundary.Embedding.contDiff_chartSmoothExt_of_tsupport_subset_interior
      (I := I_hs) (M := M) α hf hf_support hf_int
  have hcomp : ContDiff ℝ ∞ (fun y : EuN =>
      Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension (I := I_hs) (M := M) α f
        (toEuclidean (E := EuN) y)) :=
    hgen.comp (ContinuousLinearEquiv.contDiff (toEuclidean (E := EuN)))
  convert hcomp using 1
  funext y
  simp only [chartSmoothExt, Sobolev.Manifold.Algebra.SmoothExtension.smoothExtension,
    ContinuousLinearEquiv.symm_apply_apply]

omit [IsManifold I_hs ∞ M] in
private lemma tsupport_pou_mul_subset_chart_source
    (ρ : SmoothPartitionOfUnity M I_hs M Set.univ)
    (hρ : ρ.IsSubordinate (fun β : M => (chartAt (EuclideanHalfSpace n) β).source))
    (α : M) (u : M → ℝ) :
    tsupport (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x) ⊆
      (chartAt (EuclideanHalfSpace n) α).source := by
  have h1 : tsupport (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x) ⊆
      tsupport ((ρ α : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) := by
    have h_eq : (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x) =
        (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x • u x) := by funext x; rfl
    rw [h_eq]
    exact tsupport_smul_subset_left
      (f := fun x : M => ((ρ α : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x) (g := u)
  exact h1.trans (hρ α)

private lemma contDiff_chartSmoothExt_pou_mul
    [CompactSpace M]
    (α : M) (ρ : SmoothPartitionOfUnity M I_hs M Set.univ)
    (hρ : ρ.IsSubordinate (fun β : M => (chartAt (EuclideanHalfSpace n) β).source))
    {u : M → ℝ} (hu : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u)
    (h_int : chartSmoothExtInteriorSupport (n := n) (M := M) α
      (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x)) :
    ContDiff ℝ ∞ (chartSmoothExt (n := n) (M := M) α
      (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x)) := by
  set f : M → ℝ := fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x with hf_def
  have hf_smooth : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ f :=
    ((ρ α : C^∞⟮I_hs, M; ℝ⟯).contMDiff).mul hu
  have hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    tsupport_pou_mul_subset_chart_source (n := n) (M := M) ρ hρ α u
  exact contDiff_chartSmoothExt (n := n) (M := M) α hf_smooth hf_support h_int

omit [IsManifold (𝓡∂ n) ∞ M] in
private lemma hasCompactSupport_chartSmoothExt_pou_mul
    [CompactSpace M]
    (α : M) (ρ : SmoothPartitionOfUnity M I_hs M Set.univ)
    (hρ : ρ.IsSubordinate (fun β : M => (chartAt (EuclideanHalfSpace n) β).source))
    (u : M → ℝ) :
    HasCompactSupport (chartSmoothExt (n := n) (M := M) α
      (fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x)) := by
  set f : M → ℝ := fun x : M => (ρ α : C^∞⟮I_hs, M; ℝ⟯) x * u x with hf_def
  have hf_support : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    tsupport_pou_mul_subset_chart_source (n := n) (M := M) ρ hρ α u
  exact hasCompactSupport_chartSmoothExt (n := n) (M := M) α hf_support

variable [T2Space M] [CompactSpace M]

def chartCarrier (α : M) : Set EuN :=
  (extChartAt I_hs α) ''
    (tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ))

private lemma chartCarrier_isCompact (α : M) :
    IsCompact (chartCarrier (n := n) (M := M) α) := by
  unfold chartCarrier
  set Tα : Set M := tsupport
    ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) with hTα_def
  have hTα_compact : IsCompact Tα := (isClosed_tsupport _).isCompact
  have hTα_chart_source : Tα ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M α
  have hTα_ext_source : Tα ⊆ (extChartAt I_hs α).source := by
    intro x hx
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
      (I := I_hs) (M := M)]
    exact hTα_chart_source hx
  have hcont_ext : ContinuousOn (extChartAt I_hs α) Tα :=
    (continuousOn_extChartAt α).mono hTα_ext_source
  exact hTα_compact.image_of_continuousOn hcont_ext

private lemma chartCarrier_subset_chartTarget (α : M) :
    chartCarrier (n := n) (M := M) α ⊆ (extChartAt I_hs α).target := by
  unfold chartCarrier
  set Tα : Set M := tsupport
    ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) with hTα_def
  have hTα_chart_source : Tα ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M α
  have hTα_ext_source : Tα ⊆ (extChartAt I_hs α).source := by
    intro x hx
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
      (I := I_hs) (M := M)]
    exact hTα_chart_source hx
  rintro y ⟨x, hx, rfl⟩
  exact (extChartAt I_hs α).map_source (hTα_ext_source hx)

private noncomputable def chartRadius (α : M) : ℝ :=
  (((chartCarrier_isCompact (n := n) (M := M) α).isBounded.subset_ball_lt
      0 (0 : EuN)).choose) * 2 + 1

private lemma chartRadius_pos (α : M) : 0 < chartRadius (n := n) (M := M) α := by
  unfold chartRadius
  have h := ((chartCarrier_isCompact (n := n) (M := M) α).isBounded.subset_ball_lt
    0 (0 : EuN)).choose_spec
  linarith [h.1]

private lemma chartCarrier_subset_half_ball (α : M) :
    chartCarrier (n := n) (M := M) α ⊆
      Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α / 2) := by
  unfold chartRadius
  have h := ((chartCarrier_isCompact (n := n) (M := M) α).isBounded.subset_ball_lt
    0 (0 : EuN)).choose_spec
  have h1 : 0 < (((chartCarrier_isCompact (n := n) (M := M) α).isBounded.subset_ball_lt
      0 (0 : EuN)).choose) := h.1
  have h2 : chartCarrier (n := n) (M := M) α ⊆
      Metric.ball (0 : EuN)
        (((chartCarrier_isCompact (n := n) (M := M) α).isBounded.subset_ball_lt
          0 (0 : EuN)).choose) := h.2
  refine h2.trans ?_
  intro y hy
  rw [Metric.mem_ball] at hy ⊢
  have h_ineq : (((chartCarrier_isCompact (n := n) (M := M) α).isBounded.subset_ball_lt
      0 (0 : EuN)).choose) ≤
      (((chartCarrier_isCompact (n := n) (M := M) α).isBounded.subset_ball_lt
        0 (0 : EuN)).choose * 2 + 1) / 2 := by
    linarith
  linarith

private lemma chartCarrier_subset_radius_ball (α : M) :
    chartCarrier (n := n) (M := M) α ⊆
      Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α) := by
  refine (chartCarrier_subset_half_ball (n := n) (M := M) α).trans ?_
  intro y hy
  rw [Metric.mem_ball] at hy ⊢
  have h := chartRadius_pos (n := n) (M := M) α
  linarith

def AllChartsInteriorSupport [SigmaCompactSpace M] (u : M → ℝ) : Prop :=
  ∀ α : M,
    chartSmoothExtInteriorSupport (n := n) (M := M) α
      (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x)

private lemma tsupport_chartSmoothExt_pou_mul_subset_chartCarrier
    (α : M) (u : M → ℝ) :
    tsupport (chartSmoothExt (n := n) (M := M) α
      (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x)) ⊆
      chartCarrier (n := n) (M := M) α := by
  classical
  unfold chartCarrier
  set Tα : Set M := tsupport
    ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) with hTα_def
  have hTα_chart_source : Tα ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M α
  have h_pou_support_sub_tα : tsupport (fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) ⊆ Tα := by
    have h_eq : (fun x : M =>
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x) =
        (fun x : M =>
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x • u x) := by funext x; rfl
    rw [h_eq]
    exact tsupport_smul_subset_left
      (f := fun x : M => ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU
        I_hs M α : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) x) (g := u)
  have h_pou_support_chart_source : tsupport (fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    h_pou_support_sub_tα.trans hTα_chart_source
  have hstep := tsupport_chartSmoothExt_subset (n := n) (M := M) α (f :=
    fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) h_pou_support_chart_source
  refine hstep.trans ?_
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, h_pou_support_sub_tα hx, rfl⟩

private lemma chartSmoothExt_pou_mul_eq_zero_off_half_ball
    (α : M) (u : M → ℝ) {y : EuN}
    (hy : y ∉ Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α / 2)) :
    chartSmoothExt (n := n) (M := M) α
      (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) y = 0 := by
  by_contra hne
  apply hy
  have h_in_support : y ∈ Function.support (chartSmoothExt (n := n) (M := M) α
      (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x)) := Function.mem_support.mpr hne
  have h_in_tsupport := subset_tsupport _ h_in_support
  exact chartCarrier_subset_half_ball (n := n) (M := M) α
    (tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (n := n) (M := M) α u
      h_in_tsupport)

private lemma chartSmoothExt_morrey_sup_uniform
    (α : M) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        ∀ y : EuN, ‖chartSmoothExt (n := n) (M := M) α
          (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x) y‖ ≤ C *
          ((eLpNorm (chartSmoothExt (n := n) (M := M) α
              (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u x)) (ENNReal.ofReal p)
              (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal +
           (eLpNorm (fun z => ‖fderiv ℝ (chartSmoothExt (n := n) (M := M) α
              (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z‖) (ENNReal.ofReal p)
             (volume.restrict (Metric.ball (0 : EuN)
               (chartRadius (n := n) (M := M) α)))).toReal) := by
  classical
  have hR_pos : 0 < chartRadius (n := n) (M := M) α := chartRadius_pos (n := n) (M := M) α
  obtain ⟨C, hC_nn, hbound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.smooth_morrey_sup_bound_uniform
      (d := n) hp
      (x₀ := (0 : EuN)) (R := chartRadius (n := n) (M := M) α) hR_pos
  refine ⟨C, hC_nn, ?_⟩
  intro u hu h_int y
  set f : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hf_def
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [hf_def]
    exact contDiff_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
      hu (h_int α)
  have hf_smooth_top : ContDiff ℝ (⊤ : ℕ∞) f := by
    have : ContDiff ℝ ∞ f := hf_smooth
    exact this
  by_cases hy_half : y ∈ Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α / 2)
  · exact hbound hf_smooth_top y hy_half
  · have hf_y_zero : f y = 0 :=
      chartSmoothExt_pou_mul_eq_zero_off_half_ball (n := n) (M := M) α u hy_half
    rw [hf_y_zero, norm_zero]
    have h_nn1 : 0 ≤ (eLpNorm f (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal :=
      ENNReal.toReal_nonneg
    have h_nn2 : 0 ≤ (eLpNorm (fun z => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal :=
      ENNReal.toReal_nonneg
    have h_RHS_nn : 0 ≤ C *
        ((eLpNorm f (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal +
         (eLpNorm (fun z => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : EuN)
              (chartRadius (n := n) (M := M) α)))).toReal) := by
      apply mul_nonneg hC_nn
      linarith
    exact h_RHS_nn

omit [NeZero n] in
private lemma fderiv_eq_zero_off_tsupport_subset_closed
    {h : EuN → ℝ} {K : Set EuN} (hK_closed : IsClosed K)
    (hh_support : tsupport h ⊆ K) {y : EuN} (hy : y ∉ K) :
    fderiv ℝ h y = 0 := by
  have hy_off_tsupp : y ∉ tsupport h := fun hyt => hy (hh_support hyt)
  have h_compl : Kᶜ ∈ 𝓝 y := hK_closed.isOpen_compl.mem_nhds hy
  have hh_zero_eventually : h =ᶠ[𝓝 y] (fun _ : EuN => (0 : ℝ)) := by
    refine Filter.eventuallyEq_of_mem h_compl ?_
    intro z hz
    have hz_off_tsupp : z ∉ tsupport h := fun hzt => hz (hh_support hzt)
    exact image_eq_zero_of_notMem_tsupport hz_off_tsupp
  rw [Filter.EventuallyEq.fderiv_eq hh_zero_eventually]
  simp

private lemma eLpNorm_chartSmoothExt_pou_mul_restrict_ball
    (α : M) (u : M → ℝ) (q : ℝ≥0∞) :
    eLpNorm (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) q
      (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α))) =
      eLpNorm (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) q volume := by
  classical
  set h : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hh_def
  set K : Set EuN := chartCarrier (n := n) (M := M) α with hK_def
  set BR : Set EuN := Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)
    with hBR_def
  have hK_closed : IsClosed K := (chartCarrier_isCompact (n := n) (M := M) α).isClosed
  have hK_support : tsupport h ⊆ K :=
    tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (n := n) (M := M) α u
  have hK_BR : K ⊆ BR :=
    chartCarrier_subset_radius_ball (n := n) (M := M) α
  have hBR_meas : MeasurableSet BR := measurableSet_ball
  have h_eq_BR : h = BR.indicator h := by
    funext y
    by_cases hy : y ∈ BR
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hyK : y ∉ K := fun h2 => hy (hK_BR h2)
      have hy_off_tsupp : y ∉ tsupport h := fun hyt => hyK (hK_support hyt)
      exact image_eq_zero_of_notMem_tsupport hy_off_tsupp
  calc eLpNorm h q (volume.restrict BR)
      = eLpNorm (BR.indicator h) q volume :=
        (eLpNorm_indicator_eq_eLpNorm_restrict hBR_meas.nullMeasurableSet).symm
    _ = eLpNorm h q volume := by rw [← h_eq_BR]

private lemma eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_restrict_ball
    (α : M) (u : M → ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun z : EuN => ‖fderiv ℝ (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z‖) q
      (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α))) =
      eLpNorm (fun z : EuN => ‖fderiv ℝ (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z‖) q volume := by
  classical
  set h : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hh_def
  set K : Set EuN := chartCarrier (n := n) (M := M) α with hK_def
  set BR : Set EuN := Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)
    with hBR_def
  have hK_closed : IsClosed K := (chartCarrier_isCompact (n := n) (M := M) α).isClosed
  have hK_support : tsupport h ⊆ K :=
    tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (n := n) (M := M) α u
  have hK_BR : K ⊆ BR :=
    chartCarrier_subset_radius_ball (n := n) (M := M) α
  have hBR_meas : MeasurableSet BR := measurableSet_ball
  set fnNorm : EuN → ℝ := fun z => ‖fderiv ℝ h z‖ with hfnNorm_def
  have h_eq_BR : fnNorm = BR.indicator fnNorm := by
    funext y
    by_cases hy : y ∈ BR
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hyK : y ∉ K := fun h2 => hy (hK_BR h2)
      have h_fderiv_zero : fderiv ℝ h y = 0 :=
        fderiv_eq_zero_off_tsupport_subset_closed hK_closed hK_support hyK
      change ‖fderiv ℝ h y‖ = 0
      rw [h_fderiv_zero, norm_zero]
  calc eLpNorm fnNorm q (volume.restrict BR)
      = eLpNorm (BR.indicator fnNorm) q volume :=
        (eLpNorm_indicator_eq_eLpNorm_restrict hBR_meas.nullMeasurableSet).symm
    _ = eLpNorm fnNorm q volume := by rw [← h_eq_BR]

private lemma chartSmoothExt_ae_eq_chartPushed_interior
    (α : M) (u : M → ℝ) :
    chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x) =ᵐ[volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))]
      chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) α u := by
  have hOpen : IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) α)) :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  refine (MeasureTheory.ae_restrict_iff' hOpen.measurableSet).mpr ?_
  refine Filter.Eventually.of_forall ?_
  intro y hy
  exact chartSmoothExt_eq_chartPushed_on_target
    (n := n) (M := M) (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) α u hy.1

private lemma eLpNorm_chartSmoothExt_interior_eq_eLpNorm_chartPushed_interior
    (α : M) (u : M → ℝ) (q : ℝ≥0∞) :
    eLpNorm (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) q
      (volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))) =
      eLpNorm (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) α u) q
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) :=
  eLpNorm_congr_ae (chartSmoothExt_ae_eq_chartPushed_interior (n := n) (M := M) α u)

private lemma eLpNorm_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_interior
    {u : M → ℝ} (h_int : AllChartsInteriorSupport (n := n) (M := M) u)
    (α : M) (q : ℝ≥0∞) :
    eLpNorm (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) q
      (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α))) =
      eLpNorm (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) q
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) := by
  classical
  set h : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hh_def
  rw [eLpNorm_chartSmoothExt_pou_mul_restrict_ball (n := n) (M := M) α u q]
  set IntΩ : Set EuN :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) α) with hIntΩ_def
  have hIntΩ_open : IsOpen IntΩ :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  have hIntΩ_meas : MeasurableSet IntΩ := hIntΩ_open.measurableSet
  have h_tsupport_in_int : tsupport h ⊆ IntΩ := by
    set f : M → ℝ := fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x with hf_def
    have hf_support_chart_source : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
      tsupport_pou_mul_subset_chart_source (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
        α u
    have hint_image : (extChartAt I_hs α) '' (tsupport f) ⊆ IntΩ :=
      chartSmoothExtInteriorSupport_image_subset_interior
        (n := n) (M := M) (α := α) (f := f) hf_support_chart_source (h_int α)
    have h1 : tsupport h ⊆ (extChartAt I_hs α) '' (tsupport f) :=
      tsupport_chartSmoothExt_subset (n := n) (M := M) α hf_support_chart_source
    exact h1.trans hint_image
  have h_eq_IntΩ : h = IntΩ.indicator h := by
    funext y
    by_cases hy : y ∈ IntΩ
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hy_off_tsupp : y ∉ tsupport h := fun hyt => hy (h_tsupport_in_int hyt)
      exact image_eq_zero_of_notMem_tsupport hy_off_tsupp
  calc eLpNorm h q volume
      = eLpNorm (IntΩ.indicator h) q volume := by rw [← h_eq_IntΩ]
    _ = eLpNorm h q (volume.restrict IntΩ) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hIntΩ_meas.nullMeasurableSet

private lemma eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_interior
    {u : M → ℝ} (h_int : AllChartsInteriorSupport (n := n) (M := M) u)
    (α : M) (q : ℝ≥0∞) :
    eLpNorm (fun z : EuN => ‖fderiv ℝ (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z‖) q
      (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α))) =
      eLpNorm (fun z : EuN => ‖fderiv ℝ (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z‖) q
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) := by
  classical
  set h : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hh_def
  rw [eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_restrict_ball (n := n) (M := M) α u q]
  set IntΩ : Set EuN :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) α) with hIntΩ_def
  have hIntΩ_open : IsOpen IntΩ :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  have hIntΩ_meas : MeasurableSet IntΩ := hIntΩ_open.measurableSet
  have h_tsupport_in_int : tsupport h ⊆ IntΩ := by
    set f : M → ℝ := fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x with hf_def
    have hf_support_chart_source : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
      tsupport_pou_mul_subset_chart_source (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
        α u
    have hint_image : (extChartAt I_hs α) '' (tsupport f) ⊆ IntΩ :=
      chartSmoothExtInteriorSupport_image_subset_interior
        (n := n) (M := M) (α := α) (f := f) hf_support_chart_source (h_int α)
    have h1 : tsupport h ⊆ (extChartAt I_hs α) '' (tsupport f) :=
      tsupport_chartSmoothExt_subset (n := n) (M := M) α hf_support_chart_source
    exact h1.trans hint_image
  have hK_closed_int : IsClosed (tsupport h) := isClosed_tsupport _
  set fnNorm : EuN → ℝ := fun z => ‖fderiv ℝ h z‖ with hfnNorm_def
  have h_eq_IntΩ : fnNorm = IntΩ.indicator fnNorm := by
    funext y
    by_cases hy : y ∈ IntΩ
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hy_off_tsupp : y ∉ tsupport h := fun hyt => hy (h_tsupport_in_int hyt)
      have h_fderiv_zero : fderiv ℝ h y = 0 := by
        have h_compl : (tsupport h)ᶜ ∈ 𝓝 y :=
          hK_closed_int.isOpen_compl.mem_nhds hy_off_tsupp
        have hh_zero_eventually : h =ᶠ[𝓝 y] (fun _ : EuN => (0 : ℝ)) := by
          refine Filter.eventuallyEq_of_mem h_compl ?_
          intro z hz
          exact image_eq_zero_of_notMem_tsupport hz
        rw [Filter.EventuallyEq.fderiv_eq hh_zero_eventually]
        simp
      change ‖fderiv ℝ h y‖ = 0
      rw [h_fderiv_zero, norm_zero]
  calc eLpNorm fnNorm q volume
      = eLpNorm (IntΩ.indicator fnNorm) q volume := by rw [← h_eq_IntΩ]
    _ = eLpNorm fnNorm q (volume.restrict IntΩ) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hIntΩ_meas.nullMeasurableSet

private lemma eLpNorm_fderiv_apply_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_interior
    {u : M → ℝ} (h_int : AllChartsInteriorSupport (n := n) (M := M) u)
    (α : M) (q : ℝ≥0∞) (i : Fin n) :
    eLpNorm (fun z : EuN =>
        (fderiv ℝ (chartSmoothExt (n := n) (M := M) α
          (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z) (EuclideanSpace.single i 1)) q
      (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α))) =
      eLpNorm (fun z : EuN =>
        (fderiv ℝ (chartSmoothExt (n := n) (M := M) α
          (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z) (EuclideanSpace.single i 1)) q
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α))) := by
  classical
  set h : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hh_def
  set K : Set EuN := chartCarrier (n := n) (M := M) α with hK_def
  set BR : Set EuN := Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)
    with hBR_def
  set IntΩ : Set EuN :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) α) with hIntΩ_def
  have hK_closed : IsClosed K := (chartCarrier_isCompact (n := n) (M := M) α).isClosed
  have hK_supp : tsupport h ⊆ K :=
    tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (n := n) (M := M) α u
  have hK_BR : K ⊆ BR :=
    chartCarrier_subset_radius_ball (n := n) (M := M) α
  have hBR_meas : MeasurableSet BR := measurableSet_ball
  have hIntΩ_open : IsOpen IntΩ :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  have hIntΩ_meas : MeasurableSet IntΩ := hIntΩ_open.measurableSet
  have h_tsupport_in_int : tsupport h ⊆ IntΩ := by
    set f : M → ℝ := fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x with hf_def
    have hf_supp_chart_src : tsupport f ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
      tsupport_pou_mul_subset_chart_source (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
        α u
    have hint_image : (extChartAt I_hs α) '' (tsupport f) ⊆ IntΩ :=
      chartSmoothExtInteriorSupport_image_subset_interior
        (n := n) (M := M) (α := α) (f := f) hf_supp_chart_src (h_int α)
    have h1 : tsupport h ⊆ (extChartAt I_hs α) '' (tsupport f) :=
      tsupport_chartSmoothExt_subset (n := n) (M := M) α hf_supp_chart_src
    exact h1.trans hint_image
  set df : EuN → ℝ := fun z =>
    (fderiv ℝ h z) (EuclideanSpace.single i 1) with hdf_def
  have hdf_zero_off (y : EuN) (hy : y ∉ tsupport h) : df y = 0 := by
    have h_compl : (tsupport h)ᶜ ∈ 𝓝 y :=
      (isClosed_tsupport h).isOpen_compl.mem_nhds hy
    have hh_zero_eventually : h =ᶠ[𝓝 y] (fun _ : EuN => (0 : ℝ)) := by
      refine Filter.eventuallyEq_of_mem h_compl ?_
      intro z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have h_fderiv_zero : fderiv ℝ h y = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hh_zero_eventually]
      simp
    rw [hdf_def]
    change (fderiv ℝ h y) (EuclideanSpace.single i 1) = 0
    rw [h_fderiv_zero]
    simp
  have h_eq_BR : df = BR.indicator df := by
    funext y
    by_cases hy : y ∈ BR
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      exact hdf_zero_off y (fun hyt => hy (hK_BR (hK_supp hyt)))
  have h_eq_IntΩ : df = IntΩ.indicator df := by
    funext y
    by_cases hy : y ∈ IntΩ
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      exact hdf_zero_off y (fun hyt => hy (h_tsupport_in_int hyt))
  calc
    eLpNorm df q (volume.restrict BR) =
        eLpNorm (BR.indicator df) q volume :=
      (eLpNorm_indicator_eq_eLpNorm_restrict hBR_meas.nullMeasurableSet).symm
    _ = eLpNorm df q volume := by rw [← h_eq_BR]
    _ = eLpNorm (IntΩ.indicator df) q volume := by rw [← h_eq_IntΩ]
    _ = eLpNorm df q (volume.restrict IntΩ) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hIntΩ_meas.nullMeasurableSet

private lemma eLpNorm_chartSmoothExt_ball_le_wkpNormChart
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {u : M → ℝ} (h_int : AllChartsInteriorSupport (n := n) (M := M) u)
    (α : M) (q : ℝ≥0∞) :
    eLpNorm (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) q
      (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α))) ≤
      wkpNormChart (n := n) (M := M) 1 q u := by
  classical
  rw [eLpNorm_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_interior
    (n := n) (M := M) h_int α q]
  rw [eLpNorm_chartSmoothExt_interior_eq_eLpNorm_chartPushed_interior
    (n := n) (M := M) α u q]
  set Ω : Set EuN := chartTargetEuclid (n := n) (M := M) α with hΩ_def
  have h_zero_eq : eLpNorm (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) α u) q
        (volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace Ω)) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
        (d := n) 0 q
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) α u) Ω := by
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace_zero]
  rw [h_zero_eq]
  have h_le_succ : DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
      (d := n) 0 q
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) α u) Ω ≤
      DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
        (d := n) 1 q
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) α u) Ω := by
    unfold DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_eq_sum 0 q,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_eq_sum 1 q]
    rw [Finset.sum_range_one]
    rw [show (1 : ℕ) + 1 = 2 from rfl]
    rw [show Finset.range 2 = {0, 1} from rfl]
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    refine le_add_of_nonneg_right ?_
    exact zero_le
  refine h_le_succ.trans ?_
  let _ := g
  unfold wkpNormChart
  rw [hΩ_def]
  let F : M → ℝ≥0∞ := fun β : M =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
      (d := n) 1 q
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) β u)
      (chartTargetEuclid (n := n) (M := M) β)
  change F α ≤ ∑' β : M, F β
  exact le_tsum F α

omit [NeZero n] in
private lemma sum_eLpNorm_fderiv_apply_le_wkpNorm
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {Ω : Set EuN} (hΩ_open : IsOpen Ω)
    {f : EuN → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_compact : HasCompactSupport f) (hf_support : tsupport f ⊆ Ω) :
    (∑ i : Fin n,
      eLpNorm (fun z : EuN =>
        (fderiv ℝ f z) (EuclideanSpace.single i 1)) q
        (volume.restrict Ω)) ≤
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := n) 1 q f Ω := by
  classical
  have h_each_eq : ∀ i : Fin n,
      eLpNorm (fun z : EuN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) q
        (volume.restrict Ω) =
      eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
        q (volume.restrict Ω) := fun i =>
    eLpNorm_congr_ae (Euclidean.classical_partial_ae_eq_chosenWeakPartial
      hq_one hΩ_open hf_smooth hf_compact hf_support i)
  have h_step1 :
      ∑ i : Fin n,
        eLpNorm (fun z : EuN => (fderiv ℝ f z) (EuclideanSpace.single i 1)) q
          (volume.restrict Ω)
        = ∑ i : Fin n,
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
            q (volume.restrict Ω) :=
    Finset.sum_congr rfl (fun i _ => h_each_eq i)
  rw [h_step1]
  have hWkpEq :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := n) 1 q f Ω =
        ∑ j ∈ Finset.range 2,
          ∑ β : Fin j → Fin n,
            eLpNorm
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
                (d := n) q j β f Ω)
              q (volume.restrict Ω) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_eq_sum 1 q f Ω
  have h_j1_term :
      (∑ β : Fin 1 → Fin n,
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
              (d := n) q 1 β f Ω) q (volume.restrict Ω)) =
        ∑ i : Fin n,
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
            q (volume.restrict Ω) := by
    have h_unfold : ∀ β : Fin 1 → Fin n,
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
            (d := n) q 1 β f Ω) q (volume.restrict Ω) =
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q (β 0) f Ω)
            q (volume.restrict Ω) := by
      intro β
      have hit :
          DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial
              (d := n) q 1 β f Ω =
            DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q (β 0) f Ω := by
        rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_succ]
        simp [DifferentialGeometry.Analysis.Sobolev.Euclidean.iterWeakPartial_zero]
      rw [hit]
    rw [Finset.sum_congr rfl (fun β _ => h_unfold β)]
    let e : (Fin 1 → Fin n) ≃ Fin n :=
      { toFun := fun β => β 0
        invFun := fun i _ => i
        left_inv := fun β => by
          funext j
          have hj : j = 0 := Subsingleton.elim _ _
          rw [hj]
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv e
      (fun β =>
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q (β 0) f Ω)
          q (volume.restrict Ω))
      (fun i =>
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
          q (volume.restrict Ω))
      (fun _ => rfl)
  have h_le_wkp :
      (∑ i : Fin n,
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero q i f Ω)
            q (volume.restrict Ω)) ≤
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := n) 1 q f Ω := by
    rw [hWkpEq, Finset.sum_range_succ, Finset.sum_range_one, ← h_j1_term]
    refine le_add_of_nonneg_left ?_
    exact zero_le
  exact h_le_wkp

private lemma eLpNorm_norm_fderiv_le_n_mul_wkpNorm
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {Ω : Set EuN} (hΩ_open : IsOpen Ω)
    {f : EuN → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_compact : HasCompactSupport f) (hf_supp : tsupport f ⊆ Ω) :
    eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) q (volume.restrict Ω) ≤
      ((n : ℕ) : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := n) 1 q f Ω := by
  have h_grad_le := Euclidean.eLpNorm_norm_fderiv_le_sum_eLpNorm_partials
    (q := q) hq_one (μ := volume.restrict Ω) hf_smooth
  refine h_grad_le.trans ((sum_eLpNorm_fderiv_apply_le_wkpNorm
    (n := n) hq_one hΩ_open hf_smooth hf_compact hf_supp).trans ?_)
  have hd_pos : 0 < n := NeZero.pos _
  have hd_one_le : (1 : ℝ≥0∞) ≤ ((n : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hd_pos
  conv_lhs => rw [show DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
    (d := n) 1 q f Ω = 1 *
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
      (d := n) 1 q f Ω from
    (one_mul _).symm]
  gcongr

private lemma eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_interior_le_wkpNormHalfSpace
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {u : M → ℝ} (hu : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u)
    (h_int : AllChartsInteriorSupport (n := n) (M := M) u) (α : M) :
    eLpNorm (fun z : EuN => ‖fderiv ℝ (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z‖) q
      (volume.restrict
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α))) ≤
      ((n : ℕ) : ℝ≥0∞) *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := n) 1 q
          (chartSmoothExt (n := n) (M := M) α
            (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
              : C^∞⟮I_hs, M; ℝ⟯) x * u x))
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) α)) := by
  classical
  set f : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hf_def
  set Ω : Set EuN := DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
    (chartTargetEuclid (n := n) (M := M) α) with hΩ_def
  have hΩ_open : IsOpen Ω :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [hf_def]
    exact contDiff_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
      hu (h_int α)
  have hf_smooth_top : ContDiff ℝ (⊤ : ℕ∞) f := hf_smooth
  have hf_compact : HasCompactSupport f := by
    rw [hf_def]
    exact hasCompactSupport_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M) u
  have hf_support : tsupport f ⊆ Ω := by
    rw [hf_def, hΩ_def]
    set ff : M → ℝ := fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x with hff_def
    have hff_support_chart_source : tsupport ff ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
      tsupport_pou_mul_subset_chart_source (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
        α u
    have hint_image : (extChartAt I_hs α) '' (tsupport ff) ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α) :=
      chartSmoothExtInteriorSupport_image_subset_interior
        (n := n) (M := M) (α := α) (f := ff) hff_support_chart_source (h_int α)
    have h1 : tsupport (chartSmoothExt (n := n) (M := M) α ff) ⊆
        (extChartAt I_hs α) '' (tsupport ff) :=
      tsupport_chartSmoothExt_subset (n := n) (M := M) α hff_support_chart_source
    exact h1.trans hint_image
  exact eLpNorm_norm_fderiv_le_n_mul_wkpNorm hq_one hΩ_open hf_smooth_top hf_compact hf_support

private lemma wkpNorm_chartSmoothExt_interior_eq_wkpNorm_chartPushed_interior
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) (α : M) (u : M → ℝ) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := n) 1 q
        (chartSmoothExt (n := n) (M := M) α
          (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x))
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α)) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := n) 1 q
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) α u)
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α)) :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
    (d := n) hq_one
    (interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α)
    (chartSmoothExt_ae_eq_chartPushed_interior (n := n) (M := M) α u)

private lemma wkpNormHalfSpace_chartPushed_target_le_wkpNormChart
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {q : ℝ≥0∞} (α : M) (u : M → ℝ) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
        (d := n) 1 q
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) α u)
        (chartTargetEuclid (n := n) (M := M) α) ≤
      wkpNormChart (n := n) (M := M) 1 q u := by
  classical
  let _ := g
  unfold wkpNormChart
  let F : M → ℝ≥0∞ := fun β : M =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
      (d := n) 1 q
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) β u)
      (chartTargetEuclid (n := n) (M := M) β)
  change F α ≤ ∑' β : M, F β
  exact le_tsum F α

private lemma sum_eLpNorm_fderiv_apply_chartSmoothExt_ball_le_wkpNormChart
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {u : M → ℝ} (hu : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u)
    (h_int : AllChartsInteriorSupport (n := n) (M := M) u) (α : M) :
    (∑ i : Fin n,
      eLpNorm (fun z : EuN =>
          (fderiv ℝ (chartSmoothExt (n := n) (M := M) α
            (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
              : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z) (EuclideanSpace.single i 1)) q
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))) ≤
      wkpNormChart (n := n) (M := M) 1 q u := by
  classical
  rw [Finset.sum_congr rfl (fun i _ =>
    eLpNorm_fderiv_apply_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_interior
      (n := n) (M := M) h_int α q i)]
  set f : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hf_def
  set Ω : Set EuN := DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
    (chartTargetEuclid (n := n) (M := M) α) with hΩ_def
  have hΩ_open : IsOpen Ω :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [hf_def]
    exact contDiff_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
      hu (h_int α)
  have hf_compact : HasCompactSupport f := by
    rw [hf_def]
    exact hasCompactSupport_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M) u
  have hf_supp : tsupport f ⊆ Ω := by
    rw [hf_def, hΩ_def]
    set ff : M → ℝ := fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x with hff_def
    have hff_supp_chart_src : tsupport ff ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
      tsupport_pou_mul_subset_chart_source (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
        α u
    have hint_image : (extChartAt I_hs α) '' (tsupport ff) ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) α) :=
      chartSmoothExtInteriorSupport_image_subset_interior
        (n := n) (M := M) (α := α) (f := ff) hff_supp_chart_src (h_int α)
    have h1 : tsupport (chartSmoothExt (n := n) (M := M) α ff) ⊆
        (extChartAt I_hs α) '' (tsupport ff) :=
      tsupport_chartSmoothExt_subset (n := n) (M := M) α hff_supp_chart_src
    exact h1.trans hint_image
  refine (sum_eLpNorm_fderiv_apply_le_wkpNorm
    (n := n) hq_one hΩ_open hf_smooth hf_compact hf_supp).trans ?_
  rw [wkpNorm_chartSmoothExt_interior_eq_wkpNorm_chartPushed_interior
    (n := n) (M := M) hq_one α u]
  exact wkpNormHalfSpace_chartPushed_target_le_wkpNormChart
    (n := n) (M := M) g α u

private lemma eLpNorm_norm_fderiv_chartSmoothExt_ball_le_wkpNormChart
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {u : M → ℝ} (hu : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u)
    (h_int : AllChartsInteriorSupport (n := n) (M := M) u) (α : M) :
    eLpNorm (fun z : EuN => ‖fderiv ℝ (chartSmoothExt (n := n) (M := M) α
        (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z‖) q
      (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α))) ≤
      ((n : ℕ) : ℝ≥0∞) *
        wkpNormChart (n := n) (M := M) 1 q u := by
  classical
  rw [eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_restrict_ball_eq_restrict_interior
    (n := n) (M := M) h_int α q]
  refine (eLpNorm_norm_fderiv_chartSmoothExt_pou_mul_interior_le_wkpNormHalfSpace
    (n := n) (M := M) hq_one hu h_int α).trans ?_
  rw [wkpNorm_chartSmoothExt_interior_eq_wkpNorm_chartPushed_interior
    (n := n) (M := M) hq_one α u]
  gcongr
  change DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
        (d := n) 1 q
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) α u)
        (chartTargetEuclid (n := n) (M := M) α) ≤
    wkpNormChart (n := n) (M := M) 1 q u
  exact wkpNormHalfSpace_chartPushed_target_le_wkpNormChart
    (n := n) (M := M) g α u

private lemma per_chart_smooth_sup_bound
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {p : ℝ} (hp : (n : ℝ) < p) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        ∀ y : EuN, ‖chartSmoothExt (n := n) (M := M) α
          (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x) y‖ ≤ C *
          (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  have hp_pos : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have hp_one : 1 ≤ p := by
    have hd_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast NeZero.pos n
    have hd_one_le : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := NeZero.one_le
      exact_mod_cast this
    linarith
  have hp_enn_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  obtain ⟨Cmorrey, hCmorrey_nn, hbound⟩ :=
    chartSmoothExt_morrey_sup_uniform (n := n) (M := M) α hp
  refine ⟨Cmorrey * (1 + (n : ℝ)), ?_, ?_⟩
  · have hd_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    positivity
  · intro u hu h_int y
    have hbound_y := hbound hu h_int y
    set f : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
      (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hf_def
    have hLp_bd := eLpNorm_chartSmoothExt_ball_le_wkpNormChart
      (n := n) (M := M) g h_int α (ENNReal.ofReal p)
    have hgrad_bd := eLpNorm_norm_fderiv_chartSmoothExt_ball_le_wkpNormChart
      (n := n) (M := M) g hp_enn_one hu h_int α
    have hwkp_lt_top : wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u < ⊤ := by
      apply wkpNormChart_lt_top_of_memWkpChart (n := n) (M := M) hp_enn_one
      intro β
      let fβ : M → ℝ := fun x : M =>
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M β
          : C^∞⟮I_hs, M; ℝ⟯) x * u x
      let extβ : EuN → ℝ := chartSmoothExt (n := n) (M := M) β fβ
      let Ωβ : Set EuN := DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
        (chartTargetEuclid (n := n) (M := M) β)
      have hfβ_support : tsupport fβ ⊆ (chartAt (EuclideanHalfSpace n) β).source :=
        tsupport_pou_mul_subset_chart_source (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M) β u
      have hextβ_support : tsupport extβ ⊆ Ωβ :=
        (tsupport_chartSmoothExt_subset (n := n) (M := M) β hfβ_support).trans
          (chartSmoothExtInteriorSupport_image_subset_interior
            (n := n) (M := M) (α := β) (f := fβ) hfβ_support (h_int β))
      have hextβ_smooth : ContDiff ℝ ∞ extβ :=
        contDiff_chartSmoothExt_pou_mul (n := n) (M := M) β
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
          hu (h_int β)
      have hextβ_compact : HasCompactSupport extβ :=
        hasCompactSupport_chartSmoothExt_pou_mul (n := n) (M := M) β
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M) u
      have hΩβ_open : IsOpen Ωβ :=
        interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) β
      have hextβ_mem : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := n) 1 (ENNReal.ofReal p) extβ Ωβ :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
          (d := n) hΩβ_open hextβ_smooth hextβ_compact hextβ_support hp_enn_one 1
      have hβ_ae : extβ =ᵐ[volume.restrict Ωβ]
          chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) β u :=
        chartSmoothExt_ae_eq_chartPushed_interior (n := n) (M := M) β u
      exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
        (d := n) hp_enn_one hΩβ_open hβ_ae).mp hextβ_mem
    have hwkp_ne_top : wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u ≠ ⊤ :=
      hwkp_lt_top.ne
    set N : ℝ := (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal with hN_def
    have hN_nn : 0 ≤ N := ENNReal.toReal_nonneg
    have hLp_real : (eLpNorm f (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal
        ≤ N := by
      apply ENNReal.toReal_mono hwkp_ne_top
      exact hLp_bd
    have hgrad_real : (eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal
        ≤ (n : ℝ) * N := by
      have h_ne_top : ((n : ℕ) : ℝ≥0∞) *
          wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hwkp_ne_top
      have h_le := ENNReal.toReal_mono h_ne_top hgrad_bd
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h_le
    have h_combined : (eLpNorm f (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal +
      (eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal ≤
      N + (n : ℝ) * N := by
      linarith
    have h_final : Cmorrey * ((eLpNorm f (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal +
      (eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal) ≤
      Cmorrey * (1 + (n : ℝ)) * N := by
      have h1 : Cmorrey * (N + (n : ℝ) * N) = Cmorrey * (1 + (n : ℝ)) * N := by ring
      calc Cmorrey * ((eLpNorm f (ENNReal.ofReal p)
          (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal +
        (eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α)))).toReal)
          ≤ Cmorrey * (N + (n : ℝ) * N) :=
            mul_le_mul_of_nonneg_left h_combined hCmorrey_nn
        _ = Cmorrey * (1 + (n : ℝ)) * N := h1
    rw [hf_def] at h_final
    exact le_trans hbound_y h_final

private lemma chartSmoothExt_pou_mul_apply_at_chart_image
    (α : M) (u : M → ℝ) {x : M} (hx : x ∈ (chartAt (EuclideanHalfSpace n) α).source) :
    chartSmoothExt (n := n) (M := M) α
        (fun y : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) y * u y)
        (extChartAt I_hs α x) =
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x := by
  classical
  have hx_target : extChartAt I_hs α x ∈ (extChartAt I_hs α).target :=
    (extChartAt I_hs α).map_source (by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
        (I := I_hs) (M := M)]
      exact hx)
  rw [chartSmoothExt_apply_of_mem_target (n := n) (M := M) α _ hx_target]
  rw [(extChartAt I_hs α).left_inv (by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source
      (I := I_hs) (M := M)]
    exact hx)]

private lemma norm_pou_mul_le_norm_chartSmoothExt_at_some_point
    (α : M) (u : M → ℝ) (x : M) {Cmod : ℝ}
    (hbound : ∀ y : EuN, ‖chartSmoothExt (n := n) (M := M) α
      (fun z : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) z * u z) y‖ ≤ Cmod) (hCmod : 0 ≤ Cmod) :
    ‖(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x‖ ≤ Cmod := by
  classical
  by_cases hx : x ∈ (chartAt (EuclideanHalfSpace n) α).source
  · have h_eq := chartSmoothExt_pou_mul_apply_at_chart_image (n := n) (M := M) α u hx
    rw [← h_eq]
    exact hbound _
  · have hρ_zero : (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x = 0 := by
      have hsubord :
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M).IsSubordinate
            (fun α : M => (chartAt (EuclideanHalfSpace n) α).source) :=
        DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M
      have h_support := hsubord α
      by_contra hne
      apply hx
      apply h_support
      apply subset_tsupport
      exact Function.mem_support.mpr hne
    rw [hρ_zero, zero_mul, norm_zero]
    exact hCmod

private noncomputable def perChartMorreyConst
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {p : ℝ} (hp : (n : ℝ) < p) (α : M) : ℝ :=
  Classical.choose (per_chart_smooth_sup_bound (n := n) (M := M) g hp α)

private lemma perChartMorreyConst_nn
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {p : ℝ} (hp : (n : ℝ) < p) (α : M) :
    0 ≤ perChartMorreyConst (n := n) (M := M) g hp α :=
  (Classical.choose_spec
    (per_chart_smooth_sup_bound (n := n) (M := M) g hp α)).1

private lemma perChartMorreyConst_bound
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {p : ℝ} (hp : (n : ℝ) < p) (α : M)
    {u : M → ℝ} (hu : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u)
    (h_int : AllChartsInteriorSupport (n := n) (M := M) u) (y : EuN) :
    ‖chartSmoothExt (n := n) (M := M) α
        (fun z : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) z * u z) y‖ ≤
      perChartMorreyConst (n := n) (M := M) g hp α *
        (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal :=
  (Classical.choose_spec
    (per_chart_smooth_sup_bound (n := n) (M := M) g hp α)).2 hu h_int y

theorem smooth_manifold_morrey_sup_bound_uniform_withBoundary
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        ∀ x : M, ‖u x‖ ≤ C *
          (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  set S : Finset M :=
    DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I_hs) (M := M)
    with hS_def
  refine ⟨∑ α ∈ S, perChartMorreyConst (n := n) (M := M) g hp α, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun α _ =>
      perChartMorreyConst_nn (n := n) (M := M) g hp α)
  intro u hu h_int x
  have h_decomp : u x = ∑ α ∈ S,
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α : M → ℝ) x * u x := by
    have hsum : ∑ α ∈ S,
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α : M → ℝ) x = 1 :=
      DifferentialGeometry.Analysis.Integration.Measure.Chart.chartAtlasPOU_finset_sum_eq_one
        (I := I_hs) (M := M) x
    rw [← Finset.sum_mul, hsum, one_mul]
  rw [h_decomp]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro α _
  have hC_α_nn : 0 ≤ perChartMorreyConst (n := n) (M := M) g hp α :=
    perChartMorreyConst_nn (n := n) (M := M) g hp α
  have hCN_nn : 0 ≤ perChartMorreyConst (n := n) (M := M) g hp α *
      (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal :=
    mul_nonneg hC_α_nn ENNReal.toReal_nonneg
  refine norm_pou_mul_le_norm_chartSmoothExt_at_some_point
    (n := n) (M := M) α u x ?_ hCN_nn
  intro y
  exact perChartMorreyConst_bound (n := n) (M := M) g hp α hu h_int y

private lemma chartSmoothExt_holder_uniform_half_ball
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    (α : M) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        ∀ y₁ y₂ : EuN,
          y₁ ∈ Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α / 2) →
          y₂ ∈ Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α / 2) →
          ‖chartSmoothExt (n := n) (M := M) α
              (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u x) y₁ -
            chartSmoothExt (n := n) (M := M) α
              (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u x) y₂‖ ≤
            C * ‖y₁ - y₂‖ ^ (1 - (n : ℝ) / p) *
              (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  have hd_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast NeZero.pos n
  have hd_one_le : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := NeZero.one_le
    exact_mod_cast this
  have hp_pos : 0 < p := lt_of_le_of_lt hd_pos.le hp
  have hp_one : 1 ≤ p := by linarith
  have hp_enn_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp_one
  set R : ℝ := chartRadius (n := n) (M := M) α with hR_def
  have hR_pos : 0 < R := chartRadius_pos (n := n) (M := M) α
  obtain ⟨C₀, hC₀_nn, hbound⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.smooth_morrey_pair_bound_uniform
      (d := n) hp
      (x₀ := (0 : EuN)) (R := R) hR_pos
  refine ⟨C₀ * (n : ℝ), mul_nonneg hC₀_nn (Nat.cast_nonneg _), ?_⟩
  intro u hu h_int y₁ y₂ hy₁ hy₂
  set f : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hf_def
  have hf_smooth_top : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [hf_def]
    exact contDiff_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
      hu (h_int α)
  have h_pair := hbound (u := f) hf_smooth_top hy₁ hy₂
  have h_grad_bd := eLpNorm_norm_fderiv_chartSmoothExt_ball_le_wkpNormChart
    (n := n) (M := M) g (q := ENNReal.ofReal p) hp_enn_one hu h_int α
  have hwkp_lt_top : wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u < ⊤ := by
    have h_per_α_mem : ∀ β : M,
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkpHalfSpace
          (d := n) 1 (ENNReal.ofReal p)
          (chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) β u)
          (chartTargetEuclid (n := n) (M := M) β) := by
      intro β
      set fβ : M → ℝ := fun x : M =>
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M β
          : C^∞⟮I_hs, M; ℝ⟯) x * u x with hfβ_def
      have hfβ_support_chart_source : tsupport fβ ⊆ (chartAt (EuclideanHalfSpace n) β).source :=
        tsupport_pou_mul_subset_chart_source (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
          β u
      have hint_image : (extChartAt I_hs β) '' (tsupport fβ) ⊆
          DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) β) :=
        chartSmoothExtInteriorSupport_image_subset_interior
          (n := n) (M := M) (α := β) (f := fβ) hfβ_support_chart_source (h_int β)
      set ext_β : EuN → ℝ := chartSmoothExt (n := n) (M := M) β fβ with hext_β_def
      have hext_β_smooth : ContDiff ℝ ∞ ext_β := by
        rw [hext_β_def]
        exact contDiff_chartSmoothExt_pou_mul (n := n) (M := M) β
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
          hu (h_int β)
      have hext_β_compact : HasCompactSupport ext_β := by
        rw [hext_β_def]
        exact hasCompactSupport_chartSmoothExt_pou_mul (n := n) (M := M) β
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M) u
      have hext_β_support : tsupport ext_β ⊆
          DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) β) := by
        have h1 : tsupport ext_β ⊆ (extChartAt I_hs β) '' (tsupport fβ) := by
          rw [hext_β_def]
          exact tsupport_chartSmoothExt_subset (n := n) (M := M) β hfβ_support_chart_source
        exact h1.trans hint_image
      have hOpen_int : IsOpen (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
          (chartTargetEuclid (n := n) (M := M) β)) :=
        interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) β
      have hext_β_W1p : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := n) 1 (ENNReal.ofReal p) ext_β
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) β)) :=
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_of_smooth_compactSupport
          (d := n) hOpen_int hext_β_smooth hext_β_compact hext_β_support hp_enn_one 1
      have h_ae : ext_β =ᵐ[volume.restrict
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
            (chartTargetEuclid (n := n) (M := M) β))]
          chartPushed (n := n) (M := M)
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) β u := by
        rw [hext_β_def, hfβ_def]
        exact chartSmoothExt_ae_eq_chartPushed_interior (n := n) (M := M) β u
      exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
        (d := n) hp_enn_one hOpen_int h_ae).mp hext_β_W1p
    exact wkpNormChart_lt_top_of_memWkpChart (n := n) (M := M) hp_enn_one h_per_α_mem
  have hwkp_ne_top : wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u ≠ ⊤ :=
    hwkp_lt_top.ne
  set N : ℝ := (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal with hN_def
  have hN_nn : 0 ≤ N := ENNReal.toReal_nonneg
  have h_d_wkp_ne_top : ((n : ℕ) : ℝ≥0∞) *
      wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hwkp_ne_top
  have h_grad_real :
      (eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuN) R))).toReal ≤
        (n : ℝ) * N := by
    have h_le := ENNReal.toReal_mono h_d_wkp_ne_top h_grad_bd
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h_le
    exact h_le
  have h_dist_eq : dist y₁ y₂ = ‖y₁ - y₂‖ := dist_eq_norm y₁ y₂
  have h_dist_pow_nn : 0 ≤ dist y₁ y₂ ^ (1 - (n : ℝ) / p) :=
    Real.rpow_nonneg dist_nonneg _
  calc ‖f y₁ - f y₂‖
      ≤ C₀ * dist y₁ y₂ ^ (1 - (n : ℝ) / p) *
          (eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball (0 : EuN) R))).toReal := h_pair
    _ ≤ C₀ * dist y₁ y₂ ^ (1 - (n : ℝ) / p) * ((n : ℝ) * N) := by
        apply mul_le_mul_of_nonneg_left h_grad_real
        exact mul_nonneg hC₀_nn h_dist_pow_nn
    _ = C₀ * (n : ℝ) * ‖y₁ - y₂‖ ^ (1 - (n : ℝ) / p) * N := by
        rw [h_dist_eq]; ring

private lemma extChartAt_mem_half_ball_of_mem_tsupport_pou
    (α : M) {x : M}
    (hx : x ∈ tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ)) :
    extChartAt I_hs α x ∈
      Metric.ball (0 : EuN) (chartRadius (n := n) (M := M) α / 2) := by
  classical
  have h_in : extChartAt I_hs α x ∈ chartCarrier (n := n) (M := M) α :=
    ⟨x, hx, rfl⟩
  exact chartCarrier_subset_half_ball (n := n) (M := M) α h_in

private lemma pou_mul_holder_chart_uniform_tsupport
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    (α : M) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        ∀ x ∈ tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ),
        ∀ y ∈ tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ),
          ‖(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
              : C^∞⟮I_hs, M; ℝ⟯) x * u x -
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
              : C^∞⟮I_hs, M; ℝ⟯) y * u y‖ ≤
            C * ‖(extChartAt I_hs α x) - (extChartAt I_hs α y)‖ ^
                (1 - (n : ℝ) / p) *
              (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  obtain ⟨C, hC_nn, hbound⟩ :=
    chartSmoothExt_holder_uniform_half_ball (n := n) (M := M) g α hp
  refine ⟨C, hC_nn, ?_⟩
  intro u hu h_int x hx y hy
  have h_subord :
      tsupport ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M α
  have hx_source : x ∈ (chartAt (EuclideanHalfSpace n) α).source := h_subord hx
  have hy_source : y ∈ (chartAt (EuclideanHalfSpace n) α).source := h_subord hy
  set y₁ : EuN := extChartAt I_hs α x with hy₁_def
  set y₂ : EuN := extChartAt I_hs α y with hy₂_def
  have hy₁_R2 : y₁ ∈ Metric.ball (0 : EuN)
      (chartRadius (n := n) (M := M) α / 2) :=
    extChartAt_mem_half_ball_of_mem_tsupport_pou (n := n) (M := M) α hx
  have hy₂_R2 : y₂ ∈ Metric.ball (0 : EuN)
      (chartRadius (n := n) (M := M) α / 2) :=
    extChartAt_mem_half_ball_of_mem_tsupport_pou (n := n) (M := M) α hy
  have h_pair := hbound hu h_int y₁ y₂ hy₁_R2 hy₂_R2
  have h_eq_x :
      chartSmoothExt (n := n) (M := M) α
          (fun z : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) z * u z) y₁ =
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) x * u x := by
    rw [hy₁_def]
    exact chartSmoothExt_pou_mul_apply_at_chart_image (n := n) (M := M) α u hx_source
  have h_eq_y :
      chartSmoothExt (n := n) (M := M) α
          (fun z : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) z * u z) y₂ =
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
          : C^∞⟮I_hs, M; ℝ⟯) y * u y := by
    rw [hy₂_def]
    exact chartSmoothExt_pou_mul_apply_at_chart_image (n := n) (M := M) α u hy_source
  rw [h_eq_x, h_eq_y] at h_pair
  exact h_pair

theorem smooth_manifold_morrey_holder_modulus_per_chart_withBoundary
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {p : ℝ} (hp : (n : ℝ) < p) (α : M) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ (chartAt (EuclideanHalfSpace n) α).source ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        ∀ x ∈ K, ∀ y ∈ K,
          ‖(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
              : C^∞⟮I_hs, M; ℝ⟯) x * u x -
            (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
              : C^∞⟮I_hs, M; ℝ⟯) y * u y‖ ≤
            C * ‖(extChartAt I_hs α x) - (extChartAt I_hs α y)‖ ^
                (1 - (n : ℝ) / p) *
              (wkpNormChart (n := n) (M := M) 1 (ENNReal.ofReal p) u).toReal := by
  classical
  set Tα : Set M := tsupport
    ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
      : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) with hTα_def
  refine ⟨Tα, (isClosed_tsupport _).isCompact, ?_, ?_⟩
  · exact DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M α
  · obtain ⟨C, hC_nn, hbound⟩ :=
      pou_mul_holder_chart_uniform_tsupport (n := n) (M := M) g α hp
    exact ⟨C, hC_nn, fun {u} hu h_int x hx y hy => hbound hu h_int x hx y hy⟩

theorem norm_sub_le_sum_pou_diff_withBoundary
    (u : M → ℝ) (x y : M) :
    ‖u x - u y‖ ≤
      ∑ α ∈ DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset
        (I := I_hs) (M := M),
        ‖(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x -
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) y * u y‖ := by
  classical
  set S : Finset M :=
    DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOUFinset (I := I_hs) (M := M)
    with hS_def
  have hsum_x : ∑ α ∈ S,
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α : M → ℝ) x = 1 :=
    DifferentialGeometry.Analysis.Integration.Measure.Chart.chartAtlasPOU_finset_sum_eq_one
      (I := I_hs) (M := M) x
  have hsum_y : ∑ α ∈ S,
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α : M → ℝ) y = 1 :=
    DifferentialGeometry.Analysis.Integration.Measure.Chart.chartAtlasPOU_finset_sum_eq_one
      (I := I_hs) (M := M) y
  have h_diff_eq : u x - u y =
      ∑ α ∈ S,
        ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α : M → ℝ) x * u x -
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α : M → ℝ) y * u y) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        hsum_x, hsum_y, one_mul, one_mul]
  rw [h_diff_eq]
  exact norm_sum_le (E := ℝ) S (fun α =>
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α : M → ℝ) x * u x -
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α : M → ℝ) y * u y)

theorem exists_chart_smooth_extension_sobolev_control
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M) (α : M) :
    ∃ R : ℝ, 0 < R ∧ ∀ {q : ℝ≥0∞}, 1 ≤ q →
      ∀ {u : M → ℝ}, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u →
        AllChartsInteriorSupport (n := n) (M := M) u →
        let f : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
          (fun x : M => (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
            : C^∞⟮I_hs, M; ℝ⟯) x * u x)
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
          tsupport f ⊆ Metric.ball (0 : EuN) R ∧
          eLpNorm f q (volume.restrict (Metric.ball (0 : EuN) R)) ≤
            wkpNormChart (n := n) (M := M) 1 q u ∧
          (∑ i : Fin n,
            eLpNorm (fun z : EuN =>
                (fderiv ℝ f z) (EuclideanSpace.single i 1)) q
              (volume.restrict (Metric.ball (0 : EuN) R))) ≤
            wkpNormChart (n := n) (M := M) 1 q u ∧
          eLpNorm (fun z : EuN => ‖fderiv ℝ f z‖) q
              (volume.restrict (Metric.ball (0 : EuN) R)) ≤
            ((n : ℕ) : ℝ≥0∞) * wkpNormChart (n := n) (M := M) 1 q u := by
  refine ⟨chartRadius (n := n) (M := M) α,
    chartRadius_pos (n := n) (M := M) α, ?_⟩
  intro q hq u hu h_int
  dsimp only
  refine ⟨contDiff_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
      hu (h_int α),
    hasCompactSupport_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M) u,
    (tsupport_chartSmoothExt_pou_mul_subset_chartCarrier (n := n) (M := M) α u).trans
      (chartCarrier_subset_radius_ball (n := n) (M := M) α),
    eLpNorm_chartSmoothExt_ball_le_wkpNormChart
      (n := n) (M := M) g h_int α q,
    sum_eLpNorm_fderiv_apply_chartSmoothExt_ball_le_wkpNormChart
      (n := n) (M := M) g hq hu h_int α,
    eLpNorm_norm_fderiv_chartSmoothExt_ball_le_wkpNormChart
      (n := n) (M := M) g hq hu h_int α⟩

theorem wkpNormHalfSpace_chartPushed_eq_smooth_extension
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) {u : M → ℝ}
    (hu : ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ u)
    (h_int : AllChartsInteriorSupport (n := n) (M := M) u) (α : M) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
        (d := n) 1 q
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) α u)
        (chartTargetEuclid (n := n) (M := M) α) =
      eLpNorm
          (chartSmoothExt (n := n) (M := M) α
            (fun x : M =>
              (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u x))
          q
          (volume.restrict
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
              (chartTargetEuclid (n := n) (M := M) α))) +
        ∑ i : Fin n,
          eLpNorm
            (fun z : EuN =>
              (fderiv ℝ
                (chartSmoothExt (n := n) (M := M) α
                  (fun x : M =>
                    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
                      : C^∞⟮I_hs, M; ℝ⟯) x * u x)) z)
                (EuclideanSpace.single i 1))
            q
            (volume.restrict
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
                (chartTargetEuclid (n := n) (M := M) α))) := by
  classical
  set f : EuN → ℝ := chartSmoothExt (n := n) (M := M) α
    (fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x) with hf_def
  set Ω : Set EuN :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
      (chartTargetEuclid (n := n) (M := M) α) with hΩ_def
  have hΩ_open : IsOpen Ω :=
    interiorHalfSpace_chartTargetEuclid_isOpen (n := n) (M := M) α
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [hf_def]
    exact contDiff_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
      hu (h_int α)
  have hf_compact : HasCompactSupport f := by
    rw [hf_def]
    exact hasCompactSupport_chartSmoothExt_pou_mul (n := n) (M := M) α
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M) u
  have hf_supp : tsupport f ⊆ Ω := by
    rw [hf_def, hΩ_def]
    set ff : M → ℝ := fun x : M =>
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u x with hff_def
    have hff_supp_chart_src :
        tsupport ff ⊆ (chartAt (EuclideanHalfSpace n) α).source :=
      tsupport_pou_mul_subset_chart_source (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I_hs M)
        α u
    refine (tsupport_chartSmoothExt_subset
      (n := n) (M := M) α hff_supp_chart_src).trans ?_
    exact chartSmoothExtInteriorSupport_image_subset_interior
      (n := n) (M := M) hff_supp_chart_src (h_int α)
  rw [show DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNormHalfSpace
      (d := n) 1 q
      (chartPushed (n := n) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) α u)
      (chartTargetEuclid (n := n) (M := M) α) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := n) 1 q
        (chartPushed (n := n) (M := M)
          (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I_hs M) α u) Ω from rfl]
  rw [← wkpNorm_chartSmoothExt_interior_eq_wkpNorm_chartPushed_interior
    (n := n) (M := M) hq_one α u]
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_succ_eq_eLpNorm_add_sum_partial]
  rw [Finset.sum_congr rfl (fun i _ =>
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero q
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := n) q i f Ω) Ω)]
  rw [Finset.sum_congr rfl (fun i _ =>
    eLpNorm_congr_ae
      (Euclidean.classical_partial_ae_eq_chosenWeakPartial
        hq_one hΩ_open hf_smooth hf_compact hf_supp i).symm)]

end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry
