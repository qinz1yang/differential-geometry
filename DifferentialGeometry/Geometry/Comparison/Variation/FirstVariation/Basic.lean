import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Topology.Compactness.Compact
import DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.FixedChartIdentities
import DifferentialGeometry.Geometry.Comparison.Variation.Curve.ArcLength
import DifferentialGeometry.Geometry.Comparison.Variation.Curve.SpeedDerivative
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Existence
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Defs
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Geodesic.Equation.Basic
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.Riemannian
import DifferentialGeometry.Geometry.Connection.Torsion.MixedDerivative

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function Filter Manifold Bundle MeasureTheory intervalIntegral
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic

omit [T2Space M] [SigmaCompactSpace M] in
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
omit [NeZero (Module.finrank ℝ E)] in
lemma metric_compat_hasDerivAt_inner_of_chartCurveDeriv
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V W : ∀ t, TangentSpace I (γ t)) (t₀ : ℝ)
    (hγ_cont : ContinuousAt γ t₀)
    (hγ_chartDeriv :
      DifferentiableAt ℝ (chartCurve (I := I) (γ t₀) γ) t₀)
    (hVdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ V t₀) t₀)
    (hWdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ W t₀) t₀) :
    HasDerivAt (fun s : ℝ => g.inner (γ s) (V s) (W s))
      (g.inner (γ t₀) (covDerivAlong (I := I) g γ V t₀) (W t₀)
        + g.inner (γ t₀) (V t₀) (covDerivAlong (I := I) g γ W t₀)) t₀ := by
  classical
  set α : M := γ t₀ with hα_def
  set Vrep : ℝ → E := chartRepAt (I := I) γ V t₀ with hVrep_def
  set Wrep : ℝ → E := chartRepAt (I := I) γ W t₀ with hWrep_def
  have hbase_t₀ : γ t₀ ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source H (γ t₀)
  have hbaseSet_open : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  have hsrc_mem : {s : ℝ | γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet} ∈ 𝓝 t₀ :=
    hγ_cont (hbaseSet_open.mem_nhds hbase_t₀)
  have hVround : ∀ s ∈ {s : ℝ | γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet},
      (trivializationAt E (TangentSpace I) α).symmL ℝ (γ s) (Vrep s) = V s := by
    intro s hs
    simpa [hVrep_def, chartRepAt_apply] using
      (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt (R := ℝ) hs (V s)
  have hWround : ∀ s ∈ {s : ℝ | γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet},
      (trivializationAt E (TangentSpace I) α).symmL ℝ (γ s) (Wrep s) = W s := by
    intro s hs
    simpa [hWrep_def, chartRepAt_apply] using
      (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt (R := ℝ) hs (W s)
  set f : ℝ → ℝ := fun s => g.inner (γ s) (V s) (W s) with hf_def
  have hf_eq : f =ᶠ[𝓝 t₀]
      fun s => AlongCurve.chartGramAlongCurve (I := I) g α γ Vrep Wrep s := by
    filter_upwards [hsrc_mem] with s hs
    have hVs := hVround s hs
    have hWs := hWround s hs
    have hfs : f s = g.inner (γ s)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ s) (Vrep s))
        ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ s) (Wrep s)) := by
      rw [hf_def]; rw [hVs, hWs]
    rw [hfs, inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g α (Vrep s) (Wrep s)]
    rw [AlongCurve.chartGramAlongCurve_def]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hinv : (extChartAt I α).symm (chartCurve (I := I) α γ s) = γ s := by
      rw [chartCurve_def]
      refine (extChartAt I α).left_inv ?_
      rw [extChartAt_source_eq_chartAt_source (I := I)]
      rw [TangentBundle.trivializationAt_baseSet] at hs
      exact hs
    rw [DifferentialGeometry.Geometry.Operator.chartGramOnE_def, hinv]
  have hu_hasDerivAt : HasDerivAt (chartCurve (I := I) α γ)
      (deriv (chartCurve (I := I) α γ) t₀) t₀ :=
    hγ_chartDeriv.hasDerivAt
  have hmem_int : chartCurve (I := I) α γ t₀ ∈ interior (extChartAt I α).target := by
    have hxsrc : γ t₀ ∈ (extChartAt I α).source := by
      rw [extChartAt_source]; exact mem_chart_source H (γ t₀)
    exact
      Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless
      (I := I) α ((extChartAt I α).map_source hxsrc)
  have hVrep_hasDerivAt : HasDerivAt Vrep (deriv Vrep t₀) t₀ := hVdiff.hasDerivAt
  have hWrep_hasDerivAt : HasDerivAt Wrep (deriv Wrep t₀) t₀ := hWdiff.hasDerivAt
  have hgram := AlongCurve.chartGramAlongCurve_hasDerivAt_covariant (I := I) g α γ Vrep Wrep
    (uPrime := fun _ => deriv (chartCurve (I := I) α γ) t₀)
    (Vprime := fun _ => deriv Vrep t₀)
    (Wprime := fun _ => deriv Wrep t₀)
    hu_hasDerivAt hmem_int hVrep_hasDerivAt hWrep_hasDerivAt
  have hbase_set0 : α ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hDVchart :
      deriv Vrep t₀ +
        chartChristoffelContraction (I := I) g α
          (deriv (chartCurve (I := I) α γ) t₀) (Vrep t₀)
          (chartCurve (I := I) α γ t₀)
        = chartCovDerivAlong (I := I) g α γ Vrep t₀ := by
    rw [chartCovDerivAlong_def]
  have hDWchart :
      deriv Wrep t₀ +
        chartChristoffelContraction (I := I) g α
          (deriv (chartCurve (I := I) α γ) t₀) (Wrep t₀)
          (chartCurve (I := I) α γ t₀)
        = chartCovDerivAlong (I := I) g α γ Wrep t₀ := by
    rw [chartCovDerivAlong_def]
  have hDV_eq : (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ α
        (covDerivAlong (I := I) g γ V t₀)
      = chartCovDerivAlong (I := I) g α γ Vrep t₀ := by
    have := covDerivAlong_chartCoord (I := I) g γ V t₀
    rw [hα_def, hVrep_def]; exact this
  have hDW_eq : (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ α
        (covDerivAlong (I := I) g γ W t₀)
      = chartCovDerivAlong (I := I) g α γ Wrep t₀ := by
    have := covDerivAlong_chartCoord (I := I) g γ W t₀
    rw [hα_def, hWrep_def]; exact this
  have hVt₀_coord : (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ α (V t₀) = Vrep
    t₀ := by
    rw [hVrep_def, chartRepAt_apply, hα_def]
  have hWt₀_coord : (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ α (W t₀) = Wrep
    t₀ := by
    rw [hWrep_def, chartRepAt_apply, hα_def]
  have hrtV : (trivializationAt E (TangentSpace I) α).symmL ℝ α (Vrep t₀) = V t₀ := by
    rw [← hVt₀_coord]
    exact (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt (R := ℝ) hbase_set0 _
  have hrtW : (trivializationAt E (TangentSpace I) α).symmL ℝ α (Wrep t₀) = W t₀ := by
    rw [← hWt₀_coord]
    exact (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt (R := ℝ) hbase_set0 _
  have hrtDV : (trivializationAt E (TangentSpace I) α).symmL ℝ α
        (chartCovDerivAlong (I := I) g α γ Vrep t₀)
      = covDerivAlong (I := I) g γ V t₀ := by
    rw [← hDV_eq]
    exact (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt (R := ℝ) hbase_set0 _
  have hrtDW : (trivializationAt E (TangentSpace I) α).symmL ℝ α
        (chartCovDerivAlong (I := I) g α γ Wrep t₀)
      = covDerivAlong (I := I) g γ W t₀ := by
    rw [← hDW_eq]
    exact (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt (R := ℝ) hbase_set0 _
  set u0 : E := chartCurve (I := I) α γ t₀ with hu0_def
  have hu0_eq : u0 = extChartAt I α α := by
    rw [hu0_def, chartCurve_def, hα_def]
  have hGram_eq : ∀ l j : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) g α l j u0
        = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α α l j := by
    intro l j
    rw [DifferentialGeometry.Geometry.Operator.chartGramOnE_def, hu0_eq,
      (extChartAt I α).left_inv (mem_extChartAt_source α)]
  have hinnerDV :
      g.inner α (covDerivAlong (I := I) g γ V t₀) (W t₀)
        = ∑ l : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) g α l j u0
              * chartCoord (E := E) l (chartCovDerivAlong (I := I) g α γ Vrep t₀)
              * chartCoord (E := E) j (Wrep t₀) := by
    rw [← hrtDV, ← hrtW, inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g α _ _]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hGram_eq l j]
  have hinnerDW :
      g.inner α (V t₀) (covDerivAlong (I := I) g γ W t₀)
        = ∑ i : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) g α i l u0
              * chartCoord (E := E) i (Vrep t₀)
              * chartCoord (E := E) l (chartCovDerivAlong (I := I) g α γ Wrep t₀) := by
    rw [← hrtV, ← hrtDW, inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g α _ _]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [hGram_eq i l]
  refine (hgram.congr_of_eventuallyEq hf_eq).congr_deriv ?_
  rw [hinnerDV, hinnerDW]
  simp only [← hDVchart, ← hDWchart]

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma inner_deriv_at
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V W : ∀ t, TangentSpace I (γ t)) (t₀ : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t₀)
    (hVdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ V t₀) t₀)
    (hWdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ W t₀) t₀) :
    HasDerivAt (fun s : ℝ => g.inner (γ s) (V s) (W s))
      (g.inner (γ t₀) (covDerivAlong (I := I) g γ V t₀) (W t₀)
        + g.inner (γ t₀) (V t₀) (covDerivAlong (I := I) g γ W t₀)) t₀ := by
  have hn0 : n ≠ 0 := by
    intro h; rw [h] at hn; exact absurd hn (by simp)
  have hchartDeriv : DifferentiableAt ℝ (chartCurve (I := I) (γ t₀) γ) t₀ := by
    have hmdiff : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n ((extChartAt I (γ t₀)) ∘ γ) t₀ := by
      have hφ : ContMDiffAt I 𝓘(ℝ, E) n (extChartAt I (γ t₀)) (γ t₀) :=
        (contMDiffAt_extChartAt (I := I) (x := γ t₀)).of_le (by exact_mod_cast le_top)
      exact hφ.comp t₀ hγ
    exact (contMDiffAt_iff_contDiffAt.mp hmdiff).differentiableAt hn0
  exact metric_compat_hasDerivAt_inner_of_chartCurveDeriv (I := I) g γ V W t₀
    hγ.continuousAt hchartDeriv hVdiff hWdiff

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma metric_compat_hasDerivAt_inner
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V W : ∀ t, TangentSpace I (γ t)) (t₀ : ℝ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ)
    (hVdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ V t₀) t₀)
    (hWdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ W t₀) t₀) :
    HasDerivAt (fun s : ℝ => g.inner (γ s) (V s) (W s))
      (g.inner (γ t₀) (covDerivAlong (I := I) g γ V t₀) (W t₀)
        + g.inner (γ t₀) (V t₀) (covDerivAlong (I := I) g γ W t₀)) t₀ := by
  exact inner_deriv_at (I := I) hn g γ V W t₀ hγ.contMDiffAt hVdiff hWdiff

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma commute_ds_dt_intrinsic
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (t : ℝ) :
    covDerivAlong (I := I) g (fun s : ℝ => f s t)
        (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0
      = covDerivAlong (I := I) g (fun v : ℝ => f 0 v)
        (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u v) 0 (1 : ℝ)) t := by
  have hFmd : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 2
      (fun p : ℝ × ℝ => f p.1 p.2) (0, t) :=
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (8 : ℕ)
      (fun p : ℝ × ℝ => f p.1 p.2)).contMDiffAt.of_le (by norm_num)
  have hF2 : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ => extChartAt I (f 0 t) (f p.1 p.2)) (0, t) := by
    have hext : ContMDiffAt I 𝓘(ℝ, E) 2 (extChartAt I (f 0 t)) (f 0 t) :=
      contMDiffAt_extChartAt (I := I) (x := f 0 t)
    have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 2
        (fun p : ℝ × ℝ => extChartAt I (f 0 t) (f p.1 p.2)) (0, t) :=
      hext.comp (0, t) hFmd
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hcomp
  have hslice_u : ∀ᶠ s in 𝓝 (0 : ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun u : ℝ => f s u) t := by
    exact Filter.Eventually.of_forall fun s => by
      have hincl : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
          (fun u : ℝ => (s, u)) :=
        contMDiff_const.prodMk contMDiff_id
      exact ((hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (8 : ℕ)
        (fun p : ℝ × ℝ => f p.1 p.2)).comp hincl).contMDiffAt.of_le (by norm_num)
  have hslice_v : ∀ᶠ v in 𝓝 t,
      ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun u : ℝ => f u v) 0 := by
    exact Filter.Eventually.of_forall fun v => by
      have hincl : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
          (fun u : ℝ => (u, v)) :=
        contMDiff_id.prodMk contMDiff_const
      exact ((hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (8 : ℕ)
        (fun p : ℝ × ℝ => f p.1 p.2)).comp hincl).contMDiffAt.of_le (by norm_num)
  have htransverse_cont : ContinuousAt (fun s : ℝ => f s t) 0 := by
    have hincl : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 2
        (fun s : ℝ => (s, t)) 0 :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    exact (hFmd.comp 0 hincl).continuousAt
  have hcentral_cont : ContinuousAt (fun v : ℝ => f 0 v) t := by
    have hincl : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 2
        (fun v : ℝ => ((0 : ℝ), v)) t :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    exact (hFmd.comp t hincl).continuousAt
  exact DifferentialGeometry.Geometry.Connection.covDerivAlong_mixed_eq_of_leviCivita (I := I) (F := f) g t
    hF2 hslice_u hslice_v htransverse_cont hcentral_cont

omit [T2Space M] [SigmaCompactSpace M] in
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covDerivAlong_commute_transverse_longitudinal_of_variation
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (t : ℝ)
    (hF2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => extChartAt I (f 0 t) (f p.1 p.2)) (0, t))
    (hslice_u : ∀ᶠ s in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun u : ℝ => f s u) t)
    (hslice_v : ∀ᶠ v in 𝓝 t, ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun u : ℝ => f u v) 0)
    (htransverse_cont : ContinuousAt (fun s : ℝ => f s t) 0)
    (hcentral_cont : ContinuousAt (fun v : ℝ => f 0 v) t) :
    covDerivAlong (I := I) g (fun s : ℝ => f s t)
        (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0
      = covDerivAlong (I := I) g (fun v : ℝ => f 0 v)
        (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u v) 0 (1 : ℝ)) t := by
  exact DifferentialGeometry.Geometry.Connection.covDerivAlong_mixed_eq_of_leviCivita (I := I) (F := f) g t
    hF2 hslice_u hslice_v htransverse_cont hcentral_cont

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartPulled_contDiffAt_infty
    (f : ℝ → ℝ → M) (hf : IsSmoothVariation (I := I) f) (α : M) (s₀ t₀ : ℝ)
    (hsrc : f s₀ t₀ ∈ (chartAt H α).source) :
    ContDiffAt ℝ (8 : ℕ) (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) (s₀, t₀) := by
  have hext : ContMDiffAt I 𝓘(ℝ, E) (8 : ℕ) (extChartAt I α) (f s₀ t₀) :=
    contMDiffAt_extChartAt' (I := I) (n := (8 : ℕ)) (x := α) hsrc
  have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (8 : ℕ)
      (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) (s₀, t₀) :=
    hext.comp (s₀, t₀) hf.contMDiffAt
  rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hcomp

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma variationField_chartRep_differentiableAt
    (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (t₀ : ℝ) :
    DifferentiableAt ℝ
      (chartRepAt (I := I) (fun v : ℝ => f 0 v)
        (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u v) 0 (1 : ℝ)) t₀) t₀ := by
  classical
  set α : M := f 0 t₀ with hα
  have hslice_v : ∀ v : ℝ, ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ) (fun u : ℝ => f u v) := by
    intro v
    have hincl : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ) (fun u : ℝ => (u, v)) :=
      contMDiff_id.prodMk contMDiff_const
    exact (hf : ContMDiff _ _ _ _).comp hincl
  have hcentral : ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ) (fun v : ℝ => f 0 v) := by
    have hincl : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ) (fun v : ℝ => ((0 : ℝ), v)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (hf : ContMDiff _ _ _ _).comp hincl
  set sec : ℝ → E := fun v : ℝ => fderiv ℝ (fun u : ℝ => extChartAt I α (f u v)) 0 (1 : ℝ)
    with hsec
  have hsec_cdiff : ContDiffAt ℝ (7 : ℕ) sec t₀ := by
    have hsrc0 : f 0 t₀ ∈ (chartAt H α).source := by rw [hα]; exact mem_chart_source H (f 0 t₀)
    have hjoint : ContDiffAt ℝ (8 : ℕ)
        (Function.uncurry (fun v u : ℝ => extChartAt I α (f u v))) (t₀, (0 : ℝ)) := by
      have h := chartPulled_contDiffAt_infty (I := I) f hf α 0 t₀ hsrc0
      have hswap : ContDiffAt ℝ (8 : ℕ)
          ((fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) ∘ (fun q : ℝ × ℝ => (q.2, q.1)))
          (t₀, (0 : ℝ)) :=
        h.comp (t₀, (0 : ℝ)) ((contDiffAt_snd).prodMk (contDiffAt_fst))
      exact hswap
    have hg0 : ContDiffAt ℝ (7 : ℕ) (fun _ : ℝ => (0 : ℝ)) t₀ := contDiffAt_const
    have hpartial : ContDiffAt ℝ (7 : ℕ)
        (fun v : ℝ => fderiv ℝ (fun u : ℝ => extChartAt I α (f u v)) ((fun _ : ℝ => (0:ℝ)) v)) t₀ :=
      ContDiffAt.fderiv (𝕜 := ℝ)
        (f := fun v u : ℝ => extChartAt I α (f u v)) (g := fun _ : ℝ => (0 : ℝ))
        hjoint hg0 (by exact_mod_cast (by norm_num : (7 : ℕ) + 1 ≤ 8))
    have heval : ContDiffAt ℝ (7 : ℕ)
        (fun v : ℝ => (ContinuousLinearMap.apply ℝ E (1 : ℝ))
          (fderiv ℝ (fun u : ℝ => extChartAt I α (f u v)) 0)) t₀ :=
      (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp t₀ hpartial
    exact heval
  have hopen : IsOpen {v : ℝ | f 0 v ∈ (chartAt H α).source} :=
    hcentral.continuous.isOpen_preimage _ (chartAt H α).open_source
  have h0 : t₀ ∈ {v : ℝ | f 0 v ∈ (chartAt H α).source} := by
    change f 0 t₀ ∈ (chartAt H α).source; rw [hα]; exact mem_chart_source H (f 0 t₀)
  have heq : (chartRepAt (I := I) (fun v : ℝ => f 0 v)
      (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u v) 0 (1 : ℝ)) t₀)
        =ᶠ[𝓝 t₀] sec := by
    filter_upwards [hopen.mem_nhds h0] with v hv
    have hsrc : (fun u : ℝ => f u v) 0 ∈ (chartAt H α).source := hv
    have hbridge := MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
      (I := I) (M := M) (γ := fun u : ℝ => f u v) ((hslice_v v).mdifferentiableAt (by norm_num)) α
        hsrc
    change (trivializationAt E (TangentSpace I) ((fun v : ℝ => f 0 v) t₀)).continuousLinearMapAt ℝ
        ((fun v : ℝ => f 0 v) v) (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u v) 0 (1 : ℝ)) = sec v
    rw [hsec, show (fun v : ℝ => f 0 v) t₀ = α from hα.symm]
    have hcompfun : ((extChartAt I α) ∘ (fun u : ℝ => f u v))
        = (fun u : ℝ => extChartAt I α (f u v)) := rfl
    rw [hcompfun] at hbridge
    exact hbridge
  exact (heq.differentiableAt_iff).mpr (hsec_cdiff.differentiableAt (by simp))

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma velocityField_chartRep_differentiableAt
    (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (t₀ : ℝ) :
    DifferentiableAt ℝ
      (chartRepAt (I := I) (fun v : ℝ => f 0 v)
        (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) v (1 : ℝ)) t₀) t₀ := by
  classical
  set α : M := f 0 t₀ with hα
  have hcentral : ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ) (fun v : ℝ => f 0 v) := by
    have hincl : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ) (fun v : ℝ => ((0 : ℝ), v)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (hf : ContMDiff _ _ _ _).comp hincl
  set sec : ℝ → E := fun v : ℝ => fderiv ℝ (fun w : ℝ => extChartAt I α (f 0 w)) v (1 : ℝ)
    with hsec
  have hchartcurve_cdiff : ContDiffAt ℝ (8 : ℕ) (fun w : ℝ => extChartAt I α (f 0 w)) t₀ := by
    have hext : ContMDiffAt I 𝓘(ℝ, E) (8 : ℕ) (extChartAt I α) (f 0 t₀) :=
      (contMDiffAt_extChartAt (I := I) (x := α)).of_le (by exact_mod_cast le_top)
    have hcomp : ContMDiffAt (𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (8 : ℕ) (fun w : ℝ => extChartAt I α (f 0 w)) t₀ :=
      hext.comp t₀ hcentral.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  have hsec_cdiff : ContDiffAt ℝ (7 : ℕ) sec t₀ := by
    have hfd : ContDiffAt ℝ (7 : ℕ) (fderiv ℝ (fun w : ℝ => extChartAt I α (f 0 w))) t₀ :=
      hchartcurve_cdiff.fderiv_right (by exact_mod_cast (by norm_num : (7 : ℕ) + 1 ≤ 8))
    have heval : ContDiffAt ℝ (7 : ℕ)
        (fun v : ℝ => (ContinuousLinearMap.apply ℝ E (1 : ℝ))
          (fderiv ℝ (fun w : ℝ => extChartAt I α (f 0 w)) v)) t₀ :=
      (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp t₀ hfd
    exact heval
  have hopen : IsOpen {v : ℝ | f 0 v ∈ (chartAt H α).source} :=
    hcentral.continuous.isOpen_preimage _ (chartAt H α).open_source
  have h0 : t₀ ∈ {v : ℝ | f 0 v ∈ (chartAt H α).source} := by
    change f 0 t₀ ∈ (chartAt H α).source; rw [hα]; exact mem_chart_source H (f 0 t₀)
  have heq : (chartRepAt (I := I) (fun v : ℝ => f 0 v)
      (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) v (1 : ℝ)) t₀)
        =ᶠ[𝓝 t₀] sec := by
    filter_upwards [hopen.mem_nhds h0] with v hv
    have hsrc : (fun w : ℝ => f 0 w) v ∈ (chartAt H α).source := hv
    have hbridge := MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
      (I := I) (M := M) (γ := fun w : ℝ => f 0 w) (hcentral.mdifferentiableAt (by norm_num)) α hsrc
    change (trivializationAt E (TangentSpace I) ((fun v : ℝ => f 0 v) t₀)).continuousLinearMapAt ℝ
        ((fun v : ℝ => f 0 v) v) (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) v (1 : ℝ)) = sec v
    rw [hsec, show (fun v : ℝ => f 0 v) t₀ = α from hα.symm]
    have hcompfun : ((extChartAt I α) ∘ (fun w : ℝ => f 0 w))
        = (fun w : ℝ => extChartAt I α (f 0 w)) := rfl
    rw [hcompfun] at hbridge
    exact hbridge
  exact (heq.differentiableAt_iff).mpr (hsec_cdiff.differentiableAt (by simp))

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartCoord_transverseVelocity_contDiffAt
    (f : ℝ → ℝ → M) (hf : IsSmoothVariation (I := I) f) (t : ℝ) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ =>
        (trivializationAt E (TangentSpace I) (f 0 t)).continuousLinearMapAt ℝ (f p.1 p.2)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f w p.2) p.1 (1 : ℝ))) (0, t) := by
  classical
  set β : M := f 0 t with hβ
  have hsrc0 : f 0 t ∈ (chartAt H β).source := by rw [hβ]; exact mem_chart_source H (f 0 t)
  have hF : ContDiffAt ℝ (8 : ℕ) (fun p : ℝ × ℝ => extChartAt I β (f p.1 p.2)) (0, t) :=
    chartPulled_contDiffAt_infty (I := I) f hf β 0 t hsrc0
  have hfd : ContDiffAt ℝ (7 : ℕ) (fderiv ℝ (fun q : ℝ × ℝ => extChartAt I β (f q.1 q.2))) (0, t) :=
    hF.fderiv_right (m := (7 : ℕ)) (by exact_mod_cast (by norm_num : (7 : ℕ) + 1 ≤ 8))
  have hYmodel : ContDiffAt ℝ 2 (fun p : ℝ × ℝ =>
      fderiv ℝ (fun q : ℝ × ℝ => extChartAt I β (f q.1 q.2)) p (1, 0)) (0, t) :=
    ((ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).contDiff.contDiffAt.comp (0, t)
      hfd).of_le (by norm_cast)
  have hslice_v : ∀ v : ℝ, ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ) (fun w : ℝ => f w v) := by
    intro v
    have hincl : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ) (fun w : ℝ => (w, v)) :=
      contMDiff_id.prodMk contMDiff_const
    exact (hf : ContMDiff _ _ _ _).comp hincl
  have hf_cont : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := hf.continuous
  have hopen : IsOpen {p : ℝ × ℝ | f p.1 p.2 ∈ (chartAt H β).source} :=
    hf_cont.isOpen_preimage _ (chartAt H β).open_source
  have hmem0 : (0, t) ∈ {p : ℝ × ℝ | f p.1 p.2 ∈ (chartAt H β).source} := by
    change f 0 t ∈ (chartAt H β).source; exact hsrc0
  have heq : (fun p : ℝ × ℝ =>
      (trivializationAt E (TangentSpace I) β).continuousLinearMapAt ℝ (f p.1 p.2)
        (mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f w p.2) p.1 (1 : ℝ)))
        =ᶠ[𝓝 (0, t)]
      (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => extChartAt I β (f q.1 q.2)) p (1, 0)) := by
    filter_upwards [hopen.mem_nhds hmem0] with p hp
    have hsrc : (fun w : ℝ => f w p.2) p.1 ∈ (chartAt H β).source := hp
    have hbridge := MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
      (I := I) (M := M) (γ := fun w : ℝ => f w p.2) ((hslice_v p.2).mdifferentiableAt (by norm_num))
        β hsrc
    have hcompfun : ((extChartAt I β) ∘ (fun w : ℝ => f w p.2))
        = (fun w : ℝ => extChartAt I β (f w p.2)) := rfl
    rw [hcompfun] at hbridge
    rw [hbridge]
    have hdiffJoint : DifferentiableAt ℝ (fun q : ℝ × ℝ => extChartAt I β (f q.1 q.2)) p := by
      have hC1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => extChartAt I β (f q.1 q.2)) p :=
        (chartPulled_contDiffAt_infty (I := I) f hf β p.1 p.2 hsrc).of_le (by norm_cast)
      exact hC1.differentiableAt (by simp)
    have hincl : HasFDerivAt (fun w : ℝ => (w, p.2)) (ContinuousLinearMap.inl ℝ ℝ ℝ) p.1 :=
      hasFDerivAt_prodMk_left p.1 p.2
    have hG : HasFDerivAt (fun q : ℝ × ℝ => extChartAt I β (f q.1 q.2))
        (fderiv ℝ (fun q : ℝ × ℝ => extChartAt I β (f q.1 q.2)) p) p :=
      hdiffJoint.hasFDerivAt
    have hch := hG.comp p.1 hincl
    have hcompfun2 : (fun w : ℝ => extChartAt I β (f w p.2))
        = (fun q : ℝ × ℝ => extChartAt I β (f q.1 q.2)) ∘ (fun w : ℝ => (w, p.2)) := rfl
    rw [hcompfun2, hch.fderiv]
    simp [ContinuousLinearMap.inl]
  exact hYmodel.congr_of_eventuallyEq heq


open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma variationField_covDeriv_chartRep_differentiableAt
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (t : ℝ) :
    DifferentiableAt ℝ
      (chartRepAt (I := I) (fun v : ℝ => f 0 v)
        (fun v : ℝ => covDerivAlong (I := I) g (fun w : ℝ => f 0 w)
          (fun w : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u w) 0 (1 : ℝ)) v) t) t := by
  have hcentral : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (fun s : ℝ => f 0 s) :=
    (hf : ContMDiff _ _ _ _).comp (contMDiff_const.prodMk contMDiff_id)
  let V : ∀ s : ℝ, TangentSpace I (f 0 s) := fun s =>
    mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => f u s) 0 (1 : ℝ)
  have hrep : ContDiffAt ℝ 2
      (chartRepAt (I := I) (fun s : ℝ => f 0 s) V t) t := by
    have hjoint := chartCoord_transverseVelocity_contDiffAt (I := I) f hf t
    have hincl : ContDiffAt ℝ 2 (fun s : ℝ => ((0 : ℝ), s)) t :=
      (contDiff_const.prodMk contDiff_id).contDiffAt
    exact hjoint.comp t hincl
  have hV : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun s => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (f 0 s) (V s) : TangentBundle I M)) t :=
    contMDiffAt_tangentField_iff.mpr
      ⟨hcentral.contMDiffAt.of_le (by norm_num), hrep⟩
  exact (mdifferentiableAt_tangentField_iff.mp
    ((contMDiffAt_covDerivAlong (I := I) g (m := 1) (n := 2)
      (by norm_num) hV).mdifferentiableAt one_ne_zero)).2


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma g_inner_along_curve_contMDiff
    {n : WithTop ℕ∞} [ENat.LEInfty n] (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {v w : ∀ t : ℝ, TangentSpace I (γ t)}
    (hv : ContMDiff (𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) n (fun t : ℝ => (TotalSpace.mk' E
      (E := (TangentSpace I : M → Type _)) (γ t) (v t) : TangentBundle I M)))
    (hw : ContMDiff (𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) n (fun t : ℝ => (TotalSpace.mk' E
      (E := (TangentSpace I : M → Type _)) (γ t) (w t) : TangentBundle I M))) :
    ContDiff ℝ n (fun t : ℝ => g.inner (γ t) (v t) (w t)) := by
  let rb : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hinner := ContMDiff.inner_bundle (F := E) (B := M)
    (E := (TangentSpace I : M → Type _)) (b := γ) (v := v) (w := w) hv hw
  have hcm : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) n (fun t : ℝ => g.inner (γ t) (v t) (w t)) := by
    refine hinner.congr (fun t => ?_); rfl
  rw [← contMDiff_iff_contDiff]; exact hcm

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma velocityChartRep_differentiableAt_of_contMDiffAt2
    (γ : ℝ → M) (t₀ : ℝ) (hγC2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t₀) :
    DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun u : ℝ => mfderiv 𝓘(ℝ, ℝ) I γ u (1 : ℝ)) t₀) t₀ := by
  unfold chartRepAt
  exact MFDerivAlongCurve.velocity_coord_diff (I := I) γ t₀ hγC2


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma variationFieldChartRep_differentiableAt_of_contDiffAt2
    (f : ℝ → ℝ → M) (t₀ : ℝ)
    (hF2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => extChartAt I (f 0 t₀) (f q.1 q.2)) (0, t₀))
    (hcentral_cont : ContinuousAt (fun v : ℝ => f 0 v) t₀)
    (hslice_v : ∀ᶠ v in nhds t₀, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u : ℝ => f u v) 0) :
    DifferentiableAt ℝ
      (chartRepAt (I := I) (fun v : ℝ => f 0 v)
        (fun v : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => f u v) 0 (1 : ℝ)) t₀) t₀ := by
  set α : M := f 0 t₀ with hα
  have hjoint : ContDiffAt ℝ 2
      (Function.uncurry (fun v u : ℝ => extChartAt I α (f u v))) (t₀, (0 : ℝ)) := by
    have hswap : ContDiffAt ℝ 2
        ((fun q : ℝ × ℝ => extChartAt I α (f q.1 q.2)) ∘ (fun q : ℝ × ℝ => (q.2, q.1)))
        (t₀, (0 : ℝ)) :=
      hF2.comp (t₀, (0 : ℝ)) ((contDiffAt_snd).prodMk (contDiffAt_fst))
    exact hswap
  have hg0 : ContDiffAt ℝ 1 (fun _ : ℝ => (0 : ℝ)) t₀ := contDiffAt_const
  have hpartial : ContDiffAt ℝ 1
      (fun v : ℝ => fderiv ℝ (fun u : ℝ => extChartAt I α (f u v))
        ((fun _ : ℝ => (0 : ℝ)) v)) t₀ :=
    ContDiffAt.fderiv (𝕜 := ℝ) (f := fun v u : ℝ => extChartAt I α (f u v))
      (g := fun _ : ℝ => (0 : ℝ)) hjoint hg0 (by norm_num)
  set sec : ℝ → E := fun v : ℝ => fderiv ℝ (fun u : ℝ => extChartAt I α (f u v)) 0 (1 : ℝ)
    with hsec
  have hsec_c1 : ContDiffAt ℝ 1 sec t₀ :=
    (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp t₀ hpartial
  have hsrc_nhds : {v : ℝ | f 0 v ∈ (chartAt H α).source} ∈ nhds t₀ := by
    refine hcentral_cont.preimage_mem_nhds ?_
    rw [hα]; exact (chartAt H α).open_source.mem_nhds (mem_chart_source H (f 0 t₀))
  have heq : (chartRepAt (I := I) (fun v : ℝ => f 0 v)
      (fun v : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => f u v) 0 (1 : ℝ)) t₀) =ᶠ[nhds t₀] sec := by
    filter_upwards [hsrc_nhds, hslice_v] with v hv hslice_v_v
    have hsrc : (fun u : ℝ => f u v) 0 ∈ (chartAt H α).source := hv
    have hbridge := chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
      (I := I) (M := M) (γ := fun u : ℝ => f u v) hslice_v_v α (t := 0) hsrc
    change (trivializationAt E (TangentSpace I) ((fun v : ℝ => f 0 v) t₀)).continuousLinearMapAt ℝ
        ((fun v : ℝ => f 0 v) v) (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => f u v) 0 (1 : ℝ)) = sec v
    rw [hsec, show (fun v : ℝ => f 0 v) t₀ = α from hα.symm]
    have hcompfun : ((extChartAt I α) ∘ (fun u : ℝ => f u v))
        = (fun u : ℝ => extChartAt I α (f u v)) := rfl
    rw [hcompfun] at hbridge
    exact hbridge
  exact (heq.differentiableAt_iff).mpr (hsec_c1.differentiableAt (by norm_num))


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma longitVelocityChartRep_differentiableAt_of_contDiffAt2
    (f : ℝ → ℝ → M) (t₀ : ℝ)
    (hF2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => extChartAt I (f 0 t₀) (f q.1 q.2)) (0, t₀))
    (htransverse_cont : ContinuousAt (fun s : ℝ => f s t₀) 0)
    (hslice_u : ∀ᶠ s in nhds (0 : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u : ℝ => f s u) t₀) :
    DifferentiableAt ℝ
      (chartRepAt (I := I) (fun s : ℝ => f s t₀)
        (fun s : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => f s u) t₀ (1 : ℝ)) 0) 0 := by
  set α : M := f 0 t₀ with hα
  have hjoint : ContDiffAt ℝ 2
      (Function.uncurry (fun s u : ℝ => extChartAt I α (f s u))) (0, t₀) := hF2
  have hg0 : ContDiffAt ℝ 1 (fun _ : ℝ => t₀) 0 := contDiffAt_const
  have hpartial : ContDiffAt ℝ 1
      (fun s : ℝ => fderiv ℝ (fun u : ℝ => extChartAt I α (f s u))
        ((fun _ : ℝ => t₀) s)) 0 :=
    ContDiffAt.fderiv (𝕜 := ℝ) (f := fun s u : ℝ => extChartAt I α (f s u))
      (g := fun _ : ℝ => t₀) hjoint hg0 (by norm_num)
  set sec : ℝ → E := fun s : ℝ => fderiv ℝ (fun u : ℝ => extChartAt I α (f s u)) t₀ (1 : ℝ)
    with hsec
  have hsec_c1 : ContDiffAt ℝ 1 sec 0 :=
    (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp 0 hpartial
  have hsrc_nhds : {s : ℝ | f s t₀ ∈ (chartAt H α).source} ∈ nhds (0 : ℝ) := by
    refine htransverse_cont.preimage_mem_nhds ?_
    rw [hα]; exact (chartAt H α).open_source.mem_nhds (mem_chart_source H (f 0 t₀))
  have heq : (chartRepAt (I := I) (fun s : ℝ => f s t₀)
      (fun s : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => f s u) t₀ (1 : ℝ)) 0) =ᶠ[nhds 0] sec := by
    filter_upwards [hsrc_nhds, hslice_u] with s hs hslice_u_s
    have hsrc : (fun u : ℝ => f s u) t₀ ∈ (chartAt H α).source := hs
    have hbridge := chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
      (I := I) (M := M) (γ := fun u : ℝ => f s u) hslice_u_s α (t := t₀) hsrc
    change (trivializationAt E (TangentSpace I) ((fun s : ℝ => f s t₀) 0)).continuousLinearMapAt ℝ
        ((fun s : ℝ => f s t₀) s) (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => f s u) t₀ (1 : ℝ)) = sec s
    rw [hsec, show (fun s : ℝ => f s t₀) 0 = α from hα.symm]
    have hcompfun : ((extChartAt I α) ∘ (fun u : ℝ => f s u))
        = (fun u : ℝ => extChartAt I α (f s u)) := rfl
    rw [hcompfun] at hbridge
    exact hbridge
  exact (heq.differentiableAt_iff).mpr (hsec_c1.differentiableAt (by norm_num))


omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem hasDerivAt_inner_velocity_variationField
    (g : SmoothRiemannianMetric I M) (F : ℝ → ℝ → M) (t₀ c : ℝ)
    (hFjoint : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 2
      (fun q : ℝ × ℝ => F q.1 q.2) (0, t₀))
    (hslice_u_all : ∀ s : ℝ, ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun u : ℝ => F s u) t₀)
    (hslice_v_ev : ∀ᶠ v' in nhds t₀,
      ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun u : ℝ => F u v') 0)
    (hcentral_geo : HasGeodesicEquationAt (I := I) g (fun t : ℝ => F 0 t) t₀)
    (hspeed : HasDerivAt
      (fun s : ℝ => g.inner (F s t₀)
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => F s u) t₀ (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => F s u) t₀ (1 : ℝ))) (2 * c) 0) :
    HasDerivAt
      (fun t : ℝ => g.inner (F 0 t)
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => F 0 u) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => F u t) 0 (1 : ℝ))) c t₀ := by
  classical
  have hF2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => extChartAt I (F 0 t₀) (F q.1 q.2)) (0, t₀) := by
    have hext : ContMDiffAt I 𝓘(ℝ, E) 2 (extChartAt I (F 0 t₀)) (F 0 t₀) :=
      contMDiffAt_extChartAt (I := I) (x := F 0 t₀)
    have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 2
        (fun q : ℝ × ℝ => extChartAt I (F 0 t₀) (F q.1 q.2)) (0, t₀) :=
      hext.comp (0, t₀) hFjoint
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hcomp
  have htransverse_cont : ContinuousAt (fun s : ℝ => F s t₀) 0 := by
    have hincl : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 2 (fun s : ℝ => (s, t₀)) 0 :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    exact (hFjoint.comp 0 hincl).continuousAt
  have hcentral_cont : ContinuousAt (fun u : ℝ => F 0 u) t₀ := by
    have hincl : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 2 (fun u : ℝ => ((0 : ℝ), u)) t₀ :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    exact (hFjoint.comp t₀ hincl).continuousAt
  have hslice_u_ev : ∀ᶠ s in nhds (0 : ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun u : ℝ => F s u) t₀ :=
    Filter.Eventually.of_forall hslice_u_all
  have hcommute :
      covDerivAlong (I := I) g (fun s : ℝ => F s t₀)
          (fun s : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => F s u) t₀ (1 : ℝ)) 0
        = covDerivAlong (I := I) g (fun u : ℝ => F 0 u)
          (fun u : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => F s u) 0 (1 : ℝ)) t₀ :=
    covDerivAlong_commute_transverse_longitudinal_of_variation (I := I) g F t₀ hF2 hslice_u_ev
      hslice_v_ev
      htransverse_cont hcentral_cont
  set γ : ℝ → M := fun t : ℝ => F 0 t with hγ
  set V : ∀ t, TangentSpace I (γ t) :=
    fun t : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => F 0 u) t (1 : ℝ) with hVdef
  set W : ∀ t, TangentSpace I (γ t) :=
    fun t : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => F u t) 0 (1 : ℝ) with hWdef
  have hγC2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t₀ := hslice_u_all 0
  have hγgeo : HasGeodesicEquationAt (I := I) g γ t₀ := hcentral_geo
  have hVdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ V t₀) t₀ :=
    velocityChartRep_differentiableAt_of_contMDiffAt2 (I := I) γ t₀ hγC2
  have hWdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ W t₀) t₀ := by
    have hslice_v_md : ∀ᶠ v' in nhds t₀,
        MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u : ℝ => F u v') 0 := by
      filter_upwards [hslice_v_ev] with v' hv' using hv'.mdifferentiableAt (by decide)
    exact variationFieldChartRep_differentiableAt_of_contDiffAt2 (I := I) F t₀ hF2
      hcentral_cont hslice_v_md
  have hchartDeriv : DifferentiableAt ℝ (chartCurve (I := I) (γ t₀) γ) t₀ := by
    have hmdiff : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 ((extChartAt I (γ t₀)) ∘ γ) t₀ :=
      (contMDiffAt_extChartAt (I := I) (x := γ t₀) (n := 2)).comp t₀ hγC2
    exact (contMDiffAt_iff_contDiffAt.mp hmdiff).differentiableAt (by norm_num)
  have hφ_mc := metric_compat_hasDerivAt_inner_of_chartCurveDeriv (I := I) g γ V W t₀
    hγC2.continuousAt hchartDeriv hVdiff hWdiff
  have hVcov0 : covDerivAlong (I := I) g γ V t₀ = 0 :=
    covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two (I := I) g γ t₀ hγC2 hγgeo
  have hWcov_eq : covDerivAlong (I := I) g γ W t₀
      = covDerivAlong (I := I) g (fun s : ℝ => F s t₀)
          (fun s : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => F s u) t₀ (1 : ℝ)) 0 :=
    hcommute.symm
  set σ : ℝ → M := fun s : ℝ => F s t₀ with hσ
  set U : ∀ s, TangentSpace I (σ s) :=
    fun s : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => F s u) t₀ (1 : ℝ) with hUdef
  have hU0_eq_Vt₀ : U 0 = V t₀ := rfl
  have hσC2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 σ 0 := by
    have hincl : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 2 (fun s : ℝ => (s, t₀)) 0 :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    exact hFjoint.comp 0 hincl
  have hσchartDeriv : DifferentiableAt ℝ (chartCurve (I := I) (σ 0) σ) 0 := by
    have hmdiff : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 ((extChartAt I (σ 0)) ∘ σ) 0 :=
      (contMDiffAt_extChartAt (I := I) (x := σ 0) (n := 2)).comp 0 hσC2
    exact (contMDiffAt_iff_contDiffAt.mp hmdiff).differentiableAt (by norm_num)
  have hslice_u_md : ∀ᶠ s in nhds (0 : ℝ),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u : ℝ => F s u) t₀ := by
    filter_upwards [hslice_u_ev] with s hs using hs.mdifferentiableAt (by decide)
  have hUdiff : DifferentiableAt ℝ (chartRepAt (I := I) σ U 0) 0 :=
    longitVelocityChartRep_differentiableAt_of_contDiffAt2 (I := I) F t₀ hF2
      htransverse_cont hslice_u_md
  have hσ_mc := metric_compat_hasDerivAt_inner_of_chartCurveDeriv (I := I) g σ U U 0
    hσC2.continuousAt hσchartDeriv hUdiff hUdiff
  have hspeed_hasDerivAt :
      HasDerivAt (fun s : ℝ => g.inner (σ s) (U s) (U s)) (2 * c) 0 := hspeed
  have hcov_val :
      g.inner (σ 0) (covDerivAlong (I := I) g σ U 0) (U 0)
        + g.inner (σ 0) (U 0) (covDerivAlong (I := I) g σ U 0)
      = 2 * c :=
    hσ_mc.unique hspeed_hasDerivAt
  have hσ0 : σ 0 = γ t₀ := rfl
  have hcov_symm :
      g.inner (σ 0) (U 0) (covDerivAlong (I := I) g σ U 0)
        = g.inner (σ 0) (covDerivAlong (I := I) g σ U 0) (U 0) :=
    g.symm (σ 0) (U 0) (covDerivAlong (I := I) g σ U 0)
  have hcov_single :
      g.inner (σ 0) (U 0) (covDerivAlong (I := I) g σ U 0) = c := by
    have h2 : 2 * g.inner (σ 0) (U 0) (covDerivAlong (I := I) g σ U 0)
        = 2 * c :=
      (two_mul _).trans
        ((congrArg (fun z : ℝ => z + g.inner (σ 0) (U 0)
          (covDerivAlong (I := I) g σ U 0)) hcov_symm).trans hcov_val)
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) h2
  have hsecond_term :
      g.inner (γ t₀) (V t₀) (covDerivAlong (I := I) g γ W t₀) = c :=
    (congrArg (fun z : E => g.inner (γ t₀) (V t₀) z) hWcov_eq).trans hcov_single
  have hfirst_term :
      g.inner (γ t₀) (covDerivAlong (I := I) g γ V t₀) (W t₀) = 0 := by
    rw [hVcov0]
    simp only [map_zero, zero_apply]
  have hφ_value :
      g.inner (γ t₀) (covDerivAlong (I := I) g γ V t₀) (W t₀)
        + g.inner (γ t₀) (V t₀) (covDerivAlong (I := I) g γ W t₀)
      = c := by
    rw [hfirst_term, hsecond_term, zero_add]
  change HasDerivAt (fun t : ℝ => g.inner (γ t) (V t) (W t)) c t₀
  exact hφ_value ▸ hφ_mc



omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem first_variation_of_arcLength_fixed_endpoints
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L : ℝ)
    (hf : IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hfix0 : ∀ s : ℝ, f s 0 = f 0 0) (hfixL : ∀ s : ℝ, f s L = f 0 L)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (f 0 t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ)) = 1) :
    HasDerivAt (fun s : ℝ => arcLength (I := I) g (fun t : ℝ => f s t) 0 L)
      (- ∫ t in (0 : ℝ)..L,
        g.inner (f 0 t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ))
          (DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.covDerivAlong
            (I := I) g (fun v : ℝ => f 0 v)
            (fun v : ℝ =>
              mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) v (1 : ℝ)) t)) 0 := by
  classical
  open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
  set γ : ℝ → M := fun v : ℝ => f 0 v with hγ_def
  set V : ∀ t : ℝ, TangentSpace I (γ t) :=
    fun t : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ) with hV_def
  set γ' : ∀ t : ℝ, TangentSpace I (γ t) :=
    fun t : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) t (1 : ℝ) with hγ'_def
  have hUnit' : ∀ t ∈ Set.Icc (0 : ℝ) L, speedSq (I := I) g f 0 t = 1 := by
    intro t ht; exact hUnit t ht
  have harc : (fun s : ℝ => arcLength (I := I) g (fun t : ℝ => f s t) 0 L)
      = (fun s : ℝ => ∫ t in (0 : ℝ)..L, Real.sqrt (speedSq (I := I) g f s t)) := by
    funext s; exact arcLength_slice_eq_integral_sqrt_speedSq (I := I) g f s L
  rw [harc]
  have hS2 := speedIntegral_hasDerivAt (I := I) g f L hf hL hUnit'
  have hsqrt1 : ∀ t ∈ Set.Icc (0 : ℝ) L, Real.sqrt (speedSq (I := I) g f 0 t) = 1 := by
    intro t ht; rw [hUnit' t ht, Real.sqrt_one]
  have hintegrand_eq : Set.EqOn
      (fun t : ℝ =>
        (2 * g.inner (f 0 t)
          (covDerivAlong (I := I) g (fun s : ℝ => f s t)
            (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ)))
          / (2 * Real.sqrt (speedSq (I := I) g f 0 t)))
      (fun t : ℝ => g.inner (γ t) (covDerivAlong (I := I) g γ V t) (γ' t))
      (Set.uIcc 0 L) := by
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hL)] at ht
    simp only []
    rw [hsqrt1 t ht, mul_one]
    have hcomm := commute_ds_dt_intrinsic (I := I) g f hf t
    rw [show covDerivAlong (I := I) g (fun s : ℝ => f s t)
          (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0
        = covDerivAlong (I := I) g γ V t from by
      rw [hcomm, hγ_def, hV_def]]
    rw [hγ'_def, hγ_def]
    ring
  rw [intervalIntegral.integral_congr hintegrand_eq] at hS2
  have hγ_smooth : ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ) γ := by
    have hincl : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ) (fun v : ℝ => ((0 : ℝ), v)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (hf : ContMDiff _ _ _ _).comp hincl
  have hVdiff : ∀ t₀ : ℝ, DifferentiableAt ℝ (chartRepAt (I := I) γ V t₀) t₀ := by
    intro t₀; rw [hγ_def, hV_def]
    exact variationField_chartRep_differentiableAt (I := I) f hf t₀
  have hγ'diff : ∀ t₀ : ℝ, DifferentiableAt ℝ (chartRepAt (I := I) γ γ' t₀) t₀ := by
    intro t₀; rw [hγ_def, hγ'_def]
    exact velocityField_chartRep_differentiableAt (I := I) f hf t₀
  have hbdry : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun s : ℝ => g.inner (γ s) (V s) (γ' s))
        (g.inner (γ t) (covDerivAlong (I := I) g γ V t) (γ' t)
          + g.inner (γ t) (V t) (covDerivAlong (I := I) g γ γ' t)) t := by
    intro t _ht
    exact metric_compat_hasDerivAt_inner (I := I) (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 8)) g
      γ V γ' t hγ_smooth (hVdiff t) (hγ'diff t)
  have hV0 : V 0 = 0 := by
    change mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u 0) 0 (1 : ℝ) = 0
    have hconst : (fun u : ℝ => f u 0) = (fun _ : ℝ => f 0 0) := by funext u; exact hfix0 u
    rw [hconst, mfderiv_const]; rfl
  have hVL : V L = 0 := by
    change mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u L) 0 (1 : ℝ) = 0
    have hconst : (fun u : ℝ => f u L) = (fun _ : ℝ => f 0 L) := by funext u; exact hfixL u
    rw [hconst, mfderiv_const]; rfl
  set hbd : ℝ → ℝ := fun s : ℝ => g.inner (γ s) (V s) (γ' s) with hbd_def
  set hbd' : ℝ → ℝ := fun t : ℝ =>
    g.inner (γ t) (covDerivAlong (I := I) g γ V t) (γ' t)
      + g.inner (γ t) (V t) (covDerivAlong (I := I) g γ γ' t) with hbd'_def
  have hfswap : IsSmoothVariation (I := I) (fun a b : ℝ => f b a) := by
    have hswapmap : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
        (fun q : ℝ × ℝ => (q.2, q.1)) := contMDiff_snd.prodMk contMDiff_fst
    exact (hf : ContMDiff _ _ _ _).comp hswapmap
  have hVtotal : ContMDiff (𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) (7 : ℕ) (fun t : ℝ =>
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (V t) : TangentBundle I M)) := by
    have hbase := velocity_totalSpace_contMDiff (I := I) (M := M) (fun a b : ℝ => f b a) hfswap
    have hcomp := hbase.comp
      (contMDiff_id.prodMk contMDiff_const : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (7 : ℕ)
        (fun t : ℝ => (t, (0 : ℝ))))
    refine hcomp.congr (fun t => ?_)
    rfl
  have hγ'total : ContMDiff (𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) (7 : ℕ) (fun t : ℝ =>
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (γ' t) : TangentBundle I
        M)) := by
    have hbase := velocity_totalSpace_contMDiff (I := I) (M := M) f hf
    have hcomp := hbase.comp
      (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (7 : ℕ)
        (fun t : ℝ => ((0 : ℝ), t)))
    refine hcomp.congr (fun t => ?_)
    rfl
  have hbd_contdiff : ContDiff ℝ (7 : ℕ) hbd :=
    g_inner_along_curve_contMDiff (I := I) (M := M) g hVtotal hγ'total
  have hderiv_cont : Continuous (deriv hbd) := hbd_contdiff.continuous_deriv (by norm_num)
  have hbd'_eq_deriv : ∀ t : ℝ, hbd' t = deriv hbd t := by
    intro t
    have hd : HasDerivAt hbd (hbd' t) t := by
      have := metric_compat_hasDerivAt_inner (I := I)
        (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 8)) g γ V γ' t hγ_smooth (hVdiff t) (hγ'diff t)
      exact this
    exact (hd.deriv).symm
  have hbd'_cont : Continuous hbd' := by
    refine hderiv_cont.congr (fun t => (hbd'_eq_deriv t).symm)
  have hbd'_int : IntervalIntegrable hbd' MeasureTheory.volume 0 L :=
    hbd'_cont.continuousOn.intervalIntegrable
  have hFTC : (∫ t in (0 : ℝ)..L, hbd' t) = hbd L - hbd 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) hbd'_int
    exact metric_compat_hasDerivAt_inner (I := I) (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 8)) g
      γ V γ' t hγ_smooth (hVdiff t) (hγ'diff t)
  have hbdL0 : hbd L = 0 := by
    change g.inner (γ L) (V L) (γ' L) = 0
    rw [hVL, map_zero, zero_apply]
  have hbd00 : hbd 0 = 0 := by
    change g.inner (γ 0) (V 0) (γ' 0) = 0
    rw [hV0, map_zero, zero_apply]
  rw [hbdL0, hbd00, sub_zero] at hFTC
  set A : ℝ → ℝ := fun t : ℝ => g.inner (γ t) (covDerivAlong (I := I) g γ V t) (γ' t)
    with hA_def
  set D2num : ℝ → ℝ := fun t : ℝ =>
    2 * g.inner (f 0 t)
      (covDerivAlong (I := I) g (fun s : ℝ => f s t)
        (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0)
      (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ)) with hD2num_def
  have hG : ContDiff ℝ (7 : ℕ) (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) :=
    speedSq_contDiff (I := I) (M := M) g f hf
  have hD2num_eq : ∀ t : ℝ,
      D2num t = fderiv ℝ (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (0, t) (1, 0) := by
    intro t
    have hS1 := speedSq_hasDerivAt (I := I) g f t hf
    have hslice : HasDerivAt
        (fun u : ℝ => (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (u, t))
        (fderiv ℝ (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (0, t) (1, 0)) 0 := by
      have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (0, t) :=
        (hG.differentiable (by simp)).differentiableAt
      have := TwoParameterDerivative.hasDerivAt_slice_fst
        (fun u v : ℝ => speedSq (I := I) g f u v) 0 t hdiff
      simpa using this
    have hS1' : HasDerivAt
        (fun u : ℝ => (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (u, t)) (D2num t) 0 := by
      simpa [hD2num_def] using hS1
    exact hS1'.unique hslice
  have hD2num_cont : Continuous D2num := by
    have hc : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ =>
        speedSq (I := I) g f q.1 q.2) p) := hG.continuous_fderiv (by simp)
    have hcapp : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ =>
        speedSq (I := I) g f q.1 q.2) p (1, 0)) := hc.clm_apply continuous_const
    have : Continuous (fun t : ℝ =>
        fderiv ℝ (fun q : ℝ × ℝ => speedSq (I := I) g f q.1 q.2) (0, t) (1, 0)) :=
      hcapp.comp (continuous_const.prodMk continuous_id)
    exact this.congr (fun t => (hD2num_eq t).symm)
  have hA_eq_half : ∀ t : ℝ, A t = D2num t / 2 := by
    intro t
    change g.inner (γ t) (covDerivAlong (I := I) g γ V t) (γ' t)
      = (2 * g.inner (f 0 t)
          (covDerivAlong (I := I) g (fun s : ℝ => f s t)
            (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ))) / 2
    have hcomm := commute_ds_dt_intrinsic (I := I) g f hf t
    rw [show covDerivAlong (I := I) g γ V t
        = covDerivAlong (I := I) g (fun s : ℝ => f s t)
            (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0 from by
      rw [hγ_def, hV_def]; rw [hcomm]]
    rw [hγ'_def, hγ_def]; ring
  have hA_cont : Continuous A := by
    have : A = (fun t : ℝ => D2num t / 2) := by funext t; exact hA_eq_half t
    rw [this]; exact hD2num_cont.div_const 2
  have hA_int : IntervalIntegrable A MeasureTheory.volume 0 L :=
    hA_cont.continuousOn.intervalIntegrable
  set B : ℝ → ℝ := fun t : ℝ => g.inner (γ t) (V t) (covDerivAlong (I := I) g γ γ' t)
    with hB_def
  have hB_eq : ∀ t : ℝ, B t = hbd' t - A t := by
    intro t; rw [hB_def, hbd'_def, hA_def]; ring
  have hB_cont : Continuous B := by
    have : B = (fun t : ℝ => hbd' t - A t) := by funext t; exact hB_eq t
    rw [this]; exact hbd'_cont.sub hA_cont
  have hB_int : IntervalIntegrable B MeasureTheory.volume 0 L :=
    hB_cont.continuousOn.intervalIntegrable
  have hsplit : (∫ t in (0 : ℝ)..L, hbd' t)
      = (∫ t in (0 : ℝ)..L, A t) + (∫ t in (0 : ℝ)..L, B t) := by
    rw [← intervalIntegral.integral_add hA_int hB_int]
  rw [hsplit] at hFTC
  have hAB : (∫ t in (0 : ℝ)..L, A t) = - (∫ t in (0 : ℝ)..L, B t) := by linarith [hFTC]
  have hS2A : HasDerivAt
      (fun s : ℝ => ∫ t in (0 : ℝ)..L, Real.sqrt (speedSq (I := I) g f s t))
      (∫ t in (0 : ℝ)..L, A t) 0 := hS2
  rw [hAB] at hS2A
  exact hS2A

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem first_variation_of_arcLength_free_endpoints
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L : ℝ)
    (hf : IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (f 0 t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ)) = 1) :
    HasDerivAt (fun s : ℝ => arcLength (I := I) g (fun t : ℝ => f s t) 0 L)
      ( (g.inner (f 0 L)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u L) 0 (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) L (1 : ℝ))
         - g.inner (f 0 0)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u 0) 0 (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) 0 (1 : ℝ)))
        - ∫ t in (0 : ℝ)..L,
          g.inner (f 0 t)
            (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ))
            (DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.covDerivAlong
              (I := I) g (fun v : ℝ => f 0 v)
              (fun v : ℝ =>
                mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) v (1 : ℝ)) t)) 0 := by
  classical
  open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
  set γ : ℝ → M := fun v : ℝ => f 0 v with hγ_def
  set V : ∀ t : ℝ, TangentSpace I (γ t) :=
    fun t : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ) with hV_def
  set γ' : ∀ t : ℝ, TangentSpace I (γ t) :=
    fun t : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) t (1 : ℝ) with hγ'_def
  have hUnit' : ∀ t ∈ Set.Icc (0 : ℝ) L, speedSq (I := I) g f 0 t = 1 := by
    intro t ht; exact hUnit t ht
  have harc : (fun s : ℝ => arcLength (I := I) g (fun t : ℝ => f s t) 0 L)
      = (fun s : ℝ => ∫ t in (0 : ℝ)..L, Real.sqrt (speedSq (I := I) g f s t)) := by
    funext s; exact arcLength_slice_eq_integral_sqrt_speedSq (I := I) g f s L
  rw [harc]
  have hS2 := speedIntegral_hasDerivAt (I := I) g f L hf hL hUnit'
  have hsqrt1 : ∀ t ∈ Set.Icc (0 : ℝ) L, Real.sqrt (speedSq (I := I) g f 0 t) = 1 := by
    intro t ht; rw [hUnit' t ht, Real.sqrt_one]
  have hintegrand_eq : Set.EqOn
      (fun t : ℝ =>
        (2 * g.inner (f 0 t)
          (covDerivAlong (I := I) g (fun s : ℝ => f s t)
            (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ)))
          / (2 * Real.sqrt (speedSq (I := I) g f 0 t)))
      (fun t : ℝ => g.inner (γ t) (covDerivAlong (I := I) g γ V t) (γ' t))
      (Set.uIcc 0 L) := by
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hL)] at ht
    simp only []
    rw [hsqrt1 t ht, mul_one]
    have hcomm := commute_ds_dt_intrinsic (I := I) g f hf t
    rw [show covDerivAlong (I := I) g (fun s : ℝ => f s t)
          (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0
        = covDerivAlong (I := I) g γ V t from by
      rw [hcomm, hγ_def, hV_def]]
    rw [hγ'_def, hγ_def]
    ring
  rw [intervalIntegral.integral_congr hintegrand_eq] at hS2
  have hγ_smooth : ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ) γ := by
    have hincl : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ) (fun v : ℝ => ((0 : ℝ), v)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (hf : ContMDiff _ _ _ _).comp hincl
  have hVdiff : ∀ t₀ : ℝ, DifferentiableAt ℝ (chartRepAt (I := I) γ V t₀) t₀ := by
    intro t₀; rw [hγ_def, hV_def]
    exact variationField_chartRep_differentiableAt (I := I) f hf t₀
  have hγ'diff : ∀ t₀ : ℝ, DifferentiableAt ℝ (chartRepAt (I := I) γ γ' t₀) t₀ := by
    intro t₀; rw [hγ_def, hγ'_def]
    exact velocityField_chartRep_differentiableAt (I := I) f hf t₀
  have hbdry : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun s : ℝ => g.inner (γ s) (V s) (γ' s))
        (g.inner (γ t) (covDerivAlong (I := I) g γ V t) (γ' t)
          + g.inner (γ t) (V t) (covDerivAlong (I := I) g γ γ' t)) t := by
    intro t _ht
    exact metric_compat_hasDerivAt_inner (I := I) (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 8)) g
      γ V γ' t hγ_smooth (hVdiff t) (hγ'diff t)
  set hbd : ℝ → ℝ := fun s : ℝ => g.inner (γ s) (V s) (γ' s) with hbd_def
  set hbd' : ℝ → ℝ := fun t : ℝ =>
    g.inner (γ t) (covDerivAlong (I := I) g γ V t) (γ' t)
      + g.inner (γ t) (V t) (covDerivAlong (I := I) g γ γ' t) with hbd'_def
  have hfswap : IsSmoothVariation (I := I) (fun a b : ℝ => f b a) := by
    have hswapmap : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
        (fun q : ℝ × ℝ => (q.2, q.1)) := contMDiff_snd.prodMk contMDiff_fst
    exact (hf : ContMDiff _ _ _ _).comp hswapmap
  have hVtotal : ContMDiff (𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) (7 : ℕ) (fun t : ℝ =>
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (V t) : TangentBundle I M)) := by
    have hbase := velocity_totalSpace_contMDiff (I := I) (M := M) (fun a b : ℝ => f b a) hfswap
    have hcomp := hbase.comp
      (contMDiff_id.prodMk contMDiff_const : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (7 : ℕ)
        (fun t : ℝ => (t, (0 : ℝ))))
    refine hcomp.congr (fun t => ?_)
    rfl
  have hγ'total : ContMDiff (𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) (7 : ℕ) (fun t : ℝ =>
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (γ' t) : TangentBundle I
        M)) := by
    have hbase := velocity_totalSpace_contMDiff (I := I) (M := M) f hf
    have hcomp := hbase.comp
      (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (7 : ℕ)
        (fun t : ℝ => ((0 : ℝ), t)))
    refine hcomp.congr (fun t => ?_)
    rfl
  have hbd_contdiff : ContDiff ℝ (7 : ℕ) hbd :=
    g_inner_along_curve_contMDiff (I := I) (M := M) g hVtotal hγ'total
  have hderiv_cont : Continuous (deriv hbd) := hbd_contdiff.continuous_deriv (by norm_num)
  have hbd'_eq_deriv : ∀ t : ℝ, hbd' t = deriv hbd t := by
    intro t
    have hd : HasDerivAt hbd (hbd' t) t := by
      have := metric_compat_hasDerivAt_inner (I := I)
        (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 8)) g γ V γ' t hγ_smooth (hVdiff t) (hγ'diff t)
      exact this
    exact (hd.deriv).symm
  have hbd'_cont : Continuous hbd' := by
    refine hderiv_cont.congr (fun t => (hbd'_eq_deriv t).symm)
  have hbd'_int : IntervalIntegrable hbd' MeasureTheory.volume 0 L :=
    hbd'_cont.continuousOn.intervalIntegrable
  have hFTC : (∫ t in (0 : ℝ)..L, hbd' t) = hbd L - hbd 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) hbd'_int
    exact metric_compat_hasDerivAt_inner (I := I) (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 8)) g
      γ V γ' t hγ_smooth (hVdiff t) (hγ'diff t)
  set A : ℝ → ℝ := fun t : ℝ => g.inner (γ t) (covDerivAlong (I := I) g γ V t) (γ' t)
    with hA_def
  set D2num : ℝ → ℝ := fun t : ℝ =>
    2 * g.inner (f 0 t)
      (covDerivAlong (I := I) g (fun s : ℝ => f s t)
        (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0)
      (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ)) with hD2num_def
  have hG : ContDiff ℝ (7 : ℕ) (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) :=
    speedSq_contDiff (I := I) (M := M) g f hf
  have hD2num_eq : ∀ t : ℝ,
      D2num t = fderiv ℝ (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (0, t) (1, 0) := by
    intro t
    have hS1 := speedSq_hasDerivAt (I := I) g f t hf
    have hslice : HasDerivAt
        (fun u : ℝ => (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (u, t))
        (fderiv ℝ (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (0, t) (1, 0)) 0 := by
      have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (0, t) :=
        (hG.differentiable (by simp)).differentiableAt
      have := TwoParameterDerivative.hasDerivAt_slice_fst
        (fun u v : ℝ => speedSq (I := I) g f u v) 0 t hdiff
      simpa using this
    have hS1' : HasDerivAt
        (fun u : ℝ => (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (u, t)) (D2num t) 0 := by
      simpa [hD2num_def] using hS1
    exact hS1'.unique hslice
  have hD2num_cont : Continuous D2num := by
    have hc : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ =>
        speedSq (I := I) g f q.1 q.2) p) := hG.continuous_fderiv (by simp)
    have hcapp : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ =>
        speedSq (I := I) g f q.1 q.2) p (1, 0)) := hc.clm_apply continuous_const
    have : Continuous (fun t : ℝ =>
        fderiv ℝ (fun q : ℝ × ℝ => speedSq (I := I) g f q.1 q.2) (0, t) (1, 0)) :=
      hcapp.comp (continuous_const.prodMk continuous_id)
    exact this.congr (fun t => (hD2num_eq t).symm)
  have hA_eq_half : ∀ t : ℝ, A t = D2num t / 2 := by
    intro t
    change g.inner (γ t) (covDerivAlong (I := I) g γ V t) (γ' t)
      = (2 * g.inner (f 0 t)
          (covDerivAlong (I := I) g (fun s : ℝ => f s t)
            (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ))) / 2
    have hcomm := commute_ds_dt_intrinsic (I := I) g f hf t
    rw [show covDerivAlong (I := I) g γ V t
        = covDerivAlong (I := I) g (fun s : ℝ => f s t)
            (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0 from by
      rw [hγ_def, hV_def]; rw [hcomm]]
    rw [hγ'_def, hγ_def]; ring
  have hA_cont : Continuous A := by
    have : A = (fun t : ℝ => D2num t / 2) := by funext t; exact hA_eq_half t
    rw [this]; exact hD2num_cont.div_const 2
  have hA_int : IntervalIntegrable A MeasureTheory.volume 0 L :=
    hA_cont.continuousOn.intervalIntegrable
  set B : ℝ → ℝ := fun t : ℝ => g.inner (γ t) (V t) (covDerivAlong (I := I) g γ γ' t)
    with hB_def
  have hB_eq : ∀ t : ℝ, B t = hbd' t - A t := by
    intro t; rw [hB_def, hbd'_def, hA_def]; ring
  have hB_cont : Continuous B := by
    have : B = (fun t : ℝ => hbd' t - A t) := by funext t; exact hB_eq t
    rw [this]; exact hbd'_cont.sub hA_cont
  have hB_int : IntervalIntegrable B MeasureTheory.volume 0 L :=
    hB_cont.continuousOn.intervalIntegrable
  have hsplit : (∫ t in (0 : ℝ)..L, hbd' t)
      = (∫ t in (0 : ℝ)..L, A t) + (∫ t in (0 : ℝ)..L, B t) := by
    rw [← intervalIntegral.integral_add hA_int hB_int]
  rw [hsplit] at hFTC
  have hAB : (∫ t in (0 : ℝ)..L, A t) = (hbd L - hbd 0) - (∫ t in (0 : ℝ)..L, B t) := by
    linarith [hFTC]
  have hS2A : HasDerivAt
      (fun s : ℝ => ∫ t in (0 : ℝ)..L, Real.sqrt (speedSq (I := I) g f s t))
      (∫ t in (0 : ℝ)..L, A t) 0 := hS2
  rw [hAB] at hS2A
  exact hS2A

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem first_variation_geodesic_fixed_end
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (f : ℝ → ℝ → M) (L : ℝ)
    (hf : IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Icc 0 L)) (hfc : ∀ t : ℝ, f 0 t = γ t)
    (hfixL : ∀ s : ℝ, f s L = γ L)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t)
          (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) = 1) :
    HasDerivAt (fun s : ℝ => arcLength (I := I) g (fun t : ℝ => f s t) 0 L)
      (- g.inner (γ 0)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u 0) 0 (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I γ 0 (1 : ℝ))) 0 := by
  classical
  open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
  have hfγ : (fun v : ℝ => f 0 v) = γ := by
    funext v; exact hfc v
  have hfv := first_variation_of_arcLength_free_endpoints (I := I) g f L hf hL
    (by
      intro t ht
      rw [hfc t, hfγ]
      exact hUnit t ht)
  have hγ_smooth : ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ) γ := by
    have hincl : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
        (fun v : ℝ => ((0 : ℝ), v)) :=
      contMDiff_const.prodMk contMDiff_id
    exact hfγ ▸ (hf : ContMDiff _ _ _ _).comp hincl
  have haccel0 : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g (fun v : ℝ => f 0 v)
        (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) v (1 : ℝ)) t = 0 := by
    intro t ht
    have hgeo : HasGeodesicEquationAt (I := I) g γ t := hγ t ht
    have hzero : covDerivAlong (I := I) g γ
        (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ)) t = 0 :=
      covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two (I := I) g γ t
        (hγ_smooth.contMDiffAt.of_le
          (by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 8))) hgeo
    rw [hfγ]
    exact hzero
  have hVL : mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u L) 0 (1 : ℝ) = 0 := by
    have hconst : (fun u : ℝ => f u L) = (fun _ : ℝ => γ L) := by
      funext u; exact hfixL u
    rw [hconst, mfderiv_const]
    rfl
  have hint0 : (∫ t in (0 : ℝ)..L,
      g.inner (f 0 t)
        (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ))
        (covDerivAlong (I := I) g (fun v : ℝ => f 0 v)
          (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) v (1 : ℝ)) t)) = 0 := by
    have hcongr : (∫ t in (0 : ℝ)..L,
        g.inner (f 0 t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ))
          (covDerivAlong (I := I) g (fun v : ℝ => f 0 v)
            (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) v (1 : ℝ)) t))
        = ∫ _t in (0 : ℝ)..L, (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le (le_of_lt hL)] at ht
      rw [haccel0 t ht, ContinuousLinearMap.map_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hint0] at hfv
  rw [hVL, ContinuousLinearMap.map_zero, zero_apply] at hfv
  have hcentral0 :
      mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) 0 (1 : ℝ) =
        mfderiv (𝓘(ℝ, ℝ)) I γ 0 (1 : ℝ) := by
    rw [hfγ]
    rfl
  rw [← hcentral0, ← hfc 0]
  simpa only [zero_sub, sub_zero] using hfv

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem dist_deriv_of_length [PseudoMetricSpace M]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (f : ℝ → ℝ → M) (L : ℝ)
    (hf : IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Icc 0 L)) (hfc : ∀ t : ℝ, f 0 t = γ t)
    (hfixL : ∀ s : ℝ, f s L = γ L)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t)
          (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) = 1)
    (hdist : (fun s : ℝ => dist (f s 0) (γ L)) =ᶠ[nhds (0 : ℝ)]
        (fun s : ℝ => arcLength (I := I) g (fun t : ℝ => f s t) 0 L)) :
    HasDerivAt (fun s : ℝ => dist (f s 0) (γ L))
      (- g.inner (γ 0)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u 0) 0 (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I γ 0 (1 : ℝ))) 0 := by
  exact (first_variation_geodesic_fixed_end (I := I) g γ f L hf hL hγ hfc hfixL hUnit)
    |>.congr_of_eventuallyEq hdist

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem halfSq_deriv_length [PseudoMetricSpace M]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (f : ℝ → ℝ → M) (L : ℝ)
    (hf : IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Icc 0 L)) (hfc : ∀ t : ℝ, f 0 t = γ t)
    (hfixL : ∀ s : ℝ, f s L = γ L)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t)
          (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) = 1)
    (hdist : (fun s : ℝ => dist (f s 0) (γ L)) =ᶠ[nhds (0 : ℝ)]
        (fun s : ℝ => arcLength (I := I) g (fun t : ℝ => f s t) 0 L))
    (hdist0 : dist (f 0 0) (γ L) = L) :
    HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * dist (f s 0) (γ L) ^ 2)
      (L * (- g.inner (γ 0)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u 0) 0 (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I γ 0 (1 : ℝ)))) 0 := by
  have hd := dist_deriv_of_length (I := I) g γ f L hf hL hγ hfc hfixL hUnit hdist
  have hsq := (hd.pow 2).const_mul (1 / 2 : ℝ)
  simpa [hdist0, pow_two, mul_assoc, mul_left_comm, mul_comm] using hsq

omit [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem first_variation_vanishes_for_geodesic
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (f : ℝ → ℝ → M) (L : ℝ)
    (hf : IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Icc 0 L)) (hfc : ∀ t : ℝ, f 0 t = γ t)
    (hfix0 : ∀ s : ℝ, f s 0 = γ 0) (hfixL : ∀ s : ℝ, f s L = γ L)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t)
          (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) = 1) :
    HasDerivAt (fun s : ℝ => arcLength (I := I) g (fun t : ℝ => f s t) 0 L)
      0 0 := by
  classical
  open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
  have hfγ : (fun v : ℝ => f 0 v) = γ := by funext v; exact hfc v
  have hfv := first_variation_of_arcLength_fixed_endpoints (I := I) g f L hf hL
    (fun s => by rw [hfix0 s, ← hfc 0]) (fun s => by rw [hfixL s, ← hfc L])
    (by
      intro t ht
      rw [hfc t, hfγ]; exact hUnit t ht)
  have hsmooth_central : ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ) (fun v : ℝ => f 0 v) := by
    have hincl : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ) (fun v : ℝ => ((0 : ℝ), v)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (hf : ContMDiff _ _ _ _).comp hincl
  have hγ_smooth : ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ) γ := hfγ ▸ hsmooth_central
  have haccel0 : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g (fun v : ℝ => f 0 v)
        (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) v (1 : ℝ)) t = 0 := by
    intro t ht
    have hgeo : HasGeodesicEquationAt (I := I) g γ t := hγ t ht
    have hzero : covDerivAlong (I := I) g γ
        (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ)) t = 0 :=
      covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two (I := I) g γ t
        (hγ_smooth.contMDiffAt.of_le (by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 8))) hgeo
    rw [hfγ]; exact hzero
  have hint0 : (∫ t in (0 : ℝ)..L,
      g.inner (f 0 t)
        (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ))
        (covDerivAlong (I := I) g (fun v : ℝ => f 0 v)
          (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) v (1 : ℝ)) t)) = 0 := by
    have hcongr : (∫ t in (0 : ℝ)..L,
        g.inner (f 0 t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ))
          (covDerivAlong (I := I) g (fun v : ℝ => f 0 v)
            (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) v (1 : ℝ)) t))
        = ∫ _t in (0 : ℝ)..L, (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le (le_of_lt hL)] at ht
      rw [haccel0 t ht, map_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hint0, neg_zero] at hfv
  exact hfv

end Variation
end Riemannian
end Geometry
end DifferentialGeometry

end

section

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem hasDerivWithinAt_inner_of_chart_derivatives
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V W : ∀ t, TangentSpace I (γ t)) {t : ℝ} {J : Set ℝ} {u' v' w' : E}
    (hγ : ContinuousWithinAt γ J t)
    (hu : HasDerivWithinAt (chartCurve (I := I) (γ t) γ) u' J t)
    (hv : HasDerivWithinAt (chartRepAt (I := I) γ V t) v' J t)
    (hw : HasDerivWithinAt (chartRepAt (I := I) γ W t) w' J t) :
    let e := trivializationAt E (TangentSpace I) (γ t)
    let c := chartCurve (I := I) (γ t) γ t
    let v := chartRepAt (I := I) γ V t t
    let w := chartRepAt (I := I) γ W t t
    HasDerivWithinAt (fun r => g.inner (γ r) (V r) (W r))
      (g.inner (γ t) (e.symmL ℝ (γ t)
        (v' + chartChristoffelContraction (I := I) g (γ t) u' v c)) (W t) +
       g.inner (γ t) (V t) (e.symmL ℝ (γ t)
        (w' + chartChristoffelContraction (I := I) g (γ t) u' w c))) J t := by
  let α := γ t
  let Vr := chartRepAt (I := I) γ V t
  let Wr := chartRepAt (I := I) γ W t
  have hbase : γ t ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hsrc : {r : ℝ | γ r ∈ (trivializationAt E (TangentSpace I) α).baseSet} ∈ 𝓝[J] t :=
    hγ ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hbase)
  have heq (r : ℝ) (hr : γ r ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
      g.inner (γ r) (V r) (W r) = chartGramAlongCurve (I := I) g α γ Vr Wr r := by
    have hVr : (trivializationAt E (TangentSpace I) α).symmL ℝ (γ r) (Vr r) = V r := by
      exact (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt (R := ℝ) hr (V r)
    have hWr : (trivializationAt E (TangentSpace I) α).symmL ℝ (γ r) (Wr r) = W r := by
      exact (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt (R := ℝ) hr (W r)
    rw [← hVr, ← hWr, inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g α (Vr r) (Wr r)]
    rw [chartGramAlongCurve_def]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hinv : (extChartAt I α).symm (chartCurve (I := I) α γ r) = γ r := by
      rw [chartCurve_def]
      apply (extChartAt I α).left_inv
      simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using hr
    rw [chartGramOnE_def, hinv]
  have hmem : chartCurve (I := I) α γ t ∈ interior (extChartAt I α).target :=
    Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source (mem_extChartAt_source (γ t)))
  have hd := chartGramAlongCurve_hasDerivWithinAt_covariant (I := I) g α γ Vr Wr
    (uPrime := fun _ => u') (Vprime := fun _ => v') (Wprime := fun _ => w') hu hmem hv hw
  have hVr : (trivializationAt E (TangentSpace I) α).symmL ℝ α (Vr t) = V t :=
    (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt (R := ℝ) hbase (V t)
  have hWr : (trivializationAt E (TangentSpace I) α).symmL ℝ α (Wr t) = W t :=
    (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt (R := ℝ) hbase (W t)
  have hgram (i j : Fin (Module.finrank ℝ E)) :
      chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α α i j := by
    rw [chartGramOnE_def, chartCurve_def]
    rw [(extChartAt I α).left_inv (mem_extChartAt_source α)]
  have hinner (X Y : E) :
      g.inner α ((trivializationAt E (TangentSpace I) α).symmL ℝ α X)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ α Y) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
          chartCoord (E := E) i X * chartCoord (E := E) j Y := by
    rw [inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g α X Y]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hgram]
  refine (hd.congr_of_eventuallyEq (eventuallyEq_of_mem hsrc heq) (heq t hbase)).congr_deriv ?_
  rw [← hWr, ← hVr]
  rw [hinner, hinner]

end DifferentialGeometry.Geometry.Riemannian.Variation

end

end


noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem variationField_and_covDeriv_chartRep_differentiableAt
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (t : ℝ) :
    DifferentiableAt ℝ
        (chartRepAt (I := I) (fun r => f 0 r)
          (fun r => mfderiv (𝓘(ℝ, ℝ)) I (fun s => f s r) (0 : ℝ) (1 : ℝ)) t) t ∧
      DifferentiableAt ℝ
        (chartRepAt (I := I) (fun r => f 0 r)
          (fun r => covDerivAlong (I := I) g (fun r => f 0 r)
            (fun r => mfderiv (𝓘(ℝ, ℝ)) I (fun s => f s r) (0 : ℝ) (1 : ℝ)) r) t) t :=
  ⟨variationField_chartRep_differentiableAt (I := I) f hf t,
    variationField_covDeriv_chartRep_differentiableAt (I := I) g f hf t⟩

end DifferentialGeometry.Geometry.Comparison

end
