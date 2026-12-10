module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Algebra.Order.Field.Pi
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.LocalODE
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
public import DifferentialGeometry.Topology.Manifold.UniformChartRadius

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.Operator

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless]

open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation

theorem inner_velocity_eq_zero_of_parallel_of_geodesic
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {L : ℝ}
    (hgeo : IsGeodesicOn (I := I) g γ (Set.Icc 0 L))
    (V : ∀ t, TangentSpace I (γ t))
    (hVdiff : ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t)
    (hVpar : ∀ t ∈ Set.Icc (0 : ℝ) L, covDerivAlong (I := I) g γ V t = 0)
    (hPerp0 : g.inner (γ 0) (V 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t) (V t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E) = 0 := by
  classical
  set f : ℝ → ℝ := fun t => g.inner (γ t) (V t)
    (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E) with hf_def
  have hlocal : ∀ t₀ ∈ Set.Icc (0 : ℝ) L, HasDerivAt f 0 t₀ := by
    intro t₀ ht₀
    set α : M := γ t₀ with hα_def
    set Vrep : ℝ → E := chartRepAt (I := I) γ V t₀ with hVrep_def
    set urep : ℝ → E :=
      chartRepAt (I := I) γ (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) : E)) t₀ with hurep_def
    have hbase_t₀ : γ t₀ ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact mem_chart_source H (γ t₀)
    have hbaseSet_open : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
      (trivializationAt E (TangentSpace I) α).open_baseSet
    have hsrc_open : IsOpen {s : ℝ | γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet} :=
      hbaseSet_open.preimage hγ.continuous
    have hsrc_mem : {s : ℝ | γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet} ∈ 𝓝 t₀ :=
      hsrc_open.mem_nhds hbase_t₀
    have hVround : ∀ s ∈ {s : ℝ | γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet},
        (trivializationAt E (TangentSpace I) α).symmL ℝ (γ s) (Vrep s) = V s := by
      intro s hs
      simpa [hVrep_def, chartRepAt_apply] using
        (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt
          (R := ℝ) hs (V s)
    have huround : ∀ s ∈ {s : ℝ | γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet},
        (trivializationAt E (TangentSpace I) α).symmL ℝ (γ s) (urep s) =
          (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) : E) := by
      intro s hs
      simpa [hurep_def, chartRepAt_apply] using
        (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt
          (R := ℝ) hs ((mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) : E))
    have hf_eq : f =ᶠ[𝓝 t₀]
        fun s => Connection.ParallelTransport.AlongCurve.chartGramAlongCurve (I := I) g α γ Vrep urep s := by
      filter_upwards [hsrc_mem] with s hs
      have hVs := hVround s hs
      have hus := huround s hs
      have : f s = g.inner (γ s)
          ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ s) (Vrep s))
          ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ s) (urep s)) := by
        rw [hf_def]; rw [hVs, hus]
      rw [this, Connection.ParallelTransport.inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g α (Vrep s) (urep s)]
      rw [Connection.ParallelTransport.chartGramAlongCurve_def]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have hinv : (extChartAt I α).symm (chartCurve (I := I) α γ s) = γ s := by
        rw [Connection.ParallelTransport.chartCurve_def]
        refine (extChartAt I α).left_inv ?_
        rw [extChartAt_source_eq_chartAt_source (I := I)]
        rw [TangentBundle.trivializationAt_baseSet] at hs
        exact hs
      rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, hinv]
    have hu_hasDerivAt :
        HasDerivAt (chartCurve (I := I) α γ)
          (deriv (chartCurve (I := I) α γ) t₀) t₀ := by
      have hcd : ContDiffAt ℝ ∞ (chartCurve (I := I) α γ) t₀ := by
        have hmdiff : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
            ((extChartAt I α) ∘ γ) t₀ := by
          have hφ : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I α) (γ t₀) :=
            contMDiffAt_extChartAt (I := I) (x := α) (n := ∞)
          exact hφ.comp t₀ (hγ.contMDiffAt)
        exact contMDiffAt_iff_contDiffAt.mp hmdiff
      exact (hcd.differentiableAt (by simp)).hasDerivAt
    have hmem_int : chartCurve (I := I) α γ t₀ ∈ interior (extChartAt I α).target := by
      have hxsrc : γ t₀ ∈ (extChartAt I α).source := by
        rw [extChartAt_source]; exact mem_chart_source H (γ t₀)
      exact
        DifferentialGeometry.Geometry.Operator.extChartAt_target_subset_interior_of_boundaryless
        (I := I) α ((extChartAt I α).map_source hxsrc)
    have hVrep_hasDerivAt : HasDerivAt Vrep (deriv Vrep t₀) t₀ :=
      ((hVdiff t₀ ht₀).hasDerivAt)
    set U : Set ℝ := γ ⁻¹' (chartAt H α).source with hU_def
    have hU_open : IsOpen U := (chartAt H α).open_source.preimage hγ.continuous
    have ht₀_U : t₀ ∈ U := by
      rw [hU_def, Set.mem_preimage]; exact mem_chart_source H (γ t₀)
    have hU_nhds : U ∈ 𝓝 t₀ := hU_open.mem_nhds ht₀_U
    have hu_cdiffOn : ContDiffOn ℝ ∞ (chartCurve (I := I) α γ) U := by
      have h_comp_mdiff :
          ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ ((extChartAt I α) ∘ γ) U := by
        have hφ : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α) (chartAt H α).source :=
          contMDiffOn_extChartAt (I := I) (n := ∞) (x := α)
        have hγU : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ U := hγ.contMDiffOn
        have hmaps : Set.MapsTo γ U (chartAt H α).source := fun s hs => hs
        exact hφ.comp hγU hmaps
      have hfun : (chartCurve (I := I) α γ) = ((extChartAt I α) ∘ γ) := rfl
      rw [hfun]
      exact contMDiffOn_iff_contDiffOn.mp h_comp_mdiff
    have hurep_eqOn : Set.EqOn urep (deriv (chartCurve (I := I) α γ)) U := by
      intro s hs
      have hs' : γ s ∈ (chartAt H α).source := hs
      rw [hurep_def, chartRepAt_apply]
      rw [Connection.ParallelTransport.Derivative.chartCoord_mfderiv_along_curve_eq_fderiv
        (I := I) (M := M) (γ := γ) hγ α (t := s) hs']
      rfl
    have hurep_eq : urep =ᶠ[𝓝 t₀] deriv (chartCurve (I := I) α γ) :=
      hurep_eqOn.eventuallyEq_of_mem hU_nhds
    have hu_deriv_hasDerivAt :
        HasDerivAt (deriv (chartCurve (I := I) α γ))
          (deriv (deriv (chartCurve (I := I) α γ)) t₀) t₀ := by
      have hderiv_u_cdiffOn :
          ContDiffOn ℝ ∞ (deriv (chartCurve (I := I) α γ)) U :=
        hu_cdiffOn.deriv_of_isOpen hU_open (by exact_mod_cast (le_refl (∞ : WithTop ℕ∞)))
      exact ((hderiv_u_cdiffOn.differentiableOn (by simp) t₀ ht₀_U).differentiableAt
        hU_nhds).hasDerivAt
    have hurep_hasDerivAt : HasDerivAt urep (deriv (deriv (chartCurve (I := I) α γ)) t₀) t₀ :=
      hu_deriv_hasDerivAt.congr_of_eventuallyEq hurep_eq
    have hgram :=
      Connection.ParallelTransport.chartGramAlongCurve_hasDerivAt_covariant (I := I) g α γ Vrep urep
        (uPrime := fun _ => deriv (chartCurve (I := I) α γ) t₀)
        (Vprime := fun _ => deriv Vrep t₀)
        (Wprime := fun _ => deriv (deriv (chartCurve (I := I) α γ)) t₀)
        hu_hasDerivAt hmem_int hVrep_hasDerivAt hurep_hasDerivAt
    have hcorrV :
        deriv Vrep t₀ +
          chartChristoffelContraction (I := I) g α
            (deriv (chartCurve (I := I) α γ) t₀) (Vrep t₀)
            (chartCurve (I := I) α γ t₀) = 0 := by
      have : chartCovDerivAlong (I := I) g α γ Vrep t₀ = 0 := by
        rw [hα_def, hVrep_def]
        exact (Connection.ParallelTransport.Derivative.covDerivAlong_eq_zero_iff (I := I) g γ V t₀).mp (hVpar t₀ ht₀)
      rw [Connection.ParallelTransport.chartCovDerivAlong_def] at this
      exact this
    have hcorru :
        deriv (deriv (chartCurve (I := I) α γ)) t₀ +
          chartChristoffelContraction (I := I) g α
            (deriv (chartCurve (I := I) α γ) t₀) (urep t₀)
            (chartCurve (I := I) α γ t₀) = 0 := by
      have hgeoeq := hgeo.hasGeodesicEquationAt ht₀
      have hvel0 :
          covDerivAlong (I := I) g γ
            (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) : E)) t₀ = 0 :=
        (Connection.ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_iff_hasGeodesicEquationAt (I := I) g γ t₀ hγ).mpr hgeoeq
      have hchart0 : chartCovDerivAlong (I := I) g α γ urep t₀ = 0 := by
        rw [hα_def, hurep_def]
        exact (Connection.ParallelTransport.Derivative.covDerivAlong_eq_zero_iff (I := I) g γ
          (fun s => (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) : E)) t₀).mp hvel0
      rw [Connection.ParallelTransport.chartCovDerivAlong_def] at hchart0
      rw [hurep_eq.deriv_eq] at hchart0
      exact hchart0
    have hderiv0 : HasDerivAt
        (fun s => Connection.ParallelTransport.AlongCurve.chartGramAlongCurve (I := I) g α γ Vrep urep s) 0 t₀ := by
      convert hgram using 1
      simp only [hcorrV, hcorru]
      simp
    exact hderiv0.congr_of_eventuallyEq hf_eq
  have hcont : ContinuousOn f (Set.Icc 0 L) :=
    fun t ht => ((hlocal t ht).continuousAt).continuousWithinAt
  have hderivWithin : ∀ x ∈ Set.Ico (0 : ℝ) L, HasDerivWithinAt f 0 (Set.Ici x) x := by
    intro x hx
    exact (hlocal x (Set.mem_Icc_of_Ico hx)).hasDerivWithinAt
  have hconst : ∀ x ∈ Set.Icc (0 : ℝ) L, f x = f 0 :=
    constant_of_has_deriv_right_zero hcont hderivWithin
  intro t ht
  have hft := hconst t ht
  rw [hf_def] at hft
  simp only at hft
  rw [hft]
  exact hPerp0

end DifferentialGeometry.Geometry.Geodesic
