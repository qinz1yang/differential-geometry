module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.Compactness.LocallyFinite
public import DifferentialGeometry.Analysis.Integration.Measure.Family.Decomposition
public import DifferentialGeometry.Analysis.Integration.Measure.Family.TimeDerivative
public import Mathlib.MeasureTheory.Measure.WithDensity
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FirstVariation
public import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Matrix
open scoped Manifold Topology ContDiff ENNReal Matrix BigOperators

namespace DifferentialGeometry.Analysis.Integration.Measure.Family



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section CleanVolumeVariation

variable {g_fam : ℝ → SmoothRiemannianMetric I M}

lemma per_chart_integrand_hasDerivAt
    {g_fam : ℝ → SmoothRiemannianMetric I M} {t : ℝ}
    (hreg : MetricFamilyRegularAt (I := I) g_fam)
    (α : M) {x : M}
    (hxα : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (f : ℝ → M → ℝ) (ρ : M → ℝ)
    (hf : HasDerivAt (fun s : ℝ => f s x) (deriv (fun s : ℝ => f s x) t) t) :
    HasDerivAt
      (fun s : ℝ => f s x * ρ x *
        Chart.chartDensity (I := I) (g_fam s) α x)
      ((deriv (fun s : ℝ => f s x) t +
          (1/2) * traceTimeDerivMetric (I := I) g_fam t x * f t x) * ρ x *
        Chart.chartDensity (I := I) (g_fam t) α x) t := by
  classical
  set n := Fin (Module.finrank ℝ E) with hn_def
  have hG : ∀ i j : n,
      HasDerivAt (fun s => chartGramMatrixFamily (I := I) g_fam α x s i j)
        (deriv (fun s => chartGramMatrixFamily (I := I) g_fam α x s i j) t) t := by
    intro i j
    exact hasDerivAt_chartGramMatrix_entry (I := I) (M := M) hreg α hxα i j t
  have hdensity_deriv :
      HasDerivAt
        (fun s : ℝ => Chart.chartDensity (I := I) (g_fam s) α x)
        ((1 / 2) *
          Matrix.trace ((chartGramMatrixFamily (I := I) g_fam α x t)⁻¹ *
            (Matrix.of fun i j : n =>
              deriv (fun s => chartGramMatrixFamily (I := I) g_fam α x s i j) t)) *
          Real.sqrt (chartGramMatrixFamily (I := I) g_fam α x t).det) t := by
    have := hasDerivAt_chartDensityFamily_eq_half_trace_inv_mul
      (I := I) (M := M) g_fam α t (x := x) hxα
      (Matrix.of fun i j : n =>
        deriv (fun s => chartGramMatrixFamily (I := I) g_fam α x s i j) t)
      (by
        intro i j
        exact hG i j)
    change HasDerivAt (fun s => Chart.chartDensity (I := I) (g_fam s) α x) _ t
    exact this
  have htrace :
      Matrix.trace ((chartGramMatrixFamily (I := I) g_fam α x t)⁻¹ *
        (Matrix.of fun i j : n =>
          deriv (fun s => chartGramMatrixFamily (I := I) g_fam α x s i j) t))
        = traceTimeDerivMetric (I := I) g_fam t x := by
    change Matrix.trace ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam t) α x)⁻¹ *
        (Matrix.of fun i j : n =>
          deriv (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam s) α x i j) t))
      = traceTimeDerivMetric (I := I) g_fam t x
    rw [traceTimeDerivMetric_eq_trace_chartGramMatrix
      (I := I) (M := M) hreg α hxα]
  have hdensity_val :
      Chart.chartDensity (I := I) (g_fam t) α x
        = Real.sqrt (chartGramMatrixFamily (I := I) g_fam α x t).det := by
    rfl
  have hdensity_deriv' :
      HasDerivAt
        (fun s : ℝ => Chart.chartDensity (I := I) (g_fam s) α x)
        ((1 / 2) * traceTimeDerivMetric (I := I) g_fam t x *
          Chart.chartDensity (I := I) (g_fam t) α x) t := by
    rw [hdensity_val]
    have := hdensity_deriv
    rw [htrace] at this
    exact this
  have hfρ : HasDerivAt (fun s : ℝ => f s x * ρ x)
      (deriv (fun s : ℝ => f s x) t * ρ x) t :=
    hf.mul_const (ρ x)
  have hprod := hfρ.mul hdensity_deriv'
  have halgebra :
      (deriv (fun s : ℝ => f s x) t * ρ x) *
          Chart.chartDensity (I := I) (g_fam t) α x
        + (f t x * ρ x) *
          ((1 / 2) * traceTimeDerivMetric (I := I) g_fam t x *
            Chart.chartDensity (I := I) (g_fam t) α x)
      = (deriv (fun s : ℝ => f s x) t +
          (1/2) * traceTimeDerivMetric (I := I) g_fam t x * f t x) * ρ x *
          Chart.chartDensity (I := I) (g_fam t) α x := by
    ring
  rw [← halgebra]
  exact hprod

private lemma hasDerivAt_riemannianVolumeDensity_local
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) {g_fam : ℝ → SmoothRiemannianMetric I M} {t : ℝ}
    (hreg : MetricFamilyRegularAt (I := I) g_fam) (x : M) :
    HasDerivAt (fun s => riemannianVolumeDensity q (g_fam s) x)
      ((1 / 2) * traceTimeDerivMetric (I := I) g_fam t x *
        riemannianVolumeDensity q (g_fam t) x) t := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x
  have hd := per_chart_integrand_hasDerivAt (I := I) (M := M) (g_fam := g_fam) (t := t)
    hreg x hx (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (by simpa using hasDerivAt_const t (1 : ℝ))
  have hchart : HasDerivAt (fun s => Chart.chartDensity (I := I) (g_fam s) x x)
      ((1 / 2) * traceTimeDerivMetric (I := I) g_fam t x *
        Chart.chartDensity (I := I) (g_fam t) x x) t := by
    simpa only [deriv_const, one_mul, mul_one, zero_add] using hd
  have hdq := hchart.div_const (Chart.chartDensity (I := I) q x x)
  have heq (s : ℝ) : riemannianVolumeDensity q (g_fam s) x =
      Chart.chartDensity (I := I) (g_fam s) x x / Chart.chartDensity (I := I) q x x :=
    riemannianVolumeDensity_apply_of_mem_chart_source q (g_fam s) x (mem_chart_source H x)
  simp only [heq]
  exact hdq.congr_deriv (by ring)

theorem chartLocal_weighted_finset_sum_eq_riemannianMeasure_integral
    [T2Space M] [CompactSpace M]
    (g_fam : ℝ → SmoothRiemannianMetric I M) (t : ℝ)
    (h : M → ℝ) (hh_cont : Continuous h) :
    ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∫ x, h x * (Riemannian.chartAtlasPOU I M) α x
          ∂(Chart.chartLocalMeasure (I := I) (g_fam t) α)
      = ∫ x, h x ∂(riemannianMeasureFamily (I := I) (M := M) g_fam t) := by
  classical
  rw [riemannianMeasureFamily_def]
  rw [integral_riemannianVolumeMeasure_eq_finset_sum (I := I) (M := M)
      (g_fam t) h hh_cont]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  set ρ : M → ℝ := fun x => (Riemannian.chartAtlasPOU I M) α x with hρ_def
  have hρ_cont : Continuous ρ := ((Riemannian.chartAtlasPOU I M) α).contMDiff.continuous
  have hρ_nonneg : ∀ x, 0 ≤ ρ x := fun x => (Riemannian.chartAtlasPOU I M).nonneg _ _
  have hρ_ae : AEMeasurable (fun x : M => ENNReal.ofReal (ρ x))
      (Chart.chartLocalMeasure (I := I) (g_fam t) α) := by
    exact (ENNReal.measurable_ofReal.comp hρ_cont.measurable).aemeasurable
  have hρ_lt_top : ∀ᵐ x ∂(Chart.chartLocalMeasure (I := I) (g_fam t) α),
      ENNReal.ofReal (ρ x) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => by simp)
  have hswap :
      ∫ x, h x
          ∂((Chart.chartLocalMeasure (I := I) (g_fam t) α).withDensity
              (fun y : M => ENNReal.ofReal (ρ y)))
        = ∫ x, (ENNReal.ofReal (ρ x)).toReal • h x
            ∂(Chart.chartLocalMeasure (I := I) (g_fam t) α) :=
    integral_withDensity_eq_integral_toReal_smul₀
      (μ := Chart.chartLocalMeasure (I := I) (g_fam t) α)
      (f := fun y : M => ENNReal.ofReal (ρ y)) hρ_ae hρ_lt_top
      (g := h)
  have htoReal : ∀ x, (ENNReal.ofReal (ρ x)).toReal = ρ x := fun x =>
    ENNReal.toReal_ofReal (hρ_nonneg x)
  have hsmul : ∀ x, (ENNReal.ofReal (ρ x)).toReal • h x = h x * ρ x := fun x => by
    rw [htoReal x, smul_eq_mul, mul_comm]
  have hintegrand_eq :
      (fun x : M => (ENNReal.ofReal (ρ x)).toReal • h x)
        = fun x : M => h x * ρ x := by
    funext x; exact hsmul x
  rw [hswap, hintegrand_eq]

theorem volume_variation_formula_of_chart_derivs
    [T2Space M] [CompactSpace M]
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (f : ℝ → M → ℝ) (t : ℝ)
    (hf_cont : ∀ᶠ s in 𝓝 t, Continuous (f s))
    (hh_cont : Continuous
      (fun x : M => deriv (fun s : ℝ => f s x) t +
        (1/2) * traceTimeDerivMetric (I := I) g_fam t x * f t x))
    (hα_deriv_explicit : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      HasDerivAt
        (fun s : ℝ => ∫ x, f s x
          ∂((Chart.chartLocalMeasure (I := I) (g_fam s) α).withDensity
              (fun y : M => ENNReal.ofReal ((Riemannian.chartAtlasPOU I M) α y))))
        (∫ x, (deriv (fun s : ℝ => f s x) t +
                (1/2) * traceTimeDerivMetric (I := I) g_fam t x * f t x) *
              (Riemannian.chartAtlasPOU I M) α x
            ∂(Chart.chartLocalMeasure (I := I) (g_fam t) α)) t) :
    HasDerivAt
      (fun s : ℝ =>
        ∫ x, f s x ∂(riemannianMeasureFamily (I := I) (M := M) g_fam s))
      (∫ x, (deriv (fun s : ℝ => f s x) t +
              (1/2) * traceTimeDerivMetric (I := I) g_fam t x * f t x)
          ∂(riemannianMeasureFamily (I := I) (M := M) g_fam t))
      t := by
  set h : M → ℝ :=
      fun x => deriv (fun s : ℝ => f s x) t +
        (1/2) * traceTimeDerivMetric (I := I) g_fam t x * f t x with hh_def
  set Iα : M → ℝ := fun α =>
      ∫ x, h x * (Riemannian.chartAtlasPOU I M) α x
          ∂(Chart.chartLocalMeasure (I := I) (g_fam t) α) with hIα_def
  set Iglobal : ℝ :=
      ∫ x, h x
          ∂(riemannianMeasureFamily (I := I) (M := M) g_fam t) with hIglobal_def
  have hSum : ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), Iα α = Iglobal := by
    exact chartLocal_weighted_finset_sum_eq_riemannianMeasure_integral
      (I := I) (M := M) g_fam t h hh_cont
  refine volume_variation_formula_of_chart_integrals (I := I) (M := M)
    g_fam f t Iα Iglobal hf_cont ?_ hSum
  intro α hα
  exact hα_deriv_explicit α hα

section TraceTimeDerivMetricContinuous

lemma continuousOn_traceTimeDerivMetric_on_base
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    (hreg : MetricFamilyRegularAt (I := I) g_fam)
    (α : M) :
    ContinuousOn
      (fun p : ℝ × M => Matrix.trace
        ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam p.1) α p.2)⁻¹ *
          (Matrix.of fun i j : Fin (Module.finrank ℝ E) =>
            deriv (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam s) α p.2 i j) p.1)))
      (Set.univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  classical
  have hG : ContinuousOn
      (fun p : ℝ × M => (fun i j : Fin (Module.finrank ℝ E) =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam p.1) α p.2 i j))
      (Set.univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
    rw [continuousOn_pi]
    intro i
    rw [continuousOn_pi]
    intro j
    exact hreg.continuousOn_chartGramMatrix α i j
  have hH : ContinuousOn
      (fun p : ℝ × M => (fun i j : Fin (Module.finrank ℝ E) =>
        deriv (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam s) α p.2 i j) p.1))
      (Set.univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
    rw [continuousOn_pi]
    intro i
    rw [continuousOn_pi]
    intro j
    exact hreg.continuousOn_deriv_chartGramMatrix α i j
  exact MeasureTheory.ContinuousOn.matrix_trace_inv_mul hG hH (fun p hp =>
    ne_of_gt (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos
      (I := I) (g_fam p.1) α hp.2))

lemma traceTimeDerivMetric_continuous
    {g_fam : ℝ → SmoothRiemannianMetric I M} {t : ℝ}
    (hreg : MetricFamilyRegularAt (I := I) g_fam) :
    Continuous (fun x : M => traceTimeDerivMetric (I := I) g_fam t x) := by
  classical
  refine continuous_iff_continuousAt.mpr (fun x₀ => ?_)
  set n := Fin (Module.finrank ℝ E) with hn_def
  set α : M := x₀
  have hα_base_open : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  have hx₀_base : x₀ ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    change x₀ ∈ (chartAt H x₀).source
    exact mem_chart_source _ _
  have h_joint : ContinuousOn
      (fun p : ℝ × M => Matrix.trace
        ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam p.1) α p.2)⁻¹ *
          (Matrix.of fun i j : n =>
            deriv (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam s) α p.2 i j) p.1)))
      (Set.univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    continuousOn_traceTimeDerivMetric_on_base (I := I) (M := M) hreg α
  have h_slice : ContinuousOn
      (fun x : M => Matrix.trace
        ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam t) α x)⁻¹ *
          (Matrix.of fun i j : n =>
            deriv (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam s) α x i j) t)))
      (trivializationAt E (TangentSpace I) α).baseSet := by
    intro x hx
    have hp : ((t, x) : ℝ × M) ∈
        (Set.univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
      ⟨Set.mem_univ _, hx⟩
    have h_at := (h_joint (t, x) hp)
    have hincl_cont : Continuous (fun y : M => ((t, y) : ℝ × M)) :=
      continuous_const.prodMk continuous_id
    have hincl_mapsTo : Set.MapsTo (fun y : M => ((t, y) : ℝ × M))
        (trivializationAt E (TangentSpace I) α).baseSet
        (Set.univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
      fun y hy => ⟨Set.mem_univ _, hy⟩
    exact h_at.comp hincl_cont.continuousWithinAt hincl_mapsTo
  have hev : (fun x : M => traceTimeDerivMetric (I := I) g_fam t x) =ᶠ[𝓝 x₀]
      (fun x : M => Matrix.trace
        ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam t) α x)⁻¹ *
          (Matrix.of fun i j : n =>
            deriv (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam s) α x i j) t))) := by
    filter_upwards [hα_base_open.mem_nhds hx₀_base] with y hy
    exact traceTimeDerivMetric_eq_trace_chartGramMatrix
      (I := I) (M := M) hreg α hy
  refine ContinuousAt.congr ?_ hev.symm
  exact h_slice.continuousAt (hα_base_open.mem_nhds hx₀_base)

lemma continuousOn_traceTimeDerivMetric_of_base
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    (hreg : MetricFamilyRegularAt (I := I) g_fam) (α : M) :
    ContinuousOn
      (fun p : ℝ × M => traceTimeDerivMetric (I := I) g_fam p.1 p.2)
      (Set.univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  have h_base := continuousOn_traceTimeDerivMetric_on_base
    (I := I) (M := M) hreg α
  have h_eq : Set.EqOn
      (fun p : ℝ × M => traceTimeDerivMetric (I := I) g_fam p.1 p.2)
      (fun p : ℝ × M => Matrix.trace
        ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam p.1) α p.2)⁻¹ *
          (Matrix.of fun i j : Fin (Module.finrank ℝ E) =>
            deriv (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam s) α p.2 i j) p.1)))
      (Set.univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
    intro p hp
    exact traceTimeDerivMetric_eq_trace_chartGramMatrix
      (I := I) (M := M) (t := p.1) hreg α hp.2
  exact h_base.congr h_eq

lemma traceTimeDerivMetric_joint_continuous
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    (hreg : MetricFamilyRegularAt (I := I) g_fam) :
    Continuous
      (fun p : ℝ × M => traceTimeDerivMetric (I := I) g_fam p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let e := trivializationAt E (TangentSpace I) p.2
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ e.baseSet) :=
    isOpen_univ.prod e.open_baseSet
  have hp : p ∈ (Set.univ : Set ℝ) ×ˢ e.baseSet := by
    exact ⟨Set.mem_univ _, by simp [e]⟩
  exact
    ((continuousOn_traceTimeDerivMetric_of_base
      (I := I) (M := M) hreg p.2) p hp).continuousAt
      (hopen.mem_nhds hp)

lemma continuousOn_chartDensity_family
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    (hreg : MetricFamilyRegularAt (I := I) g_fam) (α : M) :
    ContinuousOn
      (fun p : ℝ × M => Chart.chartDensity (I := I) (g_fam p.1) α p.2)
      (Set.univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  classical
  set n := Fin (Module.finrank ℝ E)
  have hG_joint : ∀ i j : n, ContinuousOn
      (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam p.1) α p.2 i j)
      (Set.univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := fun i j =>
    hreg.continuousOn_chartGramMatrix α i j
  have h_det_cont : ContinuousOn
      (fun p : ℝ × M => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam p.1) α p.2).det)
      (Set.univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
    have hexp :
        (fun p : ℝ × M => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam p.1) α p.2).det)
          = (fun p : ℝ × M =>
              ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                ∏ i, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam p.1) α p.2 (σ i) i) := by
      funext p
      rw [Matrix.det_apply]
      simp [Units.smul_def]
      rfl
    rw [hexp]
    refine continuousOn_finsetSum _ (fun σ _ => ?_)
    refine ContinuousOn.mul continuousOn_const ?_
    refine continuousOn_finsetProd _ (fun i _ => ?_)
    exact hG_joint (σ i) i
  have h_sqrtdet_cont : ContinuousOn
      (fun p : ℝ × M =>
        Real.sqrt ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam p.1) α p.2).det))
      (Set.univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    Real.continuous_sqrt.comp_continuousOn h_det_cont
  refine h_sqrtdet_cont.congr ?_
  intro p _; rfl

lemma continuousOn_chartTrace_form_of_base_pullback
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    (hreg : MetricFamilyRegularAt (I := I) g_fam) (α : M)
    {S : Set (ℝ × E)} (sym : E → M)
    (hsym_cont : ContinuousOn (fun p : ℝ × E => (p.1, sym p.2)) S)
    (hsym_maps : Set.MapsTo (fun p : ℝ × E => ((p.1, sym p.2) : ℝ × M)) S
      (Set.univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)) :
    ContinuousOn
      (fun p : ℝ × E => Matrix.trace
        ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam p.1) α (sym p.2))⁻¹ *
          (Matrix.of fun i j : Fin (Module.finrank ℝ E) =>
            deriv (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam s) α (sym p.2) i j) p.1)))
      S := by
  have h_base := continuousOn_traceTimeDerivMetric_on_base (I := I) (M := M) hreg α
  have h_comp : ContinuousOn
      ((fun p : ℝ × M => Matrix.trace
          ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam p.1) α p.2)⁻¹ *
            (Matrix.of fun i j : Fin (Module.finrank ℝ E) =>
              deriv (fun s => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam s) α p.2 i j) p.1)))
        ∘ (fun p : ℝ × E => ((p.1, sym p.2) : ℝ × M))) S :=
    h_base.comp hsym_cont hsym_maps
  exact h_comp

end TraceTimeDerivMetricContinuous

section PerChartHasDerivAt

variable {g_fam : ℝ → SmoothRiemannianMetric I M}

private lemma integrable_chartLocalMeasure_of_compactSupport_subset_chartSource
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    Integrable f (Chart.chartLocalMeasure (I := I) g α) := by
  classical
  have hsupp_compact : IsCompact (tsupport f) := hf_cs
  have hμ_support : Chart.chartLocalMeasure (I := I) g α (tsupport f) < ⊤ :=
    Riemannian.chartLocalMeasure_compact_lt_top (I := I) g α hsupp_compact hf_support
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖f x‖ ≤ C := by
    have hCpt := hsupp_compact.image hf_cont.norm
    obtain ⟨C, hCmem⟩ := hCpt.bddAbove
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport f
    · exact (hCmem ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · have hf_zero : f x = 0 := by
        by_contra hne
        exact hx (subset_tsupport _ hne)
      simp [hf_zero]
  have hbnd : ∀ᵐ x ∂(Chart.chartLocalMeasure (I := I) g α),
      ENNReal.ofReal ‖f x‖ ≤
        ENNReal.ofReal C * (tsupport f).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    by_cases hx : x ∈ tsupport f
    · rw [Set.indicator_of_mem hx, mul_one]
      exact ENNReal.ofReal_le_ofReal (hC x)
    · rw [Set.indicator_of_notMem hx, mul_zero]
      have hf_zero : f x = 0 := by
        by_contra hne
        exact hx (subset_tsupport _ hne)
      rw [hf_zero]; simp
  refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂(Chart.chartLocalMeasure (I := I) g α)
      ≤ ∫⁻ x, ENNReal.ofReal C *
            (tsupport f).indicator (fun _ => (1 : ℝ≥0∞)) x
            ∂(Chart.chartLocalMeasure (I := I) g α) := lintegral_mono_ae hbnd
    _ = ENNReal.ofReal C * Chart.chartLocalMeasure (I := I) g α (tsupport f) := by
          rw [lintegral_const_mul _ ((measurable_const).indicator
            (isClosed_tsupport _).measurableSet)]
          rw [lintegral_indicator (isClosed_tsupport _).measurableSet]
          rw [setLIntegral_const, one_mul]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_support

lemma per_chart_hasDerivAt
    [T2Space M] [CompactSpace M]
    {g_fam : ℝ → SmoothRiemannianMetric I M} {f : ℝ → M → ℝ} {t : ℝ}
    (hreg : MetricFamilyRegularAt (I := I) g_fam)
    (hf : FunctionRegularAt f)
    (α : M) :
    HasDerivAt
      (fun s : ℝ => ∫ x, f s x
        ∂((Chart.chartLocalMeasure (I := I) (g_fam s) α).withDensity
            (fun y : M => ENNReal.ofReal ((Riemannian.chartAtlasPOU I M) α y))))
      (∫ x, (deriv (fun s : ℝ => f s x) t
              + (1/2) * traceTimeDerivMetric (I := I) g_fam t x * f t x) *
            (Riemannian.chartAtlasPOU I M) α x
          ∂(Chart.chartLocalMeasure (I := I) (g_fam t) α)) t := by
  classical
  set ρα : M → ℝ := fun x => (Riemannian.chartAtlasPOU I M) α x with hρα
  set μ : MeasureTheory.Measure M := Chart.chartLocalMeasure (I := I) (g_fam t) α with hμ
  let F : ℝ → M → ℝ := fun s x => f s x * ρα x
  let ρ : ℝ → M → ℝ := fun s x => riemannianVolumeDensity (I := I) (g_fam t) (g_fam s) x
  let F' : ℝ → M → ℝ := fun s x =>
    deriv (fun u => F u x) s * ρ s x + F s x * deriv (fun u => ρ u x) s
  have hρα_cont : Continuous ρα := by
    rw [hρα]
    exact ((Riemannian.chartAtlasPOU I M) α).contMDiff.continuous
  have hρα_nonneg : ∀ x, 0 ≤ ρα x := by
    intro x
    rw [hρα]
    exact (Riemannian.chartAtlasPOU I M).nonneg α x
  have hρα_compact : IsCompact (tsupport ρα) := by
    rw [hρα]
    exact (isClosed_tsupport ((Riemannian.chartAtlasPOU I M) α)).isCompact
  have hρα_subord : tsupport ρα ⊆ (chartAt H α).source := by
    rw [hρα]
    exact (Riemannian.chartAtlasPOU_isSubordinate I M) α
  have hρ_pos : ∀ s x, 0 < ρ s x := by
    intro s x
    exact riemannianVolumeDensity_pos (g_fam t) (g_fam s) x
  have hρ_meas : ∀ s, AEMeasurable (ρ s) μ := by
    intro s
    have hcont : Continuous (ρ s) :=
      (riemannianVolumeDensity_contMDiff (I := I) (M := M) (g_fam t) (g_fam s)).continuous
    exact hcont.aemeasurable
  have hρ_cont : Continuous (fun p : ℝ × M => ρ p.1 p.2) := by
    have h := riemannianVolumeDensity_family_continuousOn (I := I) (M := M)
      (g_fam t) g_fam (J := Set.univ)
      (fun α i j => hreg.continuousOn_chartGramMatrix α i j)
    exact continuousOn_univ.mp (by simpa only [ρ, univ_prod_univ] using h)
  have hf_cont_t : Continuous (fun x : M => f t x) := by
    have h : Continuous ((fun p : ℝ × M => f p.1 p.2) ∘ (fun x : M => (t, x))) :=
      hf.continuous_joint.comp (continuous_const.prodMk continuous_id)
    exact h
  have hdf_cont_t : Continuous (fun x : M => deriv (fun s : ℝ => f s x) t) := by
    have h : Continuous ((fun p : ℝ × M => deriv (fun s : ℝ => f s p.2) p.1) ∘
        (fun x : M => (t, x))) :=
      hf.continuous_deriv_joint.comp (continuous_const.prodMk continuous_id)
    exact h
  have hρ_deriv : ∀ x s, HasDerivAt (fun u => ρ u x) (deriv (fun u => ρ u x) s) s := by
    intro x s
    have h := hasDerivAt_riemannianVolumeDensity_local (I := I) (M := M) (g_fam t) (t := s) hreg x
    simpa only [ρ, h.deriv] using h
  have hF_deriv : ∀ x s, HasDerivAt (fun u => F u x) (deriv (fun u => F u x) s) s := by
    intro x s
    have h := (hf.hasDerivAt_time x s).mul_const (ρα x)
    simpa only [F, h.deriv] using h
  have hF_deriv_explicit : ∀ x s,
      deriv (fun u => f u x * ρα x) s = deriv (fun u => f u x) s * ρα x := by
    intro x s
    exact ((hf.hasDerivAt_time x s).mul_const (ρα x)).deriv
  have hρ_t : ∀ x, ρ t x = 1 := by
    intro x
    exact riemannianVolumeDensity_self (I := I) (M := M) (g_fam t) x
  have hf_meas : ∀ s, AEMeasurable (F s) μ := by
    intro s
    have hfs : Continuous (fun x : M => f s x) := by
      have h : Continuous ((fun p : ℝ × M => f p.1 p.2) ∘ (fun x : M => (s, x))) :=
        hf.continuous_joint.comp (continuous_const.prodMk continuous_id)
      exact h
    exact (hfs.mul hρα_cont).aemeasurable
  have hρα_cs : HasCompactSupport ρα := hρα_compact
  have hf_int : Integrable (fun x => F t x * ρ t x) μ := by
    have hρt : (fun x => F t x * ρ t x) = fun x => f t x * ρα x := by
      funext x
      rw [hρ_t x, mul_one]
    rw [hρt]
    have hcont : Continuous (fun x => f t x * ρα x) := hf_cont_t.mul hρα_cont
    have hcs : HasCompactSupport (fun x => f t x * ρα x) := by
      have h := hρα_cs.mul_left (f := fun x => f t x)
      change HasCompactSupport ((fun x => f t x) * ρα)
      exact h
    have hsub : tsupport (fun x => f t x * ρα x) ⊆ (chartAt H α).source := by
      refine (tsupport_mul_subset_right (f := fun x => f t x) (g := ρα)).trans ?_
      exact hρα_subord
    exact integrable_chartLocalMeasure_of_compactSupport_subset_chartSource
      (I := I) (g_fam t) α hcont hcs hsub
  have hderivρ_s : ∀ x s, deriv (fun u => ρ u x) s =
      (1/2) * traceTimeDerivMetric (I := I) g_fam s x * ρ s x := by
    intro x s
    have h := hasDerivAt_riemannianVolumeDensity_local (I := I) (M := M) (g_fam t) (t := s) hreg x
    simpa only [ρ] using h.deriv
  have hderivρ_t : ∀ x, deriv (fun u => ρ u x) t = (1/2) * traceTimeDerivMetric (I := I) g_fam t x := by
    intro x
    rw [hderivρ_s x t, hρ_t x, mul_one]
  have hderiv_meas : AEStronglyMeasurable (F' t) μ := by
    have hcont : Continuous
        (fun x => deriv (fun s : ℝ => f s x) t * ρα x + f t x * ρα x *
          ((1/2) * traceTimeDerivMetric (I := I) g_fam t x)) := by
      refine Continuous.add (hdf_cont_t.mul hρα_cont) ?_
      refine Continuous.mul (hf_cont_t.mul hρα_cont) ?_
      exact continuous_const.mul (traceTimeDerivMetric_continuous (I := I) (M := M) hreg)
    have heq : F' t = fun x => deriv (fun s : ℝ => f s x) t * ρα x + f t x * ρα x *
        ((1/2) * traceTimeDerivMetric (I := I) g_fam t x) := by
      funext x
      simp only [F', F, hρ_t x, hderivρ_t x]
      rw [((hf.hasDerivAt_time x t).mul_const (ρα x)).deriv]
      ring
    rw [heq]
    exact hcont.aestronglyMeasurable
  let K : Set M := tsupport ρα
  let I₁ : Set ℝ := Set.Icc (t - 1) (t + 1)
  let G : ℝ × M → ℝ := fun p =>
    deriv (fun u => f u p.2) p.1 * ρα p.2 * ρ p.1 p.2 +
      f p.1 p.2 * ρα p.2 * deriv (fun u => ρ u p.2) p.1
  have hG_cont : ContinuousOn G (I₁ ×ˢ K) := by
    have hdf : ContinuousOn (fun p : ℝ × M => deriv (fun u => f u p.2) p.1)
        (I₁ ×ˢ K) := hf.continuous_deriv_joint.continuousOn.mono (by intro p hp; exact mem_univ p)
    have hf0 : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (I₁ ×ˢ K) :=
      hf.continuous_joint.continuousOn.mono (by intro p hp; exact mem_univ p)
    have hρα0 : ContinuousOn (fun p : ℝ × M => ρα p.2) (I₁ ×ˢ K) := by
      change ContinuousOn (ρα ∘ Prod.snd) (I₁ ×ˢ K)
      exact hρα_cont.comp_continuousOn (s := I₁ ×ˢ K) continuousOn_snd
    have hρ0 : ContinuousOn (fun p : ℝ × M => ρ p.1 p.2) (I₁ ×ˢ K) :=
      hρ_cont.continuousOn.mono (by intro p hp; exact mem_univ p)
    have hderivρ0 : ContinuousOn (fun p : ℝ × M => deriv (fun u => ρ u p.2) p.1)
        (I₁ ×ˢ K) := by
      have hbase : ContinuousOn
          (fun p : ℝ × M => (1/2) * traceTimeDerivMetric (I := I) g_fam p.1 p.2 * ρ p.1 p.2)
          (I₁ ×ˢ K) :=
        (continuous_const.mul (traceTimeDerivMetric_joint_continuous (I := I) (M := M) hreg)).continuousOn.mul hρ0
      refine hbase.congr ?_
      intro p hp
      exact (hderivρ_s p.2 p.1).trans (by rfl)
    change ContinuousOn (fun p : ℝ × M =>
      deriv (fun u => f u p.2) p.1 * ρα p.2 * ρ p.1 p.2 +
        f p.1 p.2 * ρα p.2 * deriv (fun u => ρ u p.2) p.1) (I₁ ×ˢ K)
    exact ((hdf.mul hρα0).mul hρ0).add ((hf0.mul hρα0).mul hderivρ0)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hρα_compact).exists_bound_of_continuousOn hG_cont
  let bound : M → ℝ := fun x => max C 0 * K.indicator (fun _ => (1 : ℝ)) x
  have hK_meas : MeasurableSet K := hρα_compact.isClosed.measurableSet
  have hK_fin : μ K < ⊤ := by
    rw [hμ]
    exact Riemannian.chartLocalMeasure_compact_lt_top (I := I) (g_fam t) α hρα_compact hρα_subord
  have h_ind_int : Integrable (K.indicator (fun _ => (1 : ℝ))) μ := by
    rw [integrable_indicator_iff hK_meas]
    exact integrableOn_const (hs := ne_of_lt hK_fin)
  have hbound : Integrable bound μ := by
    simpa only [bound, smul_eq_mul] using h_ind_int.const_mul (max C 0)
  have hballs_sub_I₁ : Metric.ball t 1 ⊆ I₁ := by
    intro s hs
    have hs' : |s - t| < 1 := by
      change dist s t < 1 at hs
      simpa [Real.dist_eq, Real.norm_eq_abs] using hs
    refine ⟨?_, ?_⟩
    · have := (abs_lt.mp hs').1; linarith
    · have := (abs_lt.mp hs').2; linarith
  have hdom : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t 1, ‖F' s x‖ ≤ bound x := by
    filter_upwards with x s hs
    by_cases hxK : x ∈ K
    · have hp : (s, x) ∈ I₁ ×ˢ K := ⟨hballs_sub_I₁ hs, hxK⟩
      have hFG : F' s x = G (s, x) := by
        simp only [F', G, F]
        rw [hF_deriv_explicit x s]
      rw [hFG, Real.norm_eq_abs]
      have hb : bound x = max C 0 := by
        simp only [bound, K, Set.indicator_of_mem hxK, mul_one]
      rw [hb]
      exact (hC (s, x) hp).trans (le_max_left _ _)
    · have hραx : ρα x = 0 := by
        by_contra hne
        exact hxK (subset_tsupport _ hne)
      have hzero : F' s x = 0 := by
        simp [F', F, hραx]
      rw [hzero, norm_zero]
      simp only [bound, K, Set.indicator_of_notMem hxK, mul_zero]
      exact le_rfl
  have hmain := Parametric.hasDerivAt_integral_withDensity (mu := μ) (rho := ρ) (f := F) (t := t)
    hρ_pos hρ_meas hf_meas hρ_deriv hF_deriv hf_int hbound hderiv_meas hdom
  have hL_eq : ∀ s, (∫ x, F s x ∂(μ.withDensity (fun x => ENNReal.ofReal (ρ s x))))
      = ∫ x, f s x ∂((Chart.chartLocalMeasure (I := I) (g_fam s) α).withDensity
          (fun y : M => ENNReal.ofReal (ρα y))) := by
    intro s
    have hmeasure : μ.withDensity (fun x => ENNReal.ofReal (ρ s x)) =
        Chart.chartLocalMeasure (I := I) (g_fam s) α := by
      rw [hμ]
      exact (chartLocalMeasure_eq_withDensity (I := I) (g_fam t) (g_fam s) α).symm
    rw [hmeasure]
    conv_rhs =>
      rw [integral_withDensity_eq_integral_toReal_smul₀
        (f := fun x => ENNReal.ofReal (ρα x))
        (ENNReal.measurable_ofReal.comp_aemeasurable hρα_cont.aemeasurable)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (f s)]
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (hρα_nonneg x), smul_eq_mul]
    simp only [F]
    ring
  have hR_eq : (∫ x, (deriv (fun s : ℝ => F s x) t + deriv (fun s : ℝ => ρ s x) t / ρ t x * F t x)
        ∂(μ.withDensity (fun x => ENNReal.ofReal (ρ t x))))
      = ∫ x, (deriv (fun s : ℝ => f s x) t
              + (1/2) * traceTimeDerivMetric (I := I) g_fam t x * f t x) *
            ρα x ∂(Chart.chartLocalMeasure (I := I) (g_fam t) α) := by
    have hmeasure : μ.withDensity (fun x => ENNReal.ofReal (ρ t x)) =
        Chart.chartLocalMeasure (I := I) (g_fam t) α := by
      rw [hμ]
      have h1 : (fun x => ENNReal.ofReal (ρ t x)) = fun _ => (1 : ℝ≥0∞) := by
        funext x; rw [hρ_t x, ENNReal.ofReal_one]
      rw [h1]
      change (Chart.chartLocalMeasure (I := I) (g_fam t) α).withDensity (1 : M → ℝ≥0∞) =
        Chart.chartLocalMeasure (I := I) (g_fam t) α
      rw [withDensity_one]
    rw [hmeasure]
    apply integral_congr_ae
    filter_upwards with x
    have hF_deriv_t : deriv (fun s : ℝ => F s x) t = deriv (fun s : ℝ => f s x) t * ρα x :=
      ((hf.hasDerivAt_time x t).mul_const (ρα x)).deriv
    rw [hF_deriv_t, hderivρ_t x, hρ_t x, div_one]
    simp only [F]
    ring
  exact (hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hL_eq s).symm)).congr_deriv hR_eq

end PerChartHasDerivAt

section CleanTheorem

variable {g_fam : ℝ → SmoothRiemannianMetric I M}

theorem first_variation_of_volume
    [T2Space M] [CompactSpace M]
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {f : ℝ → M → ℝ} {t₀ : ℝ}
    (hg : MetricFamilyRegularAt (I := I) g_fam)
    (hf : FunctionRegularAt f) :
    HasDerivAt
      (fun s : ℝ => ∫ x, f s x ∂(riemannianMeasureFamily (I := I) (M := M) g_fam s))
      (∫ x, (deriv (fun s : ℝ => f s x) t₀
              + (1/2) * traceTimeDerivMetric (I := I) g_fam t₀ x * f t₀ x)
          ∂(riemannianMeasureFamily (I := I) (M := M) g_fam t₀))
      t₀ := by
  have hf_cont_joint : Continuous (fun p : ℝ × M => f p.1 p.2) := hf.continuous_joint
  have hf_cont : ∀ᶠ s in 𝓝 t₀, Continuous (f s) := by
    refine Filter.Eventually.of_forall (fun s => ?_)
    have : Continuous ((fun p : ℝ × M => f p.1 p.2) ∘ (fun x : M => (s, x))) := by
      refine hf_cont_joint.comp ?_
      exact continuous_const.prodMk continuous_id
    exact this
  have hft₀_cont : Continuous (f t₀) := by
    have : Continuous ((fun p : ℝ × M => f p.1 p.2) ∘ (fun x : M => (t₀, x))) := by
      refine hf_cont_joint.comp ?_
      exact continuous_const.prodMk continuous_id
    exact this
  have h_deriv_cont : Continuous (fun x : M => deriv (fun s : ℝ => f s x) t₀) := by
    have : Continuous ((fun p : ℝ × M => deriv (fun s : ℝ => f s p.2) p.1)
        ∘ (fun x : M => (t₀, x))) :=
      hf.continuous_deriv_joint.comp (continuous_const.prodMk continuous_id)
    exact this
  have hh_cont : Continuous (fun x : M =>
      deriv (fun s : ℝ => f s x) t₀ +
      (1/2) * traceTimeDerivMetric (I := I) g_fam t₀ x * f t₀ x) := by
    refine Continuous.add h_deriv_cont ?_
    refine Continuous.mul ?_ hft₀_cont
    refine Continuous.mul continuous_const ?_
    exact traceTimeDerivMetric_continuous (I := I) (M := M) hg
  refine volume_variation_formula_of_chart_derivs
    (I := I) (M := M) g_fam f t₀ hf_cont hh_cont ?_
  intro α hα
  exact per_chart_hasDerivAt (I := I) (M := M) hg hf α

end CleanTheorem

end CleanVolumeVariation



end DifferentialGeometry.Analysis.Integration.Measure.Family
