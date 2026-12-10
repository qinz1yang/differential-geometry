module

public import DifferentialGeometry.Analysis.Calculus.Inverse.MatrixSmoothness
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointSmoothness
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn
public import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
public import DifferentialGeometry.Geometry.Comparison.Variation.Coordinates.FixedChartIdentities
public import DifferentialGeometry.Geometry.Comparison.Variation.Curve.ArcLength
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
public import DifferentialGeometry.Geometry.Metric.Defs

public section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function Bundle
open scoped Topology Manifold BigOperators ContDiff Matrix

namespace DifferentialGeometry.Geometry.Metric.Family.ChartCurvature

open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace MetricFamilySmoothOn

theorem _root_.DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartGramFamilyJointSmoothOn
    {D : Analysis.TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (α : M) :
    chartGramFamilyJointSmoothOn (I := I) (fun t => g_fam t) α D.regular := by
  intro i j s₀ y₀ hs hy
  exact (MetricFamilySmoothOn.chartGramOnE_contDiffOn
    (I := I) hG (J := D.regular) Subset.rfl α i j).contDiffAt
    (prod_mem_nhds (D.regular_isOpen.mem_nhds hs) (isOpen_interior.mem_nhds hy))

variable [I.Boundaryless]

omit [I.Boundaryless] in
open scoped Matrix.Norms.Elementwise in
theorem _root_.DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartInvGramMatrix_jointContMDiffOn
    {D : Analysis.TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => chartInvGramMatrix (I := I) (g_fam p.2) α p.1 i j)
      ((chartAt H α).source ×ˢ D.regular) := by
  let A := fun (p : M × ℝ) (k l : Fin (Module.finrank ℝ E)) =>
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_fam p.2) α p.1 k l
  have hA : ContMDiffOn (I.prod 𝓘(ℝ))
      𝓘(ℝ, (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ)) ∞ A
      ((chartAt H α).source ×ˢ D.regular) := by
    apply contMDiffOn_pi_module_iff.mpr
    intro k
    apply contMDiffOn_pi_module_iff.mpr
    intro l
    exact (chartGramMatrix_joint_contMDiffOn g_fam D.regular
      (hG.metricCLMSection_contMDiffOn Subset.rfl) α k l).comp
      (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun p hp => ⟨hp.2, hp.1⟩)
  intro p hp
  have hdet : Matrix.det (A p) ≠ 0 := ne_of_gt
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (g_fam p.2) α hp.1)
  have hinv := DifferentialGeometry.Analysis.contDiffAt_inv_of_entries
    (fun B : (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) => B)
    (fun k l => (contDiff_pi.mp (contDiff_pi.mp contDiff_id k) l)) hdet i j
  exact hinv.contMDiffAt.comp_contMDiffWithinAt p (hA p hp)

theorem _root_.DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.chartChristoffel_comp_extChartAt_jointContMDiffOn
    {D : Analysis.TimeInterval.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (α : M) (i j k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ =>
        ChartBridge.Christoffel.chartChristoffel (I := I) (g_fam p.2) α i j k (extChartAt I α p.1))
      ((chartAt H α).source ×ˢ D.regular) := by
  have hGram := MetricFamilySmoothOn.chartGramFamilyJointSmoothOn (I := I) g_fam hG α
  have hmove : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ D.regular) := by
    refine ContMDiffOn.prodMk contMDiffOn_snd ?_
    exact (contMDiffOn_extChartAt (I := I) (x := α)).comp contMDiffOn_fst
      (fun p hp => hp.1)
  intro p hp
  obtain ⟨hx, ht⟩ := hp
  have hxsrc : p.1 ∈ (extChartAt I α).source := by
    rw [extChartAt_source (I := I)]
    exact hx
  have hy : extChartAt I α p.1 ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hxsrc)
  have hentry := chartChristoffel_joint_contDiffAt (I := I) (fun t => g_fam t) α hGram i j k ht hy
  have hentryM : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞
      (fun r : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I) (g_fam r.1) α i j k r.2)
      (p.2, extChartAt I α p.1) :=
    hentry.contMDiffAt
  have hmoveAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × E) ∞
      (fun q : M × ℝ => (q.2, extChartAt I α q.1))
      ((chartAt H α).source ×ˢ D.regular) p := by
    have hm := hmove p ⟨hx, ht⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm
  have hcomp := hentryM.comp_contMDiffWithinAt p hmoveAt
  change ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
    (fun q : M × ℝ =>
      ChartBridge.Christoffel.chartChristoffel (I := I) (g_fam q.2) α i j k (extChartAt I α q.1))
    ((chartAt H α).source ×ˢ D.regular) p at hcomp
  exact hcomp

end MetricFamilySmoothOn

theorem contDiffOn_two_metric_inner_variation_field
    {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (T : Real)
    (f : Real → Real → M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D (S.family D).metric)
    (hf : IsSmoothVariation (I := I) f) (u : Real) :
    ContDiffOn Real 2
      (fun p : Real × Real =>
        (S.metric (T - p.1)).inner (f u p.2)
          (lVelocity (I := I) (fun v : Real => f v p.2) u)
          (lVelocity (I := I) (fun v : Real => f v p.2) u))
      {p : Real × Real | T - p.1 ∈ D.regular} := by
  have hswap : IsSmoothVariation (I := I)
      (fun a b : Real => f b a) := by
    exact (hf : ContMDiff _ _ _ _).comp
      (contMDiff_snd.prodMk contMDiff_fst)
  have hYone : ContMDiff 𝓘(Real, Real) (I.prod 𝓘(Real, E)) (7 : ℕ)
      (fun tau : Real =>
        (TotalSpace.mk' E (E := TangentSpace I) (f u tau)
          (lVelocity (I := I) (fun v : Real => f v tau) u) :
            TangentBundle I M)) := by
    have hbase := Comparison.Variation.Curve.velocity_totalSpace_contMDiff
      (I := I) (M := M) (fun a b : Real => f b a) hswap
    have hcomp := hbase.comp
      (contMDiff_id.prodMk contMDiff_const : ContMDiff 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) (7 : ℕ)
        (fun tau : Real => (tau, u)))
    simpa only [lVelocity, Function.comp_def, id_eq] using hcomp
  have hYall : ContMDiff
      (𝓘(Real, Real).prod 𝓘(Real, Real)) (I.prod 𝓘(Real, E)) (7 : ℕ)
      (fun p : Real × Real =>
        (TotalSpace.mk' E (E := TangentSpace I) (f u p.2)
          (lVelocity (I := I) (fun v : Real => f v p.2) u) :
            TangentBundle I M)) := by
    have hcomp := hYone.comp
      (contMDiff_snd : ContMDiff
        (𝓘(Real, Real).prod 𝓘(Real, Real)) 𝓘(Real, Real) (7 : ℕ)
        (fun p : Real × Real => p.2))
    simpa only [Function.comp_def] using hcomp
  have hbaseAll : ContMDiff
      (𝓘(Real, Real).prod 𝓘(Real, Real)) I (8 : ℕ)
      (fun p : Real × Real => f u p.2) := by
    exact (hf : ContMDiff _ _ (8 : ℕ) _).comp
      (contMDiff_const.prodMk contMDiff_snd)
  intro p hp
  have hbaseAt : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) I (2 : WithTop ℕ∞)
      (fun q : Real × Real => f u q.2) p :=
    hbaseAll.contMDiffAt.of_le (by norm_num)
  have harg : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real))
      (𝓘(Real, Real).prod I) (2 : WithTop ℕ∞)
      (fun q : Real × Real => (T - q.1, f u q.2)) p :=
    (contMDiffAt_const.sub contMDiffAt_fst).prodMk hbaseAt
  have hmetric₀ := hG.metricCLMSmoothAt
    (t := T - p.1) (x := f u p.2) (D.regular_isOpen.mem_nhds hp)
  have hmetric : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) (2 : WithTop ℕ∞)
      (fun q : Real × Real =>
        TotalSpace.mk' (E →L[Real] E →L[Real] Real)
          (E := fun y => TangentSpace I y →L[Real]
            TangentSpace I y →L[Real] Real)
          (f u q.2) ((S.metric (T - q.1)).inner (f u q.2))) p := by
    simpa only [SolutionBasic.SolutionFamily.family_metric, Function.comp_def] using
      (hmetric₀.of_le (by
        change (↑(2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat)
        exact WithTop.coe_le_coe.mpr le_top)).comp p harg
  have hY : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) (I.prod 𝓘(Real, E))
      (2 : WithTop ℕ∞)
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := TangentSpace I) (f u q.2)
          (lVelocity (I := I) (fun v : Real => f v q.2) u) :
            TangentBundle I M)) p :=
    hYall.contMDiffAt.of_le (by norm_num)
  have htotal := ContMDiffAt.clm_bundle_apply₂
    (E₁ := fun y : M => TangentSpace I y)
    (E₂ := fun y : M => TangentSpace I y)
    (E₃ := fun _ : M => Real) hmetric hY hY
  have hscalar : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) 𝓘(Real, Real)
      (2 : WithTop ℕ∞)
      (fun q : Real × Real =>
        (S.metric (T - q.1)).inner (f u q.2)
          (lVelocity (I := I) (fun v : Real => f v q.2) u)
          (lVelocity (I := I) (fun v : Real => f v q.2) u)) p := by
    rw [Bundle.contMDiffAt_totalSpace_iff] at htotal
    convert htotal.2 using 1 ; rfl
  have hcd : ContDiffAt Real 2
      (fun q : Real × Real =>
        (S.metric (T - q.1)).inner (f u q.2)
          (lVelocity (I := I) (fun v : Real => f v q.2) u)
          (lVelocity (I := I) (fun v : Real => f v q.2) u)) p := by
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hscalar
  exact hcd.contDiffWithinAt

end DifferentialGeometry.Geometry.Metric.Family.ChartCurvature
