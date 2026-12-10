module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointSmoothness

public section

noncomputable section

open Bundle Filter Set
open scoped Topology Manifold ContDiff
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Metric.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private theorem chartGramFamilyJointSmoothOn_of_chartGramMatrix
    {g : ℝ → SmoothRiemannianMetric I M} {Ω : Set ℝ} (hΩ : IsOpen Ω)
    (hg : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (Ω ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (x₀ : M) :
    ChartCurvature.chartGramFamilyJointSmoothOn (I := I) g x₀ Ω := by
  classical
  intro i j t y ht hy
  set e := trivializationAt E (TangentSpace I) x₀
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm (extChartAt I x₀).target :=
    contMDiffOn_extChartAt_symm (I := I) x₀
  have hsubset : (extChartAt I x₀).target ⊆ (extChartAt I x₀).symm ⁻¹' e.baseSet := by
    intro z hz
    have hsource : (extChartAt I x₀).symm z ∈ (extChartAt I x₀).source :=
      (extChartAt I x₀).map_target hz
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsource
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact hsource
  have hσ1 : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × E => p.1) (Ω ×ˢ interior (extChartAt I x₀).target) :=
    (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffOn
  have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞
      (fun p : ℝ × E => p.2) (Ω ×ˢ interior (extChartAt I x₀).target) :=
    (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffOn
  have hmaps2 : Set.MapsTo (fun p : ℝ × E => p.2)
      (Ω ×ˢ interior (extChartAt I x₀).target) (extChartAt I x₀).target :=
    fun p hp => interior_subset hp.2
  have hσ2 : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞
      (fun p : ℝ × E => (extChartAt I x₀).symm p.2)
      (Ω ×ˢ interior (extChartAt I x₀).target) :=
    hsymm.comp hsnd hmaps2
  have hσ : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × E => (p.1, (extChartAt I x₀).symm p.2))
      (Ω ×ˢ interior (extChartAt I x₀).target) :=
    hσ1.prodMk hσ2
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × E => Coordinates.chartGramOnE (I := I) (g p.1) x₀ i j p.2)
      (Ω ×ˢ interior (extChartAt I x₀).target) := by
    refine ((hg x₀ i j).comp hσ (fun p hp =>
      ⟨hp.1, hsubset (interior_subset hp.2)⟩)).congr ?_
    intro p _
    rfl
  exact (hcomp.contDiffOn (t, y) ⟨ht, hy⟩).contDiffAt
    ((hΩ.prod isOpen_interior).mem_nhds ⟨ht, hy⟩)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
theorem contMDiffOn_covDerivAlong_metricFamily
    {g : ℝ → SmoothRiemannianMetric I M} {α : ℝ → M} {Ω : Set ℝ}
    (hΩ : IsOpen Ω)
    (hg : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (Ω ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hα : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I ∞ α Ω)
    {Y : ∀ s, TangentSpace I (α s)}
    (hY : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I.tangent ∞
      (fun s : ℝ =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (α s) (Y s) : TangentBundle I M)) Ω) :
    ContMDiffOn (modelWithCornersSelf ℝ ℝ) I.tangent ∞
      (fun s : ℝ =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (α s)
          (covDerivAlong (I := I) (g s) α Y s) : TangentBundle I M)) Ω := by
  classical
  intro t ht
  have hnhds : Ω ∈ 𝓝 t := hΩ.mem_nhds ht
  let e := trivializationAt E (TangentSpace I : M → Type _) (α t)
  let u : ℝ → E := chartCurve (I := I) (α t) α
  let rep : ℝ → E := chartRepAtBase (I := I) (α t) α Y
  have halphaAt : ContMDiffAt (modelWithCornersSelf ℝ ℝ) I ∞ α t :=
    (hα t ht).contMDiffAt hnhds
  have hYAt : ContMDiffAt (modelWithCornersSelf ℝ ℝ) I.tangent ∞
      (fun s : ℝ =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (α s) (Y s) : TangentBundle I M)) t :=
    (hY t ht).contMDiffAt hnhds
  have huInf : ContDiffAt ℝ ∞ u t := by
    have h := (contMDiffAt_extChartAt (I := I) (x := α t) (n := ∞)).comp t halphaAt
    exact contMDiffAt_iff_contDiffAt.mp h
  have hrepInf : ContDiffAt ℝ ∞ rep t := by
    have hcoord := (Bundle.contMDiffAt_totalSpace_iff.mp hYAt).2
    have hcoord' : ContDiffAt ℝ ∞
        (fun s : ℝ => (e (TotalSpace.mk' E (α s) (Y s))).2) t :=
      contMDiffAt_iff_contDiffAt.mp hcoord
    have hbase : ∀ᶠ s in 𝓝 t, α s ∈ e.baseSet :=
      halphaAt.continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (α t)))
    refine hcoord'.congr_of_eventuallyEq ?_
    filter_upwards [hbase] with s hs
    dsimp only [rep]
    rw [chartRepAtBase_apply]
    rw [(trivializationAt E (TangentSpace I) (α t)).continuousLinearMapAt_apply
      (R := Real)]
    rw [(trivializationAt E (TangentSpace I) (α t)).coe_linearMapAt_of_mem hs]
  have hdu : ContDiffAt ℝ ∞ (deriv u) t := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ u) t :=
      huInf.fderiv_right (m := ∞) le_rfl
    have happ := hfd.clm_apply (contDiffAt_const (c := (1 : ℝ)))
    have heq : (fun s => fderiv ℝ u s (1 : ℝ)) = deriv u := by
      funext s
      exact fderiv_apply_one_eq_deriv
    rwa [heq] at happ
  have hdrep : ContDiffAt ℝ ∞ (deriv rep) t := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ rep) t :=
      hrepInf.fderiv_right (m := ∞) le_rfl
    have happ := hfd.clm_apply (contDiffAt_const (c := (1 : ℝ)))
    have heq : (fun s => fderiv ℝ rep s (1 : ℝ)) = deriv rep := by
      funext s
      exact fderiv_apply_one_eq_deriv
    rwa [heq] at happ
  let hG := chartGramFamilyJointSmoothOn_of_chartGramMatrix hΩ hg (α t)
  have hGamma (i j k : Fin (Module.finrank ℝ E)) :
      ContDiffAt ℝ ∞
        (fun s => Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g s) (α t) i j k (u s)) t := by
    have hu_mem : u t ∈ interior (extChartAt I (α t)).target :=
      extChartAt_target_subset_interior_of_boundaryless (I := I) (α t)
        ((extChartAt I (α t)).map_source
          (mem_extChartAt_source (I := I) (α t)))
    have hrawAt := ChartCurvature.chartChristoffel_joint_contDiffAt (I := I)
      g (α t) hG i j k ht hu_mem
    let base : ℝ → ℝ × E := fun s => (s, u s)
    have hbase : ContDiffAt ℝ ∞ base t := contDiffAt_id.prodMk huInf
    have hcomp := hrawAt.comp t hbase
    with_unfolding_all exact hcomp
  have hchrist : ContDiffAt ℝ ∞
      (fun s => chartChristoffelContraction (I := I)
        (g s) (α t) (deriv u s) (rep s) (u s)) t := by
    unfold chartChristoffelContraction
    refine ContDiffAt.sum fun k _ => ?_
    refine (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_).smul contDiffAt_const
    exact (((hGamma i j k).mul
      (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap.contDiff.contDiffAt.comp
        t hdu)).mul
      (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap.contDiff.contDiffAt.comp
        t hrepInf))
  have hchart : ContDiffAt ℝ ∞
      (fun s => chartCovDerivAlong (I := I) (g s)
        (α t) α rep s) t := by
    with_unfolding_all exact hdrep.add hchrist
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨halphaAt, ?_⟩
  have hsrc : ∀ᶠ s in 𝓝 t, α s ∈ (chartAt H (α t)).source :=
    halphaAt.continuousAt.preimage_mem_nhds
      ((chartAt H (α t)).open_source.mem_nhds (mem_chart_source H (α t)))
  have heq :
      (fun s =>
        (e (TotalSpace.mk' E (α s)
          (covDerivAlong (I := I) (g s) α Y s))).2)
        =ᶠ[𝓝 t]
      (fun s => chartCovDerivAlong (I := I) (g s)
        (α t) α rep s) := by
    filter_upwards [hsrc, hnhds] with s hs hsOmega
    have hYsAt : ContMDiffAt (modelWithCornersSelf ℝ ℝ) I.tangent 2
        (fun r : ℝ =>
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (α r) (Y r) : TangentBundle I M)) s :=
      ((hY s hsOmega).contMDiffAt (hΩ.mem_nhds hsOmega)).of_le
        (by
          change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hYdiff := Connection.ParallelTransport.Derivative.differentiableAt_chartRepAt_of_contMDiffAt_two (I := I) hYsAt
    have halphaS : MDifferentiableAt (modelWithCornersSelf ℝ ℝ) I α s :=
      ((hα s hsOmega).contMDiffAt (hΩ.mem_nhds hsOmega)).mdifferentiableAt (by norm_num)
    have hinv := Connection.ParallelTransport.Derivative.covDeriv_chartAt (I := I) (g s) α Y s (α t) halphaS hs hYdiff
    have hbase : α s ∈ e.baseSet := by
      simpa only [e, trivializationAt_baseSet_eq_chartAt_source] using hs
    have hcoord :
        (e (TotalSpace.mk' E (α s)
          (covDerivAlong (I := I) (g s) α Y s))).2 =
          e.continuousLinearMapAt Real (α s)
            (covDerivAlong (I := I) (g s) α Y s) := by
      symm
      rw [e.continuousLinearMapAt_apply (R := Real)]
      rw [e.coe_linearMapAt_of_mem hbase]
    rw [hcoord, ← hinv]
    exact e.continuousLinearMapAt_symmL (R := Real) hbase _
  exact contMDiffAt_iff_contDiffAt.mpr (hchart.congr_of_eventuallyEq heq)

end DifferentialGeometry.Geometry.Metric.Family
