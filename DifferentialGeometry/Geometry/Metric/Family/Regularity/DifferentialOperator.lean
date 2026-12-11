module

public import DifferentialGeometry.Geometry.Metric.Family.Regularity.Gradient
public import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
public import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Family

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

namespace MetricFamilySmoothOn

omit [CompleteSpace E] in
private theorem metric_joint_contMDiffOn
    {D : Analysis.TimeInterval.RealTimeInterval} {g : Real → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    {J : Set Real} (hJreg : J ⊆ D.regular) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)) := by
  intro p hp
  exact (hG.metricCLMSmoothAt (t := p.1) (x := p.2)
    (D.regular_isOpen.mem_nhds (hJreg hp.1))).contMDiffWithinAt

omit [CompleteSpace E] in
theorem chartGramMatrix_contDiffOn
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set Real} (hJ : J ⊆ D.regular) (α : M)
    (i j : Fin (Module.finrank Real E)) :
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M => chartGramMatrix (I := I) (G.metric p.1) α p.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  exact chartGramMatrix_joint_contMDiffOn G.metric J (metric_joint_contMDiffOn hG hJ) α i j

omit [CompleteSpace E] in
theorem chartGramMatrix_continuousOn
    {D : Analysis.TimeInterval.RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set Real} (hJ : J ⊆ D.regular) (α : M)
    (i j : Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun p : Real × M => chartGramMatrix (I := I) (G.metric p.1) α p.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  exact (hG.chartGramMatrix_continuousOn_carrier α i j).mono
    (Set.prod_mono (hJ.trans D.regular_subset) Set.Subset.rfl)

omit [CompleteSpace E] in
theorem gradient_continuousOn
    {D : Analysis.TimeInterval.RealTimeInterval}
    {g_fam : Real → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {J : Set Real} (hJreg : J ⊆ D.regular)
    {ρ : M → Real}
    (hρ : ContMDiff I (modelWithCornersSelf Real Real) ∞ ρ) :
    ContinuousOn
      (fun p : Real × M =>
        (TotalSpace.mk' E p.2
          (gradFun (I := I) (g_fam p.1) ρ p.2) : TangentBundle I M))
      (J ×ˢ (Set.univ : Set M)) := by
  exact (hG.gradient_joint_contMDiffOn
    (hρ.comp contMDiff_snd).contMDiffOn).continuousOn.mono (Set.prod_mono hJreg Subset.rfl)

omit [CompleteSpace E] in
private theorem gradientNormSqOnE_continuousOn
    {D : Analysis.TimeInterval.RealTimeInterval}
    {g_fam : Real → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {J : Set Real} (hJreg : J ⊆ D.regular)
    (α : M) {ρ : M → Real} (hρ : ContMDiff I 𝓘(Real, Real) ∞ ρ) :
    ContinuousOn
      (fun p : Real × E =>
        ∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
          chartInvGramOnE (I := I) (g_fam p.1) α i j p.2 *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (scalarOnE (I := I) α ρ) p.2 *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (scalarOnE (I := I) α ρ) p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  classical
  refine continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_
  exact ((chartInvGramOnE_continuousOn (I := I) hG hJreg α i j).mul
    (Regularity.scalarPartialOnE_continuousOn (I := I) α hρ J j)).mul
    (Regularity.scalarPartialOnE_continuousOn (I := I) α hρ J i)

omit [CompleteSpace E] in
private theorem leviCivitaLaplacianOnE_continuousOn
    {D : Analysis.TimeInterval.RealTimeInterval}
    {g_fam : Real → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {J : Set Real} (hJreg : J ⊆ D.regular) (hJ : UniqueDiffOn Real J)
    (α : M) {ρ : M → Real} (hρ : ContMDiff I 𝓘(Real, Real) ∞ ρ) :
    ContinuousOn
      (fun p : Real × E =>
        ∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
          chartInvGramOnE (I := I) (g_fam p.1) α i j p.2 *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (scalarOnE (I := I) α ρ)) p.2 -
              ∑ k : Fin (Module.finrank Real E),
                ChartBridge.Christoffel.chartChristoffel (I := I) (g_fam p.1) α i j k p.2 *
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α ρ) p.2))
      (J ×ˢ interior (extChartAt I α).target) := by
  classical
  refine continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_
  refine (chartInvGramOnE_continuousOn (I := I) hG hJreg α i j).mul ?_
  refine (Regularity.scalarSecondPartialOnE_continuousOn (I := I) α hρ J i j).sub ?_
  refine continuousOn_finsetSum _ fun k _ => ?_
  exact (chartChristoffelOnE_continuousOn (I := I) hG hJreg hJ α i j k).mul
    (Regularity.scalarPartialOnE_continuousOn (I := I) α hρ J k)

omit [CompleteSpace E] in
theorem gradient_norm_sq_continuousOn [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval}
    {g_fam : Real → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {J : Set Real} (hJreg : J ⊆ D.regular)
    {ρ : M → Real} (hρ : ContMDiff I 𝓘(Real, Real) ∞ ρ) :
    ContinuousOn
      (fun p : Real × M =>
        (g_fam p.1).inner p.2
          (gradientFun (I := I) (g_fam p.1) ρ p.2)
          (gradientFun (I := I) (g_fam p.1) ρ p.2))
      (J ×ˢ (Set.univ : Set M)) := by
  classical
  refine continuousOn_of_locally_continuousOn ?_
  intro p hp
  let α := p.2
  let U : Set (Real × M) := Set.univ ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hpU : p ∈ U := ⟨Set.mem_univ _, self_mem_chartLeviCivitaGoodSet (I := I) (α := α)⟩
  refine ⟨U, isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) α), hpU, ?_⟩
  let S : Set (Real × M) := J ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hψ : ContinuousOn (fun q : Real × M => (q.1, extChartAt I α q.2)) S :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) α).comp continuous_snd.continuousOn
        fun q hq => chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq.2)
  have hmaps : MapsTo (fun q : Real × M => (q.1, extChartAt I α q.2)) S
      (J ×ˢ interior (extChartAt I α).target) :=
    fun q hq => ⟨hq.1,
      chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hq.2⟩
  have hlocal := (gradientNormSqOnE_continuousOn (I := I) hG hJreg α hρ).comp hψ hmaps
  refine (hlocal.congr ?_).mono ?_
  · intro q hq
    simp only [Function.comp_apply]
    change (g_fam q.1).inner q.2
        (gradFun (I := I) (g_fam q.1) ρ q.2)
        (gradFun (I := I) (g_fam q.1) ρ q.2) = _
    rw [grad_norm_sq_chart (I := I) (g_fam q.1) α (hρ.mdifferentiable (by simp) q.2)
      (chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hq.2)]
    simp only [chartInvGramOnE_def]
    rw [(extChartAt I α).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq.2)]
  · intro q hq
    exact ⟨hq.1.1, hq.2.2⟩

omit [CompleteSpace E] in
theorem leviCivitaLaplacian_continuousOn [I.Boundaryless] [T2Space M]
    {D : Analysis.TimeInterval.RealTimeInterval}
    {g_fam : Real → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {J : Set Real} (hJreg : J ⊆ D.regular) (hJ : UniqueDiffOn Real J)
    {ρ : M → Real} (hρ : ContMDiff I 𝓘(Real, Real) ∞ ρ) :
    ContinuousOn
      (fun p : Real × M =>
        laplacian (I := I) (leviCivitaConnection (I := I) (g_fam p.1))
          (g_fam p.1) ρ p.2)
      (J ×ˢ (Set.univ : Set M)) := by
  classical
  refine continuousOn_of_locally_continuousOn ?_
  intro p hp
  let α := p.2
  let U : Set (Real × M) := Set.univ ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hpU : p ∈ U := ⟨Set.mem_univ _, self_mem_chartLeviCivitaGoodSet (I := I) (α := α)⟩
  refine ⟨U, isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) α), hpU, ?_⟩
  let S : Set (Real × M) := J ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hψ : ContinuousOn (fun q : Real × M => (q.1, extChartAt I α q.2)) S :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) α).comp continuous_snd.continuousOn
        fun q hq => chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq.2)
  have hmaps : MapsTo (fun q : Real × M => (q.1, extChartAt I α q.2)) S
      (J ×ˢ interior (extChartAt I α).target) :=
    fun q hq => ⟨hq.1,
      chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hq.2⟩
  have hlocal :=
    (leviCivitaLaplacianOnE_continuousOn (I := I) hG hJreg hJ α hρ).comp hψ hmaps
  refine (hlocal.congr ?_).mono ?_
  · intro q hq
    simp only [Function.comp_apply]
    rw [laplacian_eq_chart_hessian_trace (I := I) (g_fam q.1) α hρ
      (chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hq.2)]
    simp only [chartHessianTensor_def, chartIteratedPartialDeriv_def,
      chartInvGramOnE_def]
    rw [(extChartAt I α).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq.2)]
  · intro q hq
    exact ⟨hq.1.1, hq.2.2⟩

end MetricFamilySmoothOn

namespace MetricConnectionFamily

omit [CompleteSpace E] in
theorem gradientAt_continuousOn
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {D : Analysis.TimeInterval.RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set Real} (hJreg : J ⊆ D.regular)
    {ρ : M → Real}
    (hρ : ContMDiff I (modelWithCornersSelf Real Real) ∞ ρ) :
    ContinuousOn
      (fun p : Real × M =>
        (TotalSpace.mk' E p.2
          (Family.gradientAt (I := I) G p.1 ρ p.2) : TangentBundle I M))
      (J ×ˢ (Set.univ : Set M)) := by
  have h := MetricFamilySmoothOn.gradient_continuousOn
    (I := I) (g_fam := G.metric) hG hJreg hρ
  have hfun : (fun p : Real × M =>
      (TotalSpace.mk' E p.2 (Family.gradientAt (I := I) G p.1 ρ p.2) : TangentBundle I M)) =
      fun p : Real × M =>
        (TotalSpace.mk' E p.2 (gradFun (I := I) (G.metric p.1) ρ p.2) : TangentBundle I M) := by
    funext p
    congr 1
  rw [hfun]
  exact h

omit [CompleteSpace E] in
theorem gradient_norm_sq_continuousOn [I.Boundaryless]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {D : Analysis.TimeInterval.RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set Real} (hJreg : J ⊆ D.regular)
    {ρ : M → Real} (hρ : ContMDiff I 𝓘(Real, Real) ∞ ρ) :
    ContinuousOn
      (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) ρ p.2)
          (gradientFun (I := I) (G.metric p.1) ρ p.2))
      (J ×ˢ (Set.univ : Set M)) := by
  simpa only [MetricConnectionFamily.restrict_metric] using
    MetricFamilySmoothOn.gradient_norm_sq_continuousOn
      (I := I) (g_fam := G.metric) hG hJreg hρ

omit [CompleteSpace E] in
theorem laplacianAt_continuousOn [I.Boundaryless] [T2Space M]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {D : Analysis.TimeInterval.RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set Real} (hJreg : J ⊆ D.regular) (hJ : UniqueDiffOn Real J)
    (hconn : ∀ t ∈ J,
      G.connection t = leviCivitaConnection (I := I) (G.metric t))
    {ρ : M → Real} (hρ : ContMDiff I 𝓘(Real, Real) ∞ ρ) :
    ContinuousOn (fun p : Real × M => Family.laplacianAt (I := I) G p.1 ρ p.2)
      (J ×ˢ (Set.univ : Set M)) := by
  have hlevi := MetricFamilySmoothOn.leviCivitaLaplacian_continuousOn
    (I := I) (g_fam := G.metric) hG hJreg hJ hρ
  refine hlevi.congr ?_
  intro p hp
  change Family.laplacianAt (I := I) G p.1 ρ p.2 =
    laplacian (I := I) (leviCivitaConnection (I := I) (G.metric p.1))
      (G.metric p.1) ρ p.2
  rw [Family.laplacianAt_eq, hconn p.1 hp.1]

omit [CompleteSpace E] in
theorem heatOperatorWithDrift_continuousOn [I.Boundaryless] [T2Space M]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {D : Analysis.TimeInterval.RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set Real} (hJreg : J ⊆ D.regular) (hJ : UniqueDiffOn Real J)
    (hconn : ∀ t ∈ J,
      G.connection t = leviCivitaConnection (I := I) (G.metric t))
    (X : Real → (x : M) → TangentSpace I x)
    {ρ : M → Real} (hρ : ContMDiff I 𝓘(Real, Real) ∞ ρ)
    (hdrift : ContinuousOn (fun p : Real × M =>
      Family.driftTerm (I := I) G p.1 (X p.1) ρ p.2)
      (J ×ˢ (Set.univ : Set M))) :
    ContinuousOn (fun p : Real × M =>
      Family.heatOperatorWithDrift (I := I) G p.1 (X p.1) ρ p.2)
      (J ×ˢ (Set.univ : Set M)) := by
  have h := (G.laplacianAt_continuousOn hG hJreg hJ hconn hρ).add hdrift
  change ContinuousOn (fun p : Real × M =>
    Family.laplacianAt (I := I) G p.1 ρ p.2 + Family.driftTerm (I := I) G p.1 (X p.1) ρ p.2)
      (J ×ˢ (Set.univ : Set M)) at h
  exact h

omit [CompleteSpace E] in
theorem driftTerm_continuousOn
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {D : Analysis.TimeInterval.RealTimeInterval}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJreg : J ⊆ D.regular)
    (X : ℝ → (x : M) → TangentSpace I x)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (J ×ˢ (Set.univ : Set M)))
    {rho : M → ℝ} (hrho : ContMDiff I 𝓘(ℝ, ℝ) ∞ rho) :
    ContinuousOn (fun p : ℝ × M =>
      Family.driftTerm (I := I) G p.1 (X p.1) rho p.2)
      (J ×ˢ (Set.univ : Set M)) := by
  intro p hp
  have hmetric := (hG.metricCLMSmoothAt (t := p.1) (x := p.2)
    (D.regular_isOpen.mem_nhds (hJreg hp.1))).continuousAt.continuousWithinAt
      (s := J ×ˢ (Set.univ : Set M))
  have hgrad := G.gradientAt_continuousOn hG hJreg hrho p hp
  have hpair : ContinuousWithinAt
      (fun q : ℝ × M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q.2
        ((G.metric q.1).inner q.2 (X q.1 q.2)
          (Family.gradientAt (I := I) G q.1 rho q.2)))
      (J ×ˢ (Set.univ : Set M)) p :=
    hmetric.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (hX p hp) hgrad
  simp only [FiberBundle.continuousWithinAt_totalSpace] at hpair
  exact hpair.2

end MetricConnectionFamily

end DifferentialGeometry.Geometry.Metric.Family
