module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter
public import DifferentialGeometry.Geometry.Curvature.Coordinates.ScalarTrace
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothness
public import DifferentialGeometry.Geometry.Operator.Family.DifferentialOperator
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Operator.Family.Gram.Smoothness

public section

noncomputable section

open Set Bundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Metric.Family.ChartCurvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
private lemma chartScalarOnE_contDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (p : M) {J : Set ℝ}
    (hG : chartGramFamilySmoothWithinOn (I := I) g p J) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × E => Curvature.chartScalarOfGram
        (fun q : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (I := I) (g q.1) p ((extChartAt I p).symm q.2)) z)
      (J ×ˢ interior (extChartAt I p).target) := by
  intro z hz
  have hEntry : ∀ a b : Fin (Module.finrank ℝ E),
      ContDiffWithinAt ℝ ∞
        (fun q : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (I := I) (g q.1) p ((extChartAt I p).symm q.2) a b)
        (J ×ˢ interior (extChartAt I p).target) z := by
    intro a b
    have h := hG a b hz.1 hz.2
    simpa only [Coordinates.chartGramOnE_def] using h
  have hx_base : (extChartAt I p).symm z.2 ∈
      (trivializationAt E (TangentSpace I) p).baseSet := by
    have hsource : (extChartAt I p).symm z.2 ∈ (extChartAt I p).source :=
      (extChartAt I p).map_target (interior_subset hz.2)
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsource
    exact hsource
  have hdet : (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
      (I := I) (g z.1) p ((extChartAt I p).symm z.2)).det ≠ 0 :=
    ne_of_gt (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos
      (I := I) (g z.1) p hx_base)
  exact Curvature.contDiffWithinAt_chartScalarOfGram (S := J)
    (U := interior (extChartAt I p).target) isOpen_interior hz hEntry hdet

theorem scalarOnE_contDiffOn_of_chartGramFamilySmoothWithinOn
    (g : ℝ → SmoothRiemannianMetric I M) (p : M) {J : Set ℝ}
    (hG : chartGramFamilySmoothWithinOn (I := I) g p J) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E =>
      DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) p (Curvature.metricScalarAt (g z.1)) z.2)
      (J ×ˢ interior (extChartAt I p).target) := by
  have hs : ContDiffOn ℝ ∞ (fun z : ℝ × E =>
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (g z.1) p i j z.2 * Curvature.chartRicciTensor (g z.1) p i j z.2)
      (J ×ˢ interior (extChartAt I p).target) :=
    chartScalarOnE_contDiffOn (I := I) g p hG
  apply hs.congr
  intro z hz
  have hy := interior_subset hz.2
  have hx : (extChartAt I p).symm z.2 ∈ chartLeviCivitaGoodSet (I := I) p := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact (extChartAt I p).map_target hy
  change Curvature.metricScalarAt (g z.1) ((extChartAt I p).symm z.2) = _
  rw [DifferentialGeometry.Geometry.Curvature.metricScalar_chartTrace_eq (g z.1) p hx]
  simp only [(extChartAt I p).right_inv hy]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simpa only [(extChartAt I p).right_inv hy] using
    ricciTensor_chartBasisVec_alpha_eq (g z.1) p i j hx

end DifferentialGeometry.Geometry.Metric.Family.ChartCurvature

end

noncomputable section
open Set Bundle Manifold
open DifferentialGeometry.Analysis.Multilinear.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Geometry.Metric.Family.ChartCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
  (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (J ×ˢ (univ : Set M)))

include hg

omit [I.Boundaryless] [T2Space M] in
private theorem gram_smooth (p : M) : chartGramFamilySmoothWithinOn g p J :=
  chartGramFamilySmoothWithinOn_of_contMDiffOn g p
    (chartGramMatrix_joint_contMDiffOn g J hg p)

private theorem scalar_partial_smooth (p : M) (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => partialDeriv (E := E) i
      (scalarOnE (I := I) p (Curvature.metricScalarAt (g z.1))) z.2)
      (J ×ˢ interior (extChartAt I p).target) := by
  intro z hz
  exact partialDeriv_joint_contDiffWithinAt
    (fun t y => scalarOnE (I := I) p (Curvature.metricScalarAt (g t)) y) i isOpen_interior hz.1 hz.2
    (scalarOnE_contDiffOn_of_chartGramFamilySmoothWithinOn g p (gram_smooth g hg p) z hz)

private theorem scalar_gradient_chart_continuous (p : M) :
    ContinuousOn (fun z : ℝ × E =>
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (g z.1) p i j z.2 *
          partialDeriv (E := E) j (scalarOnE (I := I) p (Curvature.metricScalarAt (g z.1))) z.2 *
          partialDeriv (E := E) i (scalarOnE (I := I) p (Curvature.metricScalarAt (g z.1))) z.2)
      (J ×ˢ interior (extChartAt I p).target) := by
  have hGram : ∀ (i j : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E},
      s₀ ∈ J → y₀ ∈ interior (extChartAt I p).target →
      ContDiffWithinAt ℝ ∞
        (fun z : ℝ × E => Coordinates.chartGramOnE (I := I) (g z.1) p i j z.2)
        (J ×ˢ interior (extChartAt I p).target) (s₀, y₀) := by
    intro i j s₀ y₀ hs hy
    have h := gram_smooth g hg p
    unfold chartGramFamilySmoothWithinOn at h
    exact h i j hs hy
  change ContinuousOn
    (chartGradientNormSqOfScalar (I := I) g p
      (fun z => scalarOnE (I := I) p (Curvature.metricScalarAt (g z.1)) z.2))
    (J ×ˢ interior (extChartAt I p).target)
  exact continuousOn_gradient_norm_sq_chart_of_chartGram (g := g) (J := J) (α := p)
    hGram (scalarOnE_contDiffOn_of_chartGramFamilySmoothWithinOn g p (gram_smooth g hg p))

private theorem scalar_laplacian_chart_continuous (p : M) :
    ContinuousOn (fun z : ℝ × E =>
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (g z.1) p i j z.2 *
          (partialDeriv (E := E) i (partialDeriv (E := E) j (scalarOnE (I := I) p (Curvature.metricScalarAt (g z.1)))) z.2 -
            ∑ k : Fin (Module.finrank ℝ E), ChartBridge.Christoffel.chartChristoffel (g z.1) p i j k z.2 *
              partialDeriv (E := E) k (scalarOnE (I := I) p (Curvature.metricScalarAt (g z.1))) z.2))
      (J ×ˢ interior (extChartAt I p).target) := by
  have hGram : ∀ (i j : Fin (Module.finrank ℝ E)) {s₀ : ℝ} {y₀ : E},
      s₀ ∈ J → y₀ ∈ interior (extChartAt I p).target →
      ContDiffWithinAt ℝ ∞
        (fun z : ℝ × E => Coordinates.chartGramOnE (I := I) (g z.1) p i j z.2)
        (J ×ˢ interior (extChartAt I p).target) (s₀, y₀) := by
    intro i j s₀ y₀ hs hy
    have h := gram_smooth g hg p
    unfold chartGramFamilySmoothWithinOn at h
    exact h i j hs hy
  change ContinuousOn
    (chartLaplacianOfScalar (I := I) g p
      (fun z => scalarOnE (I := I) p (Curvature.metricScalarAt (g z.1)) z.2))
    (J ×ˢ interior (extChartAt I p).target)
  exact continuousOn_laplacian_chart_of_chartGram (g := g) (J := J) (α := p)
    hGram (scalarOnE_contDiffOn_of_chartGramFamilySmoothWithinOn g p (gram_smooth g hg p))

theorem scalar_gradient_norm_sq_continuousOn_of_joint_metric :
    ContinuousOn (fun p : ℝ × M => (g p.1).inner p.2
      (gradientFun (g p.1) (Curvature.metricScalarAt (g p.1)) p.2)
      (gradientFun (g p.1) (Curvature.metricScalarAt (g p.1)) p.2)) (J ×ˢ univ) := by
  classical
  refine continuousOn_of_locally_continuousOn ?_
  intro p hp
  let α := p.2
  let U : Set (ℝ × M) := univ ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hpU : p ∈ U := ⟨mem_univ _,self_mem_chartLeviCivitaGoodSet (I := I) α⟩
  refine ⟨U,isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) α),hpU,?_⟩
  let T : Set (ℝ × M) := J ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hψ : ContinuousOn (fun q : ℝ × M => (q.1,extChartAt I α q.2)) T :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) α).comp continuous_snd.continuousOn
        (fun q hq => chartLeviCivitaGoodSet_mem_extChartAt_source hq.2))
  have hmaps : MapsTo (fun q : ℝ × M => (q.1,extChartAt I α q.2)) T
      (J ×ˢ interior (extChartAt I α).target) := fun q hq =>
    ⟨hq.1,chartLeviCivitaGoodSet_extChartAt_mem_interior hq.2⟩
  have hlocal := (scalar_gradient_chart_continuous g hg α).comp hψ hmaps
  refine (hlocal.congr ?_).mono (fun q hq => ⟨hq.1.1,hq.2.2⟩)
  intro q hq
  simp only [Function.comp_apply]
  change (g q.1).inner q.2 (gradFun (g q.1) (Curvature.metricScalarAt (g q.1)) q.2)
    (gradFun (g q.1) (Curvature.metricScalarAt (g q.1)) q.2) = _
  rw [grad_norm_sq_chart (g q.1) α
    ((Curvature.metricScalar_smooth (g q.1)).mdifferentiable (by simp) q.2)
    (chartLeviCivitaGoodSet_mem_chartAt_source hq.2)]
  simp only [chartInvGramOnE_def]
  rw [(extChartAt I α).left_inv (chartLeviCivitaGoodSet_mem_extChartAt_source hq.2)]

theorem scalar_laplacian_continuousOn_of_joint_metric :
    ContinuousOn (fun p : ℝ × M =>
      laplacian (leviCivitaConnection (g p.1)) (g p.1) (Curvature.metricScalarAt (g p.1)) p.2)
      (J ×ˢ univ) := by
  classical
  refine continuousOn_of_locally_continuousOn ?_
  intro p hp
  let α := p.2
  let U : Set (ℝ × M) := univ ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hpU : p ∈ U := ⟨mem_univ _,self_mem_chartLeviCivitaGoodSet (I := I) α⟩
  refine ⟨U,isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) α),hpU,?_⟩
  let T : Set (ℝ × M) := J ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hψ : ContinuousOn (fun q : ℝ × M => (q.1,extChartAt I α q.2)) T :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) α).comp continuous_snd.continuousOn
        (fun q hq => chartLeviCivitaGoodSet_mem_extChartAt_source hq.2))
  have hmaps : MapsTo (fun q : ℝ × M => (q.1,extChartAt I α q.2)) T
      (J ×ˢ interior (extChartAt I α).target) := fun q hq =>
    ⟨hq.1,chartLeviCivitaGoodSet_extChartAt_mem_interior hq.2⟩
  have hlocal := (scalar_laplacian_chart_continuous g hg α).comp hψ hmaps
  refine (hlocal.congr ?_).mono (fun q hq => ⟨hq.1.1,hq.2.2⟩)
  intro q hq
  simp only [Function.comp_apply]
  rw [laplacian_eq_chart_hessian_trace (g q.1) α (Curvature.metricScalar_smooth (g q.1))
    (chartLeviCivitaGoodSet_mem_chartAt_source hq.2)]
  simp only [chartHessianTensor_def,chartIteratedPartialDeriv_def,chartInvGramOnE_def]
  rw [(extChartAt I α).left_inv (chartLeviCivitaGoodSet_mem_extChartAt_source hq.2)]

end DifferentialGeometry.Geometry.Metric.Family.ChartCurvature

end

noncomputable section

open Set Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Multilinear.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

section

variable (S : SolutionFamily (I := I) (M := M)) {J : Set ℝ}
    (hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (S.metric z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)))

include hmetric

omit [I.Boundaryless] [T2Space M] in
theorem chartGramFamilySmoothWithinOn_of_jointContMDiffOn (α : M) :
    Family.ChartCurvature.chartGramFamilySmoothWithinOn (I := I) S.metric α J :=
  Family.ChartCurvature.chartGramFamilySmoothWithinOn_of_contMDiffOn S.metric α
    (fun i j => Family.chartGramMatrix_joint_contMDiffOn S.metric J hmetric α i j)

theorem chartRicci_contDiffOn_of_jointContMDiffOn (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E =>
        let x := (extChartAt I α).symm p.2
        S.ricciAt p.1 x (vec2 (Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
          (Coordinates.Frame.chartBasisVecFiber (I := I) α j x)))
      (J ×ˢ interior (extChartAt I α).target) := by
  have hG := S.chartGramFamilySmoothWithinOn_of_jointContMDiffOn hmetric α
  have hc : ContDiffOn ℝ ∞
      (fun r : ℝ × E => chartRicciTensor (I := I) (S.metric r.1) α i j r.2)
      (J ×ˢ interior (extChartAt I α).target) := fun p hp =>
    Family.ChartCurvature.chartRicciTensor_contDiffWithinAt S.metric α hG i j hp.1 hp.2
  refine hc.congr ?_
  intro p hp
  let x := (extChartAt I α).symm p.2
  have hxsrc : x ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target (interior_subset hp.2)
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) α :=
    (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source (I := I) α x).2 hxsrc
  have hright : extChartAt I α x = p.2 := (extChartAt I α).right_inv (interior_subset hp.2)
  change metricRicciAt (I := I) (S.metric p.1) x
      (vec2 (Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (Coordinates.Frame.chartBasisVecFiber (I := I) α j x)) = _
  rw [metricRicciAt_apply_eq_ricciTensor,
    ricciTensor_chartBasisVec_alpha_eq (I := I) (S.metric p.1) α i j hxgood, hright]

theorem chartScalarDeriv_contDiffOn_of_jointContMDiffOn (α : M)
    (j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E =>
        let x := (extChartAt I α).symm p.2
        mvfderiv (I := I) (S.scalar p.1) x (Coordinates.Frame.chartBasisVecFiber (I := I) α j x))
      (J ×ˢ interior (extChartAt I α).target) := by
  have hG := S.chartGramFamilySmoothWithinOn_of_jointContMDiffOn hmetric α
  have hscal := Family.ChartCurvature.scalarOnE_contDiffOn_of_chartGramFamilySmoothWithinOn S.metric α hG
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      partialDeriv (E := E) j (scalarOnE (I := I) α (S.scalar p.1)) p.2)
      (J ×ˢ interior (extChartAt I α).target) := fun p hp =>
    Family.ChartCurvature.partialDeriv_joint_contDiffWithinAt
      (fun t y => scalarOnE (I := I) α (metricScalarAt (S.metric t)) y) j isOpen_interior
      hp.1 hp.2 (hscal p hp)
  refine hc.congr ?_
  intro p hp
  let x := (extChartAt I α).symm p.2
  have hxsrc : x ∈ (chartAt H α).source := by
    have hxext : x ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target (interior_subset hp.2)
    rwa [extChartAt_source_eq_chartAt_source (I := I)] at hxext
  have hright : extChartAt I α x = p.2 := (extChartAt I α).right_inv (interior_subset hp.2)
  rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv]
  change mfderiv I 𝓘(ℝ, ℝ) (S.scalar p.1) x (Coordinates.Frame.chartBasisVecFiber (I := I) α j x) =
    partialDeriv (E := E) j (scalarOnE (I := I) α (S.scalar p.1)) p.2
  rw [← hright]
  exact DifferentialGeometry.Geometry.Operator.mfderiv_chartBasisVecFiber_of_mdifferentiableAt
    (I := I) α ((metricScalar_smooth (I := I) (M := M) (S.metric p.1)).mdifferentiableAt
      (by simp)) hxsrc (by simpa only [hright] using hp.2) j


end

section

variable (S : SolutionFamily (I := I) (M := M)) (J : Set ℝ)
    (hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (S.metric z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)))

include hmetric

omit [I.Boundaryless] [T2Space M] in
private theorem chartGramFamilySmoothWithinOn_of_joint_metric (p : M) :
    Family.ChartCurvature.chartGramFamilySmoothWithinOn (I := I) S.metric p J := by
  apply Family.ChartCurvature.chartGramFamilySmoothWithinOn_of_contMDiffOn
  intro i j
  exact Family.chartGramMatrix_joint_contMDiffOn S.metric J hmetric p i j

omit [T2Space M] in
theorem chartGram_spatial_fderiv_continuousOn_of_joint_metric (p : M) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (fun y : E => Family.Gram.chartGramOp (I := I) (S.family D) p (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I p).target) := by
  apply Family.Gram.chartGramOp_spatial_fderiv_continuousOn (S.family D) p (fun _ hz => by exact interior_subset hz.2)
  intro i j
  have hg : ContDiffOn ℝ ∞ (fun z : ℝ × E =>
      Coordinates.chartGramOnE (I := I) (S.metric z.1) p i j z.2)
      (J ×ˢ interior (extChartAt I p).target) :=
    fun _ hz => S.chartGramFamilySmoothWithinOn_of_joint_metric J hmetric p i j hz.1 hz.2
  exact (hg.iteratedFDeriv_snd (G := fun t y => Coordinates.chartGramOnE (I := I) (S.metric t) p i j y)
    isOpen_interior 1 (m := 0) (by simp)).continuousOn

theorem scalarOnE_spatial_fderiv_continuousOn_of_joint_metric (p : M) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I p).target) := by
  have hg := Family.ChartCurvature.scalarOnE_contDiffOn_of_chartGramFamilySmoothWithinOn S.metric p
    (S.chartGramFamilySmoothWithinOn_of_joint_metric J hmetric p)
  exact (hg.fderiv_snd
    (G := fun t y => DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) p (S.scalar t) y)
    isOpen_interior (m := 0) (by simp)).continuousOn

end

end DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily

end
