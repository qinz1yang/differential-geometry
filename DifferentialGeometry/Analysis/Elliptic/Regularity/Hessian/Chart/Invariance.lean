module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.SmoothCase.PairingIdentification

@[expose] public section

section HessianTensorChartSmoothSource

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Chart




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]



open DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Lp
open DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Pairing
open DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Pairing
open DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.SmoothCase

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def chartHessianVOnEuclid
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) : ℝ :=
  chartHessianTensor (I := I) g α v.toFun k l
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartHessianVOnEuclid_def
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) :
    chartHessianVOnEuclid (I := I) (M := M) g α v k l y =
      chartHessianTensor (I := I) g α v.toFun k l
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := rfl

noncomputable def chartPushedChristoffelCorrection
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) : ℝ :=
  ∑ m : Fin (Module.finrank ℝ E),
    ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m ((toEuclidean (E := E)).symm y) *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (scalarOnE (I := I) α v.toFun)
        ((toEuclidean (E := E)).symm y)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartPushedChristoffelCorrection_def
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) :
    chartPushedChristoffelCorrection (I := I) (M := M) g α v k l y =
      ∑ m : Fin (Module.finrank ℝ E),
        ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m ((toEuclidean (E := E)).symm y) *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (scalarOnE (I := I) α v.toFun)
            ((toEuclidean (E := E)).symm y) := rfl

omit [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartHessianVOnEuclid_eq_plain_minus_chris_on_chart_target
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) {y : EuclN}
    (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    chartHessianVOnEuclid (I := I) (M := M) g α v k l y =
      chartIteratedPartialDeriv (I := I) α v.toFun k l ((toEuclidean (E := E)).symm y) -
        chartPushedChristoffelCorrection (I := I) (M := M) g α v k l y := by
  classical
  rw [chartHessianVOnEuclid_def, chartHessianTensor_def,
    chartPushedChristoffelCorrection_def]
  have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
    toEuclidean_symm_mem_target (I := I) hy
  have h_inv : extChartAt I α
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      (toEuclidean (E := E)).symm y :=
    (extChartAt I α).right_inv hy_target
  rw [h_inv]

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedChristoffelCorrection_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) :
    ContinuousOn (chartPushedChristoffelCorrection (I := I) (M := M) g α v k l)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold chartPushedChristoffelCorrection
  refine continuousOn_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun m _ => ?_)
  have h_toE_cont : Continuous (fun y : EuclN => (toEuclidean (E := E)).symm y) :=
    (toEuclidean (E := E)).symm.continuous
  have h_int_eq_target : interior (extChartAt I α).target = (extChartAt I α).target :=
    (isOpen_extChartAt_target (I := I) α).interior_eq
  have h_chris_cont : ContinuousOn (ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m)
      (extChartAt I α).target := by
    rw [← h_int_eq_target]
    exact (chartChristoffel_contDiffOn_interior (I := I) g α k l m).continuousOn
  have h_smooth_target : ContDiffOn ℝ ∞ (scalarOnE (I := I) α v.toFun)
      (extChartAt I α).target :=
    scalarOnE_contDiffOn (I := I) α v.smooth
  have h_pd_cont : ContinuousOn
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (scalarOnE (I := I) α v.toFun))
      (extChartAt I α).target := by
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    rw [← h_int_eq_target]
    have h_smooth_int : ContDiffOn ℝ ∞ (scalarOnE (I := I) α v.toFun)
        (interior (extChartAt I α).target) := h_smooth_target.mono interior_subset
    have h_fder : ContDiffOn ℝ ∞
        (fderiv ℝ (scalarOnE (I := I) α v.toFun))
        (interior (extChartAt I α).target) :=
      h_smooth_int.fderiv_of_isOpen isOpen_interior
        (by rw [ENat.coe_top_add_one])
    exact (h_fder.clm_apply contDiffOn_const).continuousOn
  have h_maps : MapsTo (fun y : EuclN => (toEuclidean (E := E)).symm y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) (extChartAt I α).target := fun y hy =>
    toEuclidean_symm_mem_target (I := I) hy
  have h_chris_comp : ContinuousOn
      (fun y : EuclN => ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m
        ((toEuclidean (E := E)).symm y))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    h_chris_cont.comp h_toE_cont.continuousOn h_maps
  have h_pd_comp : ContinuousOn
      (fun y : EuclN => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (scalarOnE (I := I) α v.toFun)
        ((toEuclidean (E := E)).symm y))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    h_pd_cont.comp h_toE_cont.continuousOn h_maps
  exact h_chris_comp.mul h_pd_comp

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartHessianVOnEuclid_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) :
    ContinuousOn (chartHessianVOnEuclid (I := I) (M := M) g α v k l)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hrewrite : ∀ y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
      chartHessianVOnEuclid (I := I) (M := M) g α v k l y =
        chartIteratedPartialDeriv (I := I) α v.toFun k l
          ((toEuclidean (E := E)).symm y) -
        chartPushedChristoffelCorrection (I := I) (M := M) g α v k l y :=
    fun y hy =>
      chartHessianVOnEuclid_eq_plain_minus_chris_on_chart_target
        (I := I) (M := M) g α v k l hy
  refine ContinuousOn.congr ?_ hrewrite
  refine ContinuousOn.sub ?_ ?_
  · have h_toE_cont : Continuous (fun y : EuclN => (toEuclidean (E := E)).symm y) :=
      (toEuclidean (E := E)).symm.continuous
    have h_smooth_target : ContDiffOn ℝ ∞ (scalarOnE (I := I) α v.toFun)
        (extChartAt I α).target :=
      scalarOnE_contDiffOn (I := I) α v.smooth
    have h_smooth_iter : ContDiffOn ℝ ∞
        (chartIteratedPartialDeriv (I := I) α v.toFun k l)
        (extChartAt I α).target := by
      unfold chartIteratedPartialDeriv DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
      have h_fder1 : ContDiffOn ℝ ∞
          (fderiv ℝ (scalarOnE (I := I) α v.toFun))
          (extChartAt I α).target :=
        h_smooth_target.fderiv_of_isOpen (isOpen_extChartAt_target (I := I) α)
          (by rw [ENat.coe_top_add_one])
      have h_pd_j : ContDiffOn ℝ ∞
          (fun z : E => fderiv ℝ (scalarOnE (I := I) α v.toFun) z
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l))
          (extChartAt I α).target :=
        h_fder1.clm_apply contDiffOn_const
      have h_fder2 : ContDiffOn ℝ ∞
          (fderiv ℝ (fun z : E => fderiv ℝ (scalarOnE (I := I) α v.toFun) z
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l)))
          (extChartAt I α).target :=
        h_pd_j.fderiv_of_isOpen (isOpen_extChartAt_target (I := I) α)
          (by rw [ENat.coe_top_add_one])
      exact h_fder2.clm_apply contDiffOn_const
    have h_maps : MapsTo (fun y : EuclN => (toEuclidean (E := E)).symm y)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) (extChartAt I α).target := fun y hy =>
      toEuclidean_symm_mem_target (I := I) hy
    exact h_smooth_iter.continuousOn.comp h_toE_cont.continuousOn h_maps
  · exact chartPushedChristoffelCorrection_continuousOn (I := I) (M := M) g α v k l

noncomputable def smoothTensorPairingChart
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          invGramOnEuclid (I := I) g α i k y *
            invGramOnEuclid (I := I) g α j l y *
            chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y *
            chartHessianVOnEuclid (I := I) (M := M) g α v k l y

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma smoothTensorPairingChart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) :
    smoothTensorPairingChart (I := I) (M := M) g α φ v y =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              invGramOnEuclid (I := I) g α i k y *
                invGramOnEuclid (I := I) g α j l y *
                chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y *
                chartHessianVOnEuclid (I := I) (M := M) g α v k l y := rfl

omit [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma invGramOnEuclid_continuousOn_chartTargetEuclid
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (invGramOnEuclid (I := I) g α i j)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold invGramOnEuclid
  have h_toE_cont : Continuous (fun y : EuclN => (toEuclidean (E := E)).symm y) :=
    (toEuclidean (E := E)).symm.continuous
  have h_invGram_smooth : ContDiffOn ℝ ∞ (chartInvGramOnE (I := I) g α i j)
      (extChartAt I α).target :=
    chartInvGramOnE_contDiffOn (I := I) g α i j
  have h_invGram_cont : ContinuousOn (chartInvGramOnE (I := I) g α i j)
      (extChartAt I α).target := h_invGram_smooth.continuousOn
  have h_maps : MapsTo (fun y : EuclN => (toEuclidean (E := E)).symm y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) (extChartAt I α).target := fun y hy =>
    toEuclidean_symm_mem_target (I := I) hy
  have hcomp : ContinuousOn (fun y : EuclN => chartInvGramOnE (I := I) g α i j
      ((toEuclidean (E := E)).symm y))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    h_invGram_cont.comp h_toE_cont.continuousOn h_maps
  refine hcomp.congr ?_
  intro y _hy
  rfl

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothTensorPairingChart_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    ContinuousOn (smoothTensorPairingChart (I := I) (M := M) g α φ v)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold smoothTensorPairingChart
  refine continuousOn_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun i _ => ?_)
  refine continuousOn_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun j _ => ?_)
  refine continuousOn_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun k _ => ?_)
  refine continuousOn_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun l _ => ?_)
  have h_G_ik : ContinuousOn (invGramOnEuclid (I := I) g α i k)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    invGramOnEuclid_continuousOn_chartTargetEuclid (I := I) (M := M) g α i k
  have h_G_jl : ContinuousOn (invGramOnEuclid (I := I) g α j l)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    invGramOnEuclid_continuousOn_chartTargetEuclid (I := I) (M := M) g α j l
  have h_Hphi : ContinuousOn (chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    chartHessianPhiOnEuclid_continuousOn (I := I) (M := M) g α φ i j
  have h_Hv : ContinuousOn (chartHessianVOnEuclid (I := I) (M := M) g α v k l)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    chartHessianVOnEuclid_continuousOn (I := I) (M := M) g α v k l
  exact (((h_G_ik.mul h_G_jl).mul h_Hphi).mul h_Hv)

noncomputable def cutoffHessianV
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) : ℝ :=
  chartCutoffα (I := I) (M := M) α y *
    chartHessianVOnEuclid (I := I) (M := M) g α v k l y

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma cutoffHessianV_def
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) :
    cutoffHessianV (I := I) (M := M) g α v k l y =
      chartCutoffα (I := I) (M := M) α y *
        chartHessianVOnEuclid (I := I) (M := M) g α v k l y := rfl

noncomputable def cutoffHessianPhiPub
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) (y : EuclN) : ℝ :=
  chartCutoffα (I := I) (M := M) α y *
    chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma cutoffHessianPhiPub_def
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) (y : EuclN) :
    cutoffHessianPhiPub (I := I) (M := M) g α φ i j y =
      chartCutoffα (I := I) (M := M) α y *
        chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffHessianV_continuous
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) :
    Continuous (cutoffHessianV (I := I) (M := M) g α v k l) := by
  classical
  set η := chartCutoffα (I := I) (M := M) α with hη_def
  set Ω := Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set Kη : Set EuclN := tsupport η with hKη_def
  have hη_cont : Continuous η :=
    (chartCutoffα_smooth (I := I) (M := M) α).continuous
  have hKη_compact : IsCompact Kη :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  have hKη_sub_Ω : Kη ⊆ Ω := chartCutoffα_tsupport (I := I) (M := M) α
  have hΩ_open : IsOpen Ω :=
    Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_zero_off : ∀ y : EuclN, y ∉ Kη →
      cutoffHessianV (I := I) (M := M) g α v k l y = 0 := by
    intro y hy
    have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
      image_eq_zero_of_notMem_tsupport hy
    unfold cutoffHessianV
    rw [hη_zero, zero_mul]
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hyKη : y ∈ Kη
  · have hyΩ : y ∈ Ω := hKη_sub_Ω hyKη
    have hH_cont_at : ContinuousAt (chartHessianVOnEuclid (I := I) (M := M) g α v k l) y :=
      (chartHessianVOnEuclid_continuousOn (I := I) (M := M) g α v k l).continuousAt
        (hΩ_open.mem_nhds hyΩ)
    have hη_cont_at : ContinuousAt η y := hη_cont.continuousAt
    exact hη_cont_at.mul hH_cont_at
  · have h_nbd : (Kη)ᶜ ∈ 𝓝 y :=
      (isClosed_tsupport η).isOpen_compl.mem_nhds hyKη
    have h_eventually_zero :
        cutoffHessianV (I := I) (M := M) g α v k l =ᶠ[𝓝 y]
          (fun _ => (0 : ℝ)) := by
      filter_upwards [h_nbd] with z hz
      exact h_zero_off z hz
    exact (continuousAt_const (y := (0 : ℝ))).congr h_eventually_zero.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffHessianPhiPub_continuous
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) :
    Continuous (cutoffHessianPhiPub (I := I) (M := M) g α φ i j) := by
  classical
  set η := chartCutoffα (I := I) (M := M) α with hη_def
  set Ω := Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set Kη : Set EuclN := tsupport η with hKη_def
  have hη_cont : Continuous η :=
    (chartCutoffα_smooth (I := I) (M := M) α).continuous
  have hKη_compact : IsCompact Kη :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  have hKη_sub_Ω : Kη ⊆ Ω := chartCutoffα_tsupport (I := I) (M := M) α
  have hΩ_open : IsOpen Ω :=
    Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_zero_off : ∀ y : EuclN, y ∉ Kη →
      cutoffHessianPhiPub (I := I) (M := M) g α φ i j y = 0 := by
    intro y hy
    have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
      image_eq_zero_of_notMem_tsupport hy
    unfold cutoffHessianPhiPub
    rw [hη_zero, zero_mul]
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hyKη : y ∈ Kη
  · have hyΩ : y ∈ Ω := hKη_sub_Ω hyKη
    have hH_cont_at : ContinuousAt (chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j) y :=
      (chartHessianPhiOnEuclid_continuousOn (I := I) (M := M) g α φ i j).continuousAt
        (hΩ_open.mem_nhds hyΩ)
    have hη_cont_at : ContinuousAt η y := hη_cont.continuousAt
    exact hη_cont_at.mul hH_cont_at
  · have h_nbd : (Kη)ᶜ ∈ 𝓝 y :=
      (isClosed_tsupport η).isOpen_compl.mem_nhds hyKη
    have h_eventually_zero :
        cutoffHessianPhiPub (I := I) (M := M) g α φ i j =ᶠ[𝓝 y]
          (fun _ => (0 : ℝ)) := by
      filter_upwards [h_nbd] with z hz
      exact h_zero_off z hz
    exact (continuousAt_const (y := (0 : ℝ))).congr h_eventually_zero.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffHessianV_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) :
    HasCompactSupport (cutoffHessianV (I := I) (M := M) g α v k l) := by
  classical
  have hKη_compact : IsCompact (tsupport (chartCutoffα (I := I) (M := M) α)) :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  refine HasCompactSupport.of_support_subset_isCompact hKη_compact ?_
  intro y hy
  simp only [Function.mem_support] at hy
  by_contra h_not_in
  apply hy
  have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
    image_eq_zero_of_notMem_tsupport h_not_in
  unfold cutoffHessianV
  rw [hη_zero, zero_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffHessianPhiPub_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) :
    HasCompactSupport (cutoffHessianPhiPub (I := I) (M := M) g α φ i j) := by
  classical
  have hKη_compact : IsCompact (tsupport (chartCutoffα (I := I) (M := M) α)) :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  refine HasCompactSupport.of_support_subset_isCompact hKη_compact ?_
  intro y hy
  simp only [Function.mem_support] at hy
  by_contra h_not_in
  apply hy
  have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
    image_eq_zero_of_notMem_tsupport h_not_in
  unfold cutoffHessianPhiPub
  rw [hη_zero, zero_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffHessianV_bounded
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : EuclN,
      |cutoffHessianV (I := I) (M := M) g α v k l y| ≤ C := by
  classical
  set η := chartCutoffα (I := I) (M := M) α with hη_def
  set Kη : Set EuclN := tsupport η with hKη_def
  have hKη_compact : IsCompact Kη :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  have h_cont : Continuous (cutoffHessianV (I := I) (M := M) g α v k l) :=
    cutoffHessianV_continuous (I := I) (M := M) g α v k l
  have h_zero_off : ∀ y : EuclN, y ∉ Kη →
      cutoffHessianV (I := I) (M := M) g α v k l y = 0 := by
    intro y hy
    have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
      image_eq_zero_of_notMem_tsupport hy
    unfold cutoffHessianV
    rw [hη_zero, zero_mul]
  by_cases hKη_ne : Kη.Nonempty
  · have h_norm_cont : ContinuousOn
        (fun y : EuclN => ‖cutoffHessianV (I := I) (M := M) g α v k l y‖) Kη :=
      h_cont.continuousOn.norm
    obtain ⟨y₀, _hy₀_K, hy₀_max⟩ :=
      hKη_compact.exists_isMaxOn hKη_ne h_norm_cont
    set C := ‖cutoffHessianV (I := I) (M := M) g α v k l y₀‖ with hC_def
    have hC_nn : 0 ≤ C := norm_nonneg _
    refine ⟨C, hC_nn, ?_⟩
    intro y
    by_cases hyK : y ∈ Kη
    · have h := hy₀_max hyK
      have h_eq : |cutoffHessianV (I := I) (M := M) g α v k l y| =
          ‖cutoffHessianV (I := I) (M := M) g α v k l y‖ := rfl
      rw [h_eq]; exact h
    · rw [h_zero_off y hyK, abs_zero]; exact hC_nn
  · refine ⟨0, le_refl 0, ?_⟩
    intro y
    have hy_notK : y ∉ Kη := fun hyK => hKη_ne ⟨y, hyK⟩
    rw [h_zero_off y hy_notK, abs_zero]

noncomputable def cutoffSmoothTensorPairingChart
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          cutoffInvGram (I := I) (M := M) g α i k y *
            cutoffInvGram (I := I) (M := M) g α j l y *
            cutoffHessianPhiPub (I := I) (M := M) g α φ i j y *
            cutoffHessianV (I := I) (M := M) g α v k l y

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma cutoffSmoothTensorPairingChart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) :
    cutoffSmoothTensorPairingChart (I := I) (M := M) g α φ v y =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              cutoffInvGram (I := I) (M := M) g α i k y *
                cutoffInvGram (I := I) (M := M) g α j l y *
                cutoffHessianPhiPub (I := I) (M := M) g α φ i j y *
                cutoffHessianV (I := I) (M := M) g α v k l y := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffSmoothTensorPairingChart_continuous
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    Continuous (cutoffSmoothTensorPairingChart (I := I) (M := M) g α φ v) := by
  classical
  unfold cutoffSmoothTensorPairingChart
  refine continuous_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun i _ => ?_)
  refine continuous_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun j _ => ?_)
  refine continuous_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun k _ => ?_)
  refine continuous_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun l _ => ?_)
  have h_G_ik : Continuous (cutoffInvGram (I := I) (M := M) g α i k) :=
    cutoffInvGram_continuous (I := I) (M := M) g α i k
  have h_G_jl : Continuous (cutoffInvGram (I := I) (M := M) g α j l) :=
    cutoffInvGram_continuous (I := I) (M := M) g α j l
  have h_Hphi : Continuous (cutoffHessianPhiPub (I := I) (M := M) g α φ i j) :=
    cutoffHessianPhiPub_continuous (I := I) (M := M) g α φ i j
  have h_Hv : Continuous (cutoffHessianV (I := I) (M := M) g α v k l) :=
    cutoffHessianV_continuous (I := I) (M := M) g α v k l
  exact (((h_G_ik.mul h_G_jl).mul h_Hphi).mul h_Hv)

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffSmoothTensorPairingChart_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    HasCompactSupport (cutoffSmoothTensorPairingChart (I := I) (M := M) g α φ v) := by
  classical
  have hKη_compact : IsCompact (tsupport (chartCutoffα (I := I) (M := M) α)) :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  refine HasCompactSupport.of_support_subset_isCompact hKη_compact ?_
  intro y hy
  simp only [Function.mem_support] at hy
  by_contra h_not_in
  apply hy
  have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
    image_eq_zero_of_notMem_tsupport h_not_in
  unfold cutoffSmoothTensorPairingChart
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  have h_Hv_zero : cutoffHessianV (I := I) (M := M) g α v k l y = 0 := by
    unfold cutoffHessianV
    rw [hη_zero, zero_mul]
  rw [h_Hv_zero, mul_zero]

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffSmoothTensorPairingChart_memLp_two
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    MemLp (cutoffSmoothTensorPairingChart (I := I) (M := M) g α φ v) 2
      ((volume : Measure EuclN).restrict (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_cont : Continuous (cutoffSmoothTensorPairingChart (I := I) (M := M) g α φ v) :=
    cutoffSmoothTensorPairingChart_continuous (I := I) (M := M) g α φ v
  have h_support : HasCompactSupport (cutoffSmoothTensorPairingChart (I := I) (M := M) g α φ v) :=
    cutoffSmoothTensorPairingChart_hasCompactSupport (I := I) (M := M) g α φ v
  exact h_cont.memLp_of_hasCompactSupport h_support

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffHessianV_eq_chartHessianVOnEuclid_on_kernel
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α) :
    cutoffHessianV (I := I) (M := M) g α v k l y =
      chartHessianVOnEuclid (I := I) (M := M) g α v k l y := by
  classical
  have hη_one : chartCutoffα (I := I) (M := M) α y = 1 :=
    chartCutoffα_eq_one_on_K (I := I) (M := M) α y hy
  unfold cutoffHessianV
  rw [hη_one, one_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffHessianPhiPub_eq_chartHessianPhiOnEuclid_on_kernel
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α) :
    cutoffHessianPhiPub (I := I) (M := M) g α φ i j y =
      chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y := by
  classical
  have hη_one : chartCutoffα (I := I) (M := M) α y = 1 :=
    chartCutoffα_eq_one_on_K (I := I) (M := M) α y hy
  unfold cutoffHessianPhiPub
  rw [hη_one, one_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffSmoothTensorPairingChart_eq_on_kernel
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    {y : EuclN} (hy : y ∈ Sobolev.Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α) :
    cutoffSmoothTensorPairingChart (I := I) (M := M) g α φ v y =
      smoothTensorPairingChart (I := I) (M := M) g α φ v y := by
  classical
  have hη_one : chartCutoffα (I := I) (M := M) α y = 1 :=
    chartCutoffα_eq_one_on_K (I := I) (M := M) α y hy
  rw [cutoffSmoothTensorPairingChart_def, smoothTensorPairingChart_def]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  unfold cutoffInvGram cutoffHessianPhiPub cutoffHessianV
  rw [hη_one]
  ring

noncomputable def smoothPairingChristoffelDiff
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) : ℝ :=
  smoothEuclidHessianPairingChart (I := I) (M := M) g α φ v y -
    smoothTensorPairingChart (I := I) (M := M) g α φ v y

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma smoothPairingChristoffelDiff_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) :
    smoothPairingChristoffelDiff (I := I) (M := M) g α φ v y =
      smoothEuclidHessianPairingChart (I := I) (M := M) g α φ v y -
        smoothTensorPairingChart (I := I) (M := M) g α φ v y := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem smoothEuclidHessianPairingChart_eq_tensor_plus_diff
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) :
    smoothEuclidHessianPairingChart (I := I) (M := M) g α φ v y =
      smoothTensorPairingChart (I := I) (M := M) g α φ v y +
        smoothPairingChristoffelDiff (I := I) (M := M) g α φ v y := by
  rw [smoothPairingChristoffelDiff_def]
  ring




end DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Chart

end
end HessianTensorChartSmoothSource

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Chart




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]



open DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Lp
open DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Pairing
open DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Pairing
open DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.SmoothCase

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def hessPairingByChartα
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (x : M) : ℝ :=
  smoothTensorPairingChart (I := I) (M := M) g α φ v
    ((toEuclidean (E := E)) (extChartAt I α x))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma hessPairingByChartα_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (x : M) :
    hessPairingByChartα (I := I) (M := M) g α φ v x =
      smoothTensorPairingChart (I := I) (M := M) g α φ v
        ((toEuclidean (E := E)) (extChartAt I α x)) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem smoothTensorPairingChart_eq_hessPairingByChartα_pullback
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    {y : EuclN} (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    smoothTensorPairingChart (I := I) (M := M) g α φ v y =
      hessPairingByChartα (I := I) (M := M) g α φ v
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  unfold hessPairingByChartα
  have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
    toEuclidean_symm_mem_target (I := I) hy
  have h_chart_inv : extChartAt I α
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      (toEuclidean (E := E)).symm y :=
    (extChartAt I α).right_inv hy_target
  have h_toE_inv : (toEuclidean (E := E)) ((toEuclidean (E := E)).symm y) = y :=
    (toEuclidean (E := E)).apply_symm_apply y
  rw [h_chart_inv, h_toE_inv]

noncomputable def chartHessFrobeniusSqOnChartAlpha
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g α x i k *
            chartInvGramMatrix (I := I) g α x j l *
            chartHessianTensor (I := I) g α f i j x *
            chartHessianTensor (I := I) g α f k l x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartHessFrobeniusSqOnChartAlpha_def
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) :
    chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α f x =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g α x i k *
                chartInvGramMatrix (I := I) g α x j l *
                chartHessianTensor (I := I) g α f i j x *
                chartHessianTensor (I := I) g α f k l x := rfl

noncomputable def chartHessFrobeniusPairOnChartAlpha
    (g : SmoothRiemannianMetric I M) (α : M) (f f' : M → ℝ) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g α x i k *
            chartInvGramMatrix (I := I) g α x j l *
            chartHessianTensor (I := I) g α f i j x *
            chartHessianTensor (I := I) g α f' k l x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartHessFrobeniusPairOnChartAlpha_def
    (g : SmoothRiemannianMetric I M) (α : M) (f f' : M → ℝ) (x : M) :
    chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α f f' x =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g α x i k *
                chartInvGramMatrix (I := I) g α x j l *
                chartHessianTensor (I := I) g α f i j x *
                chartHessianTensor (I := I) g α f' k l x := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartHessFrobeniusPairOnChartAlpha_self
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) :
    chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α f f x =
      chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α f x := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma scalarOnE_add_pointwise (α : M) (f f' : M → ℝ) :
    scalarOnE (I := I) α (fun y : M => f y + f' y) =
      (fun y : E => scalarOnE (I := I) α f y + scalarOnE (I := I) α f' y) := by
  funext y
  unfold scalarOnE
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma scalarOnE_neg_pointwise (α : M) (f : M → ℝ) :
    scalarOnE (I := I) α (fun y : M => -f y) =
      (fun y : E => -scalarOnE (I := I) α f y) := by
  funext y
  unfold scalarOnE
  rfl

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartHessianTensor_add_of_smooth
    (g : SmoothRiemannianMetric I M) (α : M) {f f' : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf' : ContMDiff I 𝓘(ℝ) ∞ f')
    (i j : Fin (Module.finrank ℝ E)) {x : M} (hx : x ∈ (chartAt H α).source) :
    chartHessianTensor (I := I) g α (fun y : M => f y + f' y) i j x =
      chartHessianTensor (I := I) g α f i j x +
        chartHessianTensor (I := I) g α f' i j x := by
  classical
  have hf_smooth_target : ContDiffOn ℝ ∞ (scalarOnE (I := I) α f)
      (extChartAt I α).target :=
    scalarOnE_contDiffOn (I := I) α hf
  have hf'_smooth_target : ContDiffOn ℝ ∞ (scalarOnE (I := I) α f')
      (extChartAt I α).target :=
    scalarOnE_contDiffOn (I := I) α hf'
  have hx_source_ext : x ∈ (extChartAt I α).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hx_target : extChartAt I α x ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hx_source_ext
  have hx_int : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E) :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α hx_target
  have hopen_int : IsOpen (interior ((extChartAt I α).target : Set E)) := isOpen_interior
  have hf_int_diff : ∀ y ∈ interior ((extChartAt I α).target : Set E),
      DifferentiableAt ℝ (scalarOnE (I := I) α f) y := by
    intro y hy
    have hf_int : ContDiffOn ℝ ∞ (scalarOnE (I := I) α f)
        (interior ((extChartAt I α).target : Set E)) :=
      hf_smooth_target.mono interior_subset
    have hf_at : ContDiffAt ℝ ∞ (scalarOnE (I := I) α f) y :=
      hf_int.contDiffAt (hopen_int.mem_nhds hy)
    exact hf_at.differentiableAt (by simp)
  have hf'_int_diff : ∀ y ∈ interior ((extChartAt I α).target : Set E),
      DifferentiableAt ℝ (scalarOnE (I := I) α f') y := by
    intro y hy
    have hf'_int : ContDiffOn ℝ ∞ (scalarOnE (I := I) α f')
        (interior ((extChartAt I α).target : Set E)) :=
      hf'_smooth_target.mono interior_subset
    have hf'_at : ContDiffAt ℝ ∞ (scalarOnE (I := I) α f') y :=
      hf'_int.contDiffAt (hopen_int.mem_nhds hy)
    exact hf'_at.differentiableAt (by simp)
  set u : E → ℝ := scalarOnE (I := I) α f with hu_def
  set u' : E → ℝ := scalarOnE (I := I) α f' with hu'_def
  set z : E := extChartAt I α x with hz_def
  rw [chartHessianTensor_def, chartHessianTensor_def, chartHessianTensor_def]
  have h_iter_add : chartIteratedPartialDeriv (I := I) α
      (fun y : M => f y + f' y) i j z =
      chartIteratedPartialDeriv (I := I) α f i j z +
        chartIteratedPartialDeriv (I := I) α f' i j z := by
    unfold chartIteratedPartialDeriv DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    rw [scalarOnE_add_pointwise (I := I) α f f']
    have h_inner_pointwise : ∀ y ∈ interior ((extChartAt I α).target : Set E),
        fderiv ℝ (fun w : E => u w + u' w) y =
          fderiv ℝ u y + fderiv ℝ u' y := by
      intro y hy
      exact fderiv_fun_add (hf_int_diff y hy) (hf'_int_diff y hy)
    have h_eq_eventually : (fun y : E => fderiv ℝ (fun w : E => u w + u' w) y
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) =ᶠ[𝓝 z]
        (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) +
          fderiv ℝ u' y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) := by
      have h_nbd : interior ((extChartAt I α).target : Set E) ∈ 𝓝 z :=
        hopen_int.mem_nhds hx_int
      filter_upwards [h_nbd] with y hy
      rw [h_inner_pointwise y hy]
      rfl
    have h_LHS_fderiv : fderiv ℝ (fun y : E => fderiv ℝ
        (fun w : E => u w + u' w) y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) z =
        fderiv ℝ (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) +
          fderiv ℝ u' y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) z :=
      Filter.EventuallyEq.fderiv_eq h_eq_eventually
    rw [h_LHS_fderiv]
    have h_a_diff_at_z : DifferentiableAt ℝ
        (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) z := by
      have hf_fder_int : ContDiffOn ℝ ∞ (fderiv ℝ u)
          (interior ((extChartAt I α).target : Set E)) := by
        have hf_int : ContDiffOn ℝ ∞ u
            (interior ((extChartAt I α).target : Set E)) :=
          hf_smooth_target.mono interior_subset
        exact hf_int.fderiv_of_isOpen hopen_int (by rw [ENat.coe_top_add_one])
      have hf_pd : ContDiffOn ℝ ∞
          (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))
          (interior ((extChartAt I α).target : Set E)) :=
        hf_fder_int.clm_apply contDiffOn_const
      have hf_pd_at : ContDiffAt ℝ ∞
          (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) z :=
        hf_pd.contDiffAt (hopen_int.mem_nhds hx_int)
      exact hf_pd_at.differentiableAt (by simp)
    have h_b_diff_at_z : DifferentiableAt ℝ
        (fun y : E => fderiv ℝ u' y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) z := by
      have hf'_fder_int : ContDiffOn ℝ ∞ (fderiv ℝ u')
          (interior ((extChartAt I α).target : Set E)) := by
        have hf'_int : ContDiffOn ℝ ∞ u'
            (interior ((extChartAt I α).target : Set E)) :=
          hf'_smooth_target.mono interior_subset
        exact hf'_int.fderiv_of_isOpen hopen_int (by rw [ENat.coe_top_add_one])
      have hf'_pd : ContDiffOn ℝ ∞
          (fun y : E => fderiv ℝ u' y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))
          (interior ((extChartAt I α).target : Set E)) :=
        hf'_fder_int.clm_apply contDiffOn_const
      have hf'_pd_at : ContDiffAt ℝ ∞
          (fun y : E => fderiv ℝ u' y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) z :=
        hf'_pd.contDiffAt (hopen_int.mem_nhds hx_int)
      exact hf'_pd_at.differentiableAt (by simp)
    have h_outer_add : fderiv ℝ
        (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) +
          fderiv ℝ u' y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) z =
        fderiv ℝ (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) z +
          fderiv ℝ (fun y : E => fderiv ℝ u' y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) z := by
      exact fderiv_fun_add h_a_diff_at_z h_b_diff_at_z
    rw [h_outer_add]
    rfl
  have h_chris_add : ∀ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
          (scalarOnE (I := I) α (fun y : M => f y + f' y)) z =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α f) z +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α f') z := by
    intro k
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    rw [scalarOnE_add_pointwise (I := I) α f f']
    have hu_diff : DifferentiableAt ℝ u z := hf_int_diff z hx_int
    have hu'_diff : DifferentiableAt ℝ u' z := hf'_int_diff z hx_int
    have h_fderiv_add : fderiv ℝ (fun y : E => u y + u' y) z =
        fderiv ℝ u z + fderiv ℝ u' z := by
      change fderiv ℝ (u + u') z = fderiv ℝ u z + fderiv ℝ u' z
      exact fderiv_fun_add hu_diff hu'_diff
    rw [h_fderiv_add]
    rfl
  have h_chris_sum :
      ∑ k : Fin (Module.finrank ℝ E),
        ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k z *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
            (scalarOnE (I := I) α (fun y : M => f y + f' y)) z =
      ∑ k : Fin (Module.finrank ℝ E),
        ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k z *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α f) z +
      ∑ k : Fin (Module.finrank ℝ E),
        ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k z *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α f') z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [h_chris_add k]
    ring
  rw [h_iter_add, h_chris_sum]
  ring

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartHessianTensor_neg_of_smooth
    (g : SmoothRiemannianMetric I M) (α : M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (i j : Fin (Module.finrank ℝ E)) {x : M} (hx : x ∈ (chartAt H α).source) :
    chartHessianTensor (I := I) g α (fun y : M => -f y) i j x =
      -chartHessianTensor (I := I) g α f i j x := by
  classical
  have hf_smooth_target : ContDiffOn ℝ ∞ (scalarOnE (I := I) α f)
      (extChartAt I α).target :=
    scalarOnE_contDiffOn (I := I) α hf
  have hx_source_ext : x ∈ (extChartAt I α).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hx_target : extChartAt I α x ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hx_source_ext
  have hx_int : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E) :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α hx_target
  have hopen_int : IsOpen (interior ((extChartAt I α).target : Set E)) := isOpen_interior
  set u : E → ℝ := scalarOnE (I := I) α f with hu_def
  set z : E := extChartAt I α x with hz_def
  rw [chartHessianTensor_def, chartHessianTensor_def]
  have h_iter_neg : chartIteratedPartialDeriv (I := I) α
      (fun y : M => -f y) i j z = -chartIteratedPartialDeriv (I := I) α f i j z := by
    unfold chartIteratedPartialDeriv DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    rw [scalarOnE_neg_pointwise (I := I) α f]
    have h_fderiv_neg_fn : (fun y : E => fderiv ℝ (fun w : E => -u w) y
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) =
        fun y : E => -fderiv ℝ u y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j) := by
      funext y
      have h1 : fderiv ℝ (fun w : E => -u w) y = -fderiv ℝ u y := by
        change fderiv ℝ (-u) y = -fderiv ℝ u y
        rw [fderiv_neg]
      rw [h1]
      rfl
    rw [h_fderiv_neg_fn]
    have h_outer_neg : fderiv ℝ (fun y : E => -(fderiv ℝ u y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))) z =
        -fderiv ℝ (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) z := by
      change fderiv ℝ (-(fun y : E => fderiv ℝ u y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))) z = _
      rw [fderiv_neg]
    rw [h_outer_neg]
    rfl
  have h_chris_neg : ∀ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α (fun y : M => -f y)) z =
        -DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α f) z := by
    intro k
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    rw [scalarOnE_neg_pointwise (I := I) α f]
    have h_fderiv_neg : fderiv ℝ (fun y : E => -u y) z = -fderiv ℝ u z := by
      change fderiv ℝ (-u) z = -fderiv ℝ u z
      rw [fderiv_neg]
    rw [h_fderiv_neg]
    rfl
  have h_chris_sum :
      ∑ k : Fin (Module.finrank ℝ E),
        ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k z *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α (fun y : M => -f y)) z =
      -∑ k : Fin (Module.finrank ℝ E),
        ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k z *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α f) z := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [h_chris_neg k]
    ring
  rw [h_iter_neg, h_chris_sum]
  ring

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartHessianTensor_sub_of_smooth
    (g : SmoothRiemannianMetric I M) (α : M) {f f' : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf' : ContMDiff I 𝓘(ℝ) ∞ f')
    (i j : Fin (Module.finrank ℝ E)) {x : M} (hx : x ∈ (chartAt H α).source) :
    chartHessianTensor (I := I) g α (fun y : M => f y - f' y) i j x =
      chartHessianTensor (I := I) g α f i j x -
        chartHessianTensor (I := I) g α f' i j x := by
  classical
  have heq : (fun y : M => f y - f' y) = (fun y : M => f y + (-f' y)) := by
    funext y; ring
  have hf'_neg : ContMDiff I 𝓘(ℝ) ∞ (fun y : M => -f' y) := hf'.neg
  rw [heq]
  rw [chartHessianTensor_add_of_smooth (I := I) g α hf hf'_neg i j hx]
  rw [chartHessianTensor_neg_of_smooth (I := I) g α hf' i j hx]
  ring

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartHessFrobeniusPairOnChartAlpha_eq_polarization_of_smooth
    (g : SmoothRiemannianMetric I M) (α : M) {f f' : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf' : ContMDiff I 𝓘(ℝ) ∞ f')
    {x : M} (hx : x ∈ (chartAt H α).source)
    (h_swap_aux :
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α x i k *
          chartInvGramMatrix (I := I) g α x j l *
          chartHessianTensor (I := I) g α f' i j x *
          chartHessianTensor (I := I) g α f k l x) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α x i k *
          chartInvGramMatrix (I := I) g α x j l *
          chartHessianTensor (I := I) g α f i j x *
          chartHessianTensor (I := I) g α f' k l x)) :
    4 * chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α f f' x =
      chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α (fun y : M => f y + f' y) x -
        chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α (fun y : M => f y - f' y) x := by
  classical
  set G : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i k => chartInvGramMatrix (I := I) g α x i k with hG_def
  set Hf : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => chartHessianTensor (I := I) g α f i j x with hHf_def
  set Hf' : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => chartHessianTensor (I := I) g α f' i j x with hHf'_def
  have h_Hadd : ∀ (i j : Fin (Module.finrank ℝ E)),
      chartHessianTensor (I := I) g α (fun y : M => f y + f' y) i j x = Hf i j + Hf' i j := by
    intro i j
    rw [chartHessianTensor_add_of_smooth (I := I) g α hf hf' i j hx]
  have h_Hsub : ∀ (i j : Fin (Module.finrank ℝ E)),
      chartHessianTensor (I := I) g α (fun y : M => f y - f' y) i j x = Hf i j - Hf' i j := by
    intro i j
    rw [chartHessianTensor_sub_of_smooth (I := I) g α hf hf' i j hx]
  have h_Gsymm : ∀ i k : Fin (Module.finrank ℝ E), G i k = G k i := by
    intro i k
    change chartInvGramMatrix (I := I) g α x i k = chartInvGramMatrix (I := I) g α x k i
    have hHerm : (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α x).IsHermitian :=
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_isHermitian (I := I) g α x
    have hHermInv : (chartInvGramMatrix (I := I) g α x).IsHermitian := by
      unfold chartInvGramMatrix
      exact hHerm.inv
    have h_apply := hHermInv.apply i k
    rw [star_trivial] at h_apply
    exact h_apply.symm
  rw [chartHessFrobeniusPairOnChartAlpha_def, chartHessFrobeniusSqOnChartAlpha_def,
    chartHessFrobeniusSqOnChartAlpha_def]
  simp only [← hG_def]
  have h_rhs_eq :
      (∑ i, ∑ j, ∑ k, ∑ l,
        G i k * G j l * chartHessianTensor (I := I) g α (fun y : M => f y + f' y) i j x *
          chartHessianTensor (I := I) g α (fun y : M => f y + f' y) k l x) -
      (∑ i, ∑ j, ∑ k, ∑ l,
        G i k * G j l * chartHessianTensor (I := I) g α (fun y : M => f y - f' y) i j x *
          chartHessianTensor (I := I) g α (fun y : M => f y - f' y) k l x) =
      (∑ i, ∑ j, ∑ k, ∑ l,
        G i k * G j l * (Hf i j + Hf' i j) * (Hf k l + Hf' k l)) -
      (∑ i, ∑ j, ∑ k, ∑ l,
        G i k * G j l * (Hf i j - Hf' i j) * (Hf k l - Hf' k l)) := by
    refine congrArg₂ (fun a b : ℝ => a - b) ?_ ?_
    · refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      refine Finset.sum_congr rfl ?_
      intro k _
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [h_Hadd i j, h_Hadd k l]
    · refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      refine Finset.sum_congr rfl ?_
      intro k _
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [h_Hsub i j, h_Hsub k l]
  rw [h_rhs_eq]
  have h_per_term_eq : ∀ (i j k l : Fin (Module.finrank ℝ E)),
      G i k * G j l * (Hf i j + Hf' i j) * (Hf k l + Hf' k l) -
        G i k * G j l * (Hf i j - Hf' i j) * (Hf k l - Hf' k l) =
      2 * (G i k * G j l * Hf i j * Hf' k l) +
        2 * (G i k * G j l * Hf' i j * Hf k l) := by
    intro i j k l
    ring
  have h_combine :
      (∑ i, ∑ j, ∑ k, ∑ l,
        G i k * G j l * (Hf i j + Hf' i j) * (Hf k l + Hf' k l)) -
      (∑ i, ∑ j, ∑ k, ∑ l,
        G i k * G j l * (Hf i j - Hf' i j) * (Hf k l - Hf' k l)) =
      ∑ i, ∑ j, ∑ k, ∑ l,
        (G i k * G j l * (Hf i j + Hf' i j) * (Hf k l + Hf' k l) -
          G i k * G j l * (Hf i j - Hf' i j) * (Hf k l - Hf' k l)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [← Finset.sum_sub_distrib]
  rw [h_combine]
  have h_per_apply :
      ∑ i, ∑ j, ∑ k, ∑ l,
        (G i k * G j l * (Hf i j + Hf' i j) * (Hf k l + Hf' k l) -
          G i k * G j l * (Hf i j - Hf' i j) * (Hf k l - Hf' k l)) =
      ∑ i, ∑ j, ∑ k, ∑ l,
        (2 * (G i k * G j l * Hf i j * Hf' k l) +
          2 * (G i k * G j l * Hf' i j * Hf k l)) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro l _
    exact h_per_term_eq i j k l
  rw [h_per_apply]
  have h_split :
      ∑ i, ∑ j, ∑ k, ∑ l,
        (2 * (G i k * G j l * Hf i j * Hf' k l) +
          2 * (G i k * G j l * Hf' i j * Hf k l)) =
      (∑ i, ∑ j, ∑ k, ∑ l, 2 * (G i k * G j l * Hf i j * Hf' k l)) +
      (∑ i, ∑ j, ∑ k, ∑ l, 2 * (G i k * G j l * Hf' i j * Hf k l)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [← Finset.sum_add_distrib]
  rw [h_split]
  have h_swap :
      ∑ i, ∑ j, ∑ k, ∑ l, 2 * (G i k * G j l * Hf' i j * Hf k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, 2 * (G i k * G j l * Hf i j * Hf' k l) := h_swap_aux
  rw [h_swap]
  have h_double :
      (∑ i, ∑ j, ∑ k, ∑ l, 2 * (G i k * G j l * Hf i j * Hf' k l)) =
      2 * (∑ i, ∑ j, ∑ k, ∑ l, (G i k * G j l * Hf i j * Hf' k l)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.mul_sum]
  rw [h_double]
  ring

def chartAlphaMatrixIdentity
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) : Prop :=
  ∀ i j : Fin (Module.finrank ℝ E),
    abstractHessian (I := I) g f x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) =
      chartHessianTensor (I := I) g α f i j x

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma chartAlphaMatrixIdentity_def
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) :
    chartAlphaMatrixIdentity (I := I) (M := M) g α f x ↔
      ∀ i j : Fin (Module.finrank ℝ E),
        abstractHessian (I := I) g f x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) =
          chartHessianTensor (I := I) g α f i j x := Iff.rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartBasisVecFiber_baseSet
    (α : M) (i : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    (trivializationAt E (TangentSpace I) α
        ⟨x, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x⟩).2 =
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i :=
  DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_chartBasisVec_snd (I := I) α i hx

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem chartHessFrobeniusSqOnChartAlpha_eq_abstractHessian
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M)
    (hM : chartAlphaMatrixIdentity (I := I) (M := M) g α f x) :
    chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α f x =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g α x i k *
                chartInvGramMatrix (I := I) g α x j l *
                abstractHessian (I := I) g f x
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) *
                abstractHessian (I := I) g f x
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l x) := by
  classical
  rw [chartHessFrobeniusSqOnChartAlpha_def]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [hM i j, hM k l]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem chartHessFrobeniusPairOnChartAlpha_eq_abstractHessian
    (g : SmoothRiemannianMetric I M) (α : M) (f f' : M → ℝ) (x : M)
    (hMf : chartAlphaMatrixIdentity (I := I) (M := M) g α f x)
    (hMf' : chartAlphaMatrixIdentity (I := I) (M := M) g α f' x) :
    chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α f f' x =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g α x i k *
                chartInvGramMatrix (I := I) g α x j l *
                abstractHessian (I := I) g f x
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) *
                abstractHessian (I := I) g f' x
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l x) := by
  classical
  rw [chartHessFrobeniusPairOnChartAlpha_def]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [hMf i j, hMf' k l]

def chartFrobeniusInvariance
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) : Prop :=
  chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α f x =
    chartHessFrobeniusSq (I := I) g f x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartFrobeniusInvariance_def
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) :
    chartFrobeniusInvariance (I := I) (M := M) g α f x ↔
      chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α f x =
        chartHessFrobeniusSq (I := I) g f x := Iff.rfl

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartHessFrobeniusPairOnChartAlpha_eq_hessPairingChart_of_invariance
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    {x : M} (hx : x ∈ (chartAt H α).source)
    (h_inv_add : chartFrobeniusInvariance (I := I) (M := M) g α
      (fun y : M => (φ : M → ℝ) y + v.toFun y) x)
    (h_inv_sub : chartFrobeniusInvariance (I := I) (M := M) g α
      (fun y : M => (φ : M → ℝ) y - v.toFun y) x)
    (h_swap_aux :
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α x i k *
          chartInvGramMatrix (I := I) g α x j l *
          chartHessianTensor (I := I) g α v.toFun i j x *
          chartHessianTensor (I := I) g α (φ : M → ℝ) k l x) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α x i k *
          chartInvGramMatrix (I := I) g α x j l *
          chartHessianTensor (I := I) g α (φ : M → ℝ) i j x *
          chartHessianTensor (I := I) g α v.toFun k l x)) :
    chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α
        (φ : M → ℝ) v.toFun x =
      hessPairingChart (I := I) g φ
        (smoothScalarToContMDiffMap (I := I) (g := g) v) x := by
  classical
  have h_pol_left : 4 * chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α
      (φ : M → ℝ) v.toFun x =
      chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α
          (fun y : M => (φ : M → ℝ) y + v.toFun y) x -
        chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α
          (fun y : M => (φ : M → ℝ) y - v.toFun y) x :=
    chartHessFrobeniusPairOnChartAlpha_eq_polarization_of_smooth (I := I) (M := M) g α
      φ.contMDiff v.smooth hx h_swap_aux
  rw [chartFrobeniusInvariance_def] at h_inv_add h_inv_sub
  have h_subst : chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α
      (fun y : M => (φ : M → ℝ) y + v.toFun y) x -
        chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α
          (fun y : M => (φ : M → ℝ) y - v.toFun y) x =
      chartHessFrobeniusSq (I := I) g
          (fun y : M => (φ : M → ℝ) y + v.toFun y) x -
        chartHessFrobeniusSq (I := I) g
          (fun y : M => (φ : M → ℝ) y - v.toFun y) x := by
    rw [h_inv_add, h_inv_sub]
  have h_v_bundle_eq : ∀ y : M,
      (smoothScalarToContMDiffMap (I := I) (g := g) v : M → ℝ) y = v.toFun y := by
    intro y
    rfl
  have h_pol_right : 4 * hessPairingChart (I := I) g φ
      (smoothScalarToContMDiffMap (I := I) (g := g) v) x =
      chartHessFrobeniusSq (I := I) g
          (fun y : M => (φ : M → ℝ) y + v.toFun y) x -
        chartHessFrobeniusSq (I := I) g
          (fun y : M => (φ : M → ℝ) y - v.toFun y) x := by
    rw [hessPairingChart_def]
    have h_add_eq : (fun x : M => (φ : M → ℝ) x +
          (smoothScalarToContMDiffMap (I := I) (g := g) v : M → ℝ) x) =
        (fun y : M => (φ : M → ℝ) y + v.toFun y) := by
      funext y
      rw [h_v_bundle_eq y]
    have h_sub_eq : (fun x : M => (φ : M → ℝ) x -
          (smoothScalarToContMDiffMap (I := I) (g := g) v : M → ℝ) x) =
        (fun y : M => (φ : M → ℝ) y - v.toFun y) := by
      funext y
      rw [h_v_bundle_eq y]
    have h_phi_eq : ∀ x : M, (φ : C^∞⟮I, M; ℝ⟯) x = (φ : M → ℝ) x := by
      intro x; rfl
    rw [show (fun x : M => (φ : C^∞⟮I, M; ℝ⟯) x +
          (smoothScalarToContMDiffMap (I := I) (g := g) v : C^∞⟮I, M; ℝ⟯) x) =
        (fun y : M => (φ : M → ℝ) y + v.toFun y) from by
      funext y
      rw [h_v_bundle_eq y]]
    rw [show (fun x : M => (φ : C^∞⟮I, M; ℝ⟯) x -
          (smoothScalarToContMDiffMap (I := I) (g := g) v : C^∞⟮I, M; ℝ⟯) x) =
        (fun y : M => (φ : M → ℝ) y - v.toFun y) from by
      funext y
      rw [h_v_bundle_eq y]]
    ring
  have h_4eq : 4 * chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α
      (φ : M → ℝ) v.toFun x =
      4 * hessPairingChart (I := I) g φ
        (smoothScalarToContMDiffMap (I := I) (g := g) v) x := by
    rw [h_pol_left, h_subst, ← h_pol_right]
  have h4ne : (4 : ℝ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ h4ne h_4eq

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothTensorPairingChart_eq_hessPairingChart_of_invariance
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    {y : EuclN} (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (h_inv_add : chartFrobeniusInvariance (I := I) (M := M) g α
      (fun z : M => (φ : M → ℝ) z + v.toFun z)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
    (h_inv_sub : chartFrobeniusInvariance (I := I) (M := M) g α
      (fun z : M => (φ : M → ℝ) z - v.toFun z)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
    (h_swap_aux :
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) i k *
          chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) j l *
          chartHessianTensor (I := I) g α v.toFun i j
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          chartHessianTensor (I := I) g α (φ : M → ℝ) k l
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) i k *
          chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) j l *
          chartHessianTensor (I := I) g α (φ : M → ℝ) i j
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          chartHessianTensor (I := I) g α v.toFun k l
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) :
    smoothTensorPairingChart (I := I) (M := M) g α φ v y =
      hessPairingChart (I := I) g φ
        (smoothScalarToContMDiffMap (I := I) (g := g) v)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  set x_y : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hx_y_def
  have h_step1 : smoothTensorPairingChart (I := I) (M := M) g α φ v y =
      hessPairingByChartα (I := I) (M := M) g α φ v x_y :=
    smoothTensorPairingChart_eq_hessPairingByChartα_pullback (I := I) (M := M) g α φ v hy
  rw [h_step1]
  have h_step2 : hessPairingByChartα (I := I) (M := M) g α φ v x_y =
      chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α
        (φ : M → ℝ) v.toFun x_y := by
    unfold hessPairingByChartα
    rw [smoothTensorPairingChart_def, chartHessFrobeniusPairOnChartAlpha_def]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro l _
    set y' : EuclN := (toEuclidean (E := E)) (extChartAt I α x_y) with hy'_def
    have h_toE_inv : (toEuclidean (E := E)).symm y' = extChartAt I α x_y :=
      (toEuclidean (E := E)).symm_apply_apply (extChartAt I α x_y)
    have hx_y_chart : x_y ∈ (chartAt H α).source := by
      have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
        toEuclidean_symm_mem_target (I := I) hy
      have hx_y_source_ext : x_y ∈ (extChartAt I α).source := by
        rw [hx_y_def]
        exact (extChartAt I α).map_target hy_target
      rwa [extChartAt_source_eq_chartAt_source] at hx_y_source_ext
    have h_chart_inv : (extChartAt I α).symm (extChartAt I α x_y) = x_y := by
      rw [(extChartAt I α).left_inv]
      rwa [extChartAt_source_eq_chartAt_source]
    have h_invGram : invGramOnEuclid (I := I) g α i k y' =
        chartInvGramMatrix (I := I) g α x_y i k := by
      unfold invGramOnEuclid
      rw [h_toE_inv, h_chart_inv]
    have h_invGram_jl : invGramOnEuclid (I := I) g α j l y' =
        chartInvGramMatrix (I := I) g α x_y j l := by
      unfold invGramOnEuclid
      rw [h_toE_inv, h_chart_inv]
    have h_HphiOnEuclid : chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y' =
        chartHessianTensor (I := I) g α (φ : M → ℝ) i j x_y := by
      rw [Pairing.chartHessianPhiOnEuclid_def]
      rw [h_toE_inv, h_chart_inv]
    have h_HvOnEuclid : chartHessianVOnEuclid (I := I) (M := M) g α v k l y' =
        chartHessianTensor (I := I) g α v.toFun k l x_y := by
      rw [chartHessianVOnEuclid_def]
      rw [h_toE_inv, h_chart_inv]
    rw [h_invGram, h_invGram_jl, h_HphiOnEuclid, h_HvOnEuclid]
  rw [h_step2]
  have hx_y_chart : x_y ∈ (chartAt H α).source := by
    have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
      toEuclidean_symm_mem_target (I := I) hy
    have hx_y_source_ext : x_y ∈ (extChartAt I α).source := by
      rw [hx_y_def]
      exact (extChartAt I α).map_target hy_target
    rwa [extChartAt_source_eq_chartAt_source] at hx_y_source_ext
  exact chartHessFrobeniusPairOnChartAlpha_eq_hessPairingChart_of_invariance
    (I := I) (M := M) g α φ v hx_y_chart h_inv_add h_inv_sub h_swap_aux

def chartFrobeniusSqGradVectorBridge
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) : Prop :=
  chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α f x =
    frobeniusSqGradVector (I := I) g
      (fun b : M => gradFun (I := I) g f b) x

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma chartFrobeniusSqGradVectorBridge_iff
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) :
    chartFrobeniusSqGradVectorBridge (I := I) (M := M) g α f x ↔
      chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α f x =
        frobeniusSqGradVector (I := I) g
          (fun b : M => gradFun (I := I) g f b) x := Iff.rfl

omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem chartFrobeniusInvariance_of_gradVectorBridge
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (h_HS : chartFrobeniusSqGradVectorBridge (I := I) (M := M) g α f x) :
    chartFrobeniusInvariance (I := I) (M := M) g α f x := by
  classical
  rw [chartFrobeniusInvariance_def]
  rw [chartFrobeniusSqGradVectorBridge_iff] at h_HS
  rw [h_HS]
  exact frobeniusSq_grad_vector_eq_chartHessFrobeniusSq (I := I) g hf x

omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem smoothTensorPairingChart_eq_hessPairingChart_of_gradVectorBridge
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    {y : EuclN} (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (h_HS_add : chartFrobeniusSqGradVectorBridge (I := I) (M := M) g α
      (fun z : M => (φ : M → ℝ) z + v.toFun z)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
    (h_HS_sub : chartFrobeniusSqGradVectorBridge (I := I) (M := M) g α
      (fun z : M => (φ : M → ℝ) z - v.toFun z)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
    (h_swap_aux :
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) i k *
          chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) j l *
          chartHessianTensor (I := I) g α v.toFun i j
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          chartHessianTensor (I := I) g α (φ : M → ℝ) k l
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) i k *
          chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) j l *
          chartHessianTensor (I := I) g α (φ : M → ℝ) i j
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          chartHessianTensor (I := I) g α v.toFun k l
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) :
    smoothTensorPairingChart (I := I) (M := M) g α φ v y =
      hessPairingChart (I := I) g φ
        (smoothScalarToContMDiffMap (I := I) (g := g) v)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  have hf_add : ContMDiff I 𝓘(ℝ) ∞ (fun z : M => (φ : M → ℝ) z + v.toFun z) :=
    φ.contMDiff.add v.smooth
  have hf_sub : ContMDiff I 𝓘(ℝ) ∞ (fun z : M => (φ : M → ℝ) z - v.toFun z) :=
    φ.contMDiff.sub v.smooth
  have h_inv_add := chartFrobeniusInvariance_of_gradVectorBridge (I := I) (M := M) g α
    (fun z : M => (φ : M → ℝ) z + v.toFun z)
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) hf_add h_HS_add
  have h_inv_sub := chartFrobeniusInvariance_of_gradVectorBridge (I := I) (M := M) g α
    (fun z : M => (φ : M → ℝ) z - v.toFun z)
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) hf_sub h_HS_sub
  exact smoothTensorPairingChart_eq_hessPairingChart_of_invariance
    (I := I) (M := M) g α φ v hy h_inv_add h_inv_sub h_swap_aux




end DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Chart

end
