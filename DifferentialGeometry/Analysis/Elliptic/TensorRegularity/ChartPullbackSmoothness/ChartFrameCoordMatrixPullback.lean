module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalizedFrame.CovariantDerivative
public import DifferentialGeometry.Analysis.Elliptic.MetricExtension
public import DifferentialGeometry.Analysis.Calculus.Manifold.ChartDerivative

@[expose] public section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function NormedSpace
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.ChartPullbackSmoothness






variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

theorem chartFrameNormGlobalSmoothCoordMatrix_pullback_contDiffOn_chartTarget
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  refine (contMDiffOn_iff_contDiffOn).mp
    ((chartFrameNormGlobalSmoothCoordMatrix_contMDiffOn (I := I) (M := M) g α i k).comp
      (Elliptic.contMDiffOn_chart_symm (I := I) (M := M) α) ?_)
  intro y hy
  change (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
    (chartAt H α).source
  exact DifferentialGeometry.Analysis.Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource
    (I := I) (M := M) α hy

private noncomputable def coordMatrixOnEuclid
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))

private lemma coordMatrixOnEuclid_def
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    coordMatrixOnEuclid (I := I) (M := M) g α i k y =
      DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := rfl

private lemma coordMatrixOnEuclid_contDiffOn
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (coordMatrixOnEuclid (I := I) (M := M) g α i k)
      (chartTargetEuclid (I := I) (M := M) α) :=
  chartFrameNormGlobalSmoothCoordMatrix_pullback_contDiffOn_chartTarget
    (I := I) (M := M) g α i k

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma partialDeriv_scalarOnE_eq_euclidPartial_pulled
    [I.Boundaryless]
    (f : M → ℝ) (α : M) (m : Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (scalarOnE (I := I) α f)
        (extChartAt I α ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m (DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw I α f)
        y := by
  exact DifferentialGeometry.Analysis.Calculus.Manifold.partialDeriv_scalarOnE_eq_euclidPartial_chartPushedRaw
    (I := I) (M := M) f α m hy

private lemma mvfderiv_pull_eq_euclidPartial_on_target
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k l : Fin (Module.finrank ℝ E)) :
    Set.EqOn
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        mvfderiv I
          (DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))))
      (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
        (DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw I α
          (DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k)))
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_chart : b ∈ (chartAt H α).source :=
    DifferentialGeometry.Analysis.Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I)
      (M := M) α hy
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    change b ∈ (chartAt H α).source
    exact hb_chart
  have h_base_open : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  have h_coord_on :
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun b : M =>
          DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b)
        (trivializationAt E (TangentSpace I) α).baseSet :=
    chartFrameNormGlobalSmoothCoordMatrix_contMDiffOn (I := I) (M := M) g α i k
  have h_coord_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun b : M =>
        DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b) b :=
    (h_coord_on b hb_base).contMDiffAt (h_base_open.mem_nhds hb_base)
  have hf_mdiff : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun b : M =>
        DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b) b :=
    h_coord_at.mdifferentiableAt (by simp)
  exact DifferentialGeometry.Analysis.Calculus.Manifold.mvfderiv_chartBasisVecFiber_eq_euclidPartial_of_mdiff
    (I := I) (M := M)
    (DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k) α l hy hf_mdiff

private lemma coordMatrixOnEuclid_eventuallyEq_chartPushedRaw
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    Set.EqOn
      (coordMatrixOnEuclid (I := I) (M := M) g α i k)
      (DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw I α
        (DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k))
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  rw [coordMatrixOnEuclid_def]
  rw [DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
    (DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k) hy]

private lemma euclidPartial_chartPushedRaw_coordMatrix_contDiffOn
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
        (DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw I α
          (DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k)))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    DifferentialGeometry.Analysis.Integration.Measure.Chart.chartPushedRaw I α
      (DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k) with hu_def
  set v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    coordMatrixOnEuclid (I := I) (M := M) g α i k with hv_def
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_eq : Set.EqOn u v (chartTargetEuclid (I := I) (M := M) α) := by
    intro y hy
    exact (coordMatrixOnEuclid_eventuallyEq_chartPushedRaw
      (I := I) (M := M) g α i k hy).symm
  have hv_smooth : ContDiffOn ℝ ∞ v (chartTargetEuclid (I := I) (M := M) α) :=
    coordMatrixOnEuclid_contDiffOn (I := I) (M := M) g α i k
  have hu_smooth : ContDiffOn ℝ ∞ u (chartTargetEuclid (I := I) (M := M) α) :=
    hv_smooth.congr (fun z hz => h_eq hz)
  have hfderiv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z)
      (chartTargetEuclid (I := I) (M := M) α) := by
    have hsucc : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) u
        (chartTargetEuclid (I := I) (M := M) α) := by
      rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl]; exact hu_smooth
    have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ u
        (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      ((contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn).mp hsucc).2.2
    refine hfw.congr (fun z hz => ?_)
    exact (fderivWithin_of_isOpen (f := u) (𝕜 := ℝ) hopen hz).symm
  have hcomp : ContDiffOn ℝ ∞
      ((fun L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ =>
          L (EuclideanSpace.single l 1)) ∘ (fun z => fderiv ℝ u z))
      (chartTargetEuclid (I := I) (M := M) α) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l 1)).contDiff.comp_contDiffOn hfderiv
  refine hcomp.congr (fun z _ => ?_)
  rfl

theorem chartFrameNormGlobalSmoothCoordMatrix_dirDeriv_pullback_contDiffOn_chartTarget
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        mvfderiv I
          (DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  refine (euclidPartial_chartPushedRaw_coordMatrix_contDiffOn
    (I := I) (M := M) g α i k l).congr ?_
  intro y hy
  exact mvfderiv_pull_eq_euclidPartial_on_target
    (I := I) (M := M) g α i k l hy




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.ChartPullbackSmoothness

end
