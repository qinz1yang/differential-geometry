module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.LocalRegularity
public import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartGramRegularity

@[expose] public section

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

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian



private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def chartPushedPouFun
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) : EuclN → ℝ :=
  DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
    (I := I) (M := M) (chartAtlasPOU I M) α
    ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)

private lemma chartPushedPouFun_memWkp_two_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (chartPushedPouFun (I := I) (M := M) g α u_h)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  unfold chartPushedPouFun
  exact LaplacianDomain.Chart.chartPushed_memWkp_two_of_laplacianDomain
    (I := I) (M := M) g hu_h α

private lemma chartPushedPouFun_memW1p
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (chartPushedPouFun (I := I) (M := M) g α u_h)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  have h := chartPushedPouFun_memWkp_two_two (I := I) (M := M) g α hu_h
  exact h.memW1p

noncomputable def chosenChartFirstWeakPartial
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (j : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
    (d := Module.finrank ℝ E) 2 j
    (chartPushedPouFun (I := I) (M := M) g α u_h)
    (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chosenChartFirstWeakPartial_def
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (j : Fin (Module.finrank ℝ E)) :
    chosenChartFirstWeakPartial (I := I) (M := M) (u_h := u_h) g α j =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 j
        (chartPushedPouFun (I := I) (M := M) g α u_h)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := rfl

theorem chosenChartFirstWeakPartial_isWeakPartial
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g)
    (j : Fin (Module.finrank ℝ E)) :
    DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) j
      (chosenChartFirstWeakPartial (I := I) (M := M) (u_h := u_h) g α j)
      (chartPushedPouFun (I := I) (M := M) g α u_h)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  unfold chosenChartFirstWeakPartial
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
    (chartPushedPouFun_memW1p (I := I) (M := M) g α hu_h) j

theorem chosenChartFirstWeakPartial_memLp_chartTarget
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g)
    (j : Fin (Module.finrank ℝ E)) :
    MemLp (chosenChartFirstWeakPartial (I := I) (M := M) (u_h := u_h) g α j) 2
      ((volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  unfold chosenChartFirstWeakPartial
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
    (chartPushedPouFun_memW1p (I := I) (M := M) g α hu_h) j

noncomputable def chosenChartSecondWeakPartial
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (k l : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
    (d := Module.finrank ℝ E) 2 l
    (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
      (d := Module.finrank ℝ E) 2 k
      (chartPushedPouFun (I := I) (M := M) g α u_h)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
    (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chosenChartSecondWeakPartial_def
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (k l : Fin (Module.finrank ℝ E)) :
    chosenChartSecondWeakPartial (I := I) (M := M) (u_h := u_h) g α k l =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 l
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 k
          (chartPushedPouFun (I := I) (M := M) g α u_h)
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := rfl

theorem chosenChartSecondWeakPartial_memLp_chartTarget
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g)
    (k l : Fin (Module.finrank ℝ E)) :
    MemLp (chosenChartSecondWeakPartial (I := I) (M := M) (u_h := u_h) g α k l) 2
      ((volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_memWkp_2 := chartPushedPouFun_memWkp_two_two (I := I) (M := M) g α hu_h
  have h_inner_memW1p : DeGiorgi.MemW1p 2
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 k
        (chartPushedPouFun (I := I) (M := M) g α u_h)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    have h_step := h_memWkp_2.chosenWeakPartial_mem k
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p] at h_step
    exact h_step
  unfold chosenChartSecondWeakPartial
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
    h_inner_memW1p l

noncomputable def chartChristoffelCorrectionWeak
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) : ℝ :=
  ∑ m : Fin (Module.finrank ℝ E),
    ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m ((toEuclidean (E := E)).symm y) *
      chosenChartFirstWeakPartial (I := I) (M := M) (u_h := u_h) g α m y

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartChristoffelCorrectionWeak_def
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) :
    chartChristoffelCorrectionWeak (I := I) (M := M) (u_h := u_h) g α k l y =
      ∑ m : Fin (Module.finrank ℝ E),
        ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m ((toEuclidean (E := E)).symm y) *
          chosenChartFirstWeakPartial (I := I) (M := M) (u_h := u_h) g α m y := rfl

omit [T2Space M] [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartChristoffel_toE_symm_continuousOn_chartTargetEuclid
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l m : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun y : EuclN => ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m
        ((toEuclidean (E := E)).symm y))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_toE_cont : Continuous (fun y : EuclN => (toEuclidean (E := E)).symm y) :=
    (toEuclidean (E := E)).symm.continuous
  have h_int_eq_target : interior (extChartAt I α).target = (extChartAt I α).target :=
    (isOpen_extChartAt_target (I := I) α).interior_eq
  have h_chris_cont : ContinuousOn (ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m)
      (extChartAt I α).target := by
    rw [← h_int_eq_target]
    exact (chartChristoffel_contDiffOn_interior (I := I) g α k l m).continuousOn
  have h_maps : MapsTo (fun y : EuclN => (toEuclidean (E := E)).symm y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) (extChartAt I α).target := fun y hy =>
    toEuclidean_symm_mem_target (I := I) hy
  exact h_chris_cont.comp h_toE_cont.continuousOn h_maps

omit [T2Space M] [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartChristoffel_toE_symm_bounded_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l m : Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K,
      |ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m ((toEuclidean (E := E)).symm y)| ≤ C := by
  classical
  by_cases hKne : K.Nonempty
  · have h_cont_on_K : ContinuousOn (fun y : EuclN =>
        ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m ((toEuclidean (E := E)).symm y)) K :=
      (chartChristoffel_toE_symm_continuousOn_chartTargetEuclid
        (I := I) (M := M) g α k l m).mono hK_in
    have h_abs_cont_on_K : ContinuousOn (fun y : EuclN =>
        |ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m ((toEuclidean (E := E)).symm y)|) K :=
      h_cont_on_K.abs
    obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
      hK_compact.exists_isMaxOn hKne h_abs_cont_on_K
    refine ⟨|ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m ((toEuclidean (E := E)).symm y₀)|,
      abs_nonneg _, ?_⟩
    intro y hy
    exact hy₀_max hy
  · refine ⟨0, le_refl _, ?_⟩
    intro y hy
    rw [Set.not_nonempty_iff_eq_empty] at hKne
    rw [hKne] at hy
    exact absurd hy (Set.notMem_empty y)

theorem chartChristoffelCorrectionWeak_memLp_chartTarget_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g)
    (k l : Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    MemLp (chartChristoffelCorrectionWeak (I := I) (M := M) (u_h := u_h) g α k l) 2
      ((volume : Measure EuclN).restrict K) := by
  classical
  have h_partial_memLp (m : Fin (Module.finrank ℝ E)) :
      MemLp (chosenChartFirstWeakPartial (I := I) (M := M) (u_h := u_h) g α m) 2
        ((volume : Measure EuclN).restrict K) := by
    have h_global :
        MemLp (chosenChartFirstWeakPartial (I := I) (M := M) (u_h := u_h) g α m) 2
          ((volume : Measure EuclN).restrict
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) :=
      chosenChartFirstWeakPartial_memLp_chartTarget (I := I) (M := M) g α hu_h m
    have h_measure : ((volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)).restrict K =
        (volume : Measure EuclN).restrict K :=
      (Measure.restrict_restrict hK_compact.isClosed.measurableSet).trans
        (congrArg (fun s : Set EuclN => (volume : Measure EuclN).restrict s)
          (Set.inter_eq_self_of_subset_left hK_in))
    exact h_measure ▸ h_global.restrict K
  have h_summand (m : Fin (Module.finrank ℝ E)) :
      MemLp (fun y : EuclN =>
          ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m ((toEuclidean (E := E)).symm y) *
            chosenChartFirstWeakPartial (I := I) (M := M) (u_h := u_h) g α m y) 2
        ((volume : Measure EuclN).restrict K) := by
    classical
    obtain ⟨C, hC_nn, hC_bd⟩ := chartChristoffel_toE_symm_bounded_on_compact
      (I := I) (M := M) g α k l m hK_compact hK_in
    have h_chris_contOn_K : ContinuousOn (fun y : EuclN =>
        ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m ((toEuclidean (E := E)).symm y)) K :=
      (chartChristoffel_toE_symm_continuousOn_chartTargetEuclid
        (I := I) (M := M) g α k l m).mono hK_in
    have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
    have h_chris_aemeas :
        AEStronglyMeasurable (fun y : EuclN =>
          ChartBridge.Christoffel.chartChristoffel (I := I) g α k l m ((toEuclidean (E := E)).symm y))
          ((volume : Measure EuclN).restrict K) := by
      refine ContinuousOn.aestronglyMeasurable_of_isCompact h_chris_contOn_K
        hK_compact hK_meas
    refine MemLp.of_le_mul (c := C) (h_partial_memLp m)
      (h_chris_aemeas.mul (h_partial_memLp m).aestronglyMeasurable) ?_
    refine (MeasureTheory.ae_restrict_iff' hK_meas).mpr ?_
    refine Filter.Eventually.of_forall (fun y hy => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC_bd y hy) (abs_nonneg _)
  unfold chartChristoffelCorrectionWeak
  exact MeasureTheory.memLp_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun m _ => h_summand m)

noncomputable def chartTensorWeakHessianRaw
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) : ℝ :=
  chosenChartSecondWeakPartial (I := I) (M := M) (u_h := u_h) g α k l y -
    chartChristoffelCorrectionWeak (I := I) (M := M) (u_h := u_h) g α k l y

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartTensorWeakHessianRaw_def
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) :
    chartTensorWeakHessianRaw (I := I) (M := M) (u_h := u_h) g α k l y =
      chosenChartSecondWeakPartial (I := I) (M := M) (u_h := u_h) g α k l y -
        chartChristoffelCorrectionWeak (I := I) (M := M) (u_h := u_h) g α k l y := rfl

theorem chartTensorWeakHessianRaw_memLp_chartTarget_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g)
    (k l : Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    MemLp (chartTensorWeakHessianRaw (I := I) (M := M) (u_h := u_h) g α k l) 2
      ((volume : Measure EuclN).restrict K) := by
  have h_second :
      MemLp (chosenChartSecondWeakPartial (I := I) (M := M) (u_h := u_h) g α k l) 2
        ((volume : Measure EuclN).restrict K) := by
    have h_global := chosenChartSecondWeakPartial_memLp_chartTarget
      (I := I) (M := M) g α hu_h k l
    have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
    have h_eq : ((volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)).restrict K =
        (volume : Measure EuclN).restrict K := by
      rw [Measure.restrict_restrict hK_meas]
      congr 1
      exact Set.inter_eq_self_of_subset_left hK_in
    rw [← h_eq]
    exact h_global.restrict K
  unfold chartTensorWeakHessianRaw
  exact h_second.sub
    (chartChristoffelCorrectionWeak_memLp_chartTarget_compact
      (I := I) (M := M) g α hu_h k l hK_compact hK_in)




end DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Chart

end
