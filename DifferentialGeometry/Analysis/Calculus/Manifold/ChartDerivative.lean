module

public import DifferentialGeometry.Geometry.Coordinates.TensorRegularity
public import DifferentialGeometry.Analysis.Calculus.FDeriv.Smooth

public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function NormedSpace
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Calculus.Manifold


open DifferentialGeometry.Geometry.Coordinates.Fields
open DifferentialGeometry.Geometry.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma mvfderiv_apply_scalar
    (f : M → ℝ) {x : M} (v : TangentSpace I x) :
    mvfderiv (I := I) f x v = mfderiv I 𝓘(ℝ, ℝ) f x v := by
  simp only [mvfderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  simp only [NormedSpace.fromTangentSpace]
  rfl

omit [IsManifold I ∞ M] in
theorem partialDeriv_scalarOnE_eq_euclidPartial_chartPushedRaw
    [I.Boundaryless]
    (f : M → ℝ) (α : M) (m : Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (scalarOnE (I := I) α f)
        (extChartAt I α ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      euclidPartial (E := E) m (Integration.Measure.Chart.chartPushedRaw I α f) y := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hy_pre : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    obtain ⟨z, hz, rfl⟩ := hy
    simpa using hz
  have hphi_b : extChartAt I α b = (toEuclidean (E := E)).symm y := by
    rw [hb_def]
    exact (extChartAt I α).right_inv hy_pre
  rw [euclidPartial_def]
  have hpushed_eq :
      Integration.Measure.Chart.chartPushedRaw I α f =ᶠ[𝓝 y]
        ((scalarOnE (I := I) α f) ∘ (toEuclidean (E := E)).symm) := by
    have hopen : IsOpen (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
      Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
    filter_upwards [hopen.mem_nhds hy] with z hz
    rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α f hz]
    rfl
  rw [Filter.EventuallyEq.fderiv_eq hpushed_eq]
  rw [(toEuclidean (E := E)).symm.comp_right_fderiv
    (f := scalarOnE (I := I) α f) (x := y)]
  rw [ContinuousLinearMap.comp_apply]
  rw [show (toEuclidean (E := E)).symm.toContinuousLinearMap
      (EuclideanSpace.single m (1 : ℝ)) = (Multilinear.Coordinates.chartModelBasis E) m from by
    rw [Multilinear.Coordinates.chartModelBasis_apply]
    rfl]
  rw [DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv]
  rw [show (toEuclidean (E := E)).symm y = extChartAt I α b from hphi_b.symm]

theorem mvfderiv_chartBasisVecFiber_eq_euclidPartial_of_mdiff
    [I.Boundaryless]
    (f : M → ℝ) (α : M) (m : Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) :
    mvfderiv (I := I) f
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      euclidPartial (E := E) m (Integration.Measure.Chart.chartPushedRaw I α f) y := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_chart : b ∈ (chartAt H α).source :=
    Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have hy_pre : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    obtain ⟨z, hz, rfl⟩ := hy
    simpa using hz
  have hb_int :
      extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) := by
    rw [hb_def, (extChartAt I α).right_inv hy_pre,
      (isOpen_extChartAt_target (I := I) α).interior_eq]
    exact hy_pre
  rw [mvfderiv_apply_scalar (I := I) f (x := b)
    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b)]
  rw [DifferentialGeometry.Geometry.Operator.mfderiv_chartBasisVecFiber_of_mdifferentiableAt
    (I := I) α hf hb_chart hb_int m]
  exact partialDeriv_scalarOnE_eq_euclidPartial_chartPushedRaw
    (I := I) (M := M) f α m hy


end Calculus.Manifold
end Analysis
end DifferentialGeometry

namespace DifferentialGeometry.Analysis.Calculus.Manifold.ChartDerivative

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contDiffOn_extChartAt_coordChange_prod_fderiv (x0 x1 : M) :
    ContDiffOn ℝ ∞ (fun z : E × E => (extChartAt I x1 ((extChartAt I x0).symm z.1),
      fderiv ℝ (extChartAt I x1 ∘ (extChartAt I x0).symm) z.1 z.2))
      {z | z.1 ∈ (extChartAt I x0).target ∧
        (extChartAt I x0).symm z.1 ∈ (extChartAt I x1).source} := by
  let O : Set E :=
    {y | y ∈ (extChartAt I x0).target ∧
      (extChartAt I x0).symm y ∈ (extChartAt I x1).source}
  have hO : IsOpen O :=
    (continuousOn_extChartAt_symm x0).isOpen_inter_preimage (isOpen_extChartAt_target x0)
      (isOpen_extChartAt_source x1)
  have hφ : ContDiffOn ℝ ∞ (extChartAt I x1 ∘ (extChartAt I x0).symm) O :=
    (contDiffOn_ext_coord_change (I := I) (n := ∞) x1 x0).mono fun y hy => ⟨hy.1, hy.2⟩
  have hset : O ×ˢ (Set.univ : Set E) =
      {z : E × E | z.1 ∈ (extChartAt I x0).target ∧
        (extChartAt I x0).symm z.1 ∈ (extChartAt I x1).source} := by
    ext z
    simp only [O, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true]
  rw [← hset]
  exact DifferentialGeometry.Analysis.Calculus.contDiffOn_prod_fderiv hO hφ

end DifferentialGeometry.Analysis.Calculus.Manifold.ChartDerivative

end
