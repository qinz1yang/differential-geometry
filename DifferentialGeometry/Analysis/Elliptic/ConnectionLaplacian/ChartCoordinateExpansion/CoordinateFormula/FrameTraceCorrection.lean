module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.CoordinateFormula.Decomposition
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.ChartPullbackSmoothness.LeviCivitaChartFrameSelfChartCoordPullback
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.ChartForm

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private noncomputable def chartModelBasisProjE (m : Fin (Module.finrank ℝ E)) :
    E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (((LinearMap.proj m).comp ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).equivFun.toLinearMap)) :
      E →ₗ[ℝ] ℝ)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma chartModelBasisProjE_apply (m : Fin (Module.finrank ℝ E))
    (v : E) :
    chartModelBasisProjE (E := E) m v =
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) m := by
  classical
  unfold chartModelBasisProjE
  change ((LinearMap.proj m).comp ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).equivFun.toLinearMap)) v = _
  rw [LinearMap.comp_apply]
  simp [Module.Basis.equivFun]

private noncomputable def leviCivitaFrameSelfCoord
    (g : SmoothRiemannianMetric I M) (α : M)
    (i m : Fin (Module.finrank ℝ E)) (b : M) : ℝ := by
  classical
  exact
    if h : b ∈ (trivializationAt E (TangentSpace I) α).baseSet then
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α h).repr
        ((leviCivitaConnection (I := I) g).toFun
          (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)) m
    else 0

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
private lemma lcFrameSelfCoord_of_mem
    (g : SmoothRiemannianMetric I M) (α : M)
    (i m : Fin (Module.finrank ℝ E)) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b =
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hb).repr
        ((leviCivitaConnection (I := I) g).toFun
          (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)) m := by
  classical
  unfold leviCivitaFrameSelfCoord
  rw [dite_eq_left hb]

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
private lemma lcFrameSelfCoord_eq_clmAt_proj
    (g : SmoothRiemannianMetric I M) (α : M)
    (i m : Fin (Module.finrank ℝ E)) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b =
      chartModelBasisProjE (E := E) m
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
          ((leviCivitaConnection (I := I) g).toFun
            (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
            ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))) := by
  classical
  rw [lcFrameSelfCoord_of_mem (I := I) (M := M) g α i m hb]
  unfold DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily
  rw [Module.Basis.map_repr]
  simp only [LinearEquiv.trans_apply]
  rw [chartModelBasisProjE_apply]
  congr 2
  have h := Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
    (e := trivializationAt E (TangentSpace I) α) (b := b) hb
  exact congrArg (fun (f : TangentSpace I b → E) => f
    ((leviCivitaConnection (I := I) g).toFun
      (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
      ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))) h

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
private lemma lcFrameSelf_eq_lcFrameSelfCoord_sum
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    (leviCivitaConnection (I := I) g).toFun
        (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b) =
      ∑ m : Fin (Module.finrank ℝ E),
        leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b := by
  classical
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have hsum := (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hb_base).sum_repr
      ((leviCivitaConnection (I := I) g).toFun
        (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))
  rw [← hsum]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [lcFrameSelfCoord_of_mem (I := I) (M := M) g α i m hb_base]
  rw [DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply (I := I) α hb_base m]

private noncomputable def lcFrameSelfCoordPullback
    (g : SmoothRiemannianMetric I M) (α : M)
    (i m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    chartModelBasisProjE (E := E) m
      ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        ((leviCivitaConnection (I := I) g).toFun
          (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))))

omit [BoundarylessManifold I M] in
private lemma lcFrameSelfCoordPullback_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (lcFrameSelfCoordPullback (I := I) (M := M) g α i m)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_sub4 :=
    TensorRegularity.ChartPullbackSmoothness.leviCivita_chartFrame_self_chartCoord_pullback_contDiffOn_chartTarget
      (I := I) (M := M) g α i m
  refine h_sub4.congr (fun y _ => ?_)
  rfl

private noncomputable def chartFrameTraceΓPrincipalCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    (if I' = Idx ∧ J' = Jdx then (1 : ℝ) else 0) *
      ∑ i : Fin (Module.finrank ℝ E),
        lcFrameSelfCoordPullback (I := I) (M := M) g α i m y

omit [BoundarylessManifold I M] in
private lemma chartFrameTraceΓPrincipalCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (chartFrameTraceΓPrincipalCoeff (I := I) (M := M) g r s α Idx Jdx I' J' m)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold chartFrameTraceΓPrincipalCoeff
  refine contDiffOn_const.mul ?_
  refine ContDiffOn.sum (fun i _ => ?_)
  exact lcFrameSelfCoordPullback_contDiffOn (I := I) (M := M) g α i m

private noncomputable def chartFrameTraceΓZerothCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    ∑ i : Fin (Module.finrank ℝ E),
      ∑ m : Fin (Module.finrank ℝ E),
        lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
          covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx I' Jdx J' y

omit [BoundarylessManifold I M] in
private lemma chartFrameTraceΓZerothCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (chartFrameTraceΓZerothCoeff (I := I) (M := M) g r s α Idx Jdx I' J')
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold chartFrameTraceΓZerothCoeff
  refine ContDiffOn.sum (fun i _ => ?_)
  refine ContDiffOn.sum (fun m _ => ?_)
  exact (lcFrameSelfCoordPullback_contDiffOn (I := I) (M := M) g α i m).mul
    (covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M) g r s α m Idx I' Jdx J')

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
private lemma chart_α_proj_lcFrameSelfTraceSummand_eq_coord_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (i : Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g)).toFun
            (fun z : M => T₀.toSection z) b
            ((leviCivitaConnection (I := I) g).toFun
              (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
              ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)))) =
      ∑ m : Fin (Module.finrank ℝ E),
        leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b *
          tensorChartComponentProjection (E := E) r s Idx Jdx
            ((trivializationAt (TensorRSModel r s ℝ E)
                (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                  (leviCivitaConnection (I := I) g)).toFun
                (fun z : M => T₀.toSection z) b
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b))) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  classical
  rw [lcFrameSelf_eq_lcFrameSelfCoord_sum (I := I) (M := M) g α i hb]
  set L : TensorRSSpace r s I b →L[ℝ] ℝ :=
    (tensorChartComponentProjection (E := E) r s Idx Jdx).comp
      ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b)
    with hL_def
  set Lcov : TangentSpace I b →L[ℝ] TensorRSSpace r s I b :=
    (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g)).toFun
      (fun z : M => T₀.toSection z) b
    with hLcov_def
  have hApply :
      L (Lcov (∑ m : Fin (Module.finrank ℝ E),
            leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b •
              DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b)) =
        ∑ m : Fin (Module.finrank ℝ E),
          leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b •
            L (Lcov (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b)) := by
    rw [map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [Lcov.map_smul, L.map_smul]
  simp only [smul_eq_mul] at hApply
  simp only [hL_def, hLcov_def, ContinuousLinearMap.comp_apply] at hApply
  exact hApply

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
lemma tensorChartComponentProjection_covariantDerivative_chartBasisVec_eq_euclidPartial_add_lowerOrder
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g)).toFun
            (fun z : M => T₀.toSection z) b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b))) =
      DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
        (Integration.Measure.Chart.chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx))
        ((toEuclidean (E := E)) ((extChartAt I α) b)) +
      covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α m Idx Jdx
        ((toEuclidean (E := E)) ((extChartAt I α) b)) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  classical
  set y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (toEuclidean (E := E)) ((extChartAt I α) b) with hy_def
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hb_target : (extChartAt I α) b ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hb_source
  have hy_mem : y ∈ chartTargetEuclid (I := I) (M := M) α :=
    ⟨(extChartAt I α) b, hb_target, rfl⟩
  have hsymm_te : (toEuclidean (E := E)).symm y = (extChartAt I α) b := by
    rw [hy_def]
    exact (toEuclidean (E := E)).symm_apply_apply _
  have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  have hb_eq : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = b := by
    rw [hsymm_te, hleft_inv]
  have hagree : CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T₀ b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b) =
      chartTensorRSCovariantDerivative (I := I) r s g α T₀.toSection
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m) b :=
    tensorCovDerivAt_eq_chartTensorRSCovariantDerivative
      (I := I) (M := M) g r s T₀ α m hb
  have hLHS_eq :
      (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g)).toFun
        (fun z : M => T₀.toSection z) b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b) =
      chartTensorRSCovariantDerivative (I := I) r s g α T₀.toSection
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m) b := by
    have htdef := CovariantGradient.tensorCovDerivAt_def (I := I) (M := M) g r s T₀ b
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b)
    exact htdef.symm.trans hagree
  rw [hLHS_eq]
  have hB1 := DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.covDerivComponent_eq_euclidPartial_add_lowerOrder
    (I := I) (M := M) g r s T₀ α m Idx Jdx hy_mem
  rw [hb_eq] at hB1
  exact hB1

private lemma frameTrace_principal_sum
    {ι κ ρ σ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype σ]
    [DecidableEq ρ] [DecidableEq σ]
    (C : ι → κ → ℝ) (D : ρ → σ → κ → ℝ) (a : ρ) (b : σ) :
    (∑ i, ∑ m, C i m * D a b m) =
      ∑ a', ∑ b', ∑ m,
        ((if a' = a ∧ b' = b then (1 : ℝ) else 0) * ∑ i, C i m) * D a' b' m := by
  classical
  rw [Finset.sum_comm]
  have hLHS : (∑ m, ∑ i, C i m * D a b m) =
      ∑ m, (∑ i, C i m) * D a b m := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_mul]
  rw [hLHS]
  symm
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb
      refine Finset.sum_eq_zero (fun m _ => ?_)
      simp only [hb, and_false, ite_false, zero_mul]
    · intro hb
      exact absurd (Finset.mem_univ _) hb
  · intro a' _ ha
    refine Finset.sum_eq_zero (fun b' _ => ?_)
    refine Finset.sum_eq_zero (fun m _ => ?_)
    simp only [ha, false_and, ite_false, zero_mul]
  · intro ha
    exact absurd (Finset.mem_univ _) ha

private lemma frameTrace_zeroth_sum
    {ι κ ρ σ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype σ]
    (C : ι → κ → ℝ) (B : κ → ρ → σ → ℝ) (U : ρ → σ → ℝ) :
    (∑ i, ∑ m, C i m * (∑ a, ∑ b, B m a b * U a b)) =
      ∑ a, ∑ b, (∑ i, ∑ m, C i m * B m a b) * U a b := by
  classical
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  calc
    (∑ i, ∑ m, ∑ a, ∑ b, C i m * (B m a b * U a b)) =
        ∑ i, ∑ a, ∑ m, ∑ b, C i m * (B m a b * U a b) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ a, ∑ i, ∑ m, ∑ b, C i m * (B m a b * U a b) :=
      Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ m, C i m * (B m a b * U a b) :=
      Finset.sum_congr rfl (fun a _ =>
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
    _ = ∑ a, ∑ b, ∑ i, ∑ m, C i m * (B m a b * U a b) :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)

omit [BoundarylessManifold I M] in
theorem chartFrameTraceΓCorrection_eq_T₀_linear
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ∃ (Coeff_1 : (Fin r → Fin (Module.finrank ℝ E)) →
                  (Fin s → Fin (Module.finrank ℝ E)) →
                  Fin (Module.finrank ℝ E) →
                  EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
    ∃ (Coeff_0 : (Fin r → Fin (Module.finrank ℝ E)) →
                  (Fin s → Fin (Module.finrank ℝ E)) →
                  EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
      (∀ I' J' m, ContDiffOn ℝ ∞ (Coeff_1 I' J' m)
        (chartTargetEuclid (I := I) (M := M) α)) ∧
      (∀ I' J', ContDiffOn ℝ ∞ (Coeff_0 I' J')
        (chartTargetEuclid (I := I) (M := M) α)) ∧
      ∀ (T₀ : SmoothCcTensor g r s),
        ∀ {b : M}, b ∈ chartLeviCivitaGoodSet (I := I) α →
        chartFrameTraceΓCorrection (I := I) (M := M) g r s α T₀ Idx Jdx b =
          (∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              ∑ m : Fin (Module.finrank ℝ E),
                Coeff_1 I' J' m ((toEuclidean (E := E)) ((extChartAt I α) b)) *
                  DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
                    (Integration.Measure.Chart.chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J'))
                    ((toEuclidean (E := E)) ((extChartAt I α) b))) +
          (∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              Coeff_0 I' J' ((toEuclidean (E := E)) ((extChartAt I α) b)) *
                Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')
                  ((toEuclidean (E := E)) ((extChartAt I α) b))) := by
  classical
  refine ⟨chartFrameTraceΓPrincipalCoeff (I := I) (M := M) g r s α Idx Jdx,
          chartFrameTraceΓZerothCoeff (I := I) (M := M) g r s α Idx Jdx,
          ?_, ?_, ?_⟩
  · intro I' J' m
    exact chartFrameTraceΓPrincipalCoeff_contDiffOn
      (I := I) (M := M) g r s α Idx Jdx I' J' m
  · intro I' J'
    exact chartFrameTraceΓZerothCoeff_contDiffOn
      (I := I) (M := M) g r s α Idx Jdx I' J'
  · intro T₀ b hb
    let y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      (toEuclidean (E := E)) ((extChartAt I α) b)
    have hb_source : b ∈ (extChartAt I α).source :=
      chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
    have hy_mem : y ∈ chartTargetEuclid (I := I) (M := M) α :=
      ⟨(extChartAt I α) b, (extChartAt I α).map_source hb_source, rfl⟩
    have hb_eq : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = b := by
      change (extChartAt I α).symm
        ((toEuclidean (E := E)).symm ((toEuclidean (E := E)) ((extChartAt I α) b))) = b
      rw [(toEuclidean (E := E)).symm_apply_apply]
      exact (extChartAt I α).left_inv hb_source
    let C : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
      fun i m => lcFrameSelfCoordPullback (I := I) (M := M) g α i m y
    let D : (Fin r → Fin (Module.finrank ℝ E)) →
        (Fin s → Fin (Module.finrank ℝ E)) → Fin (Module.finrank ℝ E) → ℝ :=
      fun I' J' m => DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
        (Integration.Measure.Chart.chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y
    let U : (Fin r → Fin (Module.finrank ℝ E)) →
        (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
      fun I' J' => Integration.Measure.Chart.chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J') y
    let B : Fin (Module.finrank ℝ E) → (Fin r → Fin (Module.finrank ℝ E)) →
        (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
      fun m I' J' => covDerivLowerOrderCoeff
        (I := I) (M := M) g r s α m Idx I' Jdx J' y
    let L : Fin (Module.finrank ℝ E) → ℝ :=
      fun m => covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α m Idx Jdx y
    have hcoord_eq : ∀ i m : Fin (Module.finrank ℝ E),
        leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b = C i m := by
      intro i m
      have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
        chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
      rw [lcFrameSelfCoord_eq_clmAt_proj (I := I) (M := M) g α i m hb_base]
      dsimp only [C, lcFrameSelfCoordPullback]
      rw [hb_eq]
    have hTrace : chartFrameTraceΓCorrection (I := I) (M := M) g r s α T₀ Idx Jdx b =
        ∑ i, ∑ m, C i m * (D Idx Jdx m + L m) := by
      unfold chartFrameTraceΓCorrection
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [chart_α_proj_lcFrameSelfTraceSummand_eq_coord_sum
        (I := I) (M := M) g r s α T₀ Idx Jdx i hb]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [hcoord_eq i m,
        tensorChartComponentProjection_covariantDerivative_chartBasisVec_eq_euclidPartial_add_lowerOrder
          (I := I) (M := M) g r s α T₀ m Idx Jdx hb]
    have hLowerEq : ∀ m, L m = ∑ I', ∑ J', B m I' J' * U I' J' := by
      intro m
      dsimp only [L, B, U]
      rw [covDerivLowerOrderTerm_def
        (I := I) (M := M) g r s T₀ α m Idx Jdx y]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2) hy_mem]
    have hPrincipal : (∑ i, ∑ m, C i m * D Idx Jdx m) =
        ∑ I', ∑ J', ∑ m,
          chartFrameTraceΓPrincipalCoeff (I := I) (M := M)
            g r s α Idx Jdx I' J' m y * D I' J' m :=
      frameTrace_principal_sum C D Idx Jdx
    have hZeroth : (∑ i, ∑ m, C i m * L m) =
        ∑ I', ∑ J', chartFrameTraceΓZerothCoeff (I := I) (M := M)
          g r s α Idx Jdx I' J' y * U I' J' := by
      simp only [hLowerEq]
      exact frameTrace_zeroth_sum C B U
    change chartFrameTraceΓCorrection (I := I) (M := M) g r s α T₀ Idx Jdx b =
      (∑ I', ∑ J', ∑ m, chartFrameTraceΓPrincipalCoeff (I := I) (M := M)
        g r s α Idx Jdx I' J' m y * D I' J' m) +
      ∑ I', ∑ J', chartFrameTraceΓZerothCoeff (I := I) (M := M)
        g r s α Idx Jdx I' J' y * U I' J'
    rw [hTrace]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hPrincipal, hZeroth]

end Elliptic
end Analysis
end DifferentialGeometry

end
