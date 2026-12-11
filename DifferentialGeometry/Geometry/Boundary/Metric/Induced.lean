module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import DifferentialGeometry.Analysis.FiniteDimensional.Coercivity
public import DifferentialGeometry.Geometry.Bundle.TangentSpace
public import DifferentialGeometry.Geometry.Boundary.Manifold.Basic
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.DualMetric
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent

@[expose] public section

noncomputable section

open Set Function Topology Bundle Manifold MeasureTheory Bornology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Boundary.Metric




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

local instance instNormedAddCommGroupInduced : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance instNormedSpaceInduced : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance instNormedSpaceInduced2 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance (x : M) : ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) :=
  (ContinuousLinearMap.isTopologicalAddGroup (𝕜₁ := ℝ) (𝕜₂ := ℝ)).toContinuousAdd

private def Phi (I : ModelWithCorners ℝ E H) [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] :
    hI.boundaryE → E :=
  (I : H → E) ∘ hI.inclH ∘ hI.boundaryI.symm

omit [FiniteDimensional ℝ E] in
private lemma Phi_eq (I : ModelWithCorners ℝ E H) [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] :
    Phi I = (I : H → E) ∘ hI.inclH ∘ hI.boundaryI.symm := rfl

omit [FiniteDimensional ℝ E] in
private lemma Phi_contDiff (I : ModelWithCorners ℝ E H)
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] :
    ContDiff ℝ ∞ (Phi I) :=
  hI.I_inclH_boundaryI_symm_contDiff

omit [FiniteDimensional ℝ E] in
private lemma projE_comp_Phi (I : ModelWithCorners ℝ E H)
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] :
    hI.projE ∘ Phi I = id := by
  funext e
  have h1 : hI.projE (I (hI.inclH (hI.boundaryI.symm e)))
      = hI.boundaryI (hI.boundaryI.symm e) :=
    hI.proj_inclH_compat (hI.boundaryI.symm e)
  have h2 : hI.boundaryI (hI.boundaryI.symm e) = e := by
    have hmem : e ∈ Set.range hI.boundaryI := by
      rw [hI.boundaryI.range_eq_univ]; exact Set.mem_univ _
    rcases hmem with ⟨b, rfl⟩
    rw [hI.boundaryI.left_inv b]
  change hI.projE (Phi I e) = e
  rw [Phi_eq]
  simpa [Function.comp] using h1.trans h2

omit [FiniteDimensional ℝ E] in
theorem boundaryInclusion_contMDiff
    [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M] :
    ContMDiff hI.boundaryI I ∞ (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M) := by
  refine contMDiff_of_locally_contMDiffOn ?_
  intro x
  by_cases hN : Nonempty hI.boundaryH
  · have := hN
    refine ⟨DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.boundaryChartSource (I := I) x,
      DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.isOpen_boundaryChartSource (I := I) x,
      DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.mem_boundaryChartSource_self (I := I) x, ?_⟩
    have h_chart_eq : chartAt hI.boundaryH x = DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.boundaryChart (I := I) x := by
      change DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.defaultBoundaryChart (I := I) x =
        DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.boundaryChart (I := I) x
      exact DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.defaultBoundaryChart_eq_boundaryChart (I := I) x
    have hs : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.boundaryChartSource (I := I) x ⊆
        (chartAt hI.boundaryH x).source := by
      intro y hy
      rw [h_chart_eq]
      change y ∈ DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.boundaryChartSource (I := I) x
      exact hy
    have h2s : MapsTo (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M)
        (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.boundaryChartSource (I := I) x)
        (chartAt H ((DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M x : M))).source := by
      intro y hy
      change (y : M) ∈ (chartAt H (x : M)).source at hy
      change (y : M) ∈ (chartAt H ((x : M))).source
      exact hy
    rw [contMDiffOn_iff_of_subset_source (x := x) (y := (x : M)) hs h2s]
    refine ⟨continuous_subtype_val.continuousOn, ?_⟩
    have hPhi : ContDiff ℝ ∞ (Phi I) := Phi_contDiff I
    refine hPhi.contDiffOn.congr ?_
    intro e he
    rcases he with ⟨y, hy_source, hy_eq⟩
    change (y : M) ∈ (chartAt H (x : M)).source at hy_source
    change (extChartAt I (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M x) ∘ DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M ∘
      (extChartAt hI.boundaryI x).symm) e = Phi I e
    simp only [Function.comp_apply]
    have h_e_eq :
        e = hI.boundaryI (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.boundaryChart (I := I) x y) := by
      rw [← hy_eq]
      change hI.boundaryI (chartAt hI.boundaryH x y) =
        hI.boundaryI (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.boundaryChart (I := I) x y)
      rw [h_chart_eq]
    have h_y_in_source :
        y ∈ (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.boundaryChart (I := I) x).source := hy_source
    have h_inv : (extChartAt hI.boundaryI x).symm e = y := by
      rw [h_e_eq]
      change (chartAt hI.boundaryH x).symm
          (hI.boundaryI.symm (hI.boundaryI
            (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.boundaryChart (I := I) x y))) = y
      rw [hI.boundaryI.left_inv]
      rw [h_chart_eq]
      exact (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.boundaryChart (I := I) x).left_inv h_y_in_source
    rw [h_inv]
    have hinclH := DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.inclH_boundaryChart_apply
      (I := I) x y hy_source
    change I (chartAt H (x : M) (y : M)) = Phi I e
    rw [h_e_eq, Phi_eq]
    simp only [Function.comp_apply]
    rw [hI.boundaryI.left_inv]
    rw [hinclH]
  · have : IsEmpty hI.boundaryH := not_nonempty_iff.mp hN
    have : IsEmpty (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :=
      DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.isEmpty_of_isEmpty_boundaryH (I := I)
    exact (IsEmpty.false x).elim

variable [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I] [IsManifold I ∞ M]

local instance instNormedAddCommGroupInduced2 : NormedAddCommGroup (hI.boundaryE →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance instNormedSpaceInduced3 : NormedSpace ℝ (hI.boundaryE →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

local instance instNormedAddCommGroupInduced3 : NormedAddCommGroup (hI.boundaryE →L[ℝ] hI.boundaryE →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance instNormedSpaceInduced4 : NormedSpace ℝ (hI.boundaryE →L[ℝ] hI.boundaryE →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    ContinuousAdd (TangentSpace hI.boundaryI x →L[ℝ] ℝ) :=
  (ContinuousLinearMap.isTopologicalAddGroup (𝕜₁ := ℝ) (𝕜₂ := ℝ)).toContinuousAdd

noncomputable def boundaryInclusionMfderiv (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    TangentSpace hI.boundaryI x →L[ℝ] TangentSpace I (x : M) :=
  mfderiv hI.boundaryI I (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M) x

noncomputable def boundaryInclusionModelMfderiv
    (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) : hI.boundaryE →L[ℝ] E :=
  (tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x).arrowCongr
    (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M))
    (boundaryInclusionMfderiv x)

omit [FiniteDimensional ℝ E] in
@[simp] private lemma boundaryInclusionModelMfderiv_apply
    (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) (v : hI.boundaryE) :
    boundaryInclusionModelMfderiv x v =
      tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)
        (boundaryInclusionMfderiv x
          ((tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x).symm v)) := by
  rfl

omit [FiniteDimensional ℝ E] in
@[simp] lemma dincl_eq (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    (boundaryInclusionMfderiv x :
      TangentSpace hI.boundaryI x →L[ℝ] TangentSpace I (x : M)) =
      mfderiv hI.boundaryI I (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M) x := rfl

omit [FiniteDimensional ℝ E] in
private lemma boundaryInclusion_mdifferentiableAt (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    MDifferentiableAt hI.boundaryI I (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M) x :=
  (boundaryInclusion_contMDiff (I := I) (M := M)).mdifferentiableAt
    (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)

omit [FiniteDimensional ℝ E] in
theorem boundaryInclusionMfderiv_model_eq_fderiv (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    (tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x).arrowCongr
        (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M))
        (boundaryInclusionMfderiv x) =
      fderiv ℝ ((I : H → E) ∘ hI.inclH ∘ hI.boundaryI.symm)
        (extChartAt hI.boundaryI x x) := by
  have : Nonempty hI.boundaryH := ⟨chartAt hI.boundaryH x x⟩
  change boundaryInclusionModelMfderiv x = fderiv ℝ (Phi I) (extChartAt hI.boundaryI x x)
  unfold boundaryInclusionModelMfderiv boundaryInclusionMfderiv
  unfold tangentSpaceModelContinuousLinearEquiv
  rw [(boundaryInclusion_mdifferentiableAt (I := I) (M := M) x).mfderiv]
  have h_range : Set.range hI.boundaryI = Set.univ := hI.boundaryI.range_eq_univ
  rw [h_range, fderivWithin_univ]
  have h_chart_eq : chartAt hI.boundaryH x = DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.boundaryChart (I := I) x := by
    change DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.defaultBoundaryChart (I := I) x =
      DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.boundaryChart (I := I) x
    exact DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.defaultBoundaryChart_eq_boundaryChart (I := I) x
  have h_eq : (writtenInExtChartAt hI.boundaryI I x (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M))
      =ᶠ[𝓝 (extChartAt hI.boundaryI x x)] Phi I := by
    have h_target_mem : (extChartAt hI.boundaryI x).target ∈
        𝓝 (extChartAt hI.boundaryI x x) :=
      extChartAt_target_mem_nhds (I := hI.boundaryI) (M := DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) x
    filter_upwards [h_target_mem] with e he
    have he_target_chart : hI.boundaryI.symm e ∈ (chartAt hI.boundaryH x).target := by
      rw [extChartAt_target] at he
      exact he.1
    rw [h_chart_eq] at he_target_chart
    have h_extChart_symm_val :
        (((extChartAt hI.boundaryI x).symm e : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) : M) =
          (chartAt H (x : M)).symm (hI.inclH (hI.boundaryI.symm e)) := by
      change (((chartAt hI.boundaryH x).symm (hI.boundaryI.symm e) :
          DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) : M) = _
      rw [h_chart_eq]
      exact DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.boundaryChartInvFun_val_of_mem_target
        (I := I) x he_target_chart
    change writtenInExtChartAt hI.boundaryI I x (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M) e = Phi I e
    unfold writtenInExtChartAt
    simp only [Function.comp_apply]
    change extChartAt I (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M x)
        (((extChartAt hI.boundaryI x).symm e : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) : M) = Phi I e
    rw [h_extChart_symm_val]
    change I (chartAt H (x : M) ((chartAt H (x : M)).symm
      (hI.inclH (hI.boundaryI.symm e)))) = Phi I e
    rw [(chartAt H (x : M)).right_inv he_target_chart]
    rfl
  rw [Filter.EventuallyEq.fderiv_eq h_eq]
  ext v
  rfl

omit [FiniteDimensional ℝ E] in
private lemma fderiv_Phi_injective (e : hI.boundaryE) :
    Function.Injective (fderiv ℝ (Phi I) e) := by
  have h_proj_phi : hI.projE ∘ Phi I = id := projE_comp_Phi I
  have hPhi : ContDiff ℝ ∞ (Phi I) := Phi_contDiff I
  have hproj : ContDiff ℝ ∞ hI.projE := hI.projE_contDiff
  have hPhi_diff : Differentiable ℝ (Phi I) := hPhi.differentiable (by simp)
  have hproj_diff : Differentiable ℝ hI.projE := hproj.differentiable (by simp)
  have h_chain : fderiv ℝ (hI.projE ∘ Phi I) e =
      (fderiv ℝ hI.projE (Phi I e)).comp (fderiv ℝ (Phi I) e) :=
    fderiv_comp e (hproj_diff (Phi I e)) (hPhi_diff e)
  have h_id_eq : fderiv ℝ (hI.projE ∘ Phi I) e =
      ContinuousLinearMap.id ℝ hI.boundaryE := by
    rw [h_proj_phi]; exact fderiv_id
  have h_comp_id : (fderiv ℝ hI.projE (Phi I e)).comp (fderiv ℝ (Phi I) e) =
      ContinuousLinearMap.id ℝ hI.boundaryE := by
    rw [← h_chain, h_id_eq]
  intro v w hvw
  have h_apply :
      (fderiv ℝ hI.projE (Phi I e)).comp (fderiv ℝ (Phi I) e) v =
      (fderiv ℝ hI.projE (Phi I e)).comp (fderiv ℝ (Phi I) e) w := by
    simp [hvw]
  rw [h_comp_id] at h_apply
  simpa using h_apply

omit [FiniteDimensional ℝ E] in
lemma dincl_injective (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    Function.Injective (boundaryInclusionMfderiv x) := by
  by_cases hN : Nonempty hI.boundaryH
  · have := hN
    have h_model : Function.Injective (boundaryInclusionModelMfderiv x) := by
      change Function.Injective
        ((tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x).arrowCongr
          (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M))
          (boundaryInclusionMfderiv x))
      rw [boundaryInclusionMfderiv_model_eq_fderiv]
      exact fderiv_Phi_injective (extChartAt hI.boundaryI x x)
    intro v w hvw
    apply (tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x).injective
    apply h_model
    change tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)
        (boundaryInclusionMfderiv x v) =
      tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)
        (boundaryInclusionMfderiv x w)
    exact congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)) hvw
  · have : IsEmpty hI.boundaryH := not_nonempty_iff.mp hN
    have : IsEmpty (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :=
      DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.isEmpty_of_isEmpty_boundaryH (I := I)
    exact (IsEmpty.false x).elim


omit [FiniteDimensional ℝ E] hI in
@[simp] private lemma ambientMetricInnerModel_apply
    (g : SmoothRiemannianMetric I M) (x : M) (v w : E) :
    DifferentialGeometry.Geometry.Metric.PointwiseInner.modelInnerAt g x v w =
      g.inner x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm w) := by
  rfl

noncomputable def inducedMetricInnerModel
    (g : SmoothRiemannianMetric I M) (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    hI.boundaryE →L[ℝ] hI.boundaryE →L[ℝ] ℝ :=
  (DifferentialGeometry.Geometry.Metric.PointwiseInner.modelInnerAt g (x : M)).bilinearComp
    (boundaryInclusionModelMfderiv x) (boundaryInclusionModelMfderiv x)

omit [FiniteDimensional ℝ E] in
@[simp] private lemma inducedMetricInnerModel_apply_ambient
    (g : SmoothRiemannianMetric I M) (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
    (v w : hI.boundaryE) :
    inducedMetricInnerModel g x v w =
      g.inner (x : M)
        (boundaryInclusionMfderiv x
          ((tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x).symm v))
        (boundaryInclusionMfderiv x
          ((tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x).symm w)) := by
  rw [inducedMetricInnerModel, ContinuousLinearMap.bilinearComp_apply,
    ambientMetricInnerModel_apply, boundaryInclusionModelMfderiv_apply,
    boundaryInclusionModelMfderiv_apply]
  rw [(tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)).symm_apply_apply,
    (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)).symm_apply_apply]

noncomputable def inducedMetricInner
    (g : SmoothRiemannianMetric I M) (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    TangentSpace hI.boundaryI x →L[ℝ] TangentSpace hI.boundaryI x →L[ℝ] ℝ :=
  let e := tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x
  (e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))).symm
    (inducedMetricInnerModel g x)

omit [FiniteDimensional ℝ E] in
@[simp] lemma inducedMetricInner_apply
    (g : SmoothRiemannianMetric I M) (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
    (v w : TangentSpace hI.boundaryI x) :
    inducedMetricInner g x v w = g.inner (x : M) (boundaryInclusionMfderiv x v)
      (boundaryInclusionMfderiv x w) := by
  simp only [inducedMetricInner, ContinuousLinearEquiv.arrowCongr_symm,
    ContinuousLinearEquiv.arrowCongr_apply]
  simp only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply]
  rw [inducedMetricInnerModel_apply_ambient]
  rw [(tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x).symm_apply_apply,
    (tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x).symm_apply_apply]

omit [FiniteDimensional ℝ E] in
private lemma inducedMetricInnerModel_apply
    (g : SmoothRiemannianMetric I M) (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
    (v w : hI.boundaryE) :
    inducedMetricInnerModel g x v w =
      inducedMetricInner g x
        ((tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x).symm v)
        ((tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x).symm w) := by
  rw [inducedMetricInner_apply]
  rw [inducedMetricInnerModel_apply_ambient]

omit [FiniteDimensional ℝ E] in
lemma inducedMetricInner_symm
    (g : SmoothRiemannianMetric I M) (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
    (v w : TangentSpace hI.boundaryI x) :
    inducedMetricInner g x v w = inducedMetricInner g x w v := by
  rw [inducedMetricInner_apply, inducedMetricInner_apply]
  exact g.symm (x : M) (boundaryInclusionMfderiv x v) (boundaryInclusionMfderiv x w)

omit [FiniteDimensional ℝ E] in
lemma inducedMetricInner_pos
    (g : SmoothRiemannianMetric I M) (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
    (v : TangentSpace hI.boundaryI x) (hv : v ≠ 0) :
    0 < inducedMetricInner g x v v := by
  rw [inducedMetricInner_apply]
  apply g.pos (x : M) (boundaryInclusionMfderiv x v)
  intro h0
  apply hv
  have h_zero : (boundaryInclusionMfderiv x) (0 : TangentSpace hI.boundaryI x) = 0 := map_zero _
  exact dincl_injective (I := I) (M := M) x (h0.trans h_zero.symm)

omit [FiniteDimensional ℝ E] in
lemma inducedMetricInner_isVonNBounded
    (g : SmoothRiemannianMetric I M) (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    IsVonNBounded ℝ
      {v : TangentSpace hI.boundaryI x | inducedMetricInner g x v v < 1} := by
  have hc := (inducedMetricInnerModel g x).isCoercive_of_posDef
    (fun v hv => by
      rw [inducedMetricInnerModel_apply]
      apply inducedMetricInner_pos (I := I) (M := M) g x
      exact (tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x).symm.injective.ne hv)
  have h_model : IsVonNBounded ℝ
      {v : hI.boundaryE | inducedMetricInnerModel g x v v < 1} :=
    NormedSpace.isVonNBounded_of_isBounded ℝ
      ((hc.isBounded_le 1).subset (by
        intro v hv
        exact show inducedMetricInnerModel g x v v ≤ 1 from le_of_lt hv))
  let e := tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x
  have h_image := h_model.image e.symm.toContinuousLinearMap
  have h_set : e.symm.toContinuousLinearMap ''
        {v : hI.boundaryE | inducedMetricInnerModel g x v v < 1} =
      {v : TangentSpace hI.boundaryI x | inducedMetricInner g x v v < 1} := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      change inducedMetricInner g x (e.symm w) (e.symm w) < 1
      rw [← inducedMetricInnerModel_apply]
      exact hw
    · intro hv
      refine ⟨e v, ?_, e.symm_apply_apply v⟩
      change inducedMetricInnerModel g x (e v) (e v) < 1
      rw [inducedMetricInnerModel_apply]
      rw [e.symm_apply_apply]
      exact hv
  rwa [h_set] at h_image

private noncomputable def gInnerCharted
    (g : SmoothRiemannianMetric I M) (x₀ : M) (b : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀)
    ⟨b, g.inner b⟩).2

omit [FiniteDimensional ℝ E] hI in
private lemma gInnerCharted_contMDiffAt
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (gInnerCharted (I := I) (M := M) g x₀) x₀ := by
  have h_section : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) b (g.inner b)) :=
    g.contMDiff
  have h_x₀ : x₀ ∈ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x₀
  exact ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀).contMDiffAt_section_iff h_x₀).mp
    h_section.contMDiffAt

omit [FiniteDimensional ℝ E] in
private lemma gInnerCharted_along_inclusion_contMDiffAt
    (g : SmoothRiemannianMetric I M) (x₀ : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    ContMDiffAt hI.boundaryI 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M =>
        gInnerCharted (I := I) (M := M) g (x₀ : M) (b : M)) x₀ := by
  have h_inclusion_at : ContMDiffAt hI.boundaryI I ∞ (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M) x₀ :=
    boundaryInclusion_contMDiff.contMDiffAt
  have h_at : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (gInnerCharted (I := I) (M := M) g (x₀ : M)) (x₀ : M) :=
    gInnerCharted_contMDiffAt g (x₀ : M)
  exact h_at.comp x₀ h_inclusion_at

omit [FiniteDimensional ℝ E] hI in
private lemma gInnerCharted_eval
    (g : SmoothRiemannianMetric I M) (x₀ b : M)
    (hb : b ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (v w : E) :
    gInnerCharted (I := I) (M := M) g x₀ b v w =
      g.inner b
        ((trivializationAt E (TangentSpace I) x₀).symm b v)
        ((trivializationAt E (TangentSpace I) x₀).symm b w) := by
  change ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀)
      ⟨b, g.inner b⟩).2 v w = _
  rw [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ (𝕜 := ℝ) hb hb (Set.mem_univ _)]
  change (trivializationAt ℝ (Bundle.Trivial M ℝ) x₀).linearMapAt ℝ b _ = _
  change (Bundle.Trivial.trivialization M ℝ).linearMapAt ℝ b _ = _
  rw [Bundle.Trivial.linearMapAt_trivialization (𝕜 := ℝ) (B := M) (F := ℝ) b]
  rfl

omit [FiniteDimensional ℝ E] in
private lemma inducedMetricInner_chart_eval
    (g : SmoothRiemannianMetric I M) (x₀ : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
    (b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
    (hb_ambient : (b : M) ∈ (trivializationAt E (TangentSpace I) (x₀ : M)).baseSet)
    (hb_bdy : b ∈ (trivializationAt hI.boundaryE
        (TangentSpace hI.boundaryI) x₀).baseSet) (v w : hI.boundaryE) :
    ((trivializationAt (hI.boundaryE →L[ℝ] hI.boundaryE →L[ℝ] ℝ)
        (fun y : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M =>
          TangentSpace hI.boundaryI y →L[ℝ]
          TangentSpace hI.boundaryI y →L[ℝ] ℝ) x₀)
      ⟨b, inducedMetricInner g b⟩).2 v w =
    gInnerCharted (I := I) (M := M) g (x₀ : M) (b : M)
      ((trivializationAt E (TangentSpace I) (x₀ : M)).continuousLinearMapAt ℝ (b : M)
        (boundaryInclusionMfderiv b ((trivializationAt hI.boundaryE
          (TangentSpace hI.boundaryI) x₀).symm b v)))
      ((trivializationAt E (TangentSpace I) (x₀ : M)).continuousLinearMapAt ℝ (b : M)
        (boundaryInclusionMfderiv b ((trivializationAt hI.boundaryE
          (TangentSpace hI.boundaryI) x₀).symm b w))) := by
  rw [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ (𝕜 := ℝ) hb_bdy hb_bdy (Set.mem_univ _)]
  change (trivializationAt ℝ (Bundle.Trivial (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) ℝ) x₀).linearMapAt ℝ b _ = _
  change (Bundle.Trivial.trivialization (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) ℝ).linearMapAt ℝ b _ = _
  rw [Bundle.Trivial.linearMapAt_trivialization (𝕜 := ℝ) (B := DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) (F := ℝ) b]
  change inducedMetricInner g b _ _ = _
  rw [inducedMetricInner_apply]
  rw [gInnerCharted_eval g (x₀ : M) (b : M) hb_ambient]
  have hM_v : (trivializationAt E (TangentSpace I) (x₀ : M)).symm (b : M)
        ((trivializationAt E (TangentSpace I) (x₀ : M)).continuousLinearMapAt ℝ (b : M)
          (boundaryInclusionMfderiv b ((trivializationAt hI.boundaryE
            (TangentSpace hI.boundaryI) x₀).symm b v)))
      = boundaryInclusionMfderiv b ((trivializationAt hI.boundaryE
            (TangentSpace hI.boundaryI) x₀).symm b v) := by
    rw [← (trivializationAt E (TangentSpace I) (x₀ : M)).symmL_apply
      (R := ℝ) hb_ambient]
    exact (trivializationAt E (TangentSpace I) (x₀ : M)).symmL_continuousLinearMapAt
      (R := ℝ) hb_ambient (boundaryInclusionMfderiv b ((trivializationAt hI.boundaryE
        (TangentSpace hI.boundaryI) x₀).symm b v))
  have hM_w : (trivializationAt E (TangentSpace I) (x₀ : M)).symm (b : M)
        ((trivializationAt E (TangentSpace I) (x₀ : M)).continuousLinearMapAt ℝ (b : M)
          (boundaryInclusionMfderiv b ((trivializationAt hI.boundaryE
            (TangentSpace hI.boundaryI) x₀).symm b w)))
      = boundaryInclusionMfderiv b ((trivializationAt hI.boundaryE
            (TangentSpace hI.boundaryI) x₀).symm b w) := by
    rw [← (trivializationAt E (TangentSpace I) (x₀ : M)).symmL_apply
      (R := ℝ) hb_ambient]
    exact (trivializationAt E (TangentSpace I) (x₀ : M)).symmL_continuousLinearMapAt
      (R := ℝ) hb_ambient (boundaryInclusionMfderiv b ((trivializationAt hI.boundaryE
        (TangentSpace hI.boundaryI) x₀).symm b w))
  rw [hM_v, hM_w]

omit [FiniteDimensional ℝ E] in
private lemma dincl_chart_conjugated_contMDiffAt
    (x₀ : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    ContMDiffAt hI.boundaryI 𝓘(ℝ, hI.boundaryE →L[ℝ] E) ∞
      (fun b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M =>
        ((trivializationAt E (TangentSpace I) (x₀ : M)).continuousLinearMapAt ℝ (b : M)).comp
          ((boundaryInclusionMfderiv b).comp
            ((trivializationAt hI.boundaryE
                (TangentSpace hI.boundaryI) x₀).symmL ℝ b))) x₀ := by
  have h_inclusion_at : ContMDiffAt hI.boundaryI I ∞ (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M) x₀ :=
    boundaryInclusion_contMDiff.contMDiffAt
  have h_mfderiv : ContMDiffAt hI.boundaryI 𝓘(ℝ, hI.boundaryE →L[ℝ] E) ∞
      (inTangentCoordinates hI.boundaryI I id (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M)
        (mfderiv hI.boundaryI I (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M)) x₀) x₀ := by
    have h_top_add : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
      have h_eq : (∞ : WithTop ℕ∞) + 1 = (∞ : WithTop ℕ∞) := by
        rfl
      rw [h_eq]
    exact h_inclusion_at.mfderiv_const h_top_add
  have h_nhds : ∀ᶠ b in 𝓝 x₀,
      inTangentCoordinates hI.boundaryI I id (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M)
        (mfderiv hI.boundaryI I (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M)) x₀ b
      = ((trivializationAt E (TangentSpace I) (x₀ : M)).continuousLinearMapAt ℝ (b : M)).comp
        ((boundaryInclusionMfderiv b).comp
          ((trivializationAt hI.boundaryE
              (TangentSpace hI.boundaryI) x₀).symmL ℝ b)) := by
    have h_nhds_amb : ∀ᶠ b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M in 𝓝 x₀,
        (b : M) ∈ (chartAt H (x₀ : M)).source := by
      have h_open : IsOpen ((chartAt H (x₀ : M)).source) := (chartAt H (x₀ : M)).open_source
      have h_x₀_in : (x₀ : M) ∈ (chartAt H (x₀ : M)).source := mem_chart_source H _
      have h_continuous : Continuous (Subtype.val :
          {x : M // x ∈ I.boundary M} → M) := continuous_subtype_val
      have h_continuous_b : Continuous (fun b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M => (b : M)) :=
        continuous_subtype_val
      exact (h_continuous_b.continuousAt.preimage_mem_nhds (h_open.mem_nhds h_x₀_in))
    have h_nhds_bdy : ∀ᶠ b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M in 𝓝 x₀,
        b ∈ (chartAt hI.boundaryH x₀).source := by
      exact (chartAt hI.boundaryH x₀).open_source.mem_nhds (mem_chart_source _ _)
    filter_upwards [h_nhds_amb, h_nhds_bdy] with b h_amb h_bdy
    have h_inT := inTangentCoordinates_eq_mfderiv_comp
      (I := hI.boundaryI) (I' := I) (𝕜 := ℝ)
      (f := id) (g := DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M)
      (ϕ := mfderiv hI.boundaryI I (DifferentialGeometry.Geometry.Boundary.Manifold.boundaryInclusion I M)) (x₀ := x₀) (x := b)
      (hx := h_bdy) (hy := h_amb)
    have h_clmAt_eq : (trivializationAt E (TangentSpace I) (x₀ : M)).continuousLinearMapAt ℝ (b : M)
        = mfderiv I 𝓘(ℝ, E) (extChartAt I (x₀ : M)) (b : M) :=
      TangentBundle.continuousLinearMapAt_trivializationAt h_amb
    have h_symmL_eq : (trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) x₀).symmL ℝ b
        = mfderivWithin 𝓘(ℝ, hI.boundaryE) hI.boundaryI (extChartAt hI.boundaryI x₀).symm
            (Set.range hI.boundaryI) (extChartAt hI.boundaryI x₀ b) :=
      TangentBundle.symmL_trivializationAt h_bdy
    rw [h_inT]
    change _ = ((trivializationAt E (TangentSpace I) (x₀ : M)).continuousLinearMapAt ℝ (b : M)).comp
        ((boundaryInclusionMfderiv b).comp ((trivializationAt hI.boundaryE
              (TangentSpace hI.boundaryI) x₀).symmL ℝ b))
    rw [h_clmAt_eq, h_symmL_eq]
    rfl
  exact h_mfderiv.congr_of_eventuallyEq h_nhds

omit [FiniteDimensional ℝ E] in
theorem inducedMetricInner_contMDiff
    (g : SmoothRiemannianMetric I M) :
    ContMDiff hI.boundaryI
      (hI.boundaryI.prod 𝓘(ℝ, hI.boundaryE →L[ℝ] hI.boundaryE →L[ℝ] ℝ)) ∞
      (fun b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M =>
        TotalSpace.mk' (hI.boundaryE →L[ℝ] hI.boundaryE →L[ℝ] ℝ)
          (E := fun y : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M =>
            TangentSpace hI.boundaryI y →L[ℝ] TangentSpace hI.boundaryI y →L[ℝ] ℝ)
          b (inducedMetricInner g b)) := by
  by_cases hN : Nonempty hI.boundaryH
  · have := hN
    intro x₀
    rw [(trivializationAt (hI.boundaryE →L[ℝ] hI.boundaryE →L[ℝ] ℝ)
      (fun y : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M =>
        TangentSpace hI.boundaryI y →L[ℝ] TangentSpace hI.boundaryI y →L[ℝ] ℝ) x₀).contMDiffAt_section_iff
      (FiberBundle.mem_baseSet_trivializationAt' x₀)]
    have h_gInner_at : ContMDiffAt hI.boundaryI 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M =>
          gInnerCharted (I := I) (M := M) g (x₀ : M) (b : M)) x₀ :=
      gInnerCharted_along_inclusion_contMDiffAt g x₀
    have h_L_at : ContMDiffAt hI.boundaryI 𝓘(ℝ, hI.boundaryE →L[ℝ] E) ∞
        (fun b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M =>
          ((trivializationAt E (TangentSpace I) (x₀ : M)).continuousLinearMapAt ℝ (b : M)).comp
            ((boundaryInclusionMfderiv b).comp
              ((trivializationAt hI.boundaryE
                  (TangentSpace hI.boundaryI) x₀).symmL ℝ b))) x₀ :=
      dincl_chart_conjugated_contMDiffAt x₀
    have h_bilinearComp : ContMDiffAt hI.boundaryI 𝓘(ℝ, hI.boundaryE →L[ℝ] hI.boundaryE →L[ℝ] ℝ) ∞
        (fun b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M =>
          (gInnerCharted (I := I) (M := M) g (x₀ : M) (b : M)).bilinearComp
            (((trivializationAt E (TangentSpace I) (x₀ : M)).continuousLinearMapAt ℝ (b : M)).comp
              ((boundaryInclusionMfderiv b).comp
                ((trivializationAt hI.boundaryE
                    (TangentSpace hI.boundaryI) x₀).symmL ℝ b)))
            (((trivializationAt E (TangentSpace I) (x₀ : M)).continuousLinearMapAt ℝ (b : M)).comp
              ((boundaryInclusionMfderiv b).comp
                ((trivializationAt hI.boundaryE
                    (TangentSpace hI.boundaryI) x₀).symmL ℝ b)))) x₀ := by
      let ψ := fun b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M =>
        gInnerCharted (I := I) (M := M) g (x₀ : M) (b : M)
      let L := fun b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M =>
        ((trivializationAt E (TangentSpace I) (x₀ : M)).continuousLinearMapAt ℝ (b : M)).comp
          ((boundaryInclusionMfderiv b).comp
            ((trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) x₀).symmL ℝ b))
      let precomp : (hI.boundaryE →L[ℝ] E) →L[ℝ]
          ((E →L[ℝ] ℝ) →L[ℝ] hI.boundaryE →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ hI.boundaryE E ℝ).flip
      have h_precomp : ContMDiffAt hI.boundaryI
          𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] hI.boundaryE →L[ℝ] ℝ) ∞
          (fun b => precomp (L b)) x₀ :=
        precomp.contMDiffAt.comp x₀ h_L_at
      have h_right : ContMDiffAt hI.boundaryI
          𝓘(ℝ, E →L[ℝ] hI.boundaryE →L[ℝ] ℝ) ∞
          (fun b => (precomp (L b)).comp (ψ b)) x₀ :=
        h_precomp.clm_comp h_gInner_at
      apply (h_right.clm_comp h_L_at).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun b => by
        ext v w
        rfl
    refine h_bilinearComp.congr_of_eventuallyEq ?_
    have h_nhds_amb : ∀ᶠ b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M in 𝓝 x₀,
        (b : M) ∈ (trivializationAt E (TangentSpace I) (x₀ : M)).baseSet := by
      have h_open : IsOpen ((trivializationAt E (TangentSpace I) (x₀ : M)).baseSet) :=
        (trivializationAt E (TangentSpace I) (x₀ : M)).open_baseSet
      have h_x₀_in : (x₀ : M) ∈ (trivializationAt E (TangentSpace I) (x₀ : M)).baseSet :=
        FiberBundle.mem_baseSet_trivializationAt' (x₀ : M)
      have h_continuous : Continuous (fun b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M => (b : M)) :=
        continuous_subtype_val
      exact (h_continuous.continuousAt.preimage_mem_nhds (h_open.mem_nhds h_x₀_in))
    have h_nhds_bdy : ∀ᶠ b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M in 𝓝 x₀,
        b ∈ (trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) x₀).baseSet := by
      have h_open : IsOpen ((trivializationAt hI.boundaryE
        (TangentSpace hI.boundaryI) x₀).baseSet) :=
        (trivializationAt hI.boundaryE (TangentSpace hI.boundaryI) x₀).open_baseSet
      have h_x₀_in : x₀ ∈ (trivializationAt hI.boundaryE
        (TangentSpace hI.boundaryI) x₀).baseSet :=
        FiberBundle.mem_baseSet_trivializationAt' x₀
      exact h_open.mem_nhds h_x₀_in
    filter_upwards [h_nhds_amb, h_nhds_bdy] with b hb_amb hb_bdy
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    rw [ContinuousLinearMap.bilinearComp_apply]
    rw [inducedMetricInner_chart_eval g x₀ b hb_amb hb_bdy v w]
    change _ = (gInnerCharted (I := I) (M := M) g (x₀ : M) (b : M))
      ((trivializationAt E (TangentSpace I) (x₀ : M)).continuousLinearMapAt ℝ (b : M)
        (boundaryInclusionMfderiv b
          ((trivializationAt hI.boundaryE
            (TangentSpace hI.boundaryI) x₀).symmL ℝ b v)))
      ((trivializationAt E (TangentSpace I) (x₀ : M)).continuousLinearMapAt ℝ (b : M)
        (boundaryInclusionMfderiv b
          ((trivializationAt hI.boundaryE
            (TangentSpace hI.boundaryI) x₀).symmL ℝ b w)))
    rw [(trivializationAt hI.boundaryE
      (TangentSpace hI.boundaryI) x₀).symmL_apply (R := ℝ) hb_bdy]
    rw [(trivializationAt hI.boundaryE
      (TangentSpace hI.boundaryI) x₀).symmL_apply (R := ℝ) hb_bdy]
  · have : IsEmpty hI.boundaryH := not_nonempty_iff.mp hN
    have : IsEmpty (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :=
      DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold.isEmpty_of_isEmpty_boundaryH (I := I)
    intro x; exact (IsEmpty.false x).elim

noncomputable def inducedMetric
    (g : SmoothRiemannianMetric I M) :
    SmoothRiemannianMetric hI.boundaryI (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) where
  inner := inducedMetricInner g
  symm := inducedMetricInner_symm g
  pos := inducedMetricInner_pos g
  isVonNBounded := inducedMetricInner_isVonNBounded g
  contMDiff := inducedMetricInner_contMDiff g

omit [FiniteDimensional ℝ E] in
@[simp] lemma inducedMetric_inner
    (g : SmoothRiemannianMetric I M) (b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M) :
    (inducedMetric g).inner b = inducedMetricInner g b := rfl

omit [FiniteDimensional ℝ E] in
lemma inducedMetric_inner_apply
    (g : SmoothRiemannianMetric I M) (b : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
    (v w : TangentSpace hI.boundaryI b) :
    (inducedMetric g).inner b v w = g.inner (b : M) (boundaryInclusionMfderiv b v)
      (boundaryInclusionMfderiv b w) :=
  inducedMetricInner_apply g b v w




end DifferentialGeometry.Geometry.Boundary.Metric
