module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

open DifferentialGeometry.Analysis.Multilinear.Curry
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


noncomputable def trilinFormToModel (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (B : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => F) ℝ := by
  letI : NormedAddCommGroup (F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => F) ℝ).symm
    (((ContinuousLinearEquiv.refl ℝ F).arrowCongr
      (biForm₂ToModelₗᵢ F).toContinuousLinearEquiv) B)

private theorem trilinFormToModel_apply (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) (v : Fin 3 → F) :
    trilinFormToModel F B v = B (v 0) (v 1) (v 2) := by
  classical
  let : NormedAddCommGroup (F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => F) ℝ).symm
      (((ContinuousLinearEquiv.refl ℝ F).arrowCongr
          (biForm₂ToModelₗᵢ F).toContinuousLinearEquiv) B) v =
    B (v 0) (v 1) (v 2)
  rw [continuousMultilinearCurryLeftEquiv_symm_apply,
    ContinuousLinearEquiv.arrowCongr_apply]
  simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [show ((biForm₂ToModelₗᵢ F) (B (v 0)) :
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 => F) ℝ)
      = biForm₂ToModel F (B (v 0)) from rfl]
  rw [biForm₂ToModel_apply]
  rfl

noncomputable def metricConnectionDifferenceLoweredTrilin (gm gA gB : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (TangentSpace I x) (TangentSpace I x)
      (TangentSpace I x →L[ℝ] ℝ) (gm.inner x)).comp
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem metricConnectionDifferenceLoweredTrilin_apply (gm gA gB : SmoothRiemannianMetric I M) (x : M)
    (a b c : TangentSpace I x) :
    metricConnectionDifferenceLoweredTrilin (I := I) gm gA gB x a b c =
      gm.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x a b) c := by
  rw [metricConnectionDifferenceLoweredTrilin]
  rfl

noncomputable def metricConnectionDifferenceLoweredFib (gm gA gB : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x :=
  (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceFiberContinuousLinearEquiv
    (I := I) 3 x).symm
    (trilinFormToModel (TangentSpace I x) (metricConnectionDifferenceLoweredTrilin (I := I) gm gA gB x))

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem metricConnectionDifferenceLoweredFib_toModel (gm gA gB : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 3 → E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (metricConnectionDifferenceLoweredFib (I := I) gm gA gB x) v =
      gm.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2)) := by
  rw [metricConnectionDifferenceLoweredFib,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_apply_model_vector]
  change (trilinFormToModel (TangentSpace I x))
      (metricConnectionDifferenceLoweredTrilin (I := I) gm gA gB x)
        (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)) = _
  rw [trilinFormToModel_apply, metricConnectionDifferenceLoweredTrilin_apply]

noncomputable def ccBilinConnectionDifferenceLoweredTrilin (g₀ : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g₀ 0 2) (gA gB : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (TangentSpace I x) (TangentSpace I x)
      (TangentSpace I x →L[ℝ] ℝ) (ccTensorBilinSymm (I := I) g₀ V x)).comp
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem ccBilinConnectionDifferenceLoweredTrilin_apply (g₀ : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g₀ 0 2) (gA gB : SmoothRiemannianMetric I M) (x : M)
    (a b c : TangentSpace I x) :
    ccBilinConnectionDifferenceLoweredTrilin (I := I) g₀ V gA gB x a b c =
      ccTensorBilinSymm (I := I) g₀ V x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x a b) c := by
  rw [ccBilinConnectionDifferenceLoweredTrilin]
  rfl

noncomputable def ccBilinConnectionDifferenceLoweredFib (g₀ : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g₀ 0 2) (gA gB : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x :=
  (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceFiberContinuousLinearEquiv
    (I := I) 3 x).symm
    (trilinFormToModel (TangentSpace I x) (ccBilinConnectionDifferenceLoweredTrilin (I := I) g₀ V gA gB x))

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem ccBilinConnectionDifferenceLoweredFib_toModel (g₀ : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g₀ 0 2) (gA gB : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 3 → E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (ccBilinConnectionDifferenceLoweredFib (I := I) g₀ V gA gB x) v =
      ccTensorBilinSymm (I := I) g₀ V x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2)) := by
  rw [ccBilinConnectionDifferenceLoweredFib,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_apply_model_vector]
  change (trilinFormToModel (TangentSpace I x))
      (ccBilinConnectionDifferenceLoweredTrilin (I := I) g₀ V gA gB x)
        (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)) = _
  rw [trilinFormToModel_apply, ccBilinConnectionDifferenceLoweredTrilin_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem trilinKernel_section_contMDiff
    (K : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hK : ∀ (Y0 Y1 Y2 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x₀ : M),
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x : M => K x (Y0 x) (Y1 x) (Y2 x)) x₀) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) x
        ((DifferentialGeometry.Geometry.TensorField.tensor0SSpaceFiberContinuousLinearEquiv
          (I := I) 3 x).symm
          (trilinFormToModel (TangentSpace I x) (K x)))) := by
  classical
  refine (DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
    (fun x : M => ((DifferentialGeometry.Geometry.TensorField.tensor0SSpaceFiberContinuousLinearEquiv
        (I := I) 3 x).symm (trilinFormToModel (TangentSpace I x) (K x)) :
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x))).mpr ?_
  intro σ x₀
  set b := Module.finBasis ℝ E with hb
  set e₁ := trivializationAt E (TangentSpace I : M → Type _) x₀ with he₁def
  have he₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hframe := e₁.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
  obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e₁.open_baseSet he₁
  refine (hK (Y (σ 0)) (Y (σ 1)) (Y (σ 2)) x₀).congr_of_eventuallyEq ?_
  have h_base₁ : ∀ᶠ x in 𝓝 x₀, x ∈ e₁.baseSet := e₁.open_baseSet.mem_nhds he₁
  filter_upwards [h_base₁, hY] with x hx₁ hYx
  rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.continuousMultilinearMap_basis_repr]
  have hframe0 : e₁.symmL ℝ x (b (σ 0)) = (Y (σ 0)) x := by
    rw [hYx (σ 0), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
    rw [Trivialization.basisAt, Module.Basis.map_apply, e₁.symmL_apply hx₁]
    rfl
  have hframe1 : e₁.symmL ℝ x (b (σ 1)) = (Y (σ 1)) x := by
    rw [hYx (σ 1), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
    rw [Trivialization.basisAt, Module.Basis.map_apply, e₁.symmL_apply hx₁]
    rfl
  have hframe2 : e₁.symmL ℝ x (b (σ 2)) = (Y (σ 2)) x := by
    rw [hYx (σ 2), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
    rw [Trivialization.basisAt, Module.Basis.map_apply, e₁.symmL_apply hx₁]
    rfl
  change (trilinFormToModel (TangentSpace I x) (K x))
      (fun j : Fin 3 => e₁.symmL ℝ x (b (σ j))) = _
  rw [trilinFormToModel_apply]
  rw [hframe0, hframe1, hframe2]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem metricConnectionDifferenceLoweredFib_contMDiff (gm gA gB : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) x
        (metricConnectionDifferenceLoweredFib (I := I) gm gA gB x)) := by
  refine trilinKernel_section_contMDiff (I := I)
    (K := fun x => metricConnectionDifferenceLoweredTrilin (I := I) gm gA gB x) ?_
  intro Y0 Y1 Y2 x₀
  have hconn : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (Y0 x) (Y1 x))) :=
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_contMDiff (I := I) gA gB Y0.contMDiff Y1.contMDiff
  have hscalar : ContMDiff I 𝓘(ℝ) ∞
      (fun x : M => gm.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (Y0 x) (Y1 x)) (Y2 x)) :=
    contMDiff_g_inner_of_smooth_sections (I := I) gm
      ⟨fun x => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (Y0 x) (Y1 x), hconn⟩ Y2
  refine (hscalar.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards with x
  rw [metricConnectionDifferenceLoweredTrilin_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ccBilinConnectionDifferenceLoweredFib_contMDiff (g₀ : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g₀ 0 2) (gA gB : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) x
        (ccBilinConnectionDifferenceLoweredFib (I := I) g₀ V gA gB x)) := by
  refine trilinKernel_section_contMDiff (I := I)
    (K := fun x => ccBilinConnectionDifferenceLoweredTrilin (I := I) g₀ V gA gB x) ?_
  intro Y0 Y1 Y2 x₀
  have hconn : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (Y0 x) (Y1 x))) :=
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_contMDiff (I := I) gA gB Y0.contMDiff Y1.contMDiff
  have h_total : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x : M => (⟨x, ccTensorBilinSymm (I := I) g₀ V x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (Y0 x) (Y1 x)) (Y2 x)⟩ :
          TotalSpace ℝ (Bundle.Trivial M ℝ))) x₀ :=
    (ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ) (b := id)
      (ccTensorBilinSymm_contMDiff (I := I) g₀ V).contMDiffOn hconn.contMDiffOn
      Y2.contMDiff.contMDiffOn x₀ (mem_univ x₀)).contMDiffAt univ_mem
  rw [Bundle.contMDiffAt_totalSpace_iff] at h_total
  refine (h_total.2).congr_of_eventuallyEq ?_
  filter_upwards with x
  rw [ccBilinConnectionDifferenceLoweredTrilin_apply]
  rfl




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference
