module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Iterates
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.HomTensor.SectionCalculus
public import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.TensorMultilinear

private lemma exists_bilinear_scalarization
    {U W : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] [ContinuousSMul ℝ U] [T2Space U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    (P : U →L[ℝ] U →L[ℝ] W) (q : W →ₗ[ℝ] ℝ) :
    ∃ Hb : U →L[ℝ] U →L[ℝ] ℝ, ∀ u w, Hb u w = q (P u w) := by
  let Hb : U →L[ℝ] U →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u => LinearMap.toContinuousLinearMap (q.comp (P u).toLinearMap)
        map_add' := fun u u' => by
          refine ContinuousLinearMap.ext (fun w => ?_)
          change q (P (u + u') w) = q (P u w) + q (P u' w)
          rw [map_add P, add_apply, map_add q]
        map_smul' := fun c u => by
          refine ContinuousLinearMap.ext (fun w => ?_)
          change q (P (c • u) w) = c • q (P u w)
          rw [map_smul P, smul_apply, map_smul q] }
  exact ⟨Hb, fun _ _ => rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

noncomputable def metricDoubleTraceFib (g : SmoothRiemannianMetric I M) (r t : ℕ) (x : M) :
    TensorRSSpace r (t + 2) I x →L[ℝ] TensorRSSpace r t I x :=
  haveI : FiniteDimensional ℝ (TensorRSSpace r (t + 2) I x) :=
    tensorRSSpaceFiniteDimensional (I := I) (M := M)
  haveI : T2Space (TensorRSSpace r (t + 2) I x) := tensorRSSpaceT2 (I := I) (M := M)
  haveI : T2Space (TensorRSSpace r t I x) := tensorRSSpaceT2 (I := I) (M := M)
  LinearMap.toContinuousLinearMap
    { toFun := fun V =>
        ∑ i : Fin (Module.finrank ℝ E),
          curryLastTwoTensorSlots (I := I) (M := M) r t x V
            (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x)
      map_add' := fun V V' => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [twoSlotPeel_add, add_apply, add_apply]
      map_smul' := fun c V => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [twoSlotPeel_smul, smul_apply, smul_apply] }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
lemma metricDoubleTraceFib_apply (g : SmoothRiemannianMetric I M) (r t : ℕ) (x : M)
    (V : TensorRSSpace r (t + 2) I x) :
    metricDoubleTraceFib (I := I) (M := M) g r t x V =
      ∑ i : Fin (Module.finrank ℝ E),
        curryLastTwoTensorSlots (I := I) (M := M) r t x V
          (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x) := by
  have : FiniteDimensional ℝ (TensorRSSpace r (t + 2) I x) :=
    tensorRSSpaceFiniteDimensional (I := I) (M := M)
  have : T2Space (TensorRSSpace r (t + 2) I x) := tensorRSSpaceT2 (I := I) (M := M)
  have : T2Space (TensorRSSpace r t I x) := tensorRSSpaceT2 (I := I) (M := M)
  rw [metricDoubleTraceFib, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

private noncomputable def metricDoubleTraceFibFixedFrame (r t : ℕ)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b) (x : M) :
    TensorRSSpace r (t + 2) I x →L[ℝ] TensorRSSpace r t I x :=
  haveI : FiniteDimensional ℝ (TensorRSSpace r (t + 2) I x) :=
    tensorRSSpaceFiniteDimensional (I := I) (M := M)
  haveI : T2Space (TensorRSSpace r (t + 2) I x) := tensorRSSpaceT2 (I := I) (M := M)
  haveI : T2Space (TensorRSSpace r t I x) := tensorRSSpaceT2 (I := I) (M := M)
  LinearMap.toContinuousLinearMap
    { toFun := fun V =>
        ∑ i : Fin (Module.finrank ℝ E),
          curryLastTwoTensorSlots (I := I) (M := M) r t x V (B i x) (B i x)
      map_add' := fun V V' => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [twoSlotPeel_add, add_apply, add_apply]
      map_smul' := fun c V => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [twoSlotPeel_smul, smul_apply, smul_apply] }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private lemma metricDoubleTraceFibFixedFrame_apply (r t : ℕ)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b) (x : M)
    (V : TensorRSSpace r (t + 2) I x) :
    metricDoubleTraceFibFixedFrame (I := I) (M := M) r t B x V =
      ∑ i : Fin (Module.finrank ℝ E),
        curryLastTwoTensorSlots (I := I) (M := M) r t x V (B i x) (B i x) := by
  have : FiniteDimensional ℝ (TensorRSSpace r (t + 2) I x) :=
    tensorRSSpaceFiniteDimensional (I := I) (M := M)
  have : T2Space (TensorRSSpace r (t + 2) I x) := tensorRSSpaceT2 (I := I) (M := M)
  have : T2Space (TensorRSSpace r t I x) := tensorRSSpaceT2 (I := I) (M := M)
  rw [metricDoubleTraceFibFixedFrame, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private lemma metricDoubleTraceFib_eq_fixedFrame_moving (g : SmoothRiemannianMetric I M) (r t : ℕ)
    (x : M) :
    metricDoubleTraceFib (I := I) (M := M) g r t x =
      metricDoubleTraceFibFixedFrame (I := I) (M := M) r t (smoothOrthoFrame (I := I) g x) x := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    in
private theorem metricDoubleTraceFibFixedFrame_contMDiff (r t : ℕ)
    {B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b}
    (hB : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (B i))) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)
        (E := fun z : M => TensorRSSpace r (t + 2) I z →L[ℝ] TensorRSSpace r t I z) x
        (metricDoubleTraceFibFixedFrame (I := I) (M := M) r t B x)) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (V₁ := fun z : M => TensorRSSpace r (t + 2) I z)
    (V₂ := fun z : M => TensorRSSpace r t I z)
    (φ := fun x => metricDoubleTraceFibFixedFrame (I := I) (M := M) r t B x)
  intro Z
  have hsum : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r t ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r t ℝ E)
        (E := fun z : M => TensorRSSpace r t I z) x
        (∑ i : Fin (Module.finrank ℝ E),
          curryLastTwoTensorSlots (I := I) (M := M) r t x (Z x) (B i x) (B i x))) := by
    refine ContMDiff.sum_section (s := Finset.univ) (fun i _ => ?_)
    have hA :=
      (covGradBundleEquiv_symm_contMDiff_totalSpace (I := I) (M := M) r (t + 1)).comp Z.contMDiff
    have h1 :=
      ContMDiff.clm_bundle_apply (b := id) hA (hB i)
    have h2 :=
      (covGradBundleEquiv_symm_contMDiff_totalSpace (I := I) (M := M) r t).comp h1
    have h3 :=
      ContMDiff.clm_bundle_apply (b := id) h2 (hB i)
    refine h3.congr ?_
    intro x
    rfl
  refine hsum.congr ?_
  intro x
  exact congrArg (TotalSpace.mk' (TensorRSModel r t ℝ E)
    (E := fun z : M => TensorRSSpace r t I z) x)
    (metricDoubleTraceFibFixedFrame_apply (I := I) (M := M) r t B x (Z x)).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private theorem metricDoubleTraceFibFixedFrame_frame_independent (g : SmoothRiemannianMetric I M)
    (r t : ℕ)
    {B C : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b} (y : M)
    (hB_orth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner y (B i y) (B j y) = if i = j then (1 : ℝ) else 0)
    (hC_orth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner y (C i y) (C j y) = if i = j then (1 : ℝ) else 0) :
    metricDoubleTraceFibFixedFrame (I := I) (M := M) r t B y =
      metricDoubleTraceFibFixedFrame (I := I) (M := M) r t C y := by
  classical
  refine ContinuousLinearMap.ext (fun V => ?_)
  apply tensorRS_eq_of_eval_eq (I := I) (M := M)
  intro D m
  have : T2Space (TangentSpace I y) := tangentSpaceT2 (I := I) (M := M)
  have : FiniteDimensional ℝ (TangentSpace I y) :=
    tangentSpaceFiniteDimensional (I := I) (M := M)
  let P : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TensorRSSpace r t I y :=
    curryLastTwoTensorSlots (I := I) (M := M) r t y V
  let evalAt : TensorRSSpace r t I y →ₗ[ℝ] ℝ :=
    { toFun := fun T => Tensor0SSpace.eval
        ((show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace t I y from T) D) m
      map_add' := fun T T' => by
        rw [add_apply, Tensor0SSpace.eval_add]
      map_smul' := fun c T => by
        rw [smul_apply, Tensor0SSpace.eval_smul]
        rfl }
  obtain ⟨Hb, hHb⟩ := exists_bilinear_scalarization P evalAt
  change evalAt (metricDoubleTraceFibFixedFrame (I := I) (M := M) r t B y V) =
    evalAt (metricDoubleTraceFibFixedFrame (I := I) (M := M) r t C y V)
  rw [metricDoubleTraceFibFixedFrame_apply, metricDoubleTraceFibFixedFrame_apply]
  simp only [map_sum]
  change (∑ i : Fin (Module.finrank ℝ E), evalAt (P (B i y) (B i y))) =
    ∑ i : Fin (Module.finrank ℝ E), evalAt (P (C i y) (C i y))
  simp only [← hHb]
  exact (orthonormal_basis_bilin_trace (I := I) (M := M) g (x := y) Hb
    (fun i => B i y) hB_orth).trans
    (orthonormal_basis_bilin_trace (I := I) (M := M) g (x := y) Hb
      (fun i => C i y) hC_orth).symm

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    in
private lemma metricDoubleTraceFib_eq_fixedFrame_smoothOrthoFrame_on_neighborhood
    (g : SmoothRiemannianMetric I M) (r t : ℕ) (x₀ : M)
    {y : M} (hy : y ∈ smoothOrthoFrameNeighborhood (I := I) (M := M) x₀) :
    metricDoubleTraceFib (I := I) (M := M) g r t y =
      metricDoubleTraceFibFixedFrame (I := I) (M := M) r t (smoothOrthoFrame (I := I) g x₀) y := by
  rw [metricDoubleTraceFib_eq_fixedFrame_moving]
  exact metricDoubleTraceFibFixedFrame_frame_independent (I := I) (M := M) g r t y
    (fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g y i j)
    (fun i j => smoothOrthoFrame_orthonormal (I := I) g x₀ hy i j)

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [T2Space M] in
private lemma metricDoubleTraceFib_eventuallyEq_fixedFrame
    (g : SmoothRiemannianMetric I M) (r t : ℕ) (x₀ : M) :
    (fun x : M => TotalSpace.mk'
        (TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)
        (E := fun z : M => TensorRSSpace r (t + 2) I z →L[ℝ] TensorRSSpace r t I z) x
        (metricDoubleTraceFib (I := I) (M := M) g r t x)) =ᶠ[𝓝 x₀]
      (fun x : M => TotalSpace.mk'
        (TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)
        (E := fun z : M => TensorRSSpace r (t + 2) I z →L[ℝ] TensorRSSpace r t I z) x
        (metricDoubleTraceFibFixedFrame (I := I) (M := M) r t
          (smoothOrthoFrame (I := I) g x₀) x)) := by
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x₀] with y hy
  exact congrArg (TotalSpace.mk' (TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)
    (E := fun z : M => TensorRSSpace r (t + 2) I z →L[ℝ] TensorRSSpace r t I z) y)
    (metricDoubleTraceFib_eq_fixedFrame_smoothOrthoFrame_on_neighborhood (I := I) (M := M) g r t x₀ hy)

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
  private theorem metricDoubleTraceFib_contMDiffAt
    (g : SmoothRiemannianMetric I M) (r t : ℕ) (x₀ : M) :
    ContMDiffAt I
      (I.prod 𝓘(ℝ, TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)) ∞
      (fun x : M => TotalSpace.mk'
        (TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)
        (E := fun z : M => TensorRSSpace r (t + 2) I z →L[ℝ] TensorRSSpace r t I z) x
      (metricDoubleTraceFib (I := I) (M := M) g r t x)) x₀ := by
  have h_fixed_at :=
    metricDoubleTraceFibFixedFrame_contMDiff (I := I) (M := M) r t
      (fun i => smoothOrthoFrame_smooth (I := I) g x₀ i) x₀
  exact h_fixed_at.congr_of_eventuallyEq
    (metricDoubleTraceFib_eventuallyEq_fixedFrame (I := I) (M := M) g r t x₀)

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem metricDoubleTraceFib_contMDiff (g : SmoothRiemannianMetric I M) (r t : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)
        (E := fun z : M => TensorRSSpace r (t + 2) I z →L[ℝ] TensorRSSpace r t I z) x
        (metricDoubleTraceFib (I := I) (M := M) g r t x)) :=
  fun x₀ => metricDoubleTraceFib_contMDiffAt (I := I) (M := M) g r t x₀

noncomputable def metricDoubleTraceField (g : SmoothRiemannianMetric I M) (r : ℕ) :
    (t : ℕ) → HomTensorRSField (E := E) (M := M) r (t + 2) t I :=
  fun t =>
    { toFun := fun x : M => metricDoubleTraceFib (I := I) (M := M) g r t x
      contMDiff_toFun := metricDoubleTraceFib_contMDiff (I := I) (M := M) g r t }

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
lemma metricDoubleTraceField_apply (g : SmoothRiemannianMetric I M) (r t : ℕ) (x : M) :
    (show TensorRSSpace r (t + 2) I x →L[ℝ] TensorRSSpace r t I x from
        metricDoubleTraceField (I := I) (M := M) (E := E) g r t x) =
      metricDoubleTraceFib (I := I) (M := M) g r t x := rfl

theorem roughLap_eq_metricDoubleTrace (g : SmoothRiemannianMetric I M) (r t : ℕ)
    (W : SmoothCcTensor g r t) :
    rawTensorConnLapSmooth (I := I) g r t W =
      homTensorRSFieldApply (I := I) (M := M) g r (t + 2) t
        (metricDoubleTraceField (I := I) (M := M) (E := E) g r t)
        (iteratedCovGrad g r t 2 W) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [rawTensorConnLapSmooth_toSection_apply, homTensorRSFieldApply_toSection, metricDoubleTraceField_apply,
    metricDoubleTraceFib_apply]
  rw [rawTensorConnLap_eq_frame_trace_secondCovDeriv (I := I) g r t (fun z : M => W.toSection z) x]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  apply tensorRS_eq_of_eval_eq (I := I) (M := M)
  intro D m
  rw [twoSlotPeel_eval (I := I) (M := M) r t x ((iteratedCovGrad g r t 2 W).toSection x)
    (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x) D m]
  rw [show (iteratedCovGrad g r t 2 W).toSection x =
      (covGrad (I := I) (M := M) g r (t + 1)
        (covGrad (I := I) (M := M) g r t W)).toSection x from rfl]
  exact (secondCovGrad_eval_eq_tensorSecondCovDeriv (I := I) g r t W
    (smoothOrthoFrame_smooth (I := I) g x i) (smoothOrthoFrame_smooth (I := I) g x i) x D m).symm

end Curvature
end Geometry
end DifferentialGeometry
