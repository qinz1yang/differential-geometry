module

public import DifferentialGeometry.Geometry.Connection.Laplacian.MixedTensor
public import DifferentialGeometry.Geometry.Connection.CotangentCovariantDerivative
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.InverseMetric
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetricField

public section

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Connection.Laplacian
open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Connection
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
omit [IsManifold I ∞ M] in
private lemma cotCLM_apply {x : M} (α : TensorField.Tensor0SSpace 1 I x)
    (w : TangentSpace I x) :
    cotangentToCLM (I := I) α w = α (fun _ : Fin 1 => w) := by
  have h := cotangentToDual_apply (I := I) α w
  rw [show cotangentToDual (I := I) α w = cotangentToCLM (I := I) α w from rfl] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma cotCLM_smooth
    (w : ContMDiffSection I (TensorField.Tensor0SModel 1 ℝ E) ∞
      (fun x : M => TensorField.Tensor0SSpace 1 I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M => TangentSpace I z →L[ℝ] ℝ) b
        (cotangentToCLM (I := I) (w b))) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := E) (V₁ := fun z : M => TangentSpace I z)
    (F₂ := ℝ) (V₂ := fun _ : M => ℝ)
    (φ := fun b : M => cotangentToCLM (I := I) (w b))
  intro Z
  have hscalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => TensorField.Tensor0SSpace.toModel (w b) (fun _ : Fin 1 => Z b)) :=
    TensorField.Multilinear.Bundle.contMDiff_section_apply (n := 1)
      (fun b : M => w b) w.contMDiff
      (fun _ : Fin 1 => fun b : M => Z b) (fun _ => Z.contMDiff)
  have hmk : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun b : M => TotalSpace.mk' ℝ (E := fun _ : M => ℝ) b
        (TensorField.Tensor0SSpace.toModel (w b) (fun _ : Fin 1 => Z b))) := by
    intro x
    exact (contMDiffAt_section_iff (F := ℝ) (E := fun _ : M => ℝ) x).mpr (hscalar x)
  refine hmk.congr (fun b => ?_)
  change (⟨b, TensorField.Tensor0SSpace.toModel (w b) (fun _ : Fin 1 => Z b)⟩ :
      TotalSpace ℝ (fun _ : M => ℝ)) =
    TotalSpace.mk' ℝ (E := fun _ : M => ℝ) b (cotangentToCLM (I := I) (w b) (Z b))
  rw [cotCLM_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma covDeriv01_eq
    (g : SmoothRiemannianMetric I M)
    (w : ContMDiffSection I (TensorField.Tensor0SModel 1 ℝ E) ∞
      (fun y : M => TensorField.Tensor0SSpace 1 I y))
    (x : M) (v : TangentSpace I x) :
    tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g)
        (fun y : M => w y) x v =
      dualToCotangent (I := I)
        ((cotangentCov (leviCivitaConnection (I := I) g)).toFun
          (fun b : M => cotangentToCLM (I := I) (w b)) x v) := by
  classical
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro u
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply,
    cotangentToDual_dualToCotangent]
  obtain ⟨Y, hYx⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x u
  have hwmd : TensorSectionMDiffAt (I := I) 1 (fun y : M => w y) x :=
    (w.contMDiff x).mdifferentiableAt (by norm_num)
  have hbridge := tensor0SCovariantDerivative_one_cotangentToCLM
    (I := I) g (fun y : M => w y) hwmd Y v
  have hθmd : MDiffAtCotangent (I := I)
      (fun b : M => cotangentToCLM (I := I) (w b)) x :=
    ((cotCLM_smooth (I := I) w) x).mdifferentiableAt (by norm_num)
  have hYmd : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y (Y y)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hpair := cotangentCov_dualPairing (leviCivitaConnection (I := I) g)
    (θ := fun b : M => cotangentToCLM (I := I) (w b)) hθmd
    (Y := fun b : M => Y b) hYmd v
  rw [cotangentToDual_apply]
  rw [← cotCLM_apply]
  rw [← hYx]
  have hbridge' := hbridge
  rw [hbridge', hpair]
  simp only [add_sub_cancel_right, ContinuousLinearMap.coe_coe]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
omit [IsManifold I ∞ M] in
private lemma cotCLM_sub {x : M} (α β : TensorField.Tensor0SSpace 1 I x) :
    cotangentToCLM (I := I) (α - β) =
      cotangentToCLM (I := I) α - cotangentToCLM (I := I) β := by
  apply ContinuousLinearMap.ext
  intro w
  rw [sub_apply, cotCLM_apply, cotCLM_apply, cotCLM_apply,
    sub_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma cotCLM_dual {x : M} (α : TangentSpace I x →L[ℝ] ℝ) :
    cotangentToCLM (I := I) (dualToCotangent (I := I) α.toLinearMap) = α := by
  apply ContinuousLinearMap.ext
  intro w
  change cotangentToDual (I := I)
      (dualToCotangent (I := I) α.toLinearMap) w = α.toLinearMap w
  rw [cotangentToDual_dualToCotangent]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
omit [IsManifold I ∞ M] in
private lemma cotCLM_sum {ι : Type*} [Fintype ι] {x : M}
    (A : ι → TensorField.Tensor0SSpace 1 I x) :
    cotangentToCLM (I := I) (∑ i, A i) =
      ∑ i, cotangentToCLM (I := I) (A i) := by
  classical
  apply ContinuousLinearMap.ext
  intro w
  rw [sum_apply]
  simp only [cotCLM_apply]
  rw [sum_apply]
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma second01_eq
    (g : SmoothRiemannianMetric I M)
    (w : ContMDiffSection I (TensorField.Tensor0SModel 1 ℝ E) ∞
      (fun y : M => TensorField.Tensor0SSpace 1 I y))
    {B : Π y : M, TangentSpace I y}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B)) (x : M) :
    cotangentToCLM (I := I)
        ((tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g)).toFun
            (covApply (tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g)) B
              (fun y : M => w y)) x (B x) -
          (tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g)).toFun
            (fun y : M => w y) x
            ((leviCivitaConnection (I := I) g).toFun B x (B x))) =
      (cotangentCov (leviCivitaConnection (I := I) g)).toFun
          (fun b : M =>
            (cotangentCov (leviCivitaConnection (I := I) g)).toFun
              (fun y : M => cotangentToCLM (I := I) (w y)) b (B b)) x (B x) -
        (cotangentCov (leviCivitaConnection (I := I) g)).toFun
          (fun y : M => cotangentToCLM (I := I) (w y)) x
          ((leviCivitaConnection (I := I) g).toFun B x (B x)) := by
  classical
  let wB : ContMDiffSection I (TensorField.Tensor0SModel 1 ℝ E) ∞
      (fun y : M => TensorField.Tensor0SSpace 1 I y) :=
    ContMDiffSection.mk
      (covApply (tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g)) B
        (fun y : M => w y))
      (covApply_contMDiff
        (cov := tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g))
        hB w.contMDiff)
  have hwB (b : M) : cotangentToCLM (I := I) (wB b) =
      (cotangentCov (leviCivitaConnection (I := I) g)).toFun
        (fun y : M => cotangentToCLM (I := I) (w y)) b (B b) := by
    exact (congrArg (fun A => cotangentToCLM (I := I) A)
      (covDeriv01_eq (I := I) g w b (B b))).trans (cotCLM_dual (I := I) _)
  have houter := covDeriv01_eq (I := I) g wB x (B x)
  have hcorr := covDeriv01_eq (I := I) g w x
    ((leviCivitaConnection (I := I) g).toFun B x (B x))
  have hwBfun : (fun y : M => wB y) =
      covApply (tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g)) B
        (fun y : M => w y) := by
    funext y
    rfl
  rw [← hwBfun, cotCLM_sub, houter, hcorr, cotCLM_dual, cotCLM_dual, funext hwB]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] in
private lemma sharp_covDeriv
    (g : SmoothRiemannianMetric I M)
    (w : ContMDiffSection I (TensorField.Tensor0SModel 1 ℝ E) ∞
      (fun y : M => TensorField.Tensor0SSpace 1 I y))
    (x : M) (v : TangentSpace I x) :
    (leviCivitaConnection (I := I) g).toFun
        (fun y : M => inverseMetricSharpFib (I := I) g y (w y)) x v =
      inverseMetricSharpFib (I := I) g x
        ((tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g)).toFun
          (fun y : M => w y) x v) := by
  have hsharp : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        (inverseMetricSharpFib (I := I) g y (w y))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (inverseMetricSharpField_contMDiff (I := I) g) w.contMDiff
  have hgrad := inverseMetricSharpField_covGrad_eq_zero (I := I) g
    (fun y : M => w y)
    (hsharp.contMDiffAt.mdifferentiableAt (by simp)) v
  rw [hgrad, covDeriv01_eq (I := I) g w x v]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] in
private lemma sharp_second_eq
    (g : SmoothRiemannianMetric I M)
    (w : ContMDiffSection I (TensorField.Tensor0SModel 1 ℝ E) ∞
      (fun y : M => TensorField.Tensor0SSpace 1 I y))
    {B : Π y : M, TangentSpace I y}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B)) (x : M) :
    (leviCivitaConnection (I := I) g).toFun
          (covApply (leviCivitaConnection (I := I) g) B
            (fun y : M => inverseMetricSharpFib (I := I) g y (w y))) x (B x) -
        (leviCivitaConnection (I := I) g).toFun
          (fun y : M => inverseMetricSharpFib (I := I) g y (w y)) x
          ((leviCivitaConnection (I := I) g).toFun B x (B x)) =
      inverseMetricSharpFib (I := I) g x
        ((tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g)).toFun
            (covApply (tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g)) B
              (fun y : M => w y)) x (B x) -
          (tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g)).toFun
            (fun y : M => w y) x
            ((leviCivitaConnection (I := I) g).toFun B x (B x))) := by
  let wB : ContMDiffSection I (TensorField.Tensor0SModel 1 ℝ E) ∞
      (fun y : M => TensorField.Tensor0SSpace 1 I y) :=
    ContMDiffSection.mk
      (covApply (tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g)) B
        (fun y : M => w y))
      (covApply_contMDiff
        (cov := tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g))
        hB w.contMDiff)
  have hfield (y : M) :
      covApply (leviCivitaConnection (I := I) g) B
          (fun y : M => inverseMetricSharpFib (I := I) g y (w y)) y =
        inverseMetricSharpFib (I := I) g y (wB y) := by
    exact sharp_covDeriv (I := I) g w y (B y)
  have houter := congrArg
    (fun A : Π y : M, TangentSpace I y =>
      (leviCivitaConnection (I := I) g).toFun A x (B x)) (funext hfield)
  exact (congrArg₂ (fun u v : TangentSpace I x => u - v)
    (houter.trans (sharp_covDeriv (I := I) g wB x (B x)))
    (sharp_covDeriv (I := I) g w x
      ((leviCivitaConnection (I := I) g).toFun B x (B x)))).trans
        (map_sub (inverseMetricSharpFib (I := I) g x) _ _).symm

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem mixed01_connLap
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 1) (x : M) :
    cotangentToCLM (I := I)
        ((show TensorField.Tensor0SSpace 0 I x →L[ℝ] TensorField.Tensor0SSpace 1 I x from
          connLaplacianMixed (E := E) (I := I) (M := M) g 0 1 S.toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) =
      connLaplacianOneForm (I := I) g (ccTensorOneForm (I := I) g S) x := by
  classical
  let w : ContMDiffSection I (TensorField.Tensor0SModel 1 ℝ E) ∞
      (fun y : M => TensorField.Tensor0SSpace 1 I y) :=
    ContMDiffSection.mk
      (unitEvalSection (I := I) (M := M) g 1 S)
      (contMDiff_unitEvalSection (I := I) (M := M) g 1 S)
  rw [connLaplacianMixed_def,
    rawTensorConnLap_eq_frame_trace_secondCovDeriv,
    connLaplacian_oneForm_def]
  rw [sum_apply, cotCLM_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [tensorSecondCovDeriv_unit_eval (I := I) (M := M) g 1 S
    (smoothOrthoFrame_smooth (I := I) g x i) x]
  have hw : (fun y : M => w y) = unitEvalSection (I := I) (M := M) g 1 S := by
    funext y
    rfl
  have h := second01_eq (I := I) g w
    (smoothOrthoFrame_smooth (I := I) g x i) x
  have hcot : (fun y : M => cotangentToCLM (I := I) (w y)) =
      ccTensorOneForm (I := I) g S := by
    funext y
    rfl
  rw [hw] at h
  rw [hcot] at h
  exact h

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem sharp_connLap
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 1) (x : M) :
    connLaplacianVector (I := I) g
        (fun y : M => inverseMetricSharpFib (I := I) g y
          (unitEvalSection (I := I) (M := M) g 1 S y)) x =
      inverseMetricSharpFib (I := I) g x
        ((show TensorField.Tensor0SSpace 0 I x →L[ℝ] TensorField.Tensor0SSpace 1 I x from
          connLaplacianMixed (E := E) (I := I) (M := M) g 0 1 S.toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) := by
  classical
  let w : ContMDiffSection I (TensorField.Tensor0SModel 1 ℝ E) ∞
      (fun y : M => TensorField.Tensor0SSpace 1 I y) :=
    ContMDiffSection.mk
      (unitEvalSection (I := I) (M := M) g 1 S)
      (contMDiff_unitEvalSection (I := I) (M := M) g 1 S)
  rw [connLaplacian_vector_def, localConnLap_vector_def,
    connLaplacianMixed_def,
    rawTensorConnLap_eq_frame_trace_secondCovDeriv]
  rw [sum_apply, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [tensorSecondCovDeriv_unit_eval (I := I) (M := M) g 1 S
    (smoothOrthoFrame_smooth (I := I) g x i) x]
  have hw : (fun y : M => w y) = unitEvalSection (I := I) (M := M) g 1 S := by
    funext y
    rfl
  have h := sharp_second_eq (I := I) g w
    (smoothOrthoFrame_smooth (I := I) g x i) x
  rw [hw] at h
  exact h

end Connection
end Geometry
end DifferentialGeometry

end
