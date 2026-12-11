module

public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.GradientField
public import DifferentialGeometry.Geometry.Connection.Laplacian.Iterates
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

section AbstractMerge


open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators Matrix

open Bundle Manifold
open scoped ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge
open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def unitGradAbstractRoughLap
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (x : M) :
    Tensor0SSpace 3 I x :=
  ∑ i : Fin (Module.finrank ℝ E),
    ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
        (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g))
          (smoothOrthoFrame (I := I) g x i) (unitGradField (I := I) (M := M) g T₀)) x
        (smoothOrthoFrame (I := I) g x i x) -
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
        (unitGradField (I := I) (M := M) g T₀) x
        ((leviCivitaConnection (I := I) g).toFun
          (smoothOrthoFrame (I := I) g x i) x
          (smoothOrthoFrame (I := I) g x i x)))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
lemma unitGradAbstractRoughLap_def
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (x : M) :
    unitGradAbstractRoughLap (I := I) (M := M) g T₀ x =
      ∑ i : Fin (Module.finrank ℝ E),
        ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
            (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g))
              (smoothOrthoFrame (I := I) g x i) (unitGradField (I := I) (M := M) g T₀)) x
            (smoothOrthoFrame (I := I) g x i x) -
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
            (unitGradField (I := I) (M := M) g T₀) x
            ((leviCivitaConnection (I := I) g).toFun
              (smoothOrthoFrame (I := I) g x i) x
              (smoothOrthoFrame (I := I) g x i x))) := rfl

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem rawTensorConnLap_covGrad_unit_eval_eq_abstract_roughLap
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
        rawTensorConnLap (I := I) g 0 3
          (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      unitGradAbstractRoughLap (I := I) (M := M) g T₀ x := by
  classical
  rw [rawTensorConnLap_covGrad_eq_frame_trace (I := I) (M := M) g T₀ x]
  rw [unitGradAbstractRoughLap_def]
  rw [show
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          ∑ i : Fin (Module.finrank ℝ E),
            tensorSecondCovDeriv (I := I) g 0 3
              (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
              (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
        ∑ i : Fin (Module.finrank ℝ E),
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
            tensorSecondCovDeriv (I := I) g 0 3
              (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
              (fun y : M => (covGrad (I := I) (M := M) g 0 2 T₀).toSection y) x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) from by
        rw [sum_apply]]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (smoothOrthoFrame (I := I) g x i)) :=
    smoothOrthoFrame_smooth (I := I) g x i
  exact tensorSecondCovDeriv_covGrad_unit_eval_two (I := I) (M := M) g T₀ hB x

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
theorem abstract_succ_covDeriv_unfold_at
    (g : SmoothRiemannianMetric I M)
    (W : Π y : M, Tensor0SSpace 3 I y)
    {Vfield Y : Π b : M, TangentSpace I b} {x : M}
    (hC : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel 2 ℝ E))
      (fun y => TotalSpace.mk' (E →L[ℝ] Tensor0SModel 2 ℝ E)
        (E := fun z : M => (TangentSpace I z →L[ℝ] Tensor0SSpace 2 I z)) y
        (curriedSection I M W y)) x)
    (hVfield : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Vfield y)) x)
    (hYfield : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Y y)) x) :
    (tensor0SCurry (I := I) (M := M) 2 x
        ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
          W x (Vfield x))) (Y x) =
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g)).toFun
          (fun y : M => curriedSection I M W y (Y y)) x (Vfield x) -
        curriedSection I M W x
          ((leviCivitaConnection (I := I) g).toFun Y x (Vfield x)) := by
  classical
  have hHom := HomBundle.Basic.homBundleCovariantDerivativeFun_apply_eq
    (I := I) (M := M) (E_U := E) (U := TangentSpace I) (F := Tensor0SModel 2 ℝ E)
    (V := fun z : M => Tensor0SSpace 2 I z)
    (cov_U := leviCivitaConnection (I := I) g)
    (cov_V := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g))
    (τ := curriedSection I M W) (x := x) hC
    (V_field := fun y => Vfield y) (Y := fun y => Y y) hVfield hYfield
  have hsucc : tensor0SCurry (I := I) (M := M) 2 x
      ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
        W x (Vfield x)) =
      HomBundle.Basic.homBundleCovariantDerivativeFun (I := I) (M := M) (E_U := E) (U := TangentSpace I)
        (F := Tensor0SModel 2 ℝ E)
        (V := fun z : M => Tensor0SSpace 2 I z)
        (cov_U := leviCivitaConnection (I := I) g)
        (cov_V := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g))
        (τ := curriedSection I M W) x (Vfield x) := by
    rw [show
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
          W x (Vfield x) =
        (TensorNabla.Tensor0S.tensor0SCovariantDerivativeSucc I M (leviCivitaConnection (I := I) g)
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g))).toFun
          W x (Vfield x) from by
      rw [TensorNabla.Tensor0S.tensor0SCovariantDerivative_succ_eq]]
    rw [TensorNabla.Tensor0S.tensor0SCovariantDerivative_succ_apply]
    exact (tensor0SCurry (I := I) (M := M) 2 x).apply_symm_apply _
  rw [hsucc]
  exact hHom
end Curvature
end Geometry
end DifferentialGeometry

end
end AbstractMerge

section IdentityMerge


open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators Matrix

open Bundle Manifold
open scoped ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge
open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
lemma zeroTensor_eq_smul_unit (x : M) (D : Tensor0SSpace 0 I x) :
    D = (tensor0Iso (I := I) M x D) • DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x := by
  classical
  have hunit : tensor0Iso (I := I) M x (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) = (1 : ℝ) := by
    have h := TensorNabla.Tensor0S.scalarFn_unitZero (I := I) (M := M)
    have := congrFun h x
    simpa [Connection.Realization.scalarFn_apply, DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec_apply] using this
  apply (tensor0Iso (I := I) M x).injective
  rw [map_smul, hunit, smul_eq_mul, mul_one]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
lemma tensor03_ext_unit {x : M}
    {φ ψ : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x}
    (h : φ (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) = ψ (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) :
    φ = ψ := by
  classical
  ext D
  rw [zeroTensor_eq_smul_unit (I := I) (M := M) x D]
  rw [map_smul, map_smul, h]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma curry_unitGradField_eq (g : SmoothRiemannianMetric I M)
    (T₀ : SmoothCcTensor g 0 2) (y : M) (w : TangentSpace I y) :
    tensor0SCurry (I := I) (M := M) 2 y (unitGradField (I := I) (M := M) g T₀ y) w =
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 2 I y from
        tensorCovDerivAt (I := I) (M := M) g 0 2 T₀ y
          (tangentSpaceModelContinuousLinearEquiv (I := I) y w))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) := by
  rw [unitGradField_apply]
  exact curry_covGrad_unit_eval (I := I) (M := M) g 2 T₀ y w

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma curry_covGrad_unit_eval_two (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (x : M) (w : TangentSpace I x) :
    tensor0SCurry (I := I) (M := M) 2 x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (covGrad (I := I) (M := M) g 0 2 S).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        tensorCovDerivAt (I := I) (M := M) g 0 2 S x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x w))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
  exact curry_covGrad_unit_eval (I := I) (M := M) g 2 S x w

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
lemma curry_abstract_covDeriv_unitGrad_unfold
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    {X Y : Π b : M, TangentSpace I b} {x : M}
    (hC : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel 2 ℝ E))
      (fun y => TotalSpace.mk' (E →L[ℝ] Tensor0SModel 2 ℝ E)
        (E := fun z : M => (TangentSpace I z →L[ℝ] Tensor0SSpace 2 I z)) y
        (curriedSection I M (unitGradField (I := I) (M := M) g T₀) y)) x)
    (hX : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (X y)) x)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Y y)) x) :
    (tensor0SCurry (I := I) (M := M) 2 x
        ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
          (unitGradField (I := I) (M := M) g T₀) x (X x))) (Y x) =
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g)).toFun
          (fun y : M =>
            (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 2 I y from
              tensorCovDerivAt (I := I) (M := M) g 0 2 T₀ y
                (tangentSpaceModelContinuousLinearEquiv (I := I) y (Y y)))
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) x (X x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          tensorCovDerivAt (I := I) (M := M) g 0 2 T₀ x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              ((leviCivitaConnection (I := I) g).toFun Y x (X x))))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
  classical
  have hstep := abstract_succ_covDeriv_unfold_at (I := I) (M := M) g
    (unitGradField (I := I) (M := M) g T₀) (Vfield := X) (Y := Y) (x := x) hC hX hY
  rw [hstep]
  have hsec : (fun y : M => curriedSection I M (unitGradField (I := I) (M := M) g T₀) y (Y y)) =
      (fun y : M =>
        (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 2 I y from
          tensorCovDerivAt (I := I) (M := M) g 0 2 T₀ y
            (tangentSpaceModelContinuousLinearEquiv (I := I) y (Y y)))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) := by
    funext y
    rw [Connection.Realization.curriedSection_apply]
    exact curry_unitGradField_eq (I := I) (M := M) g T₀ y (Y y)
  have hchr : curriedSection I M (unitGradField (I := I) (M := M) g T₀) x
        ((leviCivitaConnection (I := I) g).toFun Y x (X x)) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        tensorCovDerivAt (I := I) (M := M) g 0 2 T₀ x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((leviCivitaConnection (I := I) g).toFun Y x (X x))))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
    rw [Connection.Realization.curriedSection_apply]
    exact curry_unitGradField_eq (I := I) (M := M) g T₀ x
      ((leviCivitaConnection (I := I) g).toFun Y x (X x))
  rw [hsec, hchr]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
lemma contMDiff_unitGradField (g : SmoothRiemannianMetric I M)
    (T₀ : SmoothCcTensor g 0 2) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 3 ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel 3 ℝ E)
        (E := fun z : M => Tensor0SSpace 3 I z) y
        (unitGradField (I := I) (M := M) g T₀ y)) := by
  classical
  have hϕ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel 3 ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel 3 ℝ E)
        (E := fun z : M => (Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 3 I z)) y
        ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
          (covGrad (I := I) (M := M) g 0 2 T₀).toSection y))) :=
    covGrad_contMDiff_totalSpaceMk (I := I) (M := M) g T₀
  have hv : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
        (E := fun z : M => Tensor0SSpace 0 I z) y
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) :=
    contMDiff_unitZeroSection (I := I) (M := M)
  exact ContMDiff.clm_bundle_apply (b := fun y : M => y)
    (E₁ := fun z : M => Tensor0SSpace 0 I z) (E₂ := fun z : M => Tensor0SSpace 3 I z)
    (F₁ := Tensor0SModel 0 ℝ E) (F₂ := Tensor0SModel 3 ℝ E) hϕ hv

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
lemma contMDiff_curried_unitGradField (g : SmoothRiemannianMetric I M)
    (T₀ : SmoothCcTensor g 0 2) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel 2 ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel 2 ℝ E)
        (E := fun z : M => (TangentSpace I z →L[ℝ] Tensor0SSpace 2 I z)) y
        (curriedSection I M (unitGradField (I := I) (M := M) g T₀) y)) :=
  (Connection.Realization.contMDiff_curriedSection_iff_section (I := I) (M := M)
    (unitGradField (I := I) (M := M) g T₀)).mp
    (contMDiff_unitGradField (I := I) (M := M) g T₀)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
lemma curry_abstract_covDeriv_unitGrad_unfold_of_contMDiff
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    {X Y : Π b : M, TangentSpace I b} {x : M}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    (tensor0SCurry (I := I) (M := M) 2 x
        ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
          (unitGradField (I := I) (M := M) g T₀) x (X x))) (Y x) =
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g)).toFun
          (fun y : M =>
            (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 2 I y from
              tensorCovDerivAt (I := I) (M := M) g 0 2 T₀ y
                (tangentSpaceModelContinuousLinearEquiv (I := I) y (Y y)))
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) x (X x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          tensorCovDerivAt (I := I) (M := M) g 0 2 T₀ x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              ((leviCivitaConnection (I := I) g).toFun Y x (X x))))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
  classical
  refine curry_abstract_covDeriv_unitGrad_unfold (I := I) (M := M) g T₀ ?_ ?_ ?_
  · exact (contMDiff_curried_unitGradField (I := I) (M := M) g T₀ x).mdifferentiableAt (by simp)
  · exact (hX x).mdifferentiableAt (by simp)
  · exact (hY x).mdifferentiableAt (by simp)

end Curvature
end Geometry
end DifferentialGeometry

end
end IdentityMerge

section NaturalityMerge


open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators Matrix

open Bundle Manifold
open scoped ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge
open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
lemma contMDiff_covApply_unitGradField
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    {X : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X)) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 3 ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel 3 ℝ E)
        (E := fun z : M => Tensor0SSpace 3 I z) y
        (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)) X
          (unitGradField (I := I) (M := M) g T₀) y)) := by
  classical
  have hU : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 3 ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel 3 ℝ E)
        (E := fun z : M => Tensor0SSpace 3 I z) y
        (unitGradField (I := I) (M := M) g T₀ y)) :=
    contMDiff_unitGradField (I := I) (M := M) g T₀
  exact covApply_contMDiff
    (cov := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)) hX hU

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
lemma contMDiff_curried_covApply_unitGradField
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    {X : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel 2 ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel 2 ℝ E)
        (E := fun z : M => (TangentSpace I z →L[ℝ] Tensor0SSpace 2 I z)) y
        (curriedSection I M
          (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)) X
            (unitGradField (I := I) (M := M) g T₀)) y)) :=
  (Connection.Realization.contMDiff_curriedSection_iff_section (I := I) (M := M)
    (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)) X
      (unitGradField (I := I) (M := M) g T₀))).mp
    (contMDiff_covApply_unitGradField (I := I) (M := M) g T₀ hX)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
lemma curriedSection_covApply_unitGradField_eq
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    {X Y : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    (fun y : M =>
      curriedSection I M
        (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)) X
          (unitGradField (I := I) (M := M) g T₀)) y (Y y)) =
      (fun y : M =>
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g)).toFun
            (fun z : M =>
              (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 2 I z from
                tensorCovDerivAt (I := I) (M := M) g 0 2 T₀ z (Y z))
                (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) y (X y) -
          (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 2 I y from
            tensorCovDerivAt (I := I) (M := M) g 0 2 T₀ y
              ((leviCivitaConnection (I := I) g).toFun Y y (X y)))
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) := by
  classical
  funext y
  rw [Connection.Realization.curriedSection_apply]
  rw [covApply_apply]
  exact curry_abstract_covDeriv_unitGrad_unfold_of_contMDiff (I := I) (M := M) g T₀ hX hY

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
lemma curry_abstract_covDeriv_covApply_unitGrad_unfold
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    {X Vfield Y : Π b : M, TangentSpace I b} {x : M}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hVfield : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Vfield))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    (tensor0SCurry (I := I) (M := M) 2 x
        ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
          (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)) X
            (unitGradField (I := I) (M := M) g T₀)) x (Vfield x))) (Y x) =
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g)).toFun
          (fun z : M =>
            curriedSection I M
              (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)) X
                (unitGradField (I := I) (M := M) g T₀)) z (Y z)) x (Vfield x) -
        curriedSection I M
          (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)) X
            (unitGradField (I := I) (M := M) g T₀)) x
          ((leviCivitaConnection (I := I) g).toFun Y x (Vfield x)) := by
  classical
  exact abstract_succ_covDeriv_unfold_at (I := I) (M := M) g
    (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)) X
      (unitGradField (I := I) (M := M) g T₀))
    (Vfield := Vfield) (Y := Y) (x := x)
    ((contMDiff_curried_covApply_unitGradField (I := I) (M := M) g T₀ hX x).mdifferentiableAt
      (by simp))
    ((hVfield x).mdifferentiableAt (by simp))
    ((hY x).mdifferentiableAt (by simp))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
lemma curry_abstract_covDeriv_covApply_unitGrad_unfold_inner
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    {X Vfield Y : Π b : M, TangentSpace I b} {x : M}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hVfield : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Vfield))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    (tensor0SCurry (I := I) (M := M) 2 x
        ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
          (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)) X
            (unitGradField (I := I) (M := M) g T₀)) x (Vfield x))) (Y x) =
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g)).toFun
          (fun z : M =>
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g)).toFun
                (fun u : M =>
                  (show Tensor0SSpace 0 I u →L[ℝ] Tensor0SSpace 2 I u from
                    tensorCovDerivAt (I := I) (M := M) g 0 2 T₀ u (Y u))
                    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) u)) z (X z) -
              (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 2 I z from
                tensorCovDerivAt (I := I) (M := M) g 0 2 T₀ z
                  ((leviCivitaConnection (I := I) g).toFun Y z (X z)))
                (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) x (Vfield x) -
        curriedSection I M
          (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)) X
            (unitGradField (I := I) (M := M) g T₀)) x
          ((leviCivitaConnection (I := I) g).toFun Y x (Vfield x)) := by
  classical
  rw [curry_abstract_covDeriv_covApply_unitGrad_unfold (I := I) (M := M) g T₀ hX hVfield hY]
  rw [curriedSection_covApply_unitGradField_eq (I := I) (M := M) g T₀ hX hY]

end Curvature
end Geometry
end DifferentialGeometry

end
end NaturalityMerge

section FreeDirectionMerge

open Bundle Manifold
open scoped ContDiff

open DifferentialGeometry.Geometry.Connection.Laplacian

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge
open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
lemma covGrad_rawConnLap_unit_eval_curry
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    (x : M) (w : TangentSpace I x) :
    tensor0SCurry (I := I) (M := M) 2 x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (covGrad (I := I) (M := M) g 0 2
            (rawTensorConnLapSmooth g 0 2 T₀)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        tensorCovDerivAt (I := I) (M := M) g 0 2
          (rawTensorConnLapSmooth g 0 2 T₀) x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x w))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
  have := curry_covGrad_unit_eval (I := I) (M := M) g 2
    (rawTensorConnLapSmooth g 0 2 T₀) x w
  exact this

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] in
lemma rawConnLapSection_eq_frame_trace_secondCovDeriv_section
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) (x : M) :
    (rawTensorConnLapSmooth g 0 2 T₀).toSection x =
      ∑ i : Fin (Module.finrank ℝ E),
        tensorSecondCovDeriv (I := I) g 0 2
          (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
          (fun y : M => T₀.toSection y) x := by
  rw [rawTensorConnLapSmooth_toSection_apply]
  exact rawTensorConnLap_eq_frame_trace_secondCovDeriv (I := I) g 0 2
    (fun y : M => T₀.toSection y) x

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] in
lemma frame_trace_third_eq_swap_unit
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    (x : M) (w : TangentSpace I x) :
    (∑ i : Fin (Module.finrank ℝ E),
        (tensorCov (I := I) g 0 2).toFun
          (covApply (tensorCov (I := I) g 0 2) (smoothOrthoFrame (I := I) g x i)
            (covApply (tensorCov (I := I) g 0 2)
              (smoothExtensionTangent (I := I) x w) (fun y : M => T₀.toSection y))) x
          (smoothOrthoFrame (I := I) g x i x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      (∑ i : Fin (Module.finrank ℝ E),
          (tensorCov (I := I) g 0 2).toFun
            (covApply (tensorCov (I := I) g 0 2) (smoothOrthoFrame (I := I) g x i)
              (covApply (tensorCov (I := I) g 0 2) (smoothOrthoFrame (I := I) g x i)
                (fun y : M => T₀.toSection y))) x
            (smoothExtensionTangent (I := I) x w x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) +
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          tensorThirdOrderCurvatureDefect (I := I) g 0 2 (smoothExtensionTangent (I := I) x w)
            (fun y : M => T₀.toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
  classical
  have hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (smoothExtensionTangent (I := I) x w)) :=
    smoothExtensionTangent_contMDiff x w
  have hT₀ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z) b (T₀.toSection b)) :=
    T₀.toSection.contMDiff
  have hswap := frame_trace_thirdCovDeriv_swap (I := I) g 0 2
    (W := smoothExtensionTangent (I := I) x w) (T := fun y : M => T₀.toSection y) (x := x)
    hW hT₀
  rw [hswap, add_apply, sum_apply]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
lemma curry_unitGradAbstractRoughLap_along
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    (x : M) (w : TangentSpace I x) :
    tensor0SCurry (I := I) (M := M) 2 x
        (unitGradAbstractRoughLap (I := I) (M := M) g T₀ x)
        (smoothExtensionTangent (I := I) x w x) =
      ∑ i : Fin (Module.finrank ℝ E),
        ( ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g)).toFun
              (fun z : M =>
                curriedSection I M
                  (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3
                    (leviCivitaConnection (I := I) g)) (smoothOrthoFrame (I := I) g x i)
                    (unitGradField (I := I) (M := M) g T₀)) z
                  (smoothExtensionTangent (I := I) x w z)) x
              (smoothOrthoFrame (I := I) g x i x) -
            curriedSection I M
              (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3
                (leviCivitaConnection (I := I) g)) (smoothOrthoFrame (I := I) g x i)
                (unitGradField (I := I) (M := M) g T₀)) x
              ((leviCivitaConnection (I := I) g).toFun (smoothExtensionTangent (I := I) x w) x
                (smoothOrthoFrame (I := I) g x i x))) -
          ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g)).toFun
              (fun z : M =>
                (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 2 I z from
                  tensorCovDerivAt (I := I) (M := M) g 0 2 T₀ z
                    (tangentSpaceModelContinuousLinearEquiv (I := I) z
                      (smoothExtensionTangent (I := I) x w z)))
                  (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) x
              (smoothExtensionTangent (I := I) x
                ((leviCivitaConnection (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x
                  (smoothOrthoFrame (I := I) g x i x)) x) -
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
              tensorCovDerivAt (I := I) (M := M) g 0 2 T₀ x
                (tangentSpaceModelContinuousLinearEquiv (I := I) x
                  ((leviCivitaConnection (I := I) g).toFun (smoothExtensionTangent (I := I) x w) x
                    (smoothExtensionTangent (I := I) x
                      ((leviCivitaConnection (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x
                        (smoothOrthoFrame (I := I) g x i x)) x))))
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))) := by
  classical
  have hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (smoothExtensionTangent (I := I) x w)) :=
    smoothExtensionTangent_contMDiff x w
  rw [unitGradAbstractRoughLap_def]
  rw [show (tensor0SCurry (I := I) (M := M) 2 x
        (∑ i : Fin (Module.finrank ℝ E),
          ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
              (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g))
                (smoothOrthoFrame (I := I) g x i) (unitGradField (I := I) (M := M) g T₀)) x
              (smoothOrthoFrame (I := I) g x i x) -
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
              (unitGradField (I := I) (M := M) g T₀) x
              ((leviCivitaConnection (I := I) g).toFun
                (smoothOrthoFrame (I := I) g x i) x
                (smoothOrthoFrame (I := I) g x i x))))) =
      ∑ i : Fin (Module.finrank ℝ E),
        (tensor0SCurry (I := I) (M := M) 2 x
          ((TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
              (covApply (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g))
                (smoothOrthoFrame (I := I) g x i) (unitGradField (I := I) (M := M) g T₀)) x
              (smoothOrthoFrame (I := I) g x i x) -
            (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
              (unitGradField (I := I) (M := M) g T₀) x
              ((leviCivitaConnection (I := I) g).toFun
                (smoothOrthoFrame (I := I) g x i) x
                (smoothOrthoFrame (I := I) g x i x)))) from
      map_sum (tensor0SCurry (I := I) (M := M) 2 x) _ _]
  rw [sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (smoothOrthoFrame (I := I) g x i)) :=
    smoothOrthoFrame_smooth (I := I) g x i
  have hC : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (smoothExtensionTangent (I := I) x
        ((leviCivitaConnection (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x
          (smoothOrthoFrame (I := I) g x i x)))) :=
    smoothExtensionTangent_contMDiff x _
  rw [map_sub, sub_apply]
  rw [curry_abstract_covDeriv_covApply_unitGrad_unfold (I := I) (M := M) g T₀ hB hB hW]
  have hCx : smoothExtensionTangent (I := I) x
      ((leviCivitaConnection (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x
        (smoothOrthoFrame (I := I) g x i x)) x =
      (leviCivitaConnection (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x
        (smoothOrthoFrame (I := I) g x i x) :=
    smoothExtensionTangent_eq x _
  rw [show
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
        (unitGradField (I := I) (M := M) g T₀) x
        ((leviCivitaConnection (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x
          (smoothOrthoFrame (I := I) g x i x)) =
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g)).toFun
        (unitGradField (I := I) (M := M) g T₀) x
        (smoothExtensionTangent (I := I) x
          ((leviCivitaConnection (I := I) g).toFun (smoothOrthoFrame (I := I) g x i) x
            (smoothOrthoFrame (I := I) g x i x)) x) from by rw [hCx]]
  rw [curry_abstract_covDeriv_unitGrad_unfold_of_contMDiff (I := I) (M := M) g T₀ hC hW]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
lemma covDeriv_unit_eval_eq_two
    (g : SmoothRiemannianMetric I M)
    (σ : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun y : M => TensorRSSpace 0 2 I y)⟯)
    (x : M) (v : TangentSpace I x) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        tensorRSCovariantDerivative I M 0 2 (leviCivitaConnection (I := I) g)
          (fun y : M => σ y) x v)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g)
        (fun y : M =>
          (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 2 I y from σ y)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))
        x v :=
  covDeriv_unit_eval_eq (I := I) (M := M) g 2 σ x v

end Curvature
end Geometry
end DifferentialGeometry

end
end FreeDirectionMerge


open DifferentialGeometry.Geometry.Connection.Laplacian

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge
open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def covGradRoughLapCurv
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 0 3 :=
  rawTensorConnLapSmooth (I := I) g 0 3 (covGrad (I := I) (M := M) g 0 2 T₀) -
    covGrad (I := I) (M := M) g 0 2 (rawTensorConnLapSmooth (I := I) g 0 2 T₀)

omit [CompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem covGradRoughLap_commutator_eq
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2) :
    rawTensorConnLapSmooth (I := I) g 0 3 (covGrad (I := I) (M := M) g 0 2 T₀) =
      covGrad (I := I) (M := M) g 0 2 (rawTensorConnLapSmooth (I := I) g 0 2 T₀)
        + covGradRoughLapCurv (I := I) (M := M) g T₀ := by
  rw [covGradRoughLapCurv]
  rw [add_comm]
  rw [sub_add_cancel]

noncomputable def fixedFrameSwapTraceUnit
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    (x : M) (w : TangentSpace I x) :
    Tensor0SSpace 2 I x :=
  (∑ i : Fin (Module.finrank ℝ E),
      (tensorCov (I := I) g 0 2).toFun
        (covApply (tensorCov (I := I) g 0 2) (smoothOrthoFrame (I := I) g x i)
          (covApply (tensorCov (I := I) g 0 2) (smoothOrthoFrame (I := I) g x i)
            (fun y : M => T₀.toSection y))) x
        (smoothExtensionTangent (I := I) x w x))
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)

noncomputable def covGradRoughLapMovingFrameResidual
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    (x : M) (w : TangentSpace I x) :
    Tensor0SSpace 2 I x :=
  (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
      tensorCovDerivAt (I := I) (M := M) g 0 2
        (rawTensorConnLapSmooth (I := I) g 0 2 T₀) x w)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
    fixedFrameSwapTraceUnit (I := I) (M := M) g T₀ x w

omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
lemma covGradRoughLapMovingFrameResidual_def
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    (x : M) (w : TangentSpace I x) :
    covGradRoughLapMovingFrameResidual (I := I) (M := M) g T₀ x w =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          tensorCovDerivAt (I := I) (M := M) g 0 2
            (rawTensorConnLapSmooth (I := I) g 0 2 T₀) x w)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
        fixedFrameSwapTraceUnit (I := I) (M := M) g T₀ x w := rfl

omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
theorem rhs_curry_eq_swap_add_residual
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    (x : M) (w : TangentSpace I x) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        tensorCovDerivAt (I := I) (M := M) g 0 2
          (rawTensorConnLapSmooth (I := I) g 0 2 T₀) x w)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      fixedFrameSwapTraceUnit (I := I) (M := M) g T₀ x w +
        covGradRoughLapMovingFrameResidual (I := I) (M := M) g T₀ x w := by
  rw [covGradRoughLapMovingFrameResidual_def]
  rw [add_comm]
  rw [sub_add_cancel]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem covGrad_rawConnLap_curry_eq_swap_add_residual
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    (x : M) (w : TangentSpace I x) :
    tensor0SCurry (I := I) (M := M) 2 x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (covGrad (I := I) (M := M) g 0 2
            (rawTensorConnLapSmooth g 0 2 T₀)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w =
      fixedFrameSwapTraceUnit (I := I) (M := M) g T₀ x w +
        covGradRoughLapMovingFrameResidual (I := I) (M := M) g T₀ x w := by
  rw [covGrad_rawConnLap_unit_eval_curry (I := I) (M := M) g T₀ x w]
  exact rhs_curry_eq_swap_add_residual (I := I) (M := M) g T₀ x w

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem frame_trace_thirdW_eq_covGrad_rawConnLap_sub_residual_add_curv
    (g : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g 0 2)
    (x : M) (w : TangentSpace I x) :
    (∑ i : Fin (Module.finrank ℝ E),
        (tensorCov (I := I) g 0 2).toFun
          (covApply (tensorCov (I := I) g 0 2) (smoothOrthoFrame (I := I) g x i)
            (covApply (tensorCov (I := I) g 0 2)
              (smoothExtensionTangent (I := I) x w) (fun y : M => T₀.toSection y))) x
          (smoothOrthoFrame (I := I) g x i x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      tensor0SCurry (I := I) (M := M) 2 x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
            (covGrad (I := I) (M := M) g 0 2
              (rawTensorConnLapSmooth g 0 2 T₀)).toSection x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w -
        covGradRoughLapMovingFrameResidual (I := I) (M := M) g T₀ x w +
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          tensorThirdOrderCurvatureDefect (I := I) g 0 2 (smoothExtensionTangent (I := I) x w)
            (fun y : M => T₀.toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
  rw [frame_trace_third_eq_swap_unit (I := I) (M := M) g T₀ x w]
  rw [show
      (∑ i : Fin (Module.finrank ℝ E),
          (tensorCov (I := I) g 0 2).toFun
            (covApply (tensorCov (I := I) g 0 2) (smoothOrthoFrame (I := I) g x i)
              (covApply (tensorCov (I := I) g 0 2) (smoothOrthoFrame (I := I) g x i)
                (fun y : M => T₀.toSection y))) x
            (smoothExtensionTangent (I := I) x w x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
        fixedFrameSwapTraceUnit (I := I) (M := M) g T₀ x w from rfl]
  rw [show fixedFrameSwapTraceUnit (I := I) (M := M) g T₀ x w =
        tensor0SCurry (I := I) (M := M) 2 x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
              (covGrad (I := I) (M := M) g 0 2
                (rawTensorConnLapSmooth g 0 2 T₀)).toSection x)
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w -
          covGradRoughLapMovingFrameResidual (I := I) (M := M) g T₀ x w from by
      rw [covGrad_rawConnLap_curry_eq_swap_add_residual (I := I) (M := M) g T₀ x w]
      rw [add_sub_cancel_right]]

noncomputable def covGradRoughLapCurvCovariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) (T₀ : SmoothCcTensor g 0 s) :
    SmoothCcTensor g 0 (s + 1) :=
  rawTensorConnLapSmooth (I := I) g 0 (s + 1) (covGrad (I := I) (M := M) g 0 s T₀) -
    covGrad (I := I) (M := M) g 0 s (rawTensorConnLapSmooth (I := I) g 0 s T₀)

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
lemma covGrad_rawConnLap_unit_eval_curry_covariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) (T₀ : SmoothCcTensor g 0 s)
    (x : M) (w : TangentSpace I x) :
    tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g 0 s
            (rawTensorConnLapSmooth g 0 s T₀)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        tensorCovDerivAt (I := I) (M := M) g 0 s
          (rawTensorConnLapSmooth g 0 s T₀) x w)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) :=
  curry_covGrad_unit_eval (I := I) (M := M) g s
    (rawTensorConnLapSmooth g 0 s T₀) x w

noncomputable def fixedFrameSwapTraceUnitCovariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) (T₀ : SmoothCcTensor g 0 s)
    (x : M) (w : TangentSpace I x) :
    Tensor0SSpace s I x :=
  (∑ i : Fin (Module.finrank ℝ E),
      (tensorCov (I := I) g 0 s).toFun
        (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
          (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
            (fun y : M => T₀.toSection y))) x
        (smoothExtensionTangent (I := I) x w x))
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)

noncomputable def covGradRoughLapMovingFrameResidualCovariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) (T₀ : SmoothCcTensor g 0 s)
    (x : M) (w : TangentSpace I x) :
    Tensor0SSpace s I x :=
  (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
      tensorCovDerivAt (I := I) (M := M) g 0 s
        (rawTensorConnLapSmooth (I := I) g 0 s T₀) x w)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
    fixedFrameSwapTraceUnitCovariantTensor (I := I) (M := M) g s T₀ x w

omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
lemma covGradRoughLapMovingFrameResidual_gen_def
    (g : SmoothRiemannianMetric I M) (s : ℕ) (T₀ : SmoothCcTensor g 0 s)
    (x : M) (w : TangentSpace I x) :
    covGradRoughLapMovingFrameResidualCovariantTensor (I := I) (M := M) g s T₀ x w =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          tensorCovDerivAt (I := I) (M := M) g 0 s
            (rawTensorConnLapSmooth (I := I) g 0 s T₀) x w)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
        fixedFrameSwapTraceUnitCovariantTensor (I := I) (M := M) g s T₀ x w := rfl

omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
theorem rhs_curry_eq_swap_add_residual_covariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) (T₀ : SmoothCcTensor g 0 s)
    (x : M) (w : TangentSpace I x) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        tensorCovDerivAt (I := I) (M := M) g 0 s
          (rawTensorConnLapSmooth (I := I) g 0 s T₀) x w)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      fixedFrameSwapTraceUnitCovariantTensor (I := I) (M := M) g s T₀ x w +
        covGradRoughLapMovingFrameResidualCovariantTensor (I := I) (M := M) g s T₀ x w := by
  rw [covGradRoughLapMovingFrameResidual_gen_def]
  rw [add_comm]
  rw [sub_add_cancel]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem covGrad_rawConnLap_curry_eq_swap_add_residual_covariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) (T₀ : SmoothCcTensor g 0 s)
    (x : M) (w : TangentSpace I x) :
    tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g 0 s
            (rawTensorConnLapSmooth g 0 s T₀)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w =
      fixedFrameSwapTraceUnitCovariantTensor (I := I) (M := M) g s T₀ x w +
        covGradRoughLapMovingFrameResidualCovariantTensor (I := I) (M := M) g s T₀ x w := by
  rw [covGrad_rawConnLap_unit_eval_curry_covariantTensor (I := I) (M := M) g s T₀ x w]
  exact rhs_curry_eq_swap_add_residual_covariantTensor (I := I) (M := M) g s T₀ x w

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] in
lemma frame_trace_third_eq_swap_unit_covariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) (T₀ : SmoothCcTensor g 0 s)
    (x : M) (w : TangentSpace I x) :
    (∑ i : Fin (Module.finrank ℝ E),
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
            (covApply (tensorCov (I := I) g 0 s)
              (smoothExtensionTangent (I := I) x w) (fun y : M => T₀.toSection y))) x
          (smoothOrthoFrame (I := I) g x i x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      (∑ i : Fin (Module.finrank ℝ E),
          (tensorCov (I := I) g 0 s).toFun
            (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
              (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
                (fun y : M => T₀.toSection y))) x
            (smoothExtensionTangent (I := I) x w x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) +
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          tensorThirdOrderCurvatureDefect (I := I) g 0 s (smoothExtensionTangent (I := I) x w)
            (fun y : M => T₀.toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
  classical
  have hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (smoothExtensionTangent (I := I) x w)) :=
    smoothExtensionTangent_contMDiff x w
  have hT₀ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 s ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorRSModel 0 s ℝ E)
        (E := fun z : M => TensorRSSpace 0 s I z) b (T₀.toSection b)) :=
    T₀.toSection.contMDiff
  have hswap := frame_trace_thirdCovDeriv_swap (I := I) g 0 s
    (W := smoothExtensionTangent (I := I) x w) (T := fun y : M => T₀.toSection y) (x := x)
    hW hT₀
  have happ := congrArg
    (fun (φ : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x) =>
      φ (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) hswap
  simpa only [sum_apply, add_apply] using happ

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem frame_trace_thirdW_eq_covGrad_rawConnLap_sub_residual_add_curv_covariantTensor
    (g : SmoothRiemannianMetric I M) (s : ℕ) (T₀ : SmoothCcTensor g 0 s)
    (x : M) (w : TangentSpace I x) :
    (∑ i : Fin (Module.finrank ℝ E),
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
            (covApply (tensorCov (I := I) g 0 s)
              (smoothExtensionTangent (I := I) x w) (fun y : M => T₀.toSection y))) x
          (smoothOrthoFrame (I := I) g x i x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      tensor0SCurry (I := I) (M := M) s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            (covGrad (I := I) (M := M) g 0 s
              (rawTensorConnLapSmooth g 0 s T₀)).toSection x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w -
        covGradRoughLapMovingFrameResidualCovariantTensor (I := I) (M := M) g s T₀ x w +
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          tensorThirdOrderCurvatureDefect (I := I) g 0 s (smoothExtensionTangent (I := I) x w)
            (fun y : M => T₀.toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
  rw [frame_trace_third_eq_swap_unit_covariantTensor (I := I) (M := M) g s T₀ x w]
  rw [show
      (∑ i : Fin (Module.finrank ℝ E),
          (tensorCov (I := I) g 0 s).toFun
            (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
              (covApply (tensorCov (I := I) g 0 s) (smoothOrthoFrame (I := I) g x i)
                (fun y : M => T₀.toSection y))) x
            (smoothExtensionTangent (I := I) x w x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
        fixedFrameSwapTraceUnitCovariantTensor (I := I) (M := M) g s T₀ x w from rfl]
  rw [show fixedFrameSwapTraceUnitCovariantTensor (I := I) (M := M) g s T₀ x w =
        tensor0SCurry (I := I) (M := M) s x
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
              (covGrad (I := I) (M := M) g 0 s
                (rawTensorConnLapSmooth g 0 s T₀)).toSection x)
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w -
          covGradRoughLapMovingFrameResidualCovariantTensor (I := I) (M := M) g s T₀ x w from by
      rw [covGrad_rawConnLap_curry_eq_swap_add_residual_covariantTensor (I := I) (M := M) g s T₀ x w]
      rw [add_sub_cancel_right]]

end Curvature
end Geometry
end DifferentialGeometry

end
