module

public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.GradientField

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
    CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

local instance MetricCompatibility.Commutation.FirstOrder.leviCivitaConnection_isContMDiff (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (leviCivitaConnection (I := I) g) ∞ :=
  LeviCivita_isContMDiff (I := I) g

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def unitEvalSection
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) :
    Π y : M, Tensor0SSpace s I y :=
  fun y : M =>
    (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace s I y from S.toSection y)
      (unitZeroSec (I := I) (M := M) y)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
@[simp] lemma unitEvalSection_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (y : M) :
    unitEvalSection (I := I) (M := M) g s S y =
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace s I y from S.toSection y)
        (unitZeroSec (I := I) (M := M) y) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
lemma tensor0S_curry_covGradBundleEquiv_unit
    (s : ℕ) (x : M) (Φ : TangentSpace I x →L[ℝ] TensorRSSpace 0 s I x)
    (v : TangentSpace I x) :
    tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          covGradBundleEquiv (I := I) (M := M) 0 s x Φ)
          (unitZeroSec (I := I) (M := M) x)) v =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from Φ v)
        (unitZeroSec (I := I) (M := M) x) := by
  classical
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  rw [show Tensor0SSpace.toModel
      (tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          covGradBundleEquiv (I := I) (M := M) 0 s x Φ)
          (unitZeroSec (I := I) (M := M) x)) v) m =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          covGradBundleEquiv (I := I) (M := M) 0 s x Φ)
          (unitZeroSec (I := I) (M := M) x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v) m) by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          covGradBundleEquiv (I := I) (M := M) 0 s x Φ)
          (unitZeroSec (I := I) (M := M) x))
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v) m]
  rw [covGradBundleEquiv_apply_toModel (I := I) (M := M) 0 s x Φ
    (unitZeroSec (I := I) (M := M) x)
    (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v) m)]
  simp only [Fin.cons_zero, Matrix.vecTail, ContinuousLinearEquiv.symm_apply_apply]
  rw [show (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v) m ∘
      Fin.succ) = m from funext (fun j => by simp [Fin.cons_succ])]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
lemma curriedSection_unitGradFieldCovariantTensor_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s) (x : M)
    (w : TangentSpace I x) :
    Tensor0SNabla.curriedSection I M (unitGradFieldCovariantTensor (I := I) (M := M) g s S) x w =
      (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
        (unitEvalSection (I := I) (M := M) g s S) x w := by
  rw [curry_unitGradFieldCovariantTensor_eq (I := I) (M := M) g s S x w]
  rw [tensorCovDerivAt_def (I := I) (M := M) g 0 s S x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x w)]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  exact covDeriv_unit_eval_eq (I := I) (M := M) g s S.toSection x w

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
lemma curriedSection_unitGradFieldCovariantTensor_eq_covApply_abstract
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    (Z : Π b : M, TangentSpace I b) :
    (fun y : M => Tensor0SNabla.curriedSection I M
        (unitGradFieldCovariantTensor (I := I) (M := M) g s S) y (Z y)) =
      covApply (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) Z
        (unitEvalSection (I := I) (M := M) g s S) := by
  funext y
  rw [curriedSection_unitGradFieldCovariantTensor_apply (I := I) (M := M) g s S y (Z y), covApply_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSecondCovDeriv_unit_eval
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {B : Π b : M, TangentSpace I b}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B)) (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        tensorSecondCovDeriv (I := I) g 0 s B B
          (fun y : M => S.toSection y) x)
        (unitZeroSec (I := I) (M := M) x) =
      (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
          (covApply (Tensor0SNabla.tensor0SCovariantDerivative I M s
              (leviCivitaConnection (I := I) g)) B
            (unitEvalSection (I := I) (M := M) g s S)) x (B x) -
        (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
          (unitEvalSection (I := I) (M := M) g s S) x
          ((leviCivitaConnection (I := I) g).toFun B x (B x)) := by
  classical
  rw [tensorSecondCovDeriv_def]
  simp only [LeviCivita_eq_leviCivitaConnection]
  rw [sub_apply]
  congr 1
  · set σ : Cₛ^∞⟮I; TensorRSModel 0 s ℝ E, (fun y : M => TensorRSSpace 0 s I y)⟯ :=
      ContMDiffSection.mk
        (fun y : M => covApply (tensorCov (I := I) g 0 s) B (fun z : M => S.toSection z) y)
        (covApplyRS_contMDiff (I := I) g 0 s S.toSection.contMDiff hB) with hσ
    have h1 := covDeriv_unit_eval_eq (I := I) (M := M) g s σ x (B x)
    have hσapp : ∀ y, σ y =
        covApply (tensorCov (I := I) g 0 s) B (fun z : M => S.toSection z) y := fun y => rfl
    simp only [hσapp] at h1
    rw [h1]
    rw [covApply_unit_eval_eq (I := I) (M := M) g s S.toSection B]
    rfl
  · rw [covDeriv_unit_eval_eq (I := I) (M := M) g s S.toSection x
      ((leviCivitaConnection (I := I) g).toFun B x (B x))]
    rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
lemma contMDiff_unitEvalSection (g : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g 0 s) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
        (E := fun z : M => Tensor0SSpace s I z) y
        (unitEvalSection (I := I) (M := M) g s S y)) := by
  classical
  have hϕ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel s ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun z : M => (Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace s I z)) y
        ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace s I y from S.toSection y))) :=
    S.toSection.contMDiff
  have hv : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel 0 ℝ E)
        (E := fun z : M => Tensor0SSpace 0 I z) y
        (unitZeroSec (I := I) (M := M) y)) :=
    contMDiff_unitZeroSection (I := I) (M := M)
  exact ContMDiff.clm_bundle_apply (b := fun y : M => y)
    (E₁ := fun z : M => Tensor0SSpace 0 I z) (E₂ := fun z : M => Tensor0SSpace s I z)
    (F₁ := Tensor0SModel 0 ℝ E) (F₂ := Tensor0SModel s ℝ E) hϕ hv

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
lemma covGrad_covDeriv_leadingSlot_eq_abstractHess
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {Y Z : Π b : M, TangentSpace I b}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z)) (x : M) :
    tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (tensorCov (I := I) g 0 (s + 1)).toFun
            (fun z : M => (covGrad (I := I) (M := M) g 0 s S).toSection z) x (Y x))
          (unitZeroSec (I := I) (M := M) x)) (Z x) =
      (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
          (covApply (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) Z
            (unitEvalSection (I := I) (M := M) g s S)) x (Y x) -
        (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
          (unitEvalSection (I := I) (M := M) g s S) x
          ((leviCivitaConnection (I := I) g).toFun Z x (Y x)) := by
  classical
  rw [show
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (tensorCov (I := I) g 0 (s + 1)).toFun
          (fun z : M => (covGrad (I := I) (M := M) g 0 s S).toSection z) x (Y x))
        (unitZeroSec (I := I) (M := M) x) =
      (Tensor0SNabla.tensor0SCovariantDerivative I M (s + 1) (leviCivitaConnection (I := I) g)).toFun
        (unitGradFieldCovariantTensor (I := I) (M := M) g s S) x (Y x) from
    covDeriv_unit_eval_eq (I := I) (M := M) g (s + 1)
      (covGrad (I := I) (M := M) g 0 s S).toSection x (Y x)]
  have hcurl := curry_covDeriv_succ_eq_covDeriv_curriedSection_sub_connCorrection (I := I) (M := M) g s
    (unitGradFieldCovariantTensor (I := I) (M := M) g s S) (Vfield := Y) (Y := Z) (x := x)
    ((contMDiff_curried_unitGradFieldCovariantTensor (I := I) (M := M) g s S x).mdifferentiableAt (by simp))
    ((hY x).mdifferentiableAt (by simp)) ((hZ x).mdifferentiableAt (by simp))
  simp only [LeviCivita_eq_leviCivitaConnection] at hcurl
  rw [hcurl]
  rw [curriedSection_unitGradFieldCovariantTensor_eq_covApply_abstract (I := I) (M := M) g s S Z]
  rw [curriedSection_unitGradFieldCovariantTensor_apply (I := I) (M := M) g s S x
    ((leviCivitaConnection (I := I) g).toFun Z x (Y x))]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma covGrad_covDeriv_inner_leadingSlot_eq_abstractIter
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {Y : Π b : M, TangentSpace I b}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) (x : M) (w : TangentSpace I x) :
    tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          covGradBundleEquiv (I := I) (M := M) 0 s x
            ((tensorCov (I := I) g 0 s).toFun
              (covApply (tensorCov (I := I) g 0 s) Y (fun z : M => S.toSection z)) x))
          (unitZeroSec (I := I) (M := M) x)) w =
      (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
          (covApply (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) Y
            (unitEvalSection (I := I) (M := M) g s S)) x w := by
  classical
  rw [tensor0S_curry_covGradBundleEquiv_unit (I := I) (M := M) s x
    ((tensorCov (I := I) g 0 s).toFun
      (covApply (tensorCov (I := I) g 0 s) Y (fun z : M => S.toSection z)) x) w]
  set σ : Cₛ^∞⟮I; TensorRSModel 0 s ℝ E, (fun y : M => TensorRSSpace 0 s I y)⟯ :=
    ContMDiffSection.mk
      (fun y : M => covApply (tensorCov (I := I) g 0 s) Y (fun z : M => S.toSection z) y)
      (covApplyRS_contMDiff (I := I) g 0 s S.toSection.contMDiff hY) with hσ
  have hσapp : ∀ y, σ y =
      covApply (tensorCov (I := I) g 0 s) Y (fun z : M => S.toSection z) y := fun y => rfl
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) Y (fun z : M => S.toSection z)) x w)
        (unitZeroSec (I := I) (M := M) x) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        (tensorCov (I := I) g 0 s).toFun (fun y : M => σ y) x w)
        (unitZeroSec (I := I) (M := M) x) from by
    rw [show (fun y : M => σ y) =
      (covApply (tensorCov (I := I) g 0 s) Y (fun z : M => S.toSection z)) from
      funext (fun y => hσapp y)]]
  rw [covDeriv_unit_eval_eq (I := I) (M := M) g s σ x w]
  rw [show (fun y : M => (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace s I y from σ y)
        (unitZeroSec (I := I) (M := M) y)) =
      covApply (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) Y
        (unitEvalSection (I := I) (M := M) g s S) from by
    funext y
    rw [hσapp y, covApply_apply, covApply_apply]
    rw [show (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace s I y from
          (tensorCov (I := I) g 0 s) (fun z : M => S.toSection z) y (Y y))
          (unitZeroSec (I := I) (M := M) y) =
        ((tensorRSCovariantDerivative I M 0 s (leviCivitaConnection (I := I) g))
          (fun z : M => S.toSection z) y (Y y))
          (unitZeroSec (I := I) (M := M) y) from rfl]
    have heval := covDeriv_unit_eval_eq (I := I) (M := M) g s S.toSection y (Y y)
    simp only [LeviCivita_eq_leviCivitaConnection] at heval
    rw [heval]
    rfl]
  simp only [LeviCivita_eq_leviCivitaConnection]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem covGrad_covDeriv_leadingSlot_commutation
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {Y Z : Π b : M, TangentSpace I b}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z)) (x : M) :
    tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (tensorCov (I := I) g 0 (s + 1)).toFun
            (fun z : M => (covGrad (I := I) (M := M) g 0 s S).toSection z) x (Y x))
          (unitZeroSec (I := I) (M := M) x)) (Z x) -
      tensor0SCurry (I := I) (M := M) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          covGradBundleEquiv (I := I) (M := M) 0 s x
            ((tensorCov (I := I) g 0 s).toFun
              (covApply (tensorCov (I := I) g 0 s) Y (fun z : M => S.toSection z)) x))
          (unitZeroSec (I := I) (M := M) x)) (Z x) =
      riemannSec (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)) Y Z
          (unitEvalSection (I := I) (M := M) g s S) x -
        (Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g)).toFun
          (unitEvalSection (I := I) (M := M) g s S) x
          ((leviCivitaConnection (I := I) g).toFun Y x (Z x)) := by
  classical
  set nab := Tensor0SNabla.tensor0SCovariantDerivative I M s (leviCivitaConnection (I := I) g) with hnab
  set V := unitEvalSection (I := I) (M := M) g s S with hV
  rw [covGrad_covDeriv_leadingSlot_eq_abstractHess (I := I) (M := M) g s S hY hZ x]
  rw [covGrad_covDeriv_inner_leadingSlot_eq_abstractIter (I := I) (M := M) g s S hY x (Z x)]
  rw [riemannSec_def nab Y Z V x]
  have hbr : (leviCivitaConnection (I := I) g).toFun Z x (Y x) -
      (leviCivitaConnection (I := I) g).toFun Y x (Z x) = VectorField.mlieBracket I Y Z x :=
    (CovariantDerivative.torsion_eq_zero_iff (cov := leviCivitaConnection (I := I) g)).mp
      (LeviCivita_torsion_eq_zero (I := I) g)
      ((hY x).mdifferentiableAt (by simp)) ((hZ x).mdifferentiableAt (by simp))
  have hdir : (leviCivitaConnection (I := I) g).toFun Z x (Y x) =
      VectorField.mlieBracket I Y Z x + (leviCivitaConnection (I := I) g).toFun Y x (Z x) := by
    rw [← hbr]; abel
  rw [hdir, map_add]
  abel

end Connection
end Geometry
end DifferentialGeometry

end
