module

public import DifferentialGeometry.Geometry.Operator.TensorSlotCurryLeibniz
public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.GradientField

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (tensor00Scalar tensor00Scalar_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry (tensor0SAsRS_apply tensor0SToTensorRS)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

open Bundle Manifold
open scoped ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]


omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
lemma secondCovDeriv_section_contMDiff' (g : SmoothRiemannianMetric I M) (k : ℕ)
    {T : Π b : M, TensorRSSpace 0 k I b}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 k ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 k ℝ E)
        (E := fun z : M => TensorRSSpace 0 k I z) y (T y)))
    {B : Π b : M, TangentSpace I b}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, B b⟩ : TotalSpace E (TangentSpace I)))) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 k ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 k ℝ E)
        (E := fun z : M => TensorRSSpace 0 k I z) y
        (tensorSecondCovDeriv (I := I) g 0 k B B T y)) := by
  have h1 := covApplyRS_contMDiff (I := I) g 0 k
    (covApplyRS_contMDiff (I := I) g 0 k hT hB) hB
  have h2 := covApplyRS_contMDiff (I := I) g 0 k hT
    (covApply_contMDiff (cov := leviCivitaConnection (I := I) g) hB hB)
  refine (h1.sub_section h2).congr fun y => ?_
  rfl

def secondCovDerivCc (g : SmoothRiemannianMetric I M) (k : ℕ)
    {V : Π b : M, TangentSpace I b}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, V b⟩ : TotalSpace E (TangentSpace I))))
    (T : SmoothCcTensor g 0 k) : SmoothCcTensor g 0 k where
  toSection :=
    { toFun := fun x : M => tensorSecondCovDeriv (I := I) g 0 k V V
        (fun y : M => T.toSection y) x
      contMDiff_toFun := secondCovDeriv_section_contMDiff' (I := I) (M := M) g k
        (T := fun y : M => T.toSection y) T.toSection.contMDiff hV }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
@[simp] lemma secondCovDerivCc_toSection_apply (g : SmoothRiemannianMetric I M) (k : ℕ)
    {V : Π b : M, TangentSpace I b}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, V b⟩ : TotalSpace E (TangentSpace I))))
    (T : SmoothCcTensor g 0 k) (x : M) :
    (secondCovDerivCc (I := I) (M := M) g k hV T).toSection x =
      tensorSecondCovDeriv (I := I) g 0 k V V (fun y : M => T.toSection y) x := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
private lemma tensor00Scalar_unitZeroSec (x : M) :
    tensor00Scalar (I := I) (M := M) x (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) = 1 := by
  rw [tensor00Scalar_apply (I := I) (M := M) x _ (fun k : Fin 0 => k.elim0)]
  rw [show ((DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) (fun k : Fin 0 => k.elim0) : ℝ) =
      Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) (fun k : Fin 0 => k.elim0) from rfl]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec_apply (I := I) (M := M) x, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.constOfIsEmpty_apply]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] in
lemma tensor0S_eq_of_toModel_eq {t : ℕ} {x : M} {T T' : Tensor0SSpace t I x}
    (h : ∀ v : Fin t → E, Tensor0SSpace.toModel T v = Tensor0SSpace.toModel T' v) : T = T' :=
  Tensor0SSpace.toModel_injective (ContinuousMultilinearMap.ext h)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
private lemma tensor0S_zero_span (x : M) (τ : Tensor0SSpace 0 I x) :
    τ = tensor00Scalar (I := I) (M := M) x τ • DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x := by
  apply tensor0S_eq_of_toModel_eq (I := I) (M := M)
  intro v
  rw [show v = (fun k : Fin 0 => k.elim0) from funext (fun k => k.elim0)]
  rw [Tensor0SSpace.toModel_smul, smul_apply]
  rw [show Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
      (fun k : Fin 0 => k.elim0) = 1 from by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec_apply (I := I) (M := M) x, Tensor0SSpace.toModel_ofModel,
      ContinuousMultilinearMap.constOfIsEmpty_apply]]
  rw [show Tensor0SSpace.toModel τ (fun k : Fin 0 => k.elim0) =
      tensor00Scalar (I := I) (M := M) x τ from
    (tensor00Scalar_apply (I := I) (M := M) x τ (fun k : Fin 0 => k.elim0)).symm]
  rw [smul_eq_mul, mul_one]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
lemma tensor0SToTensorRS_unitZeroSec (t : ℕ) (x : M) (W : TensorRSSpace 0 t I x) :
    tensor0SToTensorRS (I := I) (M := M) x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from W)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) = W := by
  apply ContinuousLinearMap.ext
  intro τ
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
        tensor0SToTensorRS (I := I) (M := M) x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from W)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))) τ =
      tensor00Scalar (I := I) (M := M) x τ •
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from W)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) from
    tensor0SAsRS_apply (I := I) (M := M) x _ τ]
  conv_rhs => rw [tensor0S_zero_span (I := I) (M := M) x τ]
  rw [ContinuousLinearMap.map_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private lemma tensor0SAsRS_sub (t : ℕ) (x : M) (C D : Tensor0SSpace t I x) :
    tensor0SToTensorRS (I := I) (M := M) x (C - D) =
      tensor0SToTensorRS (I := I) (M := M) x C - tensor0SToTensorRS (I := I) (M := M) x D := by
  have h : (tensor0SToTensorRS (I := I) (M := M) x (C - D) :
        Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x) =
      (tensor0SToTensorRS (I := I) (M := M) x C :
        Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x) -
        (tensor0SToTensorRS (I := I) (M := M) x D :
          Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x) := by
    apply ContinuousLinearMap.ext
    intro τ
    change tensor00Scalar (I := I) (M := M) x τ • (C - D) =
      tensor00Scalar (I := I) (M := M) x τ • C - tensor00Scalar (I := I) (M := M) x τ • D
    apply tensor0S_eq_of_toModel_eq (I := I) (M := M)
    intro v
    rw [Tensor0SSpace.toModel_smul, Tensor0SSpace.toModel_sub, Tensor0SSpace.toModel_sub,
      Tensor0SSpace.toModel_smul, Tensor0SSpace.toModel_smul]
    simp only [smul_apply, sub_apply,
      smul_eq_mul]
    ring
  exact h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] in
private lemma rs_sub_apply' {t : ℕ} {x : M} (A B : TensorRSSpace 0 t I x)
    (τ : Tensor0SSpace 0 I x) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from A - B) τ =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from A) τ -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from B) τ := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] in
private lemma rs_add_apply' {t : ℕ} {x : M} (A B : TensorRSSpace 0 t I x)
    (τ : Tensor0SSpace 0 I x) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from A + B) τ =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from A) τ +
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from B) τ := rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
private lemma tensorCov_toFun_sub (g : SmoothRiemannianMetric I M) (k : ℕ)
    {P Q : Π y : M, TensorRSSpace 0 k I y} {x : M}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 k ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 k ℝ E)
        (E := fun z : M => TensorRSSpace 0 k I z) y (P y)))
    (hQ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 k ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 k ℝ E)
        (E := fun z : M => TensorRSSpace 0 k I z) y (Q y))) :
    (tensorCov (I := I) g 0 k).toFun (fun y : M => P y - Q y) x =
      (tensorCov (I := I) g 0 k).toFun P x - (tensorCov (I := I) g 0 k).toFun Q x := by
  have hPQAt : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel 0 k ℝ E))
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 k ℝ E)
        (E := fun z : M => TensorRSSpace 0 k I z) y (P y - Q y)) x :=
    ((hP.sub_section hQ) x).mdifferentiableAt (by simp)
  have hQAt : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel 0 k ℝ E))
      (fun y : M => TotalSpace.mk' (TensorRSModel 0 k ℝ E)
        (E := fun z : M => TensorRSSpace 0 k I z) y (Q y)) x :=
    (hQ x).mdifferentiableAt (by simp)
  have hadd := (tensorCov (I := I) g 0 k).isCovariantDerivativeOnUniv.add
    (σ := fun y : M => P y - Q y) (σ' := Q) hPQAt hQAt
  rw [show ((fun y : M => P y - Q y) + Q) = P from
    funext fun y => sub_add_cancel (P y) (Q y)] at hadd
  exact eq_sub_of_add_eq hadd.symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma curry_covGrad_unit_read (g : SmoothRiemannianMetric I M) (k : ℕ)
    (P : SmoothCcTensor g 0 k) (y : M) (w : TangentSpace I y) :
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) k y
        ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (k + 1) I y from
          (covGrad (I := I) (M := M) g 0 k P).toSection y)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) w =
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace k I y from
        (tensorCov (I := I) g 0 k).toFun (fun z : M => P.toSection z) y w)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) :=
  curry_unitGradFieldCovariantTensor_eq (I := I) (M := M) g k P y w

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma slotRead_covGrad_dir (g : SmoothRiemannianMetric I M) (k : ℕ)
    (P : SmoothCcTensor g 0 k) (y : M) (w : TangentSpace I y) :
    tensor0SToTensorRS (I := I) (M := M) y
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) k y
          ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (k + 1) I y from
            (covGrad (I := I) (M := M) g 0 k P).toSection y)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) w) =
      (tensorCov (I := I) g 0 k).toFun (fun z : M => P.toSection z) y w := by
  rw [curry_covGrad_unit_read (I := I) (M := M) g k P y w]
  exact tensor0SToTensorRS_unitZeroSec (I := I) (M := M) k y _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma slotRead_covGrad_section (g : SmoothRiemannianMetric I M) (k : ℕ)
    (P : SmoothCcTensor g 0 k) (B : Π b : M, TangentSpace I b) :
    (fun y : M => tensor0SToTensorRS (I := I) (M := M) y
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) k y
          ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (k + 1) I y from
            (covGrad (I := I) (M := M) g 0 k P).toSection y)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) (B y))) =
      covApply (tensorCov (I := I) g 0 k) B (fun z : M => P.toSection z) := by
  funext y
  exact slotRead_covGrad_dir (I := I) (M := M) g k P y (B y)

private def covApplyCovGradCc (g : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g 0 s) {V : Π b : M, TangentSpace I b}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, V b⟩ : TotalSpace E (TangentSpace I)))) :
    SmoothCcTensor g 0 (s + 1) where
  toSection :=
    { toFun := fun y : M => covApply (tensorCov (I := I) g 0 (s + 1)) V
        (fun z : M => (covGrad (I := I) (M := M) g 0 s S).toSection z) y
      contMDiff_toFun := covApplyRS_contMDiff (I := I) g 0 (s + 1)
        (covGrad (I := I) (M := M) g 0 s S).toSection.contMDiff hV }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma covApply_covApplyCovGradCc_slot_read
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {V X : Π b : M, TangentSpace I b}
    (hVs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, V b⟩ : TotalSpace E (TangentSpace I))))
    (hXs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, X b⟩ : TotalSpace E (TangentSpace I))))
    (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        covApply (tensorCov (I := I) g 0 s) V
          (fun y : M => tensor0SToTensorRS (I := I) (M := M) y
            ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
              ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
                (covApplyCovGradCc (I := I) (M := M) g s S hVs).toSection y)
                (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) (X y))) x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) V
            (covApply (tensorCov (I := I) g 0 s) X (fun z : M => S.toSection z))) x
          (V x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V X)
            (fun z : M => S.toSection z)) x (V x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
  have : IsManifold I 2 M := by
    have h_le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast
    exact IsManifold.of_le h_le
  have hSAt := S.toSection.contMDiff
  have hXV := covApply_contMDiff (cov := leviCivitaConnection (I := I) g) hVs hXs
  have hρ0 := slotRead_covGrad_section (I := I) (M := M) g s S X
  have hρ1 : (fun y : M => tensor0SToTensorRS (I := I) (M := M) y
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
        ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
          (covApplyCovGradCc (I := I) (M := M) g s S hVs).toSection y)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) (X y))) =
      (fun y : M =>
        covApply (tensorCov (I := I) g 0 s) V
          (covApply (tensorCov (I := I) g 0 s) X (fun z : M => S.toSection z)) y -
        covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V X)
          (fun z : M => S.toSection z) y) := by
    funext y
    rw [show (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
        (covApplyCovGradCc (I := I) (M := M) g s S hVs).toSection y) =
        (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
          covApply (tensorCov (I := I) g 0 (s + 1)) V
            (fun z : M => (covGrad (I := I) (M := M) g 0 s S).toSection z) y) from rfl]
    rw [Operator.tensor0S_curry_covApply_slot0_leibniz_fib (I := I) (M := M) g s
      (covGrad (I := I) (M := M) g 0 s S) hVs hXs y]
    rw [tensor0SAsRS_sub (I := I) (M := M) s y]
    rw [tensor0SToTensorRS_unitZeroSec (I := I) (M := M) s y]
    rw [show tensor0SToTensorRS (I := I) (M := M) y
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
          ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
            (covGrad (I := I) (M := M) g 0 s S).toSection y)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)))
          ((leviCivitaConnection (I := I) g).toFun X y (V y))) =
        (tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) y
          ((leviCivitaConnection (I := I) g).toFun X y (V y)) from
      slotRead_covGrad_dir (I := I) (M := M) g s S y
        ((leviCivitaConnection (I := I) g).toFun X y (V y))]
    rw [hρ0]
    rfl
  rw [show covApply (tensorCov (I := I) g 0 s) V
      (fun y : M => tensor0SToTensorRS (I := I) (M := M) y
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
          ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
            (covApplyCovGradCc (I := I) (M := M) g s S hVs).toSection y)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) (X y))) x =
      (tensorCov (I := I) g 0 s).toFun
        (fun y : M => tensor0SToTensorRS (I := I) (M := M) y
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
            ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
              (covApplyCovGradCc (I := I) (M := M) g s S hVs).toSection y)
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) (X y))) x (V x) from rfl]
  rw [hρ1]
  rw [tensorCov_toFun_sub (I := I) (M := M) g s
    (P := covApply (tensorCov (I := I) g 0 s) V
      (covApply (tensorCov (I := I) g 0 s) X (fun z : M => S.toSection z)))
    (Q := covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V X)
      (fun z : M => S.toSection z))
    (covApplyRS_contMDiff (I := I) g 0 s
      (covApplyRS_contMDiff (I := I) g 0 s hSAt hXs) hVs)
    (covApplyRS_contMDiff (I := I) g 0 s hSAt hXV)]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma covApplyCovGradCc_connection_slot_read
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {V X : Π b : M, TangentSpace I b}
    (hVs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, V b⟩ : TotalSpace E (TangentSpace I))))
    (hXs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, X b⟩ : TotalSpace E (TangentSpace I))))
    (x : M) :
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covApplyCovGradCc (I := I) (M := M) g s S hVs).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)))
        ((leviCivitaConnection (I := I) g).toFun X x (V x)) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V X)
            (fun z : M => S.toSection z)) x (V x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        (tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) x
          ((leviCivitaConnection (I := I) g).toFun (covApply (leviCivitaConnection (I := I) g) V X) x
            (V x)))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
  have : IsManifold I 2 M := by
    have h_le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast
    exact IsManifold.of_le h_le
  have hXV := covApply_contMDiff (cov := leviCivitaConnection (I := I) g) hVs hXs
  have hρ0' := slotRead_covGrad_section (I := I) (M := M) g s S
    (covApply (leviCivitaConnection (I := I) g) V X)
  have hM3c := Operator.tensor0S_curry_covApply_slot0_leibniz_fib (I := I) (M := M) g s
    (covGrad (I := I) (M := M) g 0 s S) hVs hXV x
  have hq2pre : (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (covApplyCovGradCc (I := I) (M := M) g s S hVs).toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)))
      ((leviCivitaConnection (I := I) g).toFun X x (V x)) =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          covApply (tensorCov (I := I) g 0 (s + 1)) V
            (fun y : M => (covGrad (I := I) (M := M) g 0 s S).toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)))
        (covApply (leviCivitaConnection (I := I) g) V X x) := rfl
  rw [hq2pre, hM3c]
  rw [show covApply (tensorCov (I := I) g 0 s) V
      (fun y : M => tensor0SToTensorRS (I := I) (M := M) y
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
          ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
            (covGrad (I := I) (M := M) g 0 s S).toSection y)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)))
          (covApply (leviCivitaConnection (I := I) g) V X y))) x =
      (tensorCov (I := I) g 0 s).toFun
        (covApply (tensorCov (I := I) g 0 s)
          (covApply (leviCivitaConnection (I := I) g) V X)
          (fun z : M => S.toSection z)) x (V x) from by
    rw [covApply_apply, hρ0']]
  rw [show (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (covGrad (I := I) (M := M) g 0 s S).toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)))
      ((leviCivitaConnection (I := I) g).toFun (covApply (leviCivitaConnection (I := I) g) V X) x
        (V x)) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        (tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) x
          ((leviCivitaConnection (I := I) g).toFun
            (covApply (leviCivitaConnection (I := I) g) V X) x (V x)))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) from
    curry_covGrad_unit_read (I := I) (M := M) g s S x
      ((leviCivitaConnection (I := I) g).toFun (covApply (leviCivitaConnection (I := I) g) V X) x
        (V x))]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  in
private lemma riemannOp_self_eq_connection_covApply
    (g : SmoothRiemannianMetric I M) {V X : Π b : M, TangentSpace I b}
    (hVs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, V b⟩ : TotalSpace E (TangentSpace I))))
    (hXs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, X b⟩ : TotalSpace E (TangentSpace I))))
    (x : M) :
    riemannOp (leviCivitaConnection (I := I) g) x (V x) (X x) (V x) =
      (leviCivitaConnection (I := I) g).toFun (covApply (leviCivitaConnection (I := I) g) X V) x (V x) -
      (leviCivitaConnection (I := I) g).toFun (covApply (leviCivitaConnection (I := I) g) V V) x (X x) -
      ((leviCivitaConnection (I := I) g).toFun V x (covApply (leviCivitaConnection (I := I) g) V X x) -
        (leviCivitaConnection (I := I) g).toFun V x (covApply (leviCivitaConnection (I := I) g) X V x)) := by
  have : IsManifold I 2 M := by
    have h_le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast
    exact IsManifold.of_le h_le
  have hbrx : VectorField.mlieBracket I V X x =
      covApply (leviCivitaConnection (I := I) g) V X x - covApply (leviCivitaConnection (I := I) g) X V x :=
    (covApply_sub_eq_mlieBracket (leviCivitaConnection (I := I) g)
      (leviCivitaConnection_torsion_eq_zero (I := I) g)
      ((hVs x).mdifferentiableAt (by simp)) ((hXs x).mdifferentiableAt (by simp))).symm
  rw [← riemannSec_eq_riemannOp_smooth (cov := leviCivitaConnection (I := I) g) hVs hXs hVs]
  rw [riemannSec_def, hbrx, map_sub]

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma secondCovDeriv_covGrad_sub_covGrad_secondCovDeriv_slot0_expansion
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {V X : Π b : M, TangentSpace I b}
    (hVs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, V b⟩ : TotalSpace E (TangentSpace I))))
    (hXs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, X b⟩ : TotalSpace E (TangentSpace I))))
    (x : M) :
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          tensorSecondCovDeriv (I := I) g 0 (s + 1) V V
            (fun y : M => (covGrad (I := I) (M := M) g 0 s S).toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))) (X x) -
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g 0 s
            (secondCovDerivCc (I := I) (M := M) g s hVs S)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))) (X x) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) V
            (covApply (tensorCov (I := I) g 0 s) X (fun z : M => S.toSection z))) x
          (V x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V X)
            (fun z : M => S.toSection z)) x (V x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (tensorCov (I := I) g 0 s).toFun
            (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V X)
              (fun z : M => S.toSection z)) x (V x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) x
            ((leviCivitaConnection (I := I) g).toFun (covApply (leviCivitaConnection (I := I) g) V X) x
              (V x)))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) -
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (tensorCov (I := I) g 0 s).toFun
            (covApply (tensorCov (I := I) g 0 s) X (fun z : M => S.toSection z)) x
            (covApply (leviCivitaConnection (I := I) g) V V x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) x
            ((leviCivitaConnection (I := I) g).toFun X x
              (covApply (leviCivitaConnection (I := I) g) V V x)))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) -
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (tensorCov (I := I) g 0 s).toFun
            (covApply (tensorCov (I := I) g 0 s) V
              (covApply (tensorCov (I := I) g 0 s) V (fun z : M => S.toSection z))) x
            (X x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (tensorCov (I := I) g 0 s).toFun
            (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V V)
              (fun z : M => S.toSection z)) x (X x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) := by
  have : IsManifold I 2 M := by
    have h_le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast
    exact IsManifold.of_le h_le
  have hSAt := S.toSection.contMDiff
  have hW := covApply_contMDiff (cov := leviCivitaConnection (I := I) g) hVs hVs
  have hρ0 := slotRead_covGrad_section (I := I) (M := M) g s S X
  have hM3a := Operator.tensor0S_curry_covApply_slot0_leibniz_fib (I := I) (M := M) g s
    (covApplyCovGradCc (I := I) (M := M) g s S hVs) hVs hXs x
  have hM3b := Operator.tensor0S_curry_covApply_slot0_leibniz_fib (I := I) (M := M) g s
    (covGrad (I := I) (M := M) g 0 s S) hW hXs x
  have hD2split : tensorSecondCovDeriv (I := I) g 0 (s + 1) V V
      (fun y : M => (covGrad (I := I) (M := M) g 0 s S).toSection y) x =
      covApply (tensorCov (I := I) g 0 (s + 1)) V
        (fun y : M => (covApplyCovGradCc (I := I) (M := M) g s S hVs).toSection y) x -
      covApply (tensorCov (I := I) g 0 (s + 1)) (covApply (leviCivitaConnection (I := I) g) V V)
        (fun y : M => (covGrad (I := I) (M := M) g 0 s S).toSection y) x := by
    rw [tensorSecondCovDeriv_def]
    rfl
  have hL2a := curry_covGrad_unit_read (I := I) (M := M) g s
    (secondCovDerivCc (I := I) (M := M) g s hVs S) x (X x)
  have hsecP : (fun z : M =>
      (secondCovDerivCc (I := I) (M := M) g s hVs S).toSection z) =
      (fun z : M =>
        covApply (tensorCov (I := I) g 0 s) V
          (covApply (tensorCov (I := I) g 0 s) V (fun y : M => S.toSection y)) z -
        covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V V)
          (fun y : M => S.toSection y) z) := by
    funext z
    rw [show (secondCovDerivCc (I := I) (M := M) g s hVs S).toSection z =
        tensorSecondCovDeriv (I := I) g 0 s V V (fun y : M => S.toSection y) z from rfl,
      tensorSecondCovDeriv_def]
    rfl
  have hL2b : (tensorCov (I := I) g 0 s).toFun
      (fun z : M => (secondCovDerivCc (I := I) (M := M) g s hVs S).toSection z) x =
      (tensorCov (I := I) g 0 s).toFun
        (covApply (tensorCov (I := I) g 0 s) V
          (covApply (tensorCov (I := I) g 0 s) V (fun y : M => S.toSection y))) x -
      (tensorCov (I := I) g 0 s).toFun
        (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V V)
          (fun y : M => S.toSection y)) x := by
    rw [hsecP]
    exact tensorCov_toFun_sub (I := I) (M := M) g s
      (covApplyRS_contMDiff (I := I) g 0 s
        (covApplyRS_contMDiff (I := I) g 0 s hSAt hVs) hVs)
      (covApplyRS_contMDiff (I := I) g 0 s hSAt hW)
  have hT1 := covApply_covApplyCovGradCc_slot_read
    (I := I) (M := M) g s S hVs hXs x
  have hT3 : (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
      covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V V)
        (fun y : M => tensor0SToTensorRS (I := I) (M := M) y
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
            ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
              (covGrad (I := I) (M := M) g 0 s S).toSection y)
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) (X y))) x)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) X (fun z : M => S.toSection z)) x
          (covApply (leviCivitaConnection (I := I) g) V V x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
    rw [show covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V V)
        (fun y : M => tensor0SToTensorRS (I := I) (M := M) y
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
            ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
              (covGrad (I := I) (M := M) g 0 s S).toSection y)
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) (X y))) x =
        (tensorCov (I := I) g 0 s).toFun
          (fun y : M => tensor0SToTensorRS (I := I) (M := M) y
            ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s y
              ((show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace (s + 1) I y from
                (covGrad (I := I) (M := M) g 0 s S).toSection y)
                (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) (X y))) x
          (covApply (leviCivitaConnection (I := I) g) V V x) from rfl]
    rw [hρ0]
  have hq2 := covApplyCovGradCc_connection_slot_read
    (I := I) (M := M) g s S hVs hXs x
  have hq4 := curry_covGrad_unit_read (I := I) (M := M) g s S x
    ((leviCivitaConnection (I := I) g).toFun X x (covApply (leviCivitaConnection (I := I) g) V V x))
  rw [hD2split, rs_sub_apply', map_sub, sub_apply]
  rw [hM3a, hM3b]
  rw [hT1, hT3, hq2, hq4]
  rw [hL2a, hL2b, sub_apply, rs_sub_apply']

private lemma fixedFieldThirdOrder_additive_identity {A : Type*} [AddCommGroup A]
    (a b c d e f g h i j k l m n o : A) :
    (a + (d - e) + b + (f - g) + c) - f - (f - h) - (i - j) - (a - k) =
      b + c + (d - l - (f - h)) + (k - m - (i - j)) -
        (n - m - (l - o)) - (e - o) - (g - n) := by
  abel

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma secondCovDeriv_covGrad_sub_covGrad_secondCovDeriv_slot0_curvature
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {V X : Π b : M, TangentSpace I b}
    (hVs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, V b⟩ : TotalSpace E (TangentSpace I))))
    (hXs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, X b⟩ : TotalSpace E (TangentSpace I))))
    (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) V
            (covApply (tensorCov (I := I) g 0 s) X (fun z : M => S.toSection z))) x
          (V x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V X)
            (fun z : M => S.toSection z)) x (V x))
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (tensorCov (I := I) g 0 s).toFun
            (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V X)
              (fun z : M => S.toSection z)) x (V x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) x
            ((leviCivitaConnection (I := I) g).toFun (covApply (leviCivitaConnection (I := I) g) V X) x
              (V x)))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) -
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (tensorCov (I := I) g 0 s).toFun
            (covApply (tensorCov (I := I) g 0 s) X (fun z : M => S.toSection z)) x
            (covApply (leviCivitaConnection (I := I) g) V V x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) x
            ((leviCivitaConnection (I := I) g).toFun X x
              (covApply (leviCivitaConnection (I := I) g) V V x)))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) -
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (tensorCov (I := I) g 0 s).toFun
            (covApply (tensorCov (I := I) g 0 s) V
              (covApply (tensorCov (I := I) g 0 s) V (fun z : M => S.toSection z))) x
            (X x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (tensorCov (I := I) g 0 s).toFun
            (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V V)
              (fun z : M => S.toSection z)) x (X x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          riemannSec (tensorCov (I := I) g 0 s) V X
            (covApply (tensorCov (I := I) g 0 s) V (fun y : M => S.toSection y)) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) +
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          covApply (tensorCov (I := I) g 0 s) V
            (fun y : M => riemannSec (tensorCov (I := I) g 0 s) V X
              (fun z : M => S.toSection z) y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) +
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          riemannOp (tensorCov (I := I) g 0 s) x
            ((leviCivitaConnection (I := I) g).toFun X x (V x)) (V x) (S.toSection x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) +
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          riemannOp (tensorCov (I := I) g 0 s) x (X x)
            ((leviCivitaConnection (I := I) g).toFun V x (V x)) (S.toSection x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x
            (riemannOp (leviCivitaConnection (I := I) g) x (V x) (X x) (V x)))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          tensorSecondCovDeriv (I := I) g 0 s
            (fun y : M => (leviCivitaConnection (I := I) g).toFun V y (X y)) V
            (fun y : M => S.toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          tensorSecondCovDeriv (I := I) g 0 s V
            (fun y : M => (leviCivitaConnection (I := I) g).toFun V y (X y))
            (fun y : M => S.toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) := by
  classical
  have : IsManifold I 2 M := by
    have h_le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast
    exact IsManifold.of_le h_le
  have hSAt := S.toSection.contMDiff
  have hW := covApply_contMDiff (cov := leviCivitaConnection (I := I) g) hVs hVs
  have hXV := covApply_contMDiff (cov := leviCivitaConnection (I := I) g) hVs hXs
  have hVX := covApply_contMDiff (cov := leviCivitaConnection (I := I) g) hXs hVs
  have hbrx : VectorField.mlieBracket I V X x =
      covApply (leviCivitaConnection (I := I) g) V X x - covApply (leviCivitaConnection (I := I) g) X V x :=
    (covApply_sub_eq_mlieBracket (leviCivitaConnection (I := I) g)
      (leviCivitaConnection_torsion_eq_zero (I := I) g)
      ((hVs x).mdifferentiableAt (by simp)) ((hXs x).mdifferentiableAt (by simp))).symm
  have hbrsec : covApply (tensorCov (I := I) g 0 s) (VectorField.mlieBracket I V X)
      (fun z : M => S.toSection z) =
      fun y : M =>
        covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V X)
          (fun z : M => S.toSection z) y -
        covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) X V)
          (fun z : M => S.toSection z) y := by
    funext y
    have hbry : VectorField.mlieBracket I V X y =
        covApply (leviCivitaConnection (I := I) g) V X y - covApply (leviCivitaConnection (I := I) g) X V y :=
      (covApply_sub_eq_mlieBracket (leviCivitaConnection (I := I) g)
        (leviCivitaConnection_torsion_eq_zero (I := I) g)
        ((hVs y).mdifferentiableAt (by simp)) ((hXs y).mdifferentiableAt (by simp))).symm
    rw [covApply_apply, hbry, map_sub]
    rfl
  · have hswap := secondCovDeriv_swap_outer (cov := tensorCov (I := I) g 0 s)
      (B := V) (W := X) (T := fun z : M => S.toSection z) (x := x) hVs hXs hSAt
    have hsw2 : (tensorCov (I := I) g 0 s).toFun
        (covApply (tensorCov (I := I) g 0 s) V (fun z : M => S.toSection z)) x
        (VectorField.mlieBracket I V X x) =
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) V (fun z : M => S.toSection z)) x
          (covApply (leviCivitaConnection (I := I) g) V X x) -
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) V (fun z : M => S.toSection z)) x
          (covApply (leviCivitaConnection (I := I) g) X V x) := by
      rw [hbrx, map_sub]
    have hsw4 : (tensorCov (I := I) g 0 s).toFun
        (covApply (tensorCov (I := I) g 0 s) (VectorField.mlieBracket I V X)
          (fun z : M => S.toSection z)) x (V x) =
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V X)
            (fun z : M => S.toSection z)) x (V x) -
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) X V)
            (fun z : M => S.toSection z)) x (V x) := by
      rw [hbrsec]
      rw [tensorCov_toFun_sub (I := I) (M := M) g s
        (P := covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V X)
          (fun z : M => S.toSection z))
        (Q := covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) X V)
          (fun z : M => S.toSection z))
        (covApplyRS_contMDiff (I := I) g 0 s hSAt hXV)
        (covApplyRS_contMDiff (I := I) g 0 s hSAt hVX)]
      rfl
    have hanti1 := tensorSecondCovDeriv_antisymm_eq_riemannOp (I := I) g 0 s
      (X := covApply (leviCivitaConnection (I := I) g) V X) (Y := V)
      (T := fun z : M => S.toSection z) (x := x) hXV hVs hSAt
    have hanti2 := tensorSecondCovDeriv_antisymm_eq_riemannOp (I := I) g 0 s
      (X := X) (Y := covApply (leviCivitaConnection (I := I) g) V V)
      (T := fun z : M => S.toSection z) (x := x) hXs hW hSAt
    have ht5dir := riemannOp_self_eq_connection_covApply
      (I := I) (M := M) g hVs hXs x
    have hd31 := tensorSecondCovDeriv_def (I := I) g 0 s
      (covApply (leviCivitaConnection (I := I) g) V X) V (fun z : M => S.toSection z) x
    have hd32 := tensorSecondCovDeriv_def (I := I) g 0 s V
      (covApply (leviCivitaConnection (I := I) g) V X) (fun z : M => S.toSection z) x
    have hd41 := tensorSecondCovDeriv_def (I := I) g 0 s X
      (covApply (leviCivitaConnection (I := I) g) V V) (fun z : M => S.toSection z) x
    have hd42 := tensorSecondCovDeriv_def (I := I) g 0 s
      (covApply (leviCivitaConnection (I := I) g) V V) X (fun z : M => S.toSection z) x
    have hd6 : tensorSecondCovDeriv (I := I) g 0 s
        (fun y : M => (leviCivitaConnection (I := I) g).toFun V y (X y)) V
        (fun y : M => S.toSection y) x =
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) V (fun z : M => S.toSection z)) x
          (covApply (leviCivitaConnection (I := I) g) X V x) -
        (tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) x
          ((leviCivitaConnection (I := I) g).toFun V x
            (covApply (leviCivitaConnection (I := I) g) X V x)) := by
      rw [tensorSecondCovDeriv_def]
      rfl
    have hd7 : tensorSecondCovDeriv (I := I) g 0 s V
        (fun y : M => (leviCivitaConnection (I := I) g).toFun V y (X y))
        (fun y : M => S.toSection y) x =
        (tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) X V)
            (fun z : M => S.toSection z)) x (V x) -
        (tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) x
          ((leviCivitaConnection (I := I) g).toFun (covApply (leviCivitaConnection (I := I) g) X V) x
            (V x)) := by
      rw [tensorSecondCovDeriv_def]
      rfl
    rw [hswap]
    simp only [rs_add_apply']
    rw [hsw2, hsw4]
    simp only [rs_sub_apply']
    rw [show riemannOp (tensorCov (I := I) g 0 s) x
        ((leviCivitaConnection (I := I) g).toFun X x (V x)) (V x) (S.toSection x) =
        riemannOp (tensorCov (I := I) g 0 s) x
          (covApply (leviCivitaConnection (I := I) g) V X x) (V x) (S.toSection x) from rfl]
    rw [show riemannOp (tensorCov (I := I) g 0 s) x (X x)
        ((leviCivitaConnection (I := I) g).toFun V x (V x)) (S.toSection x) =
        riemannOp (tensorCov (I := I) g 0 s) x (X x)
          (covApply (leviCivitaConnection (I := I) g) V V x) (S.toSection x) from rfl]
    rw [← hanti1, ← hanti2]
    rw [hd31, hd32, hd41, hd42, hd6, hd7, ht5dir]
    rw [show covApply (tensorCov (I := I) g 0 s) V
        (fun y : M => riemannSec (tensorCov (I := I) g 0 s) V X
          (fun z : M => S.toSection z) y) x =
        (tensorCov (I := I) g 0 s).toFun
          (fun y : M => riemannSec (tensorCov (I := I) g 0 s) V X
            (fun z : M => S.toSection z) y) x (V x) from rfl]
    simp only [map_sub]
    simp only [rs_sub_apply']
    let read : TensorRSSpace 0 s I x → Tensor0SSpace s I x := fun T =>
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
    exact
      (fixedFieldThirdOrder_additive_identity (A := Tensor0SSpace s I x)
        (read ((tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) V
            (covApply (tensorCov (I := I) g 0 s) V (fun z : M => S.toSection z))) x
          (X x)))
        (read (riemannSec (tensorCov (I := I) g 0 s) V X
          (covApply (tensorCov (I := I) g 0 s) V (fun z : M => S.toSection z)) x))
        (read ((tensorCov (I := I) g 0 s).toFun
          (fun y : M => riemannSec (tensorCov (I := I) g 0 s) V X
            (fun z : M => S.toSection z) y) x (V x)))
        (read ((tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) V (fun z : M => S.toSection z)) x
          (covApply (leviCivitaConnection (I := I) g) V X x)))
        (read ((tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) V (fun z : M => S.toSection z)) x
          (covApply (leviCivitaConnection (I := I) g) X V x)))
        (read ((tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V X)
            (fun z : M => S.toSection z)) x (V x)))
        (read ((tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) X V)
            (fun z : M => S.toSection z)) x (V x)))
        (read ((tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) x
          ((leviCivitaConnection (I := I) g).toFun (covApply (leviCivitaConnection (I := I) g) V X) x
            (V x))))
        (read ((tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) X (fun z : M => S.toSection z)) x
          (covApply (leviCivitaConnection (I := I) g) V V x)))
        (read ((tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) x
          ((leviCivitaConnection (I := I) g).toFun X x
            (covApply (leviCivitaConnection (I := I) g) V V x))))
        (read ((tensorCov (I := I) g 0 s).toFun
          (covApply (tensorCov (I := I) g 0 s) (covApply (leviCivitaConnection (I := I) g) V V)
            (fun z : M => S.toSection z)) x (X x)))
        (read ((tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) x
          ((leviCivitaConnection (I := I) g).toFun V x
            (covApply (leviCivitaConnection (I := I) g) V X x))))
        (read ((tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) x
          ((leviCivitaConnection (I := I) g).toFun (covApply (leviCivitaConnection (I := I) g) V V) x
            (X x))))
        (read ((tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) x
          ((leviCivitaConnection (I := I) g).toFun (covApply (leviCivitaConnection (I := I) g) X V) x
            (V x))))
        (read ((tensorCov (I := I) g 0 s).toFun (fun z : M => S.toSection z) x
          ((leviCivitaConnection (I := I) g).toFun V x
            (covApply (leviCivitaConnection (I := I) g) X V x)))))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem secondCovDeriv_covGrad_sub_covGrad_secondCovDeriv_slot0_eq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : SmoothCcTensor g 0 s)
    {V X : Π b : M, TangentSpace I b}
    (hVs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, V b⟩ : TotalSpace E (TangentSpace I))))
    (hXs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, X b⟩ : TotalSpace E (TangentSpace I))))
    (x : M) (m : Fin s → E) :
    Tensor0SSpace.toModel
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            tensorSecondCovDeriv (I := I) g 0 (s + 1) V V
              (fun y : M => (covGrad (I := I) (M := M) g 0 s S).toSection y) x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))) (X x)) m -
      Tensor0SSpace.toModel
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            (covGrad (I := I) (M := M) g 0 s
              (secondCovDerivCc (I := I) (M := M) g s hVs S)).toSection x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))) (X x)) m =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
            riemannSec (tensorCov (I := I) g 0 s) V X
              (covApply (tensorCov (I := I) g 0 s) V (fun y : M => S.toSection y)) x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) +
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
            covApply (tensorCov (I := I) g 0 s) V
              (fun y : M => riemannSec (tensorCov (I := I) g 0 s) V X
                (fun z : M => S.toSection z) y) x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) +
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
            riemannOp (tensorCov (I := I) g 0 s) x
              ((leviCivitaConnection (I := I) g).toFun X x (V x)) (V x) (S.toSection x))
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) +
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
            riemannOp (tensorCov (I := I) g 0 s) x (X x)
              ((leviCivitaConnection (I := I) g).toFun V x (V x)) (S.toSection x))
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
            (tensorCov (I := I) g 0 s).toFun (fun y : M => S.toSection y) x
              (riemannOp (leviCivitaConnection (I := I) g) x (V x) (X x) (V x)))
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
            tensorSecondCovDeriv (I := I) g 0 s
              (fun y : M => (leviCivitaConnection (I := I) g).toFun V y (X y)) V
              (fun y : M => S.toSection y) x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) -
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
            tensorSecondCovDeriv (I := I) g 0 s V
              (fun y : M => (leviCivitaConnection (I := I) g).toFun V y (X y))
              (fun y : M => S.toSection y) x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) m := by
  have hfiber :=
    (secondCovDeriv_covGrad_sub_covGrad_secondCovDeriv_slot0_expansion
      (I := I) (M := M) g s S hVs hXs x).trans
      (secondCovDeriv_covGrad_sub_covGrad_secondCovDeriv_slot0_curvature
        (I := I) (M := M) g s S hVs hXs x)
  have h := congrArg (fun t : Tensor0SSpace s I x => Tensor0SSpace.toModel t m)
    hfiber
  simp only [Tensor0SSpace.toModel_sub, sub_apply] at h
  exact h

end Curvature
end Geometry
end DifferentialGeometry

end
