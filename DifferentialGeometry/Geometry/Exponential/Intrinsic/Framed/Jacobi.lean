module

public import DifferentialGeometry.Geometry.Exponential.Variation.BranchHessian

public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Bundle Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed




open DifferentialGeometry.Geometry.Exponential.Variation

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [CompleteSpace E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem intrinsicFrame_deriv
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (z v : E) :
    mfderiv (modelWithCornersSelf Real E) I
        (Coordinates.intrinsicFramedExp (I := I) g hEnorm p) z v =
      intrinsicJacobi (I := I) g hEnorm p
        (NormalCoordinates.normalFrame (I := I) g p z)
        (NormalCoordinates.normalFrame (I := I) g p v) 1 := by
  simpa only [intrinsicJacobi] using
    (intrinsicFrame_mfderiv (I := I) g hEnorm p z v)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem intrinsic_metric_jacobi
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (z v w : E) :
    Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z v w =
      g.inner (Coordinates.intrinsicFramedExp (I := I) g hEnorm p z)
        (intrinsicJacobi (I := I) g hEnorm p
          (NormalCoordinates.normalFrame (I := I) g p z)
          (NormalCoordinates.normalFrame (I := I) g p v) 1)
        (intrinsicJacobi (I := I) g hEnorm p
          (NormalCoordinates.normalFrame (I := I) g p z)
          (NormalCoordinates.normalFrame (I := I) g p w) 1) := by
  rw [intrinsicFrameMetric_apply, intrinsicFrame_deriv, intrinsicFrame_deriv]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem intrinsicFrame_deriv_inj
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (z : E) {c : Real} (hc : 0 < c)
    (hlower : ∀ v : E,
      c * ‖v‖ ^ 2 ≤ Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z v v) :
    Function.Injective
      (mfderiv (modelWithCornersSelf Real E) I
        (Coordinates.intrinsicFramedExp (I := I) g hEnorm p) z) := by
  intro v w hvw
  let dv : E := v - w
  let D : E →L[Real]
      TangentSpace I (Coordinates.intrinsicFramedExp (I := I) g hEnorm p z) :=
    mfderiv (modelWithCornersSelf Real E) I
      (Coordinates.intrinsicFramedExp (I := I) g hEnorm p) z
  have hDsub : D dv = 0 := by
    calc
      D dv = D v - D w := map_sub D v w
      _ = 0 := sub_eq_zero.mpr hvw
  have hmetric :
      Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z dv dv = 0 := by
    rw [intrinsicFrameMetric_apply]
    change g.inner _ (D dv) (D dv) = 0
    rw [hDsub]
    simp
  have hnonneg := hlower dv
  rw [hmetric] at hnonneg
  have hnorm : ‖dv‖ = 0 := by
    apply sq_eq_zero_iff.mp
    exact le_antisymm (nonpos_of_mul_nonpos_right hnonneg hc) (sq_nonneg _)
  have hdv : dv = 0 := norm_eq_zero.mp hnorm
  apply sub_eq_zero.mp
  exact hdv

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] [CompleteSpace E] [T2Space (TangentBundle I M)] in
private theorem frame_not_conj
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (z : E)
    (hframe : Function.Injective
      (mfderiv (modelWithCornersSelf Real E) I
        (Coordinates.intrinsicFramedExp (I := I) g hEnorm p) z)) :
    ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
      (NormalCoordinates.normalFrame (I := I) g p z : E) := by
  let F : E → M := fun w =>
    Geodesic.expMapIntrinsic (I := I) g hEnorm p
      (show TangentSpace I p from w)
  let L : E →L[Real] E := Coordinates.intrinsicFrameCLM (I := I) g p
  have hF : MDifferentiableAt (modelWithCornersSelf Real E) I F (L z) :=
    (intrinsicFiber_smooth (I := I) g hEnorm p).contMDiffAt.mdifferentiableAt
      (by decide)
  have hL : MDifferentiableAt (modelWithCornersSelf Real E)
      (modelWithCornersSelf Real E) (fun w : E => L w) z := by
    have hL_smooth : ContMDiff (modelWithCornersSelf Real E)
        (modelWithCornersSelf Real E) ∞ (fun w : E => L w) := L.contMDiff
    exact hL_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hchain := mfderiv_comp
    (I := modelWithCornersSelf Real E)
    (I' := modelWithCornersSelf Real E) (I'' := I) z hF hL
  have hLderiv : mfderiv (modelWithCornersSelf Real E)
      (modelWithCornersSelf Real E) (fun w : E => L w) z = L := by
    exact L.mfderiv_eq
  rw [hLderiv] at hchain
  have hchain' :
      mfderiv (modelWithCornersSelf Real E) I
          (Coordinates.intrinsicFramedExp (I := I) g hEnorm p) z =
        (mfderiv (modelWithCornersSelf Real E) I F (L z)).comp L := by
    rw [show Coordinates.intrinsicFramedExp (I := I) g hEnorm p = F ∘ L by rfl]
    exact hchain
  have hLsurj : Function.Surjective L := by
    intro w
    refine ⟨(NormalCoordinates.normalFrame (I := I) g p).symm w, ?_⟩
    change NormalCoordinates.normalFrame (I := I) g p ((NormalCoordinates.normalFrame (I := I) g p).symm w) = w
    exact (NormalCoordinates.normalFrame (I := I) g p).apply_symm_apply w
  have hraw :
      Function.Injective
        (mfderiv (modelWithCornersSelf Real E) I F (L z)) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := hLsurj a
    obtain ⟨b, rfl⟩ := hLsurj b
    apply congrArg L
    apply hframe
    rw [hchain']
    change (mfderiv (modelWithCornersSelf Real E) I F (L z)) (L a) =
      (mfderiv (modelWithCornersSelf Real E) I F (L z)) (L b)
    exact hab
  unfold ConjugatePoint.IsConjVec
  push Not
  intro a b hab
  apply hraw
  have hLz : L z = NormalCoordinates.normalFrame (I := I) g p z := intrinsicFrameCLM_apply (I := I) g p z
  rw [hLz]
  exact hab

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem intrinsicFrame_not_conj
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (z : E) {c : Real} (hc : 0 < c)
    (hlower : ∀ v : E,
      c * ‖v‖ ^ 2 ≤ Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z v v) :
    ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
      (NormalCoordinates.normalFrame (I := I) g p z : E) := by
  apply frame_not_conj (I := I) g hEnorm p z
  exact intrinsicFrame_deriv_inj (I := I) g hEnorm p z hc hlower

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem framedExp_not_conj
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (z : E)
    (hloc : IsLocalDiffeomorphAt (modelWithCornersSelf Real E) I ∞
      (Coordinates.intrinsicFramedExp (I := I) g hEnorm p) z) :
    ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
      (NormalCoordinates.normalFrame (I := I) g p z : E) := by
  apply frame_not_conj (I := I) g hEnorm p z
  exact (hloc.mfderivToContinuousLinearEquiv (by simp)).injective




end DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
