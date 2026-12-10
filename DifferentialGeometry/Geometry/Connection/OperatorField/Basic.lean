module

public import DifferentialGeometry.Geometry.Connection.OperatorField.Defs

public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Geometry
namespace Connection.OperatorField.Basic.Spectral


open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma slotExtendFib_apply_eval (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) (D : Tensor0SSpace (r + 1) I x)
    (v0 : E) (vs : Fin s → E) :
    Tensor0SSpace.toModel (Defs.Spectral.slotExtendPointwise (I := I) (M := M) r s x A D) (Fin.cons v0 vs) =
      Tensor0SSpace.toModel
        (A ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) D
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v0))) vs := by
  rw [← Multilinear.Bundle.tensor0S_curry_toModel_apply (I := I) (M := M) (n := s)
    (Defs.Spectral.slotExtendPointwise (I := I) (M := M) r s x A D) v0 vs]
  have hcurry : tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
      (Defs.Spectral.slotExtendPointwise (I := I) (M := M) r s x A D) =
      A.comp ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) D) := by
    rw [Defs.Spectral.slotExtendFib_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hcurry]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma slotExtendFib_apply_natural (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) (D : Tensor0SSpace (r + 1) I x)
    (v0 : TangentSpace I x) (vs : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval (Defs.Spectral.slotExtendPointwise (I := I) (M := M) r s x A D) (Fin.cons v0 vs) =
      Tensor0SSpace.eval
        (A ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) D v0)) vs := by
  rw [← Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
    (T := Defs.Spectral.slotExtendPointwise (I := I) (M := M) r s x A D) (v0 := v0) (vs := vs)]
  rw [Defs.Spectral.slotExtendFib_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
    [CompleteSpace E] in
theorem slotExtend_sub (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (X Y : SmoothCcTensor g r s) :
    Defs.Spectral.slotExtend (I := I) (M := M) g r s (X - Y) =
      Defs.Spectral.slotExtend (I := I) (M := M) g r s X - Defs.Spectral.slotExtend (I := I) (M := M) g r s Y := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [show ((Defs.Spectral.slotExtend (I := I) (M := M) g r s X -
        Defs.Spectral.slotExtend (I := I) (M := M) g r s Y).toSection x) =
      (Defs.Spectral.slotExtend (I := I) (M := M) g r s X).toSection x -
        (Defs.Spectral.slotExtend (I := I) (M := M) g r s Y).toSection x from by
    rw [SmoothCcTensor.toSection_sub]; rfl]
  rw [sub_apply]
  rw [show ((Defs.Spectral.slotExtend (I := I) (M := M) g r s (X - Y)).toSection x) D =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          (X - Y).toSection x).comp
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x D)) from rfl]
  rw [show ((Defs.Spectral.slotExtend (I := I) (M := M) g r s X).toSection x) D =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from X.toSection x).comp
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x D)) from rfl]
  rw [show ((Defs.Spectral.slotExtend (I := I) (M := M) g r s Y).toSection x) D =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Y.toSection x).comp
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x D)) from rfl]
  rw [show ((X - Y).toSection x) = X.toSection x - Y.toSection x from by
    rw [SmoothCcTensor.toSection_sub]; rfl]
  rw [show ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
      X.toSection x - Y.toSection x).comp
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x D)) =
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from X.toSection x).comp
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x D)) -
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Y.toSection x).comp
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x D)) from by
    apply ContinuousLinearMap.ext
    intro w
    rfl]
  rw [map_sub]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
    [CompleteSpace E] in
theorem operatorFieldApplication_add_right (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W₁ W₂ : SmoothCcTensor g 0 r) :
    Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ (W₁ + W₂) =
      Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W₁ + Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ
        W₂ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W₁ + Defs.Spectral.operatorFieldApply (I := I) (M := M)
    g r s Φ W₂).toSection x) =
      (Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W₁).toSection x +
        (Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W₂).toSection x from rfl]
  rw [Defs.Spectral.operatorFieldApplication_toSection, Defs.Spectral.operatorFieldApplication_toSection, Defs.Spectral.operatorFieldApplication_toSection]
  rw [show ((W₁ + W₂).toSection x : TensorRSSpace 0 r I x) = W₁.toSection x + W₂.toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [ContinuousLinearMap.comp_add]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
    [CompleteSpace E] in
theorem operatorFieldApplication_smul_right (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ (c • W) =
      c • Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((c • Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W).toSection x) =
      c • (Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W).toSection x from rfl]
  rw [Defs.Spectral.operatorFieldApplication_toSection, Defs.Spectral.operatorFieldApplication_toSection]
  rw [show ((c • W).toSection x : TensorRSSpace 0 r I x) = c • W.toSection x from by
    rw [SmoothCcTensor.toSection_smul]; rfl]
  rw [ContinuousLinearMap.comp_smul]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem operatorFieldApplication_zero_right (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) :
    Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ (0 : SmoothCcTensor g 0 r) = 0 := by
  simpa using operatorFieldApplication_smul_right (I := I) (M := M) g r s
    (0 : ℝ) Φ (0 : SmoothCcTensor g 0 r)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem operatorFieldApplication_neg_right (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ (-W) =
      -Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W := by
  simpa using operatorFieldApplication_smul_right (I := I) (M := M) g r s
    (-1 : ℝ) Φ W

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem operatorFieldApplication_sub_right (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W₁ W₂ : SmoothCcTensor g 0 r) :
    Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ (W₁ - W₂) =
      Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W₁ -
        Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W₂ := by
  rw [sub_eq_add_neg, operatorFieldApplication_add_right,
    operatorFieldApplication_neg_right, sub_eq_add_neg]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
    [CompleteSpace E] in
theorem operatorFieldApplication_smul_left (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s (c • Φ) W =
      c • Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((c • Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W).toSection x) =
      c • (Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W).toSection x from rfl]
  rw [Defs.Spectral.operatorFieldApplication_toSection, Defs.Spectral.operatorFieldApplication_toSection]
  rw [show ((c • Φ).toSection x : TensorRSSpace r s I x) = c • Φ.toSection x from by
    rw [SmoothCcTensor.toSection_smul]; rfl]
  rw [ContinuousLinearMap.smul_comp]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
    [CompleteSpace E] in
theorem operatorFieldApplication_add_left (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ₁ Φ₂ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s (Φ₁ + Φ₂) W =
      Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ₁ W + Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s
        Φ₂ W := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ₁ W + Defs.Spectral.operatorFieldApply (I := I) (M := M)
    g r s Φ₂ W).toSection x) =
      (Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ₁ W).toSection x +
        (Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ₂ W).toSection x from rfl]
  rw [Defs.Spectral.operatorFieldApplication_toSection, Defs.Spectral.operatorFieldApplication_toSection, Defs.Spectral.operatorFieldApplication_toSection]
  rw [show ((Φ₁ + Φ₂).toSection x : TensorRSSpace r s I x) = Φ₁.toSection x + Φ₂.toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [ContinuousLinearMap.add_comp]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem operatorFieldApplication_zero_left (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W : SmoothCcTensor g 0 r) :
    Defs.Spectral.operatorFieldApply (I := I) (M := M) (g := g) r s (0 : SmoothCcTensor g r s) W = 0 := by
  have h := operatorFieldApplication_add_left (I := I) (M := M) g r s
    (0 : SmoothCcTensor g r s) 0 W
  rw [add_zero] at h
  have h2 : Defs.Spectral.operatorFieldApply (I := I) (M := M) (g := g) r s
      (0 : SmoothCcTensor g r s) W -
        Defs.Spectral.operatorFieldApply (I := I) (M := M) (g := g) r s
          (0 : SmoothCcTensor g r s) W =
      Defs.Spectral.operatorFieldApply (I := I) (M := M) (g := g) r s
        (0 : SmoothCcTensor g r s) W := by
    nth_rewrite 1 [h]
    abel
  rwa [sub_self] at h2

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem operatorFieldApplication_neg_left (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    Defs.Spectral.operatorFieldApply (I := I) (M := M) (g := g) r s (-Φ) W =
      -Defs.Spectral.operatorFieldApply (I := I) (M := M) (g := g) r s Φ W := by
  have h := operatorFieldApplication_add_left (I := I) (M := M) g r s Φ (-Φ) W
  rw [add_neg_cancel, operatorFieldApplication_zero_left] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem operatorFieldApplication_sub_left (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ₁ Φ₂ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    Defs.Spectral.operatorFieldApply (I := I) (M := M) (g := g) r s (Φ₁ - Φ₂) W =
      Defs.Spectral.operatorFieldApply (I := I) (M := M) (g := g) r s Φ₁ W -
        Defs.Spectral.operatorFieldApply (I := I) (M := M) (g := g) r s Φ₂ W := by
  rw [sub_eq_add_neg, operatorFieldApplication_add_left,
    operatorFieldApplication_neg_left, sub_eq_add_neg]


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem slotExtend_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (a : ℝ) (X : SmoothCcTensor g r s) :
    Defs.Spectral.slotExtend (I := I) (M := M) g r s (a • X) =
      a • Defs.Spectral.slotExtend (I := I) (M := M) g r s X := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [show ((a • Defs.Spectral.slotExtend (I := I) (M := M) g r s X).toSection x) =
      a • (Defs.Spectral.slotExtend (I := I) (M := M) g r s X).toSection x from by
    rw [SmoothCcTensor.toSection_smul]
    rfl]
  rw [smul_apply]
  rw [show ((Defs.Spectral.slotExtend (I := I) (M := M) g r s (a • X)).toSection x) D =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          (a • X).toSection x).comp
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x D)) from rfl]
  rw [show ((Defs.Spectral.slotExtend (I := I) (M := M) g r s X).toSection x) D =
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).symm
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          X.toSection x).comp
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x D)) from rfl]
  rw [show ((a • X).toSection x : TensorRSSpace r s I x) =
      a • X.toSection x from by
    rw [SmoothCcTensor.toSection_smul]
    rfl]
  rw [ContinuousLinearMap.smul_comp, map_smul]


end Connection.OperatorField.Basic.Spectral
end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.OperatorField.Basic.Connection


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

lemma slotExtendFib_apply_eval (r s : ℕ) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x)
    (D : Tensor0SSpace (r + 1) I x) (v0 : E) (vs : Fin s → E) :
    Tensor0SSpace.toModel
        (Defs.Connection.slotExtendPointwise (I := I) (M := M) r s x A D) (Fin.cons v0 vs) =
      Tensor0SSpace.toModel
        (A ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) D
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v0))) vs := by
  rw [← Multilinear.Bundle.tensor0S_curry_toModel_apply (I := I) (M := M) (n := s)
    (Defs.Connection.slotExtendPointwise (I := I) (M := M) r s x A D) v0 vs]
  have hcurry : tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x
      (Defs.Connection.slotExtendPointwise (I := I) (M := M) r s x A D) =
      A.comp ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x) D) := by
    rw [Defs.Connection.slotExtendFib_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hcurry]
  rfl

end DifferentialGeometry.Geometry.OperatorField.Basic.Connection

end
