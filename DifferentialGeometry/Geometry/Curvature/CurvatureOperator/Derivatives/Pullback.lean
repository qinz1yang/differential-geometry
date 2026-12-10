module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CurvatureDerivative

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff

section CrossDiffeomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

private theorem curvCovDeriv_pullbackMetricCross_apply
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N) :
    ∀ (m : ℕ) (x : M) (v : Fin (m + 4) → TangentSpace I x),
      curvCovDeriv (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) m x v =
        curvCovDeriv (I := J) (M := N) g m (Phi x)
          (fun i => mfderiv I J (Phi : M → N) x (v i)) := by
  intro m x v
  exact DifferentialGeometry.Geometry.Curvature.curvCovDeriv_pullbackMetric g Phi m x v

omit [T2Space N] in
private theorem normSq0S_pullbackMetricCross_eval
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N) (x : M) (s : ℕ)
    (basis : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x))
    (hON : ∀ i j,
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi).inner x (basis i) (basis j) =
        if i = j then (1 : ℝ) else 0)
    (Tpb : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) s x)
    (T : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := ℝ) (E := F) (H := G)
      (I := J) (M := N) s (Phi x))
    (hT : ∀ slots : Fin s → TangentSpace I x,
      Tpb slots = T (fun q : Fin s => mfderiv I J (Phi : M → N) x (slots q))) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x s Tpb =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := J) g (Phi x) s T := by
  classical
  let dPhi : TangentSpace I x ≃L[ℝ] TangentSpace J (Phi x) :=
    Diffeomorph.mfderivToContinuousLinearEquiv Phi (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
  let basis' : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ
      (TangentSpace J (Phi x)) :=
    basis.map dPhi.toLinearEquiv
  have hdPhi_apply : ∀ v : TangentSpace I x, dPhi v = mfderiv I J (Phi : M → N) x v := by
    intro v
    have h := Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Phi) (x := x)
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    exact congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace J (Phi x) => f v) h
  have hbasis'_apply : ∀ i, basis' i = mfderiv I J (Phi : M → N) x (basis i) := by
    intro i
    have hmap : basis' i = dPhi (basis i) := by
      change (basis.map dPhi.toLinearEquiv) i = dPhi (basis i)
      rw [Module.Basis.map_apply]
      rfl
    rw [hmap, hdPhi_apply (basis i)]
  have hON' : ∀ i j,
      g.inner (Phi x) (basis' i) (basis' j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    have hsrc := hON i j
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner] at hsrc
    simpa [hbasis'_apply i, hbasis'_apply j] using hsrc
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have h := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) basis hON
    intro i j
    simpa [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric,
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h i j
  have hinv' : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := J) g (Phi x)
      basis' (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have h := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := J) g basis' hON'
    intro i j
    simpa [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric,
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h i j
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x s basis hinv Tpb,
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := J) g (Phi x) s
      basis' hinv' T]
  apply Finset.sum_congr rfl
  intro slots _
  congr 1
  rw [DifferentialGeometry.Geometry.TensorField.Coordinates.component0S_apply,
    DifferentialGeometry.Geometry.TensorField.Coordinates.component0S_apply, hT]
  exact congrArg T (funext fun q => (hbasis'_apply (slots q)).symm)

theorem curvatureDerivativeNorm_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N) (m : ℕ) (x : M) :
    curvDerivNorm (I := I) m (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x =
      curvDerivNorm (I := J) m g (Phi x) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x
  unfold curvDerivNorm curvDerivNormSq
  rw [normSq0S_pullbackMetricCross_eval (g := g) (Phi := Phi) (x := x) (s := m + 4)
    (basis := basis) hON
    (Tpb := curvCovDeriv (I := I) (M := M)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) m x)
    (T := curvCovDeriv (I := J) (M := N) g m (Phi x))
    (fun slots => curvCovDeriv_pullbackMetricCross_apply g Phi m x slots)]

end CrossDiffeomorphism

end DifferentialGeometry.Geometry.Curvature

end
