module

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product
public import DifferentialGeometry.Geometry.Metric.Tensor.TraceDerivativeBounds
public import DifferentialGeometry.Geometry.Curvature.Metric.Relowering
public import DifferentialGeometry.Geometry.Curvature.MetricPairing
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.Relowering

@[expose] public section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra (reLower reLower_apply sharpFlat inner_sharpFlat)
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.Tensor
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Curvature

private def lowerPerm : Fin 6 ≃ Fin 6 where
  toFun := ![2, 3, 4, 0, 1, 5]
  invFun := ![3, 4, 0, 1, 2, 5]
  left_inv := by decide
  right_inv := by decide

section Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] [T2Space M] in
theorem metricTraceFirstTwoField_eq_sum_orthonormalBasis (G : SmoothRiemannianMetric I M)
    (T : TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) ∞ 6) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hi : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis G x b (identityInvMetric (Idx := ι)))
    (w : Fin 4 → TangentSpace I x) :
    metricTraceFirstTwoField G T x w = ∑ i, T x (metricTraceInput (b i) (b i) w) := by
  erw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis G b (identityInvMetric (Idx := ι)) hi]
  simp only [metricTrace0S2InBasis, identityInvMetric, diagonalInvMetric,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem lower_product_eval (G g : SmoothRiemannianMetric I M)
    (x : M) (a b : TangentSpace I x) (w : Fin 4 → TangentSpace I x) :
    TensorField.Coordinates.Field.Tensor0SField.domDomCongr ∞ lowerPerm
      (TensorField.Coordinates.tensor0SFieldProduct ∞
        (CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g))
        (Connection.MetricCompatibility.Tensor.metricTensorField g)) x (metricTraceInput a b w) =
      G.inner x a
        (connectionRiemannCurvatureField (metricCov g)
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (w 0))) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (w 1)))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (w 2))) x) * g.inner x b (w 3) := by
  change TensorField.Coordinates.tensor0SFieldProduct ∞
      (CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g))
      (Connection.MetricCompatibility.Tensor.metricTensorField g) x (fun i => metricTraceInput a b w (lowerPerm i)) = _
  let S := CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g)
  let V : Fin 6 → TangentSpace I x := fun i => metricTraceInput a b w (lowerPerm i)
  have he : V ∘ Fin.castAdd 2 = vec4 (w 0) (w 1) (w 2) a := by
    funext i
    fin_cases i <;> rfl
  have hs : S x (V ∘ Fin.castAdd 2) =
      G.inner x a
        (connectionRiemannCurvatureField (metricCov g)
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (w 0)))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (w 1)))
          (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (w 2))) x) := by
    rw [he]
    exact CovariantDerivative.rm04Section_apply_const G (metricCov g) (metricCov_smooth g) _ _ _ _
  have hm : Connection.MetricCompatibility.Tensor.metricTensorField g x (V ∘ Fin.natAdd 4) = g.inner x b (w 3) :=
    Connection.MetricCompatibility.Tensor.metricTensorField_apply g x (V ∘ Fin.natAdd 4)
  exact (Connection.TensorNabla.Tensor0S.Algebra.tensor0SField_product_apply S (Connection.MetricCompatibility.Tensor.metricTensorField g) x V).trans
    (congrArg₂ (fun r s : ℝ => r * s) hs hm)

theorem exists_metricRm04_relowering :
    ∃ e : Fin 6 ≃ Fin 6, ∀ G g : SmoothRiemannianMetric I M,
      metricRm04 g = metricTraceFirstTwoField G
        (TensorField.Coordinates.Field.Tensor0SField.domDomCongr ∞ e
          (TensorField.Coordinates.tensor0SFieldProduct ∞
            (CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g))
            (Connection.MetricCompatibility.Tensor.metricTensorField g))) := by
  refine ⟨lowerPerm, ?_⟩
  intro G g
  apply DFunLike.ext
  intro x
  apply TensorField.tensor0SSpace_ext (I := I) 4 x
  intro w
  classical
  obtain ⟨b, hb⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis G x
  have hi : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis G x b (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) :=
    metricInverseInBasis_identity_of_orthonormal G b hb
  erw [metricTraceFirstTwoField_eq_sum_orthonormalBasis G _ x b hi w]
  simp_rw [lower_product_eval]
  let R := connectionRiemannCurvatureField (metricCov g)
    (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (w 0))) (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (w 1)))
    (DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x (w 2))) x
  have hw : w = vec4 (w 0) (w 1) (w 2) (w 3) := by
    funext i
    fin_cases i <;> rfl
  have hleft : metricRm04 g x w = g.inner x (w 3) R := by
    rw [hw]
    exact CovariantDerivative.rm04Section_apply_const g (metricCov g) (metricCov_smooth g) _ _ _ _
  rw [hleft]
  have hrepr (i) : b.repr R i = G.inner x (b i) R := by
    rw [basis_repr_eq_sum_inv_inner G x b (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) hi R i]
    simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [G.symm]
  calc
    g.inner x (w 3) R = g.inner x R (w 3) := g.symm x _ _
    _ = g.inner x (∑ i, b.repr R i • b i) (w 3) := by rw [b.sum_repr]
    _ = ∑ i, G.inner x (b i) R * g.inner x (b i) (w 3) := by
      rw [map_sum, sum_apply]
      simp only [map_smul, smul_apply, smul_eq_mul, hrepr]

end Manifold

section Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_iterCov_metricRm04_relowering_bound_on_opens (k : ℕ) :
    ∃ C > 0, ∀ (U : Opens E) (G g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (x : U),
      let S := CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g)
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S G x (4 + k) (iterCov G 4 (metricRm04 g) k x)) ≤
        C * ∑ c ∈ Finset.range (k + 1), (k.choose c : ℝ) *
          Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S G x (4 + c) (iterCov G 4 S c x)) *
          Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S G x (2 + (k - c))
            (iterCov G 2 (Connection.MetricCompatibility.Tensor.metricTensorField g) (k - c) x)) := by
  obtain ⟨C, hC, htrace⟩ := exists_iter_cov_metric_trace_first_two_bound_on_opens (E := E) 4 k
  refine ⟨C, hC, ?_⟩
  intro U G g x
  dsimp only
  obtain ⟨e, he⟩ := exists_metricRm04_relowering (I := 𝓘(ℝ, E)) (M := U)
  let S := CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g)
  let P := TensorField.Coordinates.tensor0SFieldProduct ∞ S (Connection.MetricCompatibility.Tensor.metricTensorField g)
  have ht := htrace U G (TensorField.Coordinates.Field.Tensor0SField.domDomCongr ∞ e P) x
  rw [← he G g] at ht
  obtain ⟨b, hb⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis G x
  have hi := metricInverseInBasis_identity_of_orthonormal G b hb
  rw [DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.normSq0S_iterCov_domDomCongr G e P k x b hi] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.iterCov_product_sqrtNormSq_le G x b hi k S (Connection.MetricCompatibility.Tensor.metricTensorField g)) hC.le)
end Euclidean

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable [BoundarylessManifold I M] [I.Boundaryless]

omit [I.Boundaryless] in
private theorem mixLow_eq_rm04 (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    metricRm04At (I := I) g₂ x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z
          (sharpFlat (I := I) g₁ g₂ x W)) =
      g₁.inner x
        (DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₂) x X Y Z)
        W := by
  set V : TangentSpace I x :=
    DifferentialGeometry.Geometry.Curvature.riemannOp (metricCov (I := I) g₂) x X Y Z with hV
  set S : TangentSpace I x := sharpFlat (I := I) g₁ g₂ x W with hSdef
  have hflat : DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₂ x S = DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₁ x W := by
    rw [hSdef]
    change DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₂ x
      ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₂ x).symm
        ((DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₁ x) W)) = _
    exact (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₂ x).apply_symm_apply _
  calc metricRm04At (I := I) g₂ x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z S)
      = g₂.inner x V S := metricRm04At_inner (I := I) g₂ x X Y Z S
    _ = g₂.inner x S V := g₂.symm x V S
    _ = DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₂ x S V :=
        (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv_apply (I := I) g₂ x S V).symm
    _ = DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv (I := I) g₁ x W V := by rw [hflat]
    _ = g₁.inner x W V := DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentFlatEquiv_apply (I := I) g₁ x W V
    _ = g₁.inner x V W := g₁.symm x W V

omit [I.Boundaryless] in
theorem eval_reLower_metricRm04At (g₁ g₂ : SmoothRiemannianMetric I M)
    (Rm2 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (x : M) (hRm : Rm2 x = metricRm04At (I := I) g₂ x)
    (X Y Z W : TangentSpace I x) :
    TensorField.Tensor0SSpace.eval (reLower (I := I) g₁ g₂ Rm2 x)
        (vec4 (I := I) X Y Z W) =
      g₁.inner x (riemannOp (metricCov (I := I) g₂) x X Y Z) W := by
  classical
  have hlast : (vec4 (I := I) X Y Z W) (Fin.last 3) = W := by
    simp [vec4]
  have hupd : Function.update (vec4 (I := I) X Y Z W) (Fin.last 3)
      (sharpFlat (I := I) g₁ g₂ x W) =
      vec4 (I := I) X Y Z (sharpFlat (I := I) g₁ g₂ x W) := by
    funext i
    fin_cases i <;> simp [vec4, Function.update]
  rw [reLower_apply (I := I) g₁ g₂ Rm2 x, hlast, hupd, hRm]
  exact mixLow_eq_rm04 (I := I) g₁ g₂ x X Y Z W

omit [I.Boundaryless] in
theorem reLower_riemannCurvature04At (g₁ g₂ : SmoothRiemannianMetric I M)
    (P : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4) (x : M)
    (hP : P x = CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₂)
      (metricCov_smooth (I := I) g₂) x) :
    reLower (I := I) g₂ g₁ P x = metricRm04At (I := I) g₂ x := by
  classical
  refine ContinuousMultilinearMap.ext fun tail => ?_
  change TensorField.Tensor0SSpace.eval (reLower (I := I) g₂ g₁ P x) tail =
    TensorField.Tensor0SSpace.eval (metricRm04At (I := I) g₂ x) tail
  have hl3 : (Fin.last 3 : Fin 4) = (3 : Fin 4) := rfl
  have hupd : Function.update tail (Fin.last 3)
      (sharpFlat (I := I) g₂ g₁ x (tail (Fin.last 3))) =
      vec4 (I := I) (tail 0) (tail 1) (tail 2)
        (sharpFlat (I := I) g₂ g₁ x (tail (Fin.last 3))) := by
    funext i
    fin_cases i <;> simp [vec4, Function.update]
  have htail : tail = vec4 (I := I) (tail 0) (tail 1) (tail 2) (tail (Fin.last 3)) := by
    funext i
    fin_cases i <;> simp [vec4, hl3]
  rw [reLower_apply (I := I) g₂ g₁ P x tail, hP, hupd]
  have hmix := riemannCurvature04At_eq_inner (I := I) g₁ g₂ x (tail 0) (tail 1) (tail 2)
    (sharpFlat (I := I) g₂ g₁ x (tail (Fin.last 3)))
  change TensorField.Tensor0SSpace.eval
      (CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₂)
        (metricCov_smooth (I := I) g₂) x)
      (vec4 (I := I) (tail 0) (tail 1) (tail 2)
        (sharpFlat (I := I) g₂ g₁ x (tail (Fin.last 3)))) = _ at hmix
  rw [hmix, inner_sharpFlat]
  conv_rhs => rw [htail]
  have hmetric := metricRm04At_inner (I := I) g₂ x (tail 0) (tail 1) (tail 2)
    (tail (Fin.last 3))
  change TensorField.Tensor0SSpace.eval (metricRm04At (I := I) g₂ x)
      (vec4 (I := I) (tail 0) (tail 1) (tail 2) (tail (Fin.last 3))) = _ at hmetric
  rw [hmetric]

end DifferentialGeometry.Geometry
