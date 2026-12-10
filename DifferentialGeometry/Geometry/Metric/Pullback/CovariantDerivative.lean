module

public import DifferentialGeometry.Geometry.Connection.Naturality.Pullback
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.CovariantTwoTensor

public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Metric.Pullback


open _root_.Bundle
open scoped Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

section PartialCovNaturality

open TopologicalSpace

omit [SigmaCompactSpace M] in
theorem tensor02_cov_deriv_norm_with_eq_of_partial_diffeomorph
    [T2Space N]
    [IsManifold I 1 M] [IsManifold I 1 N] (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞)) {V : Opens M}
    (hV : (V : Set M) ⊆ Φ.source)
    (g' : SmoothRiemannianMetric I N)
    (δN : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := N) (n := (∞ : WithTop ℕ∞)) 2)
    (δM : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (G : SmoothRiemannianMetric I M)
    (hδ : ∀ x ∈ (V : Set M), ∀ v : Fin 2 → TangentSpace I x,
      δM x v = δN ((Φ : M → N) x)
        (fun q => mfderiv I I (Φ : M → N) x (v q)))
    (hG : ∀ x ∈ (V : Set M), ∀ v w : TangentSpace I x,
      G.inner x v w = g'.inner ((Φ : M → N) x)
        (mfderiv I I (Φ : M → N) x v) (mfderiv I I (Φ : M → N) x w))
    (a : ℕ) (x : M) (hx : x ∈ (V : Set M)) :
    Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a δM G G x
      = Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a δN g' g' ((Φ : M → N) x) := by
  classical
  let xV : V := ⟨x, hx⟩
  obtain ⟨basisV, hONV⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) G (xV : M)
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) G (xV : M) basisV
      (TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank ℝ (TangentSpace I (xV : M))))) :=
    TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal G basisV hONV
  obtain ⟨basisN, hONN⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g'
      ((Φ : M → N) (xV : M))
  have hinvN : TensorInner.Cotangent.MetricInverseInBasis (I := I) g'
      ((Φ : M → N) (xV : M)) basisN
      (TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank ℝ (TangentSpace I ((Φ : M → N) (xV : M)))))) :=
    TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal g' basisN hONN
  rw [Convergence.CovariantDerivative.Norm.tensor02CovDerivNormWith_eq_iterCov (I := I) δM G a (x := (xV : M)) basisV hinv,
    Convergence.CovariantDerivative.Norm.tensor02CovDerivNormWith_eq_iterCov (I := I) δN g' a
      (x := (Φ : M → N) (xV : M)) basisN hinvN]
  exact DifferentialGeometry.Geometry.Connection.covariantDerivative_norm_pullback
    Φ hV G g' δM δN hG hδ a xV

end PartialCovNaturality


end DifferentialGeometry.Geometry.Metric.Pullback
