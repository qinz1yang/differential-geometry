module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
public import DifferentialGeometry.Geometry.Metric.OrthonormalBasis

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open _root_.Bundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem laplacian_eq_sum_hess_of_orthonormal
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    laplacian (I := I) (leviCivitaConnection (I := I) g) g f x =
      ∑ i, hessFun (I := I) g f x (e i) (e i) := by
  classical
  obtain ⟨basis, hbasis⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_basis_of_metric_orthonormal
      (I := I) g x e hON
  have hONbasis : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    rw [hbasis i, hbasis j]
    exact hON i j
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ E))) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := I) g basis hONbasis
  rw [DifferentialGeometry.Geometry.Connection.lap_eq_hess_on
    (I := I) g hU hf hx]
  rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis
    (identityInvMetric (Idx := Fin (Module.finrank ℝ E))) hinv
    (DifferentialGeometry.Geometry.Connection.hessTensorAt (I := I) g f x)]
  simp only [DifferentialGeometry.Geometry.Connection.hessTensorAt_apply,
    identityInvMetric, diagonalInvMetric]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, one_mul, hbasis i]
  · intro j _ hji
    rw [ite_eq_right (fun h => hji h.symm), zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end DifferentialGeometry.Geometry.Operator
