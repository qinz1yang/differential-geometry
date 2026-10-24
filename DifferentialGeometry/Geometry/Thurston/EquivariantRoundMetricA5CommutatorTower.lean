import Mathlib.Topology.Order.IsLUB
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RicciFromJets
import DifferentialGeometry.Geometry.Metric.Family.CovariantDerivativeBounds
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5Background
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5CommutatorEvolution
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5CommutatorRegularity
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5EvolutionNorm
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5Tower
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MetricCompatibleTimeDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Thurston.EquivariantRoundMetricA5GaugeFlow

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.RicciFlow
open DifferentialGeometry.Tensor.RSTensor
open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T : ℝ} {hT : 0 < T}

local notation "TF " k => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

theorem ricciTimeCorrection_eq_smul_of_finrank_two (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) {k : ℕ} {x : M}
    (A : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) k x) :
    ricciTimeCorrection g A = ((k : ℝ) * (metricScalarAt g x / 2)) • A := by
  have hsharp : ∀ w : TangentSpace I x, ricciSharp g x w = (metricScalarAt g x / 2) • w := by
    intro w
    apply SmoothRiemannianMetric.eq_of_inner_eq g
    intro u
    rw [inner_ricciSharp, ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two g hdim,
      map_smul, smul_apply, smul_eq_mul]
  refine tensor0SSpace_ext k x fun v => ?_
  rw [ricciTimeCorrection_apply, Tensor0SSpace.smul_apply, smul_eq_mul]
  have hterm : ∀ q : Fin k, A (Function.update v q (ricciSharp g x (v q))) =
      metricScalarAt g x / 2 * A v := by
    intro q
    rw [hsharp, A.map_update_smul, Function.update_eq_self, smul_eq_mul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

omit [I.Boundaryless] [T2Space M] in
theorem normSq0S_fromScalarField (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    normSq0S g x 0 (Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) f hf x) = f x ^ 2 := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  rw [normSq0S_identity_eq_sum_sq g x 0 b (metricInverseInBasis_of_orthonormal g b hb),
    Fintype.sum_unique, component0S_apply, Tensor0SField.fromScalarField_apply]

end Helpers

section Frozen

end Frozen

end DifferentialGeometry.Geometry
