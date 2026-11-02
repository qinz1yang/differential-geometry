import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import DifferentialGeometry.Analysis.Calculus.Inverse.MovingImplicit
import DifferentialGeometry.Analysis.FunctionalAnalysis.BilinearCoercivity
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import DifferentialGeometry.Geometry.Exponential.Inverse.Radius
import DifferentialGeometry.Geometry.Geodesic.ClosedGeodesic

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Operator (gradientFun inner_gradientFun)
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [NeZero (Module.finrank ℝ E)]

theorem exists_periodic_geodesic_of_expMapIntrinsic_eq
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {a L : ℝ} :
    let : RiemannianBundle
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.toRiemannianMetric⟩
    let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
      inferInstance
    let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
      fun _ => inferInstance
    let : IsContinuousRiemannianBundle E
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z w r; rfl⟩
    let : EMetricSpace E :=
      EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
    let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
    let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    let : CompleteSpace E :=
      hcomplete.complete
    let hExt : ∀ (z : E) (w : TangentSpace 𝓘(Real, E) z),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z w w)) :=
      fun z w =>
        tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := 𝓘(Real, E)) gExt z w
    (∀ x y q : E, ‖x‖ ≤ a → ‖y‖ ≤ a →
      Real.sqrt (gExt.inner x q q) ≤ L →
      intrinsicGeodesic gExt hExt x q 1 = y →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖intrinsicGeodesic gExt hExt x q t‖ ≤ a) →
    (∀ x q : E, ‖x‖ ≤ a → Real.sqrt (gExt.inner x q q) ≤ L →
      ¬ IsConjVec gExt hExt x q) →
    ∀ x y u v : E, ‖x‖ ≤ a → ‖y‖ ≤ a →
      Real.sqrt (gExt.inner x u u) < L →
      Real.sqrt (gExt.inner x v v) < L →
      intrinsicGeodesic gExt hExt x u 1 = y →
      intrinsicGeodesic gExt hExt x v 1 = y → u ≠ v →
      ∃ x₁ u₁ : E, ‖x₁‖ ≤ a ∧ u₁ ≠ 0 ∧
        Real.sqrt (gExt.inner x₁ u₁ u₁) ≤ L ∧
        ∃ T : ℝ, 0 < T ∧
          (∀ s : ℝ, intrinsicGeodesic gExt hExt x₁ u₁ (s + T) =
            intrinsicGeodesic gExt hExt x₁ u₁ s) ∧
          ∀ t ∈ Ioo (0 : ℝ) (2 * T),
            ‖intrinsicGeodesic gExt hExt x₁ u₁ t‖ ≤ a := by
  exact exists_periodic_geodesic_of_two_short_geodesics gExt hcomplete

end DifferentialGeometry.Geometry.Riemannian.Exponential
