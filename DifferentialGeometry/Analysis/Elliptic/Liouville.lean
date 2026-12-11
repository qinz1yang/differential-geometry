module

public import DifferentialGeometry.Analysis.Elliptic.LiouvilleIntegralIdentity

public section

noncomputable section

namespace DifferentialGeometry.Analysis.Elliptic

open Bundle MeasureTheory
open Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Operator.DirectionalDerivative
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [CompactSpace M]


theorem tangentSectionAction_eq_zero_of_nonneg_of_conformal_of_liouville
    (hn : Module.finrank Real E = 2) (g : SmoothRiemannianMetric I M)
    (u K : C^∞⟮I, M; Real⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : Geometry.IsConformalVectorField g X) {k : Real}
    (hK : ∀ x, ΔG g u x + K x * Real.exp (2 * u x) = k)
    (hdiv : ∀ x, ΔG g ⟨Integration.DivergenceTheorem.Local.Formula.divergenceG g X, Integration.DivergenceTheorem.Local.divergence_g_contMDiff g X⟩ x =
      -(2 * k) * Integration.DivergenceTheorem.Local.Formula.divergenceG g X x)
    (hXK : ∀ x, 0 ≤ tangentSectionAction X K x) :
    tangentSectionAction X K = 0 := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let f : M → Real := fun x => tangentSectionAction X K x * Real.exp (2 * u x)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hcont : Continuous f := (tangentSectionAction_contMDiff X K.contMDiff).continuous.mul
    (Real.continuous_exp.comp (continuous_const.mul u.contMDiff.continuous))
  have hint : Integrable f μ :=
    DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hcont
      (HasCompactSupport.of_compactSpace f)
  have hz : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (hXK x) (Real.exp_pos _).le) hint).mp
      (integral_conformal_vector_field_mul_exp_eq_zero_of_liouville hn g u K X
        hX hK hdiv)
  have heq : f = 0 := μ.eq_of_ae_eq hz hcont continuous_const
  funext x
  exact (mul_eq_zero.mp (congrFun heq x)).resolve_right (Real.exp_ne_zero _)

end DifferentialGeometry.Analysis.Elliptic
