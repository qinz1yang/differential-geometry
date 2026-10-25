import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.BumpFunction
import DifferentialGeometry.Geometry.Metric.VectorField.SmoothExtension
import DifferentialGeometry.Geometry.Bundle.Tangent.SmoothSectionExtension

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem exists_contMDiff_vectorField_eq (q : M) (v : TangentSpace I q) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x => TotalSpace.mk' E (E := fun y : M => TangentSpace I y) x (V x)) ∧
      V q = v := by
  exact _root_.DifferentialGeometry.exists_contMDiff_tangentField_eq (I := I) q v

theorem exists_contMDiff_vectorFieldAlong_zero_endpoints
    (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I ∞ gamma)
    (a c b : Real) (P : TangentSpace I (gamma c)) :
    ∃ W : Real → E,
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real ↦
          (TotalSpace.mk' E (E := fun y : M ↦ TangentSpace I y)
            (gamma s) (W s) : TangentBundle I M)) ∧
      W a = 0 ∧ W b = 0 ∧ W c = ((c - a) * (b - c)) • P := by
  by_cases hca : c = a
  · refine ⟨fun _ => 0, ?_, rfl, rfl, ?_⟩
    · change ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
        (fun s : ℝ =>
          (TotalSpace.mk' E (E := fun y : M => TangentSpace I y)
            (gamma s) (0 : TangentSpace I (gamma s)) : TangentBundle I M))
      exact hgamma.zero_bundle (V := TangentSpace I) (F := E)
    · rw [sub_eq_zero.mpr hca, zero_mul, zero_smul]
      rfl
  · by_cases hcb : c = b
    · refine ⟨fun _ => 0, ?_, rfl, rfl, ?_⟩
      · change ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
          (fun s : ℝ =>
            (TotalSpace.mk' E (E := fun y : M => TangentSpace I y)
              (gamma s) (0 : TangentSpace I (gamma s)) : TangentBundle I M))
        exact hgamma.zero_bundle (V := TangentSpace I) (F := E)
      · rw [sub_eq_zero.mpr hcb.symm, mul_zero, zero_smul]
        rfl
    · exact _root_.DifferentialGeometry.exists_contMDiff_vectorFieldAlong_zero_endpoints
        (I := I) gamma hgamma a c b hca hcb P ((c - a) * (b - c))

end Riemannian
end Geometry
end DifferentialGeometry

end
