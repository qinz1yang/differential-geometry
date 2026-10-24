import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivative
import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Smoothness

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tensorRSChartESectionRepr_contDiffOn {r s : ℕ}
    (S : ContMDiffSection I (TensorRSModel r s ℝ E) ∞
      (fun x : M => TensorRSSpace r s I x)) (α : M) :
    ContDiffOn ℝ ∞
      (fun y : E =>
        tensorRSChartESectionRepr (I := I) r s α (fun x : M => S x)
          ((extChartAt I α).symm y))
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) := by
  classical
  let e := trivializationAt (TensorRSModel r s ℝ E)
    (fun x : M => TensorRSSpace r s I x) α
  have hbase : e.baseSet = (chartAt H α).source := by
    change ((trivializationAt (Tensor0SModel r ℝ E)
        (fun x : M => Tensor0SSpace r I x) α).baseSet) ∩
        ((trivializationAt (Tensor0SModel s ℝ E)
          (fun x : M => Tensor0SSpace s I x) α).baseSet) =
          (chartAt H α).source
    change (trivializationAt E (TangentSpace I) α).baseSet ∩
          (trivializationAt E (TangentSpace I) α).baseSet =
        (chartAt H α).source
    rw [Set.inter_self]
    rfl
  have hsection :
      ContMDiffOn I (𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun x : M => (e ⟨x, S x⟩).2) e.baseSet :=
    (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
      (e := e)).mp S.contMDiff.contMDiffOn
  have hrepr :
      ContMDiffOn I (𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun b : M =>
          tensorRSChartESectionRepr (I := I) r s α
            (fun y : M => S y) b) e.baseSet := by
    refine hsection.congr ?_
    intro x hx
    change e.linearMapAt ℝ x (S x) = _
    rw [Bundle.Trivialization.linearMapAt_apply, ite_eq_left hx]
  let φ := extChartAt I α
  have hsymm_on :
      ContMDiffOn 𝓘(ℝ, E) I (∞ : WithTop ℕ∞) φ.symm φ.target :=
    contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := α)
  have hcomp_on :
      ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun y : E =>
          tensorRSChartESectionRepr (I := I) r s α
            (fun x : M => S x) (φ.symm y)) φ.target :=
    hrepr.comp hsymm_on (by
      intro y hy
      have hsource := (extChartAt I α).map_target hy
      rw [extChartAt_source] at hsource
      rw [hbase]
      exact hsource)
  refine (contMDiffOn_iff_contDiffOn.mp hcomp_on).mono ?_
  rintro z ⟨x, hx_good, rfl⟩
  exact interior_subset
    (chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx_good)

end Connection
end Geometry
end DifferentialGeometry

end
