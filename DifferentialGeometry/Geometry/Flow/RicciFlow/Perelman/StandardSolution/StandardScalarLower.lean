module

public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardSolutionRealization
public import DifferentialGeometry.Geometry.Neck.Scalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLower

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev StandardScalarLower.E3 := EuclideanSpace ℝ (Fin 3)

private theorem scalar_lower_closed (S : PartialStandardSolution)
    (T : ℝ) (hT : 0 < T) (hTl : ENNReal.ofReal T < S.lifetime) :
    ∀ t ∈ Icc 0 T, ∀ x : StandardScalarLower.E3, 1 ≤ metricScalarAt (S.metric t) x := by
  have hslab : Icc 0 T ⊆ S.domain :=
    (Icc_subset_lifetimeInterval_iff S.lifetime S.lifetime_pos T hT.le).mpr hTl
  have hreg : Ioc 0 T ⊆ S.domain ∩ (lifetimeInterval S.lifetime S.lifetime_pos).regular := by
    intro s hs
    exact ⟨hslab ⟨hs.1.le, hs.2⟩,
      (mem_lifetimeInterval_regular S.lifetime S.lifetime_pos s).mpr
        ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt hTl⟩⟩
  obtain ⟨K, hK, hcurv⟩ := S.curvature_bound T hT.le hTl
  have h := le_scalar_of_initial_le S.toSolutionOn S.isSolutionOn hT
    hslab (fun s hs => (hreg hs).2)
    (S.complete 0 (hslab ⟨le_rfl, hT.le⟩)) hcurv
    (fun x => by
      change 1 ≤ metricScalarAt (S.metric 0) x
      rw [S.initial]
      exact DifferentialGeometry.RicciFlow.StandardCap.one_le_metricScalarAt x)
  intro t ht x
  exact h t ht x

theorem PartialStandardSolution.one_le_scalar (S : PartialStandardSolution)
    (t : ℝ) (ht : t ∈ S.domain) (x : StandardScalarLower.E3) : 1 ≤ metricScalarAt (S.metric t) x := by
  have htime := (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mp ht
  by_cases hp : 0 < t
  · exact scalar_lower_closed S t hp htime.2 t ⟨hp.le, le_rfl⟩ x
  · have hz : t = 0 := le_antisymm (le_of_not_gt hp) htime.1
    rw [hz, S.initial]
    exact DifferentialGeometry.RicciFlow.StandardCap.one_le_metricScalarAt x
end DifferentialGeometry.RicciFlow
