module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import DifferentialGeometry.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology ContDiff Manifold NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

section MetricCoordinates

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem solution_metric_coordinate_jets_tendsto_terminal_of_uniformCauchy
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b : ℝ} (hab : a < b)
    (hslab : Set.Icc a b ⊆ D.carrier)
    (x₀ : M) (i j : CoordinateIdx (𝕜 := ℝ) E)
    {U : Set E} (hU : IsOpen U) (hchart : U ⊆ (extChartAt I x₀).target)
    (N : ℕ)
    (hc : ∀ r ≤ N, UniformCauchySeqOn (fun t => iteratedFDeriv ℝ r
      (metricFlatModelInChartComponent (I := I) (S.base.metric t) x₀ i j)) (𝓝[<] b) U) :
    ∀ r ≤ N, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ r
      (metricFlatModelInChartComponent (I := I) (S.base.metric t) x₀ i j))
      (iteratedFDeriv ℝ r
        (metricFlatModelInChartComponent (I := I) (S.base.metric b) x₀ i j)) (𝓝[<] b) U := by
  refine DifferentialGeometry.Analysis.tendstoUniformlyOn_iteratedFDeriv_of_uniformCauchySeqOn hU _ _ N ?_ hc ?_
  · intro t y hy
    have h := metricFlatModelInChart_component_contDiffWithinAt_of_mem
      (I := I) (S.base.metric t) x₀ (hchart hy) i j
    rw [ModelWithCorners.range_eq_univ (I := I)] at h
    exact (contDiffWithinAt_univ.mp h).contDiffWithinAt
  · intro y hy
    let p := (extChartAt I x₀).symm y
    let v := (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ p
      ((Module.finBasis ℝ E) i)
    let w := (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ p
      ((Module.finBasis ℝ E) j)
    have heq (t : ℝ) :
        metricFlatModelInChartComponent (I := I) (S.base.metric t) x₀ i j y =
          (S.base.metric t).inner p v w :=
      metricFlatModelInChart_apply_of_target (I := I) (S.base.metric t) x₀
        (hchart hy) ((Module.finBasis ℝ E) i) ((Module.finBasis ℝ E) j)
    simp_rw [heq]
    have hnear : ∀ᶠ t in 𝓝[<] b, t ∈ Set.Ioo a b := Ioo_mem_nhdsLT hab
    have htime : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝[D.carrier] b) :=
      tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
        hnear.mono fun t ht => hslab ⟨ht.1.le, ht.2.le⟩⟩
    exact (hS.smoothMetric.coeff_cont p v w b (hslab ⟨hab.le, le_rfl⟩)).tendsto.comp htime

end MetricCoordinates

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
