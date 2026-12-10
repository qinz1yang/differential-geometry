module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UniformSpace.OfCompactT2

public section


set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold Topology ContDiff Uniformity

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [CompactSpace M]
variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem scalar_uniform
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : D.RegularTime)
    {epsilon : Real} (hepsilon : 0 < epsilon) :
    ∀ᶠ t in 𝓝 (T : Real), ∀ x : M,
      |S.scalar t x - S.scalar (T : Real) x| < epsilon := by
  let _ : UniformSpace M := uniformSpaceOfCompactR1
  have hU : {p : Real × Real | dist p.1 p.2 < epsilon} ∈ 𝓤 Real :=
    Metric.dist_mem_uniformity hepsilon
  have hcarrier : D.carrier ∈ 𝓝 (T : Real) :=
    mem_of_superset (D.regular_isOpen.mem_nhds T.2) D.regular_subset
  have h := ContinuousOn.tendstoUniformly (α := Real) (β := M) (γ := Real)
    (f := S.scalar) (x := (T : Real)) (U := D.carrier) hcarrier hS.scalarCont
    {p : Real × Real | dist p.1 p.2 < epsilon} hU
  filter_upwards [h] with t ht
  intro x
  have hdist := ht x
  change dist (S.scalar (T : Real) x) (S.scalar t x) < epsilon at hdist
  rw [Real.dist_eq, abs_sub_comm] at hdist
  exact hdist

end DifferentialGeometry.RicciFlow

end
