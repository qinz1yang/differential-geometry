module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Instances.Complex

@[expose] public section

noncomputable section

open TopologicalSpace

namespace TopologicalSpace.Opens

instance instLocallyCompactSpace {M : Type*} [TopologicalSpace M] [LocallyCompactSpace M]
    (U : Opens M) : LocallyCompactSpace U :=
  U.isOpen.locallyCompactSpace

instance instSigmaCompactSpaceComplex (U : Opens ℂ) : SigmaCompactSpace U := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

end TopologicalSpace.Opens

namespace DifferentialGeometry.Topology.Compactness


theorem isSigmaCompact_of_isOpen
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [SigmaCompactSpace M]
    {U : Set M} (hU : IsOpen U) : IsSigmaCompact U := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : SecondCountableTopology H := I.secondCountableTopology
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance


end DifferentialGeometry.Topology.Compactness

namespace TopologicalSpace.Opens

scoped instance instSigmaCompactSpaceOpensChartedSpaceThreeSpace
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace Real (Fin 3)) M]
    [SigmaCompactSpace M] (U : Opens M) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen
      (modelWithCornersSelf Real (EuclideanSpace Real (Fin 3))) U.isOpen)

end TopologicalSpace.Opens
