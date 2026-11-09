module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.StandardPrimes
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LensGroup

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem isPrime_lensSpaceFormGroup (p : ℕ) [NeZero p] (q : ℤ) (hpq : IsCoprime (p : ℤ) q) :
    DifferentialGeometry.Topology.ThreeManifold.IsPrime (lensSpaceFormGroup p q hpq).manifold :=
  DifferentialGeometry.Topology.ThreeManifold.isPrime_of_isStandardFactor _ (isStandardFactor_lensSpaceFormGroup p q hpq)

end DifferentialGeometry.Topology.ThreeManifold.Seifert
