module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.StandardPrimes
public import DifferentialGeometry.Topology.ThreeManifold.LensSpace

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert

theorem isPrime_lensSpaceFormGroup (p : ℕ) [NeZero p] (q : ℤ) (hpq : IsCoprime (p : ℤ) q) :
    DifferentialGeometry.Topology.ThreeManifold.IsPrime (ThreeManifold.lensSpaceFormGroup p q hpq).manifold :=
  DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.isPrime_of_isStandardFactor _ (ThreeManifold.isStandardFactor_lensSpaceFormGroup p q hpq)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert
