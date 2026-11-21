module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere

@[expose] public section

set_option autoImplicit false

open Function Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphereSeparation

def AxialInterval (a : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-a) a, isOpen_Ioo⟩

def axialZero {a : ℝ} (ha : 0 < a) : AxialInterval a :=
  ⟨0, neg_lt_zero.mpr ha, ha⟩

def negativeHalfDomain {a : ℝ} (ha : 0 < a) :
    Set (SphereTwo × AxialInterval a) :=
  Set.univ ×ˢ Iio (axialZero ha)

def zeroSliceDomain {a : ℝ} (ha : 0 < a) :
    Set (SphereTwo × AxialInterval a) :=
  Set.univ ×ˢ {axialZero ha}

def positiveHalfDomain {a : ℝ} (ha : 0 < a) :
    Set (SphereTwo × AxialInterval a) :=
  Set.univ ×ˢ Ioi (axialZero ha)

def negativeHalfImage {N : Type*} {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (ha : 0 < a) : Set N :=
  Φ '' negativeHalfDomain ha

def zeroSliceImage {N : Type*} {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (ha : 0 < a) : Set N :=
  Φ '' zeroSliceDomain ha

def positiveHalfImage {N : Type*} {a : ℝ}
    (Φ : SphereTwo × AxialInterval a → N) (ha : 0 < a) : Set N :=
  Φ '' positiveHalfDomain ha

end DifferentialGeometry.Topology.SphereSeparation
