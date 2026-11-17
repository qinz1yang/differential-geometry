module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Dynamics.Flow
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Separation.CompletelyRegular
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.CompactTransfer
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphCompactTarget
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import DifferentialGeometry.Topology.Sublevel
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [instE : NormedAddCommGroup E] [instER : NormedSpace ℝ E]
  [instEF : FiniteDimensional ℝ E]
  {H : Type*} [instH : TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [instIB : I.Boundaryless]
  {N M : Type*} [instN : TopologicalSpace N] [instNC : ChartedSpace H N]
  [instNM : IsManifold I ∞ N] [instNCompact : CompactSpace N] [instNNonempty : Nonempty N]
  [instM : TopologicalSpace M] [instMC : ChartedSpace H M] [instMM : IsManifold I ∞ M]
  [instMConnected : ConnectedSpace M] [instMT2 : T2Space M]

end DifferentialGeometry.Geometry.Collapse
