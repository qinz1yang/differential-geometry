module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Algebra.Support
public import DifferentialGeometry.Geometry.Boundary.Model.Basic

@[expose] public section

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Boundary.Manifold




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) (M) in
def BoundaryManifold : Type _ := {x : M // x ∈ I.boundary M}

instance : TopologicalSpace (BoundaryManifold I M) :=
  inferInstanceAs (TopologicalSpace {x : M // x ∈ I.boundary M})

instance : CoeOut (BoundaryManifold I M) M :=
  ⟨Subtype.val⟩

def boundaryInclusion (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] :
    BoundaryManifold I M → M :=
  Subtype.val

namespace BoundaryManifold

instance instT2Space [T2Space M] : T2Space (BoundaryManifold I M) :=
  inferInstanceAs (T2Space {x : M // x ∈ I.boundary M})

end BoundaryManifold

namespace BoundaryManifold

variable [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I]
variable [IsManifold I ∞ M]

def boundaryChartSource (x : BoundaryManifold I M) :
    Set (BoundaryManifold I M) :=
  {y : BoundaryManifold I M | (y : M) ∈ (chartAt H (x : M)).source}

def boundaryChartTarget (x : BoundaryManifold I M) :
    Set hI.boundaryH :=
  hI.inclH ⁻¹' (chartAt H (x : M)).target

def boundaryChartFun [Nonempty hI.boundaryH] (x y : BoundaryManifold I M) :
    hI.boundaryH :=
  Function.invFun hI.inclH (chartAt H (x : M) (y : M))

open Classical in
def boundaryChartInvFun (x : BoundaryManifold I M)
    (z : hI.boundaryH) : BoundaryManifold I M :=
  if h : (chartAt H (x : M)).symm (hI.inclH z) ∈ I.boundary M then
    ⟨(chartAt H (x : M)).symm (hI.inclH z), h⟩
  else
    x

end BoundaryManifold

namespace BoundaryManifold

variable [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I]
variable [IsManifold I ∞ M]

instance instSigmaCompactSpace [SigmaCompactSpace M] :
    SigmaCompactSpace (BoundaryManifold I M) := by
  have hOne : (∞ : WithTop ℕ∞) ≠ 0 := (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have h_closed : IsClosed (I.boundary M) :=
    ModelWithCorners.isClosed_boundary (I := I) (n := ∞) hOne
  exact h_closed.sigmaCompactSpace

end BoundaryManifold




end DifferentialGeometry.Geometry.Boundary.Manifold
