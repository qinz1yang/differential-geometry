module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.ClosedHalfLineSolution
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Order.Notation

@[expose] public section

section
set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open Perelman.CanonicalNeighborhood Perelman.CanonicalNeighborhood.FiniteHorn
open Perelman.KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : PointedFlowSeq.{u, 0, 0} Topology.Manifold.ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel}
  {phi : ℕ → ℕ} (Phi : PointedCGHMaps X P phi)
  {R : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M} {bf : BumpFamily Phi}
  {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}

def HalfLineMetricConvergenceData.pointedFlow
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (hcarrier : X.D.carrier = Iic 0) (hregular : Iio 0 ⊆ X.D.regular) :
    PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel X.D := by
  let _ : NeZero (Module.finrank ℝ Surgery.Topology.ThreeSpace) :=
    ⟨by simp [Surgery.Topology.ThreeSpace]⟩
  exact { M := P.M
          topology := P.topology
          charted := P.charted
          smooth := P.smooth
          sigmaCompact := P.sigmaCompact
          t2 := P.t2
          t2TangentBundle := P.t2TangentBundle
          basepoint := P.basepoint
          S := { base := { metric := co.gInf } }
          isSolution := co.isSolutionOn Phi hcarrier hregular }

end DifferentialGeometry.CheegerGromovCompactness

end

end
