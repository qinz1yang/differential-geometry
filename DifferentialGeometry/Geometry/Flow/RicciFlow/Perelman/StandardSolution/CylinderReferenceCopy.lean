module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ShrinkingCylinderSolution
public import DifferentialGeometry.Geometry.Metric.CompletenessPullback
public import DifferentialGeometry.Geometry.Neck.NormalizedDatum.Defs
public import DifferentialGeometry.Topology.Manifold.ModelChange.StandardModel
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Neck

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceCopy.C := Metric.sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 × ℝ
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceCopy.CylinderModel := (𝓡 2).prod 𝓘(ℝ)

def cylinderReferenceCopy : DifferentialGeometry.Topology.Manifold.ModelChange.StandardModelCopy DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceCopy.CylinderModel DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceCopy.C (EuclideanSpace ℝ (Fin 3)) :=
  DifferentialGeometry.Topology.Manifold.ModelChange.standardModelCopy (I := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceCopy.CylinderModel) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceCopy.C)
    (ContinuousLinearEquiv.ofFinrankEq (by simp))

def cylinderReferenceMetric : SmoothRiemannianMetric (𝓡 3) cylinderReferenceCopy.Q :=
  DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (roundCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) (n := 2))
    cylinderReferenceCopy.equiv.symm

theorem cylinderReferenceMetric_inner (q : cylinderReferenceCopy.Q)
    (v w : TangentSpace (𝓡 3) q) :
    cylinderReferenceMetric.inner q v w =
      (roundCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) (n := 2)).inner
        (cylinderReferenceCopy.equiv.symm q)
        (mfderiv (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceCopy.CylinderModel cylinderReferenceCopy.equiv.symm q v)
        (mfderiv (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceCopy.CylinderModel cylinderReferenceCopy.equiv.symm q w) :=
  DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner _ _ q v w

theorem pullback_cylinderReferenceMetric :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross cylinderReferenceMetric cylinderReferenceCopy.equiv =
      roundCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) (n := 2) := by
  apply DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_symm_eq_iff.mpr
  rfl

theorem cylinderReferenceMetric_edist (q r : cylinderReferenceCopy.Q) :
    riemannianEDistOf cylinderReferenceMetric q r =
      riemannianEDistOf (roundCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) (n := 2))
        (cylinderReferenceCopy.equiv.symm q) (cylinderReferenceCopy.equiv.symm r) :=
  edistOf_pullbackMetricCross _ _ q r

theorem cylinderReferenceMetric_edist_equiv (x y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceCopy.C) :
    riemannianEDistOf cylinderReferenceMetric
      (cylinderReferenceCopy.equiv x) (cylinderReferenceCopy.equiv y) =
        riemannianEDistOf (roundCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) (n := 2)) x y := by
  simpa only [Diffeomorph.symm_apply_apply] using
    cylinderReferenceMetric_edist (cylinderReferenceCopy.equiv x) (cylinderReferenceCopy.equiv y)

def cylinderPointedReference : PointedRiemannianManifold (𝓡 3) where
  M := cylinderReferenceCopy.Q
  basepoint := cylinderReferenceCopy.equiv (spherePoint, 0)
  metric := cylinderReferenceMetric

theorem cylinderPointedReference_complete : MetricComplete cylinderPointedReference := by
  have h0 : RiemannianMetricComplete (roundCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) (n := 2)) := by
    simpa only [shrinkingCylinderMetric_zero] using
      (shrinkingCylinderMetric_complete (E := (EuclideanSpace ℝ (Fin 3))) 0)
  have hQ : RiemannianMetricComplete cylinderReferenceMetric :=
    DifferentialGeometry.Geometry.Metric.riemannianMetricComplete_pullbackMetricCross
      h0 cylinderReferenceCopy.equiv.symm
  exact hQ.complete

end DifferentialGeometry.RicciFlow

end
