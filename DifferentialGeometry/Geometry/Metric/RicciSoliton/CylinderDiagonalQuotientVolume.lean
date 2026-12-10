module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Covering
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderQuotients
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
  (riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric)

namespace DifferentialGeometry.Geometry

local notation "Cylinder" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ
local notation "CylinderI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)

section

local instance cylinderMeasurableSpace : MeasurableSpace Cylinder := borel Cylinder
private local instance cylinderBorelSpace : BorelSpace Cylinder := ⟨rfl⟩
local instance quotientMeasurableSpace : MeasurableSpace DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient :=
  borel DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient
private local instance quotientBorelSpace : BorelSpace DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient := ⟨rfl⟩

private theorem encard_cylinderDiagonalQuotientMap_fiber (y : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient) :
    {x : Cylinder | DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x = y}.encard = (2 : ℕ∞) := by
  classical
  revert y
  refine Quotient.ind (motive := fun y : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient =>
    {x : Cylinder | DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x = y}.encard = (2 : ℕ∞)) fun x₀ => ?_
  have hfix : x₀ ≠ DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph x₀ := by
    intro h
    exact DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph_fixed_point_free x₀ h.symm
  have hset : {x : Cylinder | DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x =
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x₀} = {x₀, DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalDiffeomorph x₀} := by
    ext x
    rw [Set.mem_ofPred_eq, DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_eq_iff]
    exact ⟨fun h => h, fun h => h⟩
  change {x : Cylinder | DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x =
    DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap x₀}.encard = (2 : ℕ∞)
  rw [hset, Set.encard_insert_of_notMem (by simpa using hfix),
    Set.encard_singleton]
  norm_num

theorem map_cylinderDiagonalQuotientMap_riemannianVolumeMeasure :
    Measure.map DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
          (I := CylinderI) (M := Cylinder)
          roundThreeCylinderShrinkerMetric) =
      (2 : ENNReal) •
        DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
          (I := CylinderI) (M := DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient) cylinderDiagonalQuotientMetric :=
  riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric
    (I := CylinderI) (M := Cylinder) (N := DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient)
    roundThreeCylinderShrinkerMetric cylinderDiagonalQuotientMetric
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph
    localPullMetric_cylinderDiagonalQuotientMetric 2 encard_cylinderDiagonalQuotientMap_fiber

end

end DifferentialGeometry.Geometry
