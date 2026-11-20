module

public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Topology.Manifold.Background
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

@[expose] def standardCapRho (r : ℝ) : ℝ := if r ≤ 0 then 0 else Real.exp (-1 / r)

@[expose] def standardCapEta (r : ℝ) : ℝ :=
  standardCapRho (1 - r) / (standardCapRho r + standardCapRho (1 - r))

@[expose] def standardCapShift : ℝ := Real.pi / Real.sqrt 2 - 1 / 2

@[expose] def standardCapAngle (r : ℝ) : ℝ :=
  (Real.sqrt 2)⁻¹ * ∫ u in (0 : ℝ)..r, standardCapEta (u - standardCapShift)

@[expose] def standardCapWarp (r : ℝ) : ℝ := Real.sqrt 2 * Real.sin (standardCapAngle r)

@[expose] def standardCapInner (x v w : ThreeSpace) : ℝ :=
  if x = 0 then ⟪v, w⟫_ℝ else
    (standardCapWarp ‖x‖ / ‖x‖) ^ 2 * ⟪v, w⟫_ℝ +
      (1 - (standardCapWarp ‖x‖ / ‖x‖) ^ 2) * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ / ‖x‖ ^ 2

structure OrientedThreeStage where
  Carrier : Type u
  [topology : TopologicalSpace Carrier]
  [charts : ChartedSpace ThreeSpace Carrier]
  [smooth : IsManifold ThreeModel ∞ Carrier]
  [hausdorff : T2Space Carrier]
  [compact : CompactSpace Carrier]
  orientation : TangentOrientationSection Carrier

attribute [instance] OrientedThreeStage.topology OrientedThreeStage.charts
  OrientedThreeStage.smooth OrientedThreeStage.hausdorff OrientedThreeStage.compact

namespace OrientedThreeStage

abbrev Metric (P : OrientedThreeStage.{u}) := SmoothRiemannianMetric ThreeModel P.Carrier

@[expose] def chartVector (P : OrientedThreeStage.{u}) (p x : P.Carrier) (i : Fin 3) :
    TangentSpace ThreeModel x :=
  (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).symmL ℝ x
    (EuclideanSpace.single i (1 : ℝ))

end OrientedThreeStage

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
