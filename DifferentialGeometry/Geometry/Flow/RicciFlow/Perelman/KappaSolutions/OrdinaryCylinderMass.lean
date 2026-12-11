module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkerModelMasses
public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Asymptotic
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMass
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Mass
public import DifferentialGeometry.Topology.Homotopy.LoopModel

public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Geometry.Metric.RicciSoliton

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

set_option backward.isDefEq.respectTransparency false in
theorem scalarOneShrinkingCylinderMetric_zero_eq_roundShrinker :
    Metric.Cylinder.scalarOneShrinkingCylinderMetric 0 (by norm_num) = roundThreeCylinderShrinkerMetric := by
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨y, z⟩ ⟨v, a⟩ ⟨w, b⟩
  rw [Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner]
  simp [roundThreeCylinderShrinkerMetric, roundTwoSphereShrinkerMetric,
    roundSphereShrinkerMetric, SmoothRiemannianMetric.prod_inner,
    scaleMetric_inner, euclideanMetric_inner, mul_comm]

theorem normalizedShrinkerMass_eq_of_ordinary_cylinder
    (P : PointedRiemannianManifold (𝓡 3)) (g : SmoothRiemannianMetric (𝓡 3) P.M)
    (f : C^∞⟮(𝓡 3), P.M; ℝ⟯)
    (d : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, (𝓡 3)⟯ P.M)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g d = Metric.Cylinder.scalarOneShrinkingCylinderMetric 0 (by norm_num))
    (hpotential : ∀ z : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, f (d z) = 1 + z.2 ^ 2 / 4) :
    normalizedShrinkerMass g f = ENNReal.ofReal (2 * Real.exp (-1)) := by
  rw [normalizedShrinkerMass_pullbackMetricCross (M := P.M) (N := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)
    (by simp) g f d,
    hmetric, scalarOneShrinkingCylinderMetric_zero_eq_roundShrinker]
  convert normalizedShrinkerMass_roundThreeCylinderShrinker using 2
  funext z
  simpa only [roundThreeCylinderShrinkerPotential_apply] using hpotential z

theorem one_half_lt_asymptoticReducedVolume_of_ordinary_cylinder
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := (𝓡 3)) (M := M)) (b : ℝ) (p : M)
    (P : PointedRiemannianManifold (𝓡 3)) (g : SmoothRiemannianMetric (𝓡 3) P.M)
    (f : C^∞⟮(𝓡 3), P.M; ℝ⟯)
    (d : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, (𝓡 3)⟯ P.M)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g d = Metric.Cylinder.scalarOneShrinkingCylinderMetric 0 (by norm_num))
    (hpotential : ∀ z : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, f (d z) = 1 + z.2 ^ 2 / 4)
    (hmass : normalizedShrinkerMass g f = asymptoticReducedVolume S b p) :
    (1 / 2 : ℝ≥0∞) < asymptoticReducedVolume S b p := by
  rw [← hmass, normalizedShrinkerMass_eq_of_ordinary_cylinder P g f d hmetric hpotential]
  have h : (1 / 2 : ℝ) < 2 * Real.exp (-1) := by
    rw [Real.exp_neg]
    have he : 0 < Real.exp (1 : ℝ) := Real.exp_pos 1
    have hinv : (1 / 4 : ℝ) < (Real.exp 1)⁻¹ := by
      have hh := one_div_lt_one_div_of_lt (show (0 : ℝ) < Real.exp 1 from he)
        (show Real.exp 1 < 4 from Real.exp_one_lt_three.trans (by norm_num))
      simpa only [one_div] using hh
    linarith
  have ho := ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * Real.exp (-1)) |>.2 h
  norm_num only [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at ho
  exact ho

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
