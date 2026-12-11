module

public import DifferentialGeometry.Geometry.Comparison.Volume.AllCentreSeedVolume

public import DifferentialGeometry.Analysis.Asymptotics.ExponentialBounds
public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import DifferentialGeometry.Geometry.Comparison.Volume.ModelVolumeBounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleConstants
public import DifferentialGeometry.Geometry.Comparison.Volume.InteriorBallLowerBound
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
public import DifferentialGeometry.Topology.Manifold.Background

public section

section
set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison

universe u

theorem modelVolume_neg_inv_sq_scale {r : ℝ} (hr : 0 < r) (c : ℝ) :
    modelVolume (-(r ^ 2)⁻¹) 3 (r * c) = r ^ 3 * modelVolume (-((1 : ℝ) ^ 2)) 3 c := by
  have h := modelVolume_neg_sq_scale 1 r c 3 zero_le_one hr (by norm_num)
  have hq : (1 / r) ^ 2 = (r ^ 2)⁻¹ := by field_simp
  rw [hq] at h
  exact h

theorem modelVolume_neg_one_pos {c : ℝ} (hc : 0 < c) :
    0 < modelVolume (-((1 : ℝ) ^ 2)) 3 c :=
  lt_of_lt_of_le (by have := euclideanUnitBallVolume_pos 3; positivity)
    (DifferentialGeometry.Geometry.Comparison.Volume.Model.euclideanUnitBallVolume_mul_pow_le_modelVolume_neg_sq
      (n := 3) (by norm_num) (q := 1) hc.le)

theorem exists_local_ball_volume_lower_bound_of_volume_test (w : ℝ) (hw : 0 < w) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [T2Space X] [CompactSpace X]
        (g : SmoothRiemannianMetric ThreeModel X) (p : X) (r : ℝ), 0 < r →
        (∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure ThreeModel X g (riemannianBallOf g p r) →
        ∀ y ∈ riemannianBallOf g p (r / 8), ∀ z : X,
          riemannianEDistOf g y z < ENNReal.ofReal (r / 8) → ∀ b : ℝ, 0 < b → b ≤ r / 8 →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure ThreeModel X g
                (riemannianBallOf g z b) := by
  refine ⟨w * Real.exp (-3) / 8 ^ 3, by positivity, ?_⟩
  intro X _ _ _ _ _ g p r hr hsec hvol y hy z hz b hb hbr
  have hcomp : RiemannianMetricComplete (I := ThreeModel) g := RiemannianMetricComplete.of_compact g
  have hzquarter : z ∈ riemannianBallOf g p (r / 4) := by
    change riemannianEDistOf g p z < ENNReal.ofReal (r / 4)
    calc riemannianEDistOf g p z ≤ riemannianEDistOf g p y + riemannianEDistOf g y z :=
          riemannianEDistOf_triangle g p y z
      _ < ENNReal.ofReal (r / 8) + ENNReal.ofReal (r / 8) := ENNReal.add_lt_add hy hz
      _ = ENNReal.ofReal (r / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have h := Volume.riemannianBallOf_volume_lower_of_nearby_center g hcomp p z
    (s := r) (r := b) (w := w) hr hb (by linarith) hzquarter hsec (by simpa [hdim] using hvol)
  have hcoef : w * Real.exp (-3 * ((Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace - 1 : ℕ) : ℝ) / 2) /
      8 ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace * b ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace =
      (w * Real.exp (-3) / 8 ^ 3) * b ^ 3 := by
    rw [hdim]
    norm_num
  rw [hcoef] at h
  rwa [← ENNReal.ofReal_pow hb.le, ← ENNReal.ofReal_mul (by positivity)]

end DifferentialGeometry.Geometry.Comparison
end
end



open DifferentialGeometry.Geometry.Comparison

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Comparison.Volume
universe u

theorem seed_scale_down :
    ∃ c : ℝ, 0 < c ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [T2Space X] [CompactSpace X]
        (g : SmoothRiemannianMetric ThreeModel X) (p : X) (w r a : ℝ), 0 < w → 0 < a → a ≤ r →
        (∀ q ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure ThreeModel X g (riemannianBallOf g p r) →
        (∀ q ∈ riemannianBallOf g p a, SectionalBoundedBelowAt g q (-(a ^ 2)⁻¹)) ∧
          ENNReal.ofReal (c * w * a ^ 3) ≤
            Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure ThreeModel X g (riemannianBallOf g p a) := by
  set V1 : ℝ := modelVolume (-((1 : ℝ) ^ 2)) 3 1 with hV1
  have hV1pos : 0 < V1 := modelVolume_neg_one_pos one_pos
  have hω := Volume.Model.euclideanUnitBallVolume_pos 3
  refine ⟨Volume.Model.euclideanUnitBallVolume 3 / V1, by positivity, ?_⟩
  intro X _ _ _ _ _ g p w r a hw ha har hsec hvol
  have hr : 0 < r := ha.trans_le har
  refine ⟨fun q hq => ?_, ?_⟩
  · refine (hsec q ?_).mono ?_
    · have hq' : riemannianEDistOf g p q < ENNReal.ofReal a := hq
      exact hq'.trans_le (ENNReal.ofReal_le_ofReal har)
    · have : a ^ 2 ≤ r ^ 2 := by nlinarith
      have h2 : (r ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ := inv_anti₀ (by positivity) this
      linarith
  · have hΛ : (0 : ℝ) ≤ (r ^ 2)⁻¹ := by positivity
    have hcross := FILL910.localBishopGromov_cross_of_compact_three g p hΛ ha har hsec
    have hVr : modelVolume (-(r ^ 2)⁻¹) 3 r = r ^ 3 * V1 := by
      have h := modelVolume_neg_inv_sq_scale hr 1
      rw [mul_one] at h
      exact h
    have hVa : Volume.Model.euclideanUnitBallVolume 3 * a ^ 3 ≤ modelVolume (-(r ^ 2)⁻¹) 3 a := by
      have h :=
        DifferentialGeometry.Geometry.Comparison.Volume.Model.euclideanUnitBallVolume_mul_pow_le_modelVolume_neg_sq
          (n := 3) (by norm_num) (q := 1 / r) ha.le
      have hq : (1 / r) ^ 2 = (r ^ 2)⁻¹ := by field_simp
      rwa [hq] at h
    rw [hVr] at hcross
    set Va := Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure ThreeModel X g (riemannianBallOf g p a)
      with hVa'
    have hkey : ENNReal.ofReal (r ^ 3 * V1) * ENNReal.ofReal (Volume.Model.euclideanUnitBallVolume 3 / V1 * w * a ^ 3) ≤
        ENNReal.ofReal (r ^ 3 * V1) * Va := by
      have hmul : ENNReal.ofReal (w * r ^ 3) * ENNReal.ofReal (Volume.Model.euclideanUnitBallVolume 3 * a ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume g p r * ENNReal.ofReal (modelVolume (-(r ^ 2)⁻¹) 3 a) := by
        gcongr
        exact hvol
      have heq : r ^ 3 * V1 * (Volume.Model.euclideanUnitBallVolume 3 / V1 * w * a ^ 3) =
          w * r ^ 3 * (Volume.Model.euclideanUnitBallVolume 3 * a ^ 3) := by
        field_simp
      rw [← ENNReal.ofReal_mul (by positivity), heq, ENNReal.ofReal_mul (by positivity)]
      exact hmul.trans hcross
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top).mp hkey

end DifferentialGeometry.Geometry.Comparison.Volume
