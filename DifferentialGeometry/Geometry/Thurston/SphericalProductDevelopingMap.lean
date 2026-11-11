module

public import DifferentialGeometry.Geometry.Thurston.SphericalProductParallelLine
public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.Compactness
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
public import DifferentialGeometry.Geometry.Curvature.ModelChange
public import DifferentialGeometry.Geometry.Curvature.ScalarSectional
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Geometry.Metric.Pullback.Product
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SimplyConnectedSpaceForm
public import DifferentialGeometry.Geometry.Metric.UniversalCover.ParallelLineSplitting
public import DifferentialGeometry.Topology.Manifold.SmoothTwoSidedCollar
public import DifferentialGeometry.Geometry.Metric.Product.SphereLine.DevelopingMap
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.UniformSpace.Pi

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.SphericalProduct

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CI" => SpatialNeckCylinderModel
local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2
local notation "MM3" => DifferentialGeometry.Topology.Morse.MorseModel 3

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem metricScalarAt_roundMetric_two (x : SpatialNeckSphere) :
    metricScalarAt (roundMetric (E := E3) (n := 2)) x = 2 := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨by simp⟩
  have hsec : ∀ u v : TangentSpace (𝓡 2) x,
      metricRm04StandardAt (roundMetric (E := E3) (n := 2)) x u v v u =
        1 * ((roundMetric (E := E3) (n := 2)).inner x u u *
            (roundMetric (E := E3) (n := 2)).inner x v v -
          ((roundMetric (E := E3) (n := 2)).inner x u v) ^ 2) := by
    intro u v
    simpa only [one_mul, pow_two] using roundMetric_sec_value (E := E3) (n := 2) x u v
  have h := Riemannian.metricScalarAt_of_constant_sectional
    (I := 𝓡 2) (M := SpatialNeckSphere) (roundMetric (E := E3) (n := 2)) x 1 hsec
  rw [finrank_euclideanSpace_fin, mul_one] at h
  rw [h]
  norm_num

theorem metricScalarAt_sphericalProductModelMetric (p : SpatialNeckCylinder) :
    metricScalarAt sphericalProductModelMetric p = 2 := by
  rw [sphericalProductModelMetric_eq_prod, metricScalarAt_productMetric,
    metricScalarAt_roundMetric_two, metricScalarAt_eq_zero_of_finrank_le_one _ (by simp)]
  norm_num

omit [CompactSpace M] [ConnectedSpace M] in
theorem metricScalarAt_eq_two_of_modelAtlas (g : SmoothRiemannianMetric (𝓡 3) M)
    (hA : DifferentialGeometry.Geometry.ModelAtlas g sphericalProductModelMetric) (x : M) :
    metricScalarAt g x = 2 := by
  obtain ⟨e, hx, he⟩ := hA x
  let O : TopologicalSpace.Opens SpatialNeckCylinder := ⟨e.source, e.open_source⟩
  let Phi : O → M := fun y => e y
  have hPhi : IsLocalDiffeomorph CI (𝓡 3) ∞ Phi :=
    isLocalDiffeomorph_restrict_open O (fun y => ⟨e, y.2, Set.eqOn_refl _ _⟩)
  have hpull : localPullMetric g Phi hPhi = sphericalProductModelMetric.restrictOpen O := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner]
    rw [show Phi = fun y : O => e (y : SpatialNeckCylinder) from rfl,
      DifferentialGeometry.mfderiv_restrict_open]
    exact he y y.2 v w
  have hy : e.symm x ∈ e.source := e.map_target hx
  have hex : e (e.symm x) = x := e.right_inv hx
  have h1 := metricScalarAt_localPull g Phi hPhi ⟨e.symm x, hy⟩
  rw [hpull, CheegerGromovCompactness.metricScalarAt_restrictOpen] at h1
  change _ = metricScalarAt g (e (e.symm x)) at h1
  rw [hex] at h1
  rw [← h1]
  exact metricScalarAt_sphericalProductModelMetric _

theorem exists_developing_of_modelAtlas (g : SmoothRiemannianMetric (𝓡 3) M)
    (hg : DifferentialGeometry.RiemannianMetricComplete g)
    (hA : DifferentialGeometry.Geometry.ModelAtlas g sphericalProductModelMetric) :
    ∃ f : SpatialNeckCylinder → M, IsLocalDiffeomorph CI (𝓡 3) ∞ f ∧
      ∀ (x : SpatialNeckCylinder) (v w : TangentSpace CI x),
        g.inner (f x) (mfderiv CI (𝓡 3) f x v) (mfderiv CI (𝓡 3) f x w) =
          sphericalProductModelMetric.inner x v w := by
  let idJ : M ≃ₘ⟮𝓡 3, morseModelThree⟯ M :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv (𝓡 3) M morseEquivThree
  have hAJ : DifferentialGeometry.Geometry.ModelAtlas (g.transContinuousLinearEquiv morseEquivThree)
      sphericalProductModelMetric := hA.pullback idJ.symm
  let : NeZero (Module.finrank ℝ MM3) :=
    ⟨by simp [DifferentialGeometry.Topology.Morse.MorseModel]⟩
  exact exists_developing_of_parallelLine g hg (metricScalarAt_eq_two_of_modelAtlas g hA)
    (ricciLine _ hAJ) rfl (isParallelSubmoduleFamily_ricciLine _ hAJ)

end DifferentialGeometry.Geometry.SphericalProduct
