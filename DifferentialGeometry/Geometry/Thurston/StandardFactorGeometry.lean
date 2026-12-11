module

public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.AntipodalQuotient
public import DifferentialGeometry.Geometry.Metric.AddCircle
public import DifferentialGeometry.Geometry.Thurston.ElementaryModels
public import DifferentialGeometry.Topology.Diffeomorph.Product
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OrientedPresentation
public import DifferentialGeometry.Topology.ThreeManifold.SphereMappingTorusTrivialization
public import Mathlib.Topology.Algebra.ProperAction.Basic
import all DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric
import all DifferentialGeometry.Topology.ThreeManifold.StandardFactors
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

namespace DifferentialGeometry.Geometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped _root_.Manifold ContDiff
set_option autoImplicit false
noncomputable section

section
open scoped EuclideanSpace
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Product
open scoped _root_.Manifold ContDiff _root_.Topology

theorem flatCircle_model_atlas :
    ModelAtlas AddCircle.flatMetric (DifferentialGeometry.euclideanMetric (E := ℝ)) := by
  intro z
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨e, ht, he⟩ := AddCircle.isLocalDiffeomorph_coe t
  refine ⟨e, ?_, ?_⟩
  · convert e.toPartialEquiv.map_source ht using 1
    exact he ht
  · intro y hy v w
    have hnear : (fun t : ℝ => (t : AddCircle (1 : ℝ))) =ᶠ[nhds y] e :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hy) he
    have hder : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun t : ℝ => (t : AddCircle (1 : ℝ))) y : ℝ →L[ℝ] ℝ) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e y := hnear.mfderiv_eq
    rw [← he hy, ← hder]
    exact (AddCircle.flatMetric_inner_mfderiv_coe y v w).trans (mul_comm (show ℝ from v) (show ℝ from w))

abbrev PeriodicCylinder := SpatialNeckSphere × AddCircle (1 : ℝ)
def periodicCylinderMetric : SmoothRiemannianMetric SpatialNeckCylinderModel PeriodicCylinder :=
  (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).prod AddCircle.flatMetric

theorem periodicCylinder_model_atlas :
    CompleteModelAtlas periodicCylinderMetric sphericalProductModelMetric := by
  refine ⟨RiemannianMetricComplete.of_compact _, ?_⟩
  intro x
  obtain ⟨e, hx, he⟩ := flatCircle_model_atlas x.2
  let d := DifferentialGeometry.Topology.PartialDiffeomorph.prod
    (Diffeomorph.refl (𝓡 2) SpatialNeckSphere ∞).toPartialDiffeomorph e
  refine ⟨d, ⟨Set.mem_univ x.1, hx⟩, ?_⟩
  rintro ⟨y,z⟩ hy ⟨v,a⟩ ⟨w,b⟩
  have hd : mfderiv SpatialNeckCylinderModel SpatialNeckCylinderModel d (y,z) =
      (mfderiv (𝓡 2) (𝓡 2) id y).prodMap (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) e z) :=
    mfderiv_prodMap mdifferentiableAt_id (e.mdifferentiableAt (by decide) hy.2)
  rw [hd, mfderiv_id]
  change (periodicCylinderMetric.inner (y,e z))
    (v,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) e z a)
    (w,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) e z b) = _
  exact (SmoothRiemannianMetric.prod_inner (I := 𝓡 2) (J := 𝓘(ℝ,ℝ))
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) AddCircle.flatMetric
    (y,e z) (v,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) e z a)
    (w,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) e z b)).trans (by
      have hc := he z hy.2 a b
      change _ = _ + a * b
      rw [hc]
      exact congrArg (_ + ·) (mul_comm b a))

def sphereTwoTimesCircleToPeriodic :
    DifferentialGeometry.Topology.SphereTwoTimesCircle ≃ₘ⟮(𝓡 2).prod (𝓡 1),
      SpatialNeckCylinderModel⟯ PeriodicCylinder :=
  (Diffeomorph.refl (𝓡 2) SpatialNeckSphere ∞).prodCongrCross
    DifferentialGeometry.Topology.addCircleOneDiffeomorphSphereOne.symm

def sphereTwoTimesCircleMetric : SmoothRiemannianMetric ((𝓡 2).prod (𝓡 1))
    DifferentialGeometry.Topology.SphereTwoTimesCircle :=
  DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross periodicCylinderMetric sphereTwoTimesCircleToPeriodic

theorem sphereTwoTimesCircle_complete_model_atlas :
    CompleteModelAtlas sphereTwoTimesCircleMetric sphericalProductModelMetric :=
  periodicCylinder_model_atlas.pullback sphereTwoTimesCircleToPeriodic

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem sphereTwoTimesCircle_factor_geometry
    (f : M ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ DifferentialGeometry.Topology.SphereTwoTimesCircle) :
    ∃ g : SmoothRiemannianMetric (𝓡 3) M,
      CompleteModelAtlas g sphericalProductModelMetric :=
  ⟨DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross sphereTwoTimesCircleMetric f,
    sphereTwoTimesCircle_complete_model_atlas.pullback f⟩
end

inductive ElementaryModel where
  | spherical | euclidean | sphericalProduct
  deriving DecidableEq

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

def ElementaryGeometry (g : SmoothRiemannianMetric (𝓡 3) M) : ElementaryModel → Prop
  | .spherical => CompleteModelAtlas g sphericalModelMetric
  | .euclidean => CompleteModelAtlas g euclideanModelMetric
  | .sphericalProduct => CompleteModelAtlas g sphericalProductModelMetric

theorem oriented_spherical_factor_geometry
    (M : ClosedOrientedManifold.{u} 3) (G : SphericalSpaceFormGroup)
    (f : ClosedOrientedManifold.OrientedDiffeomorph M G.manifold.toClosedOrientedManifold) :
    ElementaryGeometry (orientedSphericalMetric M G f) .spherical :=
  (sphericalMetric_complete_model_atlas
    (sphericalSpaceFormQuotientModelOfSphericalSpaceFormGroup G)).pullback f.1

theorem standard_factor_complete_geometry
    (M : ConnectedClosedOrientedManifold.{u} 3) (h : isStandardFactor M) :
    ∃ (tag : ElementaryModel) (g : SmoothRiemannianMetric (𝓡 3) M.Carrier),
      ElementaryGeometry g tag := by
  rcases h with ⟨G, ⟨f⟩⟩ | ⟨f,hf⟩
  · exact ⟨.spherical, orientedSphericalMetric M.toClosedOrientedManifold G f,
      oriented_spherical_factor_geometry M.toClosedOrientedManifold G f⟩
  · obtain ⟨g,hg⟩ := sphereTwoTimesCircle_factor_geometry f
    exact ⟨.sphericalProduct,g,hg⟩

theorem oriented_standard_presentation_geometry
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (P : PoincareStandardPresentation M.Carrier) :
    ∃ Q : OrientedPoincareStandardPresentation M.toClosedOrientedManifold,
      (Q.factors = P.factors ∨
        Q.factors = P.factors.map ConnectedClosedOrientedManifold.opposite) ∧
      ∀ i : Fin Q.factors.length,
        ∃ (tag : ElementaryModel)
          (g : SmoothRiemannianMetric (𝓡 3) (Q.factors.get i).Carrier),
          ElementaryGeometry g tag := by
  obtain ⟨Q,hQ⟩ := DifferentialGeometry.Topology.oriented_presentation_with_original_list M P
  refine ⟨Q,hQ,fun i => ?_⟩
  exact standard_factor_complete_geometry (Q.factors.get i)
    (Q.standard _ (List.get_mem _ _))

end
end DifferentialGeometry.Geometry
