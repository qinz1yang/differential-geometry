import DifferentialGeometry.Topology.FundamentalGroup.ShortMeridianClass
import DifferentialGeometry.Geometry.Exponential.Flat.ShortMeridianCover
import DifferentialGeometry.Geometry.Exponential.Flat.ShortMeridianLattice
import DifferentialGeometry.Topology.FundamentalGroup.TorusMapDegree
import DifferentialGeometry.Geometry.Exponential.Flat.TorusClosedGeodesic

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology Set Function DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ContinuousMap
namespace DifferentialGeometry.RicciFlow.LongTime

theorem cb_cast {X : Type*} [TopologicalSpace X] {p m z : X} (hz : z = p) (β₀ : Path p m)
    (g : FundamentalGroup X m) (y : FundamentalGroup X z)
    (hy : FundamentalGroup.mapOfEq (ContinuousMap.id X) hz.symm
      (fundamentalGroupChangeBasepoint β₀ g) = y) :
    fundamentalGroupChangeBasepoint (β₀.cast hz rfl) g = y := by
  subst hz
  rw [← hy]
  change fundamentalGroupChangeBasepoint β₀ g =
    FundamentalGroup.mapOfEq (ContinuousMap.id X) (rfl : (ContinuousMap.id X) z = z)
      (fundamentalGroupChangeBasepoint β₀ g)
  generalize fundamentalGroupChangeBasepoint β₀ g = c
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  induction c using Path.Homotopic.Quotient.ind with
  | mk p => rfl

theorem exists_closed_geodesic_of_class (g : SmoothRiemannianMetric torusModel Torus)
    (hflat : ∀ (x : Torus) (v w : TangentSpace torusModel x),
      DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt g x v w w v = 0)
    (γ : freeLoop Torus)
    (hprim : ∃ e : FundamentalGroup Torus (γ 0) ≃* Multiplicative ℤ × Multiplicative ℤ,
      e (loopDegreeClass γ 1) = (Multiplicative.ofAdd 1, 1)) :
    ∃ loop : freeLoop Torus,
      _root_.Topology.IsEmbedding loop ∧
      ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (loopLift loop) ∧
      DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic (I := torusModel) g
        (loopLift loop) ∧
      (∃ e : FundamentalGroup Torus (loop 0) ≃* Multiplicative ℤ × Multiplicative ℤ,
        e (loopDegreeClass loop 1) = (Multiplicative.ofAdd 1, 1)) ∧
      ∃ β : Path (loop 0) (γ 0),
        fundamentalGroupChangeBasepoint β (loopDegreeClass γ 1) = loopDegreeClass loop 1 := by
  exact DifferentialGeometry.Geometry.Riemannian.Exponential.exists_closed_geodesic_of_primitive_class
    g hflat γ hprim

end DifferentialGeometry.RicciFlow.LongTime
