module

public import DifferentialGeometry.Geometry.Thurston.HyperbolicPrime
public import DifferentialGeometry.Geometry.Exponential.CartanHadamard
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import DifferentialGeometry.Geometry.Comparison.Hadamard.GeodesicLoop
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

open DifferentialGeometry.Geometry.Comparison

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic Set Function Bundle DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Comparison
universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem horo_hadamard (Hm : FiniteVolumeHyperbolicModel.{u}) {a : ℝ} (ha : 0 < a)
    {c : ℝ → Hm.Carrier}
    (hgeo : Riemannian.Geodesic.IsGeodesicOn (I := 𝓡 3) Hm.metric c (Ioo (-a) a))
    (hcont : ContinuousOn c (Icc (-a) a))
    (P : C(unitInterval, Hm.Carrier)) (hP : ∀ s : unitInterval, P s = c (-a + 2 * a * s))
    (hnull : P.HomotopicRel (ContinuousMap.const unitInterval (c (-a))) {0, 1}) :
    ∀ τ ∈ Icc (-a) a, c τ = c 0 := by
  let g := Hm.metric
  have hsec : DifferentialGeometry.Geometry.HasConstantSectionalCurvature g (-(1 / 4 : ℝ)) := Hm.curvature
  have hR : ∀ (x : Hm.Carrier) (v Y : TangentSpace (𝓡 3) x),
      g.inner x (riemannOp (leviCivitaConnection (I := 𝓡 3) g) x v Y Y) v ≤ 0 := by
    intro x v Y
    have hriem :=
      DifferentialGeometry.Geometry.riemannOp_eq_smul_of_hasConstantSectionalCurvature hsec x v Y Y
    rw [hriem]
    simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
    have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x v Y
    rw [g.symm x Y v]
    nlinarith
  let : IsManifold (𝓡 3) 1 Hm.Carrier :=
    IsManifold.of_le (I := 𝓡 3) (M := Hm.Carrier) (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace Hm.Carrier := Manifold.metrizableSpace (𝓡 3) Hm.Carrier
  let : T3Space Hm.Carrier := inferInstance
  let : RiemannianBundle (fun x : Hm.Carrier => TangentSpace (𝓡 3) x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E3 (fun x : Hm.Carrier => TangentSpace (𝓡 3) x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace Hm.Carrier := EMetricSpace.ofRiemannianMetric (𝓡 3) Hm.Carrier
  let : CompleteSpace Hm.Carrier := Hm.complete.complete
  have hEg : IsMetricNorm (I := 𝓡 3) (M := Hm.Carrier) g := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓡 3) g z v
  exact DifferentialGeometry.Geometry.Comparison.geodesic_loop_const_of_nullhomotopic (I := 𝓡 3) g hEg hR ha hgeo hcont P hP hnull

end DifferentialGeometry.Geometry.Comparison
