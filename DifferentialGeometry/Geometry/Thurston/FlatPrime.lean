module

public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
public import DifferentialGeometry.Topology.ThreeManifold.PrimeCovering
public import DifferentialGeometry.Geometry.Exponential.RadialFlat
public import DifferentialGeometry.Topology.Covering.RegionDescent
public import DifferentialGeometry.Topology.Covering.SphereLifts
public import DifferentialGeometry.Topology.FiberBundle.Separation
public import DifferentialGeometry.Topology.LoopSpace.FamilySphere
public import DifferentialGeometry.Topology.SphereSeparation.Innermost
public import DifferentialGeometry.Topology.SphereSeparation.SmoothSchoenfliesBallFilling
public import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Irreducible
public import DifferentialGeometry.Topology.ThreeManifold.SmoothSchoenflies
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Convex.Contractible
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.Normed.Module.Convex
import all Mathlib.Analysis.Normed.Module.RCLike.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem sphereBoundsBall_euclidean (e : sphere (0 : E3) 1 → E3)
    (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) : SphereBoundsBall e := by
  obtain ⟨Φ, hΦ⟩ := ThreeManifold.smooth_schoenflies_three e he
  exact ⟨Φ.toPartialDiffeomorph, subset_univ _, hΦ⟩

theorem isIrreducible_of_isCoveringMap_of_diffeomorph (P : ConnectedClosedOrientedManifold.{u} 3)
    {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]
    (ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) {p : N → P.Carrier} (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) (hlocal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) :
    ThreeManifold.IsIrreducible P := by
  refine isIrreducible_of_isCoveringMap P (p := p ∘ ψ.symm)
    (hp.comp_homeomorph ψ.symm.toHomeomorph) (hsurj.comp ψ.symm.surjective) ?_
  intro z
  exact (ψ.symm.isLocalDiffeomorph z).comp (𝓡 3) P.Carrier (hlocal (ψ.symm z))

open _root_.Bundle DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_isCoveringMap_of_euclidean (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .euclidean) :
    ∃ p : E3 → P.Carrier, IsCoveringMap p ∧ Function.Surjective p ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p := by
  have hA : DifferentialGeometry.Geometry.HasThurstonAtlas g.metric .euclidean := hg ▸ g.atlas
  have hsec := DifferentialGeometry.Geometry.hasConstantSectionalCurvature_of_hasThurstonAtlas_euclidean hA
  have hR : ∀ (x : P.Carrier) (X Y Z : TangentSpace (𝓡 3) x),
      riemannOp (leviCivitaConnection (I := 𝓡 3) g.metric)
        (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := 𝓡 3) g.metric)
        x X Y Z = 0 := by
    intro x X Y Z
    rw [DifferentialGeometry.Geometry.riemannOp_eq_smul_of_hasConstantSectionalCurvature hsec x X Y Z, zero_smul]
  let : IsManifold (𝓡 3) 1 P.Carrier :=
    IsManifold.of_le (I := 𝓡 3) (M := P.Carrier) (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace P.Carrier := Manifold.metrizableSpace (𝓡 3) P.Carrier
  let : T3Space P.Carrier := inferInstance
  let : RiemannianBundle (fun x : P.Carrier => TangentSpace (𝓡 3) x) :=
    ⟨g.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E3 (fun x : P.Carrier => TangentSpace (𝓡 3) x) :=
    ⟨⟨g.metric.inner, g.metric.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace P.Carrier := EMetricSpace.ofRiemannianMetric (𝓡 3) P.Carrier
  let : CompleteSpace P.Carrier := g.complete.complete
  have hEg : IsMetricNorm (I := 𝓡 3) (M := P.Carrier) g.metric := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓡 3) g.metric z v
  obtain ⟨x₀⟩ := (inferInstance : Nonempty P.Carrier)
  refine ⟨fun z => expMapIntrinsic (I := 𝓡 3) g.metric hEg x₀ z,
    expMapIntrinsic_isCoveringMap_of_riemannOp_eq_zero g.metric hEg hR x₀, ?_,
    expMapIntrinsic_isLocalDiffeomorph_of_riemannOp_eq_zero g.metric hEg hR x₀⟩
  intro q
  obtain ⟨v, hv, -⟩ := hopf_rinow_expMapIntrinsic_surjective_minimizing g.metric hEg x₀ q
  exact ⟨v, hv⟩

theorem isIrreducible_of_euclidean (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .euclidean) :
    ThreeManifold.IsIrreducible P := by
  obtain ⟨p, hp, hsurj, hlocal⟩ := exists_isCoveringMap_of_euclidean P g hg
  exact isIrreducible_of_isCoveringMap P hp hsurj hlocal

end DifferentialGeometry.Topology.ThreeManifold
