module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts
public import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge
public import DifferentialGeometry.Geometry.Exponential.Flat.TorusType

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff Topology

attribute [local instance]
  DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.ClosedSurface

local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]

omit [CompactSpace Z] [ConnectedSpace Z] in
theorem riemannOp_eq_zero_of_flat (h : SmoothRiemannianMetric (𝓡 2) Z)
    (hflat : ∀ x (v w z u : TangentSpace (𝓡 2) x), metricRm04StandardAt h x v w z u = 0)
    (x : Z) (X Y W : TangentSpace (𝓡 2) x) :
    riemannOp (leviCivitaConnection (I := 𝓡 2) h) x X Y W = 0 := by
  by_contra hne
  have hpos := h.pos x _ hne
  have hEq :
      metricRm04StandardAt (I := 𝓡 2) h x X Y W
          (((riemannOp (leviCivitaConnection (I := 𝓡 2) h) x) X) Y W) =
        h.inner x
          (((riemannOp (leviCivitaConnection (I := 𝓡 2) h) x) X) Y W)
          (((riemannOp (leviCivitaConnection (I := 𝓡 2) h) x) X) Y W) :=
    eq_inner_riem h x X Y W
      (((riemannOp (leviCivitaConnection (I := 𝓡 2) h) x) X) Y W)
  rw [← hEq, hflat] at hpos
  exact lt_irrefl 0 hpos

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem nonempty_diffeomorph_torus_of_flat (o : ManifoldOrientation (𝓡 2) Z 2)
    (h : SmoothRiemannianMetric (𝓡 2) Z)
    (hflat : ∀ x (v w z u : TangentSpace (𝓡 2) x), metricRm04StandardAt h x v w z u = 0) :
    Nonempty (Z ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) := by
  let : IsManifold (𝓡 2) 1 Z :=
    IsManifold.of_le (I := 𝓡 2) (M := Z) (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace Z := Manifold.metrizableSpace (𝓡 2) Z
  let : T3Space Z := inferInstance
  let : RiemannianBundle (fun x : Z => TangentSpace (𝓡 2) x) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E2 (fun x : Z => TangentSpace (𝓡 2) x) :=
    ⟨⟨h.inner, h.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace Z := EMetricSpace.ofRiemannianMetric (𝓡 2) Z
  let : CompleteSpace Z := (RiemannianMetricComplete.of_compact h).complete
  have hEg : IsMetricNorm (I := 𝓡 2) (M := Z) h := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓡 2) h z v
  exact nonempty_diffeomorph_addCircle_prod_of_flat (I := 𝓡 2) (by simp) o h hEg
    (riemannOp_eq_zero_of_flat h hflat)

end DifferentialGeometry.Geometry.ClosedSurface
