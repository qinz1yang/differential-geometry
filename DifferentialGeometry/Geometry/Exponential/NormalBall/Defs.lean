module

public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens

public section

set_option autoImplicit false

noncomputable section

universe u uE uH

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space (TangentBundle I M)]

structure NormalBallChart (p : M) where
  radius : Real
  radius_pos : 0 < radius
  hom : PartialDiffeomorph (modelWithCornersSelf Real E) I E M 1
  ball_subset : Metric.ball (0 : E) radius ⊆ hom.source
  map_zero : hom 0 = p
  smooth_to :
    ContMDiffOn (modelWithCornersSelf Real E) I ∞ hom
      (Metric.ball (0 : E) radius)
  smooth_inv :
    ContMDiffOn I (modelWithCornersSelf Real E) ∞ hom.symm
      (hom '' Metric.ball (0 : E) radius)

namespace NormalBallChart

@[expose] def ofHigher {p : M} {r : Real} (hr : 0 < r)
    (Φ : PartialDiffeomorph (modelWithCornersSelf Real E) I E M ∞)
    (hsub : Metric.ball (0 : E) r ⊆ Φ.source)
    (hzero : Φ 0 = p) :
    NormalBallChart (I := I) p where
  radius := r
  radius_pos := hr
  hom :=
    { toPartialEquiv := Φ.toPartialEquiv
      open_source := Φ.open_source
      open_target := Φ.open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le (by simp)
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le (by simp) }
  ball_subset := hsub
  map_zero := hzero
  smooth_to := Φ.contMDiffOn_toFun.mono hsub
  smooth_inv := Φ.symm.contMDiffOn_toFun.mono fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hy
    exact Φ.map_source (hsub hz)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space (TangentBundle I M)] in
@[simp] theorem of_higher_radius {p : M} {r : Real} (hr : 0 < r)
    (Φ : PartialDiffeomorph (modelWithCornersSelf Real E) I E M ∞)
    (hsub : Metric.ball (0 : E) r ⊆ Φ.source)
    (hzero : Φ 0 = p) :
    (ofHigher (I := I) hr Φ hsub hzero).radius = r :=
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space (TangentBundle I M)] in
@[simp] theorem of_higher_apply {p : M} {r : Real} (hr : 0 < r)
    (Φ : PartialDiffeomorph (modelWithCornersSelf Real E) I E M ∞)
    (hsub : Metric.ball (0 : E) r ⊆ Φ.source)
    (hzero : Φ 0 = p) (z : E) :
    (ofHigher (I := I) hr Φ hsub hzero).hom z = Φ z :=
  rfl

@[expose] noncomputable def restrictBall {p : M}
    (c : NormalBallChart (I := I) p) :
    PartialDiffeomorph (modelWithCornersSelf Real E) I E M ∞ := by
  let Φ := c.hom
  let U : Opens E := ⟨Metric.ball (0 : E) c.radius, Metric.isOpen_ball⟩
  have hU : (U : Set E) ⊆ Φ.source := c.ball_subset
  exact
    { toPartialEquiv :=
        { toFun := Φ
          invFun := Φ.symm
          source := U
          target := (Φ : E → M) '' (U : Set E)
          map_source' := fun z hz => ⟨z, hz, rfl⟩
          map_target' := by
            rintro y ⟨z, hz, rfl⟩
            have hleft : Φ.symm (Φ z) = z := Φ.left_inv' (hU hz)
            rw [hleft]
            exact hz
          left_inv' := fun z hz => Φ.left_inv' (hU hz)
          right_inv' := by
            rintro y ⟨z, hz, rfl⟩
            have hleft : Φ.symm (Φ z) = z := Φ.left_inv' (hU hz)
            rw [hleft] }
      open_source := U.2
      open_target := image_opens_isOpen Φ hU
      contMDiffOn_toFun := by
        change ContMDiffOn (modelWithCornersSelf Real E) I ∞ Φ
          (Metric.ball (0 : E) c.radius)
        exact c.smooth_to
      contMDiffOn_invFun := by
        change ContMDiffOn I (modelWithCornersSelf Real E) ∞ Φ.symm
          (Φ '' Metric.ball (0 : E) c.radius)
        exact c.smooth_inv }

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space (TangentBundle I M)] in
@[simp] theorem restrict_ball_source {p : M}
    (c : NormalBallChart (I := I) p) :
    (c.restrictBall : PartialDiffeomorph
      (modelWithCornersSelf Real E) I E M ∞).source =
        Metric.ball (0 : E) c.radius :=
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space (TangentBundle I M)] in
@[simp] theorem restrict_ball_apply {p : M}
    (c : NormalBallChart (I := I) p) (z : E) :
    c.restrictBall z = c.hom z :=
  rfl

@[expose] def inv {p : M} (c : NormalBallChart (I := I) p) : M → E :=
  c.hom.symm

@[expose] def transition {p q : M}
    (c : NormalBallChart (I := I) p)
    (d : NormalBallChart (I := I) q) : E → E :=
  fun z => d.inv (c.hom z)

@[expose] def OverlapOn {p q : M}
    (c : NormalBallChart (I := I) p)
    (d : NormalBallChart (I := I) q) (U : Set E) : Prop :=
  ∀ z ∈ U, z ∈ Metric.ball (0 : E) c.radius ∧
    c.hom z ∈ d.hom '' Metric.ball (0 : E) d.radius

@[expose] noncomputable def tangent {p : M}
    (c : NormalBallChart (I := I) p) (z : E × E) :
    TangentBundle I M :=
  ⟨c.hom z.1,
    mfderiv (modelWithCornersSelf Real E) I
      (fun u : E => c.hom u) z.1 z.2⟩

@[expose] def pair {p : M}
    (c : NormalBallChart (I := I) p) (z : E × E) : M × M :=
  (c.hom z.1, c.hom z.2)

@[expose] def metric (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) :
    E → E →L[Real] E →L[Real] Real :=
  fun z =>
    let D : E →L[Real] TangentSpace I (c.hom z) :=
      mfderiv (modelWithCornersSelf Real E) I c.hom z
    (ContinuousLinearMap.precomp Real D).comp
      ((g.inner (c.hom z)).comp D)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space (TangentBundle I M)] in
theorem metric_apply (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) (z v w : E) :
    c.metric g z v w =
      g.inner (c.hom z)
        (mfderiv (modelWithCornersSelf Real E) I c.hom z v)
        (mfderiv (modelWithCornersSelf Real E) I c.hom z w) := by
  simp only [metric, ContinuousLinearMap.comp_apply,
    ]
  rfl

@[expose] def MetricEquivOn (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) (U : Set E) : Prop :=
  ∀ z ∈ U, ∀ v : E,
    (1 / 2 : Real) * ‖v‖ ^ 2 ≤ c.metric g z v v ∧
      c.metric g z v v ≤ 2 * ‖v‖ ^ 2

@[expose] def MetricDerivBound (g : SmoothRiemannianMetric I M) {p₀ : M}
    (c : NormalBallChart (I := I) p₀) (U : Set E)
    (p : Nat) (C : Real) : Prop :=
  ∀ z ∈ U, ‖iteratedFDeriv Real p (c.metric g) z‖ ≤ C

structure MetricBounds (g : SmoothRiemannianMetric I M) {p : M}
    (c : NormalBallChart (I := I) p) where
  C : Nat → Real
  C_nonneg : ∀ q, 0 ≤ C q
  radius : Real
  radius_pos : 0 < radius
  equiv : c.MetricEquivOn g (Metric.ball (0 : E) radius)
  deriv :
    ∀ q, c.MetricDerivBound g (Metric.ball (0 : E) radius) q (C q)

end NormalBallChart
end NormalCoordinates
end Riemannian
end Geometry
end DifferentialGeometry
