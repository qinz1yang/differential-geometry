module

public import DifferentialGeometry.Geometry.Comparison.MetricDistanceTransfer
public import DifferentialGeometry.Geometry.Metric.Convergence.MetricBallSandwich
public import DifferentialGeometry.Geometry.Neck.CompactDomainTransport
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.BoundedGeometry

public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u v

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ThreeSpace M] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space M] [T2Space N]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem _root_.DifferentialGeometry.Geometry.Neck.CompactDomain.map_strict_ball_sandwich
    (U : Geometry.Neck.CompactDomain N) (h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (p : N) (hU : U.carrier ⊆ F.source) {a b A L : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hL : 0 < L)
    (hinner : riemannianClosedBallOf h p a ⊆ U.carrier)
    (houter : U.carrier ⊆ riemannianBallOf h p b)
    (hsource : riemannianBallOf h p b ⊆ F.source)
    (hlower : ∀ y ∈ riemannianClosedBallOf h p a, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      h.inner y v v ≤ A ^ 2 *
        g.inner (F y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y v))
    (hupper : ∀ y ∈ riemannianBallOf h p b, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      g.inner (F y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y v) ≤
        L ^ 2 * h.inner y v v)
    (hreserve : L * b < 2 * (a / A)) :
    ∃ margin : ℝ, 0 < margin ∧ L * b < (2 - margin) * (a / A) ∧
      riemannianBallOf g (F p) (a / A) ⊆ (U.map F hU).carrier ∧
      (U.map F hU).carrier ⊆ riemannianBallOf g (F p) (L * b) := by
  have hc : IsCompact (riemannianClosedBallOf h p a) :=
    U.compact.of_isClosed_subset
      (isClosed_le (continuous_riemannianEDist h p) continuous_const) hinner
  have hcapture : riemannianBallOf g (F p) (a / A) ⊆ (U.map F hU).carrier :=
    (Comparison.PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower h g F p ha hA hc
      (hinner.trans hU) hlower).trans (image_mono hinner)
  have hmap : (U.map F hU).carrier ⊆ riemannianBallOf g (F p) (L * b) :=
    (image_mono houter).trans (DifferentialGeometry.Geometry.Metric.image_ball_subset_ball_of_metric_upper h g F p hL hsource hupper)
  have hr : 0 < a / A := div_pos ha hA
  let margin := (2 * (a / A) - L * b) / (2 * (a / A))
  have hm : 0 < margin := div_pos (sub_pos.mpr hreserve) (by positivity)
  have hmul : margin * (a / A) = (2 * (a / A) - L * b) / 2 := by
    dsimp only [margin]
    field_simp [hr.ne']
  exact ⟨margin, hm, by nlinarith, hcapture, hmap⟩

theorem MetricComparisonOn.map_strict_ball_sandwich
    {h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞} {V : Set N} {times : Set ℝ}
    {order : ℕ} {eps s : ℝ} (cmp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn h g F V times order eps)
    (hs : s ∈ times) (U : Geometry.Neck.CompactDomain N) (p : N) {a b A L : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hL : 0 < L)
    (hinner : riemannianClosedBallOf (h s) p a ⊆ U.carrier)
    (houter : U.carrier ⊆ riemannianBallOf (h s) p b)
    (hsource : riemannianBallOf (h s) p b ⊆ F.source)
    (hcompare : riemannianBallOf (h s) p b ⊆ V)
    (hreserve : L * b < 2 * (a / A))
    (hAcomp : 1 ≤ (1 - eps) * A ^ 2) (hLcomp : 1 + eps ≤ L ^ 2) :
    ∃ margin : ℝ, 0 < margin ∧ L * b < (2 - margin) * (a / A) ∧
      riemannianBallOf (g s) (F p) (a / A) ⊆ F '' U.carrier ∧
      F '' U.carrier ⊆ riemannianBallOf (g s) (F p) (L * b) := by
  have hlow : ∀ y ∈ riemannianClosedBallOf (h s) p a, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      (h s).inner y v v ≤ A ^ 2 *
        (g s).inner (F y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y v) := by
    intro y hy v
    have hmem := hcompare (houter (hinner hy))
    have he := (cmp.equivalence s hs y hmem v).1
    rw [cmp.pullback_eq s y hmem (fun _ => v)] at he
    calc
      _ = 1 * (h s).inner y v v := by ring
      _ ≤ ((1 - eps) * A ^ 2) * (h s).inner y v v :=
        mul_le_mul_of_nonneg_right hAcomp (Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (h s) y v)
      _ = A ^ 2 * ((1 - eps) * (h s).inner y v v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg A)
  have hupp : ∀ y ∈ riemannianBallOf (h s) p b, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      (g s).inner (F y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y v) ≤
        L ^ 2 * (h s).inner y v v := by
    intro y hy v
    have he := (cmp.equivalence s hs y (hcompare hy) v).2
    rw [cmp.pullback_eq s y (hcompare hy) (fun _ => v)] at he
    exact he.trans (mul_le_mul_of_nonneg_right hLcomp (Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (h s) y v))
  exact DifferentialGeometry.Geometry.Neck.CompactDomain.map_strict_ball_sandwich U (h s) (g s) F p (houter.trans hsource)
    ha hA hL hinner houter hsource hlow hupp hreserve

end DifferentialGeometry.Geometry.Neck

end
