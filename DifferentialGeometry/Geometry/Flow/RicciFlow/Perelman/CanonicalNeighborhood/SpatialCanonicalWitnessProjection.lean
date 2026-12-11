module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckLocalTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessTransport
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N] [SigmaCompactSpace N]
  {D : Analysis.TimeInterval.RealTimeInterval}
  {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps C C1 C2 alpha t : ℝ} {x : M} {U : Set M}

def OrderedNeckChain.toSpatial (c : OrderedNeckChain S D eps t U) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain (S.metric t) eps U where
  count := c.count
  count_pos := c.count_pos
  centers := c.centers
  necks i := (c.necks i).toSpatialNeck
  lo := c.lo
  hi := c.hi
  lo_lt_hi := c.lo_lt_hi
  inside := c.inside
  swept_eq := c.swept_eq
  transition_increasing := c.transition_increasing

def LocalNeck.toSpatial (n : LocalNeck S D eps x t U) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalNeck (S.metric t) eps x U where
  neck := n.strong.toSpatialNeck
  region_eq := n.region_eq
  boundary_eq := n.boundary_eq

def LocalCap.toSpatial (c : LocalCap S D eps x t U) : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap (S.metric t) eps x U where
  core := c.core
  core_inside := c.core_inside
  center_inside := c.center_inside
  coreModel := c.coreModel
  tube := c.tube
  tubeMap := c.tubeMap
  tube_domain := c.tube_domain
  tube_eq := c.tube_eq
  union_eq := c.union_eq
  overlap_eq := c.overlap_eq
  inner_boundary := c.inner_boundary
  outer_boundary := c.outer_boundary
  boundary_eq := c.boundary_eq
  boundaries_disjoint := c.boundaries_disjoint
  chain := c.chain.toSpatial
  coreBoundaryMap := c.coreBoundaryMap
  core_boundary_eq := c.core_boundary_eq

def RoundComponent.toSpatial (R : RoundComponent S eps x t U) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponent (S.metric t) eps x U where
  Z := R.Z
  topology := R.topology
  charted := R.charted
  smooth := R.smooth
  t2 := R.t2
  compact := R.compact
  connected := R.connected
  metric := R.metric
  p := R.p
  scalar_one := R.scalar_one
  constant_curvature := R.constant_curvature
  map := R.map
  source_eq := R.source_eq
  target_eq := R.target_eq
  center_eq := R.center_eq
  Q_pos := R.Q_pos
  comparison := R.comparison
  metric_bounds := R.metric_bounds

def CanonicalAlternative.toSpatial :
    CanonicalAlternative S D eps C x t U → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative (S.metric t) eps C x U
  | CanonicalAlternative.neck data => DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck data.toSpatial
  | CanonicalAlternative.cap data deep => DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap data.toSpatial deep
  | CanonicalAlternative.positive whole data sec => DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.positive whole data sec
  | CanonicalAlternative.round whole data => DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.round whole data.toSpatial

omit [T2Space M] [SigmaCompactSpace M] in
theorem CanonicalAlternative.requiresVolume_toSpatial (A : CanonicalAlternative S D eps C x t U) :
    A.toSpatial.requiresVolume ↔ A.requiresVolume := by
  cases A <;> rfl

def CanonicalWitness.toSpatial (W : CanonicalWitness S D eps C1 C2 x t) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.metric t) eps C1 C2 x where
  Q_pos := W.Q_pos
  eps_pos := W.eps_pos
  eps_lt_one := W.eps_lt_one
  domain := W.domain
  center_inside := W.center_inside
  radius := W.radius
  radius_lower := W.radius_lower
  radius_upper := W.radius_upper
  ball_inside := W.ball_inside
  inside_ball := W.inside_ball
  scalar_bounds := W.scalar_bounds
  rm_bound := W.rm_bound
  alternative := W.alternative.toSpatial
  volume h := W.volume (W.alternative.requiresVolume_toSpatial.mp h)
  gradient := W.gradient

theorem CanonicalWitness.capTubeHasNeckChart_toSpatial {W : CanonicalWitness S D eps C1 C2 x t}
    (h : W.capTubeHasNeckChart alpha) : W.toSpatial.capTubeHasNeckChart alpha := by
  intro cap depth heq
  change W.alternative.toSpatial = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap cap depth at heq
  cases halt : W.alternative with
  | neck data =>
    rw [halt] at heq
    cases heq
  | cap data deep =>
    rw [halt] at heq
    change DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap data.toSpatial deep = _ at heq
    cases heq
    obtain ⟨v, nk, hnk⟩ := h data deep halt
    exact ⟨v, nk.toSpatialNeck, hnk⟩
  | positive whole data sec =>
    rw [halt] at heq
    cases heq
  | round whole data =>
    rw [halt] at heq
    cases heq


section SpatialRestriction

open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph (image_riemannianBall_eq_of_isometric_on_compact_ball)

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.domain_subset_of_ball_subset {h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N} {x : N}
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness h eps C1 C2 x) {S : Set N} {R : ℝ} (hR : 2 * W.radius < R)
    (hsrc : riemannianClosedBallOf h x R ⊆ S) : W.domain.carrier ⊆ S := by
  have hr : 0 < W.radius :=
    (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)).trans_le W.radius_lower
  refine W.inside_ball.trans (fun y hy => hsrc ?_)
  exact le_of_lt (lt_trans hy ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hR))

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.metricDistance_le_image {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N} {x : N} (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness h eps C1 C2 x)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf h x R))
    (hsrc : riemannianClosedBallOf h x R ⊆ e.source) :
    ∀ y ∈ W.domain.carrier, DifferentialGeometry.Geometry.Neck.metricDistance h x y ≤ DifferentialGeometry.Geometry.Neck.metricDistance g (e x) (e y) := by
  have hr : 0 < W.radius :=
    (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)).trans_le W.radius_lower
  have hdom := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.domain_subset_of_ball_subset W hR hsrc
  have hB2 := image_riemannianBall_eq_of_isometric_on_compact_ball h g e x
    (by linarith : 0 < 2 * W.radius) hR hcpt hsrc (fun z hz v => hiso z (hsrc hz) v v)
  intro y hy
  apply DifferentialGeometry.Geometry.Metric.Comparison.metricDistance_le_of_isometryOn e hiso hcpt hsrc (hdom hy)
  have hy2 : e y ∈ riemannianBallOf g (e x) (2 * W.radius) := by
    rw [← hB2]
    exact ⟨y, W.inside_ball hy, rfl⟩
  exact lt_trans hy2 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hR)

end SpatialRestriction

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
