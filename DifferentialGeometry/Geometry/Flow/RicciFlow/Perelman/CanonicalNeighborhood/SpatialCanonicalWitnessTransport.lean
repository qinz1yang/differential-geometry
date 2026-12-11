module

public import DifferentialGeometry.Analysis.Calculus.SqrtBounds
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalLowerBounds
public import DifferentialGeometry.Geometry.Curvature.LocalIsometry
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalNorm
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Metric.BallVolumeTransfer
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
public import DifferentialGeometry.Geometry.Metric.LocalIsometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapTransport
public import DifferentialGeometry.Geometry.Metric.Distance.Scaling
public import DifferentialGeometry.Geometry.Operator.Gradient.RegularSublevel
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.SourceTarget
public import DifferentialGeometry.Topology.Diffeomorph.Partial
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RoundModelCoveringBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.Defs
public import DifferentialGeometry.Geometry.Measure.LocalIsometry
public import DifferentialGeometry.Geometry.Neck.SpatialTransport
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.LocalIsometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph (image_riemannianBall_eq_of_isometric_on_compact_ball
  image_riemannianClosedBall_eq_of_isometric_on_compact_ball)
open DifferentialGeometry.Geometry.Measure
  (riemannianVolumeMeasure_image_eq_of_injective_local_isometry)
open DifferentialGeometry.Geometry.Measure.LocalIsometry

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps C C1 C2 alpha : ℝ} {x : M} {U : Set M}

section Scaling

variable (c : ℝ) (hc : 0 < c)

omit [T2Space M] [SigmaCompactSpace M] in
def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain.scaleMetric (ch : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain g eps U) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain (DifferentialGeometry.scaleMetric c hc g) eps U where
  count := ch.count
  count_pos := ch.count_pos
  centers := ch.centers
  necks i := (ch.necks i).scaleMetric c hc
  lo := ch.lo
  hi := ch.hi
  lo_lt_hi := ch.lo_lt_hi
  inside := ch.inside
  swept_eq := ch.swept_eq
  transition_increasing := ch.transition_increasing

omit [T2Space M] [SigmaCompactSpace M] in
def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalNeck.scaleMetric (n : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalNeck g eps x U) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalNeck (DifferentialGeometry.scaleMetric c hc g) eps x U where
  neck := n.neck.scaleMetric c hc
  region_eq := n.region_eq
  boundary_eq := n.boundary_eq

omit [T2Space M] [SigmaCompactSpace M] in
def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.scaleMetric (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap g eps x U) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap (DifferentialGeometry.scaleMetric c hc g) eps x U where
  core := L.core
  core_inside := L.core_inside
  center_inside := L.center_inside
  coreModel := L.coreModel
  tube := L.tube
  tubeMap := L.tubeMap
  tube_domain := L.tube_domain
  tube_eq := L.tube_eq
  union_eq := L.union_eq
  overlap_eq := L.overlap_eq
  inner_boundary := L.inner_boundary
  outer_boundary := L.outer_boundary
  boundary_eq := L.boundary_eq
  boundaries_disjoint := L.boundaries_disjoint
  chain := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain.scaleMetric c hc L.chain
  coreBoundaryMap := L.coreBoundaryMap
  core_boundary_eq := L.core_boundary_eq

omit [T2Space M] [SigmaCompactSpace M] in
def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponent.scaleMetric (R : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponent g eps x U) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponent (DifferentialGeometry.scaleMetric c hc g) eps x U := by
  refine {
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
    Q_pos := metricScalarAt_scaleMetric_pos c hc R.Q_pos
    comparison := ?_
    metric_bounds := ?_ }
  · rw [scaleMetric_normalized_eq c hc R.Q_pos]
    exact R.comparison
  · intro z v
    have h := R.metric_bounds z v
    rw [scaleMetric_inner, metricScalarAt_scaleMetric]
    have he : ∀ a : ℝ, c⁻¹ * metricScalarAt g x * (c * a) = metricScalarAt g x * a := by
      intro a
      field_simp
    rw [he]
    exact h

omit [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.deep_scaleMetric {T : Set M}
    (deep : ∀ y ∈ T, 10000 / Real.sqrt (metricScalarAt g x) ≤ metricDistance g x y) :
    ∀ y ∈ T, 10000 / Real.sqrt (metricScalarAt (DifferentialGeometry.scaleMetric c hc g) x) ≤
      metricDistance (DifferentialGeometry.scaleMetric c hc g) x y := by
  intro y hy
  rw [metricScalarAt_scaleMetric, DifferentialGeometry.Analysis.div_sqrt_inv_mul_eq hc, DifferentialGeometry.Geometry.Neck.metricDistance,
    Geometry.riemannianEDistOf_toReal_scaleMetric]
  exact mul_le_mul_of_nonneg_left (deep y hy) (Real.sqrt_nonneg c)

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.scaleMetric :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative g eps C x U →
      DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative (DifferentialGeometry.scaleMetric c hc g) eps C x U
  | .neck data => .neck (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalNeck.scaleMetric c hc data)
  | .cap data deep => .cap (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.scaleMetric c hc data) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.deep_scaleMetric c hc deep)
  | DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.positive whole data sec => DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.positive whole data (by
      have : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 M := IsManifold.of_le (n := ∞) (by decide)
      refine (DifferentialGeometry.Geometry.Curvature.DimensionThree.secLower_scaleMetric_iff (a := c) hc g U).mpr ?_
      rw [metricScalarAt_scaleMetric]
      convert sec using 1
      field_simp)
  | .round whole data => .round whole (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponent.scaleMetric c hc data)

omit [SigmaCompactSpace M] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.scaleMetric_requiresVolume
    (A : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative g eps C x U) :
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.scaleMetric c hc A).requiresVolume = A.requiresVolume := by
  cases A <;> rfl

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.scaleMetric (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (DifferentialGeometry.scaleMetric c hc g) eps C1 C2 x := by
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  refine {
    Q_pos := metricScalarAt_scaleMetric_pos c hc W.Q_pos
    eps_pos := W.eps_pos
    eps_lt_one := W.eps_lt_one
    domain := W.domain
    center_inside := W.center_inside
    radius := Real.sqrt c * W.radius
    radius_lower := ?_
    radius_upper := ?_
    ball_inside := ?_
    inside_ball := ?_
    scalar_bounds := ?_
    rm_bound := ?_
    alternative := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.scaleMetric c hc W.alternative
    volume := ?_
    gradient := ?_ }
  · rw [metricScalarAt_scaleMetric, ← one_div, DifferentialGeometry.Analysis.div_sqrt_inv_mul_eq hc, one_div]
    exact mul_le_mul_of_nonneg_left W.radius_lower hsc
  · rw [metricScalarAt_scaleMetric, DifferentialGeometry.Analysis.div_sqrt_inv_mul_eq hc]
    exact mul_le_mul_of_nonneg_left W.radius_upper hsc
  · rw [riemannianBallOf_scaleMetric]
    exact W.ball_inside
  · rw [show 2 * (Real.sqrt c * W.radius) = Real.sqrt c * (2 * W.radius) by ring,
      riemannianBallOf_scaleMetric]
    exact W.inside_ball
  · intro y hy
    rw [metricScalarAt_scaleMetric, metricScalarAt_scaleMetric]
    have h := W.scalar_bounds y hy
    constructor
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h.1 hci
    · rw [mul_left_comm C2]
      exact mul_le_mul_of_nonneg_left h.2 hci
  · intro y hy
    have h := W.rm_bound y hy
    rw [metricRm_scale, TensorInner.Tensor0S.normSq0S_scale, Real.sqrt_mul (pow_nonneg hci 4), TensorInner.Tensor0S.sqrt_normSq0S_smul,
      abs_of_pos hc, metricScalarAt_scaleMetric]
    have h4 : Real.sqrt ((c⁻¹) ^ 4) = c⁻¹ * c⁻¹ := by
      rw [show (c⁻¹) ^ 4 = (c⁻¹ * c⁻¹) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hci hci)]
    rw [h4]
    calc c⁻¹ * c⁻¹ * (c * Real.sqrt (normSq0S g y 4 (metricRm04 g y)))
        = c⁻¹ * Real.sqrt (normSq0S g y 4 (metricRm04 g y)) := by field_simp
      _ ≤ c⁻¹ * (C2 * metricScalarAt g x) := mul_le_mul_of_nonneg_left h hci
      _ = C2 * (c⁻¹ * metricScalarAt g x) := by ring
  · intro hv
    have hv' : W.alternative.requiresVolume := by
      simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.scaleMetric_requiresVolume] using hv
    have h := W.volume hv'
    rw [volume_scale_apply, metricScalarAt_scaleMetric, DifferentialGeometry.Geometry.Metric.scaled_volume_factor hc _ _ W.Q_pos,
      ENNReal.ofReal_mul (pow_nonneg hsc 3), ENNReal.ofReal_pow hsc]
    have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    rw [hdim]
    gcongr
  · intro v
    have hd : MDifferentiableAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) x :=
      (metricScalar_smooth g).mdifferentiableAt (by simp)
    have hfun : metricScalarAt (DifferentialGeometry.scaleMetric c hc g) =
        c⁻¹ • metricScalarAt g := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]
      exact metricScalarAt_scaleMetric c hc g y
    have hgrad := W.gradient v
    rw [hfun, const_smul_mfderiv hd]
    change |c⁻¹ * (show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) x v)| ≤
      C2 * (c⁻¹ • metricScalarAt g) x * Real.sqrt ((c⁻¹ • metricScalarAt g) x) *
        Real.sqrt ((DifferentialGeometry.scaleMetric c hc g).inner x v v)
    simp only [Pi.smul_apply, smul_eq_mul, scaleMetric_inner]
    refine (le_of_eq (abs_mul _ _)).trans ?_
    rw [abs_of_pos (inv_pos.mpr hc), Real.sqrt_mul hci, Real.sqrt_mul hc.le, Real.sqrt_inv]
    refine (mul_le_mul_of_nonneg_left hgrad hci).trans (le_of_eq ?_)
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    field_simp

@[simp] theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.scaleMetric_domain
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x) :
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.scaleMetric c hc W).domain = W.domain := rfl

@[simp] theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.scaleMetric_radius
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x) :
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.scaleMetric c hc W).radius = Real.sqrt c * W.radius := rfl

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart.scaleMetric
    {W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x} (h : W.capTubeHasNeckChart alpha) :
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.scaleMetric c hc W).capTubeHasNeckChart alpha := by
  intro cap depth heq
  change DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.scaleMetric c hc W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap cap depth at heq
  cases halt : W.alternative with
  | neck data =>
    rw [halt] at heq
    cases heq
  | cap data deep =>
    rw [halt] at heq
    change DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.scaleMetric c hc data) _ = _ at heq
    cases heq
    obtain ⟨v, nk, hnk⟩ := h data deep halt
    exact ⟨v, nk.scaleMetric c hc, hnk⟩
  | positive whole data sec =>
    rw [halt] at heq
    cases heq
  | round whole data =>
    rw [halt] at heq
    cases heq

end Scaling

section Transport

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N] {h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}

omit [T2Space M] [SigmaCompactSpace M] in
def _root_.DifferentialGeometry.Geometry.Neck.MetricComparisonOn.mapIsometry {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [CompleteSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z]
    [IsManifold J ∞ Z] [T2Space Z]
    {k : ℝ → SmoothRiemannianMetric J Z} {g₁ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}
    {g₂ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {F : Z → N} {V : Set Z} {times : Set ℝ}
    {order : ℕ} {eps : ℝ} (C : MetricComparisonOn k g₁ F V times order eps)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ s, ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      (g₂ s).inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = (g₁ s).inner z v w)
    (hF : ∀ y ∈ V, MDifferentiableAt J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y) (hV : ∀ y ∈ V, F y ∈ e.source) :
    MetricComparisonOn k g₂ (fun y => e (F y)) V times order eps where
  pullback := C.pullback
  pullback_eq s y hy v := by
    have hc : mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun y => e (F y)) y =
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e (F y)).comp (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y) :=
      mfderiv_comp y (e.mdifferentiableAt (by decide) (hV y hy)) (hF y hy)
    rw [C.pullback_eq s y hy v, hc, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hiso s (F y) (hV y hy)]
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ := C.jet_succ
  equivalence := C.equivalence
  close := C.close

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.scaleMetric_isometryOn (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    {p : N} (hp : p ∈ e.source) (hQ : 0 < metricScalarAt h p)
    (hQ' : 0 < metricScalarAt g (e p)) :
    ∀ (_ : ℝ), ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      (DifferentialGeometry.scaleMetric (metricScalarAt g (e p)) hQ' g).inner (e z)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) =
        (DifferentialGeometry.scaleMetric (metricScalarAt h p) hQ h).inner z v w := by
  intro _ z hz v w
  rw [scaleMetric_inner, scaleMetric_inner, metricScalarAt_eq_of_isometryOn e hiso hp,
    hiso z hz v w]

omit [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N] in
omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
def _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.pushforward {p : N} (nk : SpatialNeck h eps p) (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    (hwin : ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, nk.map z ∈ e.source) :
    SpatialNeck g eps (e p) := by
  have hp : p ∈ e.source := by
    have h0 := hwin _ (center_mem_neckWindow nk.eps_pos nk.center)
    rwa [nk.center_eq] at h0
  have hQ : 0 < metricScalarAt g (e p) := by
    rw [metricScalarAt_eq_of_isometryOn e hiso hp]
    exact nk.Q_pos
  have hscale : ∀ (_ : ℝ), ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      (DifferentialGeometry.scaleMetric (metricScalarAt g (e p)) hQ g).inner (e z)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) =
        (DifferentialGeometry.scaleMetric (metricScalarAt h p) nk.Q_pos h).inner z v w := by
    intro _ z hz v w
    rw [scaleMetric_inner, scaleMetric_inner,
      metricScalarAt_eq_of_isometryOn e hiso hp, hiso z hz v w]
  exact {
    eps_pos := nk.eps_pos
    eps_small := nk.eps_small
    Q_pos := hQ
    cylinder := nk.cylinder
    map := nk.map.trans e
    center := nk.center
    center_eq := by rw [PartialDiffeomorph.trans_apply, nk.center_eq]
    domain := fun z hz => ⟨nk.domain hz, hwin z hz⟩
    comparison := (DifferentialGeometry.Geometry.Neck.MetricComparisonOn.mapIsometry nk.comparison) e
      hscale
      (fun y hy => nk.map.mdifferentiableAt (by decide) (nk.domain hy)) hwin }

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.pushforward_map {p : N} (nk : SpatialNeck h eps p)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    (hwin : ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, nk.map z ∈ e.source) :
    ((DifferentialGeometry.Geometry.Neck.SpatialNeck.pushforward nk) e hiso hwin).map = nk.map.trans e := rfl

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.axial_fderiv_trans_eq (m₀ m₁ : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder N ∞)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) {z : Cylinder} (hz : z ∈ m₀.source)
    (hzs : m₀ z ∈ e.source) :
    fderiv ℝ (fun a : ℝ => ((m₁.trans e).symm ((m₀.trans e) (z.1, a))).2) z.2 1 =
      fderiv ℝ (fun a : ℝ => (m₁.symm (m₀ (z.1, a))).2) z.2 1 := by
  have hev : (fun a : ℝ => ((m₁.trans e).symm ((m₀.trans e) (z.1, a))).2) =ᶠ[nhds z.2]
      fun a : ℝ => (m₁.symm (m₀ (z.1, a))).2 := by
    have hmem : {a : ℝ | (z.1, a) ∈ m₀.source ∧ m₀ (z.1, a) ∈ e.source} ∈ nhds z.2 := by
      have hc : ContinuousAt (fun a : ℝ => m₀ (z.1, a)) z.2 :=
        (m₀.contMDiffOn_toFun.continuousOn.continuousAt
          (m₀.open_source.mem_nhds hz)).comp
          (continuous_const.continuousAt.prodMk continuous_id.continuousAt)
      exact Filter.inter_mem
        ((m₀.open_source.preimage (continuous_const.prodMk continuous_id)).mem_nhds hz)
        (hc.preimage_mem_nhds (e.open_source.mem_nhds hzs))
    refine Filter.eventually_of_mem hmem ?_
    intro a ha
    simp only [PartialDiffeomorph.trans_apply, PartialDiffeomorph.trans_symm_apply _ _ ha.2]
  rw [hev.fderiv_eq]

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain.transport {g' : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps' : ℝ} {V : Set N}
    (ch : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain h eps V) (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hV : V ⊆ e.source) (necks : ∀ i, SpatialNeck g' eps' (e (ch.centers i)))
    (hmap : ∀ i, (necks i).map = (ch.necks i).map.trans e) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain g' eps' (e '' V) where
  count := ch.count
  count_pos := ch.count_pos
  centers i := e (ch.centers i)
  necks := necks
  lo := ch.lo
  hi := ch.hi
  lo_lt_hi := ch.lo_lt_hi
  inside := by
    intro i z hz
    have hVmem : (ch.necks i).map z ∈ V :=
      ch.swept_eq.ge (mem_iUnion.mpr ⟨i, z, hz, rfl⟩)
    rw [hmap i]
    exact ⟨ch.inside i hz, hV hVmem⟩
  swept_eq := by
    have h0 := congrArg (fun s => e '' s) ch.swept_eq
    simp only [image_iUnion] at h0
    rw [h0]
    simp only [hmap, PartialDiffeomorph.image_trans]
  transition_increasing := by
    intro i j hij z hz hmem
    rw [hmap i, PartialDiffeomorph.trans_source] at hz
    rw [hmap i, hmap j, PartialDiffeomorph.trans_target] at hmem
    rw [hmap i, hmap j, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.axial_fderiv_trans_eq _ _ e hz.1 hz.2]
    apply ch.transition_increasing i j hij z hz.1
    obtain ⟨w, ⟨hw1, hw2⟩, hwe⟩ := hmem
    have hw : w = (ch.necks i).map z :=
      _root_.PartialDiffeomorph.injOn_of_subset_source e (subset_refl e.source) hw1 hz.2 hwe
    rwa [hw] at hw2

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain.pushforward {V : Set N} (ch : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain h eps V)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    (hV : V ⊆ e.source)
    (hwin : ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (ch.necks i).map z ∈ e.source) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain g eps (e '' V) :=
  (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain.transport ch) e hV (fun i => (DifferentialGeometry.Geometry.Neck.SpatialNeck.pushforward (ch.necks i)) e hiso (hwin i)) fun _ => rfl

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalNeck.pushforward {x : N} {V : Set N} (n : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalNeck h eps x V)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    (hV : V ⊆ e.source) (hVc : IsCompact V)
    (hwin : ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalNeck g eps (e x) (e '' V) where
  neck := (DifferentialGeometry.Geometry.Neck.SpatialNeck.pushforward n.neck) e hiso hwin
  region_eq := by
    rw [DifferentialGeometry.Geometry.Neck.SpatialNeck.pushforward_map, PartialDiffeomorph.image_trans]
    exact congrArg (fun s => e '' s) n.region_eq
  boundary_eq := by
    have hc : IsCompact (e '' V) :=
      hVc.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hV)
    rw [← Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hVc.isClosed hV hc.isClosed,
      DifferentialGeometry.Geometry.Neck.SpatialNeck.pushforward_map, PartialDiffeomorph.image_trans]
    exact congrArg (fun s => e '' s) n.boundary_eq

omit [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.isCompact_tube {x : N} {V : Set N} (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap h eps x V) :
    IsCompact L.tube := by
  rw [← L.tube_eq]
  exact (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (L.tubeMap.contMDiffOn_toFun.continuousOn.mono L.tube_domain)

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.pushforward {eps' : ℝ} {x : N} {V : Set N} (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap h eps x V)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) (hV : V ⊆ e.source) (hVc : IsCompact V)
    (chain : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain g eps' (e '' L.tube)) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap g eps' (e x) (e '' V) := by
  have hcore : L.core.carrier ⊆ e.source :=
    (subset_union_left.trans L.union_eq.ge).trans hV
  have htube : L.tube ⊆ e.source := (subset_union_right.trans L.union_eq.ge).trans hV
  have hcoreC : IsClosed L.core.carrier := L.core.compact.isClosed
  have htubeC : IsClosed L.tube := (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.isCompact_tube L).isClosed
  have himg : ∀ {s : Set N}, s ⊆ e.source → IsCompact s → IsClosed (e '' s) := fun hs hsc =>
    (hsc.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hs)).isClosed
  have hecore := himg hcore L.core.compact
  have hetube := himg htube (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.isCompact_tube L)
  have heV := himg hV hVc
  refine {
    core := L.core.map e hcore
    core_inside := ?_
    center_inside := ?_
    coreModel := Classical.choice (DifferentialGeometry.Topology.ThreeManifold.CapCore.image_of_partialDiffeomorph L.coreModel e hcore)
    tube := e '' L.tube
    tubeMap := L.tubeMap.trans e
    tube_domain := ?_
    tube_eq := ?_
    union_eq := ?_
    overlap_eq := ?_
    inner_boundary := ?_
    outer_boundary := ?_
    boundary_eq := ?_
    boundaries_disjoint := ?_
    chain := chain
    coreBoundaryMap := fun z => e (L.coreBoundaryMap z)
    core_boundary_eq := ?_ }
  · change e '' L.core.carrier ⊆ interior (e '' V)
    exact (image_mono L.core_inside).trans
      (le_of_eq (e.toOpenPartialHomeomorph.image_interior_of_subset_source hV))
  · change e x ∈ interior (e '' L.core.carrier)
    rw [← show e '' interior L.core.carrier = interior (e '' L.core.carrier) from
      e.toOpenPartialHomeomorph.image_interior_of_subset_source hcore]
    exact ⟨x, L.center_inside, rfl⟩
  · intro z hz
    exact ⟨L.tube_domain hz, htube (L.tube_eq ▸ ⟨z, hz, rfl⟩)⟩
  · rw [PartialDiffeomorph.image_trans, L.tube_eq]
  · change e '' V = e '' L.core.carrier ∪ e '' L.tube
    rw [← image_union]
    exact congrArg _ L.union_eq
  · change e '' L.core.carrier ∩ e '' L.tube = frontier (e '' L.core.carrier)
    rw [← _root_.PartialDiffeomorph.image_inter_of_subset_source e hcore htube, L.overlap_eq,
      Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hcoreC hcore hecore]
  · change (L.tubeMap.trans e) '' (univ ×ˢ ({0} : Set ℝ)) = frontier (e '' L.core.carrier)
    rw [PartialDiffeomorph.image_trans, L.inner_boundary,
      Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hcoreC hcore hecore]
  · rw [PartialDiffeomorph.image_trans, L.outer_boundary,
      Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hVc.isClosed hV heV]
  · change frontier (e '' L.tube) = frontier (e '' L.core.carrier) ∪ frontier (e '' V)
    rw [← Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e htubeC htube hetube,
      L.boundary_eq, image_union,
      Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hcoreC hcore hecore,
      Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hVc.isClosed hV heV]
  · change Disjoint (frontier (e '' L.core.carrier)) (frontier (e '' V))
    rw [← Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hcoreC hcore hecore,
      ← Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hVc.isClosed hV heV]
    exact L.boundaries_disjoint.image
      (_root_.PartialDiffeomorph.injOn_of_subset_source e (subset_refl e.source))
      (hcoreC.frontier_subset.trans hcore) (hVc.isClosed.frontier_subset.trans hV)
  · intro z
    rw [PartialDiffeomorph.trans_apply, L.core_boundary_eq]

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.pushforward_tube {eps' : ℝ} {x : N} {V : Set N}
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap h eps x V) (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) (hV : V ⊆ e.source)
    (hVc : IsCompact V) (chain : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain g eps' (e '' L.tube)) :
    ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.pushforward L) e hV hVc chain).tube = e '' L.tube := rfl

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.pushforward_tubeMap {eps' : ℝ} {x : N} {V : Set N}
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap h eps x V) (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) (hV : V ⊆ e.source)
    (hVc : IsCompact V) (chain : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain g eps' (e '' L.tube)) :
    ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.pushforward L) e hV hVc chain).tubeMap = L.tubeMap.trans e := rfl

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.mfderiv_trans_apply {Z : Type*} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
    (m : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z N ∞) (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) {z : Z}
    (hz : z ∈ m.source) (hez : m z ∈ e.source) (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z) :
    mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (m.trans e) z v = mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e (m z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel m z v) :=
  mfderiv_comp_apply z (e.mdifferentiableAt (by decide) hez) (m.mdifferentiableAt (by decide) hz) v

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponent.pushforward {x : N} {V : Set N} (R : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponent h eps x V)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    (hV : V ⊆ e.source) : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponent g eps (e x) (e '' V) := by
  letI : TopologicalSpace R.Z := R.topology
  letI : ChartedSpace ThreeSpace R.Z := R.charted
  letI : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ R.Z := R.smooth
  letI : T2Space R.Z := R.t2
  letI : CompactSpace R.Z := R.compact
  have hsrc (y : R.Z) : y ∈ R.map.source := by rw [R.source_eq]; trivial
  have hmem (y : R.Z) : R.map y ∈ V := R.target_eq.subset (R.map.map_source (hsrc y))
  have hx : x ∈ e.source := by
    have h0 := hV (hmem R.p)
    rwa [R.center_eq] at h0
  have hR := metricScalarAt_eq_of_isometryOn e hiso hx
  have hQ : 0 < metricScalarAt g (e x) := by
    rw [hR]
    exact R.Q_pos
  have hscale : ∀ (_ : ℝ), ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      (DifferentialGeometry.scaleMetric (metricScalarAt g (e x)) hQ g).inner (e z)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) =
        (DifferentialGeometry.scaleMetric (metricScalarAt h x) R.Q_pos h).inner z v w := by
    intro _ z hz v w
    rw [scaleMetric_inner, scaleMetric_inner,
      metricScalarAt_eq_of_isometryOn e hiso hx, hiso z hz v w]
  exact {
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
    map := R.map.trans e
    source_eq := by
      rw [PartialDiffeomorph.trans_source, R.source_eq, univ_inter]
      exact eq_univ_of_forall fun y => hV (hmem y)
    target_eq := by
      rw [PartialDiffeomorph.trans_target, R.target_eq, inter_eq_self_of_subset_right hV]
    center_eq := by rw [PartialDiffeomorph.trans_apply, R.center_eq]
    Q_pos := hQ
    comparison := (DifferentialGeometry.Geometry.Neck.MetricComparisonOn.mapIsometry R.comparison) e hscale
      (fun y _ => R.map.mdifferentiableAt (by decide) (hsrc y)) (fun y _ => hV (hmem y))
    metric_bounds := by
      intro z v
      rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.mfderiv_trans_apply R.map e (hsrc z) (hV (hmem z)), PartialDiffeomorph.trans_apply,
        hiso _ (hV (hmem z)), hR]
      exact R.metric_bounds z v }

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [SigmaCompactSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.image_connectedComponent_eq (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) {x : N}
    (hK : IsCompact (connectedComponent x)) (hsrc : connectedComponent x ⊆ e.source) :
    e '' connectedComponent x = connectedComponent (e x) := by
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace ThreeSpace N
  have hopen : IsOpen (e '' connectedComponent x) :=
    e.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_connectedComponent hsrc
  have hclosed : IsClosed (e '' connectedComponent x) :=
    (hK.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hsrc)).isClosed
  have hconn : IsPreconnected (e '' connectedComponent x) :=
    isPreconnected_connectedComponent.image _ (e.contMDiffOn_toFun.continuousOn.mono hsrc)
  exact subset_antisymm (hconn.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩)
    ((IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ ⟨x, mem_connectedComponent, rfl⟩))

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.pushforward {x : N} {V : Set N}
    (A : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative h eps C x V) (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    (hV : V ⊆ e.source) (hVc : IsCompact V)
    (hdist : ∀ y ∈ V, metricDistance h x y ≤ metricDistance g (e x) (e y))
    (hneck : ∀ n, A = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n → ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source)
    (hcap : ∀ c d, A = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative g eps C (e x) (e '' V) := by
  have hx : x ∈ e.source := by
    cases A with
    | neck data =>
      have h0 := hneck data rfl _ (center_mem_neckWindow data.neck.eps_pos data.neck.center)
      rwa [data.neck.center_eq] at h0
    | cap data _ => exact hV (subset_union_left.trans data.union_eq.ge
        (interior_subset data.center_inside))
    | positive whole _ _ => exact hV (whole ▸ mem_connectedComponent)
    | round whole _ => exact hV (whole ▸ mem_connectedComponent)
  have hR := metricScalarAt_eq_of_isometryOn e hiso hx
  cases A with
  | neck data => exact .neck ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalNeck.pushforward data) e hiso hV hVc (hneck data rfl))
  | cap data deep =>
    have htube : data.tube ⊆ e.source := (subset_union_right.trans data.union_eq.ge).trans hV
    refine .cap ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.pushforward data) e hV hVc
      ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialOrderedNeckChain.pushforward data.chain) e hiso htube (hcap data deep rfl))) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [hR]
    exact (deep y hy).trans (hdist y (subset_union_right.trans data.union_eq.ge hy))
  | positive whole data sec =>
    have hwhole : e '' V = connectedComponent (e x) := by
      rw [whole] at hVc hV ⊢
      have hcomp : e '' connectedComponent x = connectedComponent (e x) := by
        have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace ThreeSpace N
        have hopen : IsOpen (e '' connectedComponent x) :=
          e.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_connectedComponent hV
        have hclosed : IsClosed (e '' connectedComponent x) :=
          (hVc.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hV)).isClosed
        have hconn : IsPreconnected (e '' connectedComponent x) :=
          isPreconnected_connectedComponent.image _ (e.contMDiffOn_toFun.continuousOn.mono hV)
        exact subset_antisymm (hconn.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩)
          ((IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ ⟨x, mem_connectedComponent, rfl⟩))
      exact hcomp
    refine DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.positive hwhole
      (Classical.choice (positiveComponent_transport_of_partialDiffeomorph_lift data e hV)) ?_
    rw [hR]
    exact secLower_image_of_isometryOn e hiso hV sec
  | round whole data =>
    have hwhole : e '' V = connectedComponent (e x) := by
      rw [whole] at hVc hV ⊢
      have hcomp : e '' connectedComponent x = connectedComponent (e x) := by
        have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace ThreeSpace N
        have hopen : IsOpen (e '' connectedComponent x) :=
          e.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_connectedComponent hV
        have hclosed : IsClosed (e '' connectedComponent x) :=
          (hVc.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hV)).isClosed
        have hconn : IsPreconnected (e '' connectedComponent x) :=
          isPreconnected_connectedComponent.image _ (e.contMDiffOn_toFun.continuousOn.mono hV)
        exact subset_antisymm (hconn.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩)
          ((IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ ⟨x, mem_connectedComponent, rfl⟩))
      exact hcomp
    exact .round hwhole ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialRoundComponent.pushforward data) e hiso hV)

end Transport

section WitnessTransport

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N] {h : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.pushforward_requiresVolume {x : N} {V : Set N}
    (A : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative h eps C x V) (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    (hV : V ⊆ e.source) (hVc : IsCompact V)
    (hdist : ∀ y ∈ V, metricDistance h x y ≤ metricDistance g (e x) (e y))
    (hneck : ∀ n, A = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n → ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source)
    (hcap : ∀ c d, A = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source) :
    ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.pushforward A) e hiso hV hVc hdist hneck hcap).requiresVolume = A.requiresVolume := by
  cases A <;> rfl

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.pushforward_eq_cap {x : N} {V : Set N}
    {A : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative h eps C x V} {e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞}
    {hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w}
    {hV : V ⊆ e.source} {hVc : IsCompact V}
    {hdist : ∀ y ∈ V, metricDistance h x y ≤ metricDistance g (e x) (e y)}
    {hneck : ∀ n, A = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n → ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source}
    {hcap : ∀ c d, A = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source}
    {cap : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap g eps (e x) (e '' V)}
    {depth : ∀ y ∈ cap.tube, 10000 / Real.sqrt (metricScalarAt g (e x)) ≤
      metricDistance g (e x) y}
    (heq : (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.pushforward A) e hiso hV hVc hdist hneck hcap = .cap cap depth) :
    ∃ data deep, A = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap data deep ∧ ∀ z, cap.tubeMap z = e (data.tubeMap z) := by
  cases A with
  | neck data => cases heq
  | cap data deep =>
    cases heq
    exact ⟨data, deep, rfl, fun _ => rfl⟩
  | positive whole data sec => cases heq
  | round whole data => cases heq

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.domain_subset_of_closedBall_subset {x : N}
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness h eps C1 C2 x) {S : Set N} {R : ℝ} (hR : 2 * W.radius < R)
    (hsrc : riemannianClosedBallOf h x R ⊆ S) : W.domain.carrier ⊆ S := by
  have hr : 0 < W.radius :=
    (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)).trans_le W.radius_lower
  refine W.inside_ball.trans (fun y hy => hsrc ?_)
  exact le_of_lt (lt_trans hy ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hR))

omit [SigmaCompactSpace M] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.metricDistance_le_image {x : N}
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness h eps C1 C2 x) (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf h x R))
    (hsrc : riemannianClosedBallOf h x R ⊆ e.source) :
    ∀ y ∈ W.domain.carrier, metricDistance h x y ≤ metricDistance g (e x) (e y) := by
  have hr : 0 < W.radius :=
    (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)).trans_le W.radius_lower
  have hdom := (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.domain_subset_of_closedBall_subset W) hR hsrc
  have hB2 := image_riemannianBall_eq_of_isometric_on_compact_ball
    h g e x (by linarith : 0 < 2 * W.radius) hR hcpt hsrc (fun z hz v => hiso z (hsrc hz) v v)
  intro y hy
  apply metricDistance_le_of_isometryOn e hiso hcpt hsrc (hdom hy)
  have hy2 : e y ∈ riemannianBallOf g (e x) (2 * W.radius) := by
    rw [← hB2]
    exact ⟨y, W.inside_ball hy, rfl⟩
  exact lt_trans hy2 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hR)

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.pushforward {x : N} (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness h eps C1 C2 x)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf h x R))
    (hsrc : riemannianClosedBallOf h x R ⊆ e.source)
    (hneck : ∀ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n →
      ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source)
    (hcap : ∀ c d, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 (e x) := by
  have hr : 0 < W.radius :=
    (inv_pos.mpr (Real.sqrt_pos.mpr W.Q_pos)).trans_le W.radius_lower
  have hdom : W.domain.carrier ⊆ e.source := (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.domain_subset_of_closedBall_subset W) hR hsrc
  have hx : x ∈ e.source := hdom (interior_subset W.center_inside)
  have hRx := metricScalarAt_eq_of_isometryOn e hiso hx
  have hquad : ∀ z ∈ riemannianClosedBallOf h x R, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) = h.inner z v v :=
    fun z hz v => hiso z (hsrc hz) v v
  have hB1 := image_riemannianBall_eq_of_isometric_on_compact_ball
    h g e x hr (by linarith) hcpt hsrc hquad
  have hB2 := image_riemannianBall_eq_of_isometric_on_compact_ball
    h g e x (by linarith : 0 < 2 * W.radius) hR hcpt hsrc hquad
  have hdist : ∀ y ∈ W.domain.carrier,
      metricDistance h x y ≤ metricDistance g (e x) (e y) := by
    intro y hy
    apply metricDistance_le_of_isometryOn e hiso hcpt hsrc (hdom hy)
    have hy2 : e y ∈ riemannianBallOf g (e x) (2 * W.radius) := by
      rw [← hB2]
      exact ⟨y, W.inside_ball hy, rfl⟩
    exact lt_trans hy2 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hR)
  refine {
    Q_pos := by rw [hRx]; exact W.Q_pos
    eps_pos := W.eps_pos
    eps_lt_one := W.eps_lt_one
    domain := W.domain.map e hdom
    center_inside := ?_
    radius := W.radius
    radius_lower := by rw [hRx]; exact W.radius_lower
    radius_upper := by rw [hRx]; exact W.radius_upper
    ball_inside := ?_
    inside_ball := ?_
    scalar_bounds := ?_
    rm_bound := ?_
    alternative := (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.pushforward W.alternative) e hiso hdom W.domain.compact hdist hneck hcap
    volume := ?_
    gradient := ?_ }
  · change e x ∈ interior (e '' W.domain.carrier)
    rw [← show e '' interior W.domain.carrier = interior (e '' W.domain.carrier) from
      e.toOpenPartialHomeomorph.image_interior_of_subset_source hdom]
    exact ⟨x, W.center_inside, rfl⟩
  · change riemannianBallOf g (e x) W.radius ⊆ e '' W.domain.carrier
    rw [← hB1]
    exact image_mono W.ball_inside
  · change e '' W.domain.carrier ⊆ riemannianBallOf g (e x) (2 * W.radius)
    rw [← hB2]
    exact image_mono W.inside_ball
  · rintro _ ⟨y, hy, rfl⟩
    rw [hRx, metricScalarAt_eq_of_isometryOn e hiso (hdom hy)]
    exact W.scalar_bounds y hy
  · rintro _ ⟨y, hy, rfl⟩
    have h0 := W.rm_bound y hy
    change Real.sqrt (normSq0S g (e y) 4 (metricRm04At g (e y))) ≤ _
    change Real.sqrt (normSq0S h y 4 (metricRm04At h y)) ≤ _ at h0
    rw [rmNormSq_eq_of_isometryOn e hiso (hdom hy), hRx]
    exact h0
  · intro hv
    have hv' : W.alternative.requiresVolume :=
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.pushforward_requiresVolume W.alternative e hiso hdom
        W.domain.compact hdist hneck hcap).mp hv
    change _ ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M g (e '' W.domain.carrier)
    rw [riemannianVolumeMeasure_image_eq_of_isometryOn e hiso hdom W.domain.compact.isClosed, hRx]
    exact W.volume hv'
  · intro v'
    let L := (e.isLocalDiffeomorphAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ hx).mfderivToContinuousLinearEquiv (by simp)
    obtain ⟨v, rfl⟩ := L.surjective v'
    have hL : L v = mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e x v := rfl
    rw [hL, mfderiv_metricScalarAt_eq_of_isometryOn e hiso hx v, hiso x hx v v, hRx]
    exact W.gradient v

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart.pushforward {x : N}
    {W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness h eps C1 C2 x} (hW : W.capTubeHasNeckChart alpha)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = h.inner z v w)
    {R : ℝ} (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf h x R))
    (hsrc : riemannianClosedBallOf h x R ⊆ e.source)
    (hneck : ∀ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n →
      ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, n.neck.map z ∈ e.source)
    (hcap : ∀ c d, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d →
      ∀ i, ∀ z ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, (c.chain.necks i).map z ∈ e.source)
    (hchart : ∀ c d, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d → ∀ (v : N) (nk : SpatialNeck h alpha v),
      (∀ z, c.tubeMap z = nk.map z) →
        ∀ z ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, nk.map z ∈ e.source) :
    ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.pushforward W) e hiso hR hcpt hsrc hneck hcap).capTubeHasNeckChart alpha := by
  intro cap depth heq
  change (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.pushforward W.alternative) e hiso ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.domain_subset_of_closedBall_subset W) hR hsrc)
    W.domain.compact ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.metricDistance_le_image W) e hiso hR hcpt hsrc) hneck hcap = _ at heq
  obtain ⟨data, deep, hA, htube⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.pushforward_eq_cap heq
  obtain ⟨v, nk, hnk⟩ := hW data deep hA
  refine ⟨e v, (DifferentialGeometry.Geometry.Neck.SpatialNeck.pushforward nk) e hiso (hchart data deep hA v nk hnk), fun z => ?_⟩
  rw [htube z, hnk z]
  rfl

end WitnessTransport

section Corollaries

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart_cast {p q : M} (hpq : p = q)
    {W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 p} (hW : W.capTubeHasNeckChart alpha) :
    (hpq ▸ W).capTubeHasNeckChart alpha := by
  subst hpq
  exact hW

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.pushforwardOfInjective {f : N → M}
    (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ f) (hinj : Function.Injective f) {x : N}
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (localPullMetric g f hf) eps C1 C2 x) {R : ℝ}
    (hR : 2 * W.radius < R)
    (hcpt : IsCompact (riemannianClosedBallOf (localPullMetric g f hf) x R)) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 (f x) :=
  let e := Classical.choose (DifferentialGeometry.Topology.Diffeomorph.PartialDiffeomorph.exists_partialDiffeomorph_of_injective hf hinj x)
  have hspec := Classical.choose_spec (DifferentialGeometry.Topology.Diffeomorph.PartialDiffeomorph.exists_partialDiffeomorph_of_injective hf hinj x)
  have hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) =
        (localPullMetric g f hf).inner z v w := by
    intro z _ v w
    rw [hspec.2, localPullMetric_inner]
  have hmem : ∀ y : N, y ∈ e.source := fun y => hspec.1 ▸ mem_univ y
  congrFun hspec.2 x ▸ (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.pushforward W) e hiso hR hcpt (fun y _ => hmem y)
    (fun _ _ z _ => hmem _) (fun _ _ _ _ z _ => hmem _)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart.pushforwardOfInjective {f : N → M}
    (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ f) (hinj : Function.Injective f) {x : N}
    {W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (localPullMetric g f hf) eps C1 C2 x}
    (hW : W.capTubeHasNeckChart alpha) {R : ℝ} (hR : 2 * W.radius < R)
    (hcpt : IsCompact (riemannianClosedBallOf (localPullMetric g f hf) x R)) :
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.pushforwardOfInjective hf hinj W hR hcpt).capTubeHasNeckChart alpha := by
  let e := Classical.choose (DifferentialGeometry.Topology.Diffeomorph.PartialDiffeomorph.exists_partialDiffeomorph_of_injective hf hinj x)
  have hspec : e.source = univ ∧ (e : N → M) = f :=
    Classical.choose_spec (DifferentialGeometry.Topology.Diffeomorph.PartialDiffeomorph.exists_partialDiffeomorph_of_injective hf hinj x)
  have hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      g.inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) =
        (localPullMetric g f hf).inner z v w := by
    intro z _ v w
    rw [hspec.2, localPullMetric_inner]
  have hmem : ∀ y : N, y ∈ e.source := fun y => hspec.1 ▸ mem_univ y
  have hpush := (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart.pushforward hW) e hiso hR hcpt (fun y _ => hmem y)
    (fun _ _ z _ => hmem _) (fun _ _ _ _ z _ => hmem _)
    (fun _ _ _ _ _ _ z _ => hmem _)
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart_cast (congrFun hspec.2 x) hpush

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.restrictOpen {x : M} (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x)
    (O : TopologicalSpace.Opens M) [SigmaCompactSpace O] (hx : x ∈ O) {R : ℝ}
    (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf g x R))
    (hsrc : riemannianClosedBallOf g x R ⊆ O)
    (hneck : ∀ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n →
      n.neck.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ O)
    (hcap : ∀ c d, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d →
      ∀ i, (c.chain.necks i).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ O) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (g.restrictOpen O) eps C1 C2 ⟨x, hx⟩ :=
  let i := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) O ⟨⟨x, hx⟩⟩
  have hsource : i.symm.source = (O : Set M) :=
    O.openPartialHomeomorphSubtypeCoe_target ⟨⟨x, hx⟩⟩
  have hix : i.symm x = ⟨x, hx⟩ := Subtype.ext (i.right_inv' (by
    change x ∈ i.symm.source
    rw [hsource]
    exact hx))
  hix ▸ (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.pushforward W) i.symm (DifferentialGeometry.Geometry.Metric.LocalIsometry.subtypeVal_symm_isometry O i fun _ => rfl) hR hcpt
    (hsource.symm ▸ hsrc)
    (fun n hn z hz => hsource.symm ▸ hneck n hn ⟨z, hz, rfl⟩)
    (fun c d hc k z hz => hsource.symm ▸ hcap c d hc k ⟨z, hz, rfl⟩)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart.restrictOpen {x : M}
    {W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x} (hW : W.capTubeHasNeckChart alpha)
    (O : TopologicalSpace.Opens M) [SigmaCompactSpace O] (hx : x ∈ O) {R : ℝ}
    (hR : 2 * W.radius < R) (hcpt : IsCompact (riemannianClosedBallOf g x R))
    (hsrc : riemannianClosedBallOf g x R ⊆ O)
    (hneck : ∀ n, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n →
      n.neck.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ O)
    (hcap : ∀ c d, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d →
      ∀ i, (c.chain.necks i).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ⊆ O)
    (hchart : ∀ c d, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap c d → ∀ (v : M) (nk : SpatialNeck g alpha v),
      (∀ z, c.tubeMap z = nk.map z) → nk.map '' (univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹) ⊆ O) :
    ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.restrictOpen W) O hx hR hcpt hsrc hneck hcap).capTubeHasNeckChart alpha := by
  let i := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) O ⟨⟨x, hx⟩⟩
  have hsource : i.symm.source = (O : Set M) :=
    O.openPartialHomeomorphSubtypeCoe_target ⟨⟨x, hx⟩⟩
  have hix : i.symm x = ⟨x, hx⟩ := Subtype.ext (i.right_inv' (by
    change x ∈ i.symm.source
    rw [hsource]
    exact hx))
  have hpush := (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart.pushforward hW) i.symm (DifferentialGeometry.Geometry.Metric.LocalIsometry.subtypeVal_symm_isometry O i fun _ => rfl)
    hR hcpt (hsource.symm ▸ hsrc)
    (fun n hn z hz => hsource.symm ▸ hneck n hn ⟨z, hz, rfl⟩)
    (fun c d hc k z hz => hsource.symm ▸ hcap c d hc k ⟨z, hz, rfl⟩)
    (fun c d hc v nk hnk z hz => hsource.symm ▸ hchart c d hc v nk hnk ⟨z, hz, rfl⟩)
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.capTubeHasNeckChart_cast hix hpush

end Corollaries

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
