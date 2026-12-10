module

public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Neck.Spatial
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff ENNReal

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

structure SpatialOrderedNeckChain (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (eps : ℝ) (V : Set M) where
  count : ℕ
  count_pos : 0 < count
  centers : Fin count → M
  necks : ∀ i, Neck.SpatialNeck g eps (centers i)
  lo : Fin count → ℝ
  hi : Fin count → ℝ
  lo_lt_hi : ∀ i, lo i < hi i
  inside : ∀ i, Set.univ ×ˢ Set.Icc (lo i) (hi i) ⊆ (necks i).map.source
  swept_eq : V = ⋃ i, (necks i).map '' (Set.univ ×ˢ Set.Icc (lo i) (hi i))
  transition_increasing : ∀ i j : Fin count, j.val = i.val + 1 →
    ∀ z ∈ (necks i).map.source, (necks i).map z ∈ (necks j).map.target →
      0 < fderiv ℝ (fun a : ℝ =>
        ((necks j).map.symm ((necks i).map (z.1, a))).2) z.2 1

structure SpatialLocalNeck (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (eps : ℝ) (x : M) (U : Set M) where
  neck : Neck.SpatialNeck g eps x
  region_eq : U = neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10)
  boundary_eq : frontier U = neck.map '' (Set.univ ×ˢ ({-10, 10} : Set ℝ))

structure SpatialLocalCap (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (eps : ℝ) (x : M) (U : Set M) where
  core : Neck.CompactDomain M
  core_inside : core.carrier ⊆ interior U
  center_inside : x ∈ interior core.carrier
  coreModel : DifferentialGeometry.Topology.ThreeManifold.CapCore core.carrier
  tube : Set M
  tubeMap : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder M ∞
  tube_domain : Set.univ ×ˢ Set.Icc (0 : ℝ) 1 ⊆ tubeMap.source
  tube_eq : tubeMap '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) = tube
  union_eq : U = core.carrier ∪ tube
  overlap_eq : core.carrier ∩ tube = frontier core.carrier
  inner_boundary : tubeMap '' (Set.univ ×ˢ ({0} : Set ℝ)) = frontier core.carrier
  outer_boundary : tubeMap '' (Set.univ ×ˢ ({1} : Set ℝ)) = frontier U
  boundary_eq : frontier tube = frontier core.carrier ∪ frontier U
  boundaries_disjoint : Disjoint (frontier core.carrier) (frontier U)
  chain : SpatialOrderedNeckChain g eps tube
  coreBoundaryMap : Sphere 2 → M
  core_boundary_eq : ∀ z, coreBoundaryMap z = tubeMap (z, 0)

structure SpatialRoundComponent (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (eps : ℝ) (x : M)
    (U : Set M) where
  Z : Type u
  [topology : TopologicalSpace Z]
  [charted : ChartedSpace ThreeSpace Z]
  [smooth : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Z]
  [t2 : T2Space Z]
  [compact : CompactSpace Z]
  [connected : ConnectedSpace Z]
  metric : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z
  p : Z
  scalar_one : ∀ z, metricScalarAt metric z = 1
  constant_curvature : ∀ z (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
    metricRm04At metric z (fun i : Fin 4 => ![v, w, w, v] i) =
      (1 / 6 : ℝ) * (metric.inner z v v * metric.inner z w w - (metric.inner z v w) ^ 2)
  map : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z M ∞
  source_eq : map.source = Set.univ
  target_eq : map.target = U
  center_eq : map p = x
  Q_pos : 0 < metricScalarAt g x
  comparison : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => metric)
    (fun _ => scaleMetric (metricScalarAt g x) Q_pos g) map Set.univ {0} (⌈eps⁻¹⌉₊) eps
  metric_bounds : ∀ z (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
    (1 / 2 : ℝ) * metric.inner z v v ≤
      metricScalarAt g x * g.inner (map z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel map z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel map z v) ∧
    metricScalarAt g x * g.inner (map z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel map z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel map z v) ≤
      2 * metric.inner z v v

inductive SpatialCanonicalAlternative (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (eps C : ℝ) (x : M)
    (U : Set M) : Type (u + 1)
  | neck (data : SpatialLocalNeck g eps x U) : SpatialCanonicalAlternative g eps C x U
  | cap (data : SpatialLocalCap g eps x U)
      (deep : ∀ y ∈ data.tube,
        10000 / Real.sqrt (metricScalarAt g x) ≤ Neck.metricDistance g x y) :
      SpatialCanonicalAlternative g eps C x U
  | positive (whole : U = connectedComponent x) (data : Neck.PositiveComponent U)
      (sec : SecLower g (C⁻¹ * metricScalarAt g x) U) :
      SpatialCanonicalAlternative g eps C x U
  | round (whole : U = connectedComponent x) (data : SpatialRoundComponent g eps x U) :
      SpatialCanonicalAlternative g eps C x U

def SpatialCanonicalAlternative.requiresVolume {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {eps C : ℝ} {x : M} {U : Set M} : SpatialCanonicalAlternative g eps C x U → Prop
  | .round _ _ => False
  | _ => True

structure SpatialCanonicalWitness (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (eps C1 C2 : ℝ) (x : M) where
  Q_pos : 0 < metricScalarAt g x
  eps_pos : 0 < eps
  eps_lt_one : eps < 1
  domain : Neck.CompactDomain M
  center_inside : x ∈ interior domain.carrier
  radius : ℝ
  radius_lower : (Real.sqrt (metricScalarAt g x))⁻¹ ≤ radius
  radius_upper : radius ≤ C1 / Real.sqrt (metricScalarAt g x)
  ball_inside : riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x radius ⊆ domain.carrier
  inside_ball : domain.carrier ⊆ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x (2 * radius)
  scalar_bounds : ∀ y ∈ domain.carrier,
    C2⁻¹ * metricScalarAt g x ≤ metricScalarAt g y ∧
      metricScalarAt g y ≤ C2 * metricScalarAt g x
  rm_bound : ∀ y ∈ domain.carrier,
    Real.sqrt (normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y 4 (metricRm04 g y)) ≤ C2 * metricScalarAt g x
  alternative : SpatialCanonicalAlternative g eps C2 x domain.carrier
  volume : alternative.requiresVolume →
    ENNReal.ofReal (C2⁻¹ / (metricScalarAt g x * Real.sqrt (metricScalarAt g x))) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M g domain.carrier
  gradient : ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
    |(show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt g) x v)| ≤
      C2 * metricScalarAt g x * Real.sqrt (metricScalarAt g x) * Real.sqrt (g.inner x v v)

def SpatialCanonicalWitness.capTubeHasNeckChart {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {eps C1 C2 : ℝ} {x : M} (K : SpatialCanonicalWitness g eps C1 C2 x) (alpha : ℝ) : Prop :=
  ∀ (cap : SpatialLocalCap g eps x K.domain.carrier)
    (depth : ∀ y ∈ cap.tube, 10000 / Real.sqrt (metricScalarAt g x) ≤ Neck.metricDistance g x y),
    K.alternative = SpatialCanonicalAlternative.cap cap depth →
      ∃ (v : M) (nk : Neck.SpatialNeck g alpha v), ∀ z, cap.tubeMap z = nk.map z

variable {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps C1 C2 alpha : ℝ} {x : M}

def SpatialCanonicalAlternative.monoConstant {C C' : ℝ} {U : Set M}
    (A : SpatialCanonicalAlternative g eps C x U) (hC : 0 < C) (hCC : C ≤ C')
    (hQ : 0 ≤ metricScalarAt g x) : SpatialCanonicalAlternative g eps C' x U := by
  cases A with
  | neck data => exact .neck data
  | cap data deep => exact .cap data deep
  | positive whole data hsec =>
    have hinv : C'⁻¹ ≤ C⁻¹ := (inv_le_inv₀ (hC.trans_le hCC) hC).mpr hCC
    exact .positive whole data (hsec.mono (mul_le_mul_of_nonneg_right hinv hQ))
  | round whole data => exact .round whole data

omit [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem SpatialCanonicalAlternative.monoConstant_requiresVolume
    {C C' : ℝ} {U : Set M} (A : SpatialCanonicalAlternative g eps C x U)
    (hC : 0 < C) (hCC : C ≤ C') (hQ : 0 ≤ metricScalarAt g x) :
    (A.monoConstant hC hCC hQ).requiresVolume = A.requiresVolume := by
  cases A <;> rfl

theorem SpatialCanonicalWitness.one_le_comparison_constant
    (W : SpatialCanonicalWitness g eps C1 C2 x) : 1 ≤ C2 := by
  exact (mul_le_mul_iff_left₀ W.Q_pos).mp
    ((le_of_eq (one_mul (metricScalarAt g x))).trans
      (W.scalar_bounds x (interior_subset W.center_inside)).2)

def SpatialCanonicalWitness.enlargeConstants (W : SpatialCanonicalWitness g eps C1 C2 x)
    {C1' C2' : ℝ} (h1 : C1 ≤ C1') (h2 : C2 ≤ C2') :
    SpatialCanonicalWitness g eps C1' C2' x := by
  have hC2 : 0 < C2 := zero_lt_one.trans_le W.one_le_comparison_constant
  have hinv : C2'⁻¹ ≤ C2⁻¹ := (inv_le_inv₀ (hC2.trans_le h2) hC2).mpr h2
  have hupper : C2 * metricScalarAt g x ≤ C2' * metricScalarAt g x :=
    mul_le_mul_of_nonneg_right h2 W.Q_pos.le
  refine {
    Q_pos := W.Q_pos
    eps_pos := W.eps_pos
    eps_lt_one := W.eps_lt_one
    domain := W.domain
    center_inside := W.center_inside
    radius := W.radius
    radius_lower := W.radius_lower
    radius_upper := W.radius_upper.trans (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _))
    ball_inside := W.ball_inside
    inside_ball := W.inside_ball
    scalar_bounds := fun y hy =>
      ⟨(mul_le_mul_of_nonneg_right hinv W.Q_pos.le).trans (W.scalar_bounds y hy).1,
        (W.scalar_bounds y hy).2.trans hupper⟩
    rm_bound := fun y hy => (W.rm_bound y hy).trans hupper
    alternative := W.alternative.monoConstant hC2 h2 W.Q_pos.le
    volume := ?_
    gradient := ?_ }
  · intro hvolume
    have hvolume' : W.alternative.requiresVolume := by
      simpa only [SpatialCanonicalAlternative.monoConstant_requiresVolume] using hvolume
    apply le_trans (ENNReal.ofReal_le_ofReal ?_) (W.volume hvolume')
    exact div_le_div_of_nonneg_right hinv
      (mul_nonneg W.Q_pos.le (Real.sqrt_nonneg _))
  · intro v
    exact (W.gradient v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 W.Q_pos.le)
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

theorem metricScalarAt_eq_of_heq {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (h : P = Q) {g : P.Metric} {g' : Q.Metric} (hg : HEq g g')
    {x : P.Carrier} {y : Q.Carrier} (hx : HEq x y) :
    metricScalarAt g x = metricScalarAt g' y := by
  cases h
  cases eq_of_heq hg
  cases eq_of_heq hx
  rfl

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
