module

public import DifferentialGeometry.Geometry.Comparison.Soul.SoulRetraction
public import DifferentialGeometry.Geometry.Comparison.Splitting.TwoEndsScalarBound
public import DifferentialGeometry.Topology.MetricSpace.MetricSeparatedSubsequence
public import DifferentialGeometry.Geometry.Neck.SpatialNeckCoreSize
public import DifferentialGeometry.Geometry.Neck.SpatialNeckScalarSubsequence
public import DifferentialGeometry.Topology.Manifold.LocallyPathConnected
public import DifferentialGeometry.Topology.MetricSpace.PointSelection
public import DifferentialGeometry.Geometry.Neck.SpatialNeckWitnessExistence
public import DifferentialGeometry.Geometry.Metric.Scaling.EuclideanBalls
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciUpper

public section

open DifferentialGeometry.Geometry.Geodesic

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Metric.Scaling
open DifferentialGeometry.Geometry.Comparison.HopfRinow
open DifferentialGeometry.Topology.Ends
open scoped Manifold ContDiff _root_.Topology

namespace DifferentialGeometry

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]

namespace Geometry.Neck

theorem not_tendsto_scalar_spatialNeck_centers_of_nonnegative
    {h : SmoothRiemannianMetric I N} {marks : ℕ → DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeck.SpatialNeckWitness h (marks i) (centers i) epsilon)
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h) :
    ¬ Tendsto (fun i => metricScalarAt (I := I) h (centers i)) atTop atTop := by
  classical
  intro hscalar
  have hcont := (metricScalar_smooth (I := I) h).continuous
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [(W 0).dimension_three]; norm_num⟩
  let _ : ProperSpace N := completeMetric_compatible_properSpace h hEnorm (W 0).complete
  let _ : NoncompactSpace N := ⟨by
    intro hcompact
    have hbounded : BddAbove (range (fun q : N => metricScalarAt (I := I) h q)) := by
      simpa only [image_univ] using (hcompact.image hcont).bddAbove
    apply not_bddAbove_of_tendsto_atTop hscalar
    apply hbounded.mono
    rintro _ ⟨i, rfl⟩
    exact ⟨centers i, rfl⟩⟩
  let _ : CompleteSpace N := completeMetric_compatible_completeSpace h hEnorm (W 0).complete
  let _ : LocallyPathConnectedSpace N :=
    DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners I
  have hends : ¬ HasAtLeastEnds N 2 := by
    intro htwo
    obtain ⟨C, hC⟩ := Comparison.Splitting.exists_metricScalarAt_le_of_nonnegative_ricci_of_two_ends h (W 0).complete
      (fun x v => Comparison.BonnetMyers.ricci_nonneg_of_sec h x (hsec x) v) htwo
    apply not_bddAbove_of_tendsto_atTop hscalar
    exact ⟨C, by rintro _ ⟨i, rfl⟩; exact hC (centers i)⟩
  obtain ⟨S, _hSne, hScompact, _hconv, _hboundary, r, hrange, hr, _hfix⟩ :=
    Comparison.Soul.exists_soul_homotopic_retraction h hEnorm hsec
  have hrad := Topology.tendsto_dist_atTop_of_continuous_values_atTop hcont hscalar (centers 0)
  obtain ⟨R, hSR⟩ := hScompact.isBounded.subset_closedBall (centers 0)
  have hevent : ∀ᶠ i in atTop,
      (W i).core ⊆ Metric.ball (centers i) 1 ∧ Disjoint S (W i).core := by
    filter_upwards [eventually_spatialNeck_core_subset_ball W hEnorm hsmall hscalar 1
      (by norm_num), hrad.eventually_gt_atTop (R + 1)] with i hcore hfar
    refine ⟨hcore, Set.disjoint_left.mpr ?_⟩
    intro q hqS hqcore
    have hqR : dist (centers 0) q ≤ R := by
      simpa only [Metric.mem_closedBall, dist_comm] using hSR hqS
    have hqi : dist q (centers i) < 1 := hcore hqcore
    have htriangle := dist_triangle (centers 0) q (centers i)
    linarith
  obtain ⟨i0, hi0⟩ := eventually_atTop.mp hevent
  have hshift : Tendsto (fun n : ℕ => i0 + n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat i0
  have htail : Tendsto (fun n => dist (centers 0) (centers (i0 + n))) atTop atTop :=
    hrad.comp hshift
  obtain ⟨phi, hphi, hballs⟩ :=
    Topology.exists_disjoint_closedBall_subsequence (centers 0) htail 1 (by norm_num)
  let psi : ℕ → ℕ := fun n => i0 + phi n
  have hpsi : StrictMono psi := fun i j hij => Nat.add_lt_add_left (hphi hij) i0
  have hcores (n : ℕ) : (W (psi n)).core ⊆ Metric.closedBall (centers (psi n)) 1 :=
    (hi0 (psi n) (Nat.le_add_right i0 (phi n))).1.trans Metric.ball_subset_closedBall
  have hdisjoint : Pairwise (fun i j : ℕ => Disjoint (W (psi i)).core (W (psi j)).core) := by
    intro i j hij
    exact (hballs hij).mono (hcores i) (hcores j)
  have hescape : Tendsto (fun n => centers (psi n)) atTop (cocompact N) := by
    apply tendsto_cocompact_of_tendsto_dist_comp_atTop (centers 0)
    simpa only [Function.comp_def, dist_comm] using hrad.comp hpsi.tendsto_atTop
  have havoid (n : ℕ) : Disjoint (range r) (W (psi n)).centralSphere := by
    rw [hrange]
    exact ((hi0 (psi n) (Nat.le_add_right i0 (phi n))).2).mono_right
      (W (psi n)).centralSphere_subset_core
  choose W' _hchoice _hsphere hcore _himage hside using fun n : ℕ =>
    (W (psi n)).exists_ordered_compact_end_sides_of_homotopic_disjoint r hr (havoid n) hends
  let D : ∀ n : ℕ, SpatialNeckSideData (W' n) := fun n => Classical.choice (hside n)
  have hcores' : Pairwise (fun i j : ℕ => Disjoint (W' i).core (W' j).core) := by
    intro i j hij
    simpa only [hcore i, hcore j] using hdisjoint hij
  obtain ⟨theta, htheta, hbound⟩ :=
    SpatialNeckSideData.exists_scalar_bounded_subsequence W' D hEnorm hsmall hsec hcores' hescape
  apply not_bddAbove_of_tendsto_atTop
    (hscalar.comp (hpsi.comp htheta).tendsto_atTop)
  refine ⟨144 * metricScalarAt (I := I) h (centers (psi (theta 0))), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hbound n


theorem not_tendsto_scalar_spatialNeck_centers
    {h : SmoothRiemannianMetric I N} {marks : ℕ → DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeck.SpatialNeckWitness h (marks i) (centers i) epsilon)
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) h) :
    ¬ Tendsto (fun i => metricScalarAt (I := I) h (centers i)) atTop atTop := by
  exact not_tendsto_scalar_spatialNeck_centers_of_nonnegative W hEnorm hsmall hsec.toNonnegative

end Geometry.Neck

namespace Geometry.Neck

open DifferentialGeometry.Geometry.Metric.Product

theorem bddAbove_scalar_spatialNeck_centers_of_nonnegative
    {h : SmoothRiemannianMetric I N} {marks : ℕ → SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeck.SpatialNeckWitness h (marks i) (centers i) epsilon)
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h) :
    BddAbove (range (fun i => metricScalarAt (I := I) h (centers i))) := by
  classical
  by_contra hunbounded
  have hlarge (n : ℕ) : ∃ i : ℕ, (n : ℝ) < metricScalarAt (I := I) h (centers i) := by
    obtain ⟨a, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.mp hunbounded (n : ℝ)
    exact ⟨i, hi⟩
  choose idx hidx using hlarge
  have hdiverges : Tendsto (fun n => metricScalarAt (I := I) h (centers (idx n))) atTop atTop :=
    tendsto_atTop_mono (fun n => (hidx n).le) (tendsto_natCast_atTop_atTop (R := ℝ))
  exact not_tendsto_scalar_spatialNeck_centers_of_nonnegative
    (fun n => W (idx n)) hEnorm hsmall hsec hdiverges

end Geometry.Neck

namespace Geometry.Neck

theorem bddAbove_scalar_spatialNeck_centers
    {h : SmoothRiemannianMetric I N} {marks : ℕ → DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeck.SpatialNeckWitness h (marks i) (centers i) epsilon)
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) h) :
    BddAbove (range (fun i => metricScalarAt (I := I) h (centers i))) := by
  exact DifferentialGeometry.Geometry.Neck.bddAbove_scalar_spatialNeck_centers_of_nonnegative W hEnorm hsmall hsec.toNonnegative

end Geometry.Neck


namespace Geometry.Neck

open DifferentialGeometry.Geometry.Metric.Product

universe v

theorem _root_.DifferentialGeometry.Geometry.Neck.exists_spatialNeck_scalar_upper_bound :
    ∃ eta₀ : ℝ, 0 < eta₀ ∧
      ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
        (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M), RiemannianMetricComplete g →
        DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature g →
        ∃ C : ℝ, ∀ (p : M) (eta : ℝ), eta ≤ eta₀ →
          SpatialNeck g eta p → metricScalarAt g p ≤ C := by
  obtain ⟨eta₀, heta₀, hconvert⟩ := exists_spatialNeckWitness_of_spatialNeck
    spatialNeckControlEpsilon_pos
  refine ⟨eta₀, heta₀, ?_⟩
  intro M _ _ _ _ _ _ g hg hsec
  classical
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ThreeSpace (fun x : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : MetricSpace M := riemMetricSpace (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)
  have hEnorm : IsMetricNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x v
  by_contra hbound
  have hlarge (n : ℕ) : ∃ (p : M) (eta : ℝ) (heta : eta ≤ eta₀)
      (nk : SpatialNeck g eta p), (n : ℝ) < metricScalarAt g p := by
    push Not at hbound
    obtain ⟨p, eta, heta, nk, hn⟩ := hbound n
    exact ⟨p, eta, heta, nk, hn⟩
  choose p eta heta nk hn using hlarge
  choose W _hW using fun n : ℕ => hconvert M g hg (p n) (eta n) (heta n) (nk n)
  have hdiverges : Tendsto (fun n => metricScalarAt g (p n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (hn n).le) (tendsto_natCast_atTop_atTop (R := ℝ))
  exact not_tendsto_scalar_spatialNeck_centers_of_nonnegative W hEnorm le_rfl hsec hdiverges

theorem exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives :
    ∃ eta₀ : ℝ, 0 < eta₀ ∧ ∀ {M : Type v} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M), RiemannianMetricComplete g →
      (∀ x : M, metricAlgebraicCurvatureTensorAt g x ∈ algebraicCurvatureOperatorNonnegativeCone) →
      ∀ {eta C q : ℝ}, eta ≤ eta₀ →
      (∀ x : M, q < metricScalarAt g x →
        Nonempty (SpatialNeck g eta x) ∨
          (∃ w : M, Nonempty (SpatialNeck g eta w) ∧
            metricScalarAt g x ≤ C * metricScalarAt g w) ∨
          ∀ y : M, metricScalarAt g y ≤ C * metricScalarAt g x) →
      ∃ C' : ℝ, ∀ x : M, metricScalarAt g x ≤ C' := by
  obtain ⟨eta₀, heta₀, hneck⟩ := exists_spatialNeck_scalar_upper_bound.{v}
  refine ⟨eta₀, heta₀, ?_⟩
  intro M _ _ _ _ _ _ g hg hcone eta C q heta halt
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature g :=
    (DifferentialGeometry.Geometry.hasNonnegativeSectionalCurvature_iff g).mpr fun x v w =>
      (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
        g x hdim).mp (hcone x) v w
  obtain ⟨Cn, hCn⟩ := hneck M g hg hsec
  by_cases hglob : ∃ x : M, q < metricScalarAt g x ∧
      ∀ y : M, metricScalarAt g y ≤ C * metricScalarAt g x
  · obtain ⟨x, -, hx⟩ := hglob
    exact ⟨C * metricScalarAt g x, hx⟩
  push Not at hglob
  refine ⟨max q (max Cn (max C 0 * max Cn 0)), fun x => ?_⟩
  by_cases hx : metricScalarAt g x ≤ q
  · exact hx.trans (le_max_left _ _)
  have hxq := lt_of_not_ge hx
  rcases halt x hxq with hnk | ⟨w, hnk, hw⟩ | hall
  · obtain ⟨nk⟩ := hnk
    exact (hCn x eta heta nk).trans ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨nk⟩ := hnk
    have hRw := hCn w eta heta nk
    have hRw0 : 0 ≤ metricScalarAt g w :=
      metricScalarAt_nonnegative_of_curvatureOperator_nonnegative g w (hcone w)
    have h1 : C * metricScalarAt g w ≤ max C 0 * max Cn 0 :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hRw0).trans
        (mul_le_mul_of_nonneg_left (hRw.trans (le_max_left _ _)) (le_max_right _ _))
    exact hw.trans (h1.trans ((le_max_right _ _).trans (le_max_right _ _)))
  · obtain ⟨y, hy⟩ := hglob x hxq
    exact absurd (hall y) (not_le.mpr hy)

end Geometry.Neck

end DifferentialGeometry
