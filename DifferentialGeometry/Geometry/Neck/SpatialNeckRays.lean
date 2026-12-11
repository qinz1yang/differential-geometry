module

public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Geometry.Comparison.Toponogov.RayComparisonAngle
public import DifferentialGeometry.Geometry.Neck.SpatialNeckCoreSize
public import DifferentialGeometry.Geometry.Neck.SpatialNeckOutwardSubsequence
public import Mathlib.Topology.Order.IsLocallyClosed
public import DifferentialGeometry.Analysis.Calculus.Compactness.Interval
public import DifferentialGeometry.Geometry.Metric.Convergence.EndRayCompactBalls
public import DifferentialGeometry.Geometry.Geodesic.MinimizingCurve
public import DifferentialGeometry.Geometry.Neck.SpatialNeckAmbientDistance
import all Mathlib.Data.Nat.Find
public import DifferentialGeometry.Geometry.Geodesic.MinimizingArm
public import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
public import DifferentialGeometry.Geometry.Neck.CylinderAxialDistance

public section

section
set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Geometry.Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

theorem SpatialNeckSideData.exists_pos_ray_mem_slice
    {h : SmoothRiemannianMetric I N} {yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere}
    {p : N} {epsilon : ℝ} {W : SpatialNeck.SpatialNeckWitness h yStar p epsilon}
    (D : SpatialNeckSideData W) {c : ℝ≥0 → N} (hc : Isometry c)
    (s : ℝ) (hs : |s| < epsilon⁻¹ + 1) (hstart : c 0 ∈ D.lower s) :
    ∃ t : ℝ≥0, 0 < t ∧
      c t ∈ W.embedding '' {q : SpatialNeck.spatialNeckBuffer epsilon | q.val.2 = s} := by
  let _ : ConnectedSpace ℝ≥0 :=
    isConnected_iff_connectedSpace.mp (isConnected_Ici : IsConnected (Ici (0 : ℝ)))
  obtain ⟨_, _, hlowOpen, huppOpen, hdisjoint, hcover, _⟩ := D.slice_spec s hs
  have hstartAvoid : c 0 ∉ W.embedding '' {q : SpatialNeck.spatialNeckBuffer epsilon | q.val.2 = s} := by
    have hm : c 0 ∈ D.lower s ∪ D.upper s := Or.inl hstart
    rwa [hcover] at hm
  have hex : ∃ t : ℝ≥0,
      c t ∈ W.embedding '' {q : SpatialNeck.spatialNeckBuffer epsilon | q.val.2 = s} := by
    by_contra! havoid
    have hsub : range c ⊆ D.lower s ∪ D.upper s := by
      rw [hcover]
      rintro z ⟨t, rfl⟩
      exact havoid t
    have hlower : range c ⊆ D.lower s :=
      (isConnected_range hc.continuous).isPreconnected.subset_left_of_subset_union
        hlowOpen huppOpen hdisjoint hsub ⟨c 0, mem_range_self 0, hstart⟩
    obtain ⟨t, ht⟩ := (D.ray_eventually_upper hc s hs).exists
    exact Set.disjoint_left.mp hdisjoint (hlower (mem_range_self t)) ht
  obtain ⟨t, ht⟩ := hex
  have htne : t ≠ 0 := by
    intro heq
    exact hstartAvoid (heq ▸ ht)
  exact ⟨t, lt_of_le_of_ne (show 0 ≤ t from bot_le) (Ne.symm htne), ht⟩

end DifferentialGeometry.Geometry.Neck
end

end

section
set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Neck

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]

theorem eventually_rays_cross_spatialNeck_core_of_scaled_distance_tendsto_atTop
    {g : SmoothRiemannianMetric I N} {marks : ℕ → DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeck.SpatialNeckWitness g (marks i) (centers i) epsilon)
    (hEnorm : IsMetricNorm (I := I) g) (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) g)
    (p : N) (hescape : Tendsto (fun i => dist p (centers i)) atTop atTop)
    (hscaled : Tendsto (fun i => Real.sqrt (metricScalarAt (I := I) g (centers i)) *
      dist p (centers i)) atTop atTop)
    {c d : ℝ≥0 → N} (hc : Isometry c) (hd : Isometry d)
    (hc0 : c 0 = p) (hd0 : d 0 = p) :
    ∀ᶠ i in atTop, ∃ s t : ℝ≥0, 0 < s ∧ 0 < t ∧
      c s ∈ (W i).core ∧ d t ∈ (W i).core ∧
      dist (centers i) (c s) ≤ spatialNeckCoreRadiusConstant epsilon /
        Real.sqrt (metricScalarAt (I := I) g (centers i)) ∧
      dist (centers i) (d t) ≤ spatialNeckCoreRadiusConstant epsilon /
        Real.sqrt (metricScalarAt (I := I) g (centers i)) := by
  classical
  let _ : NoncompactSpace N := ⟨by
    intro hcompact
    obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall p).mp hcompact.isBounded
    obtain ⟨i, hi⟩ := (hescape.eventually_gt_atTop B).exists
    have hh : dist (centers i) p ≤ B := hB (mem_univ _)
    rw [dist_comm] at hh
    linarith⟩
  choose W' hchoice hsphere hcore himage hside using
    fun i : ℕ => (W i).exists_ordered_compact_end_sides hsec
  let D : ∀ i : ℕ, SpatialNeckSideData (W' i) := fun i => Classical.choice (hside i)
  have havoid : ∀ᶠ i in atTop, p ∉ (W' i).core := by
    filter_upwards [hscaled.eventually_gt_atTop (spatialNeckCoreRadiusConstant epsilon)] with i hi
    intro hpin
    have hh := (W' i).core_dist_le hEnorm hsmall hpin
    rw [dist_comm] at hh
    have hroot : 0 < Real.sqrt (metricScalarAt (I := I) g (centers i)) :=
      Real.sqrt_pos.mpr (W i).scalar_pos
    have hprod := (le_div_iff₀ hroot).mp hh
    nlinarith
  have hescape' : Tendsto centers atTop (cocompact N) :=
    tendsto_cocompact_of_tendsto_dist_comp_atTop p (by
      simpa only [dist_comm] using hescape)
  have hlower :=
    DifferentialGeometry.Geometry.Neck.eventually_mem_spatialNeck_lower W' D hEnorm hsmall
      hsec.toNonnegative hc p havoid hescape'
  have hzero : |(0 : ℝ)| < epsilon⁻¹ + 1 := by
    have heps := (W 0).epsilon_pos
    rw [abs_zero]
    positivity
  filter_upwards [hlower] with i hi
  obtain ⟨s, hspos, hs⟩ := (D i).exists_pos_ray_mem_slice hc 0 hzero (hc0.symm ▸ hi)
  obtain ⟨t, htpos, ht⟩ := (D i).exists_pos_ray_mem_slice hd 0 hzero (hd0.symm ▸ hi)
  have hsCore : c s ∈ (W' i).core := by
    obtain ⟨z, hz, hzs⟩ := hs
    exact ⟨z, spatialNeckCentralDomain_subset_core epsilon (W' i).epsilon_pos hz, hzs⟩
  have htCore : d t ∈ (W' i).core := by
    obtain ⟨z, hz, hzt⟩ := ht
    exact ⟨z, spatialNeckCentralDomain_subset_core epsilon (W' i).epsilon_pos hz, hzt⟩
  exact ⟨s, t, hspos, htpos, (hcore i) ▸ hsCore, (hcore i) ▸ htCore,
    (W' i).core_dist_le hEnorm hsmall hsCore,
    (W' i).core_dist_le hEnorm hsmall htCore⟩

end DifferentialGeometry.Geometry.Neck
end

end

section
set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Neck

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]

theorem tendsto_rays_comparisonAngle_zero_of_spatialNecks
    {g : SmoothRiemannianMetric I N} {marks : ℕ → DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeck.SpatialNeckWitness g (marks i) (centers i) epsilon)
    (hEnorm : IsMetricNorm (I := I) g) (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) g)
    (p : N) (hescape : Tendsto (fun i => dist p (centers i)) atTop atTop)
    (hscaled : Tendsto (fun i => Real.sqrt (metricScalarAt (I := I) g (centers i)) *
      dist p (centers i)) atTop atTop)
    {c d : ℝ≥0 → N} (hc : Isometry c) (hd : Isometry d)
    (hc0 : c 0 = p) (hd0 : d 0 = p) :
    Tendsto (fun i => Geometry.Comparison.Toponogov.comparisonAngle
      (dist p (centers i)) (dist p (centers i))
      (dist (c (nndist p (centers i))) (d (nndist p (centers i))))) atTop (𝓝 0) := by
  let r : ℕ → ℝ≥0 := fun i => nndist p (centers i)
  let B : ℕ → ℝ := fun i => spatialNeckCoreRadiusConstant epsilon /
    Real.sqrt (metricScalarAt (I := I) g (centers i))
  have hr : ∀ᶠ i in atTop, 0 < r i := by
    filter_upwards [hescape.eventually_gt_atTop 0] with i hi
    exact hi
  have hz : ∀ᶠ i in atTop, dist p (centers i) = (r i : ℝ) :=
    Eventually.of_forall fun _ => rfl
  have hcross : ∀ᶠ i in atTop, ∃ s t : ℝ≥0,
      dist (c s) (centers i) ≤ B i ∧ dist (d t) (centers i) ≤ B i := by
    filter_upwards [eventually_rays_cross_spatialNeck_core_of_scaled_distance_tendsto_atTop
      W hEnorm hsmall hsec p hescape hscaled hc hd hc0 hd0] with i hi
    obtain ⟨s, t, hs, ht, hsc, htc, hsd, htd⟩ := hi
    exact ⟨s, t, by simpa only [dist_comm] using hsd, by simpa only [dist_comm] using htd⟩
  have hthin : Tendsto (fun i => B i / (r i : ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := spatialNeckCoreRadiusConstant epsilon)).mul
      (tendsto_inv_atTop_zero.comp hscaled)
    simpa only [B, r, coe_nndist, div_div, div_eq_mul_inv, Function.comp_apply, mul_inv_rev,
      mul_assoc, mul_comm, mul_left_comm, mul_zero, zero_mul] using hh
  exact Geometry.Comparison.Toponogov.tendsto_comparisonAngle_zero_of_rays_near_common_points
    hc hd hc0 hd0 r centers B hr hz hcross hthin

end DifferentialGeometry.Geometry.Neck
end

end

section
set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Geometry.Neck

variable {W : Type*} [MetricSpace W]

private theorem exists_endRay_subseq_of_equicontinuous {ell : ℝ} (hell : 0 < ell)
    (beta : ℕ → C(Ico 0 ell, W))
    (hequi : Equicontinuous (fun i => (beta i : Ico 0 ell → W)))
    (hcompact : ∀ s : Ico 0 ell, ∃ K : Set W, IsCompact K ∧ ∀ i, beta i s ∈ K)
    (hpair : ∀ s t : Ico 0 ell,
      Tendsto (fun i => dist (beta i s) (beta i t)) atTop (𝓝 |(s : ℝ) - t|))
    (f : W → ℝ) (hf : Continuous f)
    (hlower : ∀ (phi : ℕ → ℕ), StrictMono phi → ∀ (s : Ico 0 ell) (w : W),
      Tendsto (fun i => beta (phi i) s) atTop (𝓝 w) →
        1 ≤ f w * (ell - s) ^ 2) :
    ∃ (phi : ℕ → ℕ) (E : UniformSpace.Completion W) (a : Geometry.EndRay E),
      StrictMono phi ∧ a.length = ell ∧
      (∀ s : Ico 0 ell,
        Tendsto (fun i => beta (phi i) s) atTop (𝓝 (a.point (ell - s)))) ∧
      (∀ s ∈ Ioc 0 ell, 1 ≤ f (a.point s) * s ^ 2) ∧
      (∀ x : W, (x : UniformSpace.Completion W) ≠ E) := by
  classical
  let : LocallyCompactSpace (Ico (0 : ℝ) ell) := isLocallyClosed_Ico.locallyCompactSpace
  obtain ⟨phi, gamma, hphi, hconv⟩ :=
    DifferentialGeometry.Analysis.arzela_ascoli_subseq_tendsto_locally_uniformly_of_pointwise_compact
      beta hequi hcompact
  have heval (s : Ico 0 ell) : Tendsto (fun i => beta (phi i) s) atTop (𝓝 (gamma s)) :=
    (hconv {s} isCompact_singleton).tendsto_at (mem_singleton s)
  let b (i : ℕ) (s : ℝ) : W := if hs : s ∈ Ico 0 ell then
    beta (phi i) ⟨s, hs⟩ else beta (phi i) ⟨0, le_rfl, hell⟩
  obtain ⟨E, a, ha, haconv, halower, hmissing⟩ := DifferentialGeometry.Geometry.Metric.Convergence.exists_endRay_of_convergent_curves hell b
    (fun s hs => ⟨gamma ⟨s, hs⟩, by simpa only [b, dite_eq_left hs] using heval ⟨s, hs⟩⟩)
    (fun s hs t ht => by
      simpa only [b, dite_eq_left hs, dite_eq_left ht, Function.comp_def] using
        (hpair ⟨s, hs⟩ ⟨t, ht⟩).comp hphi.tendsto_atTop)
    f hf (fun s hs w hw => hlower phi hphi ⟨s, hs⟩ w (by simpa only [b, dite_eq_left hs] using hw))
  refine ⟨phi, E, a, hphi, ha, ?_, halower, hmissing⟩
  intro s
  have hs : ell - (s : ℝ) ∈ Ioc 0 ell :=
    ⟨sub_pos.mpr s.property.2, sub_le_self _ s.property.1⟩
  simpa only [sub_sub_cancel, b, dite_eq_left s.property] using haconv (ell - (s : ℝ)) hs

theorem exists_endRay_subseq_of_scalar_distance_lower_bound {ell : ℝ} (hell : 0 < ell)
    (beta : ℕ → C(Ico 0 ell, W))
    (hequi : Equicontinuous (fun i => (beta i : Ico 0 ell → W)))
    (hcompact : ∀ s : Ico 0 ell, ∃ K : Set W, IsCompact K ∧ ∀ i, beta i s ∈ K)
    (hpair : ∀ s t : Ico 0 ell,
      Tendsto (fun i => dist (beta i s) (beta i t)) atTop (𝓝 |(s : ℝ) - t|))
    (f : W → ℝ) (hf : Continuous f) (q r : ℕ → Ico 0 ell → ℝ)
    (hq : ∀ s : Ico 0 ell,
      Tendsto (fun i => q i s - f (beta i s)) atTop (𝓝 0))
    (hr : ∀ s : Ico 0 ell, Tendsto (fun i => r i s) atTop (𝓝 (ell - s)))
    (hlower : ∀ s : Ico 0 ell, ∀ᶠ i in atTop, 1 ≤ q i s * r i s ^ 2) :
    ∃ (phi : ℕ → ℕ) (E : UniformSpace.Completion W) (a : Geometry.EndRay E),
      StrictMono phi ∧ a.length = ell ∧
      (∀ s : Ico 0 ell,
        Tendsto (fun i => beta (phi i) s) atTop (𝓝 (a.point (ell - s)))) ∧
      (∀ s ∈ Ioc 0 ell, 1 ≤ f (a.point s) * s ^ 2) ∧
      (∀ x : W, (x : UniformSpace.Completion W) ≠ E) := by
  apply exists_endRay_subseq_of_equicontinuous hell beta hequi hcompact hpair f hf
  intro phi hphi s w hw
  have hscalar : Tendsto (fun i => q (phi i) s) atTop (𝓝 (f w)) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      ((hq s).comp hphi.tendsto_atTop).add (hf.continuousAt.tendsto.comp hw)
  have hradius := (hr s).comp hphi.tendsto_atTop
  exact ge_of_tendsto (hscalar.mul (hradius.pow 2))
    (hphi.tendsto_atTop.eventually (hlower s))

end DifferentialGeometry.Geometry.Neck
end

end

section
set_option autoImplicit false
noncomputable section

open Set
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Geodesic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem exists_minimizingArm_of_edist_ne_top (g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M)
    (hg : RiemannianMetricComplete g) {x y : M} (hxy : x ≠ y)
    (hfin : riemannianEDistOf g x y ≠ ⊤) :
    ∃ a : Topology.ThreeManifold.MinimizingArm g x, a.length = metricDistance g x y ∧ a.point a.length = y := by
  let C := connectedComponentOpen (I := CapCore.ThreeSpaceModel) x
  have hyC : y ∈ (C : Set M) := by
    apply Geometry.Metric.edistOf_ball_subset_connCompOpen g x
      ((riemannianEDistOf g x y).toReal + 1)
    change riemannianEDistOf g x y < ENNReal.ofReal _
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hfin,
      _root_.ENNReal.ofReal_one]
    exact ENNReal.lt_add_right hfin one_ne_zero
  let _ : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := CapCore.ThreeSpaceModel) x
  let _ : SigmaCompactSpace C := (isClosed_connectedComponent (x := x)).sigmaCompactSpace
  have hC := Geometry.Metric.riemannianMetricComplete_restrictOpen_connCompOpen g x hg
  let xC : C := ⟨x, mem_connectedComponent⟩
  let yC : C := ⟨y, hyC⟩
  have hne : xC ≠ yC := fun h => hxy (congrArg Subtype.val h)
  obtain ⟨a, hlen, hend⟩ := exists_minimizingArm_of_complete (g.restrictOpen C) hC xC yC hne
  have hdist : ∀ p q : C, metricDistance (g.restrictOpen C) p q = metricDistance g p q := by
    intro p q
    unfold metricDistance
    rw [Geometry.Metric.edistOf_restrictOpen_connCompOpen]
  refine ⟨{ length := a.length
            length_pos := a.length_pos
            point := fun s => (a.point s : M)
            start := by rw [a.start]
            minimizing := fun s hs t ht => by rw [← hdist]; exact a.minimizing s hs t ht },
    ?_, ?_⟩
  · change a.length = _
    rw [hlen, hdist]
  · change ((a.point a.length : C) : M) = y
    rw [hend]

omit [SigmaCompactSpace M] [T2Space M] in
private theorem chain_dist_triangle (g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M) {x y z : M}
    (hxy : riemannianEDistOf g x y ≠ ⊤) (hyz : riemannianEDistOf g y z ≠ ⊤) :
    metricDistance g x z ≤ metricDistance g x y + metricDistance g y z :=
  DifferentialGeometry.riemannianEDistOf_toReal_triangle g x y z hxy hyz

omit [SigmaCompactSpace M] [T2Space M] in
private theorem chain_dist_comm (g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M) (x y : M) :
    metricDistance g x y = metricDistance g y x := by
  unfold metricDistance
  rw [DifferentialGeometry.riemannianEDistOf_comm]

omit [SigmaCompactSpace M] [T2Space M] in
private theorem chain_edist_comm_ne_top (g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M) {x y : M}
    (h : riemannianEDistOf g x y ≠ ⊤) : riemannianEDistOf g y x ≠ ⊤ := by
  rwa [DifferentialGeometry.riemannianEDistOf_comm]

omit [SigmaCompactSpace M] [T2Space M] in
private theorem chain_edist_ne_top_trans (g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M) {x y z : M}
    (hxy : riemannianEDistOf g x y ≠ ⊤) (hyz : riemannianEDistOf g y z ≠ ⊤) :
    riemannianEDistOf g x z ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩)
    (DifferentialGeometry.riemannianEDistOf_triangle g x y z)

omit [SigmaCompactSpace M] [T2Space M] in
private theorem chain_dist_self (g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M) (x : M) :
    metricDistance g x x = 0 := by
  unfold metricDistance
  rw [DifferentialGeometry.riemannianEDistOf_self, ENNReal.toReal_zero]

private theorem exists_slice_point_on_minimizer {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M}
    (hg : RiemannianMetricComplete g) {p y : M} {S : Set M}
    (hfin : riemannianEDistOf g p y ≠ ⊤)
    (hsep : y ∉ connectedComponentIn Sᶜ p) :
    ∃ z ∈ S, riemannianEDistOf g p z ≠ ⊤ ∧ riemannianEDistOf g z y ≠ ⊤ ∧
      metricDistance g p y = metricDistance g p z + metricDistance g z y := by
  by_cases hp : p ∈ S
  · refine ⟨p, hp, ?_, hfin, by rw [chain_dist_self, zero_add]⟩
    rw [DifferentialGeometry.riemannianEDistOf_self]
    exact ENNReal.zero_ne_top
  by_cases hpy : p = y
  · exact absurd (hpy ▸ mem_connectedComponentIn hp) hsep
  obtain ⟨a, hlen, hend⟩ := exists_minimizingArm_of_edist_ne_top g hg hpy hfin
  have hmeet : ∃ s ∈ Icc 0 a.length, a.point s ∈ S := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hsub : a.point '' Icc 0 a.length ⊆ Sᶜ := by
      rintro _ ⟨s, hs, rfl⟩
      exact hno s hs
    have hpre : IsPreconnected (a.point '' Icc 0 a.length) :=
      isPreconnected_Icc.image _ (Topology.ThreeManifold.MinimizingArm.continuousOn_point a)
    have h0 : p ∈ a.point '' Icc 0 a.length := ⟨0, ⟨le_rfl, a.length_pos.le⟩, a.start⟩
    have hL : y ∈ a.point '' Icc 0 a.length := ⟨a.length, ⟨a.length_pos.le, le_rfl⟩, hend⟩
    exact hsep (hpre.subset_connectedComponentIn h0 hsub hL)
  obtain ⟨s, hs, hsS⟩ := hmeet
  have h0 : (0 : ℝ) ∈ Icc 0 a.length := ⟨le_rfl, a.length_pos.le⟩
  have hL : a.length ∈ Icc 0 a.length := ⟨a.length_pos.le, le_rfl⟩
  have e1 := Topology.ThreeManifold.MinimizingArm.edistOf_eq a h0 hs
  have e2 := Topology.ThreeManifold.MinimizingArm.edistOf_eq a hs hL
  rw [a.start] at e1
  rw [hend] at e2
  have d1 := a.minimizing 0 h0 s hs
  have d2 := a.minimizing s hs a.length hL
  rw [a.start] at d1
  rw [hend] at d2
  refine ⟨a.point s, hsS, by rw [e1]; exact ENNReal.ofReal_ne_top,
    by rw [e2]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [d1, d2, ← hlen, zero_sub, abs_neg, abs_of_nonneg hs.1,
    abs_of_nonpos (by linarith [hs.2])]
  ring

theorem metricDistance_ge_of_separating_slices {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M}
    (hg : RiemannianMetricComplete g) (c : ℕ → M) (slice : ℕ → Set M) (e : ℕ → ℝ)
    {i m : ℕ} (him : i < m) (he : ∀ k, 0 ≤ e k)
    (hmem : ∀ k, i < k → k ≤ m → c k ∈ slice k)
    (hnear : ∀ k, i < k → k ≤ m → ∀ y ∈ slice k,
      riemannianEDistOf g (c k) y ≤ ENNReal.ofReal (e k))
    (hstep : ∀ k, i ≤ k → k < m → riemannianEDistOf g (c k) (c (k + 1)) ≠ ⊤)
    (hsep : ∀ k, i < k → k < m →
      Disjoint (slice (k + 1)) (connectedComponentIn (slice k)ᶜ (c i))) :
    ∑ j ∈ Finset.Ico i m, metricDistance g (c j) (c (j + 1)) -
        2 * ∑ j ∈ Finset.Ico (i + 1) m, e j ≤ metricDistance g (c i) (c m) := by
  have hnear' : ∀ k, i < k → k ≤ m → ∀ y ∈ slice k,
      riemannianEDistOf g (c k) y ≠ ⊤ ∧ metricDistance g (c k) y ≤ e k :=
    fun k h1 h2 y hy =>
    ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hnear k h1 h2 y hy),
      ENNReal.toReal_le_of_le_ofReal (he k) (hnear k h1 h2 y hy)⟩
  have key : ∀ k, i + 1 ≤ k → k ≤ m → ∀ y ∈ slice k,
      riemannianEDistOf g (c i) y ≠ ⊤ ∧
      ∑ j ∈ Finset.Ico i k, metricDistance g (c j) (c (j + 1)) -
        2 * ∑ j ∈ Finset.Ico (i + 1) k, e j - metricDistance g (c k) y ≤
        metricDistance g (c i) y := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro hm y hy
      have h1 := hstep i le_rfl (by omega)
      obtain ⟨h2, -⟩ := hnear' (i + 1) (by omega) hm y hy
      have hiy := chain_edist_ne_top_trans g h1 h2
      refine ⟨hiy, ?_⟩
      have htri := chain_dist_triangle g hiy (chain_edist_comm_ne_top g h2)
      rw [chain_dist_comm g y] at htri
      rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, Finset.Ico_self,
        Finset.sum_empty]
      linarith
    | succ k hk ih =>
      intro hm y hy
      have hk' : i < k := by omega
      obtain ⟨hik, -⟩ := ih (by omega) (c k) (hmem k hk' (by omega))
      have hstepk := hstep k (by omega) (by omega)
      obtain ⟨hy1, hy2⟩ := hnear' (k + 1) (by omega) hm y hy
      have hiy : riemannianEDistOf g (c i) y ≠ ⊤ :=
        chain_edist_ne_top_trans g (chain_edist_ne_top_trans g hik hstepk) hy1
      have hnot : y ∉ connectedComponentIn (slice k)ᶜ (c i) := fun h =>
        Set.disjoint_left.mp (hsep k hk' (by omega)) hy h
      obtain ⟨z, hzS, hiz, hzy, hsplit⟩ := exists_slice_point_on_minimizer hg hiy hnot
      obtain ⟨-, hih⟩ := ih (by omega) z hzS
      obtain ⟨hkz, hkze⟩ := hnear' k hk' (by omega) z hzS
      have t1 := chain_dist_triangle g hkz hzy
      have t2 := chain_dist_triangle g (chain_edist_ne_top_trans g hkz hzy)
        (chain_edist_comm_ne_top g hy1)
      rw [chain_dist_comm g y (c (k + 1))] at t2
      refine ⟨hiy, ?_⟩
      rw [Finset.sum_Ico_succ_top (by omega : i ≤ k),
        Finset.sum_Ico_succ_top (by omega : i + 1 ≤ k)]
      linarith
  obtain ⟨-, h⟩ := key m (by omega) le_rfl (c m) (hmem m him le_rfl)
  rw [chain_dist_self, sub_zero] at h
  exact h

private theorem necklace_angle_cosine {u v w δ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ≤ 2 * v) (hvu : v ≤ 2 * u) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hw : (1 - δ) * (u + v) ≤ w) :
    Real.arccos (9 / 2 * δ - 1) ≤ comparisonAngle u v w := by
  unfold comparisonAngle comparisonCosine
  apply Real.arccos_le_arccos
  rw [div_le_iff₀ (by positivity)]
  have hs : 0 ≤ (1 - δ) * (u + v) := mul_nonneg (by linarith) (by linarith)
  have hw2 := mul_self_le_mul_self hs hw
  have hsq : (1 - 2 * δ) * (u + v) ^ 2 ≤ ((1 - δ) * (u + v)) * ((1 - δ) * (u + v)) := by
    nlinarith [sq_nonneg δ, sq_nonneg (u + v)]
  have hprod : 0 ≤ δ * ((2 * u - v) * (2 * v - u)) :=
    mul_nonneg hδ0 (mul_nonneg (by linarith) (by linarith))
  nlinarith

theorem exists_minimizingArms_of_neckNecklace {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M}
    (hg : RiemannianMetricComplete g) {eps L D : ℝ} (hL : 0 < L) (hLeps : L < eps⁻¹)
    (hLD : 3 * L ≤ D) (c : ℕ → M) (nk : ∀ k, SpatialNeck g eps (c k)) {i₀ m : ℕ}
    (hi₀ : i₀ ≤ m) (hstep : ∀ k < m, c (k + 1) = (nk k).map ((nk k).center, L))
    (hscalar : ∀ k ≤ m, metricScalarAt g (c i₀) ≤ 4 * metricScalarAt g (c k))
    (hsep : ∀ i k, i < k → k < m →
      Disjoint ((nk (k + 1)).map '' (univ ×ˢ ({0} : Set ℝ)))
        (connectedComponentIn ((nk k).map '' (univ ×ˢ ({0} : Set ℝ)))ᶜ (c i)))
    (hlow : D ≤ Real.sqrt (metricScalarAt g (c i₀)) * metricDistance g (c i₀) (c 0))
    (hhigh : D ≤ Real.sqrt (metricScalarAt g (c i₀)) * metricDistance g (c i₀) (c m)) :
    ∃ (arms : Fin 2 → Topology.ThreeManifold.MinimizingArm g (c i₀)) (ell : Fin 2 → ℝ),
      (∀ j, ell j ∈ Ioc 0 (arms j).length) ∧
      (∀ j, Real.sqrt (metricScalarAt g (c i₀)) * ell j ∈ Icc D (2 * D)) ∧
      Real.arccos (9 / 2 * (14 / (Real.sqrt (1 - eps) * L)) - 1) ≤
        comparisonAngle (ell 0) (ell 1)
          (metricDistance g ((arms 0).point (ell 0)) ((arms 1).point (ell 1))) := by
  classical
  have heps0 : 0 < eps := (nk 0).eps_pos
  have heps1 : eps < 1 / 11 := (nk 0).eps_small
  set sQ := Real.sqrt (metricScalarAt g (c i₀)) with hsQdef
  have hsQ : 0 < sQ := Real.sqrt_pos.mpr (nk i₀).Q_pos
  have hsm : 0 < Real.sqrt (1 - eps) := Real.sqrt_pos.mpr (by linarith only [heps1])
  have hsp : Real.sqrt (1 + eps) ≤ 3 / 2 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + eps by linarith only [heps0])
    nlinarith only [h2, heps1, Real.sqrt_nonneg (1 + eps)]
  have hD : 0 < D := by linarith only [hLD, hL]
  set δ := 14 / (Real.sqrt (1 - eps) * L) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  let ell' : ℕ → ℝ := fun k => metricDistance g (c k) (c (k + 1))
  let e : ℕ → ℝ := fun k => 7 / Real.sqrt (metricScalarAt g (c k))
  have he : ∀ k, 0 ≤ e k := fun k => div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hstepb : ∀ k < m, riemannianEDistOf g (c k) (c (k + 1)) ≠ ⊤ ∧
      Real.sqrt (1 - eps) * L / Real.sqrt (metricScalarAt g (c k)) ≤ ell' k ∧
      ell' k ≤ Real.sqrt (1 + eps) * L / Real.sqrt (metricScalarAt g (c k)) := by
    intro k hk
    simp only [ell']
    rw [hstep k hk]
    exact Geometry.Neck.SpatialNeck.metricDistance_center_axial_bounds (nk k) hL hLeps
  have hell0 : ∀ k < m, 0 ≤ ell' k := fun k _ => ENNReal.toReal_nonneg
  have heδ : ∀ k < m, 2 * e k ≤ δ * ell' k := by
    intro k hk
    have hQk := Real.sqrt_pos.mpr (nk k).Q_pos
    have h1 : δ * (Real.sqrt (1 - eps) * L / Real.sqrt (metricScalarAt g (c k))) =
        2 * e k := by
      simp only [δ, e]
      field_simp
      ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (hstepb k hk).2.1 hδ0
  have hbig : ∀ k < m, sQ * ell' k ≤ D := by
    intro k hk
    have hQk := Real.sqrt_pos.mpr (nk k).Q_pos
    have hle : sQ ≤ 2 * Real.sqrt (metricScalarAt g (c k)) := by
      have h := Real.sqrt_le_sqrt (hscalar k hk.le)
      rwa [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    have h2 := (hstepb k hk).2.2
    have h3 : sQ * ell' k ≤ 2 * Real.sqrt (metricScalarAt g (c k)) *
        (Real.sqrt (1 + eps) * L / Real.sqrt (metricScalarAt g (c k))) :=
      mul_le_mul hle h2 (hell0 k hk) (by linarith only [hQk])
    have h4 : 2 * Real.sqrt (metricScalarAt g (c k)) *
        (Real.sqrt (1 + eps) * L / Real.sqrt (metricScalarAt g (c k))) =
        2 * Real.sqrt (1 + eps) * L := by
      field_simp
    rw [h4] at h3
    nlinarith only [h3, hsp, hLD, hL]
  have hfin0 : ∀ k ≤ m, riemannianEDistOf g (c 0) (c k) ≠ ⊤ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [DifferentialGeometry.riemannianEDistOf_self]
      exact ENNReal.zero_ne_top
    | succ k ih =>
      intro hk
      exact chain_edist_ne_top_trans g (ih (by omega)) (hstepb k (by omega)).1
  have hfin : ∀ a b, a ≤ m → b ≤ m → riemannianEDistOf g (c a) (c b) ≠ ⊤ :=
    fun a b ha hb => chain_edist_ne_top_trans g (chain_edist_comm_ne_top g (hfin0 a ha))
      (hfin0 b hb)
  have hup : ∀ a b, a ≤ b → b ≤ m →
      metricDistance g (c a) (c b) ≤ ∑ j ∈ Finset.Ico a b, ell' j := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
      intro _
      rw [chain_dist_self, Finset.Ico_self, Finset.sum_empty]
    | succ b hab ih =>
      intro hb
      rw [Finset.sum_Ico_succ_top hab]
      have ht := chain_dist_triangle g (hfin a b (by omega) (by omega))
        (hstepb b (by omega)).1
      have := ih (by omega)
      linarith only [ht, this]
  have hexp : ∃ k, i₀ ≤ k ∧ k ≤ m ∧ D ≤ sQ * metricDistance g (c i₀) (c k) :=
    ⟨m, hi₀, le_rfl, hhigh⟩
  obtain ⟨kp, ⟨hkp1, hkp2, hkp3⟩, hkpmin⟩ :
      ∃ k, (i₀ ≤ k ∧ k ≤ m ∧ D ≤ sQ * metricDistance g (c i₀) (c k)) ∧
        ∀ k' < k, ¬ (i₀ ≤ k' ∧ k' ≤ m ∧ D ≤ sQ * metricDistance g (c i₀) (c k')) :=
    ⟨Nat.find hexp, Nat.find_spec hexp, fun k' hk' => Nat.find_min hexp hk'⟩
  have hkp0 : i₀ < kp := by
    rcases eq_or_lt_of_le hkp1 with h | h
    · rw [← h, chain_dist_self, mul_zero] at hkp3
      linarith only [hkp3, hD]
    · exact h
  obtain ⟨q, rfl⟩ : ∃ q, kp = q + 1 := ⟨kp - 1, by omega⟩
  have hq : sQ * metricDistance g (c i₀) (c q) < D := by
    have h := hkpmin q (by omega)
    simp only [not_and, not_le] at h
    exact h (by omega) (by omega)
  have hkpup : sQ * metricDistance g (c i₀) (c (q + 1)) ≤ 2 * D := by
    have ht := chain_dist_triangle g (hfin i₀ q hi₀ (by omega)) (hstepb q (by omega)).1
    have hb := hbig q (by omega)
    have hs := mul_le_mul_of_nonneg_left ht hsQ.le
    linarith only [hs, hq, hb]
  have hexm : ∃ j, j ≤ i₀ ∧ D ≤ sQ * metricDistance g (c i₀) (c (i₀ - j)) :=
    ⟨i₀, le_rfl, by rw [Nat.sub_self]; exact hlow⟩
  obtain ⟨jm, ⟨hjm1, hjm2⟩, hjmmin⟩ :
      ∃ j, (j ≤ i₀ ∧ D ≤ sQ * metricDistance g (c i₀) (c (i₀ - j))) ∧
        ∀ j' < j, ¬ (j' ≤ i₀ ∧ D ≤ sQ * metricDistance g (c i₀) (c (i₀ - j'))) :=
    ⟨Nat.find hexm, Nat.find_spec hexm, fun j' hj' => Nat.find_min hexm hj'⟩
  have hjm0 : jm ≠ 0 := by
    rintro rfl
    rw [Nat.sub_zero, chain_dist_self, mul_zero] at hjm2
    linarith only [hjm2, hD]
  obtain ⟨q', rfl⟩ : ∃ q', jm = q' + 1 := ⟨jm - 1, by omega⟩
  set km := i₀ - (q' + 1) with hkm
  have hkm1 : i₀ - q' = km + 1 := by omega
  have hq' : sQ * metricDistance g (c i₀) (c (km + 1)) < D := by
    have h := hjmmin q' (by omega)
    simp only [not_and, not_le] at h
    rw [← hkm1]
    exact h (by omega)
  have hkmup : sQ * metricDistance g (c i₀) (c km) ≤ 2 * D := by
    have ht := chain_dist_triangle g (hfin i₀ (km + 1) hi₀ (by omega))
      (chain_edist_comm_ne_top g (hstepb km (by omega)).1)
    rw [chain_dist_comm g (c (km + 1))] at ht
    have hb := hbig km (by omega)
    have hs := mul_le_mul_of_nonneg_left ht hsQ.le
    linarith only [hs, hq', hb]
  have hne_p : c i₀ ≠ c (q + 1) := by
    intro h
    rw [← h, chain_dist_self, mul_zero] at hkp3
    linarith only [hkp3, hD]
  have hne_m : c i₀ ≠ c km := by
    intro h
    rw [← h, chain_dist_self, mul_zero] at hjm2
    linarith only [hjm2, hD]
  obtain ⟨ap, hlenp, hendp⟩ :=
    exists_minimizingArm_of_edist_ne_top g hg hne_p (hfin i₀ (q + 1) hi₀ hkp2)
  obtain ⟨am, hlenm, hendm⟩ :=
    exists_minimizingArm_of_edist_ne_top g hg hne_m (hfin i₀ km hi₀ (by omega))
  have hlow' := metricDistance_ge_of_separating_slices hg c
    (fun k => (nk k).map '' (univ ×ˢ ({0} : Set ℝ))) e (i := km) (m := q + 1)
    (by omega) he
    (fun k _ _ => ⟨((nk k).center, 0), ⟨mem_univ _, mem_singleton 0⟩, (nk k).center_eq⟩)
    (fun k _ _ y hy => (nk k).central_sphere_subset_closedBall hy)
    (fun k _ hk => (hstepb k (by omega)).1)
    (fun k hk1 hk2 => hsep km k hk1 (by omega))
  have hsube : 2 * ∑ j ∈ Finset.Ico (km + 1) (q + 1), e j ≤
      δ * ∑ j ∈ Finset.Ico km (q + 1), ell' j := by
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ j ∈ Finset.Ico (km + 1) (q + 1), 2 * e j
        ≤ ∑ j ∈ Finset.Ico km (q + 1), 2 * e j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
            (fun j _ _ => mul_nonneg (by norm_num) (he j))
      _ ≤ ∑ j ∈ Finset.Ico km (q + 1), δ * ell' j :=
          Finset.sum_le_sum fun j hj => heδ j (by
            have := (Finset.mem_Ico.mp hj).2
            omega)
  have hsplit := Finset.sum_Ico_consecutive ell' (show km ≤ i₀ by omega)
    (show i₀ ≤ q + 1 by omega)
  have hupm := hup km i₀ (by omega) hi₀
  have hupp := hup i₀ (q + 1) (by omega) hkp2
  rw [chain_dist_comm g (c km)] at hupm
  set u := metricDistance g (c i₀) (c (q + 1)) with hu
  set v := metricDistance g (c i₀) (c km) with hv
  set w := metricDistance g (c km) (c (q + 1)) with hw
  have hT : (1 - δ) * ∑ j ∈ Finset.Ico km (q + 1), ell' j ≤ w := by
    linarith only [hlow', hsube]
  have hupos : 0 < u := by
    by_contra h
    have : u = 0 := le_antisymm (not_lt.mp h) ENNReal.toReal_nonneg
    rw [this, mul_zero] at hkp3
    linarith only [hkp3, hD]
  have hvpos : 0 < v := by
    by_contra h
    have : v = 0 := le_antisymm (not_lt.mp h) ENNReal.toReal_nonneg
    rw [this, mul_zero] at hjm2
    linarith only [hjm2, hD]
  refine ⟨![ap, am], ![ap.length, am.length], ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨ap.length_pos, le_rfl⟩
    · exact ⟨am.length_pos, le_rfl⟩
  · intro j
    fin_cases j
    · change sQ * ap.length ∈ Icc D (2 * D)
      rw [hlenp]
      exact ⟨hkp3, hkpup⟩
    · change sQ * am.length ∈ Icc D (2 * D)
      rw [hlenm]
      exact ⟨hjm2, hkmup⟩
  · change Real.arccos (9 / 2 * δ - 1) ≤ comparisonAngle ap.length am.length
      (metricDistance g (ap.point ap.length) (am.point am.length))
    rw [hendp, hendm, hlenp, hlenm, chain_dist_comm g (c (q + 1))]
    rcases le_or_gt δ 1 with hδ1 | hδ1
    · have hum : u ≤ 2 * v := by
        have : sQ * u ≤ sQ * (2 * v) := by linarith only [hkpup, hjm2]
        exact le_of_mul_le_mul_left this hsQ
      have hvm : v ≤ 2 * u := by
        have : sQ * v ≤ sQ * (2 * u) := by linarith only [hkmup, hkp3]
        exact le_of_mul_le_mul_left this hsQ
      refine necklace_angle_cosine hupos hvpos hum hvm hδ0 hδ1 ?_
      have h1 : (1 - δ) * (u + v) ≤ (1 - δ) * ∑ j ∈ Finset.Ico km (q + 1), ell' j :=
        mul_le_mul_of_nonneg_left (by linarith only [hupm, hupp, hsplit])
          (by linarith only [hδ1])
      exact h1.trans hT
    · rw [Real.arccos_eq_zero.mpr (by linarith only [hδ1])]
      exact Real.arccos_nonneg _

end DifferentialGeometry.Geometry.Neck
end

end

section
set_option autoImplicit false
noncomputable section

open Set
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Geodesic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

private theorem toReal_bounds_of_ofReal_mul {E : ℝ≥0∞} {c lo hi : ℝ} (hc : 0 < c)
    (hhi : 0 ≤ hi) (h1 : ENNReal.ofReal lo ≤ ENNReal.ofReal c * E)
    (h2 : ENNReal.ofReal c * E ≤ ENNReal.ofReal hi) :
    E ≠ ⊤ ∧ lo ≤ c * E.toReal ∧ c * E.toReal ≤ hi := by
  have hfin : ENNReal.ofReal c * E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  have e : (ENNReal.ofReal c * E).toReal = c * E.toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  refine ⟨fun hE => ?_, ?_, ?_⟩
  · rw [hE, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hfin
    exact hfin rfl
  · rw [← e]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1
  · rw [← e]
    exact ENNReal.toReal_le_of_le_ofReal hhi h2

omit [SigmaCompactSpace M] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.axial_metricDistance_bounds {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M} {eps : ℝ}
    {x : M} (nk : SpatialNeck g eps x) (z : Sphere 2) {H : ℝ} (hH : 0 < H)
    (hHeps : 6 * H < eps⁻¹) {a b : ℝ} (ha : |a| ≤ H) (hb : |b| ≤ H) :
    riemannianEDistOf g (nk.map (z, a)) (nk.map (z, b)) ≠ ⊤ ∧
      Real.sqrt (1 - eps) * |a - b| ≤
        Real.sqrt (metricScalarAt g x) * metricDistance g (nk.map (z, a)) (nk.map (z, b)) ∧
      Real.sqrt (metricScalarAt g x) * metricDistance g (nk.map (z, a)) (nk.map (z, b)) ≤
        Real.sqrt (1 + eps) * |a - b| := by
  have heps0 : 0 ≤ eps := nk.eps_pos.le
  have heps1 : eps < 1 := by linarith [nk.eps_small]
  have hR : 0 < 6 * H := by linarith
  have hslab : riemannianClosedBallOf (nk.cylinder.metric 0) ((z, 0) : Cylinder) (6 * H) ⊆
      (univ : Set (Sphere 2)) ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    intro y hy
    have h1 := (nk.cylinder.closedBall_subset_slab ((z, 0) : Cylinder) hR.le hy).2
    have h2 : ((z, 0) : Cylinder).2 = 0 := rfl
    exact ⟨mem_univ _, by constructor <;> linarith [h1.1, h1.2]⟩
  have hequiv : ∀ y ∈ riemannianClosedBallOf (nk.cylinder.metric 0) ((z, 0) : Cylinder) (6 * H),
      ∀ v : TangentSpace Geometry.Neck.CylinderModel y,
      (1 - eps) * (nk.cylinder.metric 0).inner y v v ≤
          (DifferentialGeometry.scaleMetric (metricScalarAt g x) nk.Q_pos g).inner (nk.map y)
            (mfderiv Geometry.Neck.CylinderModel CapCore.ThreeSpaceModel (nk.map : Cylinder → M) y v)
            (mfderiv Geometry.Neck.CylinderModel CapCore.ThreeSpaceModel (nk.map : Cylinder → M) y v) ∧
        (DifferentialGeometry.scaleMetric (metricScalarAt g x) nk.Q_pos g).inner (nk.map y)
            (mfderiv Geometry.Neck.CylinderModel CapCore.ThreeSpaceModel (nk.map : Cylinder → M) y v)
            (mfderiv Geometry.Neck.CylinderModel CapCore.ThreeSpaceModel (nk.map : Cylinder → M) y v) ≤
          (1 + eps) * (nk.cylinder.metric 0).inner y v v := by
    intro y hy v
    have hyU := hslab hy
    have heq := nk.comparison.pullback_eq 0 y hyU (fun _ => v)
    have hcmp := nk.comparison.equivalence 0 rfl y hyU v
    refine ⟨?_, ?_⟩
    · have h1 := hcmp.1
      rwa [heq] at h1
    · have h2 := hcmp.2
      rwa [heq] at h2
  have hroom : Real.sqrt (1 + eps) * (3 * H) < Real.sqrt (1 - eps) * (6 * H) := by
    have hp := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + eps by linarith)
    have hm := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - eps by linarith)
    have hs : Real.sqrt (1 + eps) < 2 * Real.sqrt (1 - eps) := by
      nlinarith [Real.sqrt_nonneg (1 + eps), Real.sqrt_nonneg (1 - eps), nk.eps_small]
    nlinarith
  have hball : ∀ c : ℝ, |c| ≤ H →
      ((z, c) : Cylinder) ∈
        riemannianClosedBallOf (nk.cylinder.metric 0) ((z, 0) : Cylinder) H := by
    intro c hc
    change riemannianEDistOf (nk.cylinder.metric 0) ((z, 0) : Cylinder) (z, c) ≤ ENNReal.ofReal H
    refine (nk.cylinder.axial_edist_le z 0 c).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [zero_sub, abs_neg] using hc
  obtain ⟨hlo, hhi⟩ := Geometry.Comparison.crossModel_edist_transfer (nk.cylinder.metric 0)
    (DifferentialGeometry.scaleMetric (metricScalarAt g x) nk.Q_pos g) nk.map ((z, 0) : Cylinder)
    hR heps0 heps1 hH.le (nk.cylinder.isCompact_closedBall _ hR.le) (hslab.trans nk.domain)
    hequiv hroom (z, a) (hball a ha) (z, b) (hball b hb)
  have hcyl : riemannianEDistOf (nk.cylinder.metric 0) ((z, a) : Cylinder) (z, b) =
      ENNReal.ofReal |a - b| :=
    le_antisymm (nk.cylinder.axial_edist_le z a b) (nk.cylinder.height_edist_le (z, a) (z, b))
  rw [hcyl, edistOf_scale, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hlo
  rw [hcyl, edistOf_scale, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hhi
  exact toReal_bounds_of_ofReal_mul (Real.sqrt_pos.mpr nk.Q_pos) (by positivity) hlo hhi

private theorem axial_scaled_length_bounds {eps D v : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1 / 11) (hD : 0 < D)
    (hlo : Real.sqrt (1 - eps) * (3 * D / 2) ≤ v)
    (hhi : v ≤ Real.sqrt (1 + eps) * (3 * D / 2)) :
    v ∈ Icc D (2 * D) := by
  have hsm2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - eps by linarith only [heps1])
  have hsp2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + eps by linarith only [heps0])
  have hsm0 := Real.sqrt_nonneg (1 - eps)
  have hsp0 := Real.sqrt_nonneg (1 + eps)
  have hsmlo : 2 / 3 ≤ Real.sqrt (1 - eps) := by
    nlinarith only [hsm2, hsm0, heps1]
  have hsphi : Real.sqrt (1 + eps) ≤ 4 / 3 := by
    nlinarith only [hsp2, hsp0, heps1]
  constructor
  · calc D = (2 / 3) * (3 * D / 2) := by ring
      _ ≤ Real.sqrt (1 - eps) * (3 * D / 2) :=
        mul_le_mul_of_nonneg_right hsmlo (by positivity)
      _ ≤ v := hlo
  · calc v ≤ Real.sqrt (1 + eps) * (3 * D / 2) := hhi
      _ ≤ (4 / 3) * (3 * D / 2) :=
        mul_le_mul_of_nonneg_right hsphi (by positivity)
      _ = 2 * D := by ring

private theorem axial_comparisonAngle_lower_bound {eps H a b c : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1 / 11) (hH : 0 < H)
    (ha : 0 < a) (hb : 0 < b)
    (hhi0 : a ≤ Real.sqrt (1 + eps) * H)
    (hhi1 : b ≤ Real.sqrt (1 + eps) * H)
    (hlo2 : Real.sqrt (1 - eps) * (2 * H) ≤ c) :
    Real.arccos ((3 * eps - 1) / (1 + eps)) ≤ comparisonAngle a b c := by
  have hsm2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - eps by linarith only [heps1])
  have hsp2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + eps by linarith only [heps0])
  unfold comparisonAngle comparisonCosine
  apply Real.arccos_le_arccos
  have ep : Real.sqrt (1 + eps) * H * (Real.sqrt (1 + eps) * H) = (1 + eps) * H ^ 2 := by
    rw [show Real.sqrt (1 + eps) * H * (Real.sqrt (1 + eps) * H) =
      Real.sqrt (1 + eps) ^ 2 * H ^ 2 by ring, hsp2]
  have em : Real.sqrt (1 - eps) * (2 * H) * (Real.sqrt (1 - eps) * (2 * H)) =
      4 * (1 - eps) * H ^ 2 := by
    rw [show Real.sqrt (1 - eps) * (2 * H) * (Real.sqrt (1 - eps) * (2 * H)) =
      4 * Real.sqrt (1 - eps) ^ 2 * H ^ 2 by ring, hsm2]
  have ha_sq : a ^ 2 ≤ (1 + eps) * H ^ 2 := by
    have h := mul_self_le_mul_self ha.le hhi0
    rw [ep] at h
    simpa only [pow_two] using h
  have hb_sq : b ^ 2 ≤ (1 + eps) * H ^ 2 := by
    have h := mul_self_le_mul_self hb.le hhi1
    rw [ep] at h
    simpa only [pow_two] using h
  have hc_sq : 4 * (1 - eps) * H ^ 2 ≤ c ^ 2 := by
    have h := mul_self_le_mul_self (by positivity) hlo2
    rw [em] at h
    simpa only [pow_two] using h
  have hab : a * b ≤ (1 + eps) * H ^ 2 := by
    have h := mul_le_mul hhi0 hhi1 hb.le (by positivity)
    rwa [ep] at h
  rw [div_le_div_iff₀ (by positivity) (by linarith only [heps0])]
  have hA : (a ^ 2 + b ^ 2 - c ^ 2) * (1 + eps) ≤
      (2 * (1 + eps) * H ^ 2 - 4 * (1 - eps) * H ^ 2) * (1 + eps) :=
    mul_le_mul_of_nonneg_right (by linarith only [ha_sq, hb_sq, hc_sq])
      (by linarith only [heps0])
  have hB : (3 * eps - 1) * (2 * ((1 + eps) * H ^ 2)) ≤ (3 * eps - 1) * (2 * (a * b)) :=
    mul_le_mul_of_nonpos_left (by linarith only [hab]) (by linarith only [heps1])
  calc (a ^ 2 + b ^ 2 - c ^ 2) * (1 + eps)
      ≤ (2 * (1 + eps) * H ^ 2 - 4 * (1 - eps) * H ^ 2) * (1 + eps) := hA
    _ = (3 * eps - 1) * (2 * ((1 + eps) * H ^ 2)) := by ring
    _ ≤ (3 * eps - 1) * (2 * (a * b)) := hB
    _ = (3 * eps - 1) * (2 * a * b) := by ring

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_axial_minimizingArms {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M}
    (hg : RiemannianMetricComplete g) {eps : ℝ} {x : M} (nk : SpatialNeck g eps x)
    {D : ℝ} (hD : 0 < D) (hDeps : 9 * D < eps⁻¹) :
    ∃ (arms : Fin 2 → Topology.ThreeManifold.MinimizingArm g x) (ell : Fin 2 → ℝ),
      (∀ j, ell j ∈ Ioc 0 (arms j).length) ∧
      (∀ j, Real.sqrt (metricScalarAt g x) * ell j ∈ Icc D (2 * D)) ∧
      Real.arccos ((3 * eps - 1) / (1 + eps)) ≤ comparisonAngle (ell 0) (ell 1)
        (metricDistance g ((arms 0).point (ell 0)) ((arms 1).point (ell 1))) := by
  have heps0 : 0 < eps := nk.eps_pos
  have heps1 : eps < 1 / 11 := nk.eps_small
  have hH : 0 < 3 * D / 2 := by positivity
  have hHeps : 6 * (3 * D / 2) < eps⁻¹ := by linarith only [hDeps]
  have hsQ : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr nk.Q_pos
  let hgt : Fin 2 → ℝ := ![3 * D / 2, -(3 * D / 2)]
  have habs : ∀ j, |hgt j| = 3 * D / 2 := by
    intro j
    fin_cases j <;> simp [hgt, abs_of_pos hH]
  have habs0 : ∀ j, |0 - hgt j| = 3 * D / 2 := by
    intro j
    rw [zero_sub, abs_neg, habs]
  have hne : ∀ j, hgt j ≠ 0 := by
    intro j h
    have := habs j
    rw [h, abs_zero] at this
    linarith only [this, hH]
  have hbd := fun a b (ha : |a| ≤ 3 * D / 2) (hb : |b| ≤ 3 * D / 2) =>
    Geometry.Neck.SpatialNeck.axial_metricDistance_bounds nk nk.center hH hHeps ha hb
  have hsrc : ∀ c : ℝ, |c| ≤ 3 * D / 2 → ((nk.center, c) : Cylinder) ∈ nk.map.source := by
    intro c hc
    refine nk.domain ⟨mem_univ _, abs_lt.mp (lt_of_le_of_lt hc ?_)⟩
    linarith only [hH, hHeps]
  have hzero : |(0 : ℝ)| ≤ 3 * D / 2 := by rw [abs_zero]; exact hH.le
  have harm : ∀ j, ∃ a : Topology.ThreeManifold.MinimizingArm g x,
      a.length = metricDistance g x (nk.map (nk.center, hgt j)) ∧
        a.point a.length = nk.map (nk.center, hgt j) := by
    intro j
    have hxy : x ≠ nk.map (nk.center, hgt j) := by
      intro h
      have h0 : nk.map (nk.center, 0) = nk.map (nk.center, hgt j) := nk.center_eq.trans h
      have h1 := nk.map.left_inv' (hsrc 0 hzero)
      have h2 := nk.map.left_inv' (hsrc (hgt j) (habs j).le)
      rw [h0] at h1
      have h3 := h1.symm.trans h2
      exact hne j (congrArg Prod.snd h3).symm
    have hfin := (hbd 0 (hgt j) hzero (habs j).le).1
    rw [nk.center_eq] at hfin
    exact exists_minimizingArm_of_edist_ne_top g hg hxy hfin
  choose arms hlen hend using harm
  refine ⟨arms, fun j => (arms j).length, fun j => ⟨(arms j).length_pos, le_rfl⟩, ?_, ?_⟩
  · intro j
    obtain ⟨-, hlo, hhi⟩ := hbd 0 (hgt j) hzero (habs j).le
    rw [nk.center_eq, habs0] at hlo hhi
    change Real.sqrt (metricScalarAt g x) * (arms j).length ∈ Icc D (2 * D)
    rw [hlen j]
    exact axial_scaled_length_bounds heps0 heps1 hD hlo hhi
  · change Real.arccos ((3 * eps - 1) / (1 + eps)) ≤ comparisonAngle (arms 0).length
      (arms 1).length (metricDistance g ((arms 0).point (arms 0).length)
        ((arms 1).point (arms 1).length))
    rw [hend 0, hend 1, ← comparisonAngle_scale _ _ _ hsQ]
    obtain ⟨-, hlo0, hhi0⟩ := hbd 0 (hgt 0) hzero (habs 0).le
    obtain ⟨-, hlo1, hhi1⟩ := hbd 0 (hgt 1) hzero (habs 1).le
    obtain ⟨-, hlo2, -⟩ := hbd (hgt 0) (hgt 1) (habs 0).le (habs 1).le
    rw [nk.center_eq, habs0] at hlo0 hhi0 hlo1 hhi1
    rw [← hlen 0] at hlo0 hhi0
    rw [← hlen 1] at hlo1 hhi1
    have h01 : |hgt 0 - hgt 1| = 2 * (3 * D / 2) := by
      simp only [hgt, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [sub_neg_eq_add, abs_of_pos (by positivity)]
      ring
    rw [h01] at hlo2
    exact axial_comparisonAngle_lower_bound heps0 heps1 hH
      (mul_pos hsQ (arms 0).length_pos) (mul_pos hsQ (arms 1).length_pos) hhi0 hhi1 hlo2

end DifferentialGeometry.Geometry.Neck
end

end
