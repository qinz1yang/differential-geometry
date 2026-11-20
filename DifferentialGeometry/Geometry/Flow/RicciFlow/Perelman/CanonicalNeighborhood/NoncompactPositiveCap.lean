module

public import DifferentialGeometry.Geometry.Comparison.HopfRinow.MinimizingRay
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckCapPlacement
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.EscapingStrongNecks
public import DifferentialGeometry.Geometry.Metric.Distance.Boundary
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapCollarBuffer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.LocalCapCanonicalWitness

@[expose] public section

section NoncompactPositiveCap

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.SphereSeparation (axialZero)
open KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_localCap_at_base_of_noncompact_ancient_positive
    (F : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hnoncompact : NoncompactSpace F.M)
    (hsec : HasPositiveSectionalCurvature (F.S.base.metric 0)) (p : F.M)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1 / 11)
    (K : Set F.M) (hK : IsCompact K) :
    ∃ (mark : SpatialNeckSphere) (v : F.M) (strong : StrongNeckWitness F.S mark v 0 epsilon)
      (nk : StrongNeck F.S epsilon v 0),
      nk.map.source = spatialNeckBuffer epsilon ∧ nk.map.target = range strong.embedding ∧
      nk.center = mark ∧ (∀ z : spatialNeckBuffer epsilon, nk.map z.val = strong.embedding z) ∧
      ∃ (neck : StrongNeck F.S epsilon v 0) (U : Set F.M) (cap : LocalCap F.S epsilon p 0 U),
        (neck = nk ∨ neck = nk.axialReflection) ∧ K ⊆ interior cap.core.carrier ∧
        U = cap.core.carrier ∪ neck.map '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
        cap.tube = neck.map '' (univ ×ˢ Icc (0 : ℝ) 1) ∧ cap.tubeMap = neck.map ∧
        ∃ j : Fin cap.chain.count, cap.chain.centers j = v ∧ HEq (cap.chain.necks j) neck ∧
          cap.chain.lo j = 0 ∧ cap.chain.hi j = 1 ∧ v ∈ cap.tube := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : ConnectedSpace F.M := hF.connected
  let _ : NoncompactSpace F.M := hnoncompact
  let g := F.S.base.metric 0
  have hcomplete : RiemannianMetricComplete (I := Topology.Manifold.ThreeSpaceModel) g := ⟨hF.complete 0 (by simp)⟩
  let _ : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace Topology.Manifold.ThreeSpaceModel F.M
  let _ : T3Space F.M := inferInstance
  let _ : RiemannianBundle (fun z : F.M => TangentSpace Topology.Manifold.ThreeSpaceModel z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ThreeSpace (fun z : F.M => TangentSpace Topology.Manifold.ThreeSpaceModel z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let _ : EMetricSpace F.M := EMetricSpace.ofRiemannianMetric Topology.Manifold.ThreeSpaceModel F.M
  let _ : CompleteSpace F.M := hcomplete.complete
  have hEnorm : IsMetricNorm g := fun z v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g z v
  let _ : MetricSpace F.M := HopfRinow.riemMetricSpace (I := Topology.Manifold.ThreeSpaceModel) (M := F.M)
  let _ : IsRiemannianManifold Topology.Manifold.ThreeSpaceModel F.M := ⟨fun z w => by
    rw [edist_dist, HopfRinow.riemMetric_dist_eq (I := Topology.Manifold.ThreeSpaceModel)]
    exact ENNReal.ofReal_toReal (Exponential.riemannianEDist_ne_top z w)⟩
  obtain ⟨_soul, psi, _hsoul⟩ := Geometry.Topology.exists_diffeomorph_euclidean_three_of_positiveSectionalCurvature
    g hEnorm hsec (by simp [ThreeSpace])
  obtain ⟨mark, centers, strong, spatial, hsphere, hcores, hescape, _hscaled⟩ :=
    ancient_kappa_three_exists_disjoint_escaping_neckWitnesses_of_diffeomorph_euclidean F hF ⟨psi⟩ p
      hepsilon (hepsilonSmall.trans (by norm_num)) spatialNeckControlEpsilon_pos le_rfl
  have hescapeDist : Tendsto (fun i => dist (centers i) p) atTop atTop := by
    have heq (i : ℕ) : dist (centers i) p = (riemannianEDistOf g p (centers i)).toReal := by
      rw [dist_comm, HopfRinow.riemMetric_dist_eq (I := Topology.Manifold.ThreeSpaceModel), riemannianEDistOf_eq_riemannianEDist g hEnorm]
    simpa only [heq] using hescape
  have hescape' : Tendsto centers atTop (cocompact F.M) :=
    tendsto_cocompact_of_tendsto_dist_comp_atTop p hescapeDist
  obtain ⟨c, hc, _hc0⟩ := exists_isometric_ray g hEnorm p
  obtain ⟨i, nk, hsrc, htgt, hcenter, hmap, _hcentral, neck, U, cap, hneck, hinside,
      _hcore, hU, htube, hcapmap, hchain⟩ := exists_localCap_of_disjoint_escaping_neckWitnesses
    strong spatial hsphere hEnorm le_rfl hepsilonSmall hsec hc hcores hescape' psi p K hK
  exact ⟨mark, centers i, strong i, nk, hsrc, htgt, hcenter, hmap, neck, U, cap,
    hneck, hinside, hU, htube, hcapmap, hchain⟩

theorem exists_deep_localCap_at_base_of_noncompact_ancient_positive
    (F : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hnoncompact : NoncompactSpace F.M)
    (hsec : HasPositiveSectionalCurvature (F.S.base.metric 0)) (p : F.M)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1 / 11)
    (H : ℝ) :
    ∃ (mark : SpatialNeckSphere) (v : F.M) (strong : StrongNeckWitness F.S mark v 0 epsilon)
      (nk : StrongNeck F.S epsilon v 0),
      nk.map.source = spatialNeckBuffer epsilon ∧ nk.map.target = range strong.embedding ∧
      nk.center = mark ∧ (∀ z : spatialNeckBuffer epsilon, nk.map z.val = strong.embedding z) ∧
      ∃ (neck : StrongNeck F.S epsilon v 0) (U : Set F.M) (cap : LocalCap F.S epsilon p 0 U),
        (neck = nk ∨ neck = nk.axialReflection) ∧ (∀ y ∈ cap.tube, H / Real.sqrt (F.S.scalar 0 p) ≤ Metric.metricDistance (F.S.base.metric 0) p y) ∧
        U = cap.core.carrier ∪ neck.map '' (univ ×ˢ Icc (0 : ℝ) 1) ∧
        cap.tube = neck.map '' (univ ×ˢ Icc (0 : ℝ) 1) ∧ cap.tubeMap = neck.map ∧
        ∃ j : Fin cap.chain.count, cap.chain.centers j = v ∧ HEq (cap.chain.necks j) neck ∧
          cap.chain.lo j = 0 ∧ cap.chain.hi j = 1 ∧ v ∈ cap.tube := by
  let _ : ConnectedSpace F.M := hF.connected
  have hcomplete : RiemannianMetricComplete (F.S.base.metric 0) := ⟨hF.complete 0 (by simp)⟩
  let R := H / Real.sqrt (F.S.scalar 0 p)
  let K := riemannianClosedBallOf (F.S.base.metric 0) p R
  have hK : IsCompact K := hcomplete.closedEBall_isCompact p R
  obtain ⟨mark, v, strong, nk, hsrc, htgt, hcenter, hmap, neck, U, cap, hneck,
    hinside, hU, htube, hcapmap, hchain⟩ := exists_localCap_at_base_of_noncompact_ancient_positive
      F hF hnoncompact hsec p hepsilon hepsilonSmall K hK
  have hdepth := cap.tube_depth_of_ball_subset_core_interior (F.S.base.metric 0)
    (fun y hy => hinside (show y ∈ K from
      (show riemannianEDistOf (F.S.base.metric 0) p y < ENNReal.ofReal R from hy).le))
  exact ⟨mark, v, strong, nk, hsrc, htgt, hcenter, hmap, neck, U, cap, hneck,
    hdepth, hU, htube, hcapmap, hchain⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.SphereSeparation (axialZero)
open KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_localCap_ball_sandwich_of_noncompact_ancient_positive
    (F : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hnoncompact : NoncompactSpace F.M)
    (hsec : HasPositiveSectionalCurvature (F.S.base.metric 0)) (p : F.M)
    {alpha : ℝ} (ha : 0 < alpha) (H : ℝ) :
    ∃ eps : ℝ, 0 < eps ∧ eps < alpha ∧
      ∃ (mark : SpatialNeckSphere) (v : F.M) (strong : StrongNeckWitness F.S mark v 0 eps)
        (nk : StrongNeck F.S eps v 0),
        nk.map.source = spatialNeckBuffer eps ∧ nk.map.target = range strong.embedding ∧
        nk.center = mark ∧ (∀ z : spatialNeckBuffer eps, nk.map z.val = strong.embedding z) ∧
        ∃ (neck : StrongNeck F.S eps v 0) (U : Set F.M) (cap : LocalCap F.S eps p 0 U) (r : ℝ),
          (neck = nk ∨ neck = nk.axialReflection) ∧
          (Real.sqrt (F.S.scalar 0 p))⁻¹ ≤ r ∧
          riemannianBallOf (F.S.base.metric 0) p r ⊆ U ∧
          U ⊆ riemannianBallOf (F.S.base.metric 0) p (2 * r) ∧
          (∀ y ∈ cap.tube, max 10000 H / Real.sqrt (F.S.scalar 0 p) ≤ Metric.metricDistance (F.S.base.metric 0) p y) ∧
          cap.tubeMap = neck.map ∧ cap.chain.count = 1 ∧
          (∀ j : Fin cap.chain.count, cap.chain.centers j = v ∧ HEq (cap.chain.necks j) neck ∧
            cap.chain.lo j = 0 ∧ cap.chain.hi j = 1) ∧ v ∈ cap.tube := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : ConnectedSpace F.M := hF.connected
  let _ : NoncompactSpace F.M := hnoncompact
  let g := F.S.base.metric 0
  have hcomplete : RiemannianMetricComplete (I := Topology.Manifold.ThreeSpaceModel) g := ⟨hF.complete 0 (by simp)⟩
  let _ : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace Topology.Manifold.ThreeSpaceModel F.M
  let _ : T3Space F.M := inferInstance
  let _ : RiemannianBundle (fun z : F.M => TangentSpace Topology.Manifold.ThreeSpaceModel z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ThreeSpace (fun z : F.M => TangentSpace Topology.Manifold.ThreeSpaceModel z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let _ : EMetricSpace F.M := EMetricSpace.ofRiemannianMetric Topology.Manifold.ThreeSpaceModel F.M
  let _ : CompleteSpace F.M := hcomplete.complete
  have hEnorm : IsMetricNorm g := fun z v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g z v
  let _ : MetricSpace F.M := HopfRinow.riemMetricSpace (I := Topology.Manifold.ThreeSpaceModel) (M := F.M)
  let _ : IsRiemannianManifold Topology.Manifold.ThreeSpaceModel F.M := ⟨fun z w => by
    rw [edist_dist, HopfRinow.riemMetric_dist_eq (I := Topology.Manifold.ThreeSpaceModel)]
    exact ENNReal.ofReal_toReal (Exponential.riemannianEDist_ne_top z w)⟩
  obtain ⟨_soul, psi, _hsoul⟩ := Geometry.Topology.exists_diffeomorph_euclidean_three_of_positiveSectionalCurvature
    g hEnorm hsec (by simp [ThreeSpace])
  have hintrinsic (x y : F.M) : dist x y = Metric.metricDistance (F.S.base.metric 0) x y := by
    rw [HopfRinow.riemMetric_dist_eq (I := Topology.Manifold.ThreeSpaceModel), Metric.metricDistance, riemannianEDistOf_eq_riemannianEDist g hEnorm]
  obtain ⟨eta0, Cout, heta0, hCout, houter⟩ := exists_localCapOfCompactSide_outer_radius.{u}
  obtain ⟨Cd, hCd, hdiam⟩ := metricDistance_core_le_of_neckCoreDiameterBound.{u} neckCoreDiameterBound_holds
  let eps := min (alpha / 2) (min eta0 (1 / 44 : ℝ))
  have heps : 0 < eps := lt_min (by positivity) (lt_min heta0 (by norm_num))
  have hepsa : eps < alpha := (min_le_left _ _).trans_lt (by linarith only [ha])
  have heps0 : eps ≤ eta0 := (min_le_right _ _).trans (min_le_left _ _)
  have hepsSmall : eps < 1 / 11 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨mark, centers, strong, spatial, hsphere, hcores, hescape, hscaled⟩ :=
    ancient_kappa_three_exists_disjoint_escaping_neckWitnesses_of_diffeomorph_euclidean F hF ⟨psi⟩ p
      heps (hepsSmall.trans (by norm_num)) spatialNeckControlEpsilon_pos le_rfl
  have hescapeDist : Tendsto (fun i => dist p (centers i)) atTop atTop := by
    simpa only [hintrinsic, Metric.metricDistance] using hescape
  have hscaledDist : Tendsto (fun i => Real.sqrt (F.S.scalar 0 (centers i)) * dist p (centers i)) atTop atTop := by
    simpa only [hintrinsic, Metric.metricDistance] using hscaled
  have hescape' : Tendsto centers atTop (cocompact F.M) :=
    tendsto_cocompact_of_tendsto_dist_comp_atTop p (by simpa only [dist_comm] using hescapeDist)
  obtain ⟨c, hc, hc0⟩ := exists_isometric_ray g hEnorm p
  let diamB := Metric.diam {x : F.M | Geometry.Topology.busemann c x ≤ 0}
  have hdiamB : 0 ≤ diamB := Metric.diam_nonneg
  let R := max 10000 H / Real.sqrt (F.S.scalar 0 p)
  have hQp : 0 < F.S.scalar 0 p := ancientKappa_scalar_pos F hF le_rfl p
  have hRp : 0 < R := div_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (Real.sqrt_pos.mpr hQp)
  have hRroot : (Real.sqrt (F.S.scalar 0 p))⁻¹ ≤ R := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith only [le_max_left (10000 : ℝ) H]) (Real.sqrt_nonneg _)
  have hfar := hescapeDist.eventually_gt_atTop (16 * (diamB + R))
  have hscaleFar := hscaledDist.eventually_gt_atTop (16 * (Cout + Cd))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hfar.and hscaleFar)
  let tail : ℕ → ℕ := fun i => N + i
  have htail : StrictMono tail := fun i j hij => Nat.add_lt_add_left hij N
  obtain ⟨i, nk, hsrc, htgt, hcenter, hmap, _hcentral, neck, hneck, ho, hinside⟩ :=
    exists_oriented_strongNeck_of_disjoint_escaping_neckWitnesses
      (fun i => strong (tail i)) (fun i => spatial (tail i)) (fun i => hsphere (tail i))
      hEnorm le_rfl hepsSmall hsec hc
      (fun i j hij => hcores (fun h => hij (htail.injective h)))
      (hescape'.comp htail.tendsto_atTop) psi p ∅ isCompact_empty
  have hp : p ∈ (neck.bicollarSides psi (axialZero (inv_pos.mpr neck.eps_pos))).compactSide := hinside (mem_insert p ∅)
  obtain ⟨core⟩ := neck.nonempty_capCore_compactSide psi (axialZero (inv_pos.mpr neck.eps_pos))
  let cap := neck.localCapOfCompactSide psi ho core p hp
  let U := cap.core.carrier ∪ cap.tube
  let l := dist p (centers (tail i))
  let qroot := Real.sqrt (F.S.scalar 0 (centers (tail i)))
  have hqroot : 0 < qroot := Real.sqrt_pos.mpr neck.Q_pos
  have hl : 16 * (diamB + R) < l := (hN (tail i) (Nat.le_add_right N i)).1
  have hl0 : 0 < l := by linarith only [hl, hdiamB, hRp]
  have hsl : 16 * (Cout + Cd) < qroot * l := (hN (tail i) (Nat.le_add_right N i)).2
  have hCsmall : Cout / qroot < l / 16 := (div_lt_iff₀ hqroot).mpr (by nlinarith only [hsl, hCd])
  have hCdsmall : Cd / qroot < l / 16 := (div_lt_iff₀ hqroot).mpr (by nlinarith only [hsl, hCout])
  have hBsmall : diamB < l / 16 := by linarith only [hl, hRp]
  let r := (3 / 4 : ℝ) * l
  have hrpos : 0 < r := by dsimp only [r]; positivity
  have hrR : R ≤ r := by dsimp only [r]; linarith only [hl, hdiamB, hl0]
  have hfront (y : F.M) (hy : y ∈ frontier cap.core.carrier) : r ≤ Metric.metricDistance (F.S.base.metric 0) p y := by
    have hy0 : y ∈ neck.map '' (univ ×ˢ ({0} : Set ℝ)) := cap.inner_boundary.symm ▸ hy
    have hycore : y ∈ neck.map '' (univ ×ˢ Icc (-10 : ℝ) 10) := by
      obtain ⟨z, hz, rfl⟩ := hy0
      refine ⟨z, ⟨hz.1, ?_⟩, rfl⟩
      have hz0 : z.2 = 0 := hz.2
      rw [hz0]
      norm_num
    have hvcore : centers (tail i) ∈ neck.map '' (univ ×ˢ Icc (-10 : ℝ) 10) :=
      ⟨(neck.center, 0), ⟨mem_univ _, by norm_num⟩, neck.center_eq⟩
    have hh := hdiam F.M ancientTimeInterval F.S eps (centers (tail i)) 0 neck y hycore (centers (tail i)) hvcore
    rw [← hintrinsic] at hh
    have htri := dist_triangle p y (centers (tail i))
    rw [← hintrinsic]
    change dist y (centers (tail i)) ≤ Cd / qroot at hh
    change l ≤ dist p y + dist y (centers (tail i)) at htri
    dsimp only [r]
    linarith only [hh, htri, hCdsmall, hl0]
  have hballcore : riemannianBallOf (F.S.base.metric 0) p r ⊆ interior cap.core.carrier :=
    Geometry.Metric.riemannianEDistOf_ball_subset_of_le_frontier_distance (F.S.base.metric 0) cap.center_inside
      (fun y hy => (ENNReal.ofReal_le_iff_le_toReal (riemannianEDistOf_ne_top (F.S.base.metric 0) p y)).mpr (hfront y hy))
  have hdepth := cap.tube_depth_of_ball_subset_core_interior (F.S.base.metric 0) hballcore
  have hout := (houter F.M ancientTimeInterval F.S eps 0 (centers (tail i)) neck psi ho core p hp
    heps0 hintrinsic hsec.toNonnegative c hc hc0).2
  have houterball : U ⊆ riemannianBallOf (F.S.base.metric 0) p (2 * r) := by
    intro y hy
    have hh := hout y hy
    change dist p y ≤ l + Cout / qroot + diamB at hh
    have hlt : Metric.metricDistance (F.S.base.metric 0) p y < 2 * r := by
      rw [← hintrinsic]
      dsimp only [r]
      linarith only [hh, hCsmall, hBsmall, hl0]
    change riemannianEDistOf (F.S.base.metric 0) p y < ENNReal.ofReal (2 * r)
    rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (F.S.base.metric 0) p y)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * r)).mpr hlt
  have hcapdata := neck.localCapOfCompactSide_selected_neck psi ho core p hp
  exact ⟨eps, heps, hepsa, mark, centers (tail i), strong (tail i), nk, hsrc, htgt, hcenter, hmap,
    neck, U, cap, r, hneck, hRroot.trans hrR,
    fun y hy => Or.inl (interior_subset (hballcore hy)), houterball,
    fun y hy => hrR.trans (hdepth y hy), hcapdata.2.1, hcapdata.2.2.1, (fun j => ⟨(hcapdata.2.2.2.1 j).1, heq_of_eq (hcapdata.2.2.2.1 j).2.1,
      (hcapdata.2.2.2.1 j).2.2⟩), hcapdata.2.2.2.2⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end NoncompactPositiveCap

section NoncompactPositiveBufferedCap

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.SphereSeparation (axialZero)
open KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem exists_bufferedCanonical_of_noncompact_ancient_positive
    (F : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hnoncompact : NoncompactSpace F.M)
    (hsec : HasPositiveSectionalCurvature (F.S.base.metric 0)) (p : F.M)
    {alpha : ℝ} (ha : 0 < alpha) (hasmall : alpha < 1 / 11) (H : ℝ) :
    ∃ eps : ℝ, 0 < eps ∧ eps < alpha ∧
      ∃ (mark : SpatialNeckSphere) (v : F.M) (strong : StrongNeckWitness F.S mark v 0 eps)
        (nk : StrongNeck F.S eps v 0),
        nk.map.source = spatialNeckBuffer eps ∧ nk.map.target = range strong.embedding ∧
        nk.center = mark ∧ (∀ z : spatialNeckBuffer eps, nk.map z.val = strong.embedding z) ∧
        ∃ (neck : StrongNeck F.S eps v 0) (U : Set F.M) (cap : LocalCap F.S eps p 0 U) (r : ℝ),
          (neck = nk ∨ neck = nk.axialReflection) ∧
          (Real.sqrt (F.S.scalar 0 p))⁻¹ ≤ r ∧
          riemannianBallOf (F.S.base.metric 0) p r ⊆ U ∧
          U ⊆ riemannianBallOf (F.S.base.metric 0) p (2 * r) ∧
          (∀ y ∈ cap.tube, max 10000 H / Real.sqrt (F.S.scalar 0 p) ≤ Metric.metricDistance (F.S.base.metric 0) p y) ∧
          cap.tubeMap = neck.map ∧ cap.chain.count = 1 ∧
          (∀ j : Fin cap.chain.count, cap.chain.centers j = v ∧ HEq (cap.chain.necks j) neck ∧
            cap.chain.lo j = 0 ∧ cap.chain.hi j = 1) ∧ v ∈ cap.tube ∧
          ∃ A C : ℝ, 1 ≤ A ∧ 1 ≤ C ∧ ∃ K : CanonicalWitness F.S eps A C p 0,
            K.domain.carrier = U ∧ K.radius = r ∧
            (∃ cap' depth, K.alternative = CanonicalAlternative.cap cap' depth ∧ HEq cap' cap) ∧
            ∃ C' : ℝ, 1 ≤ C' ∧ ∃ B : BufferedCanonical F.S alpha C' H p 0,
              B.tolerance = eps ∧ B.witness.domain.carrier = U ∧ B.witness.radius = r ∧
              ∃ cap' depth, B.witness.alternative = CanonicalAlternative.cap cap' depth ∧ HEq cap' cap := by
  obtain ⟨eps, heps, hepsa, mark, v, strong, nk, hsrc, htgt, hcenter, hmap, neck, U, cap, r,
      hneck, hr, hinner, houter, hdepth, hcapmap, hcount, hchain, hv⟩ :=
    exists_localCap_ball_sandwich_of_noncompact_ancient_positive F hF hnoncompact hsec p ha H
  have hpositive (y : F.M) (_hy : y ∈ U) : 0 < F.S.scalar 0 y :=
    ancientKappa_scalar_pos F hF le_rfl y
  have h10000 (y : F.M) (hy : y ∈ cap.tube) :
      10000 / Real.sqrt (F.S.scalar 0 p) ≤ Metric.metricDistance (F.S.base.metric 0) p y :=
    (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans (hdepth y hy)
  obtain ⟨hA, C, hC, K, hKU, hKr, capK, depthK, hKalt, hcapK⟩ :=
    cap.exists_canonicalWitness_of_scalar_pos_of_ball_sandwich hpositive hr hinner houter h10000
  let neckAlpha := neck.mono hepsa.le hasmall
  have hcentralTube : neckAlpha.map '' (univ ×ˢ ({0} : Set ℝ)) ⊆ cap.tube := by
    rw [← cap.tube_eq, hcapmap]
    apply image_mono
    intro z hz
    have hz0 : z.2 = 0 := hz.2
    exact ⟨hz.1, by rw [hz0]; norm_num⟩
  have hfar (y : F.M) (hy : y ∈ neckAlpha.map '' (univ ×ˢ ({0} : Set ℝ))) :
      H / Real.sqrt (F.S.scalar 0 p) ≤ Metric.metricDistance (F.S.base.metric 0) p y :=
    (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)).trans (hdepth y (hcentralTube hy))
  have hvK : v ∈ capK.tube := by
    cases hKU
    rw [eq_of_heq hcapK]
    exact hv
  obtain ⟨C', hC', B, hBeps, hBK, hBradius, capB, depthB, hBcap, hcapB⟩ := K.exists_bufferedCanonical_of_cap_collar hepsa capK
    ⟨depthK, hKalt⟩ neckAlpha hvK hfar
  exact ⟨eps, heps, hepsa, mark, v, strong, nk, hsrc, htgt, hcenter, hmap, neck, U, cap, r,
    hneck, hr, hinner, houter, hdepth, hcapmap, hcount, hchain, hv,
    r * Real.sqrt (F.S.scalar 0 p), C, hA, hC, K, hKU, hKr,
    ⟨capK, depthK, hKalt, hcapK⟩, C', hC', B, hBeps, hBK.trans hKU, hBradius.trans hKr, capB, depthB, hBcap, hcapB.trans hcapK⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end NoncompactPositiveBufferedCap
