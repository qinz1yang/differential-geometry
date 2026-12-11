module

public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Neck.CylinderBallCapture
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

public section

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Comparison.Ends

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] in
protected theorem GlobalNeckTube.isConnected_univ (T : GlobalNeckTube W) :
    IsConnected (univ : Set W) := by
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [ThreeSpace] : 1 < Module.finrank ℝ ThreeSpace)) (0 : ThreeSpace)
      (by norm_num : (0 : ℝ) ≤ 1))
  have hsource : IsConnected T.map.source := by
    rw [T.source_eq]
    exact (_root_.isConnected_univ : IsConnected (univ : Set (Sphere 2))).prod
      (isConnected_Ioo (by norm_num : (0 : ℝ) < 1))
  have himage := hsource.image T.map T.map.contMDiffOn_toFun.continuousOn
  simpa only [T.map.toPartialEquiv.image_source_eq_target, T.target_eq] using himage

namespace FiniteHorn

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem edist_eq_ofReal_dist (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (H : FiniteHorn g) (x y : W) :
    riemannianEDistOf g x y = ENNReal.ofReal (dist x y) := by
  let : ConnectedSpace W := connectedSpace_iff_univ.mpr H.tube.isConnected_univ
  let : RiemannianBundle (fun z : W => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (fun z : W => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro z v w; rfl⟩⟩
  have hfinite : riemannianEDistOf g x y ≠ ⊤ :=
    DifferentialGeometry.Geometry.Exponential.riemannianEDist_ne_top (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) x y
  rw [H.intrinsic, Neck.metricDistance, ENNReal.ofReal_toReal hfinite]

theorem finiteHorn_ball_subset_subend (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (H : FiniteHorn g) (i : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x : W,
      dist (x : UniformSpace.Completion W) H.endpoint < delta → x ∈ H.subend i := by
  let q := H.cutHeight i
  have hq : q ∈ Ioo (0 : ℝ) 1 := H.cut_height_mem i
  let S := H.tube.sectionSet q
  have hS : IsCompact S := by
    simpa only [S, GlobalNeckTube.sectionSet, Icc_self] using
      H.tube.isCompact_slab hq.1 hq.2
  have hne : S.Nonempty := by
    let p := (H.tube.map.symm (H.axial.point H.axial.length)).1
    exact ⟨H.tube.map (p, q), ⟨(p, q), ⟨mem_univ _, rfl⟩, rfl⟩⟩
  have hc : Continuous (fun z : W => dist (z : UniformSpace.Completion W) H.endpoint) :=
    (UniformSpace.Completion.continuous_coe W).dist continuous_const
  obtain ⟨z₀, _hz₀, hmin⟩ := hS.exists_isMinOn hne hc.continuousOn
  let m := dist (z₀ : UniformSpace.Completion W) H.endpoint
  have hm : 0 < m := dist_pos.mpr (H.endpoint_missing z₀)
  obtain ⟨d, hd, hdL, htail⟩ := H.cofinal_axial i
  let s : ℝ := min d (m / 4) / 2
  have hs : 0 < s := half_pos (lt_min hd (by positivity))
  have hsd : s ≤ d := by
    have h := min_le_left d (m / 4)
    dsimp [s]
    linarith
  have hsm : s < m / 4 := by
    have h := min_le_right d (m / 4)
    dsimp [s]
    linarith
  have hsL : s ∈ Ioc (0 : ℝ) H.axial.length := ⟨hs, hsd.trans hdL⟩
  have hstart : H.tube.height (H.axial.point s) < q := by
    have h := htail s ⟨hs, hsd⟩
    rwa [H.subend_eq i] at h
  refine ⟨m / 4, by positivity, ?_⟩
  intro x hx
  by_contra hnot
  have hend : q ≤ H.tube.height x := by
    apply le_of_not_gt
    intro hlt
    apply hnot
    rw [H.subend_eq i]
    exact hlt
  have hax : dist (H.axial.point s) x < m / 2 := by
    calc
      _ = dist (H.axial.point s : UniformSpace.Completion W)
          (x : UniformSpace.Completion W) := by rw [UniformSpace.Completion.dist_eq]
      _ ≤ dist (H.axial.point s : UniformSpace.Completion W) H.endpoint +
          dist H.endpoint (x : UniformSpace.Completion W) := dist_triangle _ _ _
      _ = s + dist (x : UniformSpace.Completion W) H.endpoint := by
        rw [H.axial.radial s hsL, dist_comm H.endpoint]
      _ < m / 2 := by linarith
  have hedist : riemannianEDistOf g (H.axial.point s) x < ENNReal.ofReal (m / 2) := by
    rw [H.edist_eq_ofReal_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hax
  obtain ⟨gamma, hg0, hg1, hgsmooth, hlength⟩ := exists_lt_of_edistOf_lt g hedist
  have hh : ContinuousOn (H.tube.height ∘ gamma) (Icc (0 : ℝ) 1) :=
    H.tube.continuous_height.comp_continuousOn hgsmooth.continuousOn
  obtain ⟨t, ht, hheight⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hh
    (show q ∈ Icc ((H.tube.height ∘ gamma) 0) ((H.tube.height ∘ gamma) 1) by
      simpa only [Function.comp_apply, hg0, hg1, mem_Icc] using And.intro hstart.le hend)
  have hsection : gamma t ∈ S := (H.tube.mem_sectionSet_iff hq (gamma t)).mpr hheight
  have hprefix := edistOf_le_metricPathELength g ht.1
    (hgsmooth.mono (Icc_subset_Icc le_rfl ht.2))
  have hlenprefix := metricPathELength_mono g gamma (a := 0) (b := t)
    (a' := 0) (b' := 1) le_rfl ht.2
  have hshort := (hprefix.trans hlenprefix).trans_lt hlength
  rw [hg0, H.edist_eq_ofReal_dist] at hshort
  have hreal : dist (H.axial.point s) (gamma t) < m / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hshort
  have hlower : m ≤ dist (gamma t : UniformSpace.Completion W) H.endpoint := hmin hsection
  have hupper : dist (gamma t : UniformSpace.Completion W) H.endpoint < m := by
    calc
      _ ≤ dist (gamma t : UniformSpace.Completion W)
            (H.axial.point s : UniformSpace.Completion W) +
          dist (H.axial.point s : UniformSpace.Completion W) H.endpoint := dist_triangle _ _ _
      _ = dist (H.axial.point s) (gamma t) + s := by
        rw [UniformSpace.Completion.dist_eq, H.axial.radial s hsL, dist_comm (gamma t)]
      _ < m := by linarith
  exact (not_lt_of_ge hlower) hupper

private theorem radius_le_endpoint_dist_of_isCompact_closedBall
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : FiniteHorn g) (x : W) {R : ℝ}
    (hK : IsCompact (Metric.closedBall x R)) :
    R ≤ dist (x : UniformSpace.Completion W) H.endpoint := by
  by_contra hnot
  have hR : dist (x : UniformSpace.Completion W) H.endpoint < R := lt_of_not_ge hnot
  have hgap : 0 < R - dist (x : UniformSpace.Completion W) H.endpoint := sub_pos.mpr hR
  have hclosed : IsClosed ((fun y : W => (y : UniformSpace.Completion W)) '' Metric.closedBall x R) :=
    (hK.image (UniformSpace.Completion.continuous_coe W)).isClosed
  have he : H.endpoint ∈ closure
      ((fun y : W => (y : UniformSpace.Completion W)) '' Metric.closedBall x R) := by
    apply Metric.mem_closure_iff.mpr
    intro eta heta
    obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := W)).exists_dist_lt
      H.endpoint (lt_min heta hgap)
    have hygap : dist (y : UniformSpace.Completion W) H.endpoint <
        R - dist (x : UniformSpace.Completion W) H.endpoint := by
      rw [dist_comm]
      exact hy.trans_le (min_le_right _ _)
    have hyball : y ∈ Metric.closedBall x R := by
      change dist y x ≤ R
      have htri := dist_triangle (y : UniformSpace.Completion W) H.endpoint
        (x : UniformSpace.Completion W)
      rw [UniformSpace.Completion.dist_eq, dist_comm H.endpoint] at htri
      linarith
    exact ⟨(y : UniformSpace.Completion W), ⟨y, hyball, rfl⟩,
      hy.trans_le (min_le_left _ _)⟩
  rw [hclosed.closure_eq] at he
  obtain ⟨y, _hy, heq⟩ := he
  exact H.endpoint_missing y heq

theorem collar_endpoint_distance_lower_bound
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : FiniteHorn g)
    {Q : ℝ} (hQ : 0 < Q) (C : Neck.CylinderReference)
    (F : PartialDiffeomorph Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder W ∞)
    {U : Set Neck.Cylinder} {times : Set ℝ} {order : ℕ} {eps R : ℝ}
    (cmp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => C.metric 0)
      (fun _ => scaleMetric Q hQ g) F U times order eps)
    (heps : eps ≤ 1 / 2) (hzero : 0 ∈ times) (hR : 0 < R)
    (hsource : U ⊆ F.source) (hslab : univ ×ˢ Icc (-R) R ⊆ U)
    (p : Sphere 2) :
    R / 4 ≤ Real.sqrt Q * dist (F (p, 0) : UniformSpace.Completion W) H.endpoint := by
  have hsqrt : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hcompact := Neck.collar_isCompact_closedBall C (fun _ => scaleMetric Q hQ g) F
    cmp rfl heps hzero hR (r := R / 4) (by linarith) hsource hslab p
  have hset : Metric.closedBall (F (p, 0)) (R / 4 / Real.sqrt Q) =
      riemannianClosedBallOf (scaleMetric Q hQ g) (F (p, 0)) (R / 4) := by
    ext y
    change dist y (F (p, 0)) ≤ R / 4 / Real.sqrt Q ↔
      riemannianEDistOf (scaleMetric Q hQ g) (F (p, 0)) y ≤ ENNReal.ofReal (R / 4)
    rw [edistOf_scale, H.edist_eq_ofReal_dist,
      ← ENNReal.ofReal_mul hsqrt.le, ENNReal.ofReal_le_ofReal_iff (by positivity),
      le_div_iff₀ hsqrt, dist_comm y (F (p, 0)), mul_comm (dist (F (p, 0)) y)]
  have hactual : IsCompact (Metric.closedBall (F (p, 0)) (R / 4 / Real.sqrt Q)) := by
    rw [hset]
    exact hcompact
  have hdist := radius_le_endpoint_dist_of_isCompact_closedBall g H (F (p, 0)) hactual
  simpa only [mul_comm] using (div_le_iff₀ hsqrt).mp hdist

end FiniteHorn

end DifferentialGeometry.Geometry.Comparison.Ends
