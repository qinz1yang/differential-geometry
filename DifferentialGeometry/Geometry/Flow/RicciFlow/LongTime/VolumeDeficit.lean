module

public import DifferentialGeometry.Geometry.Neck.SpatialNeckVolumeDeficit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RoundPositive
public import DifferentialGeometry.Geometry.Geodesic.ScalarHighTail
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceNecks

public section

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps C1 C2 : ℝ} {q : M}

theorem canonical_neck_radius_le_of_mem_domain (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 q)
    {z : M} (hz : z ∈ W.domain.carrier) (hRz : 0 < metricScalarAt g z) :
    30 / Real.sqrt (metricScalarAt g z) ≤
      30 * max C2 1 / Real.sqrt (metricScalarAt g q) := by
  have hC : 0 < C2 := zero_lt_one.trans_le W.one_le_comparison_constant
  have hB : 1 ≤ max C2 1 := le_max_right _ _
  have hBpos : 0 < max C2 1 := zero_lt_one.trans_le hB
  have hscalar : metricScalarAt g q ≤ max C2 1 * metricScalarAt g z := by
    have h := (W.scalar_bounds z hz).1
    rw [inv_mul_eq_div, div_le_iff₀ hC] at h
    exact h.trans ((mul_comm _ _).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left C2 1) hRz.le))
  have hsB : Real.sqrt (max C2 1) ≤ max C2 1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hBpos.le, by nlinarith⟩
  have hs : Real.sqrt (metricScalarAt g q) ≤
      max C2 1 * Real.sqrt (metricScalarAt g z) := by
    calc
      _ ≤ Real.sqrt (max C2 1 * metricScalarAt g z) := Real.sqrt_le_sqrt hscalar
      _ = Real.sqrt (max C2 1) * Real.sqrt (metricScalarAt g z) := Real.sqrt_mul hBpos.le _
      _ ≤ _ := mul_le_mul_of_nonneg_right hsB (Real.sqrt_nonneg _)
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hRz) (Real.sqrt_pos.mpr W.Q_pos)).mpr
  nlinarith

theorem exists_spatialNeck_of_cap_alternative (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 q)
    (hchart : W.capTubeHasNeckChart eps)
    (cap : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap g eps q W.domain.carrier)
    (depth : ∀ y ∈ cap.tube,
      10000 / Real.sqrt (metricScalarAt g q) ≤ DifferentialGeometry.Geometry.Neck.metricDistance g q y)
    (halt : W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.cap cap depth) :
    ∃ z : M, Nonempty (Geometry.Neck.SpatialNeck g eps z) ∧
      riemannianEDistOf g q z + ENNReal.ofReal (30 / Real.sqrt (metricScalarAt g z)) ≤
        ENNReal.ofReal ((2 * max C1 1 + 30 * max C2 1) /
          Real.sqrt (metricScalarAt g q)) := by
  obtain ⟨z, nk, hmap⟩ := hchart cap depth halt
  have htube : z ∈ cap.tube := by
    rw [← cap.tube_eq]
    refine ⟨(nk.center, 0), ⟨mem_univ _, by simp⟩, ?_⟩
    exact (hmap _).trans nk.center_eq
  have hz : z ∈ W.domain.carrier := by
    rw [cap.union_eq]
    exact Or.inr htube
  have hdist : riemannianEDistOf g q z < ENNReal.ofReal (2 * W.radius) := W.inside_ball hz
  have hrad := canonical_neck_radius_le_of_mem_domain W hz nk.Q_pos
  have hs : 0 < Real.sqrt (metricScalarAt g q) := Real.sqrt_pos.mpr W.Q_pos
  have hWrad : 0 < W.radius := (inv_pos.mpr hs).trans_le W.radius_lower
  have htotal : 2 * W.radius + 30 / Real.sqrt (metricScalarAt g z) ≤
      (2 * max C1 1 + 30 * max C2 1) / Real.sqrt (metricScalarAt g q) := by
    have hradW : W.radius ≤ max C1 1 / Real.sqrt (metricScalarAt g q) :=
      W.radius_upper.trans (div_le_div_of_nonneg_right (le_max_left _ _) hs.le)
    calc
      _ ≤ 2 * (max C1 1 / Real.sqrt (metricScalarAt g q)) +
          30 * max C2 1 / Real.sqrt (metricScalarAt g q) :=
        add_le_add (mul_le_mul_of_nonneg_left hradW (by norm_num)) hrad
      _ = _ := by ring
  refine ⟨z, ⟨nk⟩, ?_⟩
  calc
    _ ≤ ENNReal.ofReal (2 * W.radius) +
        ENNReal.ofReal (30 / Real.sqrt (metricScalarAt g z)) := add_le_add hdist.le le_rfl
    _ = ENNReal.ofReal (2 * W.radius + 30 / Real.sqrt (metricScalarAt g z)) := by
      rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) hWrad.le)
        (div_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal htotal

theorem exists_ball_volume_deficit_of_riemannianEDist
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 q)
    (heps : eps ≤ 1 / 100) (hchart : W.capTubeHasNeckChart eps)
    (hneg : ∃ y ∈ connectedComponent q, ¬ SectionalBoundedBelowAt g y 0) :
    ∃ z : M, ∃ b : ℝ, 0 < b ∧
      riemannianEDistOf g q z + ENNReal.ofReal b ≤
        ENNReal.ofReal ((2 * max C1 1 + 30 * max C2 1) /
          Real.sqrt (metricScalarAt g q)) ∧
      DifferentialGeometry.Geometry.Measure.ballVolume g z b ≤ ENNReal.ofReal ((1 / 2 : ℝ) * CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume * b ^ 3) := by
  have heps100 : eps ≤ 1 / 100 := by linarith
  cases halt : W.alternative with
  | neck data =>
    refine ⟨q, 30 / Real.sqrt (metricScalarAt g q),
      div_pos (by norm_num) (Real.sqrt_pos.mpr W.Q_pos), ?_,
      Geometry.Neck.spatialNeck_ballVolume_le_half_euclideanBallVolume data.neck heps100⟩
    have hA : (30 : ℝ) ≤ 2 * max C1 1 + 30 * max C2 1 := by
      nlinarith [le_max_right C1 1, le_max_right C2 1]
    simp only [riemannianEDistOf_self, zero_add]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hA (Real.sqrt_nonneg _))
  | cap data depth =>
    obtain ⟨z, ⟨nk⟩, hdist⟩ := exists_spatialNeck_of_cap_alternative W hchart data depth halt
    exact ⟨z, 30 / Real.sqrt (metricScalarAt g z),
      div_pos (by norm_num) (Real.sqrt_pos.mpr nk.Q_pos), hdist,
      Geometry.Neck.spatialNeck_ballVolume_le_half_euclideanBallVolume nk heps100⟩
  | positive whole _ hsec =>
    exact (false_of_spatialCanonicalWitness_and_secLower W hneg whole hsec).elim
  | round whole data =>
    exact (false_of_spatialCanonicalWitness_and_spatialRoundComponent W heps hneg whole data).elim

theorem exists_ball_volume_deficit_of_metricDistance
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 q)
    (heps : eps ≤ 1 / 100) (hchart : W.capTubeHasNeckChart eps)
    (hneg : ∃ y ∈ connectedComponent q, ¬ SectionalBoundedBelowAt g y 0) :
    ∃ z : M, ∃ b : ℝ, 0 < b ∧
      DifferentialGeometry.Geometry.Neck.metricDistance g q z + b ≤
        (2 * max C1 1 + 30 * max C2 1) / Real.sqrt (metricScalarAt g q) ∧
      DifferentialGeometry.Geometry.Measure.ballVolume g z b ≤ ENNReal.ofReal ((1 / 2 : ℝ) * CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume * b ^ 3) := by
  obtain ⟨z, b, hb, hd, hv⟩ := exists_ball_volume_deficit_of_riemannianEDist W heps hchart hneg
  have hfinite : riemannianEDistOf g q z ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    exact (le_add_of_nonneg_right (show 0 ≤ ENNReal.ofReal b from bot_le)).trans hd
  have hA : 0 < 2 * max C1 1 + 30 * max C2 1 := by
    nlinarith [le_max_right C1 1, le_max_right C2 1]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  rw [ENNReal.toReal_add hfinite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb.le,
    ENNReal.toReal_ofReal (div_nonneg hA.le (Real.sqrt_nonneg _))] at h
  exact ⟨z, b, hb, h, hv⟩

theorem exists_ball_volume_deficit (eps C1 C2 : ℝ) (heps : eps ≤ 1 / 100) :
    ∃ A_can η_can : ℝ, 0 < A_can ∧ 0 < η_can ∧ η_can < 1 ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
        {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {q : M}
        (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 q),
        W.capTubeHasNeckChart eps →
        (∃ y ∈ connectedComponent q, ¬ SectionalBoundedBelowAt g y 0) →
        ∃ z : M, ∃ b : ℝ, 0 < b ∧
          riemannianEDistOf g q z + ENNReal.ofReal b ≤
            ENNReal.ofReal (A_can / Real.sqrt (metricScalarAt g q)) ∧
          DifferentialGeometry.Geometry.Measure.ballVolume g z b ≤
            ENNReal.ofReal ((1 - η_can) * CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume * b ^ 3) := by
  refine ⟨2 * max C1 1 + 30 * max C2 1, 1 / 2, ?_, by norm_num, by norm_num, ?_⟩
  · nlinarith [le_max_right C1 1, le_max_right C2 1]
  · intro M _ _ _ _ _ g q W hchart hneg
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      exists_ball_volume_deficit_of_riemannianEDist W heps hchart hneg

end DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.Geometry.Geodesic

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_spatialNeck_on_high_segment
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) {ε C1 C2 α Q a b : ℝ} {γ : ℝ → M}
    (hC2 : 1 ≤ C2) (hQ : 0 < Q) (hα : α < 1 / 11)
    (hε : 13000 * (13000 * ε) ≤ α)
    (hγ : ContinuousOn γ (Icc a b)) (hab : a ≤ b)
    (hmin : ∀ v ∈ Icc a b, ∀ w ∈ Icc a b,
      riemannianEDistOf g (γ v) (γ w) = ENNReal.ofReal |v - w|)
    (hleft : metricScalarAt g (γ a) = Q)
    (hright : 2 * C2 ^ 2 * Q < metricScalarAt g (γ b))
    (hW : ∀ v ∈ Icc a b, Q ≤ metricScalarAt g (γ v) →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε C1 C2 (γ v), W.capTubeHasNeckChart ε) :
    ∃ m ∈ Ioo a b, metricScalarAt g (γ m) = 2 * C2 * Q ∧
      Nonempty (Geometry.Neck.SpatialNeck g α (γ m)) ∧
      ∀ v ∈ Ioc m b, 2 * C2 * Q < metricScalarAt g (γ v) := by
  have hCQ : 0 < C2 * Q := mul_pos (zero_lt_one.trans_le hC2) hQ
  have hQQ : Q ≤ C2 * Q := by nlinarith [mul_le_mul_of_nonneg_right hC2 hQ.le]
  have hmid : Q < 2 * C2 * Q := by linarith
  have hprod : 0 ≤ (C2 - 1) * (C2 * Q) :=
    mul_nonneg (sub_nonneg.mpr hC2) hCQ.le
  have htop : 2 * C2 * Q < metricScalarAt g (γ b) := by nlinarith
  have hf : ContinuousOn (fun v => metricScalarAt g (γ v)) (Icc a b) :=
    (metricScalar_smooth g).continuous.comp_continuousOn hγ
  obtain ⟨m, hm, hRm, _, _, htail⟩ :=
    DifferentialGeometry.Topology.Order.exists_last_threshold hf hab (by simpa only [hleft] using hmid) htop
  obtain ⟨W, hchart⟩ := hW m ⟨hm.1.le, hm.2.le⟩ (by rw [hRm]; exact hmid.le)
  have hneck : Nonempty (Geometry.Neck.SpatialNeck g α (γ m)) :=
    W.nonempty_spatialNeck_of_minimizing_segment hchart hα hε hm.1 hm.2 hmin rfl
      (by rw [hleft, hRm]; linarith)
      (by rw [hRm]; nlinarith)
  exact ⟨m, hm, hRm, hneck, htail⟩

theorem exists_spatialNeck_in_seed_ball
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) {ε C1 C2 α Q L ρ : ℝ} {γ : ℝ → M}
    (hC2 : 1 ≤ C2) (hQ : 0 < Q) (hα : α < 1 / 11)
    (hε : 13000 * (13000 * ε) ≤ α)
    (hγ : ContinuousOn γ (Icc 0 L)) (hL : 0 ≤ L) (hlen : L < ρ)
    (hmin : ∀ v ∈ Icc (0 : ℝ) L, ∀ w ∈ Icc (0 : ℝ) L,
      riemannianEDistOf g (γ v) (γ w) = ENNReal.ofReal |v - w|)
    (hseed : metricScalarAt g (γ 0) < Q)
    (hhigh : 2 * C2 ^ 2 * Q < metricScalarAt g (γ L))
    (hW : ∀ x ∈ riemannianBallOf g (γ 0) ρ, Q ≤ metricScalarAt g x →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε C1 C2 x, W.capTubeHasNeckChart ε) :
    ∃ m ∈ Ioo (0 : ℝ) L, γ m ∈ riemannianBallOf g (γ 0) ρ ∧
      metricScalarAt g (γ m) = 2 * C2 * Q ∧ Nonempty (Geometry.Neck.SpatialNeck g α (γ m)) ∧
      ∀ v ∈ Ioc m L, 2 * C2 * Q < metricScalarAt g (γ v) := by
  have hC2sq : 1 ≤ C2 ^ 2 := one_le_pow₀ hC2
  have hhighQ : Q < metricScalarAt g (γ L) := by
    nlinarith [mul_le_mul_of_nonneg_right hC2sq hQ.le]
  obtain ⟨s, hs, hRs, _, _, _, _, _, _⟩ :=
    exists_scalar_high_tail_on_segment g hγ hL hlen hmin hseed hhighQ
  have hball (v : ℝ) (hv : v ∈ Icc (0 : ℝ) L) :
      γ v ∈ riemannianBallOf g (γ 0) ρ := by
    change riemannianEDistOf g (γ 0) (γ v) < ENNReal.ofReal ρ
    rw [hmin 0 ⟨le_rfl, hL⟩ v hv, zero_sub, abs_neg, abs_of_nonneg hv.1]
    exact (ENNReal.ofReal_lt_ofReal_iff (hL.trans_lt hlen)).mpr (hv.2.trans_lt hlen)
  have hsub : Icc s L ⊆ Icc (0 : ℝ) L := Icc_subset_Icc hs.1.le le_rfl
  obtain ⟨m, hm, hRm, hneck, htail⟩ := exists_spatialNeck_on_high_segment g hC2 hQ
    hα hε (hγ.mono hsub) hs.2.le
    (fun v hv w hw => hmin v (hsub hv) w (hsub hw)) hRs hhigh
    (fun v hv hRv => hW (γ v) (hball v (hsub hv)) hRv)
  exact ⟨m, ⟨hs.1.trans hm.1, hm.2⟩,
    hball m ⟨(hs.1.trans hm.1).le, hm.2.le⟩, hRm, hneck, htail⟩

end DifferentialGeometry.RicciFlow.LongTime
