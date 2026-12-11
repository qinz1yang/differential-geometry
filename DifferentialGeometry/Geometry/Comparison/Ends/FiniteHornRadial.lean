module

public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Comparison.Ends.Rays
public import DifferentialGeometry.Geometry.Neck.FiniteHornLimitPoint
public import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer
public import DifferentialGeometry.Geometry.Metric.Distance.Completion

public section

set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]

theorem eventually_mem_subend (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (H : FiniteHorn g) {w : ℕ → W}
    (hw : Tendsto (fun n => (w n : UniformSpace.Completion W)) atTop (𝓝 H.endpoint))
    (i : ℕ) : ∀ᶠ n in atTop, w n ∈ H.subend i := by
  obtain ⟨delta, hdelta, hball⟩ := finiteHorn_ball_subset_subend g H i
  have hnear := hw.eventually (Metric.ball_mem_nhds H.endpoint hdelta)
  exact hnear.mono (fun n hn => hball (w n) hn)

theorem exists_sphere_point_near_endpoint (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (H : FiniteHorn g) (x : W) {rho : ℝ} (hrho : 0 ≤ rho)
    (hr : rho < dist (x : UniformSpace.Completion W) H.endpoint) :
    ∃ y : W, dist x y = rho ∧
      dist (y : UniformSpace.Completion W) H.endpoint <
        2 * (dist (x : UniformSpace.Completion W) H.endpoint - rho) := by
  exact Geometry.exists_sphere_point_near_completion_point g
    (fun x y => (edist_dist x y).trans (edist_eq_ofReal_dist g H x y).symm)
    H.endpoint x hrho hr

variable [SigmaCompactSpace W]

omit [SigmaCompactSpace W] in
theorem finiteHorn_isCompact_subradial_closedBall (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (H : FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : W,
      dist (x : UniformSpace.Completion W) H.endpoint < d →
      ∀ R : ℝ, R < dist (x : UniformSpace.Completion W) H.endpoint →
        IsCompact (Metric.closedBall x R) := by
  have hmem_range : ∀ (i : ℕ) {z : UniformSpace.Completion W},
      z ∈ closure ((fun x : W => (x : UniformSpace.Completion W)) '' H.subend i) →
      z ≠ H.endpoint →
      z ∈ range (fun x : W => (x : UniformSpace.Completion W)) := by
    intro i z hz hne
    have hd : 0 < dist z H.endpoint := dist_pos.mpr hne
    obtain ⟨j, hsmall⟩ := finiteHorn_subend_radial_small g H (half_pos hd)
    let K : Set W := H.tube.map '' (univ ×ˢ Icc (H.cutHeight j) (H.cutHeight i))
    have hK : IsCompact K := H.tube.isCompact_slab (H.cut_height_mem j).1 (H.cut_height_mem i).2
    have hKC : IsCompact ((fun x : W => (x : UniformSpace.Completion W)) '' K) :=
      hK.image (UniformSpace.Completion.continuous_coe W)
    have hcover : (fun x : W => (x : UniformSpace.Completion W)) '' H.subend i ⊆
        ((fun x : W => (x : UniformSpace.Completion W)) '' K) ∪
          Metric.closedBall H.endpoint (dist z H.endpoint / 2) := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxj : x ∈ H.subend j
      · exact Or.inr (hsmall x hxj).le
      · apply Or.inl
        refine ⟨x, ?_, rfl⟩
        have hxlow : H.cutHeight j ≤ H.tube.height x := by
          apply le_of_not_gt
          intro hlt
          apply hxj
          rw [H.subend_eq j]
          exact hlt
        have hxhigh : H.tube.height x ≤ H.cutHeight i := by
          rw [H.subend_eq i] at hx
          exact hx.le
        refine ⟨H.tube.map.symm x, ⟨mem_univ _, hxlow, hxhigh⟩, ?_⟩
        exact H.tube.map.right_inv' (by rw [H.tube.target_eq]; trivial)
    have hclosed := closure_minimal hcover (hKC.isClosed.union Metric.isClosed_closedBall)
    rcases hclosed hz with hzK | hzball
    · obtain ⟨x, _hx, hxeq⟩ := hzK
      exact ⟨x, hxeq⟩
    · change dist z H.endpoint ≤ dist z H.endpoint / 2 at hzball
      linarith
  have hannulus : ∀ (i : ℕ) {a : ℝ}, 0 < a →
      IsCompact {x : W |
        (x : UniformSpace.Completion W) ∈
          closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i) ∧
        a ≤ dist (x : UniformSpace.Completion W) H.endpoint} := by
    intro i a ha
    let A : Set (UniformSpace.Completion W) :=
      closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i) ∩
        {z | a ≤ dist z H.endpoint}
    have hclosed : IsClosed {z : UniformSpace.Completion W | a ≤ dist z H.endpoint} :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    have hA : IsCompact A :=
      (finiteHorn_isCompact_closure_subend g H i).inter_right hclosed
    have hArange : A ⊆ range (fun x : W => (x : UniformSpace.Completion W)) := by
      intro z hz
      apply hmem_range i hz.1
      intro heq
      have hlow : a ≤ dist z H.endpoint := hz.2
      rw [heq, dist_self] at hlow
      exact (not_le_of_gt ha) hlow
    change IsCompact ((fun x : W => (x : UniformSpace.Completion W)) ⁻¹' A)
    exact ((UniformSpace.Completion.isUniformInducing_coe W).isInducing.isCompact_preimage_iff
      hArange).mpr hA
  obtain ⟨delta, hdelta, htail⟩ := finiteHorn_ball_subset_subend g H 0
  refine ⟨delta / 4, by positivity, ?_⟩
  intro x hx R hR
  have ha : 0 < dist (x : UniformSpace.Completion W) H.endpoint - R := sub_pos.mpr hR
  apply (hannulus 0 ha).of_isClosed_subset Metric.isClosed_closedBall
  intro y hy
  have hyx : dist y x ≤ R := hy
  have hxy : dist x y ≤ R := by simpa only [dist_comm] using hyx
  have hupper : dist (y : UniformSpace.Completion W) H.endpoint < delta := by
    have htri := dist_triangle (y : UniformSpace.Completion W)
      (x : UniformSpace.Completion W) H.endpoint
    rw [UniformSpace.Completion.dist_eq] at htri
    linarith
  refine ⟨subset_closure ⟨y, htail y hupper, rfl⟩, ?_⟩
  have htri := dist_triangle (x : UniformSpace.Completion W)
    (y : UniformSpace.Completion W) H.endpoint
  rw [UniformSpace.Completion.dist_eq] at htri
  linarith

theorem exists_subradial_minimizer (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (H : FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : W,
      dist (x : UniformSpace.Completion W) H.endpoint < d →
      ∀ y : W, dist x y < dist (x : UniformSpace.Completion W) H.endpoint →
      ∃ R : ℝ, dist x y < R ∧ R < dist (x : UniformSpace.Completion W) H.endpoint ∧
        IsCompact (Metric.closedBall x R) ∧
        ∃ gamma : ℝ → W, gamma 0 = x ∧ gamma 1 = y ∧
          ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ gamma ∧
          (∀ s ∈ Icc (0 : ℝ) 1, gamma s ∈ Metric.closedBall x R) ∧
          metricPathELength g gamma 0 1 = ENNReal.ofReal (dist x y) ∧
          ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
            metricPathELength g gamma a b =
              ENNReal.ofReal (b - a) * ENNReal.ofReal (dist x y) := by
  obtain ⟨d, hd, hcpt⟩ := finiteHorn_isCompact_subradial_closedBall g H
  refine ⟨d, hd, ?_⟩
  intro x hx y hxy
  let R : ℝ := (dist x y + dist (x : UniformSpace.Completion W) H.endpoint) / 2
  have hxyR : dist x y < R := by dsimp [R]; linarith
  have hR : R < dist (x : UniformSpace.Completion W) H.endpoint := by dsimp [R]; linarith
  have hK := hcpt x hx R hR
  obtain ⟨gamma, hstart, hend, hsmooth, hmem, hlength, hsub, _, _⟩ :=
    Geometry.exists_smooth_geodesic_minimizer_of_isCompact_closedBall g
      (fun x y => (edist_dist x y).trans (edist_eq_ofReal_dist g H x y).symm) hK hxyR
  exact ⟨R, hxyR, hR, hK, gamma, hstart, hend, hsmooth, hmem, hlength, hsub⟩

end DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
