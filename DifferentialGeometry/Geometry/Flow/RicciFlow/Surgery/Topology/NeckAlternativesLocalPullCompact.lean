module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitTransfer
public import DifferentialGeometry.Geometry.Metric.Pullback.LocalDistance
public import DifferentialGeometry.Geometry.Neck.RelativeNeckPath
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section
open Set Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology


universe v

theorem exists_neckAlternatives_or_isCompact_localPull_of_spatialCanonicalWitness :
    ∃ D : ℝ, 0 < D ∧ ∀ {M N : Type v} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N]
      [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N]
      (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (h0 : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N) {f : N → M}
      (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ f), Injective f → ∀ (z : N) {r L eps C1 C2 : ℝ},
      0 < r → 0 < L → IsCompact (riemannianClosedBallOf h0 z r) →
      (∀ y ∈ riemannianClosedBallOf h0 z r, ∀ u : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        h0.inner y u u ≤ L ^ 2 * (localPullMetric g f hf).inner y u u) →
      ∀ W : Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 (f z), W.capTubeHasNeckChart eps →
      L * (max (2 * |C1|) C2 + (D + 2 * eps⁻¹) * Real.sqrt (max (2 * |C1|) C2)) <
        r * Real.sqrt (metricScalarAt g (f z)) →
      Nonempty (Neck.SpatialNeck (localPullMetric g f hf) eps z) ∨
        (∃ w : N, Nonempty (Neck.SpatialNeck (localPullMetric g f hf) eps w) ∧
          metricScalarAt (localPullMetric g f hf) z ≤
            max (2 * |C1|) C2 * metricScalarAt (localPullMetric g f hf) w ∧
          metricScalarAt (localPullMetric g f hf) w ≤
            max (2 * |C1|) C2 * metricScalarAt (localPullMetric g f hf) z ∧
          riemannianEDistOf (localPullMetric g f hf) z w <
            ENNReal.ofReal (max (2 * |C1|) C2 /
              Real.sqrt (metricScalarAt (localPullMetric g f hf) z))) ∨
        IsCompact (connectedComponent z) := by
  obtain ⟨D, hD, hwin⟩ := Neck.exists_spatialNeck_window_edist_le.{v}
  refine ⟨D, hD, ?_⟩
  intro M N _ _ _ _ _ _ _ _ _ g h0 f hf hinj z r L eps C1 C2 hr hL hcpt hlower Wt hWt hsmall
  set C := max (2 * |C1|) C2 with hCdef
  have hC2 : 1 ≤ C2 := Wt.one_le_comparison_constant
  have hC : 1 ≤ C := hC2.trans (le_max_right _ _)
  set gp := localPullMetric g f hf with hgp
  set Q := metricScalarAt g (f z) with hQdef
  have hQ : 0 < Q := Wt.Q_pos
  obtain ⟨Φ, hs, ht, hΦ⟩ := DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    (hf.isLocalDiffeomorphOn univ) isOpen_univ ⟨z, trivial⟩ hinj.injOn
  have hΦf : (Φ : N → M) = f := hΦ
  have hsrc : Φ.source = univ := hs
  have htgt : Φ.target = range f := by rw [← image_univ]; exact ht
  have hiso : ∀ y ∈ Φ.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      g.inner (Φ y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ y w) = gp.inner y v w := by
    intro y _ v w
    rw [hgp, localPullMetric_inner, hΦf]
  have hisoS := Metric.isometryOn_symm_of_isometryOn Φ hiso
  have hleft : ∀ y : N, (Φ.symm : M → N) (f y) = y := fun y => by
    rw [← hΦf]
    exact Φ.left_inv' (by rw [hsrc]; exact mem_univ y)
  have hsc : ∀ y : N, metricScalarAt gp y = metricScalarAt g (f y) := fun y =>
    metricScalarAt_localPull g f hf y
  have himg : riemannianBallOf g (f z) (r / L) ⊆ f '' riemannianClosedBallOf h0 z r := by
    have h1 := Comparison.PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower h0 g Φ z hr hL hcpt
      (by rw [hsrc]; exact subset_univ _) (fun y hy u => by
        rw [hΦf]
        have h2 := hlower y hy u
        rwa [localPullMetric_inner] at h2)
    rw [hΦf] at h1
    exact h1
  have hcap : riemannianBallOf g (f z) (r / L) ⊆ range f :=
    himg.trans (image_subset_range _ _)
  have hpull : ∀ {p : M} (nk : Neck.SpatialNeck g eps p),
      (∀ y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, nk.map y ∈ range f) →
        Nonempty (Neck.SpatialNeck gp eps ((Φ.symm : M → N) p)) := fun nk hw =>
    ⟨nk.pushforward Φ.symm hisoS (fun y hy => by
      change _ ∈ Φ.target
      rw [htgt]
      exact hw y hy)⟩
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsC : 1 ≤ Real.sqrt C := Real.one_le_sqrt.mpr hC
  have he : 0 < eps := Wt.eps_pos
  have hA : 0 < D + 2 * eps⁻¹ := by positivity
  have hρ : (C + (D + 2 * eps⁻¹) * Real.sqrt C) / Real.sqrt Q < r / L := by
    rw [div_lt_div_iff₀ hsQ hL]
    simpa only [mul_comm] using hsmall
  have hrL : 0 < r / L := div_pos hr hL
  have hCQ : C / Real.sqrt Q < r / L := by
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hsQ.le) hρ
    exact le_add_of_nonneg_right (mul_nonneg hA.le (Real.sqrt_nonneg C))
  have hrad : 2 * Wt.radius ≤ C / Real.sqrt Q := by
    have h1 := Wt.radius_upper
    have h2 : 2 * (C1 / Real.sqrt Q) ≤ 2 * |C1| / Real.sqrt Q := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_abs_self C1) (by norm_num)) hsQ.le
    have h3 : 2 * |C1| / Real.sqrt Q ≤ C / Real.sqrt Q :=
      div_le_div_of_nonneg_right (le_max_left _ _) hsQ.le
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (h2.trans h3)
  rcases neck_alternatives_of_spatialCanonicalWitness Wt hWt with hnk | ⟨w, hwdom, hnkw, hQw, hwQ⟩ |
    ⟨hdom, -⟩
  · obtain ⟨nk⟩ := hnk
    have hin : ∀ y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, nk.map y ∈ range f := by
      intro y hy
      apply hcap
      refine lt_of_le_of_lt (hwin g nk y hy) ((ENNReal.ofReal_lt_ofReal_iff hrL).mpr ?_)
      refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hsQ.le) hρ
      exact (le_mul_of_one_le_right hA.le hsC).trans
        (le_add_of_nonneg_left (zero_le_one.trans hC))
    have hn := hpull nk hin
    rw [hleft z] at hn
    exact Or.inl hn
  · obtain ⟨nk⟩ := hnkw
    have hRw : 0 < metricScalarAt g w := nk.Q_pos
    have hsRw : 0 < Real.sqrt (metricScalarAt g w) := Real.sqrt_pos.mpr hRw
    have hQwC : Q ≤ C * metricScalarAt g w :=
      hQw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hRw.le)
    have hwQC : metricScalarAt g w ≤ C * Q :=
      hwQ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le)
    have hd : riemannianEDistOf g (f z) w < ENNReal.ofReal (C / Real.sqrt Q) :=
      (Wt.inside_ball hwdom).trans_le (ENNReal.ofReal_le_ofReal hrad)
    have hsq : Real.sqrt Q ≤ Real.sqrt C * Real.sqrt (metricScalarAt g w) := by
      rw [← Real.sqrt_mul (zero_le_one.trans hC)]
      exact Real.sqrt_le_sqrt hQwC
    have hwb : (D + 2 * eps⁻¹) / Real.sqrt (metricScalarAt g w) ≤
        (D + 2 * eps⁻¹) * Real.sqrt C / Real.sqrt Q := by
      rw [div_le_div_iff₀ hsRw hsQ]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsq hA.le
    have hC0 : 0 ≤ C / Real.sqrt Q := div_nonneg (zero_le_one.trans hC) hsQ.le
    have hsum : C / Real.sqrt Q + (D + 2 * eps⁻¹) / Real.sqrt (metricScalarAt g w) ≤
        (C + (D + 2 * eps⁻¹) * Real.sqrt C) / Real.sqrt Q := by
      rw [add_div C]
      linarith only [hwb]
    have hin : ∀ y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, nk.map y ∈ range f := by
      intro y hy
      apply hcap
      have h1 := hwin g nk y hy
      change riemannianEDistOf g (f z) (nk.map y) < ENNReal.ofReal (r / L)
      calc riemannianEDistOf g (f z) (nk.map y)
          ≤ riemannianEDistOf g (f z) w + riemannianEDistOf g w (nk.map y) :=
            DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal (C / Real.sqrt Q) +
              ENNReal.ofReal ((D + 2 * eps⁻¹) / Real.sqrt (metricScalarAt g w)) :=
            ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1) hd h1
        _ = ENNReal.ofReal (C / Real.sqrt Q +
              (D + 2 * eps⁻¹) / Real.sqrt (metricScalarAt g w)) :=
            (ENNReal.ofReal_add hC0 (div_nonneg hA.le hsRw.le)).symm
        _ < ENNReal.ofReal (r / L) :=
            (ENNReal.ofReal_lt_ofReal_iff hrL).mpr (lt_of_le_of_lt hsum hρ)
    have hwball : riemannianEDistOf g (f z) w < ENNReal.ofReal (r / L) :=
      hd.trans_le (ENNReal.ofReal_le_ofReal hCQ.le)
    obtain ⟨w', hw', hdist⟩ :=
      exists_riemannianEDistOf_localPullMetric_eq_of_ball_subset_range g hf hinj z hcap hwball
    have hn := hpull nk hin
    rw [← hw', hleft w'] at hn
    refine Or.inr (Or.inl ⟨w', hn, ?_, ?_, ?_⟩)
    · rw [hsc, hsc, hw']
      exact hQwC
    · rw [hsc, hsc, hw']
      exact hwQC
    · rw [hdist, hsc]
      exact hd
  · refine Or.inr (Or.inr ?_)
    have hsub : connectedComponent z ⊆ riemannianClosedBallOf h0 z r := by
      intro y hy
      have hfy : f y ∈ connectedComponent (f z) :=
        hf.contMDiff.continuous.image_connectedComponent_subset z ⟨y, hy, rfl⟩
      rw [← hdom] at hfy
      have hball := (Wt.inside_ball hfy).trans_le
        (ENNReal.ofReal_le_ofReal (hrad.trans hCQ.le))
      obtain ⟨y', hy', hfy'⟩ := himg hball
      rw [← hinj hfy']
      exact hy'
    exact hcpt.of_isClosed_subset isClosed_connectedComponent hsub

end DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology
