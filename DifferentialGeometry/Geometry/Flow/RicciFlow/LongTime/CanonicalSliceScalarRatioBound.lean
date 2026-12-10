module

public import DifferentialGeometry.Geometry.Metric.Convergence.BufferedMapsAtScale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSliceMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CurvatureOperatorVolumeComparison
public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroLowPoint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HtraceU
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KcanTree

public section

section x_descaf_design_110_23

open DifferentialGeometry.Geometry.Comparison.Volume.Bishop

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Curvature.RicciRestriction
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

section Slice

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem hStrongTrue (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) :
    ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier,
      ∀ _hR : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 x,
        W.capTubeHasNeckChart Hp.epsilon ∧ True := by
  refine ⟨0, fun s _ x hR => ?_⟩
  obtain ⟨W, hW⟩ := slice_canonical_above_neck Hp s x hR
  exact ⟨W, hW, trivial⟩

theorem exists_uniform_volume_lower_bound_of_high_scalar (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) :
    ∀ (s : ℕ → RegularSlice F.observation) (y z : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      Tendsto (fun n => metricScalarAt (s n).metric (z n) /
        metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      (∀ r : ℝ, ρ < r → ∀ᶠ n in atTop, z n ∈ riemannianBallOf (s n).metric (y n)
        (r / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      1 / 4 ≤ ρ →
      (∀ r : ℝ, 0 < r → r < ρ - (Real.sqrt 2)⁻¹ / 4 → ∃ v : ℝ, 0 < v ∧ ∀ᶠ n in atTop,
        ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ min 1 (ρ - (Real.sqrt 2)⁻¹ / 4 - r) →
          ∀ p ∈ riemannianBallOf (s n).metric (y n) (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
            ENNReal.ofReal (v * (ℓ / Real.sqrt (metricScalarAt (s n).metric (y n))) ^ 3) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (s n).stage.Carrier (s n).metric
                (riemannianBallOf (s n).metric p (ℓ / Real.sqrt (metricScalarAt (s n).metric (y n))))) := by
  obtain ⟨κ, hκ, hbuf⟩ := exists_buffered_rcw Hp (fun _ _ _ _ => True) (hStrongTrue Hp)
  obtain ⟨Phi, hPhi, hpin⟩ := slice_pinch Hp
  intro s y z ρ htime hneck hRy hratio hbdd hesc hρ r hr hrs
  have hsq2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs2n := Real.sqrt_nonneg 2
  have hs2a : 1 < Real.sqrt 2 := by nlinarith only [hsq2, hs2n]
  have hs2b : Real.sqrt 2 ≤ 2 := by nlinarith only [hsq2, hs2n]
  have hs2 : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs2a
  have hs2p : 0 < (Real.sqrt 2)⁻¹ / 4 := by positivity
  have hβpos : 0 < (Real.sqrt Hp.C2)⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos Hp.C2_ge_one))
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max r (ρ - 19 / 50) := ⟨_, rfl⟩
  have hmr : r ≤ m := hm ▸ le_max_left _ _
  have hm19 : ρ - 19 / 50 ≤ m := hm ▸ le_max_right _ _
  have hmpos : 0 < m := lt_of_lt_of_le hr hmr
  have hmrs : m < ρ - (Real.sqrt 2)⁻¹ / 4 := hm ▸ max_lt hrs (by linarith only [hs2])
  obtain ⟨h0, hh0⟩ : ∃ h0 : ℝ,
      h0 = min (min (1 / 4) ((Real.sqrt Hp.C2)⁻¹ / 2)) ((ρ - (Real.sqrt 2)⁻¹ / 4 - m) / 5) :=
    ⟨_, rfl⟩
  have hh0pos : 0 < h0 :=
    hh0 ▸ lt_min (lt_min (by norm_num) (by positivity)) (by linarith only [hmrs])
  have hh01 : h0 ≤ 1 := hh0 ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num))
  have hh0β : h0 ≤ (Real.sqrt Hp.C2)⁻¹ / 2 := hh0 ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hh05 : 5 * h0 ≤ ρ - (Real.sqrt 2)⁻¹ / 4 - m := by
    have := min_le_right (min (1 / 4) ((Real.sqrt Hp.C2)⁻¹ / 2))
      ((ρ - (Real.sqrt 2)⁻¹ / 4 - m) / 5)
    rw [← hh0] at this; linarith only [this]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈m / h0⌉₊ := ⟨_, rfl⟩
  have hN1 : m ≤ N * h0 := by
    have := Nat.le_ceil (m / h0); rw [← hN, div_le_iff₀ hh0pos] at this; exact this
  have hN2 : (N : ℝ) * h0 < m + h0 := by
    have h1 := Nat.ceil_lt_add_one (div_pos hmpos hh0pos).le
    rw [← hN] at h1
    have h2 := mul_lt_mul_of_pos_right h1 hh0pos
    rw [add_mul, div_mul_cancel₀ _ hh0pos.ne', one_mul] at h2
    exact h2
  have hr'ρ : ((N : ℝ) + 4) * h0 < ρ := by linarith only [hN2, hh05, hs2p]
  obtain ⟨C, hC⟩ := hbdd (((N : ℝ) + 4) * h0) hr'ρ
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = max C 1 := ⟨_, rfl⟩
  have hC'1 : 1 ≤ C' := hC' ▸ le_max_right _ _
  have hCC' : C ≤ C' := hC' ▸ le_max_left _ _
  have hPhi1 := hPhi.pos 1
  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : ℝ, Q0 = Real.sqrt (3 * C' * Phi 1 / 2) := ⟨_, rfl⟩
  have hQ0n : 0 ≤ Q0 := hQ0 ▸ Real.sqrt_nonneg _
  have hQ0sq : 2 * Q0 ^ 2 = 3 * C' * Phi 1 := by
    rw [hQ0, Real.sq_sqrt (by positivity)]; ring
  refine ⟨Real.exp (-(Q0 * 2 * h0)) * chainConst 3 Q0 h0 ^ (2 * (N + 1)) * κ / 8 * h0 ^ 3,
    by have := chainConst_pos 3 Q0 h0; positivity, ?_⟩
  filter_upwards [hbuf s y z ρ htime hneck hRy hratio hesc, hC,
    hRy.eventually (eventually_ge_atTop 1)] with n hn hCn hRy1
  intro ℓ hℓ hℓle
  have hℓ1 : ℓ ≤ 1 := hℓle.trans (min_le_left _ _)
  obtain ⟨w, hwB, -, hRw, -, W, -, -, hvolW, -⟩ := hn
  intro p hp
  have hRypos : 0 < metricScalarAt (s n).metric (y n) := lt_of_lt_of_le one_pos hRy1
  have hlam : 0 < Real.sqrt (metricScalarAt (s n).metric (y n)) := Real.sqrt_pos.mpr hRypos
  refine slice_volume_lower_bound_of_ricci_lower_bound (s n).metric (y n) w p (Q0 := Q0) (h0 := h0)
    (lam := Real.sqrt (metricScalarAt (s n).metric (y n))) (κ := κ) hQ0n hh0pos hh01 hlam
    hκ.le N (isCompact_univ.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (subset_univ _)) ?_ ?_ ?_ ?_ hℓ hℓ1
  · intro x hx v
    have hx' : x ∈ riemannianBallOf (s n).metric (y n)
        (((N : ℝ) + 4) * h0 / Real.sqrt (metricScalarAt (s n).metric (y n))) := by
      rw [mul_div_assoc]; exact hx
    have hRx := hCn x hx'
    have hric := ricci_lower_of_curvatureOperatorLowerBound (s n).metric x
      (hPhi.pos _).le (hpin (s n) x) v
    rw [finrank_euclideanSpace_fin] at hric
    have hinner : 0 ≤ (s n).metric.inner x v v := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact ((s n).metric.pos x v hv).le
    have hCR : C * metricScalarAt (s n).metric (y n) ≤ C' * metricScalarAt (s n).metric (y n) :=
      mul_le_mul_of_nonneg_right hCC' hRypos.le
    have hmono : Phi (metricScalarAt (s n).metric x) ≤
        Phi (C' * metricScalarAt (s n).metric (y n)) := hPhi.mono (hRx.trans hCR)
    have h1CR : 1 ≤ C' * metricScalarAt (s n).metric (y n) := one_le_mul_of_one_le_of_one_le hC'1 hRy1
    have hanti : Phi (C' * metricScalarAt (s n).metric (y n)) /
        (C' * metricScalarAt (s n).metric (y n)) ≤ Phi 1 / 1 :=
      hPhi.quotientAntitoneOn (mem_Ioi.mpr one_pos)
        (mem_Ioi.mpr (by linarith only [h1CR])) h1CR
    rw [div_one, div_le_iff₀ (by linarith only [h1CR])] at hanti
    have hsq : (Q0 * Real.sqrt (metricScalarAt (s n).metric (y n))) ^ 2 =
        Q0 ^ 2 * metricScalarAt (s n).metric (y n) := by
      rw [mul_pow, Real.sq_sqrt hRypos.le]
    have hQR : 2 * Q0 ^ 2 * metricScalarAt (s n).metric (y n) =
        3 * C' * Phi 1 * metricScalarAt (s n).metric (y n) := by rw [hQ0sq]
    have h3 : 3 * Phi (metricScalarAt (s n).metric x) ≤
        2 * (Q0 * Real.sqrt (metricScalarAt (s n).metric (y n))) ^ 2 := by
      rw [hsq]; linarith only [hmono, hanti, hQR]
    have h4 := mul_le_mul_of_nonneg_right h3 hinner
    push_cast at hric
    linarith only [hric, h4]
  · have hwB' : riemannianEDistOf (s n).metric (y n) w < ENNReal.ofReal
        ((ρ - 19 / 50) / Real.sqrt (metricScalarAt (s n).metric (y n))) := hwB
    refine lt_of_lt_of_le hwB' (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hm19, hN1, hh0pos]) hlam.le
  · have hp' : riemannianEDistOf (s n).metric (y n) p < ENNReal.ofReal
        (r / Real.sqrt (metricScalarAt (s n).metric (y n))) := hp
    refine lt_of_lt_of_le hp' (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hmr, hN1, hh0pos]) hlam.le
  · refine Volume.unscaled_centre_volume (s n).metric w W.Q_pos hvolW
      (h0 / Real.sqrt (metricScalarAt (s n).metric (y n))) (div_pos hh0pos hlam) ?_
    rw [hRw, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have e : h0 / Real.sqrt (metricScalarAt (s n).metric (y n)) *
        (Real.sqrt 2 * Real.sqrt (metricScalarAt (s n).metric (y n))) = Real.sqrt 2 * h0 := by
      rw [mul_left_comm, div_mul_cancel₀ _ hlam.ne']
    rw [e]
    linarith only [mul_le_mul_of_nonneg_right hs2b hh0pos.le, hh0β]

theorem hvc (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) :
    ∀ (s : ℕ → RegularSlice F.observation) (y z : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      Tendsto (fun n => metricScalarAt (s n).metric (z n) /
        metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      (∀ r : ℝ, ρ < r → ∀ᶠ n in atTop, z n ∈ riemannianBallOf (s n).metric (y n)
        (r / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      1 / 4 ≤ ρ →
      ∃ κ a₀ : ℝ, 0 < κ ∧ 0 < a₀ ∧ ∀ᶠ n in atTop,
        ∀ hy : 0 < metricScalarAt (s n).metric (y n), ∀ b : ℝ, 0 < b → b ≤ a₀ →
          ENNReal.ofReal (κ * b ^ 3) ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (s n).stage.Carrier
              (scaleMetric (metricScalarAt (s n).metric (y n)) hy (s n).metric)
              (riemannianBallOf (scaleMetric (metricScalarAt (s n).metric (y n)) hy (s n).metric)
                (y n) b) := by
  intro s y z ρ h1 h2 h3 h8 h9 h10 h11
  have hsq2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs2a : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs2 : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs2a
  have hgap : 0 < ρ - (Real.sqrt 2)⁻¹ / 4 := by linarith
  obtain ⟨v, hv, hev⟩ := exists_uniform_volume_lower_bound_of_high_scalar Hp s y z ρ h1 h2 h3 h8 h9 h10 h11
    ((ρ - (Real.sqrt 2)⁻¹ / 4) / 2) (by linarith) (by linarith)
  refine ⟨v, min 1 (ρ - (Real.sqrt 2)⁻¹ / 4 - (ρ - (Real.sqrt 2)⁻¹ / 4) / 2), hv,
    lt_min one_pos (by linarith), ?_⟩
  filter_upwards [hev] with n hn hy b hb hba
  have hlam : 0 < Real.sqrt (metricScalarAt (s n).metric (y n)) := Real.sqrt_pos.mpr hy
  have h := hn b hb hba (y n) (DifferentialGeometry.RicciFlow.LongTime.mem_riemannianBallOf_self _ _ (div_pos (by linarith) hlam))
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hscaled :=
    (DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_ball_ge_scaleMetric_iff
      (s n).metric (metricScalarAt (s n).metric (y n)) hy (y n)
      (b / Real.sqrt (metricScalarAt (s n).metric (y n))) (ENNReal.ofReal v)).mpr (by
        rw [hdim, ← ENNReal.ofReal_pow (div_pos hb hlam).le, ← ENNReal.ofReal_mul hv.le]
        exact h)
  have hscale : Real.sqrt (metricScalarAt (s n).metric (y n)) *
      (b / Real.sqrt (metricScalarAt (s n).metric (y n))) = b := mul_div_cancel₀ _ hlam.ne'
  rw [hscale, hdim] at hscaled
  simpa only [ENNReal.ofReal_mul hv.le, ENNReal.ofReal_pow hb.le] using hscaled

theorem hvw_slice (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (s : RegularSlice F.observation) (y : s.stage.Carrier)
      (hQ : 1 ≤ (sliceSlab F s).flow.scalar s.time y),
      (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ (sliceSlab F s).flow.scalar s.time y →
      ∀ (w : ((sliceSlab F s).restrictIncoming le_rfl
          (sliceSlab F s).lt le_rfl).terminalRegularOpen),
      riemannianEDistOf (scaleMetric ((sliceSlab F s).flow.scalar s.time y)
          (zero_lt_one.trans_le hQ)
          ((sliceSlab F s).endpointTerminalLimitMetric
            ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount))).metric)
        ⟨y, mem_slice_terminalRegularOpen F s y⟩ w < ⊤ →
      ∀ hw : Hp.C2 * (sliceSlab F s).flow.scalar s.time y < metricScalarAt
          ((sliceSlab F s).endpointTerminalLimitMetric
            ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount))).metric w,
      ∀ b : ℝ, 0 < b → b ≤ (Real.sqrt Hp.C2)⁻¹ →
        ENNReal.ofReal (κ * b ^ 3) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            ((sliceSlab F s).restrictIncoming le_rfl
              (sliceSlab F s).lt le_rfl).terminalRegularOpen
            (scaleMetric (metricScalarAt ((sliceSlab F s).endpointTerminalLimitMetric
                ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount))).metric w)
              ((mul_nonneg (zero_le_one.trans Hp.C2_ge_one) (zero_le_one.trans hQ)).trans_lt hw)
              ((sliceSlab F s).endpointTerminalLimitMetric
                ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount))).metric)
            (riemannianBallOf
              (scaleMetric (metricScalarAt ((sliceSlab F s).endpointTerminalLimitMetric
                ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount))).metric w)
              ((mul_nonneg (zero_le_one.trans Hp.C2_ge_one) (zero_le_one.trans hQ)).trans_lt hw)
              ((sliceSlab F s).endpointTerminalLimitMetric
                ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount))).metric)
              w b) := by
  have hC2 : 1 ≤ Hp.C2 := Hp.C2_ge_one
  obtain ⟨κ, hκ, hcv⟩ := centre_volume_of_witness.{u} Hp.epsilon Hp.C1 Hp.C2
    (zero_lt_one.trans_le hC2)
  refine ⟨κ, hκ, fun s y hQ hq w hd hw b hb hbC => ?_⟩
  let U : TopologicalSpace.Opens s.stage.Carrier :=
    ((sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt le_rfl).terminalRegularOpen
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)
  have : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 U := IsManifold.of_le (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (n := ∞) (by decide)
  have hUc : IsClosed (SetLike.coe U) := by
    have hU : (SetLike.coe U) = univ :=
      eq_univ_of_forall (mem_slice_terminalRegularOpen F s)
    rw [hU]
    exact isClosed_univ
  have hRy : (sliceSlab F s).flow.scalar s.time y = metricScalarAt s.metric y :=
    slice_flow_scalar F s y
  have hRw : metricScalarAt ((sliceSlab F s).endpointTerminalLimitMetric
      ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount))).metric w =
      metricScalarAt s.metric w.val := by
    rw [endpointTerminalLimitMetric_eq_restrictOpen]
    exact metricScalarAt_restrictOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) s.metric U w
  have hw' : Hp.C2 * metricScalarAt s.metric y < metricScalarAt s.metric w.val := by
    rw [← hRy, ← hRw]; exact hw
  have hy1 : 1 ≤ metricScalarAt s.metric y := hRy ▸ hQ
  have hfin : riemannianEDistOf s.metric y w.val < ⊤ := by
    have h := hd
    rw [edistOf_scale, endpointTerminalLimitMetric_eq_restrictOpen] at h
    have h' := ENNReal.lt_top_of_mul_ne_top_right h.ne
      (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hQ))).ne'
    exact (riemannianEDistOf_restrictOpen_of_isClosed s.metric U hUc _ w).symm.trans_lt h'
  have hcc : w.val ∈ connectedComponent y := by
    have hr : 0 < (riemannianEDistOf s.metric y w.val).toReal + 1 := by positivity
    have hmem : w.val ∈ riemannianBallOf s.metric y
        ((riemannianEDistOf s.metric y w.val).toReal + 1) := by
      change riemannianEDistOf s.metric y w.val < ENNReal.ofReal _
      exact (ENNReal.lt_ofReal_iff_toReal_lt hfin.ne).mpr (by linarith)
    exact (isPathConnected_riemannianBallOf s.metric y hr).isConnected.isPreconnected.subset_connectedComponent
      (DifferentialGeometry.RicciFlow.LongTime.mem_riemannianBallOf_self s.metric y hr) hmem
  have hRwn : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric w.val := by
    have h1 : metricScalarAt s.metric y ≤ Hp.C2 * metricScalarAt s.metric y :=
      le_mul_of_one_le_left (by linarith) hC2
    rw [hRy] at hq
    linarith
  obtain ⟨W, hWc⟩ := slice_canonical_above_neck Hp s w.val hRwn
  have hreq : W.alternative.requiresVolume := by
    cases hA : W.alternative with
    | neck _ => trivial
    | cap _ _ => trivial
    | positive _ _ _ => trivial
    | round whole _ =>
      exfalso
      have hyc : y ∈ connectedComponent (w.val : s.stage.Carrier) :=
        (connectedComponent_eq hcc).subset mem_connectedComponent
      have hyD : y ∈ W.domain.carrier := by
        rw [whole]
        exact hyc
      have hb1 := (W.scalar_bounds y hyD).1
      have hC2pos : 0 < Hp.C2 := zero_lt_one.trans_le hC2
      rw [inv_mul_le_iff₀ hC2pos] at hb1
      linarith
  have hvol := hcv W hWc hreq b hb hbC
  have key : ∀ m : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U, m = s.metric.restrictOpen U →
      ∀ (c : ℝ) (hc : 0 < c), c = metricScalarAt m w →
      ENNReal.ofReal (κ * b ^ 3) ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel U (scaleMetric c hc m)
        (riemannianBallOf (scaleMetric c hc m) w b) := by
    intro m hm c hc hcw
    subst hm
    rw [metricScalarAt_restrictOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) s.metric U w] at hcw
    subst hcw
    rw [← DifferentialGeometry.Geometry.Metric.Convergence.restrictOpen_scaleMetric]
    exact hvol.trans_eq (Analysis.Integration.Measure.riemannianVolumeMeasure_ball_restrictOpen_of_isClosed _ U hUc w b).symm
  exact key _ (endpointTerminalLimitMetric_eq_restrictOpen F s) _ _ rfl

end Slice

end DifferentialGeometry.RicciFlow.LongTime
end
end x_descaf_design_110_23

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Curvature.RicciRestriction
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem centre_volume_slice_transfer (s : RegularSlice F.observation) (y : s.stage.Carrier)
    (hQ : 0 < (sliceSlab F s).flow.scalar s.time y) (κ b : ℝ)
    (h : ∀ hy : 0 < metricScalarAt s.metric y, ENNReal.ofReal (κ * b ^ 3) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel s.stage.Carrier
        (scaleMetric (metricScalarAt s.metric y) hy s.metric)
        (riemannianBallOf (scaleMetric (metricScalarAt s.metric y) hy s.metric) y b)) :
    ENNReal.ofReal (κ * b ^ 3) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        ((sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt le_rfl).terminalRegularOpen
        (scaleMetric ((sliceSlab F s).flow.scalar s.time y) hQ
          ((sliceSlab F s).endpointTerminalLimitMetric
            ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount))).metric)
        (riemannianBallOf (scaleMetric ((sliceSlab F s).flow.scalar s.time y) hQ
          ((sliceSlab F s).endpointTerminalLimitMetric
            ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount))).metric)
          ⟨y, mem_slice_terminalRegularOpen F s y⟩ b) := by
  let U : TopologicalSpace.Opens s.stage.Carrier :=
    ((sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt le_rfl).terminalRegularOpen
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)
  have hUc : IsClosed (SetLike.coe U) := by
    have hU : (SetLike.coe U) = univ := eq_univ_of_forall (mem_slice_terminalRegularOpen F s)
    rw [hU]
    exact isClosed_univ
  have key : ∀ m : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U, m = s.metric.restrictOpen U →
      ∀ (c : ℝ) (hc : 0 < c), c = metricScalarAt s.metric y →
      ENNReal.ofReal (κ * b ^ 3) ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel U (scaleMetric c hc m)
        (riemannianBallOf (scaleMetric c hc m) ⟨y, mem_slice_terminalRegularOpen F s y⟩ b) := by
    intro m hm c hc hcy
    subst hm
    subst hcy
    rw [← DifferentialGeometry.Geometry.Metric.Convergence.restrictOpen_scaleMetric]
    exact (h hc).trans_eq (Analysis.Integration.Measure.riemannianVolumeMeasure_ball_restrictOpen_of_isClosed _ U hUc
      ⟨y, mem_slice_terminalRegularOpen F s y⟩ b).symm
  exact key _ (endpointTerminalLimitMetric_eq_restrictOpen F s) _ hQ (slice_flow_scalar F s y)

theorem sliceBound_kcan (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hKcap :
      ∀ A : ℝ, 0 < A → ∃ Q _T θ : ℝ, 1 ≤ Q ∧ 0 < θ ∧ ∀ Dcap : ℝ, DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap →
        ∃ T' : ℝ, ∀ s : RegularSlice F.observation, T' ≤ s.time → ∀ T₀ : ℝ, T' ≤ T₀ → T₀ ≤ s.time →
        ∀ (p : CutoffParameters)
          (records : ∀ i : Fin (sliceHistory F s).eventCount,
            T₀ - θ ≤ (sliceHistory F s).time i.succ →
            GeometricCutoffRecord (sliceHistory F s).toHistory i p),
          (p.delta = Hp.parameters.delta ∧ p.neckRadius = Hp.parameters.neckRadius ∧
            p.fixed = Hp.parameters.fixed ∧ p.recenterConstant = Hp.parameters.recenterConstant ∧
            32 * (Dcap + 1 + 4 * A) + 2 ≤ p.modelRadius ∧
            (∀ i hi b, LongTime.linkedCanonicalWindow ((records i hi).static b))) →
          ∀ y : s.stage.Carrier,
          (∃ (j : Fin (sliceHistory F s).eventCount)
              (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
              (hl : j.succ ≤ Fin.last (sliceHistory F s).eventCount)
              (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
                (Fin.last (sliceHistory F s).eventCount) hl y)
              (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
              (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
              B.point j.succ le_rfl hl = ((records j hj).static b).window x ∧ ‖x.val‖ < Dcap + 1 ∧
                s.time - (sliceHistory F s).time j.succ ≤
                  θ * (((records j hj).static b).neck.scale)⁻¹) →
          ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
            metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y)
    (Ctime : ℝ≥0) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime) (hP5 : hasEventuallyLinkedCanonicalWindows Hp)
    (heps : 13000 * (13000 * Hp.epsilon) ≤
      min (Geometry.Neck.neckModelTolerance ((1 / 4000000 : ℝ) / 26000)) (((1 / 4000000 : ℝ) / 26000) / 64))
    (A : ℝ) (hA : 0 < A) (s : ℕ → RegularSlice F.observation) (y : ∀ n, (s n).stage.Carrier)
    (h1 : Tendsto (fun n => (s n).time) atTop atTop)
    (h2 : ∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤ metricScalarAt (s n).metric (y n))
    (h3 : Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop)
    (h4 : ∀ n, ¬ capPtU Hp hKcap A (s n) (y n))
    (hQ : ∀ i, 1 ≤ (sliceSlab F (s i)).flow.scalar (s i).time (y i))
    {κ a₀ : ℝ} (hκ : 0 < κ) (ha₀ : 0 < a₀)
    (hvx : ∀ i, ∀ b : ℝ, 0 < b → b ≤ a₀ →
      ENNReal.ofReal (κ * b ^ 3) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          ((sliceSlab F (s i)).restrictIncoming le_rfl
            (sliceSlab F (s i)).lt le_rfl).terminalRegularOpen
          (scaleMetric ((sliceSlab F (s i)).flow.scalar (s i).time (y i))
            (zero_lt_one.trans_le (hQ i))
            ((sliceSlab F (s i)).endpointTerminalLimitMetric
              ((sliceHistory F (s i)).stage
                (Fin.last (sliceHistory F (s i)).eventCount))).metric)
          (riemannianBallOf (scaleMetric ((sliceSlab F (s i)).flow.scalar (s i).time (y i))
            (zero_lt_one.trans_le (hQ i))
            ((sliceSlab F (s i)).endpointTerminalLimitMetric
              ((sliceHistory F (s i)).stage
                (Fin.last (sliceHistory F (s i)).eventCount))).metric)
            ⟨y i, mem_slice_terminalRegularOpen F (s i) (y i)⟩ b)) :
    ∀ R : ℝ, 0 < R → ∃ B : ℝ, ∀ᶠ i in atTop,
      ∀ w : ((sliceSlab F (s i)).restrictIncoming le_rfl
          (sliceSlab F (s i)).lt le_rfl).terminalRegularOpen,
        riemannianEDistOf (scaleMetric ((sliceSlab F (s i)).flow.scalar (s i).time (y i))
          (zero_lt_one.trans_le (hQ i))
          ((sliceSlab F (s i)).endpointTerminalLimitMetric
            ((sliceHistory F (s i)).stage
              (Fin.last (sliceHistory F (s i)).eventCount))).metric)
          ⟨y i, mem_slice_terminalRegularOpen F (s i) (y i)⟩ w < ENNReal.ofReal R →
        metricScalarAt ((sliceSlab F (s i)).endpointTerminalLimitMetric
            ((sliceHistory F (s i)).stage
              (Fin.last (sliceHistory F (s i)).eventCount))).metric w /
          (sliceSlab F (s i)).flow.scalar (s i).time (y i) ≤ B := by
  classical
  have hTE := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  have hspec := (hKcap A hA).choose_spec.choose_spec.choose_spec
  have hθ : 0 < (hKcap A hA).choose_spec.choose_spec.choose := hspec.2.1
  obtain ⟨ε₀, hε₀, hsc⟩ := exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u}
    (DifferentialGeometry.Geometry.Neck.transitionEnd + 1) (by linarith only [hTE])
  have hζ : 0 < min (1 / 2 : ℝ) ε₀ := lt_min one_half_pos hε₀
  choose T5 hT5 using fun m : ℕ =>
    hP5 (32 * (DifferentialGeometry.Geometry.Neck.transitionEnd + 1 + m + 1 + 4 * A) + 2) (min (1 / 2) ε₀) 2 hζ
  let T' : ℕ → ℝ := fun m =>
    (hspec.2.2 (DifferentialGeometry.Geometry.Neck.transitionEnd + 1 + m) (dcapU_pos m)).choose
  let Thr : ℕ → ℝ := fun m => max (T' m) (T5 m + (hKcap A hA).choose_spec.choose_spec.choose)
  let Pn : ℕ → ℕ → Prop := fun n m => ∀ m' ≤ m, Thr m' ≤ (s n).time
  let mn : ℕ → ℕ := fun n => Nat.findGreatest (Pn n) n
  let D : ℕ → ℝ := fun n =>
    if Pn n 0 then DifferentialGeometry.Geometry.Neck.transitionEnd + 1 + (mn n : ℝ) else 0
  have hD : Tendsto D atTop atTop := by
    rw [tendsto_atTop]
    intro b
    obtain ⟨M, hM⟩ := exists_nat_ge b
    have hev : ∀ᶠ n in atTop, ∀ m' ∈ Set.Iic M, Thr m' ≤ (s n).time :=
      (Filter.eventually_all_finite (Set.finite_Iic M)).2 fun m' _ => h1.eventually_ge_atTop _
    filter_upwards [hev, eventually_ge_atTop M] with n hn hnM
    have hPM : Pn n M := fun m' hm' => hn m' hm'
    have h0 : Pn n 0 := fun m' hm' => hn m' (hm'.trans (Nat.zero_le M))
    have hle : M ≤ mn n := Nat.le_findGreatest hnM hPM
    have hle' : (M : ℝ) ≤ (mn n : ℝ) := by exact Nat.cast_le.mpr hle
    simp only [D, h0, ↓reduceIte]
    linarith only [hTE, hM, hle']
  have hq : ∀ i, (Hp.parameters.neckRadius (s i).time ^ 2)⁻¹ ≤
      (sliceSlab F (s i)).flow.scalar (s i).time (y i) := fun i => by
    rw [slice_flow_scalar]; exact h2 i
  have htime : Tendsto (fun i => (sliceSlab F (s i)).flow.scalar (s i).time (y i) * (s i).time)
      atTop atTop := by
    simp_rw [slice_flow_scalar]
    exact h3.atTop_mul_atTop₀ h1
  have hQlim : Tendsto (fun i => (sliceSlab F (s i)).flow.scalar (s i).time (y i))
      atTop atTop := by
    simp_rw [slice_flow_scalar]
    exact h3
  obtain ⟨phi, hadm, hphi⟩ := slice_pinching Hp
  obtain ⟨κw, hκw, hvwS⟩ := hvw_slice Hp
  have hβ : 0 < (Real.sqrt Hp.C2)⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le Hp.C2_ge_one))
  refine exists_normalized_scalar_bound_of_chain_traces_kcan
    (fun i => sliceHistory F (s i)) (fun i => (s i).time) (fun i => sliceSlab F (s i))
    (fun i => sliceSlab_initial F (s i)) Ctime
    ⟨Hp.C2, zero_le_one.trans Hp.C2_ge_one⟩ (fun i => (Hp.parameters.neckRadius (s i).time ^ 2)⁻¹)
    (fun i => inv_pos.mpr (pow_pos (Hp.parameters.neckRadius_pos _ (s i).positive.le) 2))
    (fun i j w t ht hw => sliceHistory_eventSlabsDerivative Hp (s i) Ctime _ hP2 le_rfl j
      (Fin.castSucc_lt_last j) w t ht hw)
    (fun i w t ht hw => sliceSlab_derivative Hp (s i) Ctime _ hP2 le_rfl w t ht hw)
    (fun i w t ht hw v => sliceSlab_gradient Hp (s i) _ le_rfl w t ht hw v)
    (fun i => ⟨y i, mem_slice_terminalRegularOpen F (s i) (y i)⟩) hQ hq hQlim hadm
    (fun i j => (hphi (s i)).1 j) (fun i => (hphi (s i)).2.2)
    (κ := min κ κw) (a₀ := min a₀ (Real.sqrt Hp.C2)⁻¹) (Kv := Hp.C2)
    (lt_min hκ hκw) (lt_min ha₀ hβ)
    (fun i b hb hba => (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (pow_nonneg hb.le 3))).trans
        (hvx i b hb (hba.trans (min_le_left _ _))))
    (zero_le_one.trans Hp.C2_ge_one)
    (fun i w hd hw b hb hba => (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_right _ _) (pow_nonneg hb.le 3))).trans
        (hvwS (s i) (y i) (hQ i) (hq i) w hd hw b hb (hba.trans (min_le_right _ _))))
    heps
    (fun i w hw => sliceSlab_canonical Hp (s i) w hw) htime (Kc := 1) (lam := 0) le_rfl hθ
    D hD ?_
  intro i N pp δ' M τ hp0 hδ hch hb hKc hM1 hτ0 hτt hC h4' hDi k hk w hw
  rw [zero_div, zero_add] at hDi
  have hX : 0 ≤ Real.sqrt (8 * M) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * τ) *
        ∑ k ∈ Finset.range (N + 1), δ' k := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range (N + 1), δ' k :=
      Finset.sum_nonneg fun k hk => (hδ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).le
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hsum
  have hDn : 0 < D i := by linarith only [hTE, hX, hDi]
  have h0 : Pn i 0 := by
    by_contra h0
    simp only [D, h0, ↓reduceIte] at hDn
    exact lt_irrefl _ hDn
  have hDeq : D i = DifferentialGeometry.Geometry.Neck.transitionEnd + 1 + (mn i : ℝ) := by simp only [D, h0, ↓reduceIte]
  have hPm : Pn i (mn i) := Nat.findGreatest_spec (Nat.zero_le i) h0
  have hThr := hPm (mn i) le_rfl
  have hT'le : T' (mn i) ≤ (s i).time := (le_max_left _ _).trans hThr
  have hT5le : T5 (mn i) + (hKcap A hA).choose_spec.choose_spec.choose ≤ (s i).time :=
    (le_max_right _ _).trans hThr
  obtain ⟨p, hpd, hpn, hpf, hpc, hRp, hζp, hmp, recs, hlink⟩ := hT5 (mn i) (sliceIndex F (s i))
  let H₀ := F.tower.history (sliceIndex F (s i))
  let k₀ := sliceStage F (s i)
  let records : ∀ j : Fin (sliceHistory F (s i)).eventCount,
      (s i).time - (hKcap A hA).choose_spec.choose_spec.choose ≤
        (sliceHistory F (s i)).time j.succ →
      GeometricCutoffRecord (sliceHistory F (s i)).toHistory j p := fun j hj =>
    H₀.geometricCutoffRecordOfPrefix k₀
      (recs (Fin.castLE (Nat.le_of_lt_succ k₀.isLt) j) (by
        have h' : T5 (mn i) ≤ (sliceHistory F (s i)).time j.succ := by
          linarith only [hT5le, hj]
        exact h'))
  have hcan : ∀ j hj b, ((records j hj).static b).hasCanonicalWindow := fun j hj b =>
    linkedCanonicalWindow_hasCanonicalWindow _ (hlink _ _ b)
  have hm0 : (0 : ℝ) ≤ (mn i : ℝ) := Nat.cast_nonneg _
  have hmodel : DifferentialGeometry.Geometry.Neck.transitionEnd + 1 ≤ p.modelRadius := by
    linarith only [hRp, hm0, hA, hTE]
  have hDm : D i ≤ p.modelRadius := by
    rw [hDeq]
    linarith only [hRp, hm0, hA, hTE]
  obtain ⟨hpin1, hpin2, -⟩ := hphi (s i)
  have hqM : (Hp.parameters.neckRadius (s i).time ^ 2)⁻¹ ≤ M :=
    (hq i).trans (by simpa only [one_mul] using hKc)
  refine chain_traces_of_not_capWindowPoint_of_closedSlab (sliceHistory F (s i)) rfl
    (sliceSlab F (s i)) (sliceSlab_initial F (s i))
    ((s i).time - (hKcap A hA).choose_spec.choose_spec.choose) (by linarith only [hθ])
    records hcan (fun j hj b z => hsc _ hmodel (hζp.trans (min_le_right _ _)) hmp _
      (hcan j hj b) z) (hζp.trans (min_le_left _ _)) hadm hpin1 hpin2
    (sliceHistory_eventSlabsDerivative Hp (s i) Ctime _ hP2 le_rfl)
    (sliceSlab_derivative Hp (s i) Ctime _ hP2 le_rfl) hDm le_rfl (y i) ?_
    (Nc := 0) (fun _ => y i) (fun _ => 1) rfl (fun k hk => absurd hk (Nat.not_lt_zero k))
    (fun k hk => absurd hk (Nat.not_lt_zero k)) (Mc := 0) (lamc := 0)
    (fun k hk => absurd hk (Nat.not_lt_zero k)) (by simp)
    N pp δ' M τ hp0 hδ hch hb (by linarith only [hKc, hM1]) hqM hM1 hτ0 hτt hC h4' ?_ k hk w hw
  · rw [hDeq]
    intro hw'
    refine h4 i ⟨mn i, ?_⟩
    unfold kcapPt
    rw [dite_eq_left hA]
    exact ⟨(s i).time, hT'le, le_rfl, p, records,
      ⟨hpd, hpn, hpf, hpc, hRp, fun j hj b => hlink _ _ b⟩, hw'⟩
  · rw [zero_add]
    exact hDi

theorem no_normalized_scalar_blowup_of_not_cap_point (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hKcap :
      ∀ A : ℝ, 0 < A → ∃ Q _T θ : ℝ, 1 ≤ Q ∧ 0 < θ ∧ ∀ Dcap : ℝ, DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap →
        ∃ T' : ℝ, ∀ s : RegularSlice F.observation, T' ≤ s.time → ∀ T₀ : ℝ, T' ≤ T₀ → T₀ ≤ s.time →
        ∀ (p : CutoffParameters)
          (records : ∀ i : Fin (sliceHistory F s).eventCount,
            T₀ - θ ≤ (sliceHistory F s).time i.succ →
            GeometricCutoffRecord (sliceHistory F s).toHistory i p),
          (p.delta = Hp.parameters.delta ∧ p.neckRadius = Hp.parameters.neckRadius ∧
            p.fixed = Hp.parameters.fixed ∧ p.recenterConstant = Hp.parameters.recenterConstant ∧
            32 * (Dcap + 1 + 4 * A) + 2 ≤ p.modelRadius ∧
            (∀ i hi b, LongTime.linkedCanonicalWindow ((records i hi).static b))) →
          ∀ y : s.stage.Carrier,
          (∃ (j : Fin (sliceHistory F s).eventCount)
              (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
              (hl : j.succ ≤ Fin.last (sliceHistory F s).eventCount)
              (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
                (Fin.last (sliceHistory F s).eventCount) hl y)
              (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
              (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
              B.point j.succ le_rfl hl = ((records j hj).static b).window x ∧ ‖x.val‖ < Dcap + 1 ∧
                s.time - (sliceHistory F s).time j.succ ≤
                  θ * (((records j hj).static b).neck.scale)⁻¹) →
          ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
            metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y)
    (Ctime : ℝ≥0) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime) (hP5 : hasEventuallyLinkedCanonicalWindows Hp)
    (heps : 13000 * (13000 * Hp.epsilon) ≤
      min (Geometry.Neck.neckModelTolerance ((1 / 4000000 : ℝ) / 26000)) (((1 / 4000000 : ℝ) / 26000) / 64)) :
      ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y z : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ n, ¬ capPtU Hp hKcap A (s n) (y n)) →
      0 ≤ ρ → ρ ≤ A →
      (∀ n, z n ∈ riemannianBallOf (s n).metric (y n)
        (A / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      Tendsto (fun n => metricScalarAt (s n).metric (z n) /
        metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      (∀ r : ℝ, ρ < r → ∀ᶠ n in atTop, z n ∈ riemannianBallOf (s n).metric (y n)
        (r / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      1 / 4 ≤ ρ →
      (∃ κ : ℝ, 0 < κ ∧ ∀ lam : ℝ, 1 < lam → ∀ r : ℝ, ρ < r → ∀ᶠ n in atTop,
          ∃ w : (s n).stage.Carrier,
            w ∈ riemannianBallOf (s n).metric (y n)
              (r / Real.sqrt (metricScalarAt (s n).metric (y n))) ∧
            metricScalarAt (s n).metric w = lam * metricScalarAt (s n).metric (y n) ∧
            ∃ hR : (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ < metricScalarAt (s n).metric w,
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (s n).metric Hp.epsilon Hp.C1 Hp.C2 w,
              W.capTubeHasNeckChart Hp.epsilon ∧
              (W.alternative.requiresVolume → ∀ b : ℝ, 0 < b → b ≤ (Real.sqrt Hp.C2)⁻¹ →
                ENNReal.ofReal (κ * b ^ 3) ≤
                  riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (s n).stage.Carrier
                    (scaleMetric (metricScalarAt (s n).metric w) W.Q_pos (s n).metric)
                    (riemannianBallOf
                      (scaleMetric (metricScalarAt (s n).metric w) W.Q_pos (s n).metric) w b)) ∧
              ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
                ∃ (U : TopologicalSpace.Opens (s n).stage.Carrier) (hxU : w ∈ U)
                  (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U)),
                  IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed
                      ((s n).time - (metricScalarAt (s n).metric w)⁻¹) (s n).time
                      (sub_le_self _ (inv_nonneg.mpr
                        (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) ∧ S.metric (s n).time = (s n).metric.restrictOpen U ∧
                  Nonempty (StrongNeck S (Analysis.TimeInterval.RealTimeInterval.closed
                      ((s n).time - (metricScalarAt (s n).metric w)⁻¹) (s n).time
                      (sub_le_self _ (inv_nonneg.mpr
                        (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) Hp.epsilon ⟨w, hxU⟩ (s n).time)) →
      False := by
  intro A hA s y z ρ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨κ, a₀, hκ, ha₀, hev⟩ := hvc Hp s y z ρ h1 h2 h3 h8 h9 h10 h11
  obtain ⟨N, hN⟩ := ((h3.eventually_ge_atTop 1).and hev).exists_forall_of_atTop
  have hsh : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  have hQ : ∀ i, 1 ≤ (sliceSlab F (s (i + N))).flow.scalar (s (i + N)).time (y (i + N)) :=
    fun i => by rw [slice_flow_scalar]; exact (hN _ (Nat.le_add_left N i)).1
  obtain ⟨B, hB⟩ := sliceBound_kcan Hp hKcap Ctime hP2 hP5 heps A hA (fun n => s (n + N))
    (fun n => y (n + N)) (h1.comp hsh) (fun n => h2 (n + N)) (h3.comp hsh) (fun n => h4 (n + N))
    hQ hκ ha₀ (fun i b hb hba => centre_volume_slice_transfer (s (i + N)) (y (i + N))
      (zero_lt_one.trans_le (hQ i)) κ b (fun hy => (hN _ (Nat.le_add_left N i)).2 hy b hb hba))
    (ρ + 1) (by linarith)
  obtain ⟨i, hBi, hzi, hgt⟩ := (hB.and ((hsh.eventually (h10 (ρ + 1) (by linarith))).and
    (hsh.eventually (h8.eventually_gt_atTop B)))).exists
  have hpos : 0 < metricScalarAt (s (i + N)).metric (y (i + N)) :=
    zero_lt_one.trans_le (hN _ (Nat.le_add_left N i)).1
  have hd := Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
    (s (i + N)).metric
    ((sliceSlab F (s (i + N))).restrictIncoming le_rfl
      (sliceSlab F (s (i + N))).lt le_rfl).terminalRegularOpen
    ⟨y (i + N), mem_slice_terminalRegularOpen F (s (i + N)) (y (i + N))⟩
    ⟨z (i + N), mem_slice_terminalRegularOpen F (s (i + N)) (z (i + N))⟩
    (fun w _ => mem_slice_terminalRegularOpen F (s (i + N)) w) hzi
  have hsq : Real.sqrt (metricScalarAt (s (i + N)).metric (y (i + N))) *
      ((ρ + 1) / Real.sqrt (metricScalarAt (s (i + N)).metric (y (i + N)))) = ρ + 1 :=
    mul_div_cancel₀ _ (Real.sqrt_pos.2 hpos).ne'
  have hm := hBi ⟨z (i + N), mem_slice_terminalRegularOpen F (s (i + N)) (z (i + N))⟩ (by
    rw [edistOf_scale, endpointTerminalLimitMetric_eq_restrictOpen, slice_flow_scalar, ← hsq,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 hpos)).ne'
      ENNReal.ofReal_ne_top).mpr hd)
  rw [endpointTerminalLimitMetric_eq_restrictOpen, slice_flow_scalar] at hm
  let U : TopologicalSpace.Opens (s (i + N)).stage.Carrier :=
    ((sliceSlab F (s (i + N))).restrictIncoming le_rfl
      (sliceSlab F (s (i + N))).lt le_rfl).terminalRegularOpen
  have : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 U := IsManifold.of_le (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (n := ∞) (by decide)
  have hsc := metricScalarAt_restrictOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (s (i + N)).metric U
    ⟨z (i + N), mem_slice_terminalRegularOpen F (s (i + N)) (z (i + N))⟩
  have hz : metricScalarAt (s (i + N)).metric (z (i + N)) /
      metricScalarAt (s (i + N)).metric (y (i + N)) ≤ B :=
    (congrArg (· / metricScalarAt (s (i + N)).metric (y (i + N))) hsc.symm).trans_le hm
  linarith

end DifferentialGeometry.RicciFlow.LongTime
