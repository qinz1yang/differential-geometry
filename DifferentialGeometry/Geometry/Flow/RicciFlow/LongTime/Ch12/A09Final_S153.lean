import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.LateCutFamilyOfCoresV5_S69
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HfamV5_O75
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HoneV5_O75
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HEndSfamV5Slack_O75
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CoresBranchPersist_O21
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.EmptyThickCores_S37
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HfamPackaging_O33
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.A13WiringK_S46
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.MicroPointwiseAssemblyK_S113
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CapWindowZCMain_S64
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CapKcapMain_S73
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.MicroZeroOrderDoubled_O23
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.MicroLowPoint_S33
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.KcapPt_O29
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.KcoreAssembly_O31
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL84GlueKappa_O22
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL84Pinch_O16
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.L862KappaCert_O28
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HtraceU_O56
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HfamSlack_O80
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HnegDefect_S135
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HEndSfamSlack_O80
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HoneSlack_O80
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HLTF04StrongV2_S121
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HWBClosed_S121
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HWAAssemble_S132
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HDdPatch_S128
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HDrift_S145
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HLowMain_S114
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HvolW_S100
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HScaleExact_S119
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL82ClaimMain_O36
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.L862HG2cV3_O63
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.L862HSeed_S139
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HFrontSlice_S148
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HTraceBall_S138
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.BallBound_S141
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HKL70DirectV2_O72
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HFEVol_S127
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HFEGlue_S133
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HTSAssembly_S113
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HBirthReduce_S134
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HShiftReduce_S131
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HShiftReduceV4_S137
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.ZTAssembly_S113
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.ThickSeedBridge_S38
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.LTF03Wiring_S32
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.W2Assembly_CX2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.ThickWBFam_O81
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.L862KL82R_O79
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HZTWire_S150

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem A09_of_supplies_S153 {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (hHG03 : ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H))
    (Hp : AnalyticSurgeryProfile F δ)
    (hP1 : P1_O2 Hp) (Ctime : ℝ≥0) (hP2 : P2_O2 Hp Ctime) (hP3 : P3_O2 Hp) (hP4 : P4_O2 Hp)
    (hP6 : P6_S23 Hp) (hP5 : P5Linked_O13 Hp)
    (hcompat : CompatibleUpgradedCapRecords_S58 Hp)
    (hStrong : ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ x : s.stage.Carrier,
      ∀ hR : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
      ∃ W : SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 x,
        W.capTubeHasNeckChart Hp.epsilon ∧
        ∀ nk, W.alternative = SpatialCanonicalAlternative.neck nk →
          ∃ (U : TopologicalSpace.Opens s.stage.Carrier) (hxU : x ∈ U)
            (S : SolutionOn (I := ThreeModel) (M := U)
              (RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
                (sub_le_self _ (inv_nonneg.mpr
                  (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le)))),
            IsSolutionOn S ∧ S.base.metric s.time = s.metric.restrictOpen U ∧
            Nonempty (StrongNeck S Hp.epsilon ⟨x, hxU⟩ s.time))
    (hprof : Hp.parameters.modelAccuracy ≤ (hscale_of_prof_S119.{u}).choose ∧
      2 ≤ Hp.parameters.modelOrder ∧ StandardCap.transitionEnd + 1 ≤ Hp.parameters.modelRadius)
    (heps : 13000 * (13000 * Hp.epsilon) ≤
      min (neckModelTolerance ((1 / 4000000 : ℝ) / 26000)) (((1 / 4000000 : ℝ) / 26000) / 64))
    (hRFCa : ∀ (s : RegularSlice F.observation) (pp : CutoffParameters),
      pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
      pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
      StandardCap.transitionEnd + 3 < pp.modelRadius → pp.modelAccuracy ≤ 3 / 4 →
      4 ≤ pp.modelOrder →
      ∀ (i : Fin (sliceHistoryR_O3 F s).eventCount)
        (R : GeometricCutoffRecord (sliceHistoryR_O3 F s).toHistory i pp),
        (∀ b, linkedCanonicalWindow_O2 (R.static b)) →
        ∀ y ∈ frontier (range ((sliceHistoryR_O3 F s).toHistory.event i).oldOutput),
          ∃ (b : ((sliceHistoryR_O3 F s).toHistory.event i).RetainedBoundaryIndex)
            (c : neckRetainedCollar (R.static b).delta), c.1.2 ≤ 1 ∧
              (R.static b).inclusion ((R.static b).witness.retained c) = y)
    (hCapWin : ∀ (θ Dcap : ℝ), StandardCap.transitionEnd + 3 < Dcap → ∃ (Tc εc : ℝ), 0 < εc ∧
      ∀ s : RegularSlice F.observation, Tc ≤ s.time → ∀ T₀ : ℝ, Tc ≤ T₀ → T₀ ≤ s.time →
      ∀ (pp : CutoffParameters)
        (records : ∀ i : Fin (sliceHistoryR_O3 F s).eventCount,
          T₀ - θ ≤ (sliceHistoryR_O3 F s).time i.succ →
          GeometricCutoffRecord (sliceHistoryR_O3 F s).toHistory i pp),
        pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
        pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
        32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
        pp.modelAccuracy ≤ εc → 4 ≤ pp.modelOrder →
        (∀ i hi b, linkedCanonicalWindow_O2 ((records i hi).static b)) →
      ∀ (j : Fin (sliceHistoryR_O3 F s).eventCount)
        (hj : T₀ - θ ≤ (sliceHistoryR_O3 F s).time j.succ)
        (b : ((sliceHistoryR_O3 F s).toHistory.event j).RetainedBoundaryIndex) (z : ThreeBall),
        ∃ x : standardCapWindow pp.modelRadius, ‖x.val‖ < Dcap - 1 + 1 ∧
          ((records j hj).static b).window x =
            ((records j hj).static b).inclusion (((records j hj).static b).witness.cap z))
    (hHG06 : ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) (η : ℝ), 0 < η →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ n : ℕ, ξ = 1 / ((n : ℝ) + 1) ∧ η⁻¹ < ξ⁻¹ ∧
        ∀ (H' : FiniteVolumeHyperbolicModel.{u}) (Tr : HyperbolicTruncation H)
          (Tr' : HyperbolicTruncation H'), Tr.count ≤ Tr'.count →
        ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
          riemannianClosedBallOf H.metric o ξ⁻¹ ⊆ U →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
          (∀ k : ℕ, k ≤ n + 1 → ∀ p ∈ riemannianClosedBallOf H.metric o ξ⁻¹,
            ckErr_O19 H H'.metric 1 f k p < ξ / 3) →
          ∃ e : H.Carrier ≃ H'.Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
            ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
            (∀ p, localPullInner H'.metric e p = H.metric.inner p) ∧
            ∀ p ∈ riemannianClosedBallOf H.metric o η⁻¹,
              riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal η)
    (hMGL : ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ H : FiniteVolumeHyperbolicModel.{u}, ∃ x : H.Carrier,
      ∀ y ∈ riemannianBallOf H.metric x a, ENNReal.ofReal c ≤ ballVolume H.metric y 2)
    : Nonempty (LateCutFamily F K slices) := by
  classical
  obtain ⟨Kth, hKth, hthickW'F⟩ := thickWB_fam_O81 F
  have hscale := (hscale_of_prof_S119.{u}).choose_spec.2 Hp hprof
  have hKL82 := kl82_1_O36.{u}
  have hG2c := hG2c_R_closed_O79 Hp hdec hP2 hprof
  have hFront := hFront_S148 Hp hRFCa
  have hZT := hZT_S150 Hp hdec Ctime hP2 hFront hCapWin
  have hG2 := hG2_of_kl82_kappa_O22 Hp hdec hKL82 (hpinchS_O16 Hp) (hG2c_kappa_of_cert_O28 Hp hG2c)
  have hKcap := hKcap_S73 Hp hdec hP3 hcompat Ctime hP2
  have hKL70 := hKL70_direct_v2_O72 Hp hKcap Ctime hP2 hP5 heps
  have hcore := hcore_O31 Hp (capPtU_O56 Hp hKcap) hStrong hKL70
  have hcap := hcap_U_O56 Hp hKcap
  have hKcan := hKcan_v2_of_branchesA_O23 Hp (capPtU_O56 Hp hKcap) hcore hcap
  have hZ0 := micro_zero_order_doubled_v2_O23 Hp (micro_low_scalar_point_S33 Hp) hKcan
  have hpt := hptK_of_Z0_ZT_ZC_S113 Hp hP5 Ctime hP2 hZ0
    (fun Ctime' hP2' => by
      obtain ⟨θ, hθ, h⟩ := hZC_S64 Hp hdec hP3 hcompat Ctime' hP2'
      refine ⟨θ, hθ, fun Dcap C0 hD hC0 K' => ?_⟩
      obtain ⟨B, T, hBT⟩ := h Dcap C0 hD hC0 K'
      exact ⟨B, T, fun s hs T₀ h1 h2 pp rec h3 h4 h5 h6 h7 h8 y ρ hρ hZ0' hcap k hk =>
        hBT s hs T₀ h1 h2 pp rec ⟨h3, h4, h5, h6, h7, h8⟩ y ρ hρ hZ0' hcap k hk⟩) hZT
  obtain ⟨b, T, A, hb, hphys⟩ :=
    hW1_of_enhanced_K_S46 F K δ Hp hdec hP1 Ctime hP2 hP3 hP4
      (macroWholeBall_of_G2_CX2 Hp hdec hG2) (fun _ _ _ => microWholeBallK_of_pointwise_S44 Hp hpt K)
  have hW1 := exists_normalized_bound_of_physical_W1 F K b T A hb hphys
  have hW2 := W2_of_G2_CX2 Hp hdec hG2
  have hextract : ∀ hneg : EventuallyNegativeScalar_S13 F, ∀ w : ℝ,
      ThickSequenceHasHyperbolicSubsequence_S13 Hp hdec hneg w :=
    fun hneg w => thickSequenceHasHyperbolicSubsequence_S38 Hp hdec hneg
      (hLTF03_of_P6_W2_S32 Hp hdec hneg hP6 hW2) hW2 K hW1 w
  have hW1' := hW1
  obtain ⟨b1, T1, C1, h1, h2, h3⟩ := hW1'
  obtain ⟨B, ⟨base⟩⟩ := exists_bufferedCores_v2_O21 F (K + 4) hHG03
    (fun hn => no_thick_slice_points_of_not_negative_S37 Hp K hW1 hn)
    (hfam_v5_O75 F (K + 4) Kth hKth Hp hdec hHG03
      (fun hneg => hone_v5_O75 F (K + 4) Kth hKth
        (hLTF04Ico_strong_S121 Hp hdec hneg (hLTF03_of_P6_W2_S32 Hp hdec hneg hP6 hW2) hW2 ⟨b1, T1, C1, h1, h2, fun w hw s hs p r hr hrb hnc hbd hv k hk q hq =>
            h3 w hw s hs p r hr hrb hnc hbd hv k (hk.trans (Nat.zero_le K)) q hq⟩
          (hWA_S132 Hp hdec hneg (hLTF03_of_P6_W2_S32 Hp hdec hneg hP6 hW2) hW2 ⟨b1, T1, C1, h1, h2, fun w hw s hs p r hr hrb hnc hbd hv k hk q hq =>
            h3 w hw s hs p r hr hrb hnc hbd hv k (hk.trans (Nat.zero_le K)) q hq⟩ hprof) hWB_S121)
        Hp hscale hdec (hneg_S135 F)
        (hEndSfam_v5slack_O75 F Kth hHG03 hHG06 hthickW'F (fun w => hextract hneg w)))
      (fun wstar _hw count model start α Ω map hb Rold H S _hW Φ L hL =>
        hDd_of_patch_S128 F wstar 1 count model start map Rold H S Φ
          (fun i' => ⟨K + 4, α i', Ω i', hb.1 i', fun t ht => hb.2.1 i' t ht, hb.2.2.1 i',
            fun ε hε => hb.2.2.2.1 i' ε hε, fun t ht => hb.2.2.2.2.1 i' t ht,
            fun t ht => hb.2.2.2.2.2.1 i' t ht, fun t ht => hb.2.2.2.2.2.2.1 i' t ht,
            fun t ht k hk p hp => hb.2.2.2.2.2.2.2.1 i' t ht k hk p hp,
            fun t ht x hx => hb.2.2.2.2.2.2.2.2 i' t ht x hx⟩)
          (hdrift_S145 F count model start map Rold) L hL)
      hextract (HLOW_S114 F (K + 4))
      (hvolw_S100 F (K + 4) Hp (normalizedVolumeBounded_S13_unconditional_S10 Hp) hMGL))
  exact exists_late_cut_family_of_cores_v5_S69 F K hK δ hadm hdec slices htimes hnonempty B base

end DifferentialGeometry.RicciFlow.LongTime
