module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.FineCutNeckSupplyStrong
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryStrongNeckUniform
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HornChainBackwardTraces
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCoreFrontierDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalNeckGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HornSeparationSliceTransfer
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarSeparation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HornTerminalScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.InitialCurvatureLifespan
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalHornBlowupSequence
public import DifferentialGeometry.Topology.Sequences.DiagonalChoice
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HornCentralSphereSeparation

public section

section HornSliceSeparatedSides

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

open DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation (horn_sides_of_complementPair)

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_eventually_separated_sides_of_frontier_scalar_lt :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ), ε ≤ eta →
        ∀ (c : ConnectedComponents D.slab.terminalRegularOpen), c ∈ P.component →
        ∀ (e : P.hornIndex c) {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck D.terminal.metric δ k),
          δ ≤ ε → ⌊ε⁻¹⌋₊ + 1 ≤ k → N.center ∈ hornHalfRange P c e →
          (∀ w ∈ frontier (P.core c), 2 * metricScalarAt D.terminal.metric w < N.scale) →
          ∃ S V W : Set D.stage.Carrier, IsOpen V ∧ IsOpen W ∧ Disjoint V W ∧
            (∀ᶠ τ in 𝓝[<] D.endTime, ∀ z ∈ S,
              riemannianEDistOf (D.slab.flow.metric τ) N.center.val z ≤
                ENNReal.ofReal (7 / Real.sqrt (D.slab.flow.scalar τ N.center.val))) ∧
            ∀ {A : ℝ}, 0 < A →
              IsCompact (riemannianClosedBallOf D.terminal.metric N.center
                (4 * A / Real.sqrt (metricScalarAt D.terminal.metric N.center))) →
              (∀ w ∈ frontier (P.core c), ENNReal.ofReal
                  (2 * A / Real.sqrt (metricScalarAt D.terminal.metric N.center)) <
                riemannianEDistOf D.terminal.metric N.center w) →
              ∀ᶠ τ in 𝓝[<] D.endTime,
                riemannianClosedBallOf (D.slab.flow.metric τ) N.center.val
                    (3 * A / Real.sqrt (D.slab.flow.scalar τ N.center.val)) \ S ⊆ V ∪ W ∧
                ∃ p ∈ V, ∃ q ∈ W,
                  ENNReal.ofReal (A / Real.sqrt (D.slab.flow.scalar τ N.center.val)) ≤
                    riemannianEDistOf (D.slab.flow.metric τ) N.center.val p ∧
                  riemannianEDistOf (D.slab.flow.metric τ) N.center.val p <
                    ENNReal.ofReal (3 * A / Real.sqrt (D.slab.flow.scalar τ N.center.val)) ∧
                  ENNReal.ofReal (A / Real.sqrt (D.slab.flow.scalar τ N.center.val)) ≤
                    riemannianEDistOf (D.slab.flow.metric τ) N.center.val q ∧
                  riemannianEDistOf (D.slab.flow.metric τ) N.center.val q <
                    ENNReal.ofReal (3 * A / Real.sqrt (D.slab.flow.scalar τ N.center.val)) := by
  obtain ⟨eta, heta, hsep⟩ := exists_horn_neck_end_separation_tolerance.{u}
  have hα : (0 : ℝ) < 1 / 504 := by norm_num
  have hm := Geometry.Neck.neckModelTolerance_pos hα
  refine ⟨min (min eta (1 / 8646)) (Geometry.Neck.neckModelTolerance (1 / 504) / 2),
    lt_min (lt_min heta (by norm_num)) (by positivity), ?_⟩
  intro D ε Λ P hε c hc e δ k N hδ hk hcenter hfs
  have hε1 : ε ≤ min eta (1 / 8646) := hε.trans (min_le_left _ _)
  have hεsmall : ε ≤ 1 / 8646 := hε1.trans (min_le_right _ _)
  have hεpos : 0 < ε := N.delta_pos.trans_le hδ
  have hlarge : (1 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hεpos).mpr (by linarith only [hεsmall])
  have hfloor : 1 ≤ ⌊ε⁻¹⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hlarge)
  have hk2 : 2 ≤ k := by omega
  have hδs : δ ≤ 1 / 8646 := hδ.trans hεsmall
  have hfront : ∀ w ∈ frontier (P.core c),
      metricScalarAt D.terminal.metric w < (1 - 4323 * δ) * N.scale := by
    intro w hw
    have h := hfs w hw
    have hhalf : (1 / 2 : ℝ) * N.scale ≤ (1 - 4323 * δ) * N.scale :=
      mul_le_mul_of_nonneg_right (by linarith only [hδs]) N.scale_pos.le
    linarith only [h, hhalf]
  obtain ⟨Θ, hΘ, hmap⟩ := P.exists_neck_coordinates_in_horn_of_frontier_scalar_lt c hc e N hk2
    (hδs.trans (by norm_num)) hcenter hfront
  obtain ⟨p, R, -, hfl, hfr, -, hclr, -, -, hlo, hhi, -⟩ := hsep P (hε1.trans (min_le_left _ _))
    c e N hδ ((Nat.ceil_le_floor_add_one ε⁻¹).trans hk) Θ hΘ hmap
  obtain ⟨hVo, hsub, hleft, -, -⟩ := horn_sides_of_complementPair P c e p hclr hlo
  let c0 : neckCentralOpen δ := ⟨(N.sphereMark, 0), mem_univ _,
    neg_lt_zero.mpr (inv_pos.mpr N.delta_pos), inv_pos.mpr N.delta_pos⟩
  have hx : P.horn c e ((Θ c0).val.1, (Θ c0).val.2) = N.center := by
    change P.horn c e (Θ c0).val = N.center
    rw [hmap c0]
    exact N.marked
  have hs0 : 0 < (Θ c0).val.2 := (Θ c0).property.2
  have hbase0 : P.horn c e ((Θ c0).val.1, 0) ∈ frontier (P.core c) := by
    rw [P.horn_base_covers_boundary c hc]
    exact mem_iUnion.mpr ⟨e, (Θ c0).val.1, rfl⟩
  set V := P.positiveHornMap c e '' p.right with hVdef
  have hcovL : (N.chart '' {z | z.val.2 = 0})ᶜ ⊆ (closure V)ᶜ ∪ V := by
    intro w hwS
    by_cases hcl : w ∈ closure V
    · rcases hsub hcl with h | ⟨_, ⟨q, rfl⟩, rfl⟩
      · exact Or.inr h
      · refine absurd ⟨TopologicalSpace.Opens.inclusion (neckCentralOpen_le_buffer δ)
          ⟨(q, 0), mem_univ _, neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
            inv_pos.mpr N.delta_pos⟩, rfl, ?_⟩ hwS
        exact (hmap _).symm
    · exact Or.inl hcl
  have hΩ := D.slab.terminalRegularOpen.isOpen
  have hεm : ε ≤ Geometry.Neck.neckModelTolerance (1 / 504) / 2 := hε.trans (min_le_right _ _)
  have hkm : ⌈(Geometry.Neck.neckModelTolerance (1 / 504) / 2)⁻¹⌉₊ ≤ k :=
    (Nat.ceil_mono (inv_anti₀ hεpos hεm)).trans ((Nat.ceil_le_floor_add_one _).trans hk)
  have hneck := D.terminal.eventually_exists_spatialNeck_of_normalizedNeck N hα (by norm_num)
    (hδ.trans hεm) hkm
  refine ⟨Subtype.val '' (N.chart '' {z | z.val.2 = 0}), Subtype.val '' (closure V)ᶜ,
    Subtype.val '' V, hΩ.isOpenMap_subtype_val _ isClosed_closure.isOpen_compl,
    hΩ.isOpenMap_subtype_val _ hVo,
    (disjoint_image_iff Subtype.val_injective).mpr
      (disjoint_compl_left_iff_subset.mpr subset_closure), ?_, ?_⟩
  · filter_upwards [hneck] with τ hτ
    obtain ⟨nk, hnkmap⟩ := hτ
    rintro _ ⟨_, ⟨z0, hz0, rfl⟩, rfl⟩
    have hmem : (N.chart z0 : D.stage.Carrier) ∈ nk.map '' (univ ×ˢ ({0} : Set ℝ)) :=
      ⟨z0.val, ⟨mem_univ _, hz0⟩, hnkmap z0⟩
    exact nk.central_sphere_subset_closedBall hmem
  intro A hA hK hbase
  have hq : 0 < metricScalarAt D.terminal.metric N.center := N.scale_scalar ▸ N.scale_pos
  set q := metricScalarAt D.terminal.metric N.center with hqdef
  set sq := Real.sqrt q with hsqdef
  have hsq : 0 < sq := Real.sqrt_pos.mpr hq
  have hsq2 : sq ^ 2 = q := Real.sq_sqrt hq.le
  have hcpt : ∀ m : ℝ, 0 < m → m ≤ 4 →
      IsCompact (riemannianClosedBallOf D.terminal.metric N.center (m * A / sq)) := by
    intro m hm0 hm4
    refine hK.of_isClosed_subset
      (isClosed_le (continuous_riemannianEDist D.terminal.metric N.center) continuous_const)
      (riemannianClosedBallOf_mono _ _ ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm4 hA.le) hsq.le
  obtain ⟨a, b, ha, hb, hda, hdb⟩ := P.exists_horn_side_points_at_distance c e p
    (fun w hw => frontier_subset_closure (hfl.symm ▸ hw))
    (fun w hw => frontier_subset_closure (hfr.symm ▸ hw))
    (Θ c0).val.1 hs0 ⟨N.sphereMark, rfl⟩ (A := 2 * A / sq) (by positivity) (Real.exp_pos (-R))
    (by rw [hx]; exact hcpt 2 (by norm_num) (by norm_num)) (by rw [hx]; exact hbase _ hbase0)
    hlo hhi
  rw [hx] at hda hdb
  have hball := D.terminal.eventually_riemannianBallOf_subset_image_closedBall N.center
    (by positivity) (hcpt 4 (by norm_num) le_rfl)
  have hlow := D.terminal.eventually_riemannianBallOf_subset_image_closedBall N.center
    (by positivity) (hcpt (7 / 4) (by norm_num) (by norm_num))
  have hlt : ENNReal.ofReal (2 * A / sq) < ENNReal.ofReal (9 * A / (4 * sq)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
      rw [div_lt_div_iff₀ hsq (by positivity)]
      linarith only [mul_pos hA hsq])
  have hupa := D.terminal.eventually_riemannianEDistOf_lt N.center (P.positiveHornMap c e a)
    (hda ▸ hlt)
  have hupb := D.terminal.eventually_riemannianEDistOf_lt N.center (P.positiveHornMap c e b)
    (hdb ▸ hlt)
  have hscal : ∀ᶠ τ in 𝓝[<] D.endTime,
      |metricScalarAt (D.slab.flow.metric τ) N.center.val - q| < q / 10 := by
    have h := Metric.tendsto_nhds.mp (D.terminal.tendsto_metricScalarAt N.center) (q / 10)
      (by positivity)
    filter_upwards [h] with τ hτ
    rwa [Real.dist_eq] at hτ
  filter_upwards [hball, hlow, hupa, hupb, hscal] with τ hb4 hb7 hya hyb hs
  set gτ := D.slab.flow.metric τ with hgτ
  set Rτ := D.slab.flow.scalar τ N.center.val with hRτ
  have hRτq : Rτ = metricScalarAt gτ N.center.val := rfl
  rw [← hRτq] at hs
  have hs1 := abs_lt.mp hs
  have hRpos : 0 < Rτ := by linarith only [hs1.1, hq]
  set sR := Real.sqrt Rτ with hsRdef
  have hsR : 0 < sR := Real.sqrt_pos.mpr hRpos
  have hsRlo : 9 / 10 * sq ≤ sR :=
    (Real.le_sqrt (by positivity) hRpos.le).mpr (by nlinarith only [hs1.1, hsq2])
  have hsRhi : sR ≤ 4 / 3 * sq :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hs1.2, hsq2]⟩
  have hr4 : 3 * A / sR < 16 * (4 * A / sq) / 17 := by
    rw [show 16 * (4 * A / sq) / 17 = 64 * A / (17 * sq) by field_simp; ring,
      div_lt_div_iff₀ hsR (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsRlo hA.le, mul_pos hA hsq]
  have hr7 : A / sR < 16 * (7 / 4 * A / sq) / 17 := by
    rw [show 16 * (7 / 4 * A / sq) / 17 = 28 * A / (17 * sq) by field_simp; ring,
      div_lt_div_iff₀ hsR (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsRlo hA.le, mul_pos hA hsq]
  have hr9 : 9 * A / (4 * sq) ≤ 3 * A / sR := by
    rw [div_le_div_iff₀ (by positivity) hsR]
    linarith only [mul_le_mul_of_nonneg_left hsRhi hA.le]
  have hfar : ∀ w : D.slab.terminalRegularOpen,
      riemannianEDistOf D.terminal.metric N.center w = ENNReal.ofReal (2 * A / sq) →
      ENNReal.ofReal (A / sR) ≤ riemannianEDistOf gτ N.center.val w.val := by
    intro w hw
    by_contra hcon
    have hmem : riemannianEDistOf gτ N.center.val w.val <
        ENNReal.ofReal (16 * (7 / 4 * A / sq) / 17) :=
      lt_of_lt_of_le (not_le.mp hcon) (ENNReal.ofReal_le_ofReal hr7.le)
    obtain ⟨w', hw', hww⟩ := hb7 hmem
    rw [Subtype.val_injective hww] at hw'
    change riemannianEDistOf D.terminal.metric N.center w ≤ _ at hw'
    rw [hw, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hw'
    exact absurd hw' (not_le.mpr (div_lt_div_of_pos_right (by linarith only [hA]) hsq))
  refine ⟨?_, _, ⟨P.positiveHornMap c e a, fun hcl => disjoint_left.mp hleft ⟨a, ha, rfl⟩ hcl,
    rfl⟩, _, ⟨P.positiveHornMap c e b, ⟨b, hb, rfl⟩, rfl⟩, hfar _ hda,
    hya.trans_le (ENNReal.ofReal_le_ofReal hr9), hfar _ hdb,
    hyb.trans_le (ENNReal.ofReal_le_ofReal hr9)⟩
  rintro w ⟨hwB, hwS⟩
  have hwB' : riemannianEDistOf gτ N.center.val w < ENNReal.ofReal (16 * (4 * A / sq) / 17) :=
    lt_of_le_of_lt hwB ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hr4)
  obtain ⟨w', -, rfl⟩ := hb4 hwB'
  have hw' : w' ∈ (N.chart '' {z | z.val.2 = 0})ᶜ := fun h => hwS ⟨w', h, rfl⟩
  rcases hcovL hw' with h | h
  · exact Or.inl ⟨w', h, rfl⟩
  · exact Or.inr ⟨w', h, rfl⟩

end DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation

end

end HornSliceSeparatedSides

section FineCutNeckSupplyTolerances

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature

universe u

theorem exists_fineCutNeckSupplyStrong_tolerances :
    ∃ eta εcone : ℝ, 0 < eta ∧ 0 < εcone ∧ εcone ≤ eta ∧ εcone ≤ 1 / 1000 ∧
    (∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) (k : Fin (H.eventCount + 1))
      {s : ℝ} (G : (H.stage k).IncomingSlab (H.time k) s) (L : G.TerminalLimitMetric)
      (hsing : G.SingularEndpoint) (parameters : Surgery.Topology.CutoffParameters) {εP Λ : ℝ}
      (P : TerminalCorePresentation
        { stage := H.stage k
          startTime := H.time k
          endTime := s
          startTime_nonneg := H.toHistory.time_nonneg k
          startTime_lt_endTime := G.lt
          slab := G
          terminal := L
          singular := hsing
          parameters := parameters } εP Λ), εP ≤ eta →
    ∀ (c : ConnectedComponents G.terminalRegularOpen) (e : P.hornIndex c)
      {B : Set G.terminalRegularOpen}, IsCompact B → B ⊆ P.hornHalfRange c e →
    ∀ {ε ε₁ C1 C2 qcan : ℝ}, 0 < ε → ε ≤ eta →
      (∀ x ∈ B, 4 * C2 * (Λ * (P.coreRadius ^ 2)⁻¹) < metricScalarAt L.metric x) →
      (∀ x ∈ B, qcan < metricScalarAt L.metric x) →
      H.StronglyCanonicalBefore k G ε ε₁ C1 C2 qcan s →
      ∀ᶠ t in 𝓝[<] s, ∀ x ∈ B, H.toHistory.HistoryStrongNeck k G ε₁ x.val t) ∧
    (∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ), ε ≤ eta →
    ∀ (c : ConnectedComponents D.slab.terminalRegularOpen), c ∈ P.component →
    ∀ (e : P.hornIndex c) {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck D.terminal.metric δ k),
      δ ≤ ε → ⌊ε⁻¹⌋₊ + 1 ≤ k → N.center ∈ P.hornHalfRange c e →
    ∀ (W : Set D.slab.terminalRegularOpen) {cQ U : ℝ}, IsOpen W → IsConnected W →
      frontier W = N.chart '' {z | z.val.2 = 0} →
      2 * (Λ * (P.coreRadius ^ 2)⁻¹) < cQ →
      (∀ z ∈ closure W, cQ ≤ metricScalarAt D.terminal.metric z ∧
        metricScalarAt D.terminal.metric z ≤ U) →
      False) ∧
    (∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ), ε ≤ eta →
      ∀ (c : ConnectedComponents D.slab.terminalRegularOpen), c ∈ P.component →
      ∀ (e : P.hornIndex c) {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck D.terminal.metric δ k),
        δ ≤ ε → ⌊ε⁻¹⌋₊ + 1 ≤ k → N.center ∈ P.hornHalfRange c e →
        (∀ w ∈ frontier (P.core c), 2 * metricScalarAt D.terminal.metric w < N.scale) →
        ∃ S V W : Set D.stage.Carrier, IsOpen V ∧ IsOpen W ∧ Disjoint V W ∧
          (∀ᶠ τ in 𝓝[<] D.endTime, ∀ z ∈ S,
            riemannianEDistOf (D.slab.flow.metric τ) N.center.val z ≤
              ENNReal.ofReal (7 / Real.sqrt (D.slab.flow.scalar τ N.center.val))) ∧
          ∀ {A : ℝ}, 0 < A →
            IsCompact (riemannianClosedBallOf D.terminal.metric N.center
              (4 * A / Real.sqrt (metricScalarAt D.terminal.metric N.center))) →
            (∀ w ∈ frontier (P.core c), ENNReal.ofReal
                (2 * A / Real.sqrt (metricScalarAt D.terminal.metric N.center)) <
              riemannianEDistOf D.terminal.metric N.center w) →
            ∀ᶠ τ in 𝓝[<] D.endTime,
              riemannianClosedBallOf (D.slab.flow.metric τ) N.center.val
                  (3 * A / Real.sqrt (D.slab.flow.scalar τ N.center.val)) \ S ⊆ V ∪ W ∧
              ∃ p ∈ V, ∃ q ∈ W,
                ENNReal.ofReal (A / Real.sqrt (D.slab.flow.scalar τ N.center.val)) ≤
                  riemannianEDistOf (D.slab.flow.metric τ) N.center.val p ∧
                riemannianEDistOf (D.slab.flow.metric τ) N.center.val p <
                  ENNReal.ofReal (3 * A / Real.sqrt (D.slab.flow.scalar τ N.center.val)) ∧
                ENNReal.ofReal (A / Real.sqrt (D.slab.flow.scalar τ N.center.val)) ≤
                  riemannianEDistOf (D.slab.flow.metric τ) N.center.val q ∧
                riemannianEDistOf (D.slab.flow.metric τ) N.center.val q <
                  ENNReal.ofReal (3 * A / Real.sqrt (D.slab.flow.scalar τ N.center.val))) := by
  obtain ⟨eta₁, heta₁, h₁⟩ :=
    Surgery.Topology.RetainedCoreHistory.eventually_forall_historyStrongNeck_of_subset_hornHalfRange.{u}
  obtain ⟨eta₂, heta₂, h₂⟩ := TerminalCorePresentation.false_of_terminal_capSide.{u}
  obtain ⟨eta₃, heta₃, h₃⟩ :=
    TerminalCorePresentation.exists_eventually_separated_sides_of_frontier_scalar_lt.{u}
  have heta : 0 < min eta₁ (min eta₂ eta₃) := lt_min heta₁ (lt_min heta₂ heta₃)
  refine ⟨min eta₁ (min eta₂ eta₃), min (min eta₁ (min eta₂ eta₃)) (1 / 1000), heta,
    lt_min heta (by norm_num), min_le_left _ _, min_le_right _ _, ?_, ?_, ?_⟩
  · intro H k s G L hsing parameters εP Λ P hεP c e B hB hBsub ε ε₁ C1 C2 qcan hε hεη
    exact h₁ H k G L hsing parameters P (hεP.trans (min_le_left _ _)) c e hB hBsub hε
      (hεη.trans (min_le_left _ _))
  · intro D ε Λ P hε
    exact h₂ P (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · intro D ε Λ P hε
    exact h₃ P (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))

end DifferentialGeometry.RicciFlow.Surgery.Contract

end

end FineCutNeckSupplyTolerances

section TerminalHornSliceSelection

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness SpatialCanonicalAlternative SpatialLocalNeck)
open DifferentialGeometry.Geometry.Neck (SpatialNeck)
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

theorem exists_slices_of_deep_horn_presentation_sequence :
    ∃ eta etaC : ℝ, 0 < eta ∧ 0 < etaC ∧
    ∀ {κ ε ε₁ C1 C2 qcan εc a : ℝ} {Ctime Cgrad : ℝ≥0}
      {phi : ℝ → ℝ}, 0 < κ → 0 < qcan → 0 < ε → ε ≤ etaC → 0 < εc → εc < 1 / 2 → 0 < a →
      DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi →
    ∀ (H : ℕ → RetainedCoreHistory.{u})
      (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon),
      (∀ n, (H n).EventSlabsDerivative Ctime qcan (Fin.last (H n).eventCount)) →
      (∀ n, (H n).EventSlabsPinched phi) →
    ∀ {s : ℕ → ℝ} (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
        ((H n).time (Fin.last (H n).eventCount)) (s n))
      (L : ∀ n, (G n).TerminalLimitMetric) (hsing : ∀ n, (G n).SingularEndpoint)
      (parameters : ℕ → CutoffParameters)
      (hG : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
        (H n).initialMetric (Fin.last (H n).eventCount)),
      (∀ n, a ≤ s n) →
      (∀ n, (G n).DerivativeBoundBefore Ctime qcan (s n)) →
      (∀ n, (G n).GradientBoundBefore Cgrad qcan (s n)) →
      (∀ n, (H n).StronglyCanonicalBefore (Fin.last (H n).eventCount) (G n) ε ε₁ C1 C2 qcan
        (s n)) →
      (∀ n, Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) phi) →
      (∀ n, ∀ t₀ ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (s n),
        (H n).TerminalNoncollapsedBefore (hend n) (G n) (hG n) κ ε t₀) →
    ∀ {εP Λ : ℕ → ℝ} (P : ∀ n, Contract.TerminalCorePresentation
        { stage := (H n).stage (Fin.last (H n).eventCount)
          startTime := (H n).time (Fin.last (H n).eventCount)
          endTime := s n
          startTime_nonneg := (H n).toHistory.time_nonneg (Fin.last (H n).eventCount)
          startTime_lt_endTime := (G n).lt
          slab := G n
          terminal := L n
          singular := hsing n
          parameters := parameters n } (εP n) (Λ n)), (∀ n, εP n ≤ eta) →
    ∀ (c : ∀ n, ConnectedComponents (G n).terminalRegularOpen) (e : ∀ n, (P n).hornIndex (c n))
      (x : ∀ n, (G n).terminalRegularOpen),
      (∀ n, x n ∈ interior (range fun p : Contract.HalfNeckCylinder => (P n).horn (c n) (e n) p.1)) →
      (∀ n : ℕ, ((n : ℝ) + 1) * max (Λ n * ((P n).coreRadius ^ 2)⁻¹) (max qcan 1) ≤
        metricScalarAt (L n).metric (x n)) →
      (∀ n, ¬ ∃ N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (L n).metric εc (⌊εc⁻¹⌋₊ + 1), N.center = x n) →
    ∃ (τ : ℕ → ℝ) (Q : ℕ → ℝ)
      (S V W : ∀ n, Set ((H n).stage (Fin.last (H n).eventCount)).Carrier),
      (∀ n, τ n ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (s n)) ∧
      (∀ m, 1 ≤ Q m) ∧
      (∀ n, ¬ Nonempty (SpatialNeck ((G n).flow.metric (τ n)) (min (εc / (1 + εc)) (1 / 12))
        (x n).val)) ∧
      (∀ n, |(G n).flow.scalar (τ n) (x n).val - metricScalarAt (L n).metric (x n)| ≤
        metricScalarAt (L n).metric (x n) / 2) ∧
      (∀ n, (s n - τ n) * metricScalarAt (L n).metric (x n) ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n, IsOpen (V n)) ∧ (∀ n, IsOpen (W n)) ∧ (∀ n, Disjoint (V n) (W n)) ∧
      (∀ n, ∀ z ∈ S n, riemannianEDistOf ((G n).flow.metric (τ n)) (x n).val z ≤
        ENNReal.ofReal (7 / Real.sqrt ((G n).flow.scalar (τ n) (x n).val))) ∧
      (∀ m : ℕ, ∀ᶠ n in atTop,
        riemannianClosedBallOf ((G n).flow.metric (τ n)) (x n).val
            (3 * ((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)) \ S n ⊆
          V n ∪ W n ∧
        ∃ p ∈ V n, ∃ q ∈ W n,
          ENNReal.ofReal (((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)) ≤
            riemannianEDistOf ((G n).flow.metric (τ n)) (x n).val p ∧
          riemannianEDistOf ((G n).flow.metric (τ n)) (x n).val p <
            ENNReal.ofReal (3 * ((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)) ∧
          ENNReal.ofReal (((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)) ≤
            riemannianEDistOf ((G n).flow.metric (τ n)) (x n).val q ∧
          riemannianEDistOf ((G n).flow.metric (τ n)) (x n).val q <
            ENNReal.ofReal (3 * ((m : ℝ) + 1) /
              Real.sqrt ((G n).flow.scalar (τ n) (x n).val))) ∧
      (∀ m : ℕ, ∀ᶠ n in atTop,
        (∀ w : (G n).terminalRegularOpen, riemannianEDistOf (L n).metric (x n) w <
          ENNReal.ofReal (8 * ((m : ℝ) + 1) / Real.sqrt (metricScalarAt (L n).metric (x n))) →
          metricScalarAt (L n).metric w ≤ Q m * metricScalarAt (L n).metric (x n)) ∧
        riemannianBallOf ((G n).flow.metric (τ n)) (x n).val
            (16 * (3 * ((m : ℝ) + 1) / Real.sqrt (metricScalarAt (L n).metric (x n))) / 17) ⊆
          Subtype.val '' riemannianClosedBallOf (L n).metric (x n)
            (3 * ((m : ℝ) + 1) / Real.sqrt (metricScalarAt (L n).metric (x n))) ∧
        ∀ w ∈ riemannianClosedBallOf (L n).metric (x n)
            (3 * ((m : ℝ) + 1) / Real.sqrt (metricScalarAt (L n).metric (x n))),
          |metricScalarAt ((G n).flow.metric (τ n)) w.val - metricScalarAt (L n).metric w| <
            metricScalarAt (L n).metric (x n)) ∧
      (∀ m : ℕ, ∀ᶠ n in atTop, ∀ w ∈ riemannianClosedBallOf (L n).metric (x n)
          (3 * ((m : ℝ) + 1) / Real.sqrt (metricScalarAt (L n).metric (x n))),
        ∀ W : SpatialCanonicalWitness ((G n).flow.metric (τ n)) ε C1 C2 w.val,
          W.capTubeHasNeckChart ε →
            ∃ neck : SpatialLocalNeck ((G n).flow.metric (τ n)) ε w.val W.domain.carrier,
              W.alternative = SpatialCanonicalAlternative.neck neck) := by
  obtain ⟨eta₀, -, heta₀, -, -, -, -, -, hSC4c⟩ := Contract.exists_fineCutNeckSupplyStrong_tolerances.{u}
  obtain ⟨eta₇, heta₇, hSC7⟩ :=
    exists_eventually_terminal_scalar_bound_at_distance_of_mem_hornHalfRange.{u}
  obtain ⟨eta₂, heta₂, hSC2b⟩ :=
    Contract.TerminalCorePresentation.eventually_forall_neck_alternative_of_subset_hornHalfRange.{u}
  refine ⟨min eta₀ (min eta₇ eta₂), min eta₂ eta₇, lt_min heta₀ (lt_min heta₇ heta₂),
    lt_min heta₂ heta₇, ?_⟩
  intro κ ε ε₁ C1 C2 qcan εc a Ctime Cgrad phi hκ hq hε hεC hεc hεc12 ha hphi H hend hderiv
    hpinch s G L hsing parameters hG hs hderG hgradG hcanG hpinchG hncG εP Λ P hεP c e x hxint hRl
    hnoN
  let R : ℕ → ℝ := fun n => metricScalarAt (L n).metric (x n)
  let B : ℕ → ℝ := fun n => Λ n * ((P n).coreRadius ^ 2)⁻¹
  have hnatpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n =>
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  have hnatmulpos : ∀ {b : ℝ}, 0 < b → ∀ n : ℕ, 0 < b * ((n : ℝ) + 1) :=
    fun hb n => mul_pos hb (hnatpos n)
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hthree : (0 : ℝ) < 3 := by norm_num
  have hfour : (0 : ℝ) < 4 := by norm_num
  have height : (0 : ℝ) < 8 := by norm_num
  have hscale38 : ∀ m : ℕ, 3 * ((m : ℝ) + 1) ≤ 8 * ((m : ℝ) + 1) := fun m =>
    mul_le_mul_of_nonneg_right (by norm_num) (hnatpos m).le
  have hscale48 : ∀ m : ℕ, 4 * ((m : ℝ) + 1) ≤ 8 * ((m : ℝ) + 1) := fun m =>
    mul_le_mul_of_nonneg_right (by norm_num) (hnatpos m).le
  have hscale34 : ∀ m : ℕ, 3 * ((m : ℝ) + 1) < 4 * ((m : ℝ) + 1) := fun m =>
    mul_lt_mul_of_pos_right (by norm_num) (hnatpos m)
  have hεη₂ : ε ≤ eta₂ := hεC.trans (min_le_left _ _)
  have hεη₇ : ε ≤ eta₇ := hεC.trans (min_le_right _ _)
  have hεPη₀ : ∀ n, εP n ≤ eta₀ := fun n => (hεP n).trans (min_le_left _ _)
  have hεPη₇ : ∀ n, εP n ≤ eta₇ := fun n =>
    (hεP n).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεPη₂ : ∀ n, εP n ≤ eta₂ := fun n =>
    (hεP n).trans ((min_le_right _ _).trans (min_le_right _ _))
  have heps : 0 < min (εc / (1 + εc)) (1 / 12) := lt_min (div_pos hεc (add_pos zero_lt_one hεc)) (by norm_num)
  have hfit : εc⁻¹ + 1 ≤ (min (εc / (1 + εc)) (1 / 12))⁻¹ :=
    DifferentialGeometry.Analysis.Calculus.inv_add_one_le_inv_of_le_div_one_add hεc heps (min_le_left _ _)
  have hhorn : ∀ n, x n ∈ (P n).hornHalfRange (c n) (e n) := fun n => interior_subset (hxint n)
  have hcomp : ∀ n, c n ∈ (P n).component := fun n => by
    by_contra hnot
    exact ((P n).hornIndex_empty (c n) hnot).elim (e n)
  have hμpos : ∀ n, 0 < max (B n) qcan := fun n =>
    hq.trans_le (le_max_right _ _)
  have hμle : ∀ n, max (B n) qcan ≤
      max (B n) (max qcan 1) := fun n =>
    max_le_max_left _ (le_max_left _ _)
  have hone : ∀ n, 1 ≤ max (B n) (max qcan 1) := fun n =>
    (le_max_right _ _).trans (le_max_right _ _)
  have hRl1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n := fun n =>
    (le_mul_of_one_le_right (hnatpos n).le (hone n)).trans (hRl n)
  have hRlpos : ∀ n, 0 < R n := fun n =>
    (hnatpos n).trans_le (hRl1 n)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hgrow : Tendsto (fun n => R n /
      max (B n) qcan) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hnat
    rw [le_div_iff₀ (hμpos n)]
    exact (mul_le_mul_of_nonneg_left (hμle n) (hnatpos n).le).trans (hRl n)
  have hmu : ∀ K : ℝ, ∀ᶠ n in atTop,
      K * max (B n) qcan < R n :=
    fun K => (hgrow.eventually_gt_atTop K).mono fun n hn => by
      rwa [lt_div_iff₀ (hμpos n)] at hn
  have hRs : Tendsto (fun n => R n * s n) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (hnat.atTop_mul_const ha)
    exact mul_le_mul (hRl1 n) (hs n) ha.le (hRlpos n).le
  have hno : ∀ n, ∀ᶠ τ in 𝓝[<] s n,
      ¬ Nonempty (SpatialNeck ((G n).flow.metric τ) (min (εc / (1 + εc)) (1 / 12))
        (x n).val) := by
    intro n
    rw [← Filter.not_frequently]
    intro hfreq
    exact hnoN n ((L n).exists_normalizedNeck_of_frequently_spatialNeck (x n) (hRlpos n) hεc
      (hεc12.trans (by norm_num)) hfit hfreq)
  have hSC7' := hSC7 hε hεη₇ hκ hq hε hphi H hend s G hG L hsing parameters εP Λ P
    hεPη₇ c hcomp e x hhorn hcanG hderiv hderG hgradG hpinch hpinchG hncG hgrow hRs
  choose Q hQ1 hQev using fun m : ℕ => hSC7' (8 * ((m : ℝ) + 1)) (hnatmulpos height m)
  have hfar : ∀ m : ℕ, ∀ᶠ n in atTop, ∀ w ∈ frontier ((P n).core (c n)),
      ENNReal.ofReal (2 * ((m : ℝ) + 1) / Real.sqrt (R n)) <
        riemannianEDistOf (L n).metric (x n) w := by
    intro m
    filter_upwards [hmu (2 * (1 + Cgrad * (2 * ((m : ℝ) + 1))) ^ 2)] with n hn
    refine (P n).ofReal_lt_riemannianEDistOf_frontier_of_gradientBoundBefore (c n) (hcomp n)
      (hgradG n) hq (hnatmulpos htwo m).le (x n) ?_
    calc 2 * max (B n) qcan * (1 + Cgrad * (2 * ((m : ℝ) + 1))) ^ 2
        = 2 * (1 + Cgrad * (2 * ((m : ℝ) + 1))) ^ 2 *
          max (B n) qcan := by ac_rfl
      _ < R n := hn
  have hlowL : ∀ m : ℕ, ∀ᶠ n in atTop, ∀ w : (G n).terminalRegularOpen,
      riemannianEDistOf (L n).metric (x n) w <
        ENNReal.ofReal (4 * ((m : ℝ) + 1) / Real.sqrt (R n)) →
      max (4 * C2) 1 * max (B n) qcan <
        metricScalarAt (L n).metric w := by
    intro m
    filter_upwards [hmu (4 * (1 + Cgrad * (4 * ((m : ℝ) + 1))) ^ 2 * max (4 * C2) 1)] with n hn
    have hκ2 : 0 < 4 * (1 + Cgrad * (4 * ((m : ℝ) + 1))) ^ 2 := by positivity
    have hbig : max (4 * C2) 1 * max (B n) qcan <
        R n / (4 * (1 + Cgrad * (4 * ((m : ℝ) + 1))) ^ 2) := by
      rw [lt_div_iff₀ hκ2]
      calc max (4 * C2) 1 * max (B n) qcan *
            (4 * (1 + Cgrad * (4 * ((m : ℝ) + 1))) ^ 2)
          = 4 * (1 + Cgrad * (4 * ((m : ℝ) + 1))) ^ 2 * max (4 * C2) 1 *
            max (B n) qcan := by ac_rfl
        _ < R n := hn
    have hq' : qcan < R n /
        (4 * (1 + Cgrad * (4 * ((m : ℝ) + 1))) ^ 2) :=
      ((le_max_right _ _).trans (le_mul_of_one_le_left (hμpos n).le (le_max_right _ _))).trans_lt
        hbig
    intro w hw
    exact hbig.trans_le ((L n).quarter_scalar_le_on_ball_of_gradientBoundBefore (hgradG n) hq
      (hnatmulpos hfour m).le (x n) hq' w hw)
  have hΛnn : ∀ n, 0 ≤ B n := fun n =>
    mul_nonneg (zero_le_one.trans (P n).Lambda_ge_one) (inv_nonneg.mpr (sq_nonneg _))
  have hhorn4 : ∀ m : ℕ, ∀ᶠ n in atTop, riemannianBallOf (L n).metric (x n)
      (4 * ((m : ℝ) + 1) / Real.sqrt (R n)) ⊆
        (P n).hornHalfRange (c n) (e n) := by
    intro m
    filter_upwards [hlowL m] with n hn
    refine (P n).riemannianBallOf_subset_hornHalfRange (hcomp n) (hhorn n)
      (div_pos (hnatmulpos hfour m) (Real.sqrt_pos.mpr (hRlpos n))) fun w hw => ?_
    calc B n ≤ max (B n) qcan :=
          le_max_left _ _
      _ ≤ max (4 * C2) 1 * max (B n) qcan :=
          le_mul_of_one_le_left (hμpos n).le (le_max_right _ _)
      _ < metricScalarAt (L n).metric w := hn w hw
  choose δN kN N hNc hNδ hNk using fun n => (P n).horn_spatial_neck (c n) (e n) (x n) (hxint n)
  have hLfix : ∀ᶠ n in atTop, ∀ w ∈ frontier ((P n).core (c n)),
      2 * metricScalarAt (L n).metric w < (N n).scale := by
    filter_upwards [hmu 2] with n hn w hw
    rw [(N n).scale_scalar, hNc n]
    have hfr : metricScalarAt (L n).metric w ≤ B n :=
      (P n).frontier_scalar_le (c n) (hcomp n) hw
    calc 2 * metricScalarAt (L n).metric w ≤ 2 * max (B n) qcan := by
          exact mul_le_mul_of_nonneg_left (hfr.trans (le_max_left _ _)) htwo.le
      _ < R n := hn
  have hsepC : ∀ n, ∃ S V W : Set ((H n).stage (Fin.last (H n).eventCount)).Carrier,
      IsOpen V ∧ IsOpen W ∧ Disjoint V W ∧
      (∀ᶠ τ in 𝓝[<] s n, ∀ z ∈ S,
        riemannianEDistOf ((G n).flow.metric τ) (x n).val z ≤
          ENNReal.ofReal (7 / Real.sqrt ((G n).flow.scalar τ (x n).val))) ∧
      ((∀ w ∈ frontier ((P n).core (c n)), 2 * metricScalarAt (L n).metric w < (N n).scale) →
        ∀ A : ℝ, 0 < A →
          IsCompact (riemannianClosedBallOf (L n).metric (x n)
            (4 * A / Real.sqrt (R n))) →
          (∀ w ∈ frontier ((P n).core (c n)),
            ENNReal.ofReal (2 * A / Real.sqrt (R n)) <
              riemannianEDistOf (L n).metric (x n) w) →
          ∀ᶠ τ in 𝓝[<] s n,
            riemannianClosedBallOf ((G n).flow.metric τ) (x n).val
                (3 * A / Real.sqrt ((G n).flow.scalar τ (x n).val)) \ S ⊆ V ∪ W ∧
            ∃ p ∈ V, ∃ q ∈ W,
              ENNReal.ofReal (A / Real.sqrt ((G n).flow.scalar τ (x n).val)) ≤
                riemannianEDistOf ((G n).flow.metric τ) (x n).val p ∧
              riemannianEDistOf ((G n).flow.metric τ) (x n).val p <
                ENNReal.ofReal (3 * A / Real.sqrt ((G n).flow.scalar τ (x n).val)) ∧
              ENNReal.ofReal (A / Real.sqrt ((G n).flow.scalar τ (x n).val)) ≤
                riemannianEDistOf ((G n).flow.metric τ) (x n).val q ∧
              riemannianEDistOf ((G n).flow.metric τ) (x n).val q <
                ENNReal.ofReal (3 * A / Real.sqrt ((G n).flow.scalar τ (x n).val))) := by
    as_aux_lemma =>
      intro n
      by_cases hL : ∀ w ∈ frontier ((P n).core (c n)),
        2 * metricScalarAt (L n).metric w < (N n).scale
      · obtain ⟨S, V, W, hV, hW, hVW, hSb, hcl⟩ := hSC4c (P n) (hεPη₀ n) (c n) (hcomp n) (e n)
          (N n) (hNδ n) (hNk n) (by rw [hNc n]; exact hhorn n) hL
        rw [hNc n] at hSb hcl
        exact ⟨S, V, W, hV, hW, hVW, hSb, fun _ A hA hc hf => hcl hA hc hf⟩
      · exact ⟨∅, ∅, ∅, isOpen_empty, isOpen_empty, disjoint_empty _,
          Eventually.of_forall fun τ z hz => absurd hz (Set.notMem_empty z), fun h => absurd h hL⟩
  choose S V W hV hW hVW hsep using hsepC
  have hdiag : ∀ n (m : ℕ), ∀ᶠ τ in 𝓝[<] s n,
      (¬ Nonempty (SpatialNeck ((G n).flow.metric τ) (min (εc / (1 + εc)) (1 / 12))
        (x n).val)) ∧
      |(G n).flow.scalar τ (x n).val - R n| ≤
        R n / 2 ∧
      (s n - τ) * R n ≤ 1 / ((n : ℝ) + 1) ∧
      (∀ z ∈ S n, riemannianEDistOf ((G n).flow.metric τ) (x n).val z ≤
        ENNReal.ofReal (7 / Real.sqrt ((G n).flow.scalar τ (x n).val))) ∧
      ((∀ w ∈ frontier ((P n).core (c n)), 2 * metricScalarAt (L n).metric w < (N n).scale) →
        IsCompact (riemannianClosedBallOf (L n).metric (x n)
          (4 * ((m : ℝ) + 1) / Real.sqrt (R n))) →
        (∀ w ∈ frontier ((P n).core (c n)),
          ENNReal.ofReal (2 * ((m : ℝ) + 1) / Real.sqrt (R n)) <
            riemannianEDistOf (L n).metric (x n) w) →
        riemannianClosedBallOf ((G n).flow.metric τ) (x n).val
            (3 * ((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar τ (x n).val)) \ S n ⊆ V n ∪ W n ∧
        ∃ p ∈ V n, ∃ q ∈ W n,
          ENNReal.ofReal (((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar τ (x n).val)) ≤
            riemannianEDistOf ((G n).flow.metric τ) (x n).val p ∧
          riemannianEDistOf ((G n).flow.metric τ) (x n).val p <
            ENNReal.ofReal (3 * ((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar τ (x n).val)) ∧
          ENNReal.ofReal (((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar τ (x n).val)) ≤
            riemannianEDistOf ((G n).flow.metric τ) (x n).val q ∧
          riemannianEDistOf ((G n).flow.metric τ) (x n).val q <
            ENNReal.ofReal (3 * ((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar τ (x n).val))) ∧
      (IsCompact (riemannianClosedBallOf (L n).metric (x n)
          (3 * ((m : ℝ) + 1) / Real.sqrt (R n))) →
        riemannianBallOf ((G n).flow.metric τ) (x n).val
            (16 * (3 * ((m : ℝ) + 1) / Real.sqrt (R n)) / 17) ⊆
          Subtype.val '' riemannianClosedBallOf (L n).metric (x n)
            (3 * ((m : ℝ) + 1) / Real.sqrt (R n)) ∧
        ∀ w ∈ riemannianClosedBallOf (L n).metric (x n)
            (3 * ((m : ℝ) + 1) / Real.sqrt (R n)),
          |metricScalarAt ((G n).flow.metric τ) w.val - metricScalarAt (L n).metric w| <
            R n) ∧
      (IsCompact (riemannianClosedBallOf (L n).metric (x n)
          (3 * ((m : ℝ) + 1) / Real.sqrt (R n))) →
        riemannianClosedBallOf (L n).metric (x n)
            (3 * ((m : ℝ) + 1) / Real.sqrt (R n)) ⊆
          (P n).hornHalfRange (c n) (e n) →
        (∀ w ∈ riemannianClosedBallOf (L n).metric (x n)
            (3 * ((m : ℝ) + 1) / Real.sqrt (R n)),
          4 * C2 * (B n) < metricScalarAt (L n).metric w) →
        ∀ w ∈ riemannianClosedBallOf (L n).metric (x n)
            (3 * ((m : ℝ) + 1) / Real.sqrt (R n)),
          ∀ W : SpatialCanonicalWitness ((G n).flow.metric τ) ε C1 C2 w.val,
            W.capTubeHasNeckChart ε →
              ∃ neck : SpatialLocalNeck ((G n).flow.metric τ) ε w.val W.domain.carrier,
                W.alternative = SpatialCanonicalAlternative.neck neck) := by
    as_aux_lemma =>
      intro n m
      have h2 : ∀ᶠ τ in 𝓝[<] s n,
          |(G n).flow.scalar τ (x n).val - R n| ≤
            R n / 2 := by
        filter_upwards [((L n).tendsto_metricScalarAt (x n)).eventually
          (Metric.ball_mem_nhds _ (half_pos (hRlpos n)))] with τ hτ
        rw [Real.dist_eq] at hτ
        exact hτ.le
      have h3 : ∀ᶠ τ in 𝓝[<] s n,
          (s n - τ) * R n ≤ 1 / ((n : ℝ) + 1) := by
        have hpos : 0 < ((n : ℝ) + 1) * R n :=
          mul_pos (hnatpos n) (hRlpos n)
        filter_upwards [Ioo_mem_nhdsLT
          (show s n - 1 / (((n : ℝ) + 1) * R n) < s n by
            exact sub_lt_self _ (one_div_pos.mpr hpos))] with τ hτ
        have h' : s n - τ < 1 / (((n : ℝ) + 1) * R n) := by
          linarith only [hτ.1]
        calc (s n - τ) * R n
            ≤ 1 / (((n : ℝ) + 1) * R n) *
              R n :=
              mul_le_mul_of_nonneg_right h'.le (hRlpos n).le
          _ = 1 / ((n : ℝ) + 1) := by
              rw [one_div, one_div, mul_inv, mul_assoc, inv_mul_cancel₀ (hRlpos n).ne', mul_one]
      have h5 : ∀ᶠ τ in 𝓝[<] s n,
          (∀ w ∈ frontier ((P n).core (c n)), 2 * metricScalarAt (L n).metric w < (N n).scale) →
          IsCompact (riemannianClosedBallOf (L n).metric (x n)
            (4 * ((m : ℝ) + 1) / Real.sqrt (R n))) →
          (∀ w ∈ frontier ((P n).core (c n)),
            ENNReal.ofReal (2 * ((m : ℝ) + 1) / Real.sqrt (R n)) <
              riemannianEDistOf (L n).metric (x n) w) →
          riemannianClosedBallOf ((G n).flow.metric τ) (x n).val
              (3 * ((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar τ (x n).val)) \ S n ⊆ V n ∪ W n ∧
          ∃ p ∈ V n, ∃ q ∈ W n,
            ENNReal.ofReal (((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar τ (x n).val)) ≤
              riemannianEDistOf ((G n).flow.metric τ) (x n).val p ∧
            riemannianEDistOf ((G n).flow.metric τ) (x n).val p <
              ENNReal.ofReal (3 * ((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar τ (x n).val)) ∧
            ENNReal.ofReal (((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar τ (x n).val)) ≤
              riemannianEDistOf ((G n).flow.metric τ) (x n).val q ∧
            riemannianEDistOf ((G n).flow.metric τ) (x n).val q <
              ENNReal.ofReal (3 * ((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar τ (x n).val)) :=
        eventually_imp_distrib_left.mpr fun hL => eventually_imp_distrib_left.mpr fun hc =>
          eventually_imp_distrib_left.mpr fun hf => (hsep n).2 hL _ (hnatpos m) hc hf
      have h6 : ∀ᶠ τ in 𝓝[<] s n,
          IsCompact (riemannianClosedBallOf (L n).metric (x n)
            (3 * ((m : ℝ) + 1) / Real.sqrt (R n))) →
          riemannianBallOf ((G n).flow.metric τ) (x n).val
              (16 * (3 * ((m : ℝ) + 1) / Real.sqrt (R n)) / 17) ⊆
            Subtype.val '' riemannianClosedBallOf (L n).metric (x n)
              (3 * ((m : ℝ) + 1) / Real.sqrt (R n)) ∧
          ∀ w ∈ riemannianClosedBallOf (L n).metric (x n)
              (3 * ((m : ℝ) + 1) / Real.sqrt (R n)),
            |metricScalarAt ((G n).flow.metric τ) w.val - metricScalarAt (L n).metric w| <
              R n :=
        eventually_imp_distrib_left.mpr fun hc =>
          ((L n).eventually_riemannianBallOf_subset_image_closedBall (x n)
            (div_pos (hnatmulpos hthree m) (Real.sqrt_pos.mpr (hRlpos n))) hc).and
            ((L n).eventually_scalar_close_on_compact hc (hRlpos n))
      have h7 : ∀ᶠ τ in 𝓝[<] s n,
          IsCompact (riemannianClosedBallOf (L n).metric (x n)
            (3 * ((m : ℝ) + 1) / Real.sqrt (R n))) →
          riemannianClosedBallOf (L n).metric (x n)
              (3 * ((m : ℝ) + 1) / Real.sqrt (R n)) ⊆
            (P n).hornHalfRange (c n) (e n) →
          (∀ w ∈ riemannianClosedBallOf (L n).metric (x n)
              (3 * ((m : ℝ) + 1) / Real.sqrt (R n)),
            4 * C2 * (B n) < metricScalarAt (L n).metric w) →
          ∀ w ∈ riemannianClosedBallOf (L n).metric (x n)
              (3 * ((m : ℝ) + 1) / Real.sqrt (R n)),
            ∀ W : SpatialCanonicalWitness ((G n).flow.metric τ) ε C1 C2 w.val,
              W.capTubeHasNeckChart ε →
                ∃ neck : SpatialLocalNeck ((G n).flow.metric τ) ε w.val W.domain.carrier,
                  W.alternative = SpatialCanonicalAlternative.neck neck :=
        eventually_imp_distrib_left.mpr fun hc => eventually_imp_distrib_left.mpr fun hsub =>
          eventually_imp_distrib_left.mpr fun hsc =>
            hSC2b (P n) (hεPη₂ n) (c n) (e n) hc hsub (epsCan := ε) (C1 := C1) (C2 := C2) hε hεη₂
              hsc
      exact (hno n).and (h2.and (h3.and ((hsep n).1.and (h5.and (h6.and h7)))))
  obtain ⟨τ, hτmem, hτp⟩ := Filter.exists_seq_mem_Ioo_forall_of_eventually_nhdsLT
    (b := fun n => (H n).time (Fin.last (H n).eventCount)) (fun n => (G n).lt)
    (ι := fun n => Fin (n + 1)) (fun n i => hdiag n i)
  have hc3of : ∀ (m : ℕ) (n : ℕ), IsCompact (riemannianClosedBallOf (L n).metric (x n)
      (8 * ((m : ℝ) + 1) / Real.sqrt (R n))) →
      IsCompact (riemannianClosedBallOf (L n).metric (x n)
        (3 * ((m : ℝ) + 1) / Real.sqrt (R n))) := fun m n h =>
    h.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (riemannianClosedBallOf_mono _ _ (div_le_div_of_nonneg_right (hscale38 m) (Real.sqrt_nonneg _)))
  refine ⟨τ, Q, S, V, W, hτmem, hQ1, fun n => (hτp n 0).1, fun n => (hτp n 0).2.1,
    fun n => (hτp n 0).2.2.1, hV, hW, hVW, fun n => (hτp n 0).2.2.2.1, ?_, ?_, ?_⟩
  · intro m
    filter_upwards [eventually_ge_atTop m, hLfix, hQev m, hfar m] with n hmn hL hQn hf
    have hc4 : IsCompact (riemannianClosedBallOf (L n).metric (x n)
        (4 * ((m : ℝ) + 1) / Real.sqrt (R n))) :=
      hQn.2.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
        (riemannianClosedBallOf_mono _ _
          (div_le_div_of_nonneg_right (hscale48 m) (Real.sqrt_nonneg _)))
    exact (hτp n ⟨m, Nat.lt_succ_of_le hmn⟩).2.2.2.2.1 hL hc4 hf
  · intro m
    filter_upwards [eventually_ge_atTop m, hQev m] with n hmn hQn
    exact ⟨hQn.1, (hτp n ⟨m, Nat.lt_succ_of_le hmn⟩).2.2.2.2.2.1 (hc3of m n hQn.2)⟩
  · intro m
    filter_upwards [eventually_ge_atTop m, hQev m, hhorn4 m, hlowL m] with n hmn hQn hhn hln
    have h34 : 3 * ((m : ℝ) + 1) / Real.sqrt (R n) <
        4 * ((m : ℝ) + 1) / Real.sqrt (R n) :=
      div_lt_div_of_pos_right (hscale34 m)
        (Real.sqrt_pos.mpr (hRlpos n))
    have h4pos : 0 < 4 * ((m : ℝ) + 1) / Real.sqrt (R n) :=
      div_pos (hnatmulpos hfour m) (Real.sqrt_pos.mpr (hRlpos n))
    have hsub3 : riemannianClosedBallOf (L n).metric (x n)
        (3 * ((m : ℝ) + 1) / Real.sqrt (R n)) ⊆
          (P n).hornHalfRange (c n) (e n) := fun w hw =>
      hhn (lt_of_le_of_lt hw ((ENNReal.ofReal_lt_ofReal_iff h4pos).mpr h34))
    have hsc : ∀ w ∈ riemannianClosedBallOf (L n).metric (x n)
        (3 * ((m : ℝ) + 1) / Real.sqrt (R n)),
        4 * C2 * (B n) < metricScalarAt (L n).metric w := by
      intro w hw
      calc 4 * C2 * (B n)
          ≤ max (4 * C2) 1 * max (B n) qcan :=
            mul_le_mul (le_max_left _ _) (le_max_left _ _) (hΛnn n)
              (zero_le_one.trans (le_max_right _ _))
        _ < metricScalarAt (L n).metric w :=
            hln w (lt_of_le_of_lt hw ((ENNReal.ofReal_lt_ofReal_iff h4pos).mpr h34))
    exact (hτp n ⟨m, Nat.lt_succ_of_le hmn⟩).2.2.2.2.2.2 (hc3of m n hQn.2) hsub3 hsc

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end

end TerminalHornSliceSelection

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem exists_admissiblePinchingFunction_of_hasCanonicalCutoffRecords
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi ∧
      ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}), Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory →
      ∀ {p₀ : Surgery.Topology.CutoffParameters} {δ₀ ρ₀ : ℝ}, H.hasCanonicalCutoffRecords p₀ δ₀ ρ₀ →
        H.EventSlabsPinched phi ∧
        ∀ (k : Fin (H.eventCount + 1)) {s : ℝ} (G : (H.stage k).IncomingSlab (H.time k) s),
          G.flow.metric (H.time k) = H.initialMetric k →
          Perelman.PhiAlmostNonnegative G.flow (Ico (H.time k) s) phi := by
  obtain ⟨phi, hphi, hslab⟩ :=
    Surgery.Topology.exists_admissiblePinchingFunction_for_identified_incomingSlabs P₀ g₀
  refine ⟨phi, hphi, fun H hinit p₀ δ₀ ρ₀ hrec => ?_⟩
  obtain ⟨p, -, -, -, -, -, records, -, -, -⟩ := hrec
  exact ⟨fun j => hslab H.toHistory hinit p records j.castSucc (H.time j.succ)
      (H.toHistory.event j).incoming (H.toHistory.event_initial j),
    fun k s G hG => hslab H.toHistory hinit p records k s G hG⟩

private theorem exists_pos_le_terminal_time_of_hasCanonicalCutoffRecords
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ a : ℝ, 0 < a ∧
      ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}), Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory →
      ∀ {p₀ : Surgery.Topology.CutoffParameters} {δ₀ ρ₀ : ℝ}, H.hasCanonicalCutoffRecords p₀ δ₀ ρ₀ →
      ∀ (k : Fin (H.eventCount + 1)) {s : ℝ} (G : (H.stage k).IncomingSlab (H.time k) s),
        G.flow.metric (H.time k) = H.initialMetric k → G.SingularEndpoint → a ≤ s := by
  obtain ⟨a, ha, hsing⟩ := Surgery.Topology.exists_pos_le_singular_incoming_time_of_initialIdentification P₀ g₀
  refine ⟨a, ha, fun H hinit p₀ δ₀ ρ₀ hrec k s G hG hs => ?_⟩
  obtain ⟨p, -, -, -, -, -, records, -, -, -⟩ := hrec
  exact hsing H.toHistory hinit (fun i => (records i).singular) k s G hG hs

theorem fineCutNeckSupplyStrong_holds (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    FineCutNeckSupplyStrong P₀ g₀ := by
  obtain ⟨eta, etaC, heta, hetaC, hC1⟩ :=
    Surgery.Topology.RetainedCoreHistory.exists_slices_of_deep_horn_presentation_sequence.{u}
  obtain ⟨epsW, hepsW, hC2⟩ := Surgery.Topology.RetainedCoreHistory.exists_tolerance_false_of_deep_horn_slices.{u}
  obtain ⟨phi, hphi, hpinchOf⟩ :=
    exists_admissiblePinchingFunction_of_hasCanonicalCutoffRecords P₀ g₀
  obtain ⟨a, ha, hsingTime⟩ :=
    exists_pos_le_terminal_time_of_hasCanonicalCutoffRecords P₀ g₀
  refine ⟨1 / 30000, by norm_num, by norm_num, eta,
    min etaC (min epsW Surgery.Topology.crossingNeckAccuracy.{u}), heta,
    lt_min hetaC (lt_min hepsW Surgery.Topology.crossingNeckAccuracy_pos), ?_⟩
  intro κ C1s C2s qcan a₀ Ctime Cgrad ε hκ _ _ hq _ hε hεcone εc hεc hεc12
  by_contra hcon
  have hbad : ∀ n : ℕ, ∃ (p₀ : Surgery.Topology.CutoffParameters) (δb ρb : ℝ) (H : Surgery.Topology.RetainedCoreHistory.{u}),
      ∃ (_ : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory)
        (hend : H.time (Fin.last H.eventCount) = H.horizon),
        H.hasCanonicalCutoffRecords p₀ δb ρb ∧
        H.EventSlabsDerivative Ctime qcan (Fin.last H.eventCount) ∧
        H.EventSlabsStronglyCanonical ε (1 / 30000) C1s C2s qcan (Fin.last H.eventCount) ∧
        H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount)) ∧
        ∃ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab
            (H.time (Fin.last H.eventCount)) s) (L : G.TerminalLimitMetric)
          (hsing : G.SingularEndpoint) (parameters : Surgery.Topology.CutoffParameters)
          (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          G.DerivativeBoundBefore Ctime qcan s ∧ G.GradientBoundBefore Cgrad qcan s ∧
          H.StronglyCanonicalBefore (Fin.last H.eventCount) G ε (1 / 30000) C1s C2s qcan s ∧
          (∀ t₀ ∈ Ioo (H.time (Fin.last H.eventCount)) s,
            H.TerminalNoncollapsedBefore hend G hG κ ε t₀) ∧
          ∃ (εP Λ : ℝ) (P : TerminalCorePresentation
              { stage := H.stage (Fin.last H.eventCount)
                startTime := H.time (Fin.last H.eventCount)
                endTime := s
                startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
                startTime_lt_endTime := G.lt
                slab := G
                terminal := L
                singular := hsing
                parameters := parameters } εP Λ),
            εP ≤ eta ∧
            ∃ (c : ConnectedComponents G.terminalRegularOpen) (e : P.hornIndex c)
              (x : G.terminalRegularOpen),
              x ∈ interior (range fun p : HalfNeckCylinder => P.horn c e p.1) ∧
              ((n : ℝ) + 1) * max (Λ * (P.coreRadius ^ 2)⁻¹) (max qcan 1) ≤
                metricScalarAt L.metric x ∧
              ¬ ∃ N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric εc (⌊εc⁻¹⌋₊ + 1), N.center = x := by
    intro n
    by_contra hn
    apply hcon
    refine ⟨(n : ℝ) + 1, by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], ?_⟩
    intro p₀ δb ρb H hinit hend hrec _ hderiv _ hclass hnc s G L hsing parameters hG hderG hgradG
      hcanG hncG εP Λ P hεP Qc hQc c e x hx hQx
    by_contra hnoN
    exact hn ⟨p₀, δb, ρb, H, hinit, hend, hrec, hderiv, hclass, hnc, s, G, L, hsing, parameters,
      hG, hderG, hgradG, hcanG, hncG, εP, Λ, P, hεP, c, e, x, hx, hQc.trans hQx,
      fun ⟨N, hN⟩ => hnoN ⟨εc, ⌊εc⁻¹⌋₊ + 1, N, hN, le_rfl, le_rfl⟩⟩
  choose p₀ δb ρb H hinit hend hrec hderiv hclass hnc s G L hsing parameters hG hderG hgradG hcanG
    hncG εP Λ P hεP c e x hxint hRl hnoN using hbad
  have hpinch : ∀ n, (H n).EventSlabsPinched phi := fun n =>
    (hpinchOf (H n) (hinit n) (hrec n)).1
  have hpinchG : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) phi := fun n =>
    (hpinchOf (H n) (hinit n) (hrec n)).2 _ (G n) (hG n)
  have hs : ∀ n, a ≤ s n := fun n => hsingTime (H n) (hinit n) (hrec n) _ (G n) (hG n) (hsing n)
  have hεC : ε ≤ etaC := hεcone.trans (min_le_left _ _)
  have hεW : ε ≤ epsW := hεcone.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεcross : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u} :=
    hεcone.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨τ, Q, S, V, W, hτmem, hQ1, hno, hcl, hgap, hV, hW, hVW, hS, hpts, hup, hwit⟩ :=
    hC1 hκ hq hε hεC hεc hεc12 ha hphi H hend hderiv hpinch G L hsing parameters hG hs hderG
      hgradG hcanG hpinchG hncG P hεP c e x hxint hRl hnoN
  have heps : 0 < min (εc / (1 + εc)) (1 / 12) := lt_min (div_pos hεc (by linarith)) (by norm_num)
  have heps11 : min (εc / (1 + εc)) (1 / 12) < 1 / 11 :=
    (min_le_right _ _).trans_lt (by norm_num)
  have hRl1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ metricScalarAt (L n).metric (x n) := fun n =>
    (le_mul_of_one_le_right (by positivity)
      ((le_max_right _ _).trans (le_max_right _ _))).trans (hRl n)
  exact hC2 hκ hq hε hεW hεcross le_rfl ha hphi H hend hderiv hpinch hclass hnc G L hG hs hderG
    hgradG hcanG hpinchG hncG x heps heps11 hRl1 τ Q S V W hτmem hQ1 hno hcl hgap hV hW hVW hS
    hpts hup hwit

end DifferentialGeometry.RicciFlow.Surgery.Contract

end
