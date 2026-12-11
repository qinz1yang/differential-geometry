module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSliceMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KcapPt
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueLateRecords
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventuallyLinkedCanonicalWindows

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem dcapU_pos (m : ℕ) :
    DifferentialGeometry.Geometry.Neck.transitionEnd < DifferentialGeometry.Geometry.Neck.transitionEnd + 1 + m := by
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

def capPtU (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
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
            metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y) :
    ℝ → ∀ s : RegularSlice F.observation, s.stage.Carrier → Prop :=
  fun A s y => ∃ m : ℕ,
    kcapPt Hp hKcap (fun _ => DifferentialGeometry.Geometry.Neck.transitionEnd + 1 + m) (fun _ => dcapU_pos m) A s y

theorem hcap_U (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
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
            metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y) :
    ∀ A : ℝ, 0 < A → ∃ Q Λ T : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ y : s.stage.Carrier,
        (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ metricScalarAt s.metric y →
        Λ ≤ metricScalarAt s.metric y → capPtU Hp hKcap A s y →
        ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
          metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y := by
  intro A hA
  have hspec := (hKcap A hA).choose_spec.choose_spec.choose_spec
  refine ⟨(hKcap A hA).choose, 1, 0, hspec.1, le_rfl, ?_⟩
  intro s _ y _ _ hc z hz
  obtain ⟨m, hc⟩ := hc
  have hT' := (hspec.2.2 (DifferentialGeometry.Geometry.Neck.transitionEnd + 1 + m) (dcapU_pos m)).choose_spec
  rw [kcapPt, dite_eq_left hA] at hc
  obtain ⟨T₀, hT₀, hT₀s, p, records, hrec, hcp⟩ := hc
  exact hT' s (hT₀.trans hT₀s) T₀ hT₀ hT₀s p records hrec y hcp z hz

theorem htrace_core (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0)
    (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
    (s : ℕ → RegularSlice F.observation) (y : ∀ n, (s n).stage.Carrier)
    (hQ : ∀ i, 1 ≤ (sliceSlab F (s i)).flow.scalar (s i).time (y i))
    (hq : ∀ i, (Hp.parameters.neckRadius (s i).time ^ 2)⁻¹ ≤
      (sliceSlab F (s i)).flow.scalar (s i).time (y i))
    (htime : Tendsto (fun i => (sliceSlab F (s i)).flow.scalar (s i).time (y i) * (s i).time)
      atTop atTop)
    {θ : ℝ} (hθ : 0 < θ) (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    (hlev : ∀ i, 0 < D i → ∃ (p : CutoffParameters)
      (records : ∀ j : Fin (sliceHistory F (s i)).eventCount,
        (s i).time - θ ≤ (sliceHistory F (s i)).time j.succ →
        GeometricCutoffRecord (sliceHistory F (s i)).toHistory j p),
      (∀ j hj b, ((records j hj).static b).hasCanonicalWindow) ∧
      (∀ j hj b z, ((records j hj).static b).neck.scale / 2 ≤
        metricScalarAt ((records j hj).static b).witness.metric
          (((records j hj).static b).witness.cap z)) ∧
      p.modelAccuracy ≤ 1 / 2 ∧ D i ≤ p.modelRadius ∧
      ¬ ∃ (j : Fin (sliceHistory F (s i)).eventCount)
        (hj : (s i).time - θ ≤ (sliceHistory F (s i)).time j.succ)
        (hl : j.succ ≤ Fin.last (sliceHistory F (s i)).eventCount)
        (B : BackwardPointTrace (sliceHistory F (s i)).toHistory j.succ
          (Fin.last (sliceHistory F (s i)).eventCount) hl (y i))
        (b : ((sliceHistory F (s i)).toHistory.event j).RetainedBoundaryIndex)
        (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
        B.point j.succ le_rfl hl = ((records j hj).static b).window x ∧ ‖x.val‖ < D i + 1 ∧
          (s i).time - (sliceHistory F (s i)).time j.succ ≤
            θ * (((records j hj).static b).neck.scale)⁻¹) :
    ∀ R ε B : ℝ, 0 < R → 0 < ε → (∀ᶠ i in atTop, ∀ w ∈ riemannianClosedBallOf
        (scaleMetric ((sliceSlab F (s i)).flow.scalar (s i).time (y i))
          (zero_lt_one.trans_le (hQ i))
          ((sliceSlab F (s i)).endpointTerminalLimitMetric
            ((sliceHistory F (s i)).stage
              (Fin.last (sliceHistory F (s i)).eventCount))).metric)
        ⟨y i, mem_slice_terminalRegularOpen F (s i) (y i)⟩ (R + ε),
        metricScalarAt ((sliceSlab F (s i)).endpointTerminalLimitMetric
          ((sliceHistory F (s i)).stage
            (Fin.last (sliceHistory F (s i)).eventCount))).metric w ≤
          B * (sliceSlab F (s i)).flow.scalar (s i).time (y i)) →
      ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∀ᶠ i in atTop,
        ∃ first : Fin ((sliceHistory F (s i)).eventCount + 1),
        (sliceHistory F (s i)).time first ≤
          (s i).time - θ₁ / (sliceSlab F (s i)).flow.scalar (s i).time (y i) ∧
        ∀ w ∈ riemannianClosedBallOf
          (scaleMetric ((sliceSlab F (s i)).flow.scalar (s i).time (y i))
            (zero_lt_one.trans_le (hQ i))
            ((sliceSlab F (s i)).endpointTerminalLimitMetric
              ((sliceHistory F (s i)).stage
                (Fin.last (sliceHistory F (s i)).eventCount))).metric)
          ⟨y i, mem_slice_terminalRegularOpen F (s i) (y i)⟩ R,
          Nonempty (BackwardPointTrace (sliceHistory F (s i)).toHistory first
            (Fin.last (sliceHistory F (s i)).eventCount) (Fin.le_last first) w.val) := by
  obtain ⟨phi, hphi, hpin⟩ := slice_pinching Hp
  have hTE := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  refine RetainedCoreHistory.traced_buffer_of_chain_traces (fun i => sliceHistory F (s i))
    (fun i => (s i).time) (fun i => sliceSlab F (s i))
    (fun i => ⟨y i, mem_slice_terminalRegularOpen F (s i) (y i)⟩) hQ (Kc := 1) (lam := 0)
    (Ctime := Ctime) (Phi := phi) hθ D hD htime ?_
  intro i N pp δ' M τ hp0 hδ hch hb hKc hM1 hτ0 hτt hC h4 hDi k hk z hz
  rw [zero_div, zero_add] at hDi
  have hX : 0 ≤ Real.sqrt (8 * M) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * τ) *
        ∑ k ∈ Finset.range (N + 1), δ' k := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range (N + 1), δ' k :=
      Finset.sum_nonneg fun k hk => (hδ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).le
    positivity
  have hDpos : 0 < D i := by linarith
  obtain ⟨p, records, hcan, hscale, hacc, hDm, hnot⟩ := hlev i hDpos
  obtain ⟨hpin1, hpin2, -⟩ := hpin (s i)
  have hqM : (Hp.parameters.neckRadius (s i).time ^ 2)⁻¹ ≤ M := by
    have := hq i
    linarith
  refine chain_traces_of_not_capWindowPoint_of_closedSlab (sliceHistory F (s i)) rfl
    (sliceSlab F (s i)) (sliceSlab_initial F (s i)) ((s i).time - θ) (by linarith)
    records hcan hscale hacc hphi hpin1 hpin2
    (sliceHistory_eventSlabsDerivative Hp (s i) Ctime _ hP2 le_rfl)
    (sliceSlab_derivative Hp (s i) Ctime _ hP2 le_rfl) hDm le_rfl (y i) hnot
    (Nc := 0) (fun _ => y i) (fun _ => 1) rfl (fun k hk => absurd hk (Nat.not_lt_zero k))
    (fun k hk => absurd hk (Nat.not_lt_zero k)) (Mc := 0) (lamc := 0)
    (fun k hk => absurd hk (Nat.not_lt_zero k)) (by simp)
    N pp δ' M τ hp0 hδ hch hb (by linarith) hqM hM1 hτ0 hτt hC h4 ?_ k hk z hz
  rw [zero_add]
  exact hDi

theorem htrace_U (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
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
    (A : ℝ) (hA : 0 < A) (s : ℕ → RegularSlice F.observation) (y : ∀ n, (s n).stage.Carrier)
    (h1 : Tendsto (fun n => (s n).time) atTop atTop)
    (h2 : ∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤ metricScalarAt (s n).metric (y n))
    (h3 : Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop)
    (h4 : ∀ n, ¬ capPtU Hp hKcap A (s n) (y n))
    (hQ : ∀ i, 1 ≤ (sliceSlab F (s i)).flow.scalar (s i).time (y i)) :
    ∀ R ε B : ℝ, 0 < R → 0 < ε → (∀ᶠ i in atTop, ∀ w ∈ riemannianClosedBallOf
        (scaleMetric ((sliceSlab F (s i)).flow.scalar (s i).time (y i))
          (zero_lt_one.trans_le (hQ i))
          ((sliceSlab F (s i)).endpointTerminalLimitMetric
            ((sliceHistory F (s i)).stage
              (Fin.last (sliceHistory F (s i)).eventCount))).metric)
        ⟨y i, mem_slice_terminalRegularOpen F (s i) (y i)⟩ (R + ε),
        metricScalarAt ((sliceSlab F (s i)).endpointTerminalLimitMetric
          ((sliceHistory F (s i)).stage
            (Fin.last (sliceHistory F (s i)).eventCount))).metric w ≤
          B * (sliceSlab F (s i)).flow.scalar (s i).time (y i)) →
      ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∀ᶠ i in atTop,
        ∃ first : Fin ((sliceHistory F (s i)).eventCount + 1),
        (sliceHistory F (s i)).time first ≤
          (s i).time - θ₁ / (sliceSlab F (s i)).flow.scalar (s i).time (y i) ∧
        ∀ w ∈ riemannianClosedBallOf
          (scaleMetric ((sliceSlab F (s i)).flow.scalar (s i).time (y i))
            (zero_lt_one.trans_le (hQ i))
            ((sliceSlab F (s i)).endpointTerminalLimitMetric
              ((sliceHistory F (s i)).stage
                (Fin.last (sliceHistory F (s i)).eventCount))).metric)
          ⟨y i, mem_slice_terminalRegularOpen F (s i) (y i)⟩ R,
          Nonempty (BackwardPointTrace (sliceHistory F (s i)).toHistory first
            (Fin.last (sliceHistory F (s i)).eventCount) (Fin.le_last first) w.val) := by
  classical
  have hTE := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  have hspec := (hKcap A hA).choose_spec.choose_spec.choose_spec
  have hθ : 0 < (hKcap A hA).choose_spec.choose_spec.choose := hspec.2.1
  obtain ⟨ε₀, hε₀, hsc⟩ := exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u}
    (DifferentialGeometry.Geometry.Neck.transitionEnd + 1) (by linarith)
  have hζ : 0 < min (1 / 2 : ℝ) ε₀ := lt_min (by norm_num) hε₀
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
    have hle' : (M : ℝ) ≤ (mn n : ℝ) := by exact_mod_cast hle
    simp only [D, h0, ↓reduceIte]
    linarith
  have hq : ∀ i, (Hp.parameters.neckRadius (s i).time ^ 2)⁻¹ ≤
      (sliceSlab F (s i)).flow.scalar (s i).time (y i) := fun i => by
    rw [slice_flow_scalar]; exact h2 i
  have htime : Tendsto (fun i => (sliceSlab F (s i)).flow.scalar (s i).time (y i) * (s i).time)
      atTop atTop := by
    simp_rw [slice_flow_scalar]
    exact h3.atTop_mul_atTop₀ h1
  refine htrace_core Hp Ctime hP2 s y hQ hq htime hθ D hD ?_
  intro n hDn
  have h0 : Pn n 0 := by
    by_contra h0
    simp only [D, h0, ↓reduceIte] at hDn
    exact lt_irrefl _ hDn
  have hDeq : D n = DifferentialGeometry.Geometry.Neck.transitionEnd + 1 + (mn n : ℝ) := by simp only [D, h0, ↓reduceIte]
  have hPm : Pn n (mn n) := Nat.findGreatest_spec (Nat.zero_le n) h0
  have hThr := hPm (mn n) le_rfl
  have hT'le : T' (mn n) ≤ (s n).time := (le_max_left _ _).trans hThr
  have hT5le : T5 (mn n) + (hKcap A hA).choose_spec.choose_spec.choose ≤ (s n).time :=
    (le_max_right _ _).trans hThr
  obtain ⟨p, hpd, hpn, hpf, hpc, hRp, hζp, hmp, recs, hlink⟩ := hT5 (mn n) (sliceIndex F (s n))
  let H₀ := F.tower.history (sliceIndex F (s n))
  let k := sliceStage F (s n)
  let records : ∀ i : Fin (sliceHistory F (s n)).eventCount,
      (s n).time - (hKcap A hA).choose_spec.choose_spec.choose ≤
        (sliceHistory F (s n)).time i.succ →
      GeometricCutoffRecord (sliceHistory F (s n)).toHistory i p := fun i hi =>
    H₀.geometricCutoffRecordOfPrefix k
      (recs (Fin.castLE (Nat.le_of_lt_succ k.isLt) i) (by
        have h' : T5 (mn n) ≤ (sliceHistory F (s n)).time i.succ := by linarith
        exact h'))
  have hcan : ∀ i hi b, ((records i hi).static b).hasCanonicalWindow := fun i hi b =>
    linkedCanonicalWindow_hasCanonicalWindow _ (hlink _ _ b)
  have hm0 : (0 : ℝ) ≤ (mn n : ℝ) := Nat.cast_nonneg _
  have hmodel : DifferentialGeometry.Geometry.Neck.transitionEnd + 1 ≤ p.modelRadius := by linarith
  refine ⟨p, records, hcan, fun i hi b z => hsc _ hmodel (hζp.trans (min_le_right _ _)) hmp _
    (hcan i hi b) z, hζp.trans (min_le_left _ _), by rw [hDeq]; linarith, ?_⟩
  rw [hDeq]
  intro hw
  refine h4 n ⟨mn n, ?_⟩
  rw [kcapPt, dite_eq_left hA]
  exact ⟨(s n).time, hT'le, le_rfl, p, records,
    ⟨hpd, hpn, hpf, hpc, hRp, fun i hi b => hlink _ _ b⟩, hw⟩

end DifferentialGeometry.RicciFlow.LongTime
