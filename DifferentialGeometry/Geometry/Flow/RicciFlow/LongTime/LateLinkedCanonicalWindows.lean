module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeRecord
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventTimeAndHorizonSequenceExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CenterDistanceEstimate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateKdataDiagonal
public import DifferentialGeometry.Analysis.Calculus.LinearGrowth

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


theorem hjoint_of_knom {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (recs : ∀ k (i : Fin (F.tower.history k).eventCount),
      Surgery.Topology.GeometricCutoffRecord (F.tower.history k).toHistory i q) (Q : ℕ → ℝ)
    (hP5L : ∀ (D ε : ℝ) (m : ℕ), 0 < ε → ∃ T : ℝ, ∀ k, ∃ p : Surgery.Topology.CutoffParameters,
      p.delta = q.delta ∧ p.neckRadius = q.neckRadius ∧ p.fixed = q.fixed ∧
      p.recenterConstant = q.recenterConstant ∧ D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ε ∧
      m ≤ p.modelOrder ∧ ∃ records : ∀ i : Fin (F.tower.history k).eventCount,
        T ≤ (F.tower.history k).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (F.tower.history k).toHistory i p,
      (∀ i hi b, DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow ((records i hi).static b)) ∧
      ∀ i hi, (records i hi).nominalRadius = (recs k i).nominalRadius ∧
        (records i hi).delta = (recs k i).delta ∧
        (records i hi).order = (recs k i).order ∧
        (∀ α, HEq ((records i hi).neck α) ((recs k i).neck α)) ∧
        (∀ b, ((records i hi).static b).neck.scale = ((recs k i).static b).neck.scale) ∧
        ∀ (b) (z : Topology.Manifold.ThreeBall),
          ((records i hi).static b).inclusion (((records i hi).static b).witness.cap z) =
            ((recs k i).static b).inclusion (((recs k i).static b).witness.cap z))
    (hδq : Tendsto q.delta atTop (𝓝 0)) (hρa : AntitoneOn q.neckRadius (Ici 0)) :
    ∃ Tmin : (ℕ → ℝ) → ℕ → ℝ, ∀ T₀ : (ℕ → ℝ) → ℕ → ℝ, (∀ c n, Tmin c n ≤ T₀ c n) →
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ), (∀ k, 0 < c k) →
      ∃ (p : ℕ → Surgery.Topology.CutoffParameters)
        (recordsK : ∀ n (i : Fin (F.tower.history (ind n)).eventCount),
          T₀ c n ≤ (F.tower.history (ind n)).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (F.tower.history (ind n)).toHistory i (p n)),
        (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) ∧
        (∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) ∧
        (∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) ∧ (∀ n : ℕ, n + 2 ≤ (p n).modelOrder) ∧
        (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Q n) ≤
          ((recordsK n i hi).static b).neck.scale) := by
  have key : ∀ c : ℕ → ℝ, ∃ Tmin : ℕ → ℝ, ∀ T₀ : ℕ → ℝ, (∀ n, Tmin n ≤ T₀ n) →
      ∀ ind : ℕ → ℕ, ∃ (p : ℕ → Surgery.Topology.CutoffParameters)
        (recordsK : ∀ n (i : Fin (F.tower.history (ind n)).eventCount),
          T₀ n ≤ (F.tower.history (ind n)).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (F.tower.history (ind n)).toHistory i (p n)),
        (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) ∧
        (∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) ∧
        (∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) ∧ (∀ n : ℕ, n + 2 ≤ (p n).modelOrder) ∧
        (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Q n) ≤
          ((recordsK n i hi).static b).neck.scale) := by
    intro c
    obtain ⟨Tmin, hT⟩ := exists_lateKdata_nominal_diag recs
      (fun n => max 1 (((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Q n)))
      (fun n => (n : ℝ) + 1) (fun n => 1 / ((n : ℝ) + 1)) (fun n => 1 / ((n : ℝ) + 1))
      (fun n => n + 2) (fun n => le_max_left _ _) (fun n => by positivity)
      (fun n => by positivity) hP5L hδq hρa
    refine ⟨Tmin, fun T₀ hT₀ ind => ?_⟩
    obtain ⟨p, recordsK, hcan, hacc, hrad, hord, hsc, -⟩ := hT T₀ hT₀ ind
    exact ⟨p, recordsK, hcan, hacc, hrad, hord,
      fun n i hi b => (le_max_right _ _).trans (hsc n i hi b)⟩
  choose Tmin hT using key
  exact ⟨Tmin, fun T₀ hT₀ ind c _ => hT c (T₀ c) (hT₀ c) ind⟩

theorem hrec6_of_nomDiag {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (Q : ℕ → ℝ) (T₀ : (ℕ → ℝ) → ℕ → ℝ)
    (hjoint : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ), (∀ k, 0 < c k) →
      ∃ (p : ℕ → Surgery.Topology.CutoffParameters)
        (recordsK : ∀ n (i : Fin (F.tower.history (ind n)).eventCount),
          T₀ c n ≤ (F.tower.history (ind n)).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (F.tower.history (ind n)).toHistory i (p n)),
        (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) ∧
        (∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) ∧
        (∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) ∧ (∀ n : ℕ, n + 2 ≤ (p n).modelOrder) ∧
        (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Q n) ≤
          ((recordsK n i hi).static b).neck.scale))
    (hlateT : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ᶠ k in atTop, T₀ c k ≤ (F.tower.history (ind k)).time (i k).succ) :
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
            Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder ∧ ∀ b, 6 < (Rc.static b).neck.scale := by
  intro ind c hc Kh i hlate εcap Rcap mcap hεcap
  obtain ⟨p, recordsK, hcan, hacc, hrad, hord, hsc⟩ := hjoint ind c hc
  have hT := hlateT ind c hc i hlate
  have h1 : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) ≤ εcap :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hεcap)).mono
      fun _ h => h.le
  have h2 : ∀ᶠ k : ℕ in atTop, Rcap ≤ (k : ℝ) + 1 :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).eventually_ge_atTop Rcap
  have h3 : ∀ᶠ k : ℕ in atTop, mcap ≤ k + 2 :=
    (eventually_ge_atTop mcap).mono fun k hk => hk.trans (Nat.le_add_right k 2)
  filter_upwards [hT, h1, h2, h3, eventually_ge_atTop 2] with k hk hk1 hk2 hk3 hk4
  refine ⟨(p k).rescale (c k) (hc k), (recordsK k (i k) hk).rescale (c k) (hc k),
    fun b => ?_, (hacc k).trans hk1, hk2.trans (hrad k), hk3.trans (hord k), fun b => ?_⟩
  · exact ((recordsK k (i k) hk).static b).hasCanonicalWindow_rescale (hcan k (i k) hk b)
      (c k) (hc k)
  · have e : (((recordsK k (i k) hk).rescale (c k) (hc k)).static b).neck.scale =
        c k * ((recordsK k (i k) hk).static b).neck.scale :=
      ((recordsK k (i k) hk).static b).rescale_scale (c k) (hc k)
    exact lt_of_lt_of_eq (six_lt_rescaled_scale hk4 (hc k) (hsc k (i k) hk b)) e.symm

private theorem six_lt_rescaled_of_sq {c s : ℝ} (hc : 0 < c)
    (h : 2 * (max 1 (3 / c)) ^ 2 < s) : 6 < c * s := by
  have hS1 : (1 : ℝ) ≤ max 1 (3 / c) := le_max_left _ _
  have hS2 : 3 / c ≤ max 1 (3 / c) := le_max_right _ _
  have hcS : 3 ≤ c * max 1 (3 / c) := by
    have := (div_le_iff₀ hc).mp hS2
    linarith [mul_comm c (max 1 (3 / c))]
  have h1 : 3 ≤ c * (max 1 (3 / c)) ^ 2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left h hc]

theorem six_lt_neck_scale_of_lateLinkedRecordsSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (hP5L : DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q)
    (hδq : Tendsto q.delta atTop (𝓝 0)) (hρa : AntitoneOn q.neckRadius (Ici 0))
    (hcompat : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ᶠ k in atTop, q.delta ((F.tower.history (ind k)).time (i k).succ) ≤
          1 / (2 * max 1 (3 / c k) * q.neckRadius 0)) :
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
            Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder ∧ ∀ b, 6 < (Rc.static b).neck.scale := by
  intro ind c hc Kh i hlate εcap Rcap mcap hεcap
  obtain ⟨T, hT⟩ := hP5L Rcap εcap mcap hεcap
  have hΛ : 0 < q.recenterConstant := by linarith [q.recenterConstant_ge_four]
  obtain ⟨Tδ, hTδ⟩ := Filter.eventually_atTop.mp
    (hδq.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * q.recenterConstant))))
  have hev : ∀ᶠ k in atTop, max T Tδ ≤ (F.tower.history (ind k)).time (i k).succ := by
    filter_upwards [hlate.eventually_ge_atTop (max T Tδ)] with k hk
    have e : c k * (Kh k).time (i k).succ = (F.tower.history (ind k)).time (i k).succ :=
      mul_div_cancel₀ _ (hc k).ne'
    exact e ▸ hk
  filter_upwards [hev, hcompat ind c hc i hlate] with k hk hkc
  obtain ⟨p, hpδ, hpρ, -, hprc, hD, hacc, hord, records, hlink⟩ := hT (ind k)
  have hkT : T ≤ (F.tower.history (ind k)).time (i k).succ := (le_max_left _ _).trans hk
  have hkδ : q.delta ((F.tower.history (ind k)).time (i k).succ) ≤
      1 / (2 * q.recenterConstant) := hTδ _ ((le_max_right _ _).trans hk)
  have ht0 : 0 ≤ (F.tower.history (ind k)).time (i k).succ :=
    (F.tower.history (ind k)).toHistory.time_nonneg (i k).succ
  have hdel1 := q.delta_lt_one _ ht0
  have hdel0 := q.delta_pos _ ht0
  have hρ₁ : 0 < q.neckRadius 0 := q.neckRadius_pos 0 le_rfl
  have hSpos : 0 < max 1 (3 / c k) := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨p.rescale (c k) (hc k), (records (i k) hkT).rescale (c k) (hc k),
    fun b => ?_, hacc, hD, hord, fun b => ?_⟩
  · exact ((records (i k) hkT).static b).hasCanonicalWindow_rescale
      (DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow_hasCanonicalWindow _ (hlink (i k) hkT b))
      (c k) (hc k)
  · have hΛδ : p.recenterConstant * q.delta ((F.tower.history (ind k)).time (i k).succ) ≤
        1 / 2 := by
      rw [hprc]
      have h1 := (le_div_iff₀ (by positivity)).1 hkδ
      nlinarith
    have hδρ : q.delta ((F.tower.history (ind k)).time (i k).succ) ^ 2 * q.neckRadius 0 ≤
        1 / (2 * max 1 (3 / c k)) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 := (le_div_iff₀ (by positivity)).1 hkc
      calc q.delta ((F.tower.history (ind k)).time (i k).succ) ^ 2 * q.neckRadius 0 *
            (2 * max 1 (3 / c k)) =
          q.delta ((F.tower.history (ind k)).time (i k).succ) *
            (q.delta ((F.tower.history (ind k)).time (i k).succ) *
              (2 * max 1 (3 / c k) * q.neckRadius 0)) := by ring
        _ ≤ q.delta ((F.tower.history (ind k)).time (i k).succ) * 1 :=
          mul_le_mul_of_nonneg_left h2 hdel0.le
        _ ≤ 1 := by linarith
    have hlt := Surgery.Topology.RetainedCoreHistory.inv_two_mul_sq_lt_static_scale_record_delta
      (records (i k) hkT)
      (δ₀ := q.delta ((F.tower.history (ind k)).time (i k).succ)) (ρ₁ := q.neckRadius 0)
      (ρ₀ := 1 / (2 * max 1 (3 / c k))) hΛδ (le_of_eq (congrFun hpδ _))
      (by rw [hpρ]; exact hρa (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht0) ht0) hδρ b
    have heq : (2 * (1 / (2 * max 1 (3 / c k))) ^ 2)⁻¹ = 2 * (max 1 (3 / c k)) ^ 2 := by
      have := hSpos.ne'
      field_simp
    rw [heq] at hlt
    have e : (((records (i k) hkT).rescale (c k) (hc k)).static b).neck.scale =
        c k * ((records (i k) hkT).static b).neck.scale :=
      ((records (i k) hkT).static b).rescale_scale (c k) (hc k)
    exact lt_of_lt_of_eq (six_lt_rescaled_of_sq (hc k) hlt) e.symm

theorem hrec6_of_knom {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (recs : ∀ k (i : Fin (F.tower.history k).eventCount),
      Surgery.Topology.GeometricCutoffRecord (F.tower.history k).toHistory i q) (Q : ℕ → ℝ)
    (hP5L : ∀ (D ε : ℝ) (m : ℕ), 0 < ε → ∃ T : ℝ, ∀ k, ∃ p : Surgery.Topology.CutoffParameters,
      p.delta = q.delta ∧ p.neckRadius = q.neckRadius ∧ p.fixed = q.fixed ∧
      p.recenterConstant = q.recenterConstant ∧ D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ε ∧
      m ≤ p.modelOrder ∧ ∃ records : ∀ i : Fin (F.tower.history k).eventCount,
        T ≤ (F.tower.history k).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (F.tower.history k).toHistory i p,
      (∀ i hi b, DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow ((records i hi).static b)) ∧
      ∀ i hi, (records i hi).nominalRadius = (recs k i).nominalRadius ∧
        (records i hi).delta = (recs k i).delta ∧
        (records i hi).order = (recs k i).order ∧
        (∀ α, HEq ((records i hi).neck α) ((recs k i).neck α)) ∧
        (∀ b, ((records i hi).static b).neck.scale = ((recs k i).static b).neck.scale) ∧
        ∀ (b) (z : Topology.Manifold.ThreeBall),
          ((records i hi).static b).inclusion (((records i hi).static b).witness.cap z) =
            ((recs k i).static b).inclusion (((recs k i).static b).witness.cap z))
    (hδq : Tendsto q.delta atTop (𝓝 0)) (hρa : AntitoneOn q.neckRadius (Ici 0)) :
    ∃ Tmin : (ℕ → ℝ) → ℕ → ℝ, ∀ T₀ : (ℕ → ℝ) → ℕ → ℝ, (∀ c n, Tmin c n ≤ T₀ c n) →
    (∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ᶠ k in atTop, T₀ c k ≤ (F.tower.history (ind k)).time (i k).succ) →
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
            Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder ∧ ∀ b, 6 < (Rc.static b).neck.scale := by
  obtain ⟨Tmin, hT⟩ := hjoint_of_knom recs Q hP5L hδq hρa
  exact ⟨Tmin, fun T₀ hT₀ hlateT => hrec6_of_nomDiag F Q T₀ (hT T₀ hT₀) hlateT⟩

theorem eventually_exists_canonicalWindowCutoffRecord_of_lateLinkedRecordsSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (hP5L : DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q) :
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
            Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder := by
  intro ind c hc Kh i hlate εcap Rcap mcap hεcap
  obtain ⟨T, hT⟩ := hP5L Rcap εcap mcap hεcap
  have hev : ∀ᶠ k in atTop, T ≤ (F.tower.history (ind k)).time (i k).succ := by
    filter_upwards [hlate.eventually_ge_atTop T] with k hk
    have e : c k * (Kh k).time (i k).succ = (F.tower.history (ind k)).time (i k).succ :=
      mul_div_cancel₀ _ (hc k).ne'
    exact e ▸ hk
  filter_upwards [hev] with k hk
  obtain ⟨p, -, -, -, -, hD, hacc, hord, records, hlink⟩ := hT (ind k)
  exact ⟨p.rescale (c k) (hc k), (records (i k) hk).rescale (c k) (hc k),
    fun b => ((records (i k) hk).static b).hasCanonicalWindow_rescale
      (DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow_hasCanonicalWindow _ (hlink (i k) hk b))
      (c k) (hc k), hacc, hD, hord⟩

theorem exists_uniform_capTubeHasNeckChart_of_lateLinkedRecordsSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (hP5L : DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < 1 / 11) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ C1 C2 : ℝ, Cs ≤ C1 → Cs ≤ C2 →
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          ∀ (b : ((Kh k).event (i k)).RetainedBoundaryIndex) (x : Topology.Manifold.ThreeBall),
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((Kh k).event (i k)).outputMetric ε C1 C2
              ((Rc.static b).inclusion ((Rc.static b).witness.cap x)),
              W.capTubeHasNeckChart ε := by
  obtain ⟨Cs, hCs, h⟩ := EventData.ObservedHistory.left_localized_bad_at_of_records F hε hε'
  exact ⟨Cs, hCs, fun C1 C2 h1 h2 => h C1 C2 h1 h2 (eventually_exists_canonicalWindowCutoffRecord_of_lateLinkedRecordsSupply hP5L)⟩

theorem eventually_forall_exists_cap_tube_neck_chart {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11)
    (hrec6 : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
            Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder ∧ ∀ b, 6 < (Rc.static b).neck.scale) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ C1 C2 : ℝ, Cs ≤ C1 → Cs ≤ C2 →
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          ∀ (b : ((Kh k).event (i k)).RetainedBoundaryIndex) (x : Topology.Manifold.ThreeBall),
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((Kh k).event (i k)).outputMetric ε C1 C2
              ((Rc.static b).inclusion ((Rc.static b).witness.cap x)),
              W.capTubeHasNeckChart ε := by
  obtain ⟨Cs, hCs, h⟩ := EventData.ObservedHistory.left_localized_bad_at_of_records F hε hε'
  exact ⟨Cs, hCs, fun C1 C2 h1 h2 => h C1 C2 h1 h2 (hrec_of_hrec6 F hrec6)⟩

theorem hrec6'_of_hrec6 {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hrec6 : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        Tendsto (fun k => c k * (Kh k).time (i k).succ) atTop atTop →
        ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
            Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder ∧ ∀ b, 6 < (Rc.static b).neck.scale) :
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        (∀ k : ℕ, ((k : ℝ) + 1) / 2 ≤ c k * (Kh k).time (i k).succ) →
        ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
            Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder ∧ ∀ b, 6 < (Rc.static b).neck.scale := by
  intro ind c hc Kh i hlate' εcap Rcap mcap hεcap
  exact hrec6 ind c hc i (tendsto_atTop_mono hlate' ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_div_const two_pos)) εcap Rcap mcap hεcap

theorem hcompat_of_decay {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} (ind : ℕ → ℕ) (c : ℕ → ℝ)
    (hdecay : ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, ((k : ℝ) + 1) / 2 ≤ s →
      q.delta s ≤ 1 / (2 * max 1 (3 / c k) * q.neckRadius 0))
    (hc : ∀ k, 0 < c k) (i : ∀ k, Fin (F.tower.history (ind k)).eventCount)
    (hlate' : ∀ k : ℕ, ((k : ℝ) + 1) / 2 ≤ c k *
      (((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory).time (i k).succ) :
    ∀ᶠ k in atTop, q.delta ((F.tower.history (ind k)).time (i k).succ) ≤
      1 / (2 * max 1 (3 / c k) * q.neckRadius 0) := by
  filter_upwards [hdecay] with k hk
  refine hk _ ?_
  have e : c k * (((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory).time
      (i k).succ = (F.tower.history (ind k)).time (i k).succ :=
    mul_div_cancel₀ _ (hc k).ne'
  exact e ▸ hlate' k

theorem hrec6'_of_nomDiag {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (Q : ℕ → ℝ) (T₀ : (ℕ → ℝ) → ℕ → ℝ)
    (hjoint : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ), (∀ k, 0 < c k) →
      ∃ (p : ℕ → Surgery.Topology.CutoffParameters)
        (recordsK : ∀ n (i : Fin (F.tower.history (ind n)).eventCount),
          T₀ c n ≤ (F.tower.history (ind n)).time i.succ →
          Surgery.Topology.GeometricCutoffRecord (F.tower.history (ind n)).toHistory i (p n)),
        (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) ∧
        (∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) ∧
        (∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) ∧ (∀ n : ℕ, n + 2 ≤ (p n).modelOrder) ∧
        (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Q n) ≤
          ((recordsK n i hi).static b).neck.scale))
    (hlateT : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        (∀ k : ℕ, ((k : ℝ) + 1) / 2 ≤ c k * (Kh k).time (i k).succ) →
        ∀ᶠ k in atTop, T₀ c k ≤ (F.tower.history (ind k)).time (i k).succ) :
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        (∀ k : ℕ, ((k : ℝ) + 1) / 2 ≤ c k * (Kh k).time (i k).succ) →
        ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
            Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder ∧ ∀ b, 6 < (Rc.static b).neck.scale := by
  intro ind c hc Kh i hlate εcap Rcap mcap hεcap
  obtain ⟨p, recordsK, hcan, hacc, hrad, hord, hsc⟩ := hjoint ind c hc
  have hT := hlateT ind c hc i hlate
  have h1 : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) ≤ εcap :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hεcap)).mono
      fun _ h => h.le
  have h2 : ∀ᶠ k : ℕ in atTop, Rcap ≤ (k : ℝ) + 1 :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).eventually_ge_atTop Rcap
  have h3 : ∀ᶠ k : ℕ in atTop, mcap ≤ k + 2 :=
    (eventually_ge_atTop mcap).mono fun k hk => hk.trans (Nat.le_add_right k 2)
  filter_upwards [hT, h1, h2, h3, eventually_ge_atTop 2] with k hk hk1 hk2 hk3 hk4
  refine ⟨(p k).rescale (c k) (hc k), (recordsK k (i k) hk).rescale (c k) (hc k),
    fun b => ?_, (hacc k).trans hk1, hk2.trans (hrad k), hk3.trans (hord k), fun b => ?_⟩
  · exact ((recordsK k (i k) hk).static b).hasCanonicalWindow_rescale (hcan k (i k) hk b)
      (c k) (hc k)
  · have e : (((recordsK k (i k) hk).rescale (c k) (hc k)).static b).neck.scale =
        c k * ((recordsK k (i k) hk).static b).neck.scale :=
      ((recordsK k (i k) hk).static b).rescale_scale (c k) (hc k)
    exact lt_of_lt_of_eq (six_lt_rescaled_scale hk4 (hc k) (hsc k (i k) hk b)) e.symm

theorem six_lt_neck_scale_of_lateLinkedRecordsSupply_of_linear_time_lower_bound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (hP5L : DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q)
    (hδq : Tendsto q.delta atTop (𝓝 0)) (hρa : AntitoneOn q.neckRadius (Ici 0))
    (hcompat : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        (∀ k : ℕ, ((k : ℝ) + 1) / 2 ≤ c k * (Kh k).time (i k).succ) →
        ∀ᶠ k in atTop, q.delta ((F.tower.history (ind k)).time (i k).succ) ≤
          1 / (2 * max 1 (3 / c k) * q.neckRadius 0)) :
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        (∀ k : ℕ, ((k : ℝ) + 1) / 2 ≤ c k * (Kh k).time (i k).succ) →
        ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
            Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder ∧ ∀ b, 6 < (Rc.static b).neck.scale := by
  intro ind c hc Kh i hlate' εcap Rcap mcap hεcap
  have hlate := (tendsto_atTop_mono hlate' ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_div_const two_pos))
  obtain ⟨T, hT⟩ := hP5L Rcap εcap mcap hεcap
  have hΛ : 0 < q.recenterConstant := by linarith [q.recenterConstant_ge_four]
  obtain ⟨Tδ, hTδ⟩ := Filter.eventually_atTop.mp
    (hδq.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * q.recenterConstant))))
  have hev : ∀ᶠ k in atTop, max T Tδ ≤ (F.tower.history (ind k)).time (i k).succ := by
    filter_upwards [hlate.eventually_ge_atTop (max T Tδ)] with k hk
    have e : c k * (Kh k).time (i k).succ = (F.tower.history (ind k)).time (i k).succ :=
      mul_div_cancel₀ _ (hc k).ne'
    exact e ▸ hk
  filter_upwards [hev, hcompat ind c hc i hlate'] with k hk hkc
  obtain ⟨p, hpδ, hpρ, -, hprc, hD, hacc, hord, records, hlink⟩ := hT (ind k)
  have hkT : T ≤ (F.tower.history (ind k)).time (i k).succ := (le_max_left _ _).trans hk
  have hkδ : q.delta ((F.tower.history (ind k)).time (i k).succ) ≤
      1 / (2 * q.recenterConstant) := hTδ _ ((le_max_right _ _).trans hk)
  have ht0 : 0 ≤ (F.tower.history (ind k)).time (i k).succ :=
    (F.tower.history (ind k)).toHistory.time_nonneg (i k).succ
  have hdel1 := q.delta_lt_one _ ht0
  have hdel0 := q.delta_pos _ ht0
  have hρ₁ : 0 < q.neckRadius 0 := q.neckRadius_pos 0 le_rfl
  have hSpos : 0 < max 1 (3 / c k) := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨p.rescale (c k) (hc k), (records (i k) hkT).rescale (c k) (hc k),
    fun b => ?_, hacc, hD, hord, fun b => ?_⟩
  · exact ((records (i k) hkT).static b).hasCanonicalWindow_rescale
      (DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow_hasCanonicalWindow _ (hlink (i k) hkT b))
      (c k) (hc k)
  · have hΛδ : p.recenterConstant * q.delta ((F.tower.history (ind k)).time (i k).succ) ≤
        1 / 2 := by
      rw [hprc]
      have h1 := (le_div_iff₀ (by positivity)).1 hkδ
      nlinarith
    have hδρ : q.delta ((F.tower.history (ind k)).time (i k).succ) ^ 2 * q.neckRadius 0 ≤
        1 / (2 * max 1 (3 / c k)) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 := (le_div_iff₀ (by positivity)).1 hkc
      calc q.delta ((F.tower.history (ind k)).time (i k).succ) ^ 2 * q.neckRadius 0 *
            (2 * max 1 (3 / c k)) =
          q.delta ((F.tower.history (ind k)).time (i k).succ) *
            (q.delta ((F.tower.history (ind k)).time (i k).succ) *
              (2 * max 1 (3 / c k) * q.neckRadius 0)) := by ring
        _ ≤ q.delta ((F.tower.history (ind k)).time (i k).succ) * 1 :=
          mul_le_mul_of_nonneg_left h2 hdel0.le
        _ ≤ 1 := by linarith
    have hlt := Surgery.Topology.RetainedCoreHistory.inv_two_mul_sq_lt_static_scale_record_delta
      (records (i k) hkT)
      (δ₀ := q.delta ((F.tower.history (ind k)).time (i k).succ)) (ρ₁ := q.neckRadius 0)
      (ρ₀ := 1 / (2 * max 1 (3 / c k))) hΛδ (le_of_eq (congrFun hpδ _))
      (by rw [hpρ]; exact hρa (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht0) ht0) hδρ b
    have heq : (2 * (1 / (2 * max 1 (3 / c k))) ^ 2)⁻¹ = 2 * (max 1 (3 / c k)) ^ 2 := by
      have := hSpos.ne'
      field_simp
    rw [heq] at hlt
    have e : (((records (i k) hkT).rescale (c k) (hc k)).static b).neck.scale =
        c k * ((records (i k) hkT).static b).neck.scale :=
      ((records (i k) hkT).static b).rescale_scale (c k) (hc k)
    exact lt_of_lt_of_eq (six_lt_rescaled_of_sq (hc k) hlt) e.symm

theorem hrec6'_of_knom {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (recs : ∀ k (i : Fin (F.tower.history k).eventCount),
      Surgery.Topology.GeometricCutoffRecord (F.tower.history k).toHistory i q) (Q : ℕ → ℝ)
    (hP5L : ∀ (D ε : ℝ) (m : ℕ), 0 < ε → ∃ T : ℝ, ∀ k, ∃ p : Surgery.Topology.CutoffParameters,
      p.delta = q.delta ∧ p.neckRadius = q.neckRadius ∧ p.fixed = q.fixed ∧
      p.recenterConstant = q.recenterConstant ∧ D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ε ∧
      m ≤ p.modelOrder ∧ ∃ records : ∀ i : Fin (F.tower.history k).eventCount,
        T ≤ (F.tower.history k).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (F.tower.history k).toHistory i p,
      (∀ i hi b, DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow ((records i hi).static b)) ∧
      ∀ i hi, (records i hi).nominalRadius = (recs k i).nominalRadius ∧
        (records i hi).delta = (recs k i).delta ∧
        (records i hi).order = (recs k i).order ∧
        (∀ α, HEq ((records i hi).neck α) ((recs k i).neck α)) ∧
        (∀ b, ((records i hi).static b).neck.scale = ((recs k i).static b).neck.scale) ∧
        ∀ (b) (z : Topology.Manifold.ThreeBall),
          ((records i hi).static b).inclusion (((records i hi).static b).witness.cap z) =
            ((recs k i).static b).inclusion (((recs k i).static b).witness.cap z))
    (hδq : Tendsto q.delta atTop (𝓝 0)) (hρa : AntitoneOn q.neckRadius (Ici 0)) :
    ∃ Tmin : (ℕ → ℝ) → ℕ → ℝ, ∀ T₀ : (ℕ → ℝ) → ℕ → ℝ, (∀ c n, Tmin c n ≤ T₀ c n) →
    (∀ c : ℕ → ℝ, ∀ᶠ k : ℕ in atTop, T₀ c k ≤ ((k : ℝ) + 1) / 2) →
    ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        (∀ k : ℕ, ((k : ℝ) + 1) / 2 ≤ c k * (Kh k).time (i k).succ) →
        ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
            Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder ∧ ∀ b, 6 < (Rc.static b).neck.scale := by
  obtain ⟨Tmin, hT⟩ := hjoint_of_knom recs Q hP5L hδq hρa
  refine ⟨Tmin, fun T₀ hT₀ hgrow => hrec6'_of_nomDiag F Q T₀ (hT T₀ hT₀) ?_⟩
  intro ind c hc Kh i hlate'
  filter_upwards [hgrow c] with k hk
  have e : c k * (Kh k).time (i k).succ = (F.tower.history (ind k)).time (i k).succ :=
    mul_div_cancel₀ _ (hc k).ne'
  exact hk.trans (e ▸ hlate' k)

theorem hcenE_of_noShortcut_late {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {C1f C2f m : ℝ} {kk : ℕ}
    (hε : 0 < ε) (hε' : ε < 1 / 11)
    (hCs1 : DifferentialGeometry.RicciFlow.LongTime.capCollarCs.{u} ε ≤ C1)
    (hCs2 : DifferentialGeometry.RicciFlow.LongTime.capCollarCs.{u} ε ≤ C2)
    (hrec : ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
      let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
        ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
      ∀ i : ∀ k, Fin (Kh k).eventCount,
        (∀ k : ℕ, ((k : ℝ) + 1) / 2 ≤ c k * (Kh k).time (i k).succ) →
        ∀ (εcap Rcap : ℝ) (mcap : ℕ), 0 < εcap →
        ∀ᶠ k in atTop, ∃ (pp : Surgery.Topology.CutoffParameters) (Rc : Surgery.Topology.GeometricCutoffRecord (Kh k) (i k) pp),
          (∀ b, (Rc.static b).hasCanonicalWindow) ∧ pp.modelAccuracy ≤ εcap ∧
            Rcap ≤ pp.modelRadius ∧ mcap ≤ pp.modelOrder ∧ ∀ b, 6 < (Rc.static b).neck.scale) :
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                    ((seedTrace k).point ((Kh k).activeStage (σ k))
                      ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                  ENNReal.ofReal (L k / Real.sqrt (R k)) →
              4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ (2 : ℕ) / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
        ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
        ∀ᶠ k in atTop, ∀ (p' : ((Kh k).stage (i k).castSucc).Carrier)
          (q : ((Kh k).stage (i k).succ).Carrier), HEq (y k) q →
          ((Kh k).event (i k)).RegularCrossing p' q →
          ∀ D : ((Kh k).event (i k)).BufferedFootprintData p' q ε C1f C2f m kk,
          ∀ᶠ n in atTop, ∀ (t : Icc (0 : ℝ) (Kh k).horizon) (z : ((Kh k).stageAt t).Carrier),
            (t : ℝ) = D.v n → HEq z p' → ∀ (hav : aSeed k ≤ t) (hvt : t ≤ Tn k),
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage t) t)
                ((seedTrace k).point ((Kh k).activeStage t) ((Kh k).activeStage_mono hav)
                  ((Kh k).activeStage_mono hvt)) z ≤
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                  ((seedTrace k).point ((Kh k).activeStage (σ k))
                    ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                ENNReal.ofReal (L k / (4 * Real.sqrt (R k))) := by
  intro ind c hc Kh Tn pT hTc aSeed haT hclock h1 hsm seedTrace σ y R hsT has L hRdef hRpos hRr hL
    hsel hgood hwin hwin' hroom hradii i hi
  have hlate : ∀ k : ℕ, ((k : ℝ) + 1) / 2 ≤ c k * (Kh k).time (i k).succ := by
    intro k
    have hck := hc k
    have has' : (aSeed k : ℝ) ≤ σ k := Subtype.coe_le_coe.mpr (has k)
    have hcl := hclock k
    have h1k := h1 k
    have hT := hTc k
    rw [← hi k]
    nlinarith [mul_le_mul_of_nonneg_left has' hck.le,
      mul_nonneg hck.le (by nlinarith : (0 : ℝ) ≤ (Tn k : ℝ) - 2)]
  obtain ⟨ε₀, hε₀, hseedprot⟩ := exists_seed_not_mem_innerWindow.{u}
  obtain ⟨Rcap, mcap, εcap, -, hεcap, hRcap, hcolev⟩ :=
    DifferentialGeometry.RicciFlow.LongTime.capCollar_of_record.{u} hε hε'
  have hrecEv := hrec ind c hc i hlate (min (min (1 / 2) ε₀) εcap) Rcap (max mcap 2)
    (lt_min (lt_min (by norm_num) hε₀) hεcap)
  have haσ : ∀ᶠ k in atTop, aSeed k < σ k := by
    filter_upwards [hwin 1 one_pos] with k hk
    have h0 : (0 : ℝ) < 1 / R k := by
      have := hRpos k
      positivity
    exact Subtype.coe_lt_coe.mp (by linarith)
  have hLpos : ∀ᶠ k in atTop, 0 < L k := hL.eventually_gt_atTop 0
  filter_upwards [hrecEv, haσ, hLpos] with k hk haσk hLk
  obtain ⟨pp, Rc, hcan, hacc, hrad, hord, hscale⟩ := hk
  have hacc1 : pp.modelAccuracy ≤ 1 / 2 := hacc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hacc2 : pp.modelAccuracy ≤ ε₀ := hacc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hacc3 : pp.modelAccuracy ≤ εcap := hacc.trans (min_le_right _ _)
  have hord1 : mcap ≤ pp.modelOrder := (le_max_left _ _).trans hord
  have hord2 : 2 ≤ pp.modelOrder := (le_max_right _ _).trans hord
  have hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < pp.modelRadius := hRcap.trans_le hrad
  have hcol := hcolev Rc hcan hacc3 hrad hord1 C1 C2 hCs1 hCs2
  have hseedk : ∀ (b : ((Kh k).event (i k)).RetainedBoundaryIndex)
      (h1' : (Kh k).activeStage (aSeed k) ≤ (i k).succ)
      (h2' : (i k).succ ≤ (Kh k).activeStage (Tn k)),
      (seedTrace k).point (i k).succ h1' h2' ∉ (Rc.static b).window ''
        {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius | ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} :=
    fun b h1' h2' => hseedprot Rc hcan hacc2 hord2 hD hscale
      ((Kh k).seed_scalar_succ_le (i k) (haT k) (hsm k) (hclock k) (seedTrace k) (hsT k)
        (has k) (hi k) h1' h2') b
  have hδ : 0 < L k / (4 * Real.sqrt (R k)) := by
    have := Real.sqrt_pos.mpr (hRpos k)
    positivity
  exact (Kh k).hcenE_history (i k) Rc hcan hacc1 hD hcol (haT k) (seedTrace k) (hsT k)
    (has k) (hi k) haσk hseedk (y k) (hsel k) hδ

end DifferentialGeometry.RicciFlow.LongTime
