import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6SurgeryParamCompatP6PC
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Analysis.Estimates.ElementaryBounds
import DifferentialGeometry.Analysis.Real.PowBandIndex

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery Set
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section Chain

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem qcan_le_radius (S : PreparedSpatialChain pBase C P g) (m : ℕ) :
    (S.state m).prepared.qcan ≤ ((S.state m).radius ^ 2)⁻¹ := by
  have h1 := (S.state m).prepared.Qbirth_ge
  have h2 := (S.state m).prepared.Qall_eq
  have h3 := (S.state m).threshold_le
  have hq : (S.state m).prepared.qcan ≤ (S.state m).prepared.Qbirth :=
    le_trans (le_max_left _ (S.state m).prepared.qs) (le_trans (le_max_right 1 _) h1)
  have hQ : (S.state m).prepared.Qbirth ≤ (S.state m).prepared.Qall := by
    rw [h2]
    exact le_max_left _ _
  exact hq.trans (hQ.trans h3)

theorem radius_antitone (S : PreparedSpatialChain pBase C P g) :
    Antitone (fun m => (S.state m).radius) :=
  antitone_nat_of_succ_le fun n => (S.successor n).radius_le

theorem invSq_radius_mono (S : PreparedSpatialChain pBase C P g) {m M : ℕ} (h : m ≤ M) :
    ((S.state m).radius ^ 2)⁻¹ ≤ ((S.state M).radius ^ 2)⁻¹ :=
  inv_anti₀ (pow_pos (S.state M).radius_pos 2)
    (pow_le_pow_left₀ (S.state M).radius_pos.le (radius_antitone S h) 2)

theorem qcan_le_qcanSup (S : PreparedSpatialChain pBase C P g) {v : ℝ} {m : ℕ}
    (hm : m ≤ ⌈v⌉₊) : (S.state m).prepared.qcan ≤ qcanSup S v :=
  Finset.le_sup' (fun m => (S.state m).prepared.qcan)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

theorem qcanSup_le_radius (S : PreparedSpatialChain pBase C P g) (v : ℝ) :
    qcanSup S v ≤ ((S.state ⌈v⌉₊).radius ^ 2)⁻¹ := by
  unfold qcanSup
  refine Finset.sup'_le _ _ fun m hm => ?_
  have hmN : m ≤ ⌈v⌉₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  exact (qcan_le_radius S m).trans (invSq_radius_mono S hmN)

theorem qcanSup_natCast_le_radius (S : PreparedSpatialChain pBase C P g) (N : ℕ) :
    qcanSup S (N : ℝ) ≤ ((S.state N).radius ^ 2)⁻¹ := by
  have h := qcanSup_le_radius S (N : ℝ)
  rwa [Nat.ceil_natCast] at h

theorem qcanSup_natCast_le_of_le_ceil (S : PreparedSpatialChain pBase C P g) {N : ℕ} {v : ℝ}
    (h : N ≤ ⌈v⌉₊) : qcanSup S (N : ℝ) ≤ qcanSup S v := by
  unfold qcanSup
  refine Finset.sup'_le _ _ fun m hm => ?_
  have hmN : m ≤ N := by
    have h' := Finset.mem_range.mp hm
    rw [Nat.ceil_natCast] at h'
    omega
  exact qcan_le_qcanSup S (hmN.trans h)

end Chain

theorem exists_three_pow_gt (v : ℝ) : ∃ m : ℕ, v < (3 : ℝ) ^ m :=
  ⟨DifferentialGeometry.Analysis.Real.powBandIndex 3 (by norm_num) v,
    DifferentialGeometry.Analysis.Real.powBandIndex_spec (by norm_num) v⟩

def bandIdx (v : ℝ) : ℕ :=
  Nat.find (exists_three_pow_gt v)

private theorem bandIdx_P6JS_eq_powBandIndex (v : ℝ) :
    bandIdx v = DifferentialGeometry.Analysis.Real.powBandIndex 3 (by norm_num) v := by
  apply le_antisymm
  · exact Nat.find_min' (exists_three_pow_gt v)
      (DifferentialGeometry.Analysis.Real.powBandIndex_spec (by norm_num) v)
  · exact DifferentialGeometry.Analysis.Real.powBandIndex_min (by norm_num)
      (Nat.find_spec (exists_three_pow_gt v))

theorem bandIdx_spec (v : ℝ) : v < (3 : ℝ) ^ bandIdx v := by
  rw [bandIdx_P6JS_eq_powBandIndex v]
  exact DifferentialGeometry.Analysis.Real.powBandIndex_spec (by norm_num) v

theorem bandIdx_min {v : ℝ} {m : ℕ} (h : v < (3 : ℝ) ^ m) : bandIdx v ≤ m := by
  rw [bandIdx_P6JS_eq_powBandIndex v]
  exact DifferentialGeometry.Analysis.Real.powBandIndex_min (by norm_num) h

theorem le_of_lt_bandIdx {v : ℝ} {k : ℕ} (hk : k < bandIdx v) : (3 : ℝ) ^ k ≤ v := by
  by_contra hlt
  have hvk : v < (3 : ℝ) ^ k := lt_of_not_ge hlt
  have hle : bandIdx v ≤ k := bandIdx_min hvk
  omega

theorem horizon_le_of_bandIdx {v : ℝ} (hv : 0 ≤ v) :
    preparedSpatialHorizon (bandIdx v) ≤ v := by
  rcases h : bandIdx v with _ | k
  · exact hv
  · change (3 : ℝ) ^ k ≤ v
    exact le_of_lt_bandIdx (by omega)

theorem bandIdx_mono {v w : ℝ} (h : v ≤ w) : bandIdx v ≤ bandIdx w := by
  rw [bandIdx_P6JS_eq_powBandIndex v, bandIdx_P6JS_eq_powBandIndex w]
  exact DifferentialGeometry.Analysis.Real.powBandIndex_mono (by norm_num) h

theorem bandIdx_le_ceil (v : ℝ) : bandIdx v ≤ ⌈v⌉₊ := by
  rw [bandIdx_P6JS_eq_powBandIndex v]
  exact DifferentialGeometry.Analysis.Real.powBandIndex_min (by norm_num)
    ((Nat.le_ceil v).trans_lt (nat_lt_three_pow _))

section Band

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : OrientedThreeStage.{u}} {g : P.Metric}

def qcanBand (S : PreparedSpatialChain pBase C P g) (v : ℝ) : ℝ :=
  qcanSup S (bandIdx v : ℝ)

theorem hQ_qcanBand (S : PreparedSpatialChain pBase C P g) (v : ℝ) (hv : 0 ≤ v) :
    ∃ m : ℕ, preparedSpatialHorizon m ≤ v ∧ v < (3 : ℝ) ^ m ∧
      (S.state m).prepared.qcan ≤ qcanBand S v :=
  ⟨bandIdx v, horizon_le_of_bandIdx hv, bandIdx_spec v,
    qcan_le_qcanSup S (Nat.ceil_natCast _).ge⟩

theorem qcanBand_mono (S : PreparedSpatialChain pBase C P g) {v w : ℝ} (h : v ≤ w) :
    qcanBand S v ≤ qcanBand S w :=
  qcanSup_mono S (Nat.cast_le.mpr (bandIdx_mono h))

theorem qcanBand_le_qcanSup (S : PreparedSpatialChain pBase C P g) (v : ℝ) :
    qcanBand S v ≤ qcanSup S v :=
  qcanSup_natCast_le_of_le_ceil S (bandIdx_le_ceil v)

theorem qcanBand_le_radius (S : PreparedSpatialChain pBase C P g) (v : ℝ) :
    qcanBand S v ≤ ((S.state (bandIdx v)).radius ^ 2)⁻¹ :=
  qcanSup_natCast_le_radius S (bandIdx v)

theorem qcanBand_timeLast_le (S : PreparedSpatialChain pBase C P g)
    (H : RetainedCoreHistory.{u}) :
    qcanBand S (H.time (Fin.last H.eventCount)) ≤ qcanBand S H.horizon :=
  qcanBand_mono S H.time_le_horizon

theorem qcanBand_le_qcanSup_timeLast (S : PreparedSpatialChain pBase C P g)
    (H : RetainedCoreHistory.{u})
    (h : bandIdx H.horizon ≤ ⌈H.time (Fin.last H.eventCount)⌉₊) :
    qcanBand S H.horizon ≤ qcanSup S (H.time (Fin.last H.eventCount)) :=
  qcanSup_natCast_le_of_le_ceil S h

theorem eventSlabsDerivative_qcanBand (S : PreparedSpatialChain pBase C P g)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower) (n : ℕ) :
    (F.tower.history n).EventSlabsDerivative C.Ctime
      (qcanBand S (F.tower.history n).horizon) (Fin.last (F.tower.history n).eventCount) := by
  have h := timeDerivativeSupply_of_astra_threshold S εcut Dcut mcut W hshift hoffset F
    hTower (qcanBand S) (hQ_qcanBand S)
  intro j _ y t ht hR
  have htH : t ≤ (F.tower.history n).horizon :=
    ht.2.le.trans (((F.tower.history n).time_strictMono.monotone (Fin.le_last _)).trans
      (F.tower.history n).time_le_horizon)
  exact h.1 n j y t ht ((qcanBand_mono S htH).trans_lt hR)

theorem eventSlabsDerivative_qcanBandLast (S : PreparedSpatialChain pBase C P g)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower) (n : ℕ) :
    (F.tower.history n).EventSlabsDerivative C.Ctime
      (qcanBand S ((F.tower.history n).time (Fin.last (F.tower.history n).eventCount)))
      (Fin.last (F.tower.history n).eventCount) := by
  have h := timeDerivativeSupply_of_astra_threshold S εcut Dcut mcut W hshift hoffset F
    hTower (qcanBand S) (hQ_qcanBand S)
  intro j _ y t ht hR
  have htL : t ≤ (F.tower.history n).time (Fin.last (F.tower.history n).eventCount) :=
    ht.2.le.trans ((F.tower.history n).time_strictMono.monotone (Fin.le_last _))
  exact h.1 n j y t ht ((qcanBand_mono S htL).trans_lt hR)

theorem exists_activation_ge (v : ℝ) : ∃ j : ℕ, v ≤ (5 / 6 : ℝ) * 3 ^ j :=
  ⟨⌈v⌉₊, (Nat.le_ceil v).trans (nat_le_activation _)⟩

theorem neckRadius_diagonal_le_band (S : PreparedSpatialChain pBase C P g) {v : ℝ}
    (hv : 0 ≤ v) :
    (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius v ≤
      (S.state (bandIdx v)).radius := by
  have hright := Nat.find_spec (exists_activation_ge v)
  have hleft : ∀ i < Nat.find (exists_activation_ge v), (5 / 6 : ℝ) * 3 ^ i < v :=
    fun i hi => not_le.mp (Nat.find_min (exists_activation_ge v) hi)
  rw [neckRadius_diagonal_eq_band S _ hv hright hleft]
  refine radius_antitone S ?_
  by_contra hlt
  have h1 := le_of_lt_bandIdx (not_le.mp hlt)
  have h3 : (0 : ℝ) < 3 ^ Nat.find (exists_activation_ge v) := by positivity
  linarith

end Band

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem scale_gt_of_params {H : RetainedCoreHistory.{u}} {p : CutoffParameters}
    {i : Fin H.eventCount} (R : GeometricCutoffRecord H.toHistory i p)
    (hΛ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    (b : (H.toHistory.event i).RetainedBoundaryIndex) :
    (2 * (p.delta (H.time i.succ) ^ 2 * p.neckRadius (H.time i.succ)) ^ 2)⁻¹ <
      (R.static b).neck.scale :=
  RetainedCoreHistory.inv_two_mul_sq_lt_static_scale_record_delta R hΛ le_rfl le_rfl le_rfl b

theorem birth_arith {Q r δ ρ Cb s : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hQ : Q ≤ (r ^ 2)⁻¹) (hδρ : δ * ρ ≤ r) (hCb : 2 * δ ^ 2 ≤ Cb)
    (hs : (2 * (δ ^ 2 * ρ) ^ 2)⁻¹ < s) : Q ≤ Cb * s :=
  DifferentialGeometry.Analysis.Estimates.le_mul_of_inv_sq_and_two_mul_sq_le
    hr hδ hρ hQ hδρ hCb hs

def CapBirthSupply (Ho : ℕ → RetainedCoreHistory.{u}) (thr : ℕ → ℝ)
    (p : ℕ → CutoffParameters) (ρt Cb : ℕ → ℝ) : Prop :=
  ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
    (p n).recenterConstant * (p n).delta ((Ho n).time i.succ) ≤ 1 / 2 ∧
      2 * (p n).delta ((Ho n).time i.succ) ^ 2 ≤ Cb n ∧
      (p n).delta ((Ho n).time i.succ) * (p n).neckRadius ((Ho n).time i.succ) ≤ ρt n

theorem capBirthBudget_of_supply {Ho : ℕ → RetainedCoreHistory.{u}} {thr : ℕ → ℝ}
    {p : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      GeometricCutoffRecord (Ho n).toHistory i (p n)}
    {Qs Cb ρt : ℕ → ℝ} (hρt : ∀ n, 0 < ρt n) (hQ : ∀ n, Qs n ≤ (ρt n ^ 2)⁻¹)
    (hsup : CapBirthSupply Ho thr p ρt Cb) :
    CapBirthBudget Ho thr p recordsK Qs Cb := by
  intro n i hi b
  obtain ⟨hΛ, hCb, hδρ⟩ := hsup n i hi
  have ht : 0 ≤ (Ho n).time i.succ := (Ho n).toHistory.time_nonneg i.succ
  exact birth_arith (hρt n) ((p n).delta_pos _ ht) ((p n).neckRadius_pos _ ht) (hQ n) hδρ hCb
    (scale_gt_of_params (recordsK n i hi) hΛ b)

section Instances

variable {pBase : CutoffParameters} {Cc : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants}
  {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem capBirthBudget_horizon_of_supply (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase Cc P g)
    {Ho : ℕ → RetainedCoreHistory.{u}} {thr : ℕ → ℝ} {p : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      GeometricCutoffRecord (Ho n).toHistory i (p n)} {Cb : ℕ → ℝ}
    (hsup : CapBirthSupply Ho thr p (fun n => (S.state ⌈(Ho n).horizon⌉₊).radius) Cb) :
    CapBirthBudget Ho thr p recordsK
      (fun n => DifferentialGeometry.RicciFlow.LongTime.qcanSup S (Ho n).horizon) Cb :=
  capBirthBudget_of_supply (fun _ => (S.state _).radius_pos)
    (fun n => DifferentialGeometry.RicciFlow.LongTime.qcanSup_le_radius S (Ho n).horizon) hsup

theorem capBirthBudget_band_of_supply (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase Cc P g)
    {Ho : ℕ → RetainedCoreHistory.{u}} {thr : ℕ → ℝ} {p : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      GeometricCutoffRecord (Ho n).toHistory i (p n)} {Cb : ℕ → ℝ}
    (hsup : CapBirthSupply Ho thr p
      (fun n => (S.state (DifferentialGeometry.RicciFlow.LongTime.bandIdx (Ho n).horizon)).radius) Cb) :
    CapBirthBudget Ho thr p recordsK
      (fun n => DifferentialGeometry.RicciFlow.LongTime.qcanBand S (Ho n).horizon) Cb :=
  capBirthBudget_of_supply (fun _ => (S.state _).radius_pos)
    (fun n => DifferentialGeometry.RicciFlow.LongTime.qcanBand_le_radius S (Ho n).horizon) hsup

theorem capBirthSupply_band_of_paramCompat
    (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase Cc P g)
    {Ho : ℕ → RetainedCoreHistory.{u}} {thr : ℕ → ℝ} {p : ℕ → CutoffParameters} {Cb : ℕ → ℝ}
    {θ : ℝ} (hpc : ∀ n, SurgeryParamCompat (p n) θ)
    (hlink : ∀ n, (p n).neckRadius (Ho n).horizon ≤
      (S.state (DifferentialGeometry.RicciFlow.LongTime.bandIdx (Ho n).horizon)).radius)
    (hwin : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      (Ho n).horizon ≤ θ * (Ho n).time i.succ)
    (hlate : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      (p n).recenterConstant * (p n).delta ((Ho n).time i.succ) ≤ 1 / 2 ∧
        2 * (p n).delta ((Ho n).time i.succ) ^ 2 ≤ Cb n) :
    CapBirthSupply Ho thr p
      (fun n => (S.state (DifferentialGeometry.RicciFlow.LongTime.bandIdx (Ho n).horizon)).radius) Cb := by
  intro n i hi
  obtain ⟨hΛ, hCb⟩ := hlate n i hi
  refine ⟨hΛ, hCb, ?_⟩
  have ht : 0 ≤ (Ho n).time i.succ := (Ho n).toHistory.time_nonneg i.succ
  have hτh : (Ho n).time i.succ ≤ (Ho n).horizon :=
    ((Ho n).time_strictMono.monotone (Fin.le_last _)).trans (Ho n).time_le_horizon
  exact ((hpc n).2 _ _ ht hτh (hwin n i hi)).trans (hlink n)

theorem link_diagonal (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase Cc P g)
    (Ho : ℕ → RetainedCoreHistory.{u}) (n : ℕ) :
    (CutoffParameters.diagonal (fun k => (S.observation k).parameters)).neckRadius (Ho n).horizon ≤
      (S.state (DifferentialGeometry.RicciFlow.LongTime.bandIdx (Ho n).horizon)).radius :=
  DifferentialGeometry.RicciFlow.LongTime.neckRadius_diagonal_le_band S
    (((Ho n).toHistory.time_nonneg _).trans (Ho n).time_le_horizon)

end Instances

theorem exists_lateDelta (q : CutoffParameters) (hδq : Tendsto q.delta atTop (𝓝 0))
    {Cb : ℕ → ℝ} (hCb : ∀ n, 0 < Cb n) (n : ℕ) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      q.recenterConstant * q.delta t ≤ 1 / 2 ∧ 2 * q.delta t ^ 2 ≤ Cb n := by
  have hrc : 0 < q.recenterConstant := by linarith [q.recenterConstant_ge_four]
  have hε : (0 : ℝ) < min (1 / (2 * q.recenterConstant)) (Cb n / 2) :=
    lt_min (by positivity) (by linarith [hCb n])
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((hδq.eventually (ge_mem_nhds hε)).and (eventually_ge_atTop 0))
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨h1, h0⟩ := hT t ht
  have hd0 := q.delta_pos t h0
  have hd1 := q.delta_lt_one t h0
  have hA : q.delta t ≤ 1 / (2 * q.recenterConstant) := h1.trans (min_le_left _ _)
  have hB : q.delta t ≤ Cb n / 2 := h1.trans (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at hA
    nlinarith
  · nlinarith

def lateDeltaThr (q : CutoffParameters) (hδq : Tendsto q.delta atTop (𝓝 0))
    {Cb : ℕ → ℝ} (hCb : ∀ n, 0 < Cb n) (n : ℕ) : ℝ :=
  Classical.choose (exists_lateDelta q hδq hCb n)

theorem lateDelta_of_thr (q : CutoffParameters) (hδq : Tendsto q.delta atTop (𝓝 0))
    {Cb : ℕ → ℝ} (hCb : ∀ n, 0 < Cb n) {n : ℕ} {t : ℝ} (ht : lateDeltaThr q hδq hCb n ≤ t) :
    q.recenterConstant * q.delta t ≤ 1 / 2 ∧ 2 * q.delta t ^ 2 ≤ Cb n :=
  Classical.choose_spec (exists_lateDelta q hδq hCb n) t ht

theorem exists_farRadius_violates {s Cb rprev : ℝ} (hs : 0 < s) (hCb : 0 < Cb)
    (hr : 0 < rprev) :
    ∃ r : ℝ, 0 < r ∧ r ≤ rprev ∧ ∀ Q : ℝ, (r ^ 2)⁻¹ ≤ Q → ¬ Q ≤ Cb * s := by
  set r := min rprev (1 / (Cb * s + 1)) with hrdef
  have hcs : 0 < Cb * s + 1 := by positivity
  have hr0 : 0 < r := lt_min hr (by positivity)
  have hr1 : r ≤ 1 / (Cb * s + 1) := min_le_right _ _
  have hr1' : r ≤ 1 := hr1.trans (by rw [div_le_one hcs]; nlinarith [mul_pos hCb hs])
  refine ⟨r, hr0, min_le_left _ _, fun Q hQ hle => ?_⟩
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hkey : Cb * s + 1 ≤ (r ^ 2)⁻¹ := by
    rw [le_inv_comm₀ hcs (by positivity)]
    calc r ^ 2 ≤ r := hr2
      _ ≤ 1 / (Cb * s + 1) := hr1
      _ = (Cb * s + 1)⁻¹ := one_div _
  linarith

theorem two_step_core {δ ρ₀ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : 0 < ρ₀) :
    ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ ≤ ρ₁ ∧ ρ₁ ≤ ρ₀ ∧ δ * ρ₀ ≤ ρ₁ ∧ δ * ρ₁ ≤ ρ₂ ∧ ρ₂ < δ * ρ₀ :=
  DifferentialGeometry.Analysis.Estimates.exists_two_step_contraction_undershoot hδ0 hδ1 hρ

theorem sub_sq_div_le_sub_div {σ L R : ℝ} (hL : 1 ≤ L) (hR : 0 < R) :
    σ - L ^ 2 / R ≤ σ - L / R := by
  have h : L / R ≤ L ^ 2 / R := div_le_div_of_nonneg_right (by nlinarith) hR.le
  linarith

theorem window_le_three_of_normalized {h Tno c Tn σ L R τ : ℝ} (hc : 0 < c)
    (hcT : c * Tn = Tno) (h2c : 2 * c < Tno) (hT1 : 1 ≤ Tno) (hσ : Tn - 1 / 2 ≤ σ - L / R)
    (hh : h ≤ Tno + 1) (hτ : c * (σ - L / R) ≤ τ) : h ≤ 3 * τ :=
  DifferentialGeometry.Analysis.Estimates.le_three_mul_of_normalized_window
    hc hcT h2c hT1 hσ hh hτ

theorem hbirth_horizon_of_supply {pBase : CutoffParameters}
    {Cc : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase Cc P g)
    {Ho : ℕ → RetainedCoreHistory.{u}} {thr : ℕ → ℝ} {p : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      GeometricCutoffRecord (Ho n).toHistory i (p n)} {Cb : ℕ → ℝ}
    (hsup : CapBirthSupply Ho thr p (fun n => (S.state ⌈(Ho n).horizon⌉₊).radius) Cb)
    (hJ7b : ∀ n i hi b, max (0 : ℝ) 1 ≤ Cb n * ((recordsK n i hi).static b).neck.scale) :
    ∀ n i hi b, max (DifferentialGeometry.RicciFlow.LongTime.qcanSup S (Ho n).horizon) 1 ≤
      Cb n * ((recordsK n i hi).static b).neck.scale :=
  hbirth_of_records (capBirthBudget_horizon_of_supply S hsup) hJ7b

theorem hbirth_band_of_supply {pBase : CutoffParameters}
    {Cc : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase Cc P g)
    {Ho : ℕ → RetainedCoreHistory.{u}} {thr : ℕ → ℝ} {p : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      GeometricCutoffRecord (Ho n).toHistory i (p n)} {Cb : ℕ → ℝ} {θ : ℝ}
    (hpc : ∀ n, SurgeryParamCompat (p n) θ)
    (hlink : ∀ n, (p n).neckRadius (Ho n).horizon ≤
      (S.state (DifferentialGeometry.RicciFlow.LongTime.bandIdx (Ho n).horizon)).radius)
    (hwin : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      (Ho n).horizon ≤ θ * (Ho n).time i.succ)
    (hlate : ∀ n (i : Fin (Ho n).eventCount), thr n ≤ (Ho n).time i.succ →
      (p n).recenterConstant * (p n).delta ((Ho n).time i.succ) ≤ 1 / 2 ∧
        2 * (p n).delta ((Ho n).time i.succ) ^ 2 ≤ Cb n)
    (hJ7b : ∀ n i hi b, max (0 : ℝ) 1 ≤ Cb n * ((recordsK n i hi).static b).neck.scale) :
    ∀ n i hi b, max (DifferentialGeometry.RicciFlow.LongTime.qcanBand S (Ho n).horizon) 1 ≤
      Cb n * ((recordsK n i hi).static b).neck.scale :=
  hbirth_of_records
    (capBirthBudget_band_of_supply S
      (capBirthSupply_band_of_paramCompat S hpc hlink hwin hlate)) hJ7b

end DifferentialGeometry.RicciFlow.Surgery.Topology
