module

public import DifferentialGeometry.Topology.EMetricSpace.BallChain
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Topology.EMetricSpace.ChainBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceSliceLateRecords
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceChainBuffers
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceChainBuffers
public import DifferentialGeometry.Geometry.Metric.LevelSetChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceTracedSecondLevelWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceTracedSecondLevel

@[expose] public section
section BoundedCurvatureAtDistanceSliceRebaseWindowSource

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem OrientedThreeStage.ClosedSlab.exists_rebase_chain_window {P : OrientedThreeStage.{u}}
    {a T : ℝ} (A : P.ClosedSlab a T) (Cgrad : ℝ≥0) {q : ℝ} (hq : 0 < q)
    (U : Set P.Carrier) (c : ℝ) (hc : c < T)
    (hgradient : ∀ y ∈ U, ∀ t ∈ Ioo a T, c ≤ t → q < A.flow.scalar t y →
      ∀ v : TangentSpace ThreeModel y,
        |scalarDifferential (A.restrictIncoming le_rfl A.lt le_rfl).flow t y v| ≤
          Cgrad * A.flow.scalar t y * Real.sqrt (A.flow.scalar t y) *
            Real.sqrt ((A.flow.base.metric t).inner y v v))
    (y z : P.Carrier) {r : ℝ}
    (hyz : riemannianEDistOf (A.flow.base.metric T) y z < ENNReal.ofReal r)
    (hz : max q (A.flow.scalar T y) ≤ A.flow.scalar T z)
    (hU : ∀ w, riemannianEDistOf (A.flow.base.metric T) y w < ENNReal.ofReal r →
      riemannianBallOf (A.flow.base.metric T) w
        (2 * (2 * (localPropagationRadius Cgrad /
          Real.sqrt (2 * max q (A.flow.scalar T y))))) ⊆ U) :
    ∃ (x : P.Carrier) (Nc : ℕ) (pc : ℕ → P.Carrier),
      A.flow.scalar T x = max q (A.flow.scalar T y) ∧
      riemannianEDistOf (A.flow.base.metric T) y x < ENNReal.ofReal r ∧
      pc 0 = y ∧ pc Nc = x ∧
      (∀ k < Nc, pc (k + 1) ∈ riemannianBallOf (A.flow.base.metric T) (pc k)
        (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * max q (A.flow.scalar T y))))) ∧
      (∀ k < Nc, ∀ w ∈ riemannianBallOf (A.flow.base.metric T) (pc k)
        (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * max q (A.flow.scalar T y)))),
        A.flow.scalar T w ≤ 6 * max q (A.flow.scalar T y)) ∧
      (Nc : ℝ) *
          (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * max q (A.flow.scalar T y)))) ≤
        2 * r + 2 * (localPropagationRadius Cgrad /
          (2 * Real.sqrt (2 * max q (A.flow.scalar T y)))) := by
  set m := max q (A.flow.scalar T y) with hmdef
  have hm : 0 < m := lt_of_lt_of_le hq (le_max_left _ _)
  set r₀ := localPropagationRadius Cgrad / (2 * Real.sqrt (2 * m)) with hr₀def
  have hr₀ : 0 < r₀ := div_pos (localPropagationRadius_pos Cgrad.coe_nonneg) (by positivity)
  have hr : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hyz)
  by_cases hyq : q ≤ A.flow.scalar T y
  · refine ⟨y, 0, fun _ => y, by rw [hmdef, max_eq_right hyq], ?_, rfl, rfl,
      fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
    · rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hr
    · push_cast
      linarith
  · push Not at hyq
    have hmq : m = q := max_eq_left hyq.le
    have hcont : Continuous (A.flow.scalar T) :=
      (metricScalar_smooth (A.flow.base.metric T)).continuous
    have hK : IsCompact {w | A.flow.scalar T w ≤ q} :=
      (isClosed_le hcont continuous_const).isCompact
    obtain ⟨x, gamma, hxq, hfin, hxz, hg0, hgl, -, -, hbelow, hiso⟩ :=
      Geometry.exists_minimizing_segment_to_level_of_isCompact_sublevel
        (A.flow.base.metric T) (A.flow.scalar T) hcont hK y z hyq (by rw [← hmq]; exact hz)
        (ne_top_of_lt hyz)
    set ℓ := (riemannianEDistOf (A.flow.base.metric T) y x).toReal with hℓdef
    have hℓ : 0 ≤ ℓ := ENNReal.toReal_nonneg
    set Nc := ⌈ℓ / (r₀ / 2)⌉₊ + 1 with hNcdef
    have hNc : (0 : ℝ) < Nc := by positivity
    let pc : ℕ → P.Carrier := fun k => gamma (min (k * ℓ / Nc) ℓ)
    have hmem (k : ℕ) : min (k * ℓ / Nc) ℓ ∈ Icc 0 ℓ :=
      ⟨le_min (by positivity) hℓ, min_le_right _ _⟩
    have hxz' : ℓ < r := by
      have h := hxz.trans_lt hyz
      exact (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr h |>.trans_le
        (le_of_eq (ENNReal.toReal_ofReal hr.le))
    refine ⟨x, Nc, pc, by rw [hxq, hmq], hxz.trans_lt hyz, ?_, ?_, fun k hk => ?_,
      fun k _ w hw => ?_, ?_⟩
    · change gamma (min ((0 : ℕ) * ℓ / Nc) ℓ) = y
      rw [Nat.cast_zero, zero_mul, zero_div, min_eq_left hℓ, hg0]
    · change gamma (min ((Nc : ℕ) * ℓ / Nc) ℓ) = x
      rw [mul_div_cancel_left₀ _ hNc.ne', min_self, hgl]
    · change riemannianEDistOf _ (gamma (min (k * ℓ / Nc) ℓ))
        (gamma (min (((k + 1 : ℕ) : ℝ) * ℓ / Nc) ℓ)) < _
      rw [hiso _ (hmem k) _ (hmem (k + 1))]
      have h1 : (k : ℝ) * ℓ / Nc ≤ ℓ := by
        rw [div_le_iff₀ hNc]
        have : (k : ℝ) ≤ Nc := by exact_mod_cast hk.le
        nlinarith
      have h2 : ((k + 1 : ℕ) : ℝ) * ℓ / Nc ≤ ℓ := by
        rw [div_le_iff₀ hNc]
        have : ((k + 1 : ℕ) : ℝ) ≤ Nc := by exact_mod_cast hk
        nlinarith
      rw [min_eq_left h1, min_eq_left h2]
      have heq : (k : ℝ) * ℓ / Nc - ((k + 1 : ℕ) : ℝ) * ℓ / Nc = -(ℓ / Nc) := by
        push_cast
        ring
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (Geometry.Metric.div_lt_of_ceil_div_add_one hr₀)
    · have hpk : A.flow.scalar T (pc k) ≤ m := by
        rw [hmq]
        exact hbelow _ (hmem k)
      have hdk : riemannianEDistOf (A.flow.base.metric T) y (pc k) < ENNReal.ofReal r := by
        change riemannianEDistOf _ y (gamma (min (k * ℓ / Nc) ℓ)) < _
        rw [← hg0, hiso 0 ⟨le_rfl, hℓ⟩ _ (hmem k), zero_sub, abs_neg,
          abs_of_nonneg (hmem k).1]
        exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr ((hmem k).2.trans_lt hxz')
      exact A.scalar_le_six_mul_on_ball_of_gradient_bound_static_window Cgrad hm
        (le_max_left _ _) U c hc hgradient (pc k) (hU (pc k) hdk) hpk w hw
    · have h := Geometry.Metric.ceil_div_add_one_mul_le hℓ hr₀
      rw [← hNcdef] at h
      linarith

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end BoundedCurvatureAtDistanceSliceRebaseWindowSource

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem rebase_ball_subset {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    (g : SmoothRiemannianMetric ThreeModel M) (U : Set M) (y : M) {A R m c Rad : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hRm : R ≤ m) (hc0 : 0 < c) (hc : c ≤ 1 / 20) (hRad : A + 1 ≤ Rad)
    (hUy : ∀ w ∈ riemannianBallOf g y (Rad / Real.sqrt R), w ∈ U) :
    ∀ w, riemannianEDistOf g y w < ENNReal.ofReal (A / Real.sqrt R) →
      riemannianBallOf g w (2 * (2 * (c / Real.sqrt (2 * m)))) ⊆ U := by
  intro w hw v hv
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hs : Real.sqrt R ≤ Real.sqrt (2 * m) :=
    Real.sqrt_le_sqrt (by linarith only [hR, hRm])
  have hb : c / Real.sqrt (2 * m) ≤ c / Real.sqrt R := div_le_div_of_nonneg_left hc0.le hsR hs
  have hc' : c / Real.sqrt R ≤ (1 / 20) / Real.sqrt R := div_le_div_of_nonneg_right hc hsR.le
  refine mem_of_riemannianEDist_le_of_lt g U y w v (a := A / Real.sqrt R)
    (b := 2 * (2 * (c / Real.sqrt (2 * m)))) (div_nonneg hA.le (Real.sqrt_nonneg R))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg hc0.le (Real.sqrt_nonneg _)))) ?_ hUy hw.le hv
  have hsum : A / Real.sqrt R + (1 / 20 + 1 / 20 + 1 / 20 + 1 / 20) / Real.sqrt R ≤
      Rad / Real.sqrt R := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hRad]) hsR.le
  have h4 : (1 / 20 + 1 / 20 + 1 / 20 + 1 / 20) / Real.sqrt R = 4 * ((1 / 20) / Real.sqrt R) := by
    ring
  linarith only [hsum, h4, hb, hc']

theorem chain_ball_subset {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    (g : SmoothRiemannianMetric ThreeModel M) (U : Set M) (y : M) (pc : ℕ → M)
    {A R m c Rad : ℝ} {Nc : ℕ} (hR : 0 < R) (hRm : R ≤ m) (hc0 : 0 < c) (hc : c ≤ 1 / 20)
    (hpc0 : pc 0 = y)
    (hchain : ∀ k < Nc, pc (k + 1) ∈ riemannianBallOf g (pc k) (c / (2 * Real.sqrt (2 * m))))
    (hNc : (Nc : ℝ) * (c / (2 * Real.sqrt (2 * m))) ≤
      2 * (A / Real.sqrt R) + 2 * (c / (2 * Real.sqrt (2 * m))))
    (hRad : 2 * A + 1 ≤ Rad)
    (hUy : ∀ w ∈ riemannianBallOf g y (Rad / Real.sqrt R), w ∈ U) :
    ∀ k < Nc, ∀ w ∈ riemannianBallOf g (pc k) (c / (2 * Real.sqrt (2 * m))), w ∈ U := by
  intro k hk w hw
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hs : Real.sqrt R ≤ Real.sqrt (2 * m) :=
    Real.sqrt_le_sqrt (by linarith only [hR, hRm])
  have hm : 0 < Real.sqrt (2 * m) := hsR.trans_le hs
  have hr₀ : 0 < c / (2 * Real.sqrt (2 * m)) := div_pos hc0 (mul_pos two_pos hm)
  have hd := riemannianEDistOf_le_nat_mul g pc hr₀.le hchain k hk.le
  rw [hpc0] at hd
  have hkN : (k : ℝ) * (c / (2 * Real.sqrt (2 * m))) ≤
      (Nc : ℝ) * (c / (2 * Real.sqrt (2 * m))) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hr₀.le
  have hr₀le : c / (2 * Real.sqrt (2 * m)) ≤ (1 / 20) / Real.sqrt R := by
    have h2 : Real.sqrt R ≤ 2 * Real.sqrt (2 * m) := by
      linarith only [hsR, hs]
    calc _ ≤ c / Real.sqrt R := div_le_div_of_nonneg_left hc0.le hsR h2
      _ ≤ _ := div_le_div_of_nonneg_right hc hsR.le
  refine mem_of_riemannianEDist_le_of_lt g U y (pc k) w (a := (k : ℝ) * (c / (2 * Real.sqrt (2 * m))))
    (b := c / (2 * Real.sqrt (2 * m))) (mul_nonneg (Nat.cast_nonneg k) hr₀.le) hr₀.le ?_ hUy hd hw
  have hsum : 2 * (A / Real.sqrt R) + 3 * ((1 / 20) / Real.sqrt R) ≤ Rad / Real.sqrt R := by
    rw [show 2 * (A / Real.sqrt R) + 3 * ((1 / 20) / Real.sqrt R) =
      (2 * A + 3 / 20) / Real.sqrt R by ring]
    exact div_le_div_of_nonneg_right (by linarith only [hRad]) hsR.le
  linarith only [hkN, hNc, hr₀le, hsum]

theorem scaled_ball_subset_of_base_ball {P : OrientedThreeStage.{u}} {a s : ℝ}
    (A : P.ClosedSlab a s) {Q R Ar Rtp Rad : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hRQ : R ≤ Q)
    (x : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) (y : P.Carrier)
    (U : Set P.Carrier)
    (hxy : riemannianEDistOf (A.flow.base.metric s) y x.val < ENNReal.ofReal (Ar / Real.sqrt R))
    (hAr : 0 ≤ Ar) (hRtp : 0 ≤ Rtp) (hRad : Ar + Rtp ≤ Rad)
    (hUy : ∀ w ∈ riemannianBallOf (A.flow.base.metric s) y (Rad / Real.sqrt R), w ∈ U) :
    ∀ w ∈ riemannianBallOf (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric) x Rtp,
      w.val ∈ U := by
  intro w hw
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  rw [show Rtp = Real.sqrt Q * (Rtp / Real.sqrt Q) from (mul_div_cancel₀ _ hsQ.ne').symm,
    DifferentialGeometry.riemannianBallOf_scaleMetric] at hw
  have hw' : riemannianEDistOf (A.flow.base.metric s) x.val w.val <
      ENNReal.ofReal (Rtp / Real.sqrt Q) := by
    have h := hw
    change riemannianEDistOf (A.endpointTerminalLimitMetric P).metric x w < _ at h
    rwa [A.riemannianEDistOf_endpointTerminalLimitMetric] at h
  have hle : Rtp / Real.sqrt Q ≤ Rtp / Real.sqrt R :=
    div_le_div_of_nonneg_left hRtp hsR (Real.sqrt_le_sqrt hRQ)
  refine mem_of_riemannianEDist_le_of_lt _ U y x.val w.val (a := Ar / Real.sqrt R)
    (b := Rtp / Real.sqrt Q) (div_nonneg hAr (Real.sqrt_nonneg R))
      (div_nonneg hRtp (Real.sqrt_nonneg Q)) ?_ hUy hxy.le hw'
  have hsum : Ar / Real.sqrt R + Rtp / Real.sqrt R ≤ Rad / Real.sqrt R := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hRad hsR.le
  linarith only [hsum, hle]

theorem rebase_lam_bound {A K Q R r₀ L : ℝ} (hA : 0 < A) (hK : 1 ≤ K) (hR : 0 < R)
    (hRQ : R ≤ Q) (hQK : Q ≤ K * R) (hL : 0 < L) (hr₀ : r₀ = L / (2 * Real.sqrt (2 * Q)))
    {N : ℕ} (hN : (N : ℝ) * r₀ ≤ 2 * (A / Real.sqrt R) + 2 * r₀) :
    (N : ℝ) * r₀ ≤ (2 * A * Real.sqrt K + L) / Real.sqrt Q := by
  have hQ : 0 < Q := hR.trans_le hRQ
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have h1 : A / Real.sqrt R ≤ A * Real.sqrt K / Real.sqrt Q := by
    rw [div_le_div_iff₀ hsR hsQ]
    have : Real.sqrt Q ≤ Real.sqrt K * Real.sqrt R := by
      rw [← Real.sqrt_mul (by linarith only [hK])]
      exact Real.sqrt_le_sqrt hQK
    exact (mul_le_mul_of_nonneg_left this hA.le).trans_eq
      (mul_assoc A (Real.sqrt K) (Real.sqrt R)).symm
  have h2 : 2 * r₀ ≤ L / Real.sqrt Q := by
    rw [hr₀]
    have h2Q : Real.sqrt Q ≤ Real.sqrt (2 * Q) :=
      Real.sqrt_le_sqrt (by linarith only [hQ])
    rw [show 2 * (L / (2 * Real.sqrt (2 * Q))) = L / Real.sqrt (2 * Q) by field_simp]
    exact div_le_div_of_nonneg_left hL.le hsQ h2Q
  calc (N : ℝ) * r₀ ≤ 2 * (A / Real.sqrt R) + 2 * r₀ := hN
    _ ≤ 2 * (A * Real.sqrt K / Real.sqrt Q) + L / Real.sqrt Q := by
      linarith only [h1, h2]
    _ = (2 * A * Real.sqrt K + L) / Real.sqrt Q := by ring

theorem RetainedCoreHistory.chain_traces_of_not_capWindowPoint_of_incomingSlab_late_local
    (H : RetainedCoreHistory.{u}) (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {t : ℝ} (ht : H.time (Fin.last H.eventCount) < t) (hts : t < s)
    {p : CutoffParameters}
    {T₀ : ℝ} (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
      GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i hi b, ((records i hi).static b).hasCanonicalWindow)
    (hscale : ∀ i hi b z, ((records i hi).static b).neck.scale / 2 ≤
      metricScalarAt ((records i hi).static b).witness.metric
        (((records i hi).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2)
    {Ctime : ℝ≥0} {qcan Dcap Dstar θ : ℝ} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) (a : ℝ) (hTa : T₀ ≤ a)
    (hpinch : ∀ j : Fin H.eventCount, Perelman.PhiAlmostNonnegative
      (H.toHistory.event j).incoming.flow (Ico (H.time j.castSucc) (H.time j.succ) ∩ Ici a) phi)
    (hpinchG : Perelman.PhiAlmostNonnegative G.flow
      (Ico (H.time (Fin.last H.eventCount)) s ∩ Ici a) phi)
    (U : Set (H.stage (Fin.last H.eventCount)).Carrier) (cB : ℝ) (hcB : θ / 4 ≤ cB)
    (hq0 : 0 < qcan)
    (hslabs : ∀ j : Fin H.eventCount,
      ∀ (first : Fin (H.eventCount + 1)) (hf : first ≤ j.castSucc),
      ∀ z ∈ U, ∀ B : BackwardPointTrace H.toHistory first (Fin.last H.eventCount)
        (Fin.le_last first) z,
      ∀ v ∈ Ioo (H.time j.castSucc) (H.time j.succ), a ≤ v →
      (t - v) * max qcan ((G.closedPrefix t ht hts).flow.scalar t z) ≤ cB →
      qcan < (H.toHistory.event j).incoming.flow.scalar v
        (B.point j.castSucc hf (Fin.le_last _)) →
      |derivWithin (fun w => (H.toHistory.event j).incoming.flow.scalar w
        (B.point j.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
        Ctime * (H.toHistory.event j).incoming.flow.scalar v
          (B.point j.castSucc hf (Fin.le_last _)) ^ 2)
    (hderG : ∀ y ∈ U, ∀ v ∈ Ioo (H.time (Fin.last H.eventCount)) t, a ≤ v →
      qcan < G.flow.scalar v y →
      |derivWithin (fun w => G.flow.scalar w y) (Iic v) v| ≤ Ctime * G.flow.scalar v y ^ 2)
    (hDstar : Dcap ≤ Dstar) (hDmodel : Dstar ≤ p.modelRadius)
    (y : (H.stage (Fin.last H.eventCount)).Carrier)
    (hnot : ¬ ∃ (j : Fin H.eventCount) (hT : T₀ ≤ H.time j.succ)
      (hl : j.succ ≤ Fin.last H.eventCount)
      (A : BackwardPointTrace H.toHistory j.succ (Fin.last H.eventCount) hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j hT).static b).window x ∧ ‖x.val‖ < Dcap + 1 ∧
        t - H.time j.succ ≤ θ * (((records j hT).static b).neck.scale)⁻¹)
    {Nc : ℕ} (pc : ℕ → (H.stage (Fin.last H.eventCount)).Carrier) (δc : ℕ → ℝ) (hpc0 : pc 0 = y)
    (hδc : ∀ k < Nc, 0 < δc k)
    (hchainc : ∀ k < Nc, pc (k + 1) ∈
      riemannianBallOf ((G.closedPrefix t ht hts).flow.base.metric t) (pc k) (δc k))
    (hchainUc : ∀ k < Nc, ∀ z ∈ riemannianBallOf ((G.closedPrefix t ht hts).flow.base.metric t)
      (pc k) (δc k), z ∈ U)
    {Mc lamc : ℝ}
    (hMc : ∀ k < Nc, ∀ z ∈ riemannianBallOf ((G.closedPrefix t ht hts).flow.base.metric t)
      (pc k) (δc k), (G.closedPrefix t ht hts).flow.scalar t z ≤ Mc)
    (hlamc : ∑ k ∈ Finset.range Nc, δc k ≤ lamc) :
    ∀ (N : ℕ) (pp : ℕ → (H.stage (Fin.last H.eventCount)).Carrier) (δ : ℕ → ℝ) (M τ : ℝ),
      pp 0 = pc Nc → (∀ k ≤ N, 0 < δ k) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf ((G.closedPrefix t ht hts).flow.base.metric t)
        (pp k) (δ k), z ∈ U) →
      (∀ k < N, pp (k + 1) ∈
        riemannianBallOf ((G.closedPrefix t ht hts).flow.base.metric t) (pp k) (δ k)) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf ((G.closedPrefix t ht hts).flow.base.metric t)
        (pp k) (δ k), (G.closedPrefix t ht hts).flow.scalar t z ≤ M) →
      Mc ≤ M → qcan ≤ M → 1 ≤ M → 0 ≤ τ → τ ≤ t → a ≤ t - τ →
      (Ctime : ℝ) * M * τ ≤ 1 / 2 → 4 * M * τ ≤ θ →
      2 * StandardCap.transitionEnd + Real.sqrt (8 * M) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * τ) *
          (lamc + ∑ k ∈ Finset.range (N + 1), δ k) < Dcap →
      ∀ k ≤ N, ∀ z ∈ riemannianBallOf ((G.closedPrefix t ht hts).flow.base.metric t)
        (pp k) (δ k),
        ∃ first : Fin (H.eventCount + 1), H.time first ≤ t - τ ∧
          Nonempty (BackwardPointTrace H.toHistory first (Fin.last H.eventCount)
            (Fin.le_last first) z) := by
  intro N pp δ M τ h0 hδ hUpp hch hb hMcM hq hM1 hτ0 hτt haτ hC h4 hD
  have hguard : ∀ z, (G.closedPrefix t ht hts).flow.scalar t z ≤ M → ∀ v : ℝ, t - τ ≤ v →
      (t - v) * max qcan ((G.closedPrefix t ht hts).flow.scalar t z) ≤ cB := by
    intro z hzM v hv
    have hm0 : 0 ≤ max qcan ((G.closedPrefix t ht hts).flow.scalar t z) :=
      hq0.le.trans (le_max_left _ _)
    have hmM : max qcan ((G.closedPrefix t ht hts).flow.scalar t z) ≤ M := max_le hq hzM
    have h1' : (t - v) * max qcan ((G.closedPrefix t ht hts).flow.scalar t z) ≤
        τ * max qcan ((G.closedPrefix t ht hts).flow.scalar t z) :=
      mul_le_mul_of_nonneg_right (by linarith only [hv]) hm0
    have h2' : τ * max qcan ((G.closedPrefix t ht hts).flow.scalar t z) ≤ τ * M :=
      mul_le_mul_of_nonneg_left hmM hτ0
    have h3 : τ * M ≤ θ / 4 := by
      have h4' := h4
      rw [show 4 * M * τ = 4 * (τ * M) by ring] at h4'
      linarith only [h4']
    linarith only [h1', h2', h3, hcB]
  exact Topology.RetainedCoreHistory.chain_traces_of_not_capWindowPoint_of_incomingSlab_late H hend G hG
    ht hts records hcan hscale hacc hphi (t - τ) (hTa.trans haτ)
    (fun j v hv w => hpinch j v ⟨hv.1, haτ.trans hv.2⟩ w)
    (fun v hv w => hpinchG v ⟨hv.1, haτ.trans hv.2⟩ w)
    {z | z ∈ U ∧ (G.closedPrefix t ht hts).flow.scalar t z ≤ M}
    (fun j first hf z hz B v hv hav hR => hslabs j first hf z hz.1 B v hv (haτ.trans hav)
      (hguard z hz.2 v hav) hR)
    (fun y hy v hv hav hR => hderG y hy.1 v hv (haτ.trans hav) hR) hDstar hDmodel y hnot pc δc hpc0
    hδc hchainc (fun k hk z hz => ⟨hchainUc k hk z hz, (hMc k hk z hz).trans hMcM⟩) hMc hlamc
    N pp δ M τ h0 hδ (fun k hk z hz => ⟨hUpp k hk z hz, hb k hk z hz⟩) hch hb hMcM hq hM1 hτ0 hτt
    le_rfl hC h4 hD

theorem false_of_terminal_counterexamples_window_local {ε : ℝ}
    (hTPloc : ∀ (H : ℕ → RetainedCoreHistory.{u}) (time : ℕ → ℝ)
    (A : ∀ i, ((H i).stage (Fin.last (H i).eventCount)).ClosedSlab
      ((H i).time (Fin.last (H i).eventCount)) (time i))
    (hinit : ∀ i, (A i).flow.base.metric ((H i).time (Fin.last (H i).eventCount)) =
      (H i).initialMetric (Fin.last (H i).eventCount))
    (_ : ∀ i, (H i).horizon < time i) (Ctime Cgrad : ℝ≥0) (q : ℕ → ℝ) (_ : ∀ i, 0 < q i)
    (U : ∀ i, Set ((H i).stage (Fin.last (H i).eventCount)).Carrier)
    (a : ℕ → ℝ) (_ : ∀ i, a i < time i) (c : ℕ → ℝ) (_ : Tendsto c atTop atTop)
    (_ : ∀ i, ∀ j : Fin (H i).eventCount,
      ∀ (first : Fin ((H i).eventCount + 1)) (hf : first ≤ j.castSucc),
      ∀ z ∈ U i, ∀ B : BackwardPointTrace (H i).toHistory first (Fin.last (H i).eventCount)
        (Fin.le_last first) z,
      ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ), a i ≤ t →
      (time i - t) * max (q i) ((A i).flow.scalar (time i) z) ≤ c i →
      q i < ((H i).toHistory.event j).incoming.flow.scalar t
        (B.point j.castSucc hf (Fin.le_last _)) →
      |derivWithin (fun v => ((H i).toHistory.event j).incoming.flow.scalar v
        (B.point j.castSucc hf (Fin.le_last _))) (Iic t) t| ≤
        Ctime * ((H i).toHistory.event j).incoming.flow.scalar t
          (B.point j.castSucc hf (Fin.le_last _)) ^ 2)
    (_ : ∀ i, ∀ y ∈ U i, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (time i),
      a i ≤ t → q i < (A i).flow.scalar t y →
      |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| ≤
        Ctime * (A i).flow.scalar t y ^ 2)
    (_ : ∀ i, ∀ y ∈ U i, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (time i),
      a i ≤ t → q i < (A i).flow.scalar t y → ∀ v : TangentSpace ThreeModel y,
        |Perelman.CanonicalNeighborhood.scalarDifferential
            ((A i).restrictIncoming le_rfl (A i).lt le_rfl).flow t y v| ≤
          Cgrad * (A i).flow.scalar t y * Real.sqrt ((A i).flow.scalar t y) *
            Real.sqrt (((A i).flow.base.metric t).inner y v v))
    (x : ∀ i, ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (A i).flow.scalar (time i) (x i).val)
    (_ : ∀ i, q i ≤ (A i).flow.scalar (time i) (x i).val)
    (_ : Tendsto (fun i => (A i).flow.scalar (time i) (x i).val * (time i - a i)) atTop atTop)
    (Rad : ℝ) (_ : ∀ i, ∀ y ∈ riemannianBallOf
      (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i))
        ((A i).endpointTerminalLimitMetric ((H i).stage (Fin.last (H i).eventCount))).metric)
      (x i) Rad, y.val ∈ U i)
    (_ : Tendsto (fun i => (A i).flow.scalar (time i) (x i).val) atTop atTop)
    {Phi : ℝ → ℝ} (_ : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (_ : ∀ i j, Perelman.PhiAlmostNonnegative ((H i).toHistory.event j).incoming.flow
      (Ico ((H i).time j.castSucc) ((H i).time j.succ) ∩ Ici (a i)) Phi)
    (_ : ∀ i, Perelman.PhiAlmostNonnegative
      ((A i).restrictIncoming le_rfl (A i).lt le_rfl).flow
      (Ico ((H i).time (Fin.last (H i).eventCount)) (time i) ∩ Ici (a i)) Phi)
    {κ σ₀ : ℝ} (σ : ℕ → ℝ) (_ : 0 < κ) (_ : 0 < σ₀)
    (_ : ∀ i, σ₀ ≤ σ i * Real.sqrt ((A i).flow.scalar (time i) (x i).val))
    (_ : ∀ i (t : ℝ) (ht : (H i).horizon < t) (hts : t < time i), a i ≤ t →
      let B := (H i).extendHorizon t ht.le
        (((A i).restrictIncoming le_rfl (A i).lt le_rfl).closedPrefix t
          ((H i).time_le_horizon.trans_lt ht) hts) (hinit i)
      let tm : Icc (0 : ℝ) B.horizon := ⟨t, (H i).horizon_nonneg.trans ht.le, le_rfl⟩
      ∀ z ∈ U i, ∀ (y : (B.toHistory.stageAt tm).Carrier), HEq y z →
      ∀ (b : ℝ), 0 < b → b ≤ σ i →
        B.toHistory.isParabolicallyRmControlledBall tm y b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure ThreeModel (B.toHistory.stageAt tm).Carrier
              (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
              (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm) y b))
    {eps C1 C2 : ℝ}
    (_ : 13000 * (13000 * eps) ≤
      min (Geometry.Neck.neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64))
    (_ : ∀ i, ∀ y ∈ U i, q i < (A i).flow.scalar (time i) y →
      ∃ W : Geometry.Neck.SpatialCanonicalWitness ((A i).flow.base.metric (time i)) eps C1 C2 y,
        W.capTubeHasNeckChart eps)
    (_ : Tendsto (fun i => (A i).flow.scalar (time i) (x i).val * time i) atTop atTop)
    {Kc lam θ : ℝ} (_ : 0 ≤ lam) (_ : 0 < θ) (D : ℕ → ℝ) (_ : Tendsto D atTop atTop)
    (_ : ∀ i (N : ℕ) (p : ℕ → ((H i).stage (Fin.last (H i).eventCount)).Carrier)
      (δ : ℕ → ℝ) (M τ : ℝ), p 0 = (x i).val → (∀ k ≤ N, 0 < δ k) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf ((A i).flow.base.metric (time i)) (p k) (δ k), z ∈ U i) →
      (∀ k < N, p (k + 1) ∈ riemannianBallOf ((A i).flow.base.metric (time i)) (p k) (δ k)) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf ((A i).flow.base.metric (time i)) (p k) (δ k),
        (A i).flow.scalar (time i) z ≤ M) →
      Kc * (A i).flow.scalar (time i) (x i).val ≤ M → 1 ≤ M → 0 ≤ τ → τ ≤ time i →
      (Ctime : ℝ) * M * τ ≤ 1 / 2 → 4 * M * τ ≤ θ →
      2 * StandardCap.transitionEnd + Real.sqrt (8 * M) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) * M) * τ) *
          (lam / Real.sqrt ((A i).flow.scalar (time i) (x i).val) +
            ∑ k ∈ Finset.range (N + 1), δ k) < D i →
      ∀ k ≤ N, ∀ z ∈ riemannianBallOf ((A i).flow.base.metric (time i)) (p k) (δ k),
        ∃ first : Fin ((H i).eventCount + 1), (H i).time first ≤ time i - τ ∧
          Nonempty (BackwardPointTrace (H i).toHistory first (Fin.last (H i).eventCount)
            (Fin.le_last first) z)),
    ∀ R : ℝ, 0 < R → R + 2 ≤ Rad → ∃ B : ℝ, ∀ᶠ i in atTop,
      ∀ y : ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen,
        riemannianEDistOf (scaleMetric ((A i).flow.scalar (time i) (x i).val)
          (zero_lt_one.trans_le (hQ i))
          ((A i).endpointTerminalLimitMetric ((H i).stage (Fin.last (H i).eventCount))).metric)
          (x i) y < ENNReal.ofReal R →
        metricScalarAt
          ((A i).endpointTerminalLimitMetric ((H i).stage (Fin.last (H i).eventCount))).metric y /
            (A i).flow.scalar (time i) (x i).val ≤ B)
    (heps : 13000 * (13000 * ε) ≤
      min (Geometry.Neck.neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64))
    {κ C1 C2 : ℝ} (hκ : 0 < κ) {Ctime Cgrad : ℝ≥0} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) {A Cq θ : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    {K : ℝ} (hK : K = max Cq 1) (Dn : ℕ → ℝ) (hDn : Tendsto Dn atTop atTop)
    (Bw : ℕ → ℝ) (hBw1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ Bw n) (hBwθ : ∀ n, θ ≤ Bw n)
    (H : ℕ → RetainedCoreHistory.{u})
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon) (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n))
    (hG : ∀ n, (G n).flow.base.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    {p : ℕ → CutoffParameters} {T₀ : ℕ → ℝ}
    (records : ∀ n (i : Fin (H n).eventCount), T₀ n ≤ (H n).time i.succ →
      GeometricCutoffRecord (H n).toHistory i (p n))
    (hcan : ∀ n i hi b, ((records n i hi).static b).hasCanonicalWindow)
    (hscale : ∀ n i hi b z, ((records n i hi).static b).neck.scale / 2 ≤
      metricScalarAt ((records n i hi).static b).witness.metric
        (((records n i hi).static b).witness.cap z))
    (hacc : ∀ n, (p n).modelAccuracy ≤ 1 / 2) (hradius : ∀ n, Dn n ≤ (p n).modelRadius)
    (t : ℕ → ℝ) (ht : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n)
    (hts : ∀ n, t n < s n) (y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier)
    (q ρ : ℕ → ℝ) (hq : ∀ n, 0 < q n)
    (hqy : ∀ n, q n ≤ Cq * (G n).flow.scalar (t n) (y n))
    (hΛ : ∀ n : ℕ, (n : ℝ) + K + 1 ≤ (G n).flow.scalar (t n) (y n))
    (hΛt : ∀ n : ℕ, (n : ℝ) + K + 1 ≤ (G n).flow.scalar (t n) (y n) * t n)
    (hT0 : ∀ n, T₀ n ≤ t n - Bw n / (G n).flow.scalar (t n) (y n))
    (U : ∀ n, Set ((H n).stage (Fin.last (H n).eventCount)).Carrier) {Rad : ℝ}
    (hRad : 3 * A + 2 * A * Real.sqrt K + 4 ≤ Rad)
    (hUy : ∀ n, ∀ w ∈ riemannianBallOf ((G n).flow.base.metric (t n)) (y n)
      (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))), w ∈ U n)
    (hW : ∀ n, ∀ x ∈ U n, q n < (G n).flow.scalar (t n) x →
      ∃ W : Geometry.Neck.SpatialCanonicalWitness ((G n).flow.base.metric (t n)) ε C1 C2 x,
        W.capTubeHasNeckChart ε)
    (hslabs : ∀ n, ∀ j : Fin (H n).eventCount,
      ∀ (first : Fin ((H n).eventCount + 1)) (hf : first ≤ j.castSucc),
      ∀ z ∈ U n, ∀ B : BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
        (Fin.le_last first) z,
      ∀ v ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
      t n - Bw n / (G n).flow.scalar (t n) (y n) ≤ v →
      (t n - v) * max (q n) (((G n).closedPrefix (t n) (ht n) (hts n)).flow.scalar (t n) z) ≤
        Bw n →
      q n < ((H n).toHistory.event j).incoming.flow.scalar v
        (B.point j.castSucc hf (Fin.le_last _)) →
      |derivWithin (fun w => ((H n).toHistory.event j).incoming.flow.scalar w
        (B.point j.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
        Ctime * ((H n).toHistory.event j).incoming.flow.scalar v
          (B.point j.castSucc hf (Fin.le_last _)) ^ 2)
    (hder : ∀ n, ∀ x ∈ U n, ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
      t n - Bw n / (G n).flow.scalar (t n) (y n) ≤ v →
      q n < (G n).flow.scalar v x →
      |derivWithin (fun w => (G n).flow.scalar w x) (Iic v) v| ≤
        Ctime * (G n).flow.scalar v x ^ 2)
    (hgrad : ∀ n, ∀ x ∈ U n, ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
      t n - Bw n / (G n).flow.scalar (t n) (y n) ≤ v →
      q n < (G n).flow.scalar v x → ∀ w : TangentSpace ThreeModel x,
        |scalarDifferential (G n).flow v x w| ≤
          Cgrad * (G n).flow.scalar v x * Real.sqrt ((G n).flow.scalar v x) *
            Real.sqrt (((G n).flow.base.metric v).inner x w w))
    (hpinch : ∀ n, ∀ j : Fin (H n).eventCount, Perelman.PhiAlmostNonnegative
      ((H n).toHistory.event j).incoming.flow
      (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩
        Ici (t n - Bw n / (G n).flow.scalar (t n) (y n))) phi)
    (hpinchG : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (Fin.last (H n).eventCount)) (s n) ∩
        Ici (t n - Bw n / (G n).flow.scalar (t n) (y n))) phi)
    (hnc : ∀ n (T : ℝ) (hT : (H n).time (Fin.last (H n).eventCount) < T) (hTs : T < s n),
      T ≤ t n → t n - Bw n / (G n).flow.scalar (t n) (y n) ≤ T →
      let B := (H n).extendHorizon T ((hend n) ▸ hT.le) ((G n).closedPrefix T hT hTs) (hG n)
      let tm : Icc (0 : ℝ) B.horizon :=
        ⟨T, (H n).horizon_nonneg.trans ((hend n) ▸ hT.le), le_rfl⟩
      ∀ z ∈ U n, ∀ (yy : (B.toHistory.stageAt tm).Carrier), HEq yy z →
      ∀ (b : ℝ), 0 < b → b ≤ ρ n →
        B.toHistory.isParabolicallyRmControlledBall tm yy b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure ThreeModel (B.toHistory.stageAt tm).Carrier
              (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
              (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm) yy b))
    (hρ : ∀ n : ℕ, (n : ℝ) + K + 1 ≤ ρ n * Real.sqrt ((G n).flow.scalar (t n) (y n)))
    (hnot : ∀ n, ¬ ∃ (j : Fin (H n).eventCount) (hT : T₀ n ≤ (H n).time j.succ)
      (hl : j.succ ≤ Fin.last (H n).eventCount)
      (B : BackwardPointTrace (H n).toHistory j.succ (Fin.last (H n).eventCount) hl (y n))
      (b : ((H n).toHistory.event j).RetainedBoundaryIndex)
      (x : standardCapWindow (p n).modelRadius),
      B.point j.succ le_rfl hl = ((records n j hT).static b).window x ∧
        ‖x.val‖ < Dn n + 1 ∧
        t n - (H n).time j.succ ≤ θ * (((records n j hT).static b).neck.scale)⁻¹)
    (z : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier)
    (hz : ∀ n, z n ∈ riemannianBallOf ((G n).flow.base.metric (t n)) (y n)
      (A / Real.sqrt ((G n).flow.scalar (t n) (y n))))
    (hbad : ∀ n : ℕ, ((n : ℝ) + K + 1) * (G n).flow.scalar (t n) (y n) <
      (G n).flow.scalar (t n) (z n)) : False := by
  have hK1 : 1 ≤ K := hK ▸ le_max_right _ _
  have hn0 (n : ℕ) : (0 : ℝ) ≤ n := n.cast_nonneg
  have hRpos (n : ℕ) : 0 < (G n).flow.scalar (t n) (y n) := by
    linarith only [hΛ n, hn0 n, hK1]
  have hBwpos (n : ℕ) : 0 < Bw n := by
    linarith only [hBw1 n, hn0 n]
  have hBwlim : Tendsto Bw atTop atTop := tendsto_atTop_mono hBw1
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let a : ℕ → ℝ := fun n => t n - Bw n / (G n).flow.scalar (t n) (y n)
  have hat (n : ℕ) : a n < t n := sub_lt_self _ (div_pos (hBwpos n) (hRpos n))
  have hqK (n : ℕ) : q n ≤ K * (G n).flow.scalar (t n) (y n) :=
    (hqy n).trans (mul_le_mul_of_nonneg_right (hK ▸ le_max_left _ _) (hRpos n).le)
  let Asl : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).ClosedSlab
      ((H n).time (Fin.last (H n).eventCount)) (t n) := fun n =>
    (G n).closedPrefix (t n) (ht n) (hts n)
  have hzmax (n : ℕ) : max (q n) ((G n).flow.scalar (t n) (y n)) ≤
      (G n).flow.scalar (t n) (z n) := by
    refine max_le ?_ ?_
    · have h1 : K * (G n).flow.scalar (t n) (y n) ≤
          ((n : ℝ) + K + 1) * (G n).flow.scalar (t n) (y n) :=
        mul_le_mul_of_nonneg_right (by linarith only [hn0 n])
          (hRpos n).le
      linarith only [h1, hbad n, hqK n]
    · have h2 : (G n).flow.scalar (t n) (y n) ≤
          ((n : ℝ) + K + 1) * (G n).flow.scalar (t n) (y n) :=
        le_mul_of_one_le_left (hRpos n).le (by first | linarith only [hn0 n, hK1])
      linarith only [h2, hbad n]
  have hlpr := localPropagationRadius_pos Cgrad.coe_nonneg
  have hlpr' := localPropagationRadius_le Cgrad.coe_nonneg
  have hsR (n : ℕ) : 0 < Real.sqrt ((G n).flow.scalar (t n) (y n)) := Real.sqrt_pos.mpr (hRpos n)
  have hsRm (n : ℕ) : Real.sqrt ((G n).flow.scalar (t n) (y n)) ≤
      Real.sqrt (2 * max (q n) ((G n).flow.scalar (t n) (y n))) :=
    Real.sqrt_le_sqrt (by
      linarith only [le_max_right (q n) ((G n).flow.scalar (t n) (y n)), hRpos n])
  have hsRm' (n : ℕ) : Real.sqrt ((G n).flow.scalar (t n) (y n)) ≤
      Real.sqrt (max (q n) ((G n).flow.scalar (t n) (y n))) :=
    Real.sqrt_le_sqrt (le_max_right _ _)
  have hRadA : A + 1 ≤ Rad := by
    have : 0 ≤ 2 * A * Real.sqrt K :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA.le) (Real.sqrt_nonneg K)
    linarith only [hRad, this, hA.le]
  have hUreb (n : ℕ) := rebase_ball_subset ((G n).flow.base.metric (t n)) (U n) (y n) hA
    (hRpos n) (le_max_right (q n) ((G n).flow.scalar (t n) (y n))) hlpr hlpr' hRadA (hUy n)
  choose xc Nc pc hxc hxy hpc0 hpcN hchainc hMc hNc using fun n =>
    (Asl n).exists_rebase_chain_window Cgrad (hq n) (U n) (a n) (hat n)
      (fun y' hy' t' ht' hat' hq' v => hgrad n y' hy' t' ht' hat' hq' v)
      (y n) (z n) (hz n) (hzmax n) (hUreb n)
  have hQy (n : ℕ) : (G n).flow.scalar (t n) (y n) ≤ max (q n) ((G n).flow.scalar (t n) (y n)) :=
    le_max_right _ _
  have hQK (n : ℕ) : max (q n) ((G n).flow.scalar (t n) (y n)) ≤
      K * (G n).flow.scalar (t n) (y n) :=
    max_le (hqK n) (le_mul_of_one_le_left (hRpos n).le hK1)
  have hU (n : ℕ) (w : ((H n).stage (Fin.last (H n).eventCount)).Carrier) :
      w ∈ ((Asl n).restrictIncoming le_rfl (Asl n).lt le_rfl).terminalRegularOpen := by
    change w ∈ ((Asl n).restrictIncoming le_rfl (Asl n).lt le_rfl).terminalRegularRegion
    rw [(Asl n).terminalRegularRegion_eq_univ _]
    trivial
  let x : ∀ n, ((Asl n).restrictIncoming le_rfl (Asl n).lt le_rfl).terminalRegularOpen :=
    fun n => ⟨xc n, hU n (xc n)⟩
  have hxQ (n : ℕ) : (Asl n).flow.scalar (t n) (x n).val =
      max (q n) ((G n).flow.scalar (t n) (y n)) := hxc n
  have hQ1 (n : ℕ) : 1 ≤ (Asl n).flow.scalar (t n) (x n).val := by
    rw [hxQ n]
    linarith only [hQy n, hΛ n, hn0 n, hK1]
  have hlp := localPropagationRadius_pos Cgrad.coe_nonneg
  have hr₀ (n : ℕ) : 0 < localPropagationRadius Cgrad /
      (2 * Real.sqrt (2 * max (q n) ((G n).flow.scalar (t n) (y n)))) := by
    have : 0 < max (q n) ((G n).flow.scalar (t n) (y n)) := (hq n).trans_le (le_max_left _ _)
    exact div_pos hlp (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith only [this])))
  have hlamc (n : ℕ) : ∑ k ∈ Finset.range (Nc n), (fun _ : ℕ => localPropagationRadius Cgrad /
      (2 * Real.sqrt (2 * max (q n) ((G n).flow.scalar (t n) (y n))))) k ≤
      (2 * A * Real.sqrt K + localPropagationRadius Cgrad) /
        Real.sqrt ((Asl n).flow.scalar (t n) (x n).val) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hxQ n]
    exact rebase_lam_bound hA hK1 (hRpos n) (hQy n) (hQK n) hlp rfl (hNc n)
  have hRad2 : 2 * A + 1 ≤ Rad := by
    have : 0 ≤ 2 * A * Real.sqrt K :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA.le) (Real.sqrt_nonneg K)
    linarith only [hRad, this, hA.le]
  have hchainUc (n : ℕ) := chain_ball_subset ((G n).flow.base.metric (t n)) (U n) (y n)
    (pc n) (hRpos n) (le_max_right (q n) ((G n).flow.scalar (t n) (y n))) hlpr hlpr' (hpc0 n)
    (hchainc n) (hNc n) hRad2 (hUy n)
  have htr (n : ℕ) :=
    RetainedCoreHistory.chain_traces_of_not_capWindowPoint_of_incomingSlab_late_local
    (H n) (hend n) (G n) (hG n) (ht n) (hts n) (records n) (hcan n) (hscale n) (hacc n) hphi
    (a n) (hT0 n) (hpinch n) (hpinchG n) (U n) (Bw n)
    ((div_le_self hθ.le (by norm_num)).trans (hBwθ n)) (hq n)
    (hslabs n) (hder n) le_rfl (hradius n) (y n)
    (hnot n) (pc n)
    (fun _ => localPropagationRadius Cgrad /
      (2 * Real.sqrt (2 * max (q n) ((G n).flow.scalar (t n) (y n))))) (hpc0 n)
    (fun _ _ => hr₀ n) (hchainc n) (hchainUc n) (hMc n) (hlamc n)
  have hRad3 : A + (2 * A * Real.sqrt K + 3) ≤ Rad := by
    linarith only [hRad, hA.le]
  have hUTP (n : ℕ) := scaled_ball_subset_of_base_ball (Asl n)
    (zero_lt_one.trans_le (hQ1 n)) (hRpos n)
    (by rw [hxQ n]; exact le_max_right _ _) (x n) (y n) (U n) (hxy n) hA.le
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA.le)
      (Real.sqrt_nonneg K)) (by norm_num : (0 : ℝ) ≤ 3)) hRad3 (hUy n)
  have hlam : 0 ≤ 2 * A * Real.sqrt K + localPropagationRadius Cgrad :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA.le)
      (Real.sqrt_nonneg K)) hlp.le
  have hDn' : Tendsto Dn atTop atTop := hDn
  have hQlim : Tendsto (fun n => (Asl n).flow.scalar (t n) (x n).val) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    rw [hxQ n]
    linarith only [hQy n, hΛ n, hK1]
  have htime : Tendsto (fun n => (Asl n).flow.scalar (t n) (x n).val * t n) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have ht0 : 0 ≤ t n := ((H n).toHistory.time_nonneg _).trans (ht n).le
    rw [hxQ n]
    have := mul_le_mul_of_nonneg_right (hQy n) ht0
    linarith only [this, hΛt n, hK1]
  have hσQ (n : ℕ) : 1 ≤ ρ n * Real.sqrt ((Asl n).flow.scalar (t n) (x n).val) := by
    have h1 : 1 ≤ ρ n * Real.sqrt ((G n).flow.scalar (t n) (y n)) :=
      le_trans (by linarith only [hn0 n, hK1]) (hρ n)
    have hρpos : 0 ≤ ρ n := by
      by_contra hneg
      have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le
        (Real.sqrt_nonneg ((G n).flow.scalar (t n) (y n)))
      linarith only [h1, this]
    rw [hxQ n]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hQy n)) hρpos)
  have hQa : Tendsto (fun n => (Asl n).flow.scalar (t n) (x n).val * (t n - a n)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hsub : t n - a n = Bw n / (G n).flow.scalar (t n) (y n) := sub_sub_cancel _ _
    rw [hxQ n, hsub, mul_div_assoc', le_div_iff₀ (hRpos n)]
    calc ((n : ℝ) + 1) * (G n).flow.scalar (t n) (y n)
        ≤ Bw n * (G n).flow.scalar (t n) (y n) :=
          mul_le_mul_of_nonneg_right (hBw1 n) (hRpos n).le
      _ ≤ Bw n * max (q n) ((G n).flow.scalar (t n) (y n)) :=
          mul_le_mul_of_nonneg_left (hQy n) (hBwpos n).le
      _ = max (q n) ((G n).flow.scalar (t n) (y n)) * Bw n := mul_comm _ _
  obtain ⟨B, hB⟩ := hTPloc
    H t Asl (fun n => hG n) (fun n => (hend n) ▸ ht n) Ctime Cgrad q hq U a hat Bw hBwlim
    hslabs
    (fun n y' hy' t' ht' hat' hq' => hder n y' hy' t' ht' hat' hq')
    (fun n y' hy' t' ht' hat' hq' v => hgrad n y' hy' t' ht' hat' hq' v) x hQ1
    (fun n => by rw [hxQ n]; exact le_max_left _ _) hQa (2 * A * Real.sqrt K + 3) hUTP hQlim hphi
    (fun n => hpinch n)
    (fun n τ hτ w => hpinchG n τ ⟨⟨hτ.1.1, hτ.1.2.trans (hts n)⟩, hτ.2⟩ w) ρ hκ one_pos hσQ
    (fun n T hT hTt haT => by
      intro _ tm zz hzz yy hyy b hb hbρ hball
      exact hnc n T (by rw [hend n]; exact hT) (hTt.trans (hts n)) hTt.le haT zz hzz yy hyy b hb
        hbρ hball)
    heps (fun n => hW n) htime (Kc := 6) hlam hθ Dn hDn'
    (fun n N pp δ M τ h0 hδ hUm hch hb hKc h1 hτ0 hτt hC h4 hDD => by
      have hKc' : 6 * max (q n) ((G n).flow.scalar (t n) (y n)) ≤ M := by
        rw [hxQ n] at hKc
        exact hKc
      have hM6 : 6 * (G n).flow.scalar (t n) (y n) ≤ M :=
        le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hKc'
      have hτB : τ * (G n).flow.scalar (t n) (y n) ≤ Bw n := by
        have h6 := mul_le_mul_of_nonneg_right hM6 hτ0
        have h24 : 24 * ((G n).flow.scalar (t n) (y n) * τ) ≤ 4 * M * τ := by
          calc 24 * ((G n).flow.scalar (t n) (y n) * τ)
              = 4 * (6 * (G n).flow.scalar (t n) (y n) * τ) := by ring
            _ ≤ 4 * (M * τ) := by linarith only [h6]
            _ = 4 * M * τ := by ring
        rw [mul_comm]
        first | linarith only [h24, h4, hBwθ n, mul_nonneg (hRpos n).le hτ0]
      have haτ : a n ≤ t n - τ := by
        have : τ ≤ Bw n / (G n).flow.scalar (t n) (y n) := (le_div_iff₀ (hRpos n)).mpr hτB
        change t n - Bw n / (G n).flow.scalar (t n) (y n) ≤ t n - τ
        linarith only [this]
      exact htr n N pp δ M τ (h0.trans (hpcN n).symm) hδ hUm hch hb hKc' (by
          have := le_max_left (q n) ((G n).flow.scalar (t n) (y n))
          first | linarith only [hKc', this, h1]) h1 hτ0 hτt haτ hC h4 hDD)
    (2 * A * Real.sqrt K + 1)
    (by
      have h2AK : (0 : ℝ) ≤ 2 * A * Real.sqrt K :=
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA.le) (Real.sqrt_nonneg K)
      linarith only [h2AK])
    (by linarith only [hRad, hA.le])
  obtain ⟨n, hn, hnB⟩ := (hB.and (eventually_gt_atTop ⌈B * K⌉₊)).exists
  let z' : ((Asl n).restrictIncoming le_rfl (Asl n).lt le_rfl).terminalRegularOpen :=
    ⟨z n, hU n (z n)⟩
  have hsx : 0 < Real.sqrt ((Asl n).flow.scalar (t n) (x n).val) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (hQ1 n))
  have hsy : 0 < Real.sqrt ((G n).flow.scalar (t n) (y n)) := Real.sqrt_pos.mpr (hRpos n)
  have hratio : Real.sqrt ((Asl n).flow.scalar (t n) (x n).val) ≤
      Real.sqrt K * Real.sqrt ((G n).flow.scalar (t n) (y n)) := by
    rw [← Real.sqrt_mul (by linarith only [hK1]), hxQ n]
    exact Real.sqrt_le_sqrt (hQK n)
  have hxz : riemannianEDistOf ((G n).flow.base.metric (t n)) (xc n) (z n) <
      ENNReal.ofReal (2 * (A / Real.sqrt ((G n).flow.scalar (t n) (y n)))) := by
    calc riemannianEDistOf ((G n).flow.base.metric (t n)) (xc n) (z n)
        ≤ riemannianEDistOf ((G n).flow.base.metric (t n)) (xc n) (y n) +
          riemannianEDistOf ((G n).flow.base.metric (t n)) (y n) (z n) :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (A / Real.sqrt ((G n).flow.scalar (t n) (y n))) +
          ENNReal.ofReal (A / Real.sqrt ((G n).flow.scalar (t n) (y n))) := by
          rw [riemannianEDistOf_comm]
          exact ENNReal.add_lt_add (hxy n) (hz n)
      _ = ENNReal.ofReal (2 * (A / Real.sqrt ((G n).flow.scalar (t n) (y n)))) := by
          rw [← ENNReal.ofReal_add (div_nonneg hA.le (Real.sqrt_nonneg _))
            (div_nonneg hA.le (Real.sqrt_nonneg _))]
          congr 1
          ring
  have hdist : riemannianEDistOf (scaleMetric ((Asl n).flow.scalar (t n) (x n).val)
      (zero_lt_one.trans_le (hQ1 n))
      ((Asl n).endpointTerminalLimitMetric _).metric) (x n) z' <
        ENNReal.ofReal (2 * A * Real.sqrt K + 1) := by
    rw [(Asl n).scaled_endpoint_edist_eq]
    calc ENNReal.ofReal (Real.sqrt ((Asl n).flow.scalar (t n) (x n).val)) *
          riemannianEDistOf ((Asl n).flow.base.metric (t n)) (x n).val z'.val <
        ENNReal.ofReal (Real.sqrt ((Asl n).flow.scalar (t n) (x n).val)) *
          ENNReal.ofReal (2 * (A / Real.sqrt ((G n).flow.scalar (t n) (y n)))) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hsx).ne' ENNReal.ofReal_ne_top hxz
      _ = ENNReal.ofReal (Real.sqrt ((Asl n).flow.scalar (t n) (x n).val) *
          (2 * (A / Real.sqrt ((G n).flow.scalar (t n) (y n))))) :=
          (ENNReal.ofReal_mul hsx.le).symm
      _ ≤ ENNReal.ofReal (2 * A * Real.sqrt K) := by
          apply ENNReal.ofReal_le_ofReal
          rw [show Real.sqrt ((Asl n).flow.scalar (t n) (x n).val) *
            (2 * (A / Real.sqrt ((G n).flow.scalar (t n) (y n)))) =
            2 * A * (Real.sqrt ((Asl n).flow.scalar (t n) (x n).val) /
              Real.sqrt ((G n).flow.scalar (t n) (y n))) by ring]
          apply mul_le_mul_of_nonneg_left _
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA.le)
          rw [div_le_iff₀ hsy]
          exact hratio
      _ < ENNReal.ofReal (2 * A * Real.sqrt K + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by
            have h2AK : (0 : ℝ) ≤ 2 * A * Real.sqrt K :=
              mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA.le) (Real.sqrt_nonneg K)
            linarith only [h2AK])).mpr (lt_add_one _)
  have hle := hn z' hdist
  have hscal : metricScalarAt ((Asl n).endpointTerminalLimitMetric _).metric z' =
      (G n).flow.scalar (t n) (z n) :=
    metricScalarAt_restrictOpen ((Asl n).flow.base.metric (t n))
      ((Asl n).restrictIncoming le_rfl (Asl n).lt le_rfl).terminalRegularOpen z'
  rw [hscal, div_le_iff₀ (zero_lt_one.trans_le (hQ1 n)), hxQ n] at hle
  have hceil : B * K ≤ (n : ℝ) := (Nat.le_ceil (B * K)).trans (by exact_mod_cast hnB.le)
  have hbig := hbad n
  have hQKn := hQK n
  have hRyn := hRpos n
  have hn1 := hn0 n
  rcases le_or_gt 0 B with hB0 | hB0
  · have h1 : B * max (q n) ((G n).flow.scalar (t n) (y n)) ≤
        B * (K * (G n).flow.scalar (t n) (y n)) := mul_le_mul_of_nonneg_left hQKn hB0
    have h2 : B * K * (G n).flow.scalar (t n) (y n) ≤ n * (G n).flow.scalar (t n) (y n) :=
      mul_le_mul_of_nonneg_right hceil hRyn.le
    first
      | linarith only [h1, h2, mul_nonneg (zero_le_one.trans hK1) hRyn.le]
      | linarith [mul_nonneg (zero_le_one.trans hK1) hRyn.le]
  · have h1 : B * max (q n) ((G n).flow.scalar (t n) (y n)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hB0.le
        (by linarith only [hQy n, hRyn])
    first
      | linarith only [h1, mul_nonneg hn1 hRyn.le]
      | linarith [mul_nonneg (zero_le_one.trans hK1) hRyn.le, mul_nonneg hn1 hRyn.le]

end DifferentialGeometry.RicciFlow.Surgery.Topology
