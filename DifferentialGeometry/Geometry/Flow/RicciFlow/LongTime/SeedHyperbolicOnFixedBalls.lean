module

public import DifferentialGeometry.Geometry.Comparison.Volume.LargeTriggerSeed
public import DifferentialGeometry.Geometry.Curvature.ScalarLevel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalNeighborhoodScalarLevel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MacroWholeBallFromBufferedTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MacroWholeBallFromTracedRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitCenterMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitSectionalLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitSeedReduce

public section

section

open DifferentialGeometry.Geometry.Comparison.Volume

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.LongTime Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem exists_spatialCanonicalWitness_of_normalizedSeed_and_scalarLowerBound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hP6 : hasLateCanonicalNeighbourhoods Hp)
    (hW2 : ∀ w : ℝ, 0 < w → ∃ T Λ b τ C : ℝ, 0 < T ∧ 1 ≤ Λ ∧ 0 < b ∧ 0 < τ ∧ 0 < C ∧
      τ * b ^ 2 < 1 / 2 ∧
      ∀ s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation, T ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop s)).Carrier) (r : ℝ), 0 < r →
        r ≤ b * Real.sqrt s.time →
        (∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) p r,
          SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric
          (s.history.activeStage (sliceTop s)) s.time) p r →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ r) →
        s.history.isTracedRegion (sliceTop s) p (2 * r) (τ * r ^ 2) (C / r ^ 2)) :
    ∀ a v L : ℝ, 0 < a → 0 < v → 0 < L → ∃ C T : ℝ, 1 ≤ C ∧ 0 < T ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ p : s.stage.Carrier,
        HasNormalizedSeed s p a v →
        ∀ y ∈ riemannianBallOf s.metric p (L * Real.sqrt s.time),
          C / s.time ≤ metricScalarAt s.metric y →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 y,
            W.capTubeHasNeckChart Hp.epsilon := by
  intro a v L ha hv hL
  obtain ⟨csd, hcsd, hsd⟩ := seed_scale_down.{u}
  obtain ⟨T1, Λ, b, τ, C, hT1, hΛ, hb, hτ, hC, hτb, hW⟩ := hW2 (csd * v) (mul_pos hcsd hv)
  set b1 : ℝ := min a b with hb1
  have hb1pos : 0 < b1 := lt_min ha hb
  have hb1a : b1 ≤ a := min_le_left _ _
  have hb1b : b1 ≤ b := min_le_right _ _
  set q : ℝ := min (min 1 τ) (1 / (3 * C)) with hq
  have hqpos : 0 < q := lt_min (lt_min one_pos hτ) (by positivity)
  have hq1 : q ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hqτ : q ≤ τ := (min_le_left _ _).trans (min_le_right _ _)
  have hqC : q ≤ 1 / (3 * C) := min_le_right _ _
  have hqC' : 3 * q * C ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hqC (by positivity : (0 : ℝ) ≤ 3 * C)
    rw [one_div, inv_mul_cancel₀ (by positivity)] at this
    nlinarith only [this]
  set c3 : ℝ := Real.sqrt q with hc3
  have hc3pos : 0 < c3 := Real.sqrt_pos.mpr hqpos
  have hc3sq : c3 ^ 2 = q := Real.sq_sqrt hqpos.le
  have hc3le : c3 ≤ 1 := by
    rw [hc3]; calc Real.sqrt q ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hq1
      _ = 1 := Real.sqrt_one
  set N0 : ℝ := Hp.parameters.neckRadius 0 with hN0
  have hN0pos : 0 < N0 := Hp.parameters.neckRadius_pos 0 le_rfl
  set ε : ℝ := b1 / (Λ * N0) with hε
  have hΛ0 : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hεpos : 0 < ε := by positivity
  obtain ⟨T2, hT2, hrecent⟩ := Hp.recent_cutoff_smallness ε hεpos
  set c2 : ℝ := c3 * b1 with hc2
  have hc2pos : 0 < c2 := mul_pos hc3pos hb1pos
  set A : ℝ := max (1 / (csd * (csd * v))) (L / c2) with hA
  have hApos : 0 < A := lt_max_of_lt_left (by positivity)
  obtain ⟨K1, TA, hK1, hTA, hP⟩ := hP6 A hApos
  refine ⟨max 1 (K1 / (q * b1 ^ 2)), max (max T1 T2) (max TA 1), le_max_left _ _,
    lt_max_of_lt_right (lt_max_of_lt_right one_pos), ?_⟩
  intro s hsT p hseed y hy hRy
  have ht := s.positive
  have hT1s : T1 ≤ s.time := ((le_max_left _ _).trans (le_max_left _ _)).trans hsT
  have hT2s : T2 ≤ s.time := ((le_max_right _ _).trans (le_max_left _ _)).trans hsT
  have hTAs : TA ≤ s.time := ((le_max_left _ _).trans (le_max_right _ _)).trans hsT
  have h1s : 1 ≤ s.time := ((le_max_right _ _).trans (le_max_right _ _)).trans hsT
  have hst : 1 ≤ Real.sqrt s.time := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt h1s
  have hstpos : 0 < Real.sqrt s.time := lt_of_lt_of_le zero_lt_one hst
  have hsq : Real.sqrt s.time ^ 2 = s.time := Real.sq_sqrt ht.le
  obtain ⟨hsec0, hvol0⟩ := physSeed s p ha hseed
  set ρ : ℝ := a * Real.sqrt s.time with hρ
  set r : ℝ := b1 * Real.sqrt s.time with hr
  set r0 : ℝ := c3 * r with hr0
  have hrpos : 0 < r := by positivity
  have hr0pos : 0 < r0 := by positivity
  have hrρ : r ≤ ρ := mul_le_mul_of_nonneg_right hb1a hstpos.le
  have hr0r : r0 ≤ r := by
    calc r0 = c3 * r := rfl
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hc3le hrpos.le
      _ = r := one_mul r
  have hrb : r ≤ b * Real.sqrt s.time := mul_le_mul_of_nonneg_right hb1b hstpos.le
  have hr0sq : r0 ^ 2 = q * b1 ^ 2 * s.time := by
    rw [hr0, hr, mul_pow, mul_pow, hc3sq, hsq]; ring
  have hgen : ∀ (j : Fin (s.history.eventCount + 1))
      (hj : s.history.activeStage (sliceTop s) = j) (p : (s.history.stage j).Carrier),
      (∀ q' ∈ riemannianBallOf (s.history.stageMetric j s.time) p ρ,
        SectionalBoundedBelowAt (s.history.stageMetric j s.time) q' (-(ρ ^ 2)⁻¹)) →
      ENNReal.ofReal (v * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric j s.time) p ρ →
      ∀ y ∈ riemannianBallOf (s.history.stageMetric j s.time) p (L * Real.sqrt s.time),
        max 1 (K1 / (q * b1 ^ 2)) / s.time ≤ metricScalarAt (s.history.stageMetric j s.time) y →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (s.history.stageMetric j s.time) Hp.epsilon Hp.C1 Hp.C2 y,
          W.capTubeHasNeckChart Hp.epsilon := by
    intro j hj p hsec hvol y hy hRy
    obtain ⟨hs1, hv1⟩ := hsd _ (s.history.stageMetric j s.time) p v ρ r hv hrpos hrρ hsec hvol
    obtain ⟨hs2, hv2⟩ := hsd _ (s.history.stageMetric j s.time) p (csd * v) r r0
      (mul_pos hcsd hv) hr0pos hr0r hs1 hv1
    subst hj
    have hrec : ∀ n (i : Fin (F.tower.history n).eventCount),
        (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
        ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ r := by
      intro n i hi h
      have h1 := hrecent s.time hT2s n i hi h
      have h2 : Hp.parameters.neckRadius s.time ≤ N0 :=
        Hp.radius_antitone (Set.mem_Ici.mpr le_rfl)
          (show s.time ∈ Ici (0 : ℝ) from ht.le) ht.le
      have h3 : Λ * (Hp.records n i).nominalRadius h ≤ Λ * (ε * N0) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hεpos.le)) hΛ0.le
      have h4 : Λ * (ε * N0) = b1 := by rw [hε]; field_simp
      calc Λ * (Hp.records n i).nominalRadius h ≤ b1 := h4 ▸ h3
        _ = b1 * 1 := (mul_one b1).symm
        _ ≤ b1 * Real.sqrt s.time := mul_le_mul_of_nonneg_left hst hb1pos.le
    have htr := hW s hT1s p r hrpos hrb hs1 hv1 hrec
    have hr0sq' : r0 ^ 2 = q * r ^ 2 := by rw [hr0, mul_pow, hc3sq]
    have hKinv : C / r ^ 2 ≤ ((Real.sqrt 3 * r0) ^ 2)⁻¹ := by
      have e : (Real.sqrt 3 * r0) ^ 2 = (3 * q) * r ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hr0sq']; ring
      have hCq : C ≤ (3 * q)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        nlinarith only [hqC']
      rw [e, mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hCq (by positivity)
    have hsmall := hasSmall_of_traced htr hr0pos
      (hr0r.trans (by linarith only [hrpos]))
      (by rw [hr0sq']; exact mul_le_mul_of_nonneg_right hqτ (by positivity)) (div_nonneg hC.le (by positivity)) hKinv
    have hlt : 2 * r0 ^ 2 < s.time := by
      rw [hr0sq]
      have : q * b1 ^ 2 ≤ τ * b ^ 2 := mul_le_mul hqτ (pow_le_pow_left₀ hb1pos.le hb1b 2)
        (by positivity) hτ.le
      have h2 : q * b1 ^ 2 < 1 / 2 := lt_of_le_of_lt this hτb
      calc 2 * (q * b1 ^ 2 * s.time) = (2 * (q * b1 ^ 2)) * s.time := by ring
        _ < 1 * s.time := mul_lt_mul_of_pos_right (by linarith only [h2]) ht
        _ = s.time := one_mul _
    have hAinv : A⁻¹ ≤ csd * (csd * v) := by
      have h1 : 1 / (csd * (csd * v)) ≤ A := le_max_left _ _
      have := inv_anti₀ (by positivity : 0 < 1 / (csd * (csd * v))) h1
      rwa [one_div, inv_inv] at this
    have hvolA : ENNReal.ofReal (A⁻¹ * r0 ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric
        (s.history.activeStage (sliceTop s)) s.time) p r0 := by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hv2
      exact mul_le_mul_of_nonneg_right hAinv (by positivity)
    have hr0c2 : r0 = c2 * Real.sqrt s.time := by rw [hr0, hr, hc2]; ring
    have hLA : L * Real.sqrt s.time ≤ A * r0 := by
      have h1 : L / c2 ≤ A := le_max_right _ _
      rw [hr0c2, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hstpos.le
      rw [div_le_iff₀ hc2pos] at h1; exact h1
    have hyA := riemannianBallOf_mono _ _ hLA hy
    have hscal : K1 * (r0 ^ 2)⁻¹ ≤ metricScalarAt (s.history.stageMetric
        (s.history.activeStage (sliceTop s)) s.time) y := by
      refine le_trans ?_ hRy
      rw [hr0sq]
      have : K1 * (q * b1 ^ 2 * s.time)⁻¹ = (K1 / (q * b1 ^ 2)) / s.time := by
        field_simp
      rw [this]
      exact div_le_div_of_nonneg_right (le_max_right _ _) ht.le
    exact hP s hTAs p r0 hlt hsmall hvolA y hyA hscal
  exact hgen (Fin.last _) s.history.activeStage_at_horizon p hsec0 hvol0 y hy hRy

end DifferentialGeometry.RicciFlow.LongTime
end
end

section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem exists_seed_point {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    {a v L Cq T κ b : ℝ} (hL : 0 < L) (hCq : 1 ≤ Cq) (hb : 0 < b)
    (hbC : b ^ 2 * Hp.C2 * Cq ≤ 1)
    (hK2 : ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ p : s.stage.Carrier,
        HasNormalizedSeed s p a v →
        ∀ y ∈ riemannianBallOf s.metric p (L * Real.sqrt s.time),
          Cq / s.time ≤ metricScalarAt s.metric y →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 y,
            W.capTubeHasNeckChart Hp.epsilon)
    (hκ : ∀ (s : RegularSlice F.observation) (z : s.stage.Carrier)
        (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric Hp.epsilon Hp.C1 Hp.C2 z),
        W.capTubeHasNeckChart Hp.epsilon → W.alternative.requiresVolume →
        ∀ r : ℝ, 0 < r → r ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S s.metric z 4 (metricRm04At s.metric z) ≤ 1 →
          ENNReal.ofReal (κ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.metric z r)
    (s : RegularSlice F.observation) (hT : T ≤ s.time) (p : s.stage.Carrier)
    (hseed : HasNormalizedSeed s p a v)
    (hdef : NormalizedRicciDefect s p < 1)
    (y : s.stage.Carrier) (hy : y ∈ riemannianBallOf s.normalizedMetric p L)
    (hyC : Cq < metricScalarAt s.normalizedMetric y) :
    ∃ z : s.stage.Carrier, metricScalarAt s.normalizedMetric z = Cq ∧
      HasNormalizedSeed s z b κ := by
  have ht := s.positive
  have hsc : ∀ x, metricScalarAt s.normalizedMetric x = s.time * metricScalarAt s.metric x := by
    intro x
    change metricScalarAt (scaleMetric s.time⁻¹ _ s.metric) x = _
    rw [metricScalarAt_scaleMetric, inv_inv]
  have hpneg : metricScalarAt s.metric p < 0 := by
    have h := scalar_neg_of_defect s.normalizedMetric p hdef
    rw [hsc] at h
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg ht.le hh]
  have hCt : 0 < Cq / s.time := by positivity
  have hyR : Cq / s.time < metricScalarAt s.metric y := by
    rw [hsc] at hyC
    rw [div_lt_iff₀ ht]; linarith
  have hy' : y ∈ riemannianBallOf s.metric p (L * Real.sqrt s.time) := by
    rw [← ball_norm_eq]; exact hy
  have hLs : 0 < L * Real.sqrt s.time := mul_pos hL (Real.sqrt_pos.mpr ht)
  obtain ⟨z, hz, hzR, hzc⟩ := exists_metricScalarAt_eq_of_mem_ball_of_lt_of_le s.metric p y hLs hy'
    (lt_trans hpneg hCt) hyR.le
  obtain ⟨W, hchart⟩ := hK2 s hT p hseed z hz hzR.ge
  have hzpos : 0 < metricScalarAt s.metric z := W.Q_pos
  have hreq : W.alternative.requiresVolume := by
    cases hA : W.alternative with
    | round whole data =>
      exfalso
      have hpd : p ∈ W.domain.carrier := by
        rw [whole, ← connectedComponent_eq hzc]; exact mem_connectedComponent
      have h1 := (W.scalar_bounds p hpd).1
      have hC2 : 1 ≤ Hp.C2 := W.one_le_comparison_constant
      have : 0 < Hp.C2⁻¹ * metricScalarAt s.metric z :=
        mul_pos (inv_pos.mpr (by linarith)) hzpos
      linarith
    | neck data => exact trivial
    | cap data deep => exact trivial
    | positive whole data sec => exact trivial
  refine ⟨z, ?_, ?_⟩
  · rw [hsc, hzR]; field_simp
  · refine seed_of_witness s z W (hκ s z W hchart hreq) hb ?_
    rw [hzR, mul_div_cancel₀ _ ht.ne']
    exact hbC

theorem exists_metricScalarAt_upper_bound_of_normalizedSeed {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hP6 : hasLateCanonicalNeighbourhoods Hp)
    (hW2 : ∀ w : ℝ, 0 < w → ∃ T Λ b τ C : ℝ, 0 < T ∧ 1 ≤ Λ ∧ 0 < b ∧ 0 < τ ∧ 0 < C ∧
      τ * b ^ 2 < 1 / 2 ∧
      ∀ s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation, T ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop s)).Carrier) (r : ℝ), 0 < r →
        r ≤ b * Real.sqrt s.time →
        (∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) p r,
          SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric
          (s.history.activeStage (sliceTop s)) s.time) p r →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ r) →
        s.history.isTracedRegion (sliceTop s) p (2 * r) (τ * r ^ 2) (C / r ^ 2))
    (hcenter : ∀ (S : LatePointSequence F) (a v : ℝ), 0 < a → 0 < v →
      (∀ j, HasNormalizedSeed (S.slices j) (S.point j) a v) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, NormalizedRicciDefect (S.slices j) (S.point j) < ε) :
    ∀ a v L : ℝ, 0 < a → 0 < v → 0 < L → ∃ K : ℝ,
      ∀ S : LatePointSequence F,
        (∀ j, HasNormalizedSeed (S.slices j) (S.point j) a v) →
        ∀ᶠ j in atTop, ∀ y ∈ riemannianBallOf (S.slices j).normalizedMetric (S.point j) L,
          metricScalarAt (S.slices j).normalizedMetric y ≤ K := by
  intro a v L ha hv hL
  obtain ⟨Cq, T, hCq, hT, hK2⟩ := exists_spatialCanonicalWitness_of_normalizedSeed_and_scalarLowerBound Hp hP6 hW2 a v L ha hv hL
  obtain ⟨κ, hκpos, hκ0⟩ := exists_ball_volume_of_spatialCanonicalWitness.{u}
    Hp.epsilon Hp.C1 Hp.C2
  have hC2 : 1 ≤ Hp.C2 := by
    have := Hp.C2_ge_one; exact this
  set b : ℝ := (Real.sqrt (Hp.C2 * Cq))⁻¹ with hbdef
  have hCC : 0 < Hp.C2 * Cq := by nlinarith
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr hCC)
  have hbC : b ^ 2 * Hp.C2 * Cq ≤ 1 := by
    rw [hbdef, inv_pow, Real.sq_sqrt hCC.le, mul_assoc, inv_mul_cancel₀ hCC.ne']
  refine ⟨Cq, fun S hS => ?_⟩
  by_contra hfail
  have hT' : ∀ᶠ j in atTop, T ≤ (S.slices j).time := S.times_tendsto.eventually_ge_atTop T
  have hd : ∀ᶠ j in atTop, NormalizedRicciDefect (S.slices j) (S.point j) < 1 :=
    hcenter S a v ha hv hS 1 one_pos
  rw [Filter.not_eventually] at hfail
  have hfr : ∃ᶠ j in atTop, (T ≤ (S.slices j).time ∧
      NormalizedRicciDefect (S.slices j) (S.point j) < 1) ∧
      ∃ y ∈ riemannianBallOf (S.slices j).normalizedMetric (S.point j) L,
        Cq < metricScalarAt (S.slices j).normalizedMetric y := by
    refine (hfail.and_eventually (hT'.and hd)).mono fun j hj => ⟨hj.2, ?_⟩
    have h1 := hj.1
    push Not at h1
    exact h1
  obtain ⟨φ, hφ, hφj⟩ := Filter.extraction_of_frequently_atTop hfr
  have hz : ∀ j, ∃ z : (S.slices (φ j)).stage.Carrier,
      metricScalarAt (S.slices (φ j)).normalizedMetric z = Cq ∧
        HasNormalizedSeed (S.slices (φ j)) z b κ := by
    intro j
    obtain ⟨⟨hTj, hdj⟩, y, hy, hyC⟩ := hφj j
    exact exists_seed_point Hp hL hCq hb hbC hK2
      (fun s z W hchart hreq r hr hcurv => hκ0 W hchart hreq r hr hcurv)
      (S.slices (φ j)) hTj (S.point (φ j)) (hS (φ j)) hdj y hy hyC
  choose z hzR hzseed using hz
  let S' : LatePointSequence F :=
    { slices := fun j => S.slices (φ j)
      times_tendsto := S.times_tendsto.comp hφ.tendsto_atTop
      point := z }
  obtain ⟨j, hj⟩ := (hcenter S' b κ hb hκpos hzseed 1 one_pos).exists
  have hneg := scalar_neg_of_defect (S.slices (φ j)).normalizedMetric (z j) hj
  have hCq0 : 0 < Cq := by linarith
  rw [hzR j] at hneg
  linarith

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem seedHyperbolicOnFixedBallsSeq_of_lateCanonicalNeighbourhood_and_tracedRegions {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F) (hP6 : hasLateCanonicalNeighbourhoods Hp)
    (hW2 : ∀ w : ℝ, 0 < w → ∃ T Λ b τ C : ℝ, 0 < T ∧ 1 ≤ Λ ∧ 0 < b ∧ 0 < τ ∧ 0 < C ∧
      τ * b ^ 2 < 1 / 2 ∧
      ∀ s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation, T ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop s)).Carrier) (r : ℝ), 0 < r →
        r ≤ b * Real.sqrt s.time →
        (∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) p r,
          SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric
          (s.history.activeStage (sliceTop s)) s.time) p r →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ r) →
        s.history.isTracedRegion (sliceTop s) p (2 * r) (τ * r ^ 2) (C / r ^ 2)) :
    ∀ (S : LatePointSequence F) (a v L : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v L :=
  seedHyperbolicOnFixedBallsSeq Hp hdec hneg (hcenter Hp hW2)
    (hcurv_of_scalar_upper Hp (exists_metricScalarAt_upper_bound_of_normalizedSeed Hp hP6 hW2 (hcenter Hp hW2)))

theorem seedHyperbolicOnFixedBallsSeq_of_canonicalNeighborhood_and_backwardSeed {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F) (hP6 : hasLateCanonicalNeighbourhoods Hp)
    (hG2 : ∀ w : ℝ, 0 < w → ∃ a c c₁ Λ₀ b₀ T₀ : ℝ,
      0 < a ∧ 2 * a ^ 2 < c ∧ 0 < c₁ ∧ 1 ≤ Λ₀ ∧ 0 < b₀ ∧ 0 < T₀ ∧
      ∀ s : RegularSlice F.observation, T₀ ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop s)).Carrier) (r : ℝ), 0 < r →
        r ≤ b₀ * Real.sqrt s.time →
        (∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) p r,
          SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
            q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
          (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) p r →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, Λ₀ * (Hp.records n i).nominalRadius h ≤ r) →
        ∃ y ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) p r,
          ∀ v : Icc (0 : ℝ) s.history.horizon, s.time - c * r ^ 2 ≤ v.val →
          ∃ yv : (s.history.stageAt v).Carrier,
            (v.val = s.time → HEq yv y) ∧
            hasSmallParabolicCurvature s.history v yv (a * r) ∧
            ENNReal.ofReal (c₁ * (a * r) ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric (s.history.activeStage v) v) yv (a * r) ∧
            ∃ A : BackwardPointTrace s.history (s.history.activeStage v)
                (s.history.activeStage (sliceTop s))
                (s.history.activeStage_mono (show v ≤ sliceTop s from v.property.2)) y,
              A.point (s.history.activeStage v) le_rfl
                (s.history.activeStage_mono (show v ≤ sliceTop s from v.property.2)) = yv) :
    ∀ (S : LatePointSequence F) (a v L : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v L :=
  seedHyperbolicOnFixedBallsSeq_of_lateCanonicalNeighbourhood_and_tracedRegions Hp hdec hneg hP6 (w2_of_g2 Hp hdec hG2)

end DifferentialGeometry.RicciFlow.LongTime
