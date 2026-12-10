module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CoreSurvival
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CrossSlabProtection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TopScalarCeiling

public section
section CeilingExtensionSource

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem riemannianEDist_lt_near_left_at_extendAt_horizon (Hb : Surgery.Topology.RetainedCoreHistory.{u})
    (hend : Hb.time (Fin.last Hb.eventCount) = Hb.horizon) {sb : ℝ}
    (Gb : (Hb.stage (Fin.last Hb.eventCount)).IncomingSlab (Hb.time (Fin.last Hb.eventCount)) sb)
    (hG : Gb.flow.metric (Hb.time (Fin.last Hb.eventCount)) =
      Hb.initialMetric (Fin.last Hb.eventCount))
    {tb : ℝ} (hat : Hb.time (Fin.last Hb.eventCount) < tb) (hts : tb < sb)
    (σ : Icc (0 : ℝ) (Hb.extendAt hend Gb hG hat hts).toHistory.horizon) :
    (σ : ℝ) = (Hb.extendAt hend Gb hG hat hts).toHistory.horizon →
      ∀ (hfT : (Hb.extendAt hend Gb hG hat hts).toHistory.time
          (Fin.last (Hb.extendAt hend Gb hG hat hts).toHistory.eventCount) <
          (Hb.extendAt hend Gb hG hat hts).toHistory.horizon)
      (p q : ((Hb.extendAt hend Gb hG hat hts).toHistory.stage
        (Fin.last (Hb.extendAt hend Gb hG hat hts).toHistory.eventCount)).Carrier) (X' : ℝ≥0∞),
      riemannianEDistOf (((Hb.extendAt hend Gb hG hat hts).toHistory.finalSlab hfT).flow.metric
        σ) p q < X' →
      ∃ s₁ : ℝ, s₁ < σ ∧ ∀ s' ∈ Icc s₁ (σ : ℝ),
        riemannianEDistOf (((Hb.extendAt hend Gb hG hat hts).toHistory.finalSlab
          hfT).flow.metric s') p q < X' := by
  intro hσ _ p q X' hX
  have hσt : (σ : ℝ) = tb := hσ
  have hlo : (Hb.time (Fin.last Hb.eventCount) + tb) / 2 < (σ : ℝ) := by rw [hσt]; linarith
  obtain ⟨s₁, -, hs₁, hnear⟩ := LongTime.Local.edist_lt_near_left Gb.flow Gb.equation hlo
    (fun r hr => ⟨lt_of_lt_of_le (by linarith) hr.1, lt_of_le_of_lt (hσt ▸ hr.2) hts⟩)
    p q hX
  exact ⟨s₁, hs₁, hnear⟩

theorem exists_extendAt_ceiling :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {eps C1' C2' : ℝ}
    {Ctime' : ℝ≥0}
    {Cg Cball Qb T K ℓ D : ℝ}
    (_ : 0 ≤ C2')
    (Hb : Surgery.Topology.RetainedCoreHistory.{u})
    (hend : Hb.time (Fin.last Hb.eventCount) = Hb.horizon) {sb : ℝ}
    (Gb : (Hb.stage (Fin.last Hb.eventCount)).IncomingSlab (Hb.time (Fin.last Hb.eventCount)) sb)
    (hG : Gb.flow.metric (Hb.time (Fin.last Hb.eventCount)) = Hb.initialMetric (Fin.last
      Hb.eventCount))
    {tb : ℝ} (hat : Hb.time (Fin.last Hb.eventCount) < tb) (hts : tb < sb)
    {Tn aSeed a σ : Icc (0 : ℝ) (Hb.extendAt hend Gb hG hat hts).toHistory.horizon}
    (haT : aSeed
      ≤ Tn)
    {pT : ((Hb.extendAt hend Gb hG hat hts).toHistory.stageAt Tn).Carrier}
    {r : ℝ}
    (_ : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hb.extendAt hend Gb hG hat hts).toHistory Tn pT r)
    (_ : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace (Hb.extendAt hend Gb hG hat hts).toHistory ((Hb.extendAt hend
      Gb hG hat hts).toHistory.activeStage aSeed)
      ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage Tn)
      ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ}
    (_ : 0 ≤ a₀)
    (_ : ∀ (t : Icc (0 : ℝ) (Hb.extendAt hend Gb hG hat hts).toHistory.horizon) (x : ((Hb.extendAt
      hend Gb hG hat hts).toHistory.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Hb.extendAt hend Gb hG hat hts).toHistory.stageMetric
        ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage t) t) (a₀ + t)
        x)
    (hσT : σ ≤ Tn)
    (has : aSeed ≤ σ)
    (y : ((Hb.extendAt hend Gb hG hat hts).toHistory.stageAt σ).Carrier)
    {R : ℝ}
    (L : ℝ)
    (_ : 0
      < R)
    (_ : ∀ (v : Icc (0 : ℝ) (Hb.extendAt hend Gb hG hat hts).toHistory.horizon) (hav : aSeed ≤ v)
      (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : ((Hb.extendAt hend Gb hG hat hts).toHistory.stageAt v).Carrier,
        riemannianEDistOf ((Hb.extendAt hend Gb hG hat hts).toHistory.stageMetric ((Hb.extendAt
          hend Gb hG hat hts).toHistory.activeStage v) v)
            (seedTrace.point ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage v)
              ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage_mono hav)
              ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage_mono (hvs.trans hσT))) z ≤
          riemannianEDistOf ((Hb.extendAt hend Gb hG hat hts).toHistory.stageMetric ((Hb.extendAt
            hend Gb hG hat hts).toHistory.activeStage σ) σ)
              (seedTrace.point ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage σ)
                ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage_mono has)
                ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage_mono hσT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt ((Hb.extendAt hend Gb hG hat hts).toHistory.stageMetric
          ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage v) v) z →
        (Hb.extendAt hend Gb hG hat hts).toHistory.HasSpatialCanonicalTimeControl eps C1' C2'
          Ctime' v z)
    (_ : max (max Cball Cg) 1 ≤ Qb)
    (_ : 2 * Ctime' * Qb * T ≤ 1)
    (_ : aSeed ≤ a)
    (haσ : a ≤ σ)
    (_ : (σ : ℝ) - L ^ 2 / R ≤ a)
    (_ : (σ : ℝ) - a ≤ T / R)
    (_ : 1 ≤ R * a)
    {z : ((Hb.extendAt hend Gb hG hat hts).toHistory.stageAt σ).Carrier}
    (_ : metricScalarAt ((Hb.extendAt hend Gb hG hat hts).toHistory.stageMetric ((Hb.extendAt hend
      Gb hG hat hts).toHistory.activeStage σ) σ) z ≤ Cball * R)
    (A : Surgery.Topology.BackwardPointTrace (Hb.extendAt hend Gb hG hat hts).toHistory ((Hb.extendAt hend Gb hG
      hat hts).toHistory.activeStage a) ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage σ)
      ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage_mono haσ) z)
    (_ : 0 < ℓ)
    (_ : K * ℓ ^ 2 ≤ 1)
    (_ : ℓ ≤ r / 50)
    (_ : 1 / r ^ 2 ≤ K)
    (_ : 2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤ K)
    (_ : ℓ ≤ localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))
    (_ : 2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / Real.sqrt R)
    {q : Surgery.Topology.CutoffParameters}
    {T₀ : ℝ}
    (_ : T₀ ≤ (a : ℝ))
    (records : ∀ e : Fin (Hb.extendAt hend Gb hG hat hts).toHistory.eventCount, T₀ ≤ (Hb.extendAt
      hend Gb hG hat hts).toHistory.time e.succ →
      Surgery.Topology.GeometricCutoffRecord (Hb.extendAt hend Gb hG hat hts).toHistory e q)
    (_ : ∀ e : Fin (Hb.extendAt hend Gb hG hat hts).toHistory.eventCount, T₀ ≤ (Hb.extendAt hend
      Gb hG hat hts).toHistory.time e.succ →
      ((Hb.extendAt hend Gb hG hat hts).toHistory.event e).old = ((Hb.extendAt hend Gb hG hat
        hts).toHistory.event e).transition.trace.retainedCore)
    (_ : ∀ (e : Fin (Hb.extendAt hend Gb hG hat hts).toHistory.eventCount) (he : T₀ ≤ (Hb.extendAt
      hend Gb hG hat hts).toHistory.time e.succ) b,
      ((records e he).static b).hasCanonicalWindow)
    (_ : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius)
    (_ : q.modelAccuracy ≤ ε₀)
    (_ : 2 ≤ q.modelOrder)
    (_ : ∀ (e : Fin (Hb.extendAt hend Gb hG hat hts).toHistory.eventCount) (he : T₀ ≤ (Hb.extendAt
      hend Gb hG hat hts).toHistory.time e.succ) b, (a : ℝ) <
      (Hb.extendAt hend Gb hG hat hts).toHistory.time e.succ →
      2 * max (3 / r ^ 2) (2 * (Qb * R)) < ((records e he).static b).neck.scale)
    (_ : z ∈ riemannianBallOf ((Hb.extendAt hend Gb hG hat hts).toHistory.stageMetric
      ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage σ) σ) y (D /
      Real.sqrt R))
    (_ : riemannianEDistOf ((Hb.extendAt hend Gb hG hat hts).toHistory.stageMetric ((Hb.extendAt
      hend Gb hG hat hts).toHistory.activeStage σ) σ)
        (seedTrace.point ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage σ) ((Hb.extendAt
          hend Gb hG hat hts).toHistory.activeStage_mono has)
          ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage_mono hσT)) y ≠ ⊤)
    (_ : D / Real.sqrt R + 8 / ℓ * (T / R) < L / 2 / Real.sqrt R),
      ∀ (v : Icc (0 : ℝ) (Hb.extendAt hend Gb hG hat hts).toHistory.horizon) (hav : a ≤ v) (hvt :
        v ≤ σ),
        metricScalarAt ((Hb.extendAt hend Gb hG hat hts).toHistory.stageMetric ((Hb.extendAt hend
          Gb hG hat hts).toHistory.activeStage v) v)
          (A.point ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage v) ((Hb.extendAt hend
            Gb hG hat hts).toHistory.activeStage_mono hav)
            ((Hb.extendAt hend Gb hG hat hts).toHistory.activeStage_mono hvt)) ≤
          2 * (Qb * R) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_top_ceiling.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro eps C1' C2' Ctime' Cg Cball Qb T K ℓ D hC2 Hb hend sb Gb hG tb hat hts Tn aSeed a σ haT pT
    r hsmall hclock seedTrace a₀ ha₀ hpin hσT has y R L hR hgood hQb hstep haS haσ haL hdepth hRa z
    hz A hℓ hKℓ hℓr hKr hKC hℓρ hρL q T₀ hT₀ records hOld hcan hDm hacc hm hscale hzy hdσ hnum
  exact h hC2 (Hb.extendAt hend Gb hG hat hts) haT hsmall hclock seedTrace ha₀ hpin hσT has y L hR
    hgood hQb hstep haS haσ (riemannianEDist_lt_near_left_at_extendAt_horizon Hb hend Gb hG hat hts _) haL hdepth hRa hz A hℓ
    hKℓ hℓr hKr hKC hℓρ hρL hT₀ records hOld hcan hDm hacc hm hscale hzy hdσ hnum

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end CeilingExtensionSource


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem crossSlab_numerics_core {ρ Kc Qb r c R L D T : ℝ} (hKc : 0 < Kc) (hQb : 0 < Qb)
    (hc : 0 < c) (hcr : c ≤ r / 50) (hcK : c ≤ 1 / Real.sqrt Kc)
    (hcρ : c ≤ ρ / Real.sqrt (2 * Qb)) (hR1 : 1 ≤ R)
    (hL1 : D + 8 * T / c < L / 2) (hL2 : 2 * (ρ / Real.sqrt (2 * Qb)) ≤ L / 2) :
    0 < c / Real.sqrt R ∧ R / c ^ 2 * (c / Real.sqrt R) ^ 2 ≤ 1 ∧ c / Real.sqrt R ≤ r / 50 ∧
      1 / r ^ 2 ≤ R / c ^ 2 ∧ Kc * R ≤ R / c ^ 2 ∧
      c / Real.sqrt R ≤ ρ / Real.sqrt (2 * (Qb * R)) ∧
      2 * (ρ / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / Real.sqrt R ∧
      D / Real.sqrt R + 8 / (c / Real.sqrt R) * (T / R) < L / 2 / Real.sqrt R := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.2 hR0
  have hs1 : 1 ≤ Real.sqrt R := Real.one_le_sqrt.2 hR1
  have hs2 : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0.le
  have hsplit : Real.sqrt (2 * (Qb * R)) = Real.sqrt (2 * Qb) * Real.sqrt R := by
    rw [← mul_assoc, Real.sqrt_mul (by linarith)]
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  refine ⟨div_pos hc hs, ?_, (div_le_self hc.le hs1).trans hcr, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, hs2, div_mul_div_comm, mul_comm R (c ^ 2)]
    exact (div_self (mul_pos hc2 hR0).ne').le
  · have hcr' : c ≤ r := hcr.trans (by linarith)
    have h1 : 1 / r ^ 2 ≤ 1 / c ^ 2 :=
      one_div_le_one_div_of_le hc2 (pow_le_pow_left₀ hc.le hcr' 2)
    exact h1.trans ((div_le_div_iff_of_pos_right hc2).2 hR1)
  · have h1 : c * Real.sqrt Kc ≤ 1 := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 hKc)] at hcK
      exact hcK
    have h3 : (c * Real.sqrt Kc) ^ 2 ≤ 1 :=
      pow_le_one₀ (mul_nonneg hc.le (Real.sqrt_nonneg _)) h1
    rw [mul_pow, Real.sq_sqrt hKc.le] at h3
    rw [le_div_iff₀ hc2]
    nlinarith [mul_nonneg hR0.le (sub_nonneg.2 h3)]
  · rw [hsplit, ← div_div]
    exact (div_le_div_iff_of_pos_right hs).2 hcρ
  · rw [hsplit, ← div_div,
      show 2 * (ρ / Real.sqrt (2 * Qb) / Real.sqrt R) =
        2 * (ρ / Real.sqrt (2 * Qb)) / Real.sqrt R by ring]
    exact (div_le_div_iff_of_pos_right hs).2 hL2
  · have key : ∀ s' : ℝ, 0 < s' → ∀ R' : ℝ, s' ^ 2 = R' →
        8 / (c / s') * (T / R') = 8 * T / c / s' := by
      intro s' hs' R' h
      subst h
      rw [div_div_eq_mul_div, div_mul_div_comm, div_div,
        div_eq_div_iff (mul_pos hc (pow_pos hs' 2)).ne' (mul_pos hc hs').ne']
      ring
    rw [key (Real.sqrt R) hs R hs2, ← add_div]
    exact (div_lt_div_iff_of_pos_right hs).2 hL1

theorem crossSlab_numerics {C2' Qb r : ℝ} (hC2 : 0 ≤ C2') (hQb : 1 ≤ Qb) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ {R L D T : ℝ}, 1 ≤ R → D + 8 * T / c < L / 2 →
      2 * (localPropagationRadius C2' / Real.sqrt (2 * Qb)) ≤ L / 2 →
      ∃ ℓ K : ℝ, 0 < ℓ ∧ K * ℓ ^ 2 ≤ 1 ∧ ℓ ≤ r / 50 ∧ 1 / r ^ 2 ≤ K ∧
        2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤ K ∧
        ℓ ≤ localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)) ∧
        2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / Real.sqrt R ∧
        D / Real.sqrt R + 8 / ℓ * (T / R) < L / 2 / Real.sqrt R := by
  have hρ : 0 < localPropagationRadius C2' := localPropagationRadius_pos hC2
  have hKc : 0 < 2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) :=
    mul_pos (mul_pos two_pos (Real.sqrt_pos.2 (by norm_num)))
      (add_pos (by linarith) (lt_max_of_lt_right (mul_pos two_pos (Real.exp_pos 4))))
  have hQ2 : 0 < Real.sqrt (2 * Qb) := Real.sqrt_pos.2 (by linarith)
  have hsK := Real.sqrt_pos.2 hKc
  have hc : 0 < min (min (r / 50) (1 / Real.sqrt (2 * Real.sqrt 3 *
      (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4))))) (localPropagationRadius C2' /
        Real.sqrt (2 * Qb)) :=
    lt_min (lt_min (by linarith) (one_div_pos.2 hsK)) (div_pos hρ hQ2)
  refine ⟨_, hc, ?_⟩
  intro R L D T hR1 hL1 hL2
  exact ⟨_, _, crossSlab_numerics_core hKc (by linarith) hc
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    (min_le_right _ _) hR1 hL1 hL2⟩

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hceil_of_firstExit {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg Cball Qb r : ℝ}
    (hC2 : 0 ≤ C2') (hr : 0 < r)
    (Kh : ℕ → EventData.ObservedHistory.{u}) (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) r)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (a₀ : ℕ → ℝ) (ha₀ : ∀ n, 0 ≤ a₀ n)
    (hpin : ∀ n (t : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage t) t) (a₀ n + t) x)
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRlim : Tendsto R atTop atTop) (hL : Tendsto L atTop atTop)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
      (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Kh n).stageAt v).Carrier,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
        (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hQb : max (max Cball Cg) 1 ≤ Qb)
    (hσlast : ∀ n, (Kh n).activeStage (σ n) < Fin.last (Kh n).eventCount)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    (q : ℕ → Surgery.Topology.CutoffParameters) (T₀ : ℕ → ℝ) (hT₀ : ∀ n, T₀ n ≤ aSeed n)
    (records : ∀ n (e : Fin (Kh n).eventCount), T₀ n ≤ (Kh n).time e.succ →
      Surgery.Topology.GeometricCutoffRecord (Kh n) e (q n))
    (hOld : ∀ n (e : Fin (Kh n).eventCount), T₀ n ≤ (Kh n).time e.succ →
      ((Kh n).event e).old = ((Kh n).event e).transition.trace.retainedCore)
    (hcan : ∀ n (e : Fin (Kh n).eventCount) (he : T₀ n ≤ (Kh n).time e.succ) b,
      ((records n e he).static b).hasCanonicalWindow)
    (hDm : ∀ n, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (q n).modelRadius)
    (hacc : ∀ n : ℕ, (q n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hm : ∀ n, 2 ≤ (q n).modelOrder)
    (hscale : ∀ n (e : Fin (Kh n).eventCount) (he : T₀ n ≤ (Kh n).time e.succ) b,
      (aSeed n : ℝ) < (Kh n).time e.succ →
      2 * max (3 / r ^ 2) (2 * (Qb * R n)) < ((records n e he).static b).neck.scale)
    (hfin : ∀ n, riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
        ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
          ((Kh n).activeStage_mono (hsT n))) (y n) ≠ ⊤) :
    ∀ D T : ℝ, 0 < D → 0 < T → 2 * Ctime' * Qb * T ≤ 1 → ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
        metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) x ≤ Cball * R n) →
      ∀ uu : Icc (0 : ℝ) (Kh n).horizon, (uu : ℝ) = σ n - T / R n →
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (w : Icc (0 : ℝ) (Kh n).horizon) (_ : uu ≤ w) (hwσ : w ≤ σ n)
        (B : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage w) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hwσ) x)
        (v : Icc (0 : ℝ) (Kh n).horizon) (hwv : w ≤ v) (hvσ : v ≤ σ n),
        metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
          (B.point ((Kh n).activeStage v) ((Kh n).activeStage_mono hwv)
            ((Kh n).activeStage_mono hvσ)) ≤ 2 * (Qb * R n) := by
  obtain ⟨ε₀, hε₀, hCX⟩ := EventData.ObservedHistory.exists_crossSlab_ceiling.{u}
  have hQ1 : 1 ≤ Qb := (le_max_right _ _).trans hQb
  obtain ⟨c, hc, hnum⟩ := crossSlab_numerics (C2' := C2') hC2 hQ1 hr
  intro D T hD hT hstep
  have hacc0 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ ε₀ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hε₀)
  filter_upwards [hacc0, hwin T hT, hRlim.eventually_ge_atTop 1,
    hL.eventually_gt_atTop (2 * (D + 8 * T / c)),
    hL.eventually_ge_atTop (4 * (localPropagationRadius C2' / Real.sqrt (2 * Qb))),
    hL.eventually_ge_atTop (T + 1)] with n hεn hwn hRn hL1 hL2 hL3
  intro hball uu huu x hx w huw hwσ B v hwv hvσ
  have huw' : (uu : ℝ) ≤ w := huw
  obtain ⟨ℓ, K, hℓ, hKℓ, hℓr, hKr, hKC, hℓρ, hρL, hmarg⟩ :=
    hnum (R := R n) (L := L n) (D := D) (T := T) hRn (by linarith) (by linarith)
  have haS : (aSeed n : ℝ) ≤ w := by linarith
  have hTL : T ≤ L n ^ 2 := by nlinarith [sq_nonneg (L n - 1)]
  have haL : (σ n : ℝ) - L n ^ 2 / R n ≤ w := by
    have h := (div_le_div_iff_of_pos_right (hR n)).2 hTL
    linarith
  have hdepth : (σ n : ℝ) - w ≤ T / R n := by linarith
  have hRa' : 1 ≤ R n * w := (hRa n).trans (mul_le_mul_of_nonneg_left haS (hR n).le)
  exact hCX hC2 (Kh n) (haT n) (hsmall n) (hclock n) (seedTrace n) (ha₀ n) (hpin n) (hsT n)
    (has n) (y n) (L n) (hR n) (hgood n) hQb hstep haS hwσ (hσlast n) haL hdepth hRa'
    (hball x hx) B hℓ hKℓ hℓr hKr hKC hℓρ hρL ((hT₀ n).trans haS) (records n) (hOld n)
    (hcan n) (hDm n) ((hacc n).trans hεn) (hm n)
    (fun e he b hlt => hscale n e he b (lt_of_le_of_lt haS hlt)) hx (hfin n) hmarg v hwv hvσ

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hceil_of_firstExit_extendAt {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg Cball Qb r : ℝ}
    {s t : ℕ → ℝ} {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    (hC2 : 0 ≤ C2') (hr : 0 < r)
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (Kh : ℕ → EventData.ObservedHistory.{u})
    (hKh : Kh = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory)
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) r)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (a₀ : ℕ → ℝ) (ha₀ : ∀ n, 0 ≤ a₀ n)
    (hpin : ∀ n (t : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage t) t) (a₀ n + t) x)
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRlim : Tendsto R atTop atTop) (hL : Tendsto L atTop atTop)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
      (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Kh n).stageAt v).Carrier,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
        (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hQb : max (max Cball Cg) 1 ≤ Qb)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    (q : ℕ → Surgery.Topology.CutoffParameters) (T₀ : ℕ → ℝ) (hT₀ : ∀ n, T₀ n ≤ aSeed n)
    (records : ∀ n (e : Fin (Kh n).eventCount), T₀ n ≤ (Kh n).time e.succ →
      Surgery.Topology.GeometricCutoffRecord (Kh n) e (q n))
    (hOld : ∀ n (e : Fin (Kh n).eventCount), T₀ n ≤ (Kh n).time e.succ →
      ((Kh n).event e).old = ((Kh n).event e).transition.trace.retainedCore)
    (hcan : ∀ n (e : Fin (Kh n).eventCount) (he : T₀ n ≤ (Kh n).time e.succ) b,
      ((records n e he).static b).hasCanonicalWindow)
    (hDm : ∀ n, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (q n).modelRadius)
    (hacc : ∀ n : ℕ, (q n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hm : ∀ n, 2 ≤ (q n).modelOrder)
    (hscale : ∀ n (e : Fin (Kh n).eventCount) (he : T₀ n ≤ (Kh n).time e.succ) b,
      (aSeed n : ℝ) < (Kh n).time e.succ →
      2 * max (3 / r ^ 2) (2 * (Qb * R n)) < ((records n e he).static b).neck.scale)
    (hfin : ∀ n, riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
        ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
          ((Kh n).activeStage_mono (hsT n))) (y n) ≠ ⊤) :
    ∀ D T : ℝ, 0 < D → 0 < T → 2 * Ctime' * Qb * T ≤ 1 → ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
        metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) x ≤ Cball * R n) →
      ∀ uu : Icc (0 : ℝ) (Kh n).horizon, (uu : ℝ) = σ n - T / R n →
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (w : Icc (0 : ℝ) (Kh n).horizon) (_ : uu ≤ w) (hwσ : w ≤ σ n)
        (B : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage w) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hwσ) x)
        (v : Icc (0 : ℝ) (Kh n).horizon) (hwv : w ≤ v) (hvσ : v ≤ σ n),
        metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
          (B.point ((Kh n).activeStage v) ((Kh n).activeStage_mono hwv)
            ((Kh n).activeStage_mono hvσ)) ≤ 2 * (Qb * R n) := by
  subst hKh
  obtain ⟨ε₀, hε₀, hCX⟩ := EventData.ObservedHistory.exists_extendAt_ceiling.{u}
  have hQ1 : 1 ≤ Qb := (le_max_right _ _).trans hQb
  obtain ⟨c, hc, hnum⟩ := crossSlab_numerics (C2' := C2') hC2 hQ1 hr
  intro D T hD hT hstep
  have hacc0 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ ε₀ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hε₀)
  filter_upwards [hacc0, hwin T hT, hRlim.eventually_ge_atTop 1,
    hL.eventually_gt_atTop (2 * (D + 8 * T / c)),
    hL.eventually_ge_atTop (4 * (localPropagationRadius C2' / Real.sqrt (2 * Qb))),
    hL.eventually_ge_atTop (T + 1)] with n hεn hwn hRn hL1 hL2 hL3
  intro hball uu huu x hx w huw hwσ B v hwv hvσ
  have huw' : (uu : ℝ) ≤ w := huw
  obtain ⟨ℓ, K, hℓ, hKℓ, hℓr, hKr, hKC, hℓρ, hρL, hmarg⟩ :=
    hnum (R := R n) (L := L n) (D := D) (T := T) hRn (by linarith) (by linarith)
  have haS : (aSeed n : ℝ) ≤ w := by linarith
  have hTL : T ≤ L n ^ 2 := by nlinarith [sq_nonneg (L n - 1)]
  have haL : (σ n : ℝ) - L n ^ 2 / R n ≤ w := by
    have h := (div_le_div_iff_of_pos_right (hR n)).2 hTL
    linarith
  have hdepth : (σ n : ℝ) - w ≤ T / R n := by linarith
  have hRa' : 1 ≤ R n * w := (hRa n).trans (mul_le_mul_of_nonneg_left haS (hR n).le)
  exact hCX hC2 (H n) (hend n) (G n) (hGi n) (hat n) (hts n) (haT n) (hsmall n) (hclock n)
    (seedTrace n) (ha₀ n) (hpin n) (hsT n) (has n) (y n) (L n) (hR n) (hgood n) hQb hstep haS hwσ
    haL hdepth hRa'
    (hball x hx) B hℓ hKℓ hℓr hKr hKC hℓρ hρL ((hT₀ n).trans haS) (records n) (hOld n)
    (hcan n) (hDm n) ((hacc n).trans hεn) (hm n)
    (fun e he b hlt => hscale n e he b (lt_of_le_of_lt haS hlt)) hx (hfin n) hmarg v hwv hvσ

end ObservedHistory

namespace RetainedCoreHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.exists_isTracedRegion_of_firstExit_ceiling
    {Ctime Ctime' : ℝ≥0} {phi : ℝ → ℝ} {eps C1' C2' Cg Cball r : ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {D θcap qcan s t T₀ : ℕ → ℝ} {p pF : ℕ → Surgery.Topology.CutoffParameters} {δb : ℕ → ℝ}
    {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {records : ∀ n (i : Fin (H n).eventCount), T₀ n ≤ (H n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (H n).toHistory i (p n)}
    (recordsF : ∀ n i, Surgery.Topology.GeometricCutoffRecord (H n).toHistory i (pF n))
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    {a₀ : ℕ → ℝ} (hHI : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((H n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((H n).initialMetric 0) x)
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hcan : ∀ n i hi b, ((records n i hi).static b).hasCanonicalWindow)
    (hδF : ∀ n (i : Fin (H n).eventCount), T₀ n ≤ (H n).time i.succ →
      (pF n).delta ((H n).time i.succ) ≤ δb n)
    (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n)
    (hpar : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
      D n ≤ (p n).modelRadius ∧ n + 2 ≤ (p n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1))
    (hscale : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * qcan n ≤ ((records n i hi).static b).neck.scale)
    (hbirthA : ∀ᶠ n in atTop, ∀ i hi b, 1 ≤ a₀ n * ((records n i hi).static b).neck.scale)
    (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n)
    (hpinch : ∀ n, (∀ j : Fin (H n).eventCount, Perelman.PhiAlmostNonnegative
        ((H n).toHistory.event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩ Ici (T₀ n)) phi) ∧
      Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((H n).time (Fin.last (H n).eventCount)) (s n) ∩ Ici (T₀ n)) phi)
    (hslab : ∀ n, (H n).EventSlabsDerivative Ctime (qcan n) (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (hderG : ∀ n, (G n).DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t n))
    (hnot : ∀ n, ¬ ∃ (j : Fin (H n).eventCount) (hj : T₀ n ≤ (H n).time j.succ)
      (hl : j.succ ≤ Fin.last (H n).eventCount)
      (A : Surgery.Topology.BackwardPointTrace (H n).toHistory j.succ (Fin.last (H n).eventCount) hl (y n))
      (b : ((H n).toHistory.event j).RetainedBoundaryIndex)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
      A.point j.succ le_rfl hl = ((records n j hj).static b).window x ∧ ‖x.val‖ < D n + 1 ∧
        t n - (H n).time j.succ ≤ θcap n * (((records n j hj).static b).neck.scale)⁻¹)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ t n - B / (G n).flow.scalar (t n) (y n))
    (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (y n) * t n) atTop atTop)
    (Hs : ℕ → EventData.ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ)
    (hHs : Hs = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory)
    (hts' : HEq ts (fun n => (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)))
    (hys : ∀ n, HEq (ys n) (y n)) (hRn : ∀ n, R n = (G n).flow.scalar (t n) (y n))
    (hC2 : 0 ≤ C2') (hr : 0 < r)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, ts n ≤ Tn n) (has : ∀ n, aSeed n ≤ ts n)
    (pT : ∀ n, ((Hs n).stageAt (Tn n)).Carrier)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hs n) (Tn n) (pT n) r)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage (aSeed n))
      ((Hs n).activeStage (Tn n)) ((Hs n).activeStage_mono (haT n)) (pT n))
    (a₀X : ℕ → ℝ) (ha₀X : ∀ n, 0 ≤ a₀X n)
    (hpinX : ∀ n (τ : Icc (0 : ℝ) (Hs n).horizon) (x : ((Hs n).stageAt τ).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Hs n).stageMetric ((Hs n).activeStage τ) τ) (a₀X n + τ) x)
    (L : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop)
    (hL : Tendsto L atTop atTop)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ ts n),
      (ts n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Hs n).stageAt v).Carrier,
        riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
            ((seedTrace n).point ((Hs n).activeStage v) ((Hs n).activeStage_mono hav)
              ((Hs n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
              ((seedTrace n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (has n))
                ((Hs n).activeStage_mono (hsT n))) (ys n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v) z →
        (Hs n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ ts n - T / R n)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    (qX : ℕ → Surgery.Topology.CutoffParameters) (T₀X : ℕ → ℝ) (hT₀X : ∀ n, T₀X n ≤ aSeed n)
    (recordsX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
      Surgery.Topology.GeometricCutoffRecord (Hs n) e (qX n))
    (hOldX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
      ((Hs n).event e).old = ((Hs n).event e).transition.trace.retainedCore)
    (hcanX : ∀ n (e : Fin (Hs n).eventCount) (he : T₀X n ≤ (Hs n).time e.succ) b,
      ((recordsX n e he).static b).hasCanonicalWindow)
    (hDmX : ∀ n, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (qX n).modelRadius)
    (haccX : ∀ n : ℕ, (qX n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hmX : ∀ n, 2 ≤ (qX n).modelOrder)
    (hscaleX : ∀ n (e : Fin (Hs n).eventCount) (he : T₀X n ≤ (Hs n).time e.succ) b,
      (aSeed n : ℝ) < (Hs n).time e.succ →
      2 * max (3 / r ^ 2) (2 * (max (max Cball Cg) 1 * R n)) <
        ((recordsX n e he).static b).neck.scale)
    (hfinX : ∀ n, riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
        ((seedTrace n).point ((Hs n).activeStage (ts n)) ((Hs n).activeStage_mono (has n))
          ((Hs n).activeStage_mono (hsT n))) (ys n) ≠ ⊤) :
    ∀ A T : ℝ, 0 < A → 0 < T → 2 * (Ctime' : ℝ) * max (max Cball Cg) 1 * T ≤ 1 →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      (∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
          (A / Real.sqrt (R n)),
        metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Cball * R n) →
      (Hs n).isTracedRegion (ts n) (ys n) (A / Real.sqrt (R n)) (T / R n) (K * R n) :=
  Surgery.Topology.RetainedCoreHistory.hsurvive_no hphi recordsF hHI hend hGi hcan hδF hqcan hpar hscale hbirthA hθcap hpinch
    hslab hat hts hderG hnot hT₀ hRt Hs ts ys R hHs hts' hys hRn hRlim (le_max_right _ _)
    (EventData.ObservedHistory.hceil_of_firstExit_extendAt hC2 hr hend hGi hat hts Hs hHs Tn aSeed ts
      haT hsT has pT hsmall hclock seedTrace a₀X ha₀X hpinX ys R L hR hRlim hL hgood le_rfl hwin
      hRa qX T₀X hT₀X recordsX hOldX hcanX hDmX haccX hmX hscaleX hfinX)

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.LongTime
