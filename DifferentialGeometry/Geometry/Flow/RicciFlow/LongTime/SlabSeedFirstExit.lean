module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LastStageFirstExitDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.SmoothDistortion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceDichotomyLateWindow
public import DifferentialGeometry.Analysis.Order.FirstExitWindow

@[expose] public section
section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem RetainedCoreHistory.edist_le_add_of_ricci (K : RetainedCoreHistory.{u})
    (h : K.time (Fin.last K.eventCount) < K.horizon) {s t ℓ : ℝ} (hℓ : 0 < ℓ) (hst : s ≤ t)
    (hs : K.time (Fin.last K.eventCount) < s) (ht : t < K.horizon)
    (p q : (K.stage (Fin.last K.eventCount)).Carrier)
    (hRic : ∀ r ∈ Ioo s t, ∀ z : (K.stage (Fin.last K.eventCount)).Carrier,
      ∀ ξ : TangentSpace ThreeModel z,
      (riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric r)
          p z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric r)
          q z < ENNReal.ofReal ℓ) →
      ricciTensor (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric r) z ξ ξ ≤
        (3 / ℓ ^ 2) *
          (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric r).inner z ξ ξ) :
    riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s) p q ≤
      riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric t)
          p q +
        ENNReal.ofReal ((8 / ℓ) * (t - s)) :=
  ObservedHistory.edist_le_add_of_local_ricci_upper_bound
    ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow
    ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).equation hst hℓ
    (fun _ hr => ⟨hs.le.trans hr.1, lt_of_le_of_lt hr.2 ht⟩)
    (fun _ hr => ⟨hs.trans hr.1, hr.2.trans ht⟩) p q hRic

theorem RetainedCoreHistory.edist_le_add_of_ricci_stage (K : RetainedCoreHistory.{u})
    (h : K.time (Fin.last K.eventCount) < K.horizon) {s t ℓ : ℝ} (hℓ : 0 < ℓ) (hst : s ≤ t)
    (hs : K.time (Fin.last K.eventCount) < s) (ht : t < K.horizon)
    (p q : (K.stage (Fin.last K.eventCount)).Carrier)
    (hRic : ∀ r ∈ Ioo s t, ∀ z : (K.stage (Fin.last K.eventCount)).Carrier,
      ∀ ξ : TangentSpace ThreeModel z,
      (riemannianEDistOf (K.toHistory.stageMetric (Fin.last K.eventCount) r) p z <
          ENNReal.ofReal ℓ ∨
        riemannianEDistOf (K.toHistory.stageMetric (Fin.last K.eventCount) r) q z <
          ENNReal.ofReal ℓ) →
      ricciTensor (K.toHistory.stageMetric (Fin.last K.eventCount) r) z ξ ξ ≤
        (3 / ℓ ^ 2) * (K.toHistory.stageMetric (Fin.last K.eventCount) r).inner z ξ ξ) :
    riemannianEDistOf (K.toHistory.stageMetric (Fin.last K.eventCount) s) p q ≤
      riemannianEDistOf (K.toHistory.stageMetric (Fin.last K.eventCount) t) p q +
        ENNReal.ofReal ((8 / ℓ) * (t - s)) := by
  simp only [K.stageMetric_last_restrict h] at hRic ⊢
  exact K.edist_le_add_of_ricci h hℓ hst hs ht p q hRic

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section StoppedFirstExitFinal

theorem RetainedCoreHistory.firstExit_distance_stopped (K : RetainedCoreHistory.{u})
    (h : K.time (Fin.last K.eventCount) < K.horizon) {a t ℓ : ℝ} (hℓ : 0 < ℓ) (hat : a ≤ t)
    (ha : K.time (Fin.last K.eventCount) < a) (ht : t < K.horizon)
    (p q : (K.stage (Fin.last K.eventCount)).Carrier) {X : ℝ≥0∞}
    (hmargin : riemannianEDistOf
        (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric t) p q +
      ENNReal.ofReal ((8 / ℓ) * (t - a)) < X)
    (hRic : ∀ s ∈ Ioo a t,
      (∀ s' ∈ Icc s t, riemannianEDistOf
          (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s') p q < X) →
      ∀ z : (K.stage (Fin.last K.eventCount)).Carrier, ∀ ξ : TangentSpace ThreeModel z,
      (riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s)
          p z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s)
          q z < ENNReal.ofReal ℓ) →
      ricciTensor (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s) z ξ ξ ≤
        (3 / ℓ ^ 2) *
          (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s).inner z ξ ξ) :
    ∀ s ∈ Icc a t, riemannianEDistOf
        (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s) p q ≤
      riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric t)
          p q +
        ENNReal.ofReal ((8 / ℓ) * (t - s)) :=
  DifferentialGeometry.Analysis.Order.first_exit_window
    (f := fun s => riemannianEDistOf
      (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s) p q)
    hat (div_pos (by norm_num) hℓ).le hmargin
    (fun s hs hG => K.edist_le_add_of_ricci h hℓ hs.2 (ha.trans_le hs.1) ht p q
      (fun r hr z ξ hz => hRic r ⟨hs.1.trans_lt hr.1, hr.2⟩
        (fun s' hs' => hG s' ⟨hr.1.trans_le hs'.1, hs'.2⟩) z ξ hz))
    (fun s hs hG => by
      obtain ⟨s₁, has₁, hs₁, hnear⟩ := edist_lt_near_left
        ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow
        ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).equation hs.1
        (fun r hr => ⟨ha.trans_le hr.1, lt_of_le_of_lt (hr.2.trans hs.2) ht⟩) p q
        (hG s ⟨le_rfl, hs.2⟩)
      exact ⟨s₁, ⟨has₁, hs₁⟩, hnear⟩)

theorem RetainedCoreHistory.ricci_seed_or_scal_restrict (K : RetainedCoreHistory.{u})
    (h : K.time (Fin.last K.eventCount) < K.horizon)
    {Tn aSeed : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn)
    {pT : (K.toHistory.stageAt Tn).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt t).Carrier),
      InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage t) t) (a₀ + t) x)
    (h1 : K.toHistory.activeStage aSeed ≤ Fin.last K.eventCount)
    (h2 : Fin.last K.eventCount ≤ K.toHistory.activeStage Tn)
    (x : (K.stage (Fin.last K.eventCount)).Carrier)
    {Q Kc C ℓ s : ℝ} (hQ : 0 < Q) (hℓ : 0 < ℓ) (hKℓ : Kc * ℓ ^ 2 ≤ 1) (hℓr : ℓ ≤ r / 50)
    (hKr : 1 / r ^ 2 ≤ Kc) (hC : 0 ≤ C)
    (hKC : 2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)) * Q ≤ Kc)
    (hs1 : K.time (Fin.last K.eventCount) < s) (has : (aSeed : ℝ) ≤ s)
    (hsT : s ≤ Tn) (hQs : 1 ≤ Q * s)
    (hscal : ∀ z : (K.stage (Fin.last K.eventCount)).Carrier,
      riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s)
          x z < ENNReal.ofReal ℓ →
      ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar s z ≤ C * Q) :
    ∀ z : (K.stage (Fin.last K.eventCount)).Carrier, ∀ ξ : TangentSpace ThreeModel z,
      (riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s)
          (seedTrace.point (Fin.last K.eventCount) h1 h2) z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s)
          x z < ENNReal.ofReal ℓ) →
      ricciTensor (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s) z ξ ξ ≤
        (3 / ℓ ^ 2) *
          (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s).inner z ξ ξ := by
  intro z ξ hz
  have hscal' : ∀ z' : (K.toHistory.stage (Fin.last K.toHistory.eventCount)).Carrier,
      riemannianEDistOf (K.toHistory.stageMetric (Fin.last K.toHistory.eventCount) s) x z' <
        ENNReal.ofReal ℓ →
      metricScalarAt (K.toHistory.stageMetric (Fin.last K.toHistory.eventCount) s) z' ≤
        C * Q := by
    intro z' hz'
    rw [K.stageMetric_last_restrict h] at hz' ⊢
    exact hscal z' hz'
  have hz' : riemannianEDistOf (K.toHistory.stageMetric (Fin.last K.toHistory.eventCount) s)
        (seedTrace.point (Fin.last K.toHistory.eventCount) h1 h2) z < ENNReal.ofReal ℓ ∨
      riemannianEDistOf (K.toHistory.stageMetric (Fin.last K.toHistory.eventCount) s) x z <
        ENNReal.ofReal ℓ := by
    rw [K.stageMetric_last_restrict h]
    exact hz
  have hres := K.toHistory.ricciTensor_le_of_seed_trace_or_scalar_bound haT hsmall hclock seedTrace ha₀ hpin
    h1 h2 x hQ hℓ hKℓ hℓr hKr hC hKC hs1 has hsT hQs hscal' z ξ hz'
  rw [K.stageMetric_last_restrict h] at hres
  exact hres

theorem RetainedCoreHistory.seed_closure_firstExit_stopped
    (K : RetainedCoreHistory.{u}) (h : K.time (Fin.last K.eventCount) < K.horizon)
    {Tn aSeed : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn)
    {pT : (K.toHistory.stageAt Tn).Carrier} {r : ℝ}
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt t).Carrier),
      InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage t) t) (a₀ + t) x)
    (h1 : K.toHistory.activeStage aSeed ≤ Fin.last K.eventCount)
    (h2 : Fin.last K.eventCount ≤ K.toHistory.activeStage Tn)
    (w x : (K.stage (Fin.last K.eventCount)).Carrier)
    {dσ : ℝ≥0∞} {A R Q L C Rad B τ v : ℝ} (hdσ : dσ = ENNReal.ofReal A) (hA : 0 ≤ A)
    (hR : 0 < R) (hRQ : R ≤ Q) (hC1 : 1 ≤ C)
    (hRr : 2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) ≤ R * r ^ 2)
    (hL : 2 * max Rad 0 +
      16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * max B 0 ≤ L)
    (hwv : riemannianEDistOf
      (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v)
      (seedTrace.point (Fin.last K.eventCount) h1 h2) w ≤
        dσ + ENNReal.ofReal (L / 2 / Real.sqrt R))
    (hxw : x ∈ riemannianBallOf
      (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v) w
      (Rad / Real.sqrt Q))
    (hτB : v - B / Q ≤ τ) (hτv : τ ≤ v) (hτ1 : K.time (Fin.last K.eventCount) < τ)
    (hv2 : v < K.horizon) (haτ : (aSeed : ℝ) ≤ τ) (hvT : v ≤ Tn) (hQτ : 1 ≤ Q * τ)
    (hscal : ∀ s : ℝ, v - B / Q ≤ s → s ≤ v → K.time (Fin.last K.eventCount) < s →
      (∀ s' ∈ Icc s v, riemannianEDistOf
          (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s')
          (seedTrace.point (Fin.last K.eventCount) h1 h2) x <
            dσ + ENNReal.ofReal (L / Real.sqrt R)) →
      ∀ z : (K.stage (Fin.last K.eventCount)).Carrier,
        riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s)
            x z < ENNReal.ofReal (1 / Real.sqrt (C * Q)) →
        ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.scalar s z ≤ C * Q) :
    riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric τ)
        (seedTrace.point (Fin.last K.eventCount) h1 h2) x ≤
      dσ + ENNReal.ofReal (L / Real.sqrt R) := by
  set Kc := max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))) with hKdef
  have hK1 : 1 ≤ Kc := le_max_left _ _
  have hQ : 0 < Q := hR.trans_le hRQ
  have hC : 0 ≤ C := by linarith
  have h3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hCK : C ≤ Kc := by
    refine le_trans ?_ (le_max_right _ _)
    have hm : C ≤ max C (2 * Real.exp 4) := le_max_left _ _
    nlinarith
  have hr : 0 < r := hsmall.1
  have hQr : 2500 * Kc ≤ Q * r ^ 2 := hRr.trans (mul_le_mul_of_nonneg_right hRQ (sq_nonneg r))
  obtain ⟨hℓr, hKr, hKℓ, -⟩ := seq_scale_bounds hK1 hQ hr hQr
  have hsK : 0 < Real.sqrt Kc := Real.sqrt_pos.2 (by linarith)
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hℓ : 0 < 1 / Real.sqrt Kc / Real.sqrt Q := by positivity
  have hℓCQ : 1 / Real.sqrt Kc / Real.sqrt Q ≤ 1 / Real.sqrt (C * Q) := by
    have hCQ : Real.sqrt (C * Q) ≤ Real.sqrt Kc * Real.sqrt Q := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hCK hQ.le)
    rw [div_div]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) hCQ
  have hKC : 2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)) * Q ≤ Kc * Q :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le
  have hRad0 : 0 ≤ max Rad 0 := le_max_right _ _
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hL0 : 0 ≤ L := by
    have : 0 ≤ 16 * Real.sqrt Kc * max B 0 := by positivity
    linarith
  have hdrift := drift_le (by linarith : (0 : ℝ) < Kc) hR hRQ hτB
  have hdr0 : 0 ≤ 8 / (1 / Real.sqrt Kc / Real.sqrt Q) * (v - τ) :=
    mul_nonneg (by positivity) (by linarith)
  have hrad' : Rad / Real.sqrt Q ≤ max Rad 0 / Real.sqrt R :=
    (div_le_div_of_nonneg_right (le_max_left _ _) hsQ.le).trans
      (div_le_div_of_nonneg_left hRad0 hsR (Real.sqrt_le_sqrt hRQ))
  have hwx : riemannianEDistOf
      (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v) w x <
      ENNReal.ofReal (max Rad 0 / Real.sqrt R) :=
    lt_of_lt_of_le hxw (ENNReal.ofReal_le_ofReal hrad')
  have hwv' : riemannianEDistOf
      (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v)
      (seedTrace.point (Fin.last K.eventCount) h1 h2) w ≤
        ENNReal.ofReal (A + L / 2 / Real.sqrt R) := by
    rw [ENNReal.ofReal_add hA (by positivity), ← hdσ]
    exact hwv
  have hd2 : riemannianEDistOf
        (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v)
        (seedTrace.point (Fin.last K.eventCount) h1 h2) w +
      riemannianEDistOf
        (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v) w x <
      ENNReal.ofReal (A + L / 2 / Real.sqrt R) + ENNReal.ofReal (max Rad 0 / Real.sqrt R) :=
    ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwv') hwv' hwx
  have hd3 : ENNReal.ofReal (A + L / 2 / Real.sqrt R) +
        ENNReal.ofReal (max Rad 0 / Real.sqrt R) +
        ENNReal.ofReal (8 / (1 / Real.sqrt Kc / Real.sqrt Q) * (v - τ)) ≤
      dσ + ENNReal.ofReal (L / Real.sqrt R) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) hdr0, hdσ, ← ENNReal.ofReal_add hA (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsum : L / 2 / Real.sqrt R + max Rad 0 / Real.sqrt R +
        8 * Real.sqrt Kc * max B 0 / Real.sqrt R =
        (L / 2 + max Rad 0 + 8 * Real.sqrt Kc * max B 0) / Real.sqrt R := by ring
    have hle : (L / 2 + max Rad 0 + 8 * Real.sqrt Kc * max B 0) / Real.sqrt R ≤
        L / Real.sqrt R := div_le_div_of_nonneg_right (by linarith) hsR.le
    linarith
  have hmargin : riemannianEDistOf
        (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v)
        (seedTrace.point (Fin.last K.eventCount) h1 h2) x +
      ENNReal.ofReal (8 / (1 / Real.sqrt Kc / Real.sqrt Q) * (v - τ)) <
      dσ + ENNReal.ofReal (L / Real.sqrt R) :=
    calc riemannianEDistOf
          (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v)
          (seedTrace.point (Fin.last K.eventCount) h1 h2) x +
          ENNReal.ofReal (8 / (1 / Real.sqrt Kc / Real.sqrt Q) * (v - τ)) ≤
        (riemannianEDistOf
            (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v)
            (seedTrace.point (Fin.last K.eventCount) h1 h2) w +
          riemannianEDistOf
            (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric v) w x) +
          ENNReal.ofReal (8 / (1 / Real.sqrt Kc / Real.sqrt Q) * (v - τ)) :=
          add_le_add (riemannianEDistOf_triangle _ _ _ _) le_rfl
      _ < ENNReal.ofReal (A + L / 2 / Real.sqrt R) +
            ENNReal.ofReal (max Rad 0 / Real.sqrt R) +
          ENNReal.ofReal (8 / (1 / Real.sqrt Kc / Real.sqrt Q) * (v - τ)) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hd2
      _ ≤ dσ + ENNReal.ofReal (L / Real.sqrt R) := hd3
  have hfe := K.firstExit_distance_stopped h hℓ hτv hτ1 hv2
    (seedTrace.point (Fin.last K.eventCount) h1 h2) x hmargin
    (fun s hs hG => K.ricci_seed_or_scal_restrict h haT hsmall hclock seedTrace ha₀
      hpin h1 h2 x hQ hℓ hKℓ hℓr hKr hC hKC (hτ1.trans hs.1)
      (haτ.trans hs.1.le) (hs.2.le.trans hvT)
      (hQτ.trans (mul_le_mul_of_nonneg_left hs.1.le hQ.le))
      (fun z hz => hscal s (hτB.trans hs.1.le) hs.2.le (hτ1.trans hs.1) hG z
        (hz.trans_le (ENNReal.ofReal_le_ofReal hℓCQ)))) τ ⟨le_rfl, hτv⟩
  exact (lt_of_le_of_lt hfe hmargin).le

end StoppedFirstExitFinal

end DifferentialGeometry.RicciFlow.Surgery.Topology
