module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowTraceDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialCanonicalSelection
public import DifferentialGeometry.Analysis.Calculus.DerivativeThreshold

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

namespace RetainedCoreHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.stageDerivative_at_of_incoming (K : Surgery.Topology.RetainedCoreHistory.{u}) (j : Fin K.eventCount)
    {m : Fin (K.eventCount + 1)} (hm : j.castSucc = m) (v : ℝ) (z : (K.stage m).Carrier)
    (zG : (K.stage j.castSucc).Carrier) (hz : HEq z zG) {Ct : ℝ}
    (h : |derivWithin (fun s => (K.toHistory.event j).incoming.flow.scalar s zG) (Iic v) v| ≤
      Ct * (K.toHistory.event j).incoming.flow.scalar v zG ^ 2) :
    |derivWithin (fun t => metricScalarAt (K.toHistory.stageMetric m t) z) (Iic v) v| ≤
      Ct * metricScalarAt (K.toHistory.stageMetric m v) z ^ 2 := by
  subst hm
  obtain rfl := eq_of_heq hz
  have hfun : ∀ t, metricScalarAt (K.toHistory.stageMetric j.castSucc t) z =
      (K.toHistory.event j).incoming.flow.scalar t z := fun t => by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    rfl
  simp only [hfun]
  exact h

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.hnotK_of_capWindowWitness_theta :
    ∃ Ctime₀ : ℝ≥0, 0 < Ctime₀ ∧ ∀ (C : ℝ≥0) {θ : ℕ → ℝ}, (∀ n, θ n < 1) →
    ∃ (Cb Rn ζ δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ),
      (∀ n, 0 < Cb n) ∧ (∀ n : ℕ, ((n : ℝ) + 1) + 1 < Rn n) ∧ (∀ n, 0 < ζ n) ∧
      (∀ n, 0 < δ₀ n) ∧
    ∀ {ε C1' C2' : ℝ} {Ctime' : ℝ≥0}, Ctime₀ ≤ Ctime' →
    ∀ {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ},
      (∀ n, (K n).time (j n).castSucc < t n) → (∀ n, t n < (K n).time (j n).succ) →
    ∀ {Q T₀ : ℕ → ℝ} {p pF : ℕ → Surgery.Topology.CutoffParameters}
      {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n)},
      (∀ n i, Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (pF n)) → ∀ {a₀ : ℝ},
      (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((K n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((K n).initialMetric 0) x) →
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        (pF n).delta ((K n).time i.succ) ≤ δ₀ n) →
      (∀ n, (p n).modelAccuracy ≤ ζ n) → (∀ n, Rn n ≤ (p n).modelRadius) →
      (∀ n, m₀ n ≤ (p n).modelOrder) → (∀ n, 0 < Q n) →
      (∀ n, (K n).EventSlabsDerivative C (Q n) (j n).castSucc) →
      (∀ n, ((K n).toHistory.event (j n)).incoming.DerivativeBoundBefore C (Q n) (t n)) →
      (∀ n i hi b, i.succ ≤ (j n).castSucc →
        t n - (K n).time i.succ ≤ θ n * (((recordsK n i hi).static b).neck.scale)⁻¹ →
        Q n ≤ Cb n * ((recordsK n i hi).static b).neck.scale) →
      (∀ n i hi b, i.succ ≤ (j n).castSucc →
        t n - (K n).time i.succ ≤ θ n * (((recordsK n i hi).static b).neck.scale)⁻¹ →
        1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
    ∀ {yG : ∀ n, ((K n).stage (j n).castSucc).Carrier}
      {Kh : ℕ → EventData.ObservedHistory.{u}}, Kh = (fun n => (K n).toHistory) →
    ∀ (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier),
      (∀ n, (σ n : ℝ) = t n) → (∀ n, HEq (y n) (yG n)) →
      (∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl ε C1' C2' Ctime' (σ n) (y n)) →
      (∀ n, (∃ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (hl : i.succ ≤ (j n).castSucc)
        (A : Surgery.Topology.BackwardPointTrace (K n).toHistory i.succ (j n).castSucc hl (yG n))
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          t n - (K n).time i.succ ≤ θ n * (((recordsK n i hi).static b).neck.scale)⁻¹) →
        ∃ W : SpatialCanonicalWitness ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
          ε C1' C2' (y n), W.capTubeHasNeckChart ε) →
    ∀ n, ¬ ∃ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (hl : i.succ ≤ (j n).castSucc)
        (A : Surgery.Topology.BackwardPointTrace (K n).toHistory i.succ (j n).castSucc hl (yG n))
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          t n - (K n).time i.succ ≤ θ n * (((recordsK n i hi).static b).neck.scale)⁻¹ := by
  obtain ⟨Ctime₀, hC₀, hall⟩ := Surgery.Topology.RetainedCoreHistory.capWindow_trace_localDt.{u}
  refine ⟨Ctime₀, hC₀, fun C θ hθ => ?_⟩
  choose Cb hCb hD using fun n : ℕ => hall C (θ n) (hθ n)
  choose Rn m₀ hRn ζ δ₀ hζ hδ h4 using fun n : ℕ => hD n ((n : ℝ) + 1) (by positivity)
  refine ⟨Cb, Rn, ζ, δ₀, m₀, hCb, hRn, hζ, hδ, ?_⟩
  intro ε C1' C2' Ctime' hCt K j t hjt htj Q T₀ p pF recordsK recordsF a₀ hHI hcanK hδF hacc
    hrad hord hQ hder hcur hbirth hbirthA yG Kh hKh σ y hσ hyG hsel hcww
  subst hKh
  intro n hC
  apply hsel n
  refine ⟨hcww n hC, fun _ _ => ?_⟩
  obtain ⟨i, hi, hl, A, b, x, hx, hxn, hage⟩ := hC
  have hjt' : (K n).time (j n).castSucc < (σ n : ℝ) := by
    rw [hσ n]
    exact hjt n
  have htj' : (σ n : ℝ) < (K n).time (j n).succ := by
    rw [hσ n]
    exact htj n
  have hact : (K n).toHistory.activeStage (σ n) = (j n).castSucc :=
    (K n).activeStage_eq_of_mem_slab (j n) (σ n) hjt'.le htj'
  have hDt := (h4 n (K n) (recordsK n) (hcanK n) (hrad n) (hord n) (hacc n) (recordsF n) (δ₀ n)
    (hδF n) le_rfl (Q n) a₀ (hQ n) (fun x => (hHI n x).1) (fun x => (hHI n x).2)
    (j n).castSucc ((K n).time (j n).succ) ((K n).toHistory.event (j n)).incoming
    ((K n).event_initial (j n)) (hder n) (t n) (hjt n) (htj n) (hcur n) i hi hl (yG n) A b x hx
    hage hxn (hbirth n i hi b hl hage) (hbirthA n i hi b hl hage)).1
  have hDt' : |derivWithin (fun s => ((K n).toHistory.event (j n)).incoming.flow.scalar s (yG n))
      (Iic (σ n : ℝ)) (σ n : ℝ)| ≤ (Ctime' : ℝ) *
        ((K n).toHistory.event (j n)).incoming.flow.scalar (σ n : ℝ) (yG n) ^ 2 := by
    rw [hσ n]
    exact hDt.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hCt) (sq_nonneg _))
  exact (K n).stageDerivative_at_of_incoming (j n) hact.symm (σ n) (y n) (yG n) (hyG n) hDt'

end RetainedCoreHistory

theorem inv_sq_neckRadius_le {q : Surgery.Topology.CutoffParameters} (hanti : AntitoneOn q.neckRadius (Ici 0))
    {v t : ℝ} (hv : 0 ≤ v) (hvt : v ≤ t) :
    (q.neckRadius v ^ 2)⁻¹ ≤ (q.neckRadius t ^ 2)⁻¹ := by
  exact DifferentialGeometry.Analysis.Calculus.antitoneOn_inv_sq hanti
    (fun x hx => q.neckRadius_pos x hx) (mem_Ici.mpr hv) (mem_Ici.mpr (hv.trans hvt)) hvt

theorem prefixDt_of_timeDerivativeSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {C : ℝ≥0}
    (hTD : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius C)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) (n : ℕ) (j : Fin (F.tower.history n).eventCount)
    {t : ℝ} (hjt : (F.tower.history n).time j.castSucc < t)
    (htj : t ≤ (F.tower.history n).time j.succ) :
    (F.tower.history n).EventSlabsDerivative C ((q.neckRadius t ^ 2)⁻¹) j.castSucc ∧
      ((F.tower.history n).toHistory.event j).incoming.DerivativeBoundBefore C
        ((q.neckRadius t ^ 2)⁻¹) t := by
  constructor
  · intro j' hj' y v hv hR
    have hle : j'.succ ≤ j.castSucc := Fin.castSucc_lt_iff_succ_le.mp hj'
    have hv0 : 0 ≤ v :=
      ((F.tower.history n).toHistory.time_nonneg j'.castSucc).trans hv.1.le
    have hvt : v ≤ t :=
      (hv.2.le.trans ((F.tower.history n).time_strictMono.monotone hle)).trans hjt.le
    exact DifferentialGeometry.Analysis.derivative_bound_of_antitone_threshold hanti
      (q.neckRadius_pos t (hv0.trans hvt)) (fun h => hTD.1 n j' y v hv h) hv0 hvt hR
  · intro y v hv hR
    have hv0 : 0 ≤ v :=
      ((F.tower.history n).toHistory.time_nonneg j.castSucc).trans hv.1.le
    have hvt : v ≤ t := hv.2.le
    exact DifferentialGeometry.Analysis.derivative_bound_of_antitone_threshold hanti
      (q.neckRadius_pos t (hv0.trans hvt))
      (fun h => hTD.1 n j y v ⟨hv.1, hv.2.trans_le htj⟩ h) hv0 hvt hR

theorem hnotK_of_ceilcap :
    ∃ Ctime₀ : ℝ≥0, 0 < Ctime₀ ∧ ∀ (C : ℝ≥0) {θ₀ : ℝ}, θ₀ < 1 →
    ∃ (Rn ζ δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ),
      (∀ n : ℕ, ((n : ℝ) + 1) + 1 < Rn n) ∧ (∀ n, 0 < ζ n) ∧ (∀ n, 0 < δ₀ n) ∧
    ∀ {ε C1' C2' : ℝ} {Ctime' : ℝ≥0}, Ctime₀ ≤ Ctime' →
    ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
      {q : Surgery.Topology.CutoffParameters},
      DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius C →
      AntitoneOn q.neckRadius (Ici 0) →
    ∀ {j : ∀ n, Fin (F.tower.history n).eventCount} {t : ℕ → ℝ},
      (∀ n, (F.tower.history n).time (j n).castSucc < t n) →
      (∀ n, t n < (F.tower.history n).time (j n).succ) →
    ∀ {T₀ : ℕ → ℝ} {p pF : ℕ → Surgery.Topology.CutoffParameters}
      {recordsK : ∀ n (i : Fin (F.tower.history n).eventCount),
        T₀ n ≤ (F.tower.history n).time i.succ →
        Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i (p n)},
      (∀ n i, Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i (pF n)) → ∀ {a₀ : ℝ},
      0 < a₀ →
      (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n (i : Fin (F.tower.history n).eventCount), T₀ n ≤ (F.tower.history n).time i.succ →
        (pF n).delta ((F.tower.history n).time i.succ) ≤ δ₀ n) →
      (∀ n, (p n).modelAccuracy ≤ ζ n) → (∀ n, Rn n ≤ (p n).modelRadius) →
      (∀ n, m₀ n ≤ (p n).modelOrder) →
      (∀ᶠ n in atTop, ∀ i hi b, i.succ ≤ (j n).castSucc →
        t n - (F.tower.history n).time i.succ ≤
          θ₀ * (((recordsK n i hi).static b).neck.scale)⁻¹ →
        ((n : ℝ) + 1) * (q.neckRadius (t n) ^ 2)⁻¹ ≤ ((recordsK n i hi).static b).neck.scale) →
    ∀ {yG : ∀ n, ((F.tower.history n).stage (j n).castSucc).Carrier}
      (σ : ∀ n, Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
      (y : ∀ n, ((F.tower.history n).toHistory.stageAt (σ n)).Carrier),
      (∀ n, (σ n : ℝ) = t n) → (∀ n, HEq (y n) (yG n)) →
      (∀ n, ¬ (F.tower.history n).toHistory.HasSpatialCanonicalTimeControl ε C1' C2' Ctime'
        (σ n) (y n)) →
      (∀ n, (∃ (i : Fin (F.tower.history n).eventCount)
        (hi : T₀ n ≤ (F.tower.history n).time i.succ)
        (hl : i.succ ≤ (j n).castSucc)
        (A : Surgery.Topology.BackwardPointTrace (F.tower.history n).toHistory i.succ (j n).castSucc hl (yG n))
        (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex)
        (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          t n - (F.tower.history n).time i.succ ≤
            θ₀ * (((recordsK n i hi).static b).neck.scale)⁻¹) →
        ∃ W : SpatialCanonicalWitness ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage (σ n)) (σ n)) ε C1' C2' (y n),
          W.capTubeHasNeckChart ε) →
    ∀ᶠ n in atTop, ¬ ∃ (i : Fin (F.tower.history n).eventCount)
        (hi : T₀ n ≤ (F.tower.history n).time i.succ)
        (hl : i.succ ≤ (j n).castSucc)
        (A : Surgery.Topology.BackwardPointTrace (F.tower.history n).toHistory i.succ (j n).castSucc hl (yG n))
        (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex)
        (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          t n - (F.tower.history n).time i.succ ≤
            θ₀ * (((recordsK n i hi).static b).neck.scale)⁻¹ := by
  obtain ⟨Ctime₀, hC₀, hall⟩ := Surgery.Topology.RetainedCoreHistory.capWindow_trace_localDt.{u}
  refine ⟨Ctime₀, hC₀, fun C θ₀ hθ₀ => ?_⟩
  obtain ⟨Cb, hCb, hD⟩ := hall C θ₀ hθ₀
  choose Rn m₀ hRn ζ δ₀ hζ hδ h4 using fun n : ℕ => hD ((n : ℝ) + 1) (by positivity)
  refine ⟨Rn, ζ, δ₀, m₀, hRn, hζ, hδ, ?_⟩
  intro ε C1' C2' Ctime' hCt P g F q hTD hanti j t hjt htj T₀ p pF recordsK recordsF a₀ ha₀
    hHI hcanK hδF hacc hrad hord hsep yG σ y hσ hyG hsel hcww
  obtain ⟨N, hN⟩ := exists_nat_ge (max Cb⁻¹ (q.neckRadius 0 ^ 2 / a₀))
  filter_upwards [eventually_ge_atTop N, hsep] with n hn hsepn
  intro hC
  apply hsel n
  refine ⟨hcww n hC, fun _ _ => ?_⟩
  obtain ⟨i, hi, hl, A, b, x, hx, hxn, hage⟩ := hC
  have hs := hsepn i hi b hl hage
  set S := ((recordsK n i hi).static b).neck.scale with hSdef
  have ht0 : 0 ≤ t n := ((F.tower.history n).toHistory.time_nonneg _).trans (hjt n).le
  have hρ0 : 0 < q.neckRadius (t n) := q.neckRadius_pos _ ht0
  have hn1 : max Cb⁻¹ (q.neckRadius 0 ^ 2 / a₀) ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hinv0 : 0 ≤ (q.neckRadius (t n) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hceil : (q.neckRadius (t n) ^ 2)⁻¹ ≤ Cb * S := by
    have h1 : 1 ≤ Cb * ((n : ℝ) + 1) := by
      have h := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hn1) hCb.le
      rwa [mul_inv_cancel₀ hCb.ne'] at h
    calc (q.neckRadius (t n) ^ 2)⁻¹ ≤ Cb * ((n : ℝ) + 1) * (q.neckRadius (t n) ^ 2)⁻¹ :=
          le_mul_of_one_le_left hinv0 h1
      _ = Cb * (((n : ℝ) + 1) * (q.neckRadius (t n) ^ 2)⁻¹) := by ring
      _ ≤ Cb * S := mul_le_mul_of_nonneg_left hs hCb.le
  have hbA : 1 ≤ a₀ * S := by
    have hρ00 : 0 < q.neckRadius 0 := q.neckRadius_pos 0 le_rfl
    have hinv : (q.neckRadius 0 ^ 2)⁻¹ ≤ (q.neckRadius (t n) ^ 2)⁻¹ :=
      inv_sq_neckRadius_le hanti le_rfl ht0
    have h2 : q.neckRadius 0 ^ 2 / a₀ * (q.neckRadius 0 ^ 2)⁻¹ ≤
        ((n : ℝ) + 1) * (q.neckRadius (t n) ^ 2)⁻¹ :=
      mul_le_mul ((le_max_right _ _).trans hn1) hinv (inv_nonneg.mpr (sq_nonneg _))
        (by positivity)
    have h3 : q.neckRadius 0 ^ 2 / a₀ * (q.neckRadius 0 ^ 2)⁻¹ = a₀⁻¹ := by
      field_simp
    have h4' : a₀⁻¹ ≤ S := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4' ha₀.le
    rwa [mul_inv_cancel₀ ha₀.ne'] at h5
  have hpre := prefixDt_of_timeDerivativeSupply hTD hanti n (j n) (hjt n) (htj n).le
  have hjt' : (F.tower.history n).time (j n).castSucc < (σ n : ℝ) := by
    rw [hσ n]
    exact hjt n
  have htj' : (σ n : ℝ) < (F.tower.history n).time (j n).succ := by
    rw [hσ n]
    exact htj n
  have hact : (F.tower.history n).toHistory.activeStage (σ n) = (j n).castSucc :=
    (F.tower.history n).activeStage_eq_of_mem_slab (j n) (σ n) hjt'.le htj'
  have hDt := (h4 n (F.tower.history n) (recordsK n) (hcanK n) (hrad n) (hord n) (hacc n)
    (recordsF n) (δ₀ n) (hδF n) le_rfl _ a₀ (inv_pos.mpr (pow_pos hρ0 2))
    (fun x => (hHI n x).1) (fun x => (hHI n x).2) (j n).castSucc
    ((F.tower.history n).time (j n).succ) ((F.tower.history n).toHistory.event (j n)).incoming
    ((F.tower.history n).event_initial (j n)) hpre.1 (t n) (hjt n) (htj n) hpre.2 i hi hl (yG n)
    A b x hx hage hxn hceil hbA).1
  have hDt' : |derivWithin
      (fun s => ((F.tower.history n).toHistory.event (j n)).incoming.flow.scalar s (yG n))
      (Iic (σ n : ℝ)) (σ n : ℝ)| ≤ (Ctime' : ℝ) *
        ((F.tower.history n).toHistory.event (j n)).incoming.flow.scalar (σ n : ℝ) (yG n) ^ 2 := by
    rw [hσ n]
    exact hDt.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hCt) (sq_nonneg _))
  exact (F.tower.history n).stageDerivative_at_of_incoming (j n) hact.symm (σ n) (y n) (yG n)
    (hyG n) hDt'

theorem static_scale_gt_birth {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : Surgery.Topology.CutoffParameters} (R : Surgery.Topology.GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex)
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2) :
    (2 * (p.delta (H.time i.succ) ^ 2 * p.neckRadius (H.time i.succ)) ^ 2)⁻¹ <
      (R.static b).neck.scale := by
  have ht : 0 ≤ H.time i.succ := H.time_nonneg i.succ
  have hδpos := p.delta_pos _ ht
  have hρpos := p.neckRadius_pos _ ht
  have hn := R.nominal_small ⟨b.1.1⟩
  have hnpos := R.nominal_pos ⟨b.1.1⟩
  have hcmp := R.recenter_scale_comparison b
  have hsc := R.scale_eq b.1.1
  have hdα := R.delta_le b.1.1
  have hΛ : (4 : ℝ) ≤ p.recenterConstant := p.recenterConstant_ge_four
  set r := R.nominalRadius ⟨b.1.1⟩ with hrdef
  set N := (R.neck b.1.1).scale with hNdef
  set S := (R.static b).neck.scale with hSdef
  set ρ' := p.delta (H.time i.succ) ^ 2 * p.neckRadius (H.time i.succ) with hρ'def
  have hρ' : 0 < ρ' := by positivity
  have hNlow : (ρ' ^ 2)⁻¹ < N := by
    rw [hsc]
    exact inv_strictAnti₀ (pow_pos hnpos 2) (by nlinarith)
  have hNpos : 0 < N := lt_trans (by positivity) hNlow
  have hΛδα : p.recenterConstant * R.delta b.1.1 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hdα (by linarith)).trans hΛδ
  have hhalf : 1 / 2 ≤ S / N := by
    have := (abs_le.mp (hcmp.trans hΛδα)).1
    linarith
  have hS : N / 2 ≤ S := by
    rw [le_div_iff₀ hNpos] at hhalf
    linarith
  have h2 : (2 * ρ' ^ 2)⁻¹ = (ρ' ^ 2)⁻¹ / 2 := by
    rw [mul_inv, div_eq_mul_inv]
    ring
  rw [h2]
  linarith

theorem ceilcap_of_ratio {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : Surgery.Topology.CutoffParameters} (R : Surgery.Topology.GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex)
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    {Λ Cb ρt : ℝ} (hΛ : 0 < Λ) (hCb : 0 < Cb) (hρt : 0 < ρt)
    (hratio : p.neckRadius (H.time i.succ) ≤ Λ * ρt)
    (hδ : p.delta (H.time i.succ) ^ 4 ≤ Cb / (2 * Λ ^ 2)) :
    (ρt ^ 2)⁻¹ ≤ Cb * (R.static b).neck.scale := by
  have hS := static_scale_gt_birth R b hΛδ
  have ht : 0 ≤ H.time i.succ := H.time_nonneg i.succ
  have hρi := p.neckRadius_pos _ ht
  have hδpos := p.delta_pos _ ht
  set d := p.delta (H.time i.succ) with hd
  set ρi := p.neckRadius (H.time i.succ) with hρidef
  set X := 2 * (d ^ 2 * ρi) ^ 2 with hXdef
  have hXpos : 0 < X := by positivity
  have hδ' : d ^ 4 * (2 * Λ ^ 2) ≤ Cb := by rwa [le_div_iff₀ (by positivity)] at hδ
  have hsq : ρi ^ 2 ≤ Λ ^ 2 * ρt ^ 2 := by
    have := pow_le_pow_left₀ hρi.le hratio 2
    nlinarith [this]
  have hX : X ≤ Cb * ρt ^ 2 := by
    have h1 : X = 2 * d ^ 4 * ρi ^ 2 := by rw [hXdef]; ring
    rw [h1]
    have h2 : 2 * d ^ 4 * ρi ^ 2 ≤ 2 * d ^ 4 * (Λ ^ 2 * ρt ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith [h2, hδ', sq_nonneg ρt]
  have hinv : (Cb * ρt ^ 2)⁻¹ ≤ X⁻¹ := inv_anti₀ hXpos hX
  have hid : Cb * (Cb * ρt ^ 2)⁻¹ = (ρt ^ 2)⁻¹ := by
    field_simp
  calc (ρt ^ 2)⁻¹ = Cb * (Cb * ρt ^ 2)⁻¹ := hid.symm
    _ ≤ Cb * X⁻¹ := mul_le_mul_of_nonneg_left hinv hCb.le
    _ ≤ Cb * (R.static b).neck.scale := mul_le_mul_of_nonneg_left hS.le hCb.le

theorem sepRho_of_ratio {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : Surgery.Topology.CutoffParameters} (R : Surgery.Topology.GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex)
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    {Λ ρt : ℝ} (n : ℕ) (hΛ : 0 < Λ) (hρt : 0 < ρt)
    (hratio : p.neckRadius (H.time i.succ) ≤ Λ * ρt)
    (hδ : p.delta (H.time i.succ) ^ 4 * (2 * Λ ^ 2 * ((n : ℝ) + 1)) ≤ 1) :
    ((n : ℝ) + 1) * (ρt ^ 2)⁻¹ ≤ (R.static b).neck.scale := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hδ' : p.delta (H.time i.succ) ^ 4 ≤ ((n : ℝ) + 1)⁻¹ / (2 * Λ ^ 2) := by
    rw [le_div_iff₀ (by positivity), ← one_div, le_div_iff₀ hn]
    linarith
  have h := ceilcap_of_ratio R b hΛδ hΛ (inv_pos.mpr hn) hρt hratio hδ'
  have h2 := mul_le_mul_of_nonneg_left h hn.le
  rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h2

end DifferentialGeometry.RicciFlow.LongTime

section ScaleSeparationRecords

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem sepRhoPlus_future {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : Surgery.Topology.CutoffParameters} (R : Surgery.Topology.GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) (hanti : AntitoneOn p.neckRadius (Ici 0))
    {σ N : ℝ} (hσ0 : 0 ≤ σ) (hσi : σ ≤ H.time i.succ) (hN : 1 ≤ N)
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    (hδ : p.delta (H.time i.succ) ^ 4 * (2 * N * max 1 (N * p.neckRadius 0 ^ 2)) ≤ 1) :
    N * max N (p.neckRadius σ ^ 2)⁻¹ ≤ (R.static b).neck.scale := by
  have hS := static_scale_gt_birth R b hΛδ
  have ht : 0 ≤ H.time i.succ := hσ0.trans hσi
  have hρi := p.neckRadius_pos _ ht
  have hρσ := p.neckRadius_pos _ hσ0
  have hδpos := p.delta_pos _ ht
  have hiσ : p.neckRadius (H.time i.succ) ≤ p.neckRadius σ :=
    hanti (mem_Ici.mpr hσ0) (mem_Ici.mpr ht) hσi
  have hi0 : p.neckRadius (H.time i.succ) ≤ p.neckRadius 0 :=
    hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  set a := p.delta (H.time i.succ) ^ 4 with ha
  set ri := p.neckRadius (H.time i.succ) with hri
  set rσ := p.neckRadius σ with hrσ
  set r0 := p.neckRadius 0 with hr0
  have ha0 : 0 < a := by positivity
  have hX : (2 * (p.delta (H.time i.succ) ^ 2 * ri) ^ 2) = 2 * a * ri ^ 2 := by
    rw [ha]
    ring
  rw [hX] at hS
  have hXpos : 0 < 2 * a * ri ^ 2 := by positivity
  have hm1 : 1 ≤ max 1 (N * r0 ^ 2) := le_max_left _ _
  have hm2 : N * r0 ^ 2 ≤ max 1 (N * r0 ^ 2) := le_max_right _ _
  have hri2 : ri ^ 2 ≤ r0 ^ 2 := pow_le_pow_left₀ hρi.le hi0 2
  have hriσ : ri ^ 2 ≤ rσ ^ 2 := pow_le_pow_left₀ hρi.le hiσ 2
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  have h2aN : 2 * a * N ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ a * (2 * N))
    nlinarith
  rw [mul_max_of_nonneg _ _ hN0.le]
  refine max_le ?_ ?_
  · have h1 : N * N * (2 * a * ri ^ 2) ≤ 1 := by
      have h3 : N * N * (2 * a * ri ^ 2) ≤ N * N * (2 * a * r0 ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hri2 (by positivity))
          (by positivity)
      have h4 := mul_le_mul_of_nonneg_left hm2 (by positivity : (0 : ℝ) ≤ a * (2 * N))
      nlinarith
    have h5 : N * N ≤ (2 * a * ri ^ 2)⁻¹ := by
      rw [show (2 * a * ri ^ 2)⁻¹ = 1 / (2 * a * ri ^ 2) from (one_div _).symm,
        le_div_iff₀ hXpos]
      linarith
    exact h5.trans hS.le
  · have h1 : N * (rσ ^ 2)⁻¹ * (2 * a * ri ^ 2) ≤ 1 := by
      have hq : ri ^ 2 * (rσ ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact hriσ
      have h6 : N * (rσ ^ 2)⁻¹ * (2 * a * ri ^ 2) = 2 * a * N * (ri ^ 2 * (rσ ^ 2)⁻¹) := by
        ring
      rw [h6]
      calc 2 * a * N * (ri ^ 2 * (rσ ^ 2)⁻¹) ≤ 2 * a * N * 1 :=
            mul_le_mul_of_nonneg_left hq (by positivity)
        _ ≤ 1 := by linarith
    have h5 : N * (rσ ^ 2)⁻¹ ≤ (2 * a * ri ^ 2)⁻¹ := by
      rw [show (2 * a * ri ^ 2)⁻¹ = 1 / (2 * a * ri ^ 2) from (one_div _).symm,
        le_div_iff₀ hXpos]
      linarith
    exact h5.trans hS.le

theorem hscaleK_of_sepRhoPlus {H : Surgery.Topology.RetainedCoreHistory.{u}} {p : Surgery.Topology.CutoffParameters}
    {T₀ σ N : ℝ}
    (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
      Surgery.Topology.GeometricCutoffRecord H.toHistory i p)
    (hanti : AntitoneOn p.neckRadius (Ici 0)) (hσ0 : 0 ≤ σ) (hN : 1 ≤ N)
    (hpast : ∀ i hi b, H.time i.succ ≤ σ →
      N * max N (p.neckRadius σ ^ 2)⁻¹ ≤ ((records i hi).static b).neck.scale)
    (hΛδ : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ → σ < H.time i.succ →
      p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    (hδ : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ → σ < H.time i.succ →
      p.delta (H.time i.succ) ^ 4 * (2 * N * max 1 (N * p.neckRadius 0 ^ 2)) ≤ 1) :
    ∀ i hi b, N * max N (max N (p.neckRadius σ ^ 2)⁻¹) ≤ ((records i hi).static b).neck.scale := by
  intro i hi b
  rw [← max_assoc, max_self]
  by_cases hiσ : H.time i.succ ≤ σ
  · exact hpast i hi b hiσ
  · have hlt : σ < H.time i.succ := lt_of_not_ge hiσ
    exact sepRhoPlus_future (records i hi) b hanti hσ0 hlt.le hN (hΛδ i hi hlt)
      (hδ i hi hlt)

end DifferentialGeometry.RicciFlow.LongTime

end

end ScaleSeparationRecords
