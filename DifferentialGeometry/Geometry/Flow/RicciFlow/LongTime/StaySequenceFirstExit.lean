module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CrossSlabCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FirstExitStayNumerics
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaEventSlabAnchorTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalSlabEstimates

public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem stay_cstar_of_firstExit {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {Cg Qb T K ℓ D : ℝ} (hC2 : 0 ≤ C2') (hCg : 1 ≤ Cg) (H : ObservedHistory.{u})
    {Tn aSeed a σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn) {pT : (H.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (hσT : σ ≤ Tn) (has : aSeed ≤ σ) (y : (H.stageAt σ).Carrier) {R : ℝ} (L : ℝ) (hR : 0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hσT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hσT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (haS : aSeed ≤ a) (haσ : a ≤ σ) (hσlast : H.activeStage σ < Fin.last H.eventCount)
    (haL : (σ : ℝ) - L ^ 2 / R ≤ a) (hRa : 1 ≤ R * a)
    {z : (H.stageAt σ).Carrier}
    (hQbdef : Qb = max (max (metricScalarAt (H.stageMetric (H.activeStage σ) σ) z / R) Cg) 1)
    (hTdef : T = 1 / (2 * max (Ctime' : ℝ) 1) / Qb)
    (hguard : ((σ : ℝ) - a) *
        max (Cg * R) (metricScalarAt (H.stageMetric (H.activeStage σ) σ) z) ≤
      1 / (2 * max (Ctime' : ℝ) 1))
    (A : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage σ) (H.activeStage_mono haσ) z)
    (hℓ : 0 < ℓ) (hKℓ : K * ℓ ^ 2 ≤ 1) (hℓr : ℓ ≤ r / 50) (hKr : 1 / r ^ 2 ≤ K)
    (hKC : 2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤ K)
    (hℓρ : ℓ ≤ localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))
    (hρL : 2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / Real.sqrt R)
    {q : Surgery.Topology.CutoffParameters} {T₀ : ℝ} (hT₀ : T₀ ≤ (a : ℝ))
    (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → Surgery.Topology.GeometricCutoffRecord H e q)
    (hOld : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ →
      (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcan : ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b,
      ((records e he).static b).hasCanonicalWindow)
    (hacc : q.modelAccuracy ≤ 1 / 2) (hDm : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius)
    (hprotC : ∀ (e : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ e.castSucc)
        (h2 : e.succ ≤ H.activeStage Tn) (h3 : H.activeStage a ≤ e.castSucc)
        (h4 : e.succ ≤ H.activeStage σ) (he : T₀ ≤ H.time e.succ),
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvσ : v ≤ σ), H.time e.succ ≤ (v : ℝ) →
          riemannianEDistOf (H.stageMetric (H.activeStage v) v)
              (seedTrace.point (H.activeStage v) (H.activeStage_mono (haS.trans hav))
                (H.activeStage_mono (hvσ.trans hσT)))
              (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvσ)) <
            riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
                (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                  (H.activeStage_mono hσT)) y +
              ENNReal.ofReal (L / 2 / Real.sqrt R)) → ∀ b,
        seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
          A.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hzy : z ∈ riemannianBallOf (H.stageMetric (H.activeStage σ) σ) y (D / Real.sqrt R))
    (hdσ : riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
        (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
          (H.activeStage_mono hσT)) y ≠ ⊤)
    (hnum : D / Real.sqrt R + 8 / ℓ * (T / R) < L / 2 / Real.sqrt R) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ σ),
      riemannianEDistOf (H.stageMetric (H.activeStage v) v)
          (seedTrace.point (H.activeStage v) (H.activeStage_mono (haS.trans hav))
            (H.activeStage_mono ((hvt.trans le_rfl).trans hσT)))
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ≤
        riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
            (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
              (H.activeStage_mono hσT)) y +
          ENNReal.ofReal (L / Real.sqrt R) := by
  generalize hRz : metricScalarAt (H.stageMetric (H.activeStage σ) σ) z = Rz at hQbdef hguard
  have hCgR : R ≤ Cg * R := by nlinarith
  have hQbM : Qb * R ≤ max (Cg * R) Rz := by
    have hle : Qb ≤ max (Cg * R) Rz / R := by
      rw [hQbdef]
      refine max_le (max_le ?_ ?_) ?_
      · exact div_le_div_of_nonneg_right (le_max_right _ _) hR.le
      · rw [le_div_iff₀ hR]
        exact le_max_left _ _
      · rw [le_div_iff₀ hR, one_mul]
        exact hCgR.trans (le_max_left _ _)
    calc Qb * R ≤ max (Cg * R) Rz / R * R := mul_le_mul_of_nonneg_right hle hR.le
      _ = max (Cg * R) Rz := div_mul_cancel₀ _ hR.ne'
  have hQb1 : (1 : ℝ) ≤ Qb := by
    rw [hQbdef]
    exact le_max_right _ _
  have hQbpos : 0 < Qb := by linarith
  have hm1 : (0 : ℝ) < max (Ctime' : ℝ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdepth : (σ : ℝ) - a ≤ T / R := by
    rw [hTdef, div_div, le_div_iff₀ (mul_pos hQbpos hR)]
    have hsa : 0 ≤ (σ : ℝ) - a := sub_nonneg.mpr (show (a : ℝ) ≤ σ from haσ)
    exact (mul_le_mul_of_nonneg_left hQbM hsa).trans hguard
  have hstep : 2 * (Ctime' : ℝ) * Qb * T ≤ 1 := by
    have hT : 2 * (Ctime' : ℝ) * Qb * T = (Ctime' : ℝ) / max (Ctime' : ℝ) 1 := by
      rw [hTdef]
      field_simp
    rw [hT, div_le_one hm1]
    exact le_max_left _ _
  have hQb : max (max (Rz / R) Cg) 1 ≤ Qb := le_of_eq hQbdef.symm
  have hz : metricScalarAt (H.stageMetric (H.activeStage σ) σ) z ≤ Rz / R * R := by
    rw [div_mul_cancel₀ _ hR.ne', hRz]
  exact hstop_of_firstExit hC2 H haT hsmall hclock seedTrace ha₀ hpin hσT has y L hR hgood hQb
    hstep haS haσ hσlast haL hdepth hRa hz A hℓ hKℓ hℓr hKr hKC hℓρ hρL hT₀ records hOld hcan hacc
    hDm hprotC hzy hdσ hnum

theorem stay_cstar_prefix_of_firstExit {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {Cg Qb T Kc ℓ D : ℝ} (hC2 : 0 ≤ C2') (hCg : 1 ≤ Cg) (K : Surgery.Topology.RetainedCoreHistory.{u})
    (j : Fin K.eventCount) {t : ℝ} (hjt : K.time j.castSucc < t) (htj : t < K.time j.succ)
    {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon} (hσt : (σ : ℝ) = t) (haT : aSeed ≤ Tn)
    {pT : (K.toHistory.stageAt Tn).Carrier}
    {r : ℝ} (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT r)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ (s : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt s).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage s) s)
        (a₀ + s) x)
    (hσT : σ ≤ Tn) (has : aSeed ≤ σ) (y : (K.toHistory.stageAt σ).Carrier)
    (yG : (K.stage j.castSucc).Carrier) (hyG : HEq y yG) {R : ℝ} (L : ℝ) (hR : 0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hσT))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hσT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (i : Fin (K.prefixAt j.castSucc).eventCount)
    (first : Fin ((K.prefixAt j.castSucc).eventCount + 1)) (hf : first ≤ i.castSucc)
    (z : (K.stage j.castSucc).Carrier)
    (hz : z ∈ riemannianBallOf ((K.toHistory.event j).incoming.flow.metric t) yG
      (D / Real.sqrt R))
    (Btr : Surgery.Topology.BackwardPointTrace (K.prefixAt j.castSucc).toHistory first
      (Fin.last (K.prefixAt j.castSucc).eventCount) (Fin.le_last first) z)
    (v' : Icc (0 : ℝ) K.toHistory.horizon)
    (hv1 : (K.prefixAt j.castSucc).time i.castSucc < v')
    (hv2 : (v' : ℝ) < (K.prefixAt j.castSucc).time i.succ)
    (hav : aSeed ≤ v') (hvs : v' ≤ σ) (haL : (σ : ℝ) - L ^ 2 / R ≤ v') (hRa : 1 ≤ R * v')
    (hQbdef : Qb = max (max ((K.toHistory.event j).incoming.flow.scalar t z / R) Cg) 1)
    (hTdef : T = 1 / (2 * max (Ctime' : ℝ) 1) / Qb)
    (hguard : (t - v') * max (Cg * R) ((K.toHistory.event j).incoming.flow.scalar t z) ≤
      1 / (2 * max (Ctime' : ℝ) 1))
    (hℓ : 0 < ℓ) (hKℓ : Kc * ℓ ^ 2 ≤ 1) (hℓr : ℓ ≤ r / 50) (hKr : 1 / r ^ 2 ≤ Kc)
    (hKC : 2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤ Kc)
    (hℓρ : ℓ ≤ localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))
    (hρL : 2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / Real.sqrt R)
    {q : Surgery.Topology.CutoffParameters} {T₀ : ℝ} (hT₀ : T₀ ≤ (v' : ℝ))
    (records : ∀ e : Fin K.eventCount, T₀ ≤ K.toHistory.time e.succ →
      Surgery.Topology.GeometricCutoffRecord K.toHistory e q)
    (hOld : ∀ e : Fin K.eventCount, T₀ ≤ K.toHistory.time e.succ →
      (K.toHistory.event e).old = (K.toHistory.event e).transition.trace.retainedCore)
    (hcan : ∀ (e : Fin K.eventCount) (he : T₀ ≤ K.toHistory.time e.succ) b,
      ((records e he).static b).hasCanonicalWindow)
    (hacc : q.modelAccuracy ≤ 1 / 2) (hDm : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius)
    (hprotC : ∀ (z'' : (K.toHistory.stageAt σ).Carrier), HEq z'' z →
      ∀ (A : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage v')
          (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono hvs) z'')
        (e : Fin K.eventCount) (h1 : K.toHistory.activeStage aSeed ≤ e.castSucc)
        (h2 : e.succ ≤ K.toHistory.activeStage Tn) (h3 : K.toHistory.activeStage v' ≤ e.castSucc)
        (h4 : e.succ ≤ K.toHistory.activeStage σ) (he : T₀ ≤ K.toHistory.time e.succ),
        (∀ (w : Icc (0 : ℝ) K.toHistory.horizon) (hw : v' ≤ w) (hwσ : w ≤ σ),
          K.toHistory.time e.succ ≤ (w : ℝ) →
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage w) w)
              (seedTrace.point (K.toHistory.activeStage w)
                (K.toHistory.activeStage_mono (hav.trans hw))
                (K.toHistory.activeStage_mono (hwσ.trans hσT)))
              (A.point (K.toHistory.activeStage w) (K.toHistory.activeStage_mono hw)
                (K.toHistory.activeStage_mono hwσ)) <
            riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
                (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                  (K.toHistory.activeStage_mono hσT)) y +
              ENNReal.ofReal (L / 2 / Real.sqrt R)) → ∀ b,
        seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
          A.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 ∉
            ((records e he).static b).window ''
              {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hdσ : riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
        (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
          (K.toHistory.activeStage_mono hσT)) y ≠ ⊤)
    (hnum : D / Real.sqrt R + 8 / ℓ * (T / R) < L / 2 / Real.sqrt R) :
    ∀ x : (K.toHistory.stageAt v').Carrier,
      HEq x (Btr.point i.castSucc hf (Fin.le_last _)) →
      riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v') v')
          (seedTrace.point (K.toHistory.activeStage v') (K.toHistory.activeStage_mono hav)
            (K.toHistory.activeStage_mono (hvs.trans hσT))) x ≤
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
            (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
              (K.toHistory.activeStage_mono hσT)) y +
          ENNReal.ofReal (L / Real.sqrt R) := by
  intro x hx
  subst hσt
  have hact : K.toHistory.activeStage σ = j.castSucc :=
    K.activeStage_eq_of_mem_slab j σ hjt.le htj
  let z' : (K.toHistory.stageAt σ).Carrier :=
    cast (congrArg (fun m => (K.stage m).Carrier) hact.symm) z
  have hz' : HEq z' z := cast_heq _ _
  have hsc := K.scalar_of_incoming j hact.symm (σ : ℝ) z z' hz'
  have hzy := K.mem_ball_of_incoming j hact.symm (σ : ℝ) _ z yG z' y hz' hyG hz
  have hQbdef' : Qb = max (max (metricScalarAt (K.toHistory.stageMetric
      (K.toHistory.activeStage σ) σ) z' / R) Cg) 1 := by
    rw [hsc]
    exact hQbdef
  have hguard' : ((σ : ℝ) - v') * max (Cg * R) (metricScalarAt (K.toHistory.stageMetric
      (K.toHistory.activeStage σ) σ) z') ≤ 1 / (2 * max (Ctime' : ℝ) 1) := by
    rw [hsc]
    exact hguard
  have hσlast : K.toHistory.activeStage σ < Fin.last K.eventCount := by
    rw [hact]
    exact Fin.castSucc_lt_last j
  have hvact : K.toHistory.activeStage v' =
      (Fin.castLE (Nat.le_of_lt_succ j.castSucc.isLt) i).castSucc :=
    K.activeStage_eq_of_mem_slab _ v' hv1.le hv2
  have hfn : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt)) first ≤
      K.toHistory.activeStage v' := by
    rw [hvact, Fin.le_iff_val_le_val]
    exact Fin.le_iff_val_le_val.mp hf
  have hnl : K.toHistory.activeStage v' ≤
      Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
        (Fin.last (K.prefixAt j.castSucc).eventCount) := by
    rw [hvact, Fin.le_iff_val_le_val]
    exact i.isLt.le
  have hl : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.castSucc.isLt))
      (Fin.last (K.prefixAt j.castSucc).eventCount) = K.toHistory.activeStage σ := by
    rw [hact]
    exact Fin.ext rfl
  let B1 := K.backwardPointTraceOfPrefix j.castSucc Btr
  let B2 := B1.restrictFirst hfn hnl
  obtain ⟨A, hA⟩ := LongTime.exists_trace_transport (K.toHistory.activeStage_mono hvs) z' hl
    hz'.symm B2
  have hd := K.toHistory.stay_cstar_of_firstExit hC2 hCg haT hsmall hclock seedTrace ha₀
    hpin hσT has y L hR hgood hav hvs hσlast haL hRa hQbdef' hTdef hguard' A hℓ hKℓ hℓr hKr hKC
    hℓρ hρL hT₀ records hOld hcan hacc hDm (hprotC z' hz' A) hzy hdσ hnum v' le_rfl hvs
  have e1 := hA (K.toHistory.activeStage v') (K.toHistory.activeStage_mono le_rfl) hnl
    (K.toHistory.activeStage_mono hvs)
  have hAx : HEq (A.point (K.toHistory.activeStage v') (K.toHistory.activeStage_mono le_rfl)
      (K.toHistory.activeStage_mono hvs)) (Btr.point i.castSucc hf (Fin.le_last _)) :=
    (heq_of_eq e1).trans (LongTime.ofPrefix_point_heq K j.castSucc Btr i.castSucc hf
      (Fin.le_last _) _ (by rw [hvact]; rfl) (hfn.trans (K.toHistory.activeStage_mono le_rfl))
      hnl)
  have hxA := eq_of_heq (hx.trans hAx.symm)
  rw [hxA]
  exact hd
theorem hstayLocStar_of_firstExit {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (hC2 : 0 ≤ C2') (hCg : 1 ≤ Cg) {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ} (hjt : ∀ n, (K n).time (j n).castSucc < t n)
    (htj : ∀ n, t n < (K n).time (j n).succ) (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
    (hσ : ∀ n, (σ n : ℝ) = t n) (y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier)
    (yG : ∀ n, ((K n).stage (j n).castSucc).Carrier) (hyG : ∀ n, HEq (y n) (yG n))
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hR1 : ∀ n, 1 ≤ R n)
    (hRn : ∀ n, R n = ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
      (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((K n).toHistory.stageAt v).Carrier,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedTrace n).point ((K n).toHistory.activeStage v)
              ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
              (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
          z →
        (K n).toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    {r : ℝ} (hr : 0 < r)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) r)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r ^ 2)
    (a₀ : ℕ → ℝ) (ha₀ : ∀ n, 0 ≤ a₀ n)
    (hpin : ∀ n (s : Icc (0 : ℝ) (K n).toHistory.horizon)
      (x : ((K n).toHistory.stageAt s).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((K n).toHistory.stageMetric ((K n).toHistory.activeStage s) s)
        (a₀ n + s) x)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    (q : ℕ → Surgery.Topology.CutoffParameters) (T₀ : ℕ → ℝ) (hT₀ : ∀ n, T₀ n ≤ aSeed n)
    (records : ∀ n (e : Fin (K n).eventCount), T₀ n ≤ (K n).toHistory.time e.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory e (q n))
    (hOld : ∀ n (e : Fin (K n).eventCount), T₀ n ≤ (K n).toHistory.time e.succ →
      ((K n).toHistory.event e).old = ((K n).toHistory.event e).transition.trace.retainedCore)
    (hcan : ∀ n (e : Fin (K n).eventCount) (he : T₀ n ≤ (K n).toHistory.time e.succ) b,
      ((records n e he).static b).hasCanonicalWindow)
    (hacc : ∀ n, (q n).modelAccuracy ≤ 1 / 2)
    (hDm : ∀ n, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (q n).modelRadius)
    (hprotC : ∀ n (v' : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v')
      (hvs : v' ≤ σ n) (z'' : ((K n).toHistory.stageAt (σ n)).Carrier)
      (A : Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v')
          ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvs) z'')
      (e : Fin (K n).eventCount) (h1 : (K n).toHistory.activeStage (aSeed n) ≤ e.castSucc)
      (h2 : e.succ ≤ (K n).toHistory.activeStage (Tn n))
      (h3 : (K n).toHistory.activeStage v' ≤ e.castSucc)
      (h4 : e.succ ≤ (K n).toHistory.activeStage (σ n))
      (he : T₀ n ≤ (K n).toHistory.time e.succ),
      (∀ (w : Icc (0 : ℝ) (K n).toHistory.horizon) (hw : v' ≤ w) (hwσ : w ≤ σ n),
        (K n).toHistory.time e.succ ≤ (w : ℝ) →
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage w) w)
            ((seedTrace n).point ((K n).toHistory.activeStage w)
              ((K n).toHistory.activeStage_mono (hav.trans hw))
              ((K n).toHistory.activeStage_mono (hwσ.trans (hsT n))))
            (A.point ((K n).toHistory.activeStage w) ((K n).toHistory.activeStage_mono hw)
              ((K n).toHistory.activeStage_mono hwσ)) <
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
              (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 2 / Real.sqrt (R n))) → ∀ b,
      (seedTrace n).point e.succ (h1.trans e.castSucc_lt_succ.le) h2 ∉
          ((records n e he).static b).window ''
            {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (q n).modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
        A.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 ∉
          ((records n e he).static b).window ''
            {w : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (q n).modelRadius | ‖w.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10})
    (hdσ : ∀ n, riemannianEDistOf ((K n).toHistory.stageMetric
        ((K n).toHistory.activeStage (σ n)) (σ n))
        ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono (has n))
          ((K n).toHistory.activeStage_mono (hsT n))) (y n) ≠ ⊤) :
    ∀ Rad B : ℝ, ∀ᶠ n in atTop,
      ∀ i : Fin ((K n).prefixAt (j n).castSucc).eventCount,
      ∀ (first : Fin (((K n).prefixAt (j n).castSucc).eventCount + 1)) (hf : first ≤ i.castSucc),
      ∀ z ∈ riemannianBallOf (((K n).toHistory.event (j n)).incoming.flow.metric (t n)) (yG n)
          (Rad / Real.sqrt (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n))),
      ∀ Btr : Surgery.Topology.BackwardPointTrace ((K n).prefixAt (j n).castSucc).toHistory first
        (Fin.last ((K n).prefixAt (j n).castSucc).eventCount) (Fin.le_last first) z,
      ∀ v ∈ Ioo (((K n).prefixAt (j n).castSucc).time i.castSucc)
        (((K n).prefixAt (j n).castSucc).time i.succ),
      t n - B / ((K n).toHistory.event (j n)).incoming.flow.scalar (t n) (yG n) ≤ v →
      (t n - v) * max (Cg * R n) (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) z) ≤
        1 / (2 * max (Ctime' : ℝ) 1) →
      Cg * R n < (((K n).prefixAt (j n).castSucc).toHistory.event i).incoming.flow.scalar v
        (Btr.point i.castSucc hf (Fin.le_last _)) →
      ∀ (v' : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v') (hvs : v' ≤ σ n),
        (v' : ℝ) = v →
      ∀ x : ((K n).toHistory.stageAt v').Carrier, HEq x (Btr.point i.castSucc hf (Fin.le_last _)) →
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v') v')
            ((seedTrace n).point ((K n).toHistory.activeStage v')
              ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsT n)))) x ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) := by
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min (min (r / 50) (localPropagationRadius C2' / 2))
      (min 1 (1 / (2 * Real.sqrt 3 * (9 + 2 * Real.exp 4)))) := ⟨_, rfl⟩
  have hρ : 0 < localPropagationRadius C2' := localPropagationRadius_pos hC2
  intro Rad B
  filter_upwards [hL.eventually_ge_atTop (max (max (4 * localPropagationRadius C2')
    (2 * (Rad + 8 * (1 / (2 * max (Ctime' : ℝ) 1)) / κ) + 2)) 1)] with n hLn
  intro i first hf z hz Btr v hv hBv hcv hq v' hav hvs hvv x hx
  subst hvv
  have hm1 : (1 : ℝ) ≤ max (Ctime' : ℝ) 1 := le_max_right _ _
  have hc0 : (0 : ℝ) ≤ 1 / (2 * max (Ctime' : ℝ) 1) := by positivity
  have hc1 : 1 / (2 * max (Ctime' : ℝ) 1) ≤ 1 := by
    rw [div_le_one (by linarith only [hm1])]
    linarith only [hm1]
  have hL4 : 4 * localPropagationRadius C2' ≤ L n :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hLn
  have hL5 : 2 * (Rad + 8 * (1 / (2 * max (Ctime' : ℝ) 1)) / κ) + 2 ≤ L n :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hLn
  have hL6 : (1 : ℝ) ≤ L n := (le_max_right _ _).trans hLn
  have hlast : ((K n).prefixAt (j n).castSucc).time i.succ ≤ (K n).time (j n).castSucc :=
    (((K n).prefixAt (j n).castSucc).time_strictMono.monotone (Fin.le_last _)).trans_eq
      ((K n).prefixAt_time_last _)
  have hvt : (v' : ℝ) < t n := hv.2.trans_le (hlast.trans (hjt n).le)
  have htv0 : 0 ≤ t n - v' := by linarith
  have hRle : (t n - v') * R n ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_left ((show R n ≤ Cg * R n by
      nlinarith only [hCg, hR n]).trans
      (le_max_left (Cg * R n) (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) z)))
      htv0
    exact h3.trans (hcv.trans hc1)
  have hTv : t n - v' ≤ 1 / R n := by
    rw [le_div_iff₀ (hR n)]
    exact hRle
  have hLR : 1 / R n ≤ L n ^ 2 / R n :=
    div_le_div_of_nonneg_right (by nlinarith only [hL6]) (hR n).le
  have haL : (σ n : ℝ) - L n ^ 2 / R n ≤ v' := by
    rw [hσ n]
    linarith only [hTv, hLR]
  have hav' : (aSeed n : ℝ) ≤ v' := hav
  have hRa' : 1 ≤ R n * v' := by
    have := mul_le_mul_of_nonneg_left hav' (hR n).le
    exact (hRa n).trans this
  have hT₀' : T₀ n ≤ (v' : ℝ) := (hT₀ n).trans hav'
  rw [← hRn n] at hz
  obtain ⟨hℓ, hKℓ, hℓr, hKr, hKC, hℓρ, hρL, hnum⟩ := LongTime.cstar_numerics
    (Qb := max (max (((K n).toHistory.event (j n)).incoming.flow.scalar (t n) z / R n) Cg) 1)
    (R := R n) (Rad := Rad) (L := L n) hr hρ hc0 (le_max_right _ _) (hR1 n) hκdef
    (by linarith only [hL4]) (by linarith only [hL5])
  exact EventData.ObservedHistory.stay_cstar_prefix_of_firstExit hC2 hCg (K n) (j n) (hjt n) (htj n)
    (hσ n) (haT n) (hsmall n) (hclock n) (seedTrace n) (ha₀ n) (hpin n) (hsT n) (has n) (y n)
    (yG n) (hyG n) (L n) (hR n) (hgood n) i first hf z hz Btr v' hv.1 hv.2 hav hvs haL hRa' rfl
    rfl hcv hℓ hKℓ hℓr hKr hKC hℓρ hρL hT₀' (records n) (hOld n) (hcan n) (hacc n) (hDm n)
    (fun z'' _ A => hprotC n v' hav hvs z'' A) (hdσ n) hnum x hx


end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
