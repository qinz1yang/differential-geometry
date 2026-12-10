module

public import DifferentialGeometry.Analysis.Estimates.ElementaryBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PointAnchorSeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TruncatedScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalSlabCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GuardedSliceDichotomyTwoSlab
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateSliceDichotomyHamiltonIveyTwoSlabLocal
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

namespace RetainedCoreHistory

theorem hbound_of_slabs_finalT (K : RetainedCoreHistory.{u}) {C : ℝ≥0} {q : ℝ}
    (hfin : K.time (Fin.last K.eventCount) < K.horizon)
    {tK : ℝ} (hslab : ∀ e : Fin K.eventCount,
      (K.toHistory.event e).incoming.DerivativeBoundBefore C q (min (K.time e.succ) tK))
    (hderF : ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).DerivativeBoundBefore C q
      (min K.horizon tK))
    {a t : Icc (0 : ℝ) K.toHistory.horizon} (hat : a ≤ t) (htK : (t : ℝ) < tK)
    {y : (K.toHistory.stageAt t).Carrier}
    (A : BackwardPointTrace K.toHistory (K.toHistory.activeStage a) (K.toHistory.activeStage t)
      (K.toHistory.activeStage_mono hat) y) :
    ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      K.toHistory.time (K.toHistory.activeStage v) < (v : ℝ) → (v : ℝ) < K.toHistory.horizon →
      q < metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
        (A.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
          (K.toHistory.activeStage_mono hvt)) →
      |derivWithin (fun s => metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) s)
        (A.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
          (K.toHistory.activeStage_mono hvt))) (Iic (v : ℝ)) v| ≤
        C * metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
          (A.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
            (K.toHistory.activeStage_mono hvt)) ^ 2 := by
  intro v hav hvt htv hvH hq
  by_cases hlt : K.toHistory.activeStage v < Fin.last K.eventCount
  · obtain ⟨e, he⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hlt)
    have hvlt : (K.toHistory.activeStage v).val < K.eventCount := by
      rw [← he]
      exact e.isLt
    have hnext := K.toHistory.activeStage_before_next v hvlt
    have hfe : (⟨(K.toHistory.activeStage v).val + 1, by omega⟩ : Fin (K.eventCount + 1)) =
        e.succ := by
      apply Fin.ext
      change (K.toHistory.activeStage v).val + 1 = e.succ.val
      rw [Fin.val_succ, ← he, Fin.val_castSucc]
    have hv2 : (v : ℝ) < K.toHistory.time e.succ :=
      hnext.trans_eq (congrArg K.toHistory.time hfe)
    have hgen : ∀ (m : Fin (K.eventCount + 1)) (hm : e.castSucc = m)
        (h1 : K.toHistory.activeStage a ≤ m) (h2 : m ≤ K.toHistory.activeStage t),
        K.toHistory.time m < (v : ℝ) →
        q < metricScalarAt (K.toHistory.stageMetric m v) (A.point m h1 h2) →
        |derivWithin (fun s => metricScalarAt (K.toHistory.stageMetric m s) (A.point m h1 h2))
            (Iic (v : ℝ)) v| ≤
          C * metricScalarAt (K.toHistory.stageMetric m v) (A.point m h1 h2) ^ 2 := by
      intro m hm h1 h2 htm hqm
      subst hm
      simp only [EventData.ObservedHistory.stageMetric_castSucc_apply] at hqm ⊢
      exact hslab e _ v ⟨htm, lt_min hv2 (lt_of_le_of_lt hvt htK)⟩ hqm
    exact hgen _ he _ _ htv hq
  · have hm : K.toHistory.activeStage v = Fin.last K.eventCount :=
      le_antisymm (Fin.le_last _) (not_lt.mp hlt)
    have hgen : ∀ (m : Fin (K.eventCount + 1)) (hm : m = Fin.last K.eventCount)
        (h1 : K.toHistory.activeStage a ≤ m) (h2 : m ≤ K.toHistory.activeStage t),
        K.toHistory.time m < (v : ℝ) →
        q < metricScalarAt (K.toHistory.stageMetric m v) (A.point m h1 h2) →
        |derivWithin (fun s => metricScalarAt (K.toHistory.stageMetric m s) (A.point m h1 h2))
            (Iic (v : ℝ)) v| ≤
          C * metricScalarAt (K.toHistory.stageMetric m v) (A.point m h1 h2) ^ 2 := by
      intro m hm h1 h2 htm hqm
      subst hm
      simp only [K.stageMetric_last_restrict hfin] at hqm ⊢
      exact hderF _ v ⟨htm, lt_min hvH (lt_of_le_of_lt hvt htK)⟩ hqm
    exact hgen _ hm _ _ htv hq

theorem slabDeriv {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (hC2 : 0 ≤ C2') (hCg : 1 ≤ Cg) (K : RetainedCoreHistory.{u})
    (hfin : K.time (Fin.last K.eventCount) < K.horizon)
    {Tn aSeed σ : Icc (0 : ℝ) K.toHistory.horizon} (haT : aSeed ≤ Tn) (hsT : σ ≤ Tn)
    (has : aSeed ≤ σ) {pT : (K.toHistory.stageAt Tn).Carrier}
    (seedTrace : BackwardPointTrace K.toHistory (K.toHistory.activeStage aSeed)
      (K.toHistory.activeStage Tn) (K.toHistory.activeStage_mono haT) pT)
    (y : (K.toHistory.stageAt σ).Carrier) {R L : ℝ} (hR1 : 1 ≤ R)
    (hgood : ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (K.toHistory.stageAt v).Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
            (seedTrace.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
              (K.toHistory.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
              (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
                (K.toHistory.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v) z →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    {Q Nn T₀ : ℝ} {p : CutoffParameters}
    (recordsK : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ →
      GeometricCutoffRecord K.toHistory i p)
    (hcanK : ∀ i hi b, ((recordsK i hi).static b).hasCanonicalWindow)
    (hncK : ∀ (e : Fin K.eventCount) (he : T₀ ≤ K.time e.succ)
      (w : (K.toHistory.stage e.succ).Carrier),
      (∀ b, metricScalarAt (K.toHistory.event e).outputMetric w <
        ((recordsK e he).static b).neck.scale / 2) →
      ¬ ∃ (b : (K.toHistory.event e).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
        w = ((recordsK e he).static b).window x ∧ ‖x.val‖ < p.modelRadius)
    (hacc : p.modelAccuracy ≤ 1 / 2) (hDm : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < p.modelRadius)
    (hN9 : 9 ≤ Nn)
    (hscaleK : ∀ i hi b, Nn * max Nn Q ≤ ((recordsK i hi).static b).neck.scale)
    {tK : ℝ} (hslabK : ∀ e : Fin K.eventCount,
      (K.toHistory.event e).incoming.DerivativeBoundBefore Ctime' Q (min (K.time e.succ) tK))
    (hderF : ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).DerivativeBoundBefore Ctime' Q
      (min K.horizon tK))
    {rX : ℝ} (hrX : 0 < rX) (hr6 : 6 / rX ^ 2 + 1 ≤ Nn)
    (hsmall : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature K.toHistory Tn pT rX)
    (hclock : (aSeed : ℝ) = (Tn : ℝ) - rX ^ 2)
    {aP : ℝ} (haP : 0 ≤ aP)
    (hpin : ∀ (s : Icc (0 : ℝ) K.toHistory.horizon) (x : (K.toHistory.stageAt s).Carrier),
      InFixedHamiltonIveyRegion (K.toHistory.stageMetric (K.toHistory.activeStage s) s) (aP + s) x)
    {T₀X : ℝ}
    (hOldX : ∀ e : Fin K.eventCount, T₀X ≤ K.toHistory.time e.succ →
      (K.toHistory.event e).old = (K.toHistory.event e).transition.trace.retainedCore)
    (hdfin : riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
        (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
          (K.toHistory.activeStage_mono hsT)) y ≠ ⊤)
    {D : ℝ}
    (hLρ : 8 * localPropagationRadius C2' ≤ L)
    (hLc : 4 * (D + 8 * (1 / (2 * max (Ctime' : ℝ) 1)) /
        min (min (rX / 50) (localPropagationRadius C2' / 2))
          (min 1 (1 / (2 * Real.sqrt 3 * (9 + 2 * Real.exp 4))))) + 4 ≤ L)
    (hL2 : 2 ≤ L)
    {v : ℝ} (hv1 : K.time (Fin.last K.eventCount) < v) (hv2 : v < K.horizon) (hvσ : v ≤ σ)
    (hvtK : v < tK)
    (hwinJ : ∀ s : ℝ, v - (L / 2) ^ 2 / R ≤ s → (σ : ℝ) - L ^ 2 / R ≤ s)
    (h1 : K.toHistory.activeStage aSeed ≤ Fin.last K.eventCount)
    (h2 : Fin.last K.eventCount ≤ K.toHistory.activeStage Tn)
    (w z : (K.stage (Fin.last K.eventCount)).Carrier)
    (hwseed : riemannianEDistOf
        (((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.metric v)
        (seedTrace.point (Fin.last K.eventCount) h1 h2) w ≤
      riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y +
        ENNReal.ofReal (L / 2 / Real.sqrt R))
    (hz : z ∈ riemannianBallOf
      (((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.metric v) w
      (D / Real.sqrt R))
    (i : Fin K.eventCount) (first : Fin (K.eventCount + 1)) (hf : first ≤ i.castSucc)
    (Btr : BackwardPointTrace K.toHistory first (Fin.last K.eventCount)
      (hf.trans (Fin.castSucc_lt_last i).le) z)
    (v' : ℝ) (hv' : v' ∈ Ioo (K.time i.castSucc) (K.time i.succ))
    (hav' : (aSeed : ℝ) ≤ v') (hLτ : (σ : ℝ) - L ^ 2 / R ≤ v') (hT₀v : T₀ ≤ v')
    (hT₀Xv : T₀X ≤ v') (hRa : 1 ≤ R * v')
    (hg : (v - v') * max (Cg * R)
        (((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar v z) ≤
      1 / (2 * max (Ctime' : ℝ) 1))
    (hRx : Cg * R < (K.toHistory.event i).incoming.flow.scalar v'
      (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le)) :
    |derivWithin (fun s => (K.toHistory.event i).incoming.flow.scalar s
        (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le)) (Iic v') v'| ≤
      Ctime' * (K.toHistory.event i).incoming.flow.scalar v'
        (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le) ^ 2 := by
  obtain ⟨κs, hκdef⟩ : ∃ κs : ℝ, κs = min (min (rX / 50) (localPropagationRadius C2' / 2))
      (min 1 (1 / (2 * Real.sqrt 3 * (9 + 2 * Real.exp 4)))) := ⟨_, rfl⟩
  rw [← hκdef] at hLc
  have hρ : 0 < localPropagationRadius C2' := localPropagationRadius_pos hC2
  have hR : 0 < R := lt_of_lt_of_le one_pos hR1
  have hm1 : (1 : ℝ) ≤ max (Ctime' : ℝ) 1 := le_max_right _ _
  have hc0 : (0 : ℝ) ≤ 1 / (2 * max (Ctime' : ℝ) 1) := by positivity
  have hc1 : 1 / (2 * max (Ctime' : ℝ) 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hCc : (Ctime' : ℝ) * (1 / (2 * max (Ctime' : ℝ) 1)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [le_max_left (Ctime' : ℝ) 1]
  have hL0 : 0 ≤ L := by linarith
  have hv'v : v' < v := hv'.2.trans_le
    ((K.toHistory.time_strictMono.monotone (Fin.le_last i.succ)).trans hv1.le)
  have htv0 : 0 ≤ v - v' := sub_nonneg.mpr hv'v.le
  have h0 : (0 : ℝ) ≤ v' := (K.toHistory.time_nonneg _).trans hv'.1.le
  have h0v : (0 : ℝ) ≤ v := h0.trans hv'v.le
  have hRle : (v - v') * R ≤ 1 / (2 * max (Ctime' : ℝ) 1) := by
    have h3 := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hR.le hCg).trans
      (le_max_left (Cg * R)
        (((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar v z))) htv0
    exact h3.trans hg
  have hTv : v - v' ≤ 1 / R := by
    rw [le_div_iff₀ hR]
    exact hRle.trans hc1
  have hNQ1 : Nn ≤ max Nn Q := le_max_left _ _
  have hQ0 : 0 < max Nn Q := lt_of_lt_of_le (by linarith) hNQ1
  have hslabQ : ∀ e : Fin K.eventCount, (K.toHistory.event e).incoming.DerivativeBoundBefore
      Ctime' (max Nn Q) (min (K.time e.succ) tK) := fun e =>
    _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.derivativeBoundBefore_of_threshold_le _ (le_max_right _ _)
      (hslabK e)
  have hderQ : ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).DerivativeBoundBefore
      Ctime' (max Nn Q) (min K.horizon tK) :=
    _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.derivativeBoundBefore_of_threshold_le _ (le_max_right _ _)
      hderF
  by_cases hA : max Nn Q < (K.toHistory.event i).incoming.flow.scalar v'
      (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le)
  · exact hslabQ i _ v' ⟨hv'.1, lt_min hv'.2 (hv'v.trans hvtK)⟩ hA
  push Not at hA
  let vJ : Icc (0 : ℝ) K.toHistory.horizon := ⟨v, h0v, hvσ.trans σ.2.2⟩
  let vI : Icc (0 : ℝ) K.toHistory.horizon := ⟨v', h0, (hv'v.le.trans hvσ).trans σ.2.2⟩
  have hvJσ : vJ ≤ σ := hvσ
  have hvJT : vJ ≤ Tn := hvJσ.trans hsT
  have hvIJ : vI ≤ vJ := hv'v.le
  have hvIa : aSeed ≤ vI := hav'
  have hvJa : aSeed ≤ vJ := hvIa.trans hvIJ
  have hactJ : K.toHistory.activeStage vJ = Fin.last K.eventCount :=
    K.toHistory.activeStage_eq_last_of_time_last_le vJ hv1.le
  have hactI : K.toHistory.activeStage vI = i.castSucc :=
    K.toHistory.activeStage_eq_castSucc i vI hv'.1.le hv'.2
  let z' : (K.toHistory.stageAt vJ).Carrier :=
    cast (congrArg (fun m => (K.stage m).Carrier) hactJ.symm) z
  have hz' : HEq z' z := cast_heq _ _
  have hfn : first ≤ K.toHistory.activeStage vI := by rw [hactI]; exact hf
  have hnl : K.toHistory.activeStage vI ≤ Fin.last K.eventCount := Fin.le_last _
  let B2 := Btr.restrictFirst hfn hnl
  obtain ⟨A, hA'⟩ := LongTime.exists_trace_transport (K.toHistory.activeStage_mono hvIJ) z'
    hactJ.symm hz'.symm B2
  have hAx : HEq (A.point (K.toHistory.activeStage vI) le_rfl (K.toHistory.activeStage_mono hvIJ))
      (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le) := by
    have e1 := hA' (K.toHistory.activeStage vI) le_rfl hnl (K.toHistory.activeStage_mono hvIJ)
    rw [e1]
    exact DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq Btr hactI _ _ _ _
  have hscJ : metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage vJ) vJ) z' =
      ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar v z :=
    K.scalar_stage_eq_last hfin hactJ (vJ : ℝ) z' z hz'
  by_cases hB : 2 * max Nn Q <
      ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar v z
  · exfalso
    have hRz : (v - v') * ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar v z
        ≤ 1 / (2 * max (Ctime' : ℝ) 1) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) htv0).trans hg
    have htime : (Ctime' : ℝ) *
        metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage vJ) vJ) z' *
          ((vJ : ℝ) - vI) ≤ 1 / 2 := by
      rw [hscJ]
      change (Ctime' : ℝ) * _ * (v - v') ≤ 1 / 2
      have h1' := mul_le_mul_of_nonneg_left hRz Ctime'.coe_nonneg
      nlinarith only [h1', hCc]
    have hlow := BackwardPointTrace.scalar_gt_of_time_local_derivative_control hvIJ A hQ0
      (K.hbound_of_slabs_finalT hfin hslabQ hderQ hvIJ hvtK A) (by rw [hscJ]; exact hB) htime vI
      le_rfl hvIJ
    have hsc2 := K.scalar_of_incoming i hactI.symm (vI : ℝ)
      (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le) _ hAx
    rw [hsc2] at hlow
    exact absurd hlow (not_lt.mpr hA)
  push Not at hB
  obtain ⟨Qb, hQbdef⟩ : ∃ Qb : ℝ, Qb = max (max
      (((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar v z / R) Cg) 1 :=
    ⟨_, rfl⟩
  obtain ⟨Tt, hTdef⟩ : ∃ Tt : ℝ, Tt = 1 / (2 * max (Ctime' : ℝ) 1) / Qb := ⟨_, rfl⟩
  have hQb1 : (1 : ℝ) ≤ Qb := by rw [hQbdef]; exact le_max_right _ _
  have hQbpos : 0 < Qb := by linarith
  have hQbM : Qb * R ≤
      max (Cg * R) (((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar v z) := by
    have hCgR : R ≤ Cg * R := le_mul_of_one_le_left hR.le hCg
    have hle : Qb ≤ max (Cg * R)
        (((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar v z) / R := by
      rw [hQbdef]
      refine max_le (max_le ?_ ?_) ?_
      · exact div_le_div_of_nonneg_right (le_max_right _ _) hR.le
      · rw [le_div_iff₀ hR]
        exact le_max_left _ _
      · rw [le_div_iff₀ hR, one_mul]
        exact hCgR.trans (le_max_left _ _)
    calc Qb * R ≤ max (Cg * R)
          (((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar v z) / R * R :=
        mul_le_mul_of_nonneg_right hle hR.le
      _ = _ := div_mul_cancel₀ _ hR.ne'
  have hQbQ : Qb * R ≤ 2 * max Nn Q :=
    hQbM.trans (max_le (by linarith only [hRx, hA, hQ0]) hB)
  have hdepth : (vJ : ℝ) - vI ≤ Tt / R := by
    change v - v' ≤ Tt / R
    rw [hTdef, div_div, le_div_iff₀ (mul_pos hQbpos hR)]
    calc (v - v') * (Qb * R) ≤ (v - v') * max (Cg * R)
          (((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar v z) :=
        mul_le_mul_of_nonneg_left hQbM htv0
      _ ≤ _ := hg
  have hstep : 2 * (Ctime' : ℝ) * Qb * Tt ≤ 1 := by
    have hT : 2 * (Ctime' : ℝ) * Qb * Tt = (Ctime' : ℝ) / max (Ctime' : ℝ) 1 := by
      rw [hTdef]
      field_simp
    rw [hT, div_le_one (by linarith)]
    exact le_max_left _ _
  have hQb : max (max (((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar v z /
      R) Cg) 1 ≤ Qb := le_of_eq hQbdef.symm
  have hzc : metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage vJ) vJ) z' ≤
      ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.scalar v z / R * R := by
    rw [hscJ, div_mul_cancel₀ _ hR.ne']
  have hscale' : ∀ (e : Fin K.eventCount) (he : T₀ ≤ K.time e.succ) b,
      (vI : ℝ) < K.toHistory.time e.succ →
      2 * max (3 / rX ^ 2) (2 * (Qb * R)) < ((recordsK e he).static b).neck.scale := by
    intro e he b' _
    have hS := hscaleK e he b'
    have h8 : 8 * max Nn Q < Nn * max Nn Q := by nlinarith only [hN9, hQ0]
    have hn1 : (1 : ℝ) ≤ max Nn Q := le_trans (by linarith only [hN9]) hNQ1
    have hnQ : Nn ≤ Nn * max Nn Q := le_mul_of_one_le_right (by linarith only [hN9]) hn1
    have h6 : 6 / rX ^ 2 < Nn * max Nn Q := by linarith only [hnQ, hr6]
    have h63 : 2 * (3 / rX ^ 2) = 6 / rX ^ 2 := by ring
    have hmx : max (3 / rX ^ 2) (2 * (Qb * R)) < ((recordsK e he).static b').neck.scale / 2 :=
      max_lt (by linarith only [h6, hS, h63]) (by linarith only [hQbQ, h8, hS])
    linarith only [hmx]
  have hRa' : 1 ≤ R * vI := hRa
  have haL : (vJ : ℝ) - (L / 2) ^ 2 / R ≤ vI := by
    have h1L : 1 / R ≤ (L / 2) ^ 2 / R :=
      div_le_div_of_nonneg_right (by nlinarith only [hL2]) hR.le
    change v - (L / 2) ^ 2 / R ≤ v'
    linarith only [h1L, hTv]
  let w' : (K.toHistory.stageAt vJ).Carrier :=
    cast (congrArg (fun m => (K.stage m).Carrier) hactJ.symm) w
  have hww : HEq w' w := cast_heq _ _
  have hsJ := DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq seedTrace hactJ (K.toHistory.activeStage_mono hvJa)
    (K.toHistory.activeStage_mono hvJT) h1 h2
  have hwJ : riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage vJ) vJ)
        (seedTrace.point (K.toHistory.activeStage vJ)
          (K.toHistory.activeStage_mono hvJa) (K.toHistory.activeStage_mono hvJT)) w' ≤
      riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y +
        ENNReal.ofReal (L / 2 / Real.sqrt R) :=
    (K.edist_stage_eq_last hfin hactJ (vJ : ℝ) _ w' _ w hsJ hww).trans_le hwseed
  have hc' : 0 ≤ L / 2 / Real.sqrt R :=
    div_nonneg (div_nonneg hL0 (by norm_num)) (Real.sqrt_nonneg _)
  have hbud : riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage vJ) vJ)
        (seedTrace.point (K.toHistory.activeStage vJ)
          (K.toHistory.activeStage_mono hvJa) (K.toHistory.activeStage_mono hvJT)) w' +
        ENNReal.ofReal (L / 2 / Real.sqrt R) ≤
      riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y +
        ENNReal.ofReal (L / Real.sqrt R) := by
    refine (add_le_add hwJ le_rfl).trans_eq ?_
    rw [add_assoc, ← ENNReal.ofReal_add hc' hc']
    congr 2
    ring
  have hdw := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hdfin, ENNReal.ofReal_ne_top⟩) hwJ
  have hzy : z' ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage vJ) vJ) w'
      (D / Real.sqrt R) := by
    change riemannianEDistOf _ w' z' < _
    rw [K.edist_stage_eq_last hfin hactJ (vJ : ℝ) w' z' w z hww hz']
    exact hz
  obtain ⟨hℓ, hKℓ, hℓr, hKr, hKC, hℓρ, hρL, hnum⟩ := LongTime.cstar_numerics (Qb := Qb) (R := R)
    (Rad := D) (L := L / 2) hrX hρ hc0 hQb1 hR1 hκdef (by linarith only [hLρ])
    (by linarith only [hLc])
  have hTeq : Tt / R = 1 / (2 * max (Ctime' : ℝ) 1) / Qb / R := by rw [hTdef]
  rw [← hTeq] at hnum
  have hgood' : ∀ (v'' : Icc (0 : ℝ) K.toHistory.horizon) (hav'' : aSeed ≤ v'') (hvs'' : v'' ≤ vJ),
      (vJ : ℝ) - (L / 2) ^ 2 / R ≤ (v'' : ℝ) →
      ∀ z'' : (K.toHistory.stageAt v'').Carrier,
        riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage v'') v'')
            (seedTrace.point (K.toHistory.activeStage v'') (K.toHistory.activeStage_mono hav'')
              (K.toHistory.activeStage_mono (hvs''.trans hvJT))) z'' ≤
          riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage vJ) vJ)
              (seedTrace.point (K.toHistory.activeStage vJ) (K.toHistory.activeStage_mono hvJa)
                (K.toHistory.activeStage_mono hvJT)) w' +
            ENNReal.ofReal (L / 2 / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v'') v'') z'' →
        K.toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v'' z'' :=
    fun v'' hav'' hvs'' hw'' z'' hd'' hR'' => hgood v'' hav'' (hvs''.trans hvJσ)
      (hwinJ _ hw'') z'' (hd''.trans hbud) hR''
  let rec' : ∀ e : Fin K.eventCount, (vI : ℝ) ≤ K.toHistory.time e.succ →
      GeometricCutoffRecord K.toHistory e p := fun e he => recordsK e (hT₀v.trans he)
  have hOld' : ∀ e : Fin K.eventCount, (vI : ℝ) ≤ K.toHistory.time e.succ →
      (K.toHistory.event e).old = (K.toHistory.event e).transition.trace.retainedCore :=
    fun e he => hOldX e (hT₀Xv.trans he)
  have hcan' : ∀ (e : Fin K.eventCount) (he : (vI : ℝ) ≤ K.toHistory.time e.succ) b,
      ((rec' e he).static b).hasCanonicalWindow := fun e he b => hcanK e (hT₀v.trans he) b
  have hprot := EventData.ObservedHistory.hprotC_top_of_ceiling K haT hsmall hclock seedTrace hvJT hvJa
    w' (L / 2) hR (by linarith only [hL0]) hgood' hQb hstep hvIa hvIJ haL hdepth hzc A rec' hDm
    (fun e he w'' hw'' => hncK e (hT₀v.trans he) w'' hw'')
    (fun e he b hve => hscale' e (hT₀v.trans he) b hve)
  have hstop := EventData.ObservedHistory.hstop hC2 K haT hsmall hclock seedTrace haP hpin hvJT
    hvJa w' (L / 2) hR hgood' hQb hstep hvIa hvIJ hv2 haL hdepth hRa' hzc A hℓ hKℓ hℓr hKr hKC
    hℓρ hρL le_rfl rec' hOld' hcan' hacc hDm hprot hzy hdw hnum vI le_rfl hvIJ
  have h1I : K.toHistory.activeStage aSeed ≤ i.castSucc :=
    hactI ▸ K.toHistory.activeStage_mono hvIa
  have h2I : i.castSucc ≤ K.toHistory.activeStage Tn := (Fin.castSucc_lt_last i).le.trans h2
  have hseedI := DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq seedTrace hactI (K.toHistory.activeStage_mono hvIa)
    (K.toHistory.activeStage_mono (hvIJ.trans hvJT)) h1I h2I
  have e := LongTime.Local.edist_stage_eq (H := K.toHistory) i hactI (vI : ℝ)
    (seedTrace.point (K.toHistory.activeStage vI) (K.toHistory.activeStage_mono hvIa)
      (K.toHistory.activeStage_mono (hvIJ.trans hvJT)))
    (A.point (K.toHistory.activeStage vI) le_rfl (K.toHistory.activeStage_mono hvIJ))
    (seedTrace.point i.castSucc h1I h2I) (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le)
    hseedI hAx
  have hstay : riemannianEDistOf ((K.toHistory.event i).incoming.flow.metric v')
        (seedTrace.point i.castSucc h1I h2I)
        (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le) ≤
      riemannianEDistOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ)
          (seedTrace.point (K.toHistory.activeStage σ) (K.toHistory.activeStage_mono has)
            (K.toHistory.activeStage_mono hsT)) y +
        ENNReal.ofReal (L / Real.sqrt R) :=
    (le_of_eq e.symm).trans (hstop.trans hbud)
  exact K.toHistory.scalar_deriv_le_of_good_slab haT hsT has seedTrace y R L hgood i v' hv'.1 hv'.2
    hav' (hv'v.le.trans hvσ) hLτ _ _ _ hstay hRx.le

end RetainedCoreHistory

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.terminal_slab_scalar_control_of_guarded_selection {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg
    : ℝ}
    (hC2 : 0 ≤ C2')
    {κ Aκ : ℝ} {K : ℕ → RetainedCoreHistory.{u}}
    (hfin : ∀ n, (K n).time (Fin.last (K n).eventCount) < (K n).horizon)
    {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    (hG : ∀ n, G n = ((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl)
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier) (R L r ρV : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hL : Tendsto L atTop atTop)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
      (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((K n).toHistory.stageAt v).Carrier,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedTrace n).point ((K n).toHistory.activeStage v) ((K n).toHistory.activeStage_mono
              hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n)) ((K
                n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) z
          →
        (K n).toHistory.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hroom : ∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (hdistσ : ∀ᶠ n in atTop,
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono
            (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (Aκ * r n))
    (hκRF : ∀ᶠ n in atTop, ∀ (c : ((K n).toHistory.stage (Fin.last (K
      n).toHistory.eventCount)).Carrier)
      (U : Set ((K n).toHistory.stage (Fin.last (K n).toHistory.eventCount)).Carrier) (a t ρU : ℝ),
      (Tn n : ℝ) - r n ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
      (∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (K n).toHistory.time (Fin.last (K n).toHistory.eventCount) < τ → (τ : ℝ) < (K
          n).toHistory.horizon →
        ∀ z ∈ U, ∀ zz cc : ((K n).toHistory.stageAt τ).Carrier, HEq zz z → HEq cc c →
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ) cc zz <
            ENNReal.ofReal ρU) →
      (∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (K n).toHistory.time (Fin.last (K n).toHistory.eventCount) < τ → (τ : ℝ) < (K
          n).toHistory.horizon →
        ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((K n).toHistory.stageAt τ).Carrier, HEq cc c
          →
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
              ((seedTrace n).point ((K n).toHistory.activeStage τ) ((K n).toHistory.activeStage_mono
                hav)
                ((K n).toHistory.activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
            ENNReal.ofReal (Aκ * r n)) →
      ∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (K n).toHistory.time (Fin.last (K n).toHistory.eventCount) < τ → (τ : ℝ) < (K
          n).toHistory.horizon →
        ∀ z ∈ U, ∀ zz : ((K n).toHistory.stageAt τ).Carrier, HEq zz z →
        ∀ b : ℝ, 0 < b → b ≤ ρV n → (K n).toHistory.isParabolicallyRmControlledBall τ zz b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((K n).toHistory.stageAt τ).Carrier
              ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
              (riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ) zz
                b))
    (hCg : 1 ≤ Cg) (hRn1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
    {rX : ℝ} (hrX : 0 < rX)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) rX)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - rX ^ 2)
    (aP : ℕ → ℝ) (haP : ∀ n, 0 ≤ aP n)
    (hpin : ∀ n (s : Icc (0 : ℝ) (K n).toHistory.horizon)
      (x : ((K n).toHistory.stageAt s).Carrier),
      InFixedHamiltonIveyRegion ((K n).toHistory.stageMetric ((K n).toHistory.activeStage s) s)
        (aP n + s) x)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    {Q T₀ tK : ℕ → ℝ} {p : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n)}
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hacc : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (p n).modelOrder)
    (hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
      ((recordsK n i hi).static b).neck.scale)
    (hslabK : ∀ n (j₀ : Fin (K n).eventCount),
      ((K n).toHistory.event j₀).incoming.DerivativeBoundBefore Ctime' (Q n)
        (min ((K n).time j₀.succ) (tK n)))
    (hderF : ∀ n, (G n).DerivativeBoundBefore Ctime' (Q n) (min (K n).horizon (tK n)))
    (hTnK : ∀ n, (Tn n : ℝ) ≤ tK n)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - B / R n)
    (T₀X : ℕ → ℝ) (hT₀X : ∀ n, T₀X n ≤ aSeed n)
    (hOldX : ∀ n (e : Fin (K n).eventCount), T₀X n ≤ (K n).toHistory.time e.succ →
      ((K n).toHistory.event e).old = ((K n).toHistory.event e).transition.trace.retainedCore)
    :
    ∀ Rad B σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n) (2 * Dw / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ (v : ℝ), (K n).time (Fin.last (K n).eventCount) < v →
        v < (K n).horizon → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ
        n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : (Fin.last (K n).eventCount) ≤ (K n).toHistory.activeStage (σ n))
        (tr : BackwardPointTrace (K n).toHistory (Fin.last (K n).eventCount) ((K
          n).toHistory.activeStage (σ n)) hjσ x₁),
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ (Fin.last (K n).eventCount))
        (h2 : (Fin.last (K n).eventCount) ≤ (K n).toHistory.activeStage (Tn n)) (w : ((K
          n).toHistory.stage (Fin.last (K n).eventCount)).Carrier),
        riemannianEDistOf ((G n).flow.metric v)
            ((seedTrace n).point (Fin.last (K n).eventCount) h1 h2) w ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n)) ((K
                n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal ((L n / 4 + Dd) / Real.sqrt (R n)) →
        riemannianEDistOf ((G n).flow.metric v)
            (tr.point (Fin.last (K n).eventCount) le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R
              n)) →
        R n ≤ (G n).flow.scalar v w →
          (∀ x ∈ riemannianBallOf ((G n).flow.metric v) w
                (Rad / Real.sqrt ((G n).flow.scalar v w)),
            Cg * R n < (G n).flow.scalar v x →
            ∃ W : SpatialCanonicalWitness ((G n).flow.metric v)
              eps C1' C2' x, W.capTubeHasNeckChart eps) ∧
          (∀ x ∈ riemannianBallOf ((G n).flow.metric v) w
                (Rad / Real.sqrt ((G n).flow.scalar v w)),
            ∀ v' ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) v,
            v - B / (G n).flow.scalar v w ≤ v' →
            Cg * R n < (G n).flow.scalar v' x →
            (v - v') * max (Cg * R n) ((G n).flow.scalar v x) ≤
              1 / (2 * max (Ctime' : ℝ) 1) →
            ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
              |Evolution.Curvature.scalarDifferential (G n).flow v' x ξ| ≤
                (C2'.toNNReal : ℝ) * (G n).flow.scalar v' x *
                  Real.sqrt ((G n).flow.scalar v' x) *
                  Real.sqrt (((G n).flow.metric v').inner x ξ ξ)) ∧
          (∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon),
            v - B / (G n).flow.scalar v w ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
            (K n).time (Fin.last (K n).eventCount) < τ → (τ : ℝ) < (K n).horizon →
            ∀ z ∈ riemannianBallOf ((G n).flow.metric v) w
                  (Rad / Real.sqrt ((G n).flow.scalar v w)),
            (v - τ) * max (Cg * R n) ((G n).flow.scalar v z) ≤
              1 / (2 * max (Ctime' : ℝ) 1) →
            ∀ zz : ((K n).toHistory.stageAt τ).Carrier, HEq zz z →
            ∀ b : ℝ, 0 < b → b ≤ ρV n → (K n).toHistory.isParabolicallyRmControlledBall τ zz b →
              ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((K n).toHistory.stageAt τ).Carrier
                  ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
                  (riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
                    zz b)) ∧
          (∀ x ∈ riemannianBallOf ((G n).flow.metric v) w
                (Rad / Real.sqrt ((G n).flow.scalar v w)),
            ∀ v' ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) v,
            v - B / (G n).flow.scalar v w ≤ v' →
            Cg * R n < (G n).flow.scalar v' x →
            (v - v') * max (Cg * R n) ((G n).flow.scalar v x) ≤
              1 / (2 * max (Ctime' : ℝ) 1) →
            |derivWithin (fun s => (G n).flow.scalar s x) (Iic v') v'| ≤
              Ctime' * (G n).flow.scalar v' x ^ 2) ∧
          (∀ (i : Fin (K n).eventCount) (first : Fin ((K n).eventCount + 1))
              (hf : first ≤ i.castSucc),
            ∀ z ∈ riemannianBallOf ((G n).flow.metric v) w
                (Rad / Real.sqrt ((G n).flow.scalar v w)),
            ∀ Btr : BackwardPointTrace (K n).toHistory first (Fin.last (K n).eventCount)
              (hf.trans (Fin.castSucc_lt_last i).le) z,
            ∀ v' ∈ Ioo ((K n).time i.castSucc) ((K n).time i.succ),
            v - B / (G n).flow.scalar v w ≤ v' →
            (v - v') * max (Cg * R n) ((G n).flow.scalar v z) ≤
              1 / (2 * max (Ctime' : ℝ) 1) →
            Cg * R n < ((K n).toHistory.event i).incoming.flow.scalar v'
              (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le) →
            |derivWithin (fun s => ((K n).toHistory.event i).incoming.flow.scalar s
                (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le)) (Iic v') v'| ≤
              Ctime' * ((K n).toHistory.event i).incoming.flow.scalar v'
                (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le) ^ 2) := by
  obtain ⟨ε₀, hε₀, hnc0⟩ := LongTime.exists_hnc_of_records.{u}
  intro Rad B σ₁ σ₂ h12 hσ₂ φ hφ Dw Dd T Kc hDw hDd hT hKc htr
  obtain ⟨Cc, hCcdef⟩ : ∃ Cc : ℝ, Cc = max (max 1 (6 * Cg))
      (2 * Cg / localPropagationRadius C2' ^ 2) := ⟨_, rfl⟩
  obtain ⟨MC, hMCdef⟩ : ∃ MC : ℝ,
      MC = max 1 (2 * Real.sqrt 3 * (Cc / 2 + max Cc (2 * Real.exp 4))) := ⟨_, rfl⟩
  obtain ⟨ρg, hρgdef⟩ : ∃ ρg : ℝ, ρg = localPropagationRadius C2' / Real.sqrt (2 * Cg) :=
    ⟨_, rfl⟩
  have hρ : 0 < localPropagationRadius C2' := localPropagationRadius_pos hC2
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hRt : Tendsto R atTop atTop := tendsto_atTop_mono hRn1 hnat
  have hm1 : (1 : ℝ) ≤ max (Ctime' : ℝ) 1 := le_max_right _ _
  have hc1 : 1 / (2 * max (Ctime' : ℝ) 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hX1 : (1 : ℝ) ≤ max B 0 - σ₁ + 1 := by
    have := le_max_right B 0
    linarith
  filter_upwards [Filter.Eventually.filter_mono hφt (hRt.eventually_ge_atTop (2500 * MC / rX ^ 2)),
    Filter.Eventually.filter_mono hφt (hL.eventually_ge_atTop
      (4 * (Dd + max Rad 0 + ρg) + 4 * (2 + 16 * Real.sqrt MC) + 4)),
    Filter.Eventually.filter_mono hφt
      (hL.eventually_ge_atTop (max (2 * max Rad 0) (max B 0 - σ₁ + 1))),
    Filter.Eventually.filter_mono hφt (hwin (max B 0 - σ₁ + 1) (by linarith)),
    Filter.Eventually.filter_mono hφt hκRF, Filter.Eventually.filter_mono hφt hdistσ,
    Filter.Eventually.filter_mono hφt (hT₀ (max B 0 - σ₁ + 1)),
    Filter.Eventually.filter_mono hφt (hnat.eventually_ge_atTop 9),
    Filter.Eventually.filter_mono hφt (hnat.eventually_ge_atTop (6 / rX ^ 2 + 1)),
    Filter.Eventually.filter_mono hφt (hnat.eventually_gt_atTop (DifferentialGeometry.Geometry.Neck.transitionEnd + 10)),
    Filter.Eventually.filter_mono hφt (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (ge_mem_nhds (lt_min hε₀ (by norm_num : (0 : ℝ) < 1 / 2)))),
    Filter.Eventually.filter_mono hφt (hL.eventually_ge_atTop (max (max
      (8 * localPropagationRadius C2')
      (4 * (max Rad 0 + 8 * (1 / (2 * max (Ctime' : ℝ) 1)) /
        min (min (rX / 50) (localPropagationRadius C2' / 2))
          (min 1 (1 / (2 * Real.sqrt 3 * (9 + 2 * Real.exp 4))))) + 4)) 2))]
    with n hRbig hLbig hLn hwn hκn hdσ hT₀n h9 hr6 hTEn hacn hLX2
  intro v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w hwseed hwnear hRw
  rw [hG n] at hwseed hwnear hRw ⊢
  have hRn := hR n
  have hLX : max B 0 - σ₁ + 1 ≤ L n := (le_max_right _ _).trans hLn
  have hL0 : 0 ≤ L n := by linarith
  have hRad : 2 * max Rad 0 ≤ L n := (le_max_left _ _).trans hLn
  have hvσ : v ≤ (σ n : ℝ) := by
    have : σ₂ / R n < 0 := div_neg_of_neg_of_pos hσ₂ hRn
    linarith
  have hvtK : v < tK n := by
    have : σ₂ / R n < 0 := div_neg_of_neg_of_pos hσ₂ hRn
    have h2 : (σ n : ℝ) ≤ Tn n := hsT n
    linarith [hTnK n]
  have hwinB : ∀ τ : ℝ, v - B / (((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
    le_rfl).flow.scalar v w ≤ τ →
      (aSeed n : ℝ) ≤ τ ∧ (σ n : ℝ) - L n ^ 2 / R n ≤ τ := fun τ hτ => by
    obtain ⟨e1, e2⟩ := LongTime.Local.window hRn hRw hvσ1 hτ le_rfl hX1 hLX
    exact ⟨hwn.trans e1, e2⟩
  have hwin0 : (aSeed n : ℝ) ≤ v ∧ (σ n : ℝ) - L n ^ 2 / R n ≤ v := by
    have hX0 : max 0 0 - σ₁ + 1 ≤ max B 0 - σ₁ + 1 := by
      rw [max_self]
      linarith [le_max_right B 0]
    obtain ⟨e1, e2⟩ := LongTime.Local.window (B := 0) (τ := v) hRn hRw hvσ1 (by simp) hX0 hX1 hLX
    exact ⟨hwn.trans e1, e2⟩
  have hCg0 : 0 < Cg := lt_of_lt_of_le one_pos hCg
  have hsR : 0 < Real.sqrt (R n) := Real.sqrt_pos.2 hRn
  have hρg0 : 0 ≤ ρg := by rw [hρgdef]; positivity
  have hβ0 : 0 ≤ 1 / (2 * max (Ctime' : ℝ) 1) / Cg := by positivity
  have hβ1 : 1 / (2 * max (Ctime' : ℝ) 1) / Cg ≤ 1 := by
    rw [div_le_one hCg0]
    exact hc1.trans hCg
  have hMC1 : 1 ≤ MC := by rw [hMCdef]; exact le_max_left _ _
  have hRr : 2500 * MC ≤ R n * rX ^ 2 := (div_le_iff₀ (by positivity)).1 hRbig
  rw [hMCdef] at hRr
  have hLc : 2 + 16 * Real.sqrt MC * max (1 / (2 * max (Ctime' : ℝ) 1) / Cg) 0 ≤
      L n - 2 * ρg := by
    have e1 : max (1 / (2 * max (Ctime' : ℝ) 1) / Cg) 0 ≤ 1 := max_le hβ1 zero_le_one
    have e2 : 0 ≤ Real.sqrt MC := Real.sqrt_nonneg _
    have e3 : 16 * Real.sqrt MC * max (1 / (2 * max (Ctime' : ℝ) 1) / Cg) 0 ≤
        16 * Real.sqrt MC := mul_le_of_le_one_right (by positivity) e1
    have e4 : 0 ≤ Dd + max Rad 0 := add_nonneg hDd.le (le_max_right _ _)
    linarith only [e3, e4, hLbig, hρg0, e2]
  rw [hMCdef] at hLc
  have hρL : L n - 2 * ρg + 2 * (localPropagationRadius C2' / Real.sqrt (2 * Cg)) ≤ L n :=
    le_of_eq (by rw [hρgdef]; ring)
  have hC1c : 1 ≤ Cc := by rw [hCcdef]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hΛC : 6 * Cg ≤ Cc := by rw [hCcdef]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hρC : 2 * Cg ≤ localPropagationRadius C2' ^ 2 * Cc := by
    have e := le_max_right (max 1 (6 * Cg)) (2 * Cg / localPropagationRadius C2' ^ 2)
    rw [← hCcdef, div_le_iff₀ (by positivity)] at e
    linarith only [e, mul_comm Cc (localPropagationRadius C2' ^ 2)]
  have hbudP := LongTime.shrunk_budget (Ct := Ctime') hCg0
  have hwseed2 : riemannianEDistOf ((((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
      le_rfl).flow.metric v)
      ((seedTrace n).point (Fin.last (K n).eventCount) h1 h2) w ≤
      riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
          ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
            ((K n).toHistory.activeStage_mono (has n))
            ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) := by
    have e1 := le_max_right Rad 0
    have e2 := Real.sqrt_nonneg MC
    have e3 : L n / 4 + Dd ≤ L n / 2 := by linarith only [hLbig, hρg0, e1, hMC1, e2]
    exact DifferentialGeometry.Analysis.Estimates.le_add_ofReal_div_of_le e3 hwseed hsR.le
  have hrrx : Rad / Real.sqrt ((((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
      le_rfl).flow.scalar v w) ≤ max Rad 0 / Real.sqrt (R n) :=
    (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (le_max_right _ _) hsR (Real.sqrt_le_sqrt hRw))
  have hwlow : ∀ x : ((K n).stage (Fin.last (K n).eventCount)).Carrier, ∀ τ : ℝ,
      (v - τ) * max (Cg * R n) ((((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
          le_rfl).flow.scalar v x) ≤ 1 / (2 * max (Ctime' : ℝ) 1) →
      (aSeed n : ℝ) ≤ v - 1 / (2 * max (Ctime' : ℝ) 1) / Cg /
          (max (Cg * R n) ((((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
              le_rfl).flow.scalar v x) / Cg) ∧
        (σ n : ℝ) - L n ^ 2 / R n ≤ v - 1 / (2 * max (Ctime' : ℝ) 1) / Cg /
          (max (Cg * R n) ((((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
              le_rfl).flow.scalar v x) / Cg) ∧
        v - 1 / (2 * max (Ctime' : ℝ) 1) / Cg / (max (Cg * R n) ((((K n).finalSlab (hfin
            n)).restrictIncoming le_rfl (hfin n) le_rfl).flow.scalar v x) / Cg) ≤
          τ := by
    intro x τ hg
    have hMpos : 0 < max (Cg * R n) ((((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
        le_rfl).flow.scalar v x) :=
      lt_of_lt_of_le (mul_pos hCg0 hRn) (le_max_left _ _)
    have hlow := LongTime.pa_lower (σ := (σ n : ℝ)) hRn (DifferentialGeometry.Analysis.le_max_mul_div
      (X := (((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl).flow.scalar v x)
          hCg0) hβ0 hβ1 hvσ1 (le_max_right B 0)
    exact ⟨hwn.trans hlow, (LongTime.pa_L hRn hLX hX1).trans hlow, DifferentialGeometry.Analysis.sub_div_div_le_of_sub_mul_le hCg0 hMpos hg⟩
  have hcl' : ∀ x ∈ riemannianBallOf ((((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin
      n) le_rfl).flow.metric v) w
      (Rad / Real.sqrt ((((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
          le_rfl).flow.scalar v w)), ∀ τ : ℝ,
      (v - τ) * max (Cg * R n) ((((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
          le_rfl).flow.scalar v x) ≤ 1 / (2 * max (Ctime' : ℝ) 1) →
      τ ≤ v → (K n).time (Fin.last (K n).eventCount) < τ →
      riemannianEDistOf ((((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
          le_rfl).flow.metric τ)
          ((seedTrace n).point (Fin.last (K n).eventCount) h1 h2) x ≤
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
            ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
              ((K n).toHistory.activeStage_mono (has n))
              ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n)) := by
    intro x hx τ hg hτv hτ1
    obtain ⟨hav, hσL, hwτ⟩ := hwlow x τ hg
    have hlate : 1 ≤ R n * (v - 1 / (2 * max (Ctime' : ℝ) 1) / Cg /
        (max (Cg * R n) ((((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
            le_rfl).flow.scalar v x) / Cg)) :=
      (hRa n).trans (mul_le_mul_of_nonneg_left hav hRn.le)
    have hwx : riemannianEDistOf ((((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
        le_rfl).flow.metric v) w x ≤
        ENNReal.ofReal (max Rad 0 / Real.sqrt (R n)) :=
      (le_of_lt hx).trans (ENNReal.ofReal_le_ofReal hrrx)
    have e1 := le_max_right Rad 0
    have e2 := Real.sqrt_nonneg MC
    have e3 : L n / 4 + Dd + max Rad 0 ≤ (L n - 2 * ρg) / 2 := by
      linarith only [hLbig, hρg0, hDd, e1, hMC1, e2]
    have e5 : 0 ≤ L n / 4 + Dd := by linarith only [hL0, hDd]
    have e4 : 0 ≤ (L n / 4 + Dd) / Real.sqrt (R n) := div_nonneg e5 hsR.le
    have hxG := Analysis.Integration.ENNReal.add_le_add_ofReal_div_of_add_le hsR.le e4 (div_nonneg e1 hsR.le) e3 hwseed hwx
    exact RetainedCoreHistory.windowSeed_pointAnchor hC2 (K n) (hfin n) (haT n)
      (hsT n) (has n) (hsmall n) (hclock n) (seedTrace n) (haP n) (hpin n) (y n) hRn (hgood n) h1
      h2 hv2 (DifferentialGeometry.Analysis.le_max_mul_div hCg0) hCg0 (DifferentialGeometry.Analysis.mul_le_mul_max_div hCg0) hbudP hC1c hΛC hρC hRr hLc hρL hav
      hvσ hσL hlate x ((riemannianEDistOf_triangle _ _ _ _).trans hxG) (DifferentialGeometry.Analysis.le_mul_max_mul_div hCg0) τ hwτ
      hτv hτ1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hRx
    exact (K n).witness_of_hgood (hfin n) (haT n) (hsT n) (has n) (seedTrace n) (y n)
      (R n) (L n) (hgood n) v hv1 hwin0.1 hvσ hwin0.2 h1 h2 x
      (LongTime.seed_triangle_metric _ _ w x _ hRn hRw hL0 hRad hwseed2 hx) hRx.le
  · intro x hx v' hv' hBv' hRx hg ξ
    obtain ⟨ha, hLτ⟩ := hwinB v' hBv'
    exact (K n).gradient_of_hgood hC2 (hfin n) (haT n) (hsT n) (has n) (seedTrace n)
      (y n) (R n) (L n) (hgood n) v' hv'.1 ha (hv'.2.le.trans hvσ) hLτ h1 h2 x
      (hcl' x hx v' hg hv'.2.le hv'.1) hRx.le ξ
  · intro τ _ hτv hτ1 hτ2 z hz hg
    obtain ⟨-, hσL, hwτ⟩ := hwlow z τ hg
    exact (K n).regionalKappa_of_closure (hfin n) (haT n) (hsT n) (has n) (seedTrace n)
      (y n) hRn hL0 hκn hdσ {x | x ∈ riemannianBallOf ((((K n).finalSlab (hfin
          n)).restrictIncoming le_rfl (hfin n) le_rfl).flow.metric v) w
          (Rad / Real.sqrt ((((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
              le_rfl).flow.scalar v w)) ∧
        (v - τ) * max (Cg * R n) ((((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n)
            le_rfl).flow.scalar v x) ≤ 1 / (2 * max (Ctime' : ℝ) 1)}
      τ v ((hroom n).trans (hσL.trans hwτ)) (hvσ.trans (hsT n)) h1 h2
      (fun τ' haτ hτv' hτ1' _ x hx => hcl' x hx.1 τ'
        (DifferentialGeometry.Analysis.Estimates.sub_mul_le_of_le_of_nonneg (le_trans (mul_pos hCg0 hRn).le (le_max_left _ _)) hx.2 haτ)
        hτv' hτ1') τ le_rfl hτv hτ1 hτ2 z ⟨hz, hg⟩
  · intro x hx v' hv' hBv' hRx hg
    obtain ⟨ha, hLτ⟩ := hwinB v' hBv'
    exact (K n).abs_deriv_within_scalar_le_of_good_terminal_slab (hfin n) (haT n) (hsT n) (has n) (seedTrace n) (y n)
      (R n) (L n) (hgood n) v' hv'.1 (hv'.2.trans hv2) ha (hv'.2.le.trans hvσ) hLτ h1 h2 x
      (hcl' x hx v' hg hv'.2.le hv'.1) hRx.le
  · intro i first hf z hz Btr v' hv' hBv' hg hRx
    obtain ⟨ha, hLτ⟩ := hwinB v' hBv'
    have hv'v : v' < v := hv'.2.trans_le
      (((K n).toHistory.time_strictMono.monotone (Fin.le_last i.succ)).trans hv1.le)
    have h0 : (0 : ℝ) ≤ v' := ((K n).toHistory.time_nonneg _).trans hv'.1.le
    let vI : Icc (0 : ℝ) (K n).toHistory.horizon :=
      ⟨v', h0, (hv'v.le.trans hvσ).trans (σ n).2.2⟩
    have hact : (K n).toHistory.activeStage vI = i.castSucc :=
      (K n).toHistory.activeStage_eq_castSucc i vI hv'.1.le hv'.2
    have h1' : (K n).toHistory.activeStage (aSeed n) ≤ i.castSucc := by
      rw [← hact]
      exact (K n).toHistory.activeStage_mono (show aSeed n ≤ vI from ha)
    have h2' : i.castSucc ≤ (K n).toHistory.activeStage (Tn n) :=
      (Fin.castSucc_lt_last i).le.trans h2
    obtain ⟨e1, -⟩ := LongTime.Local.window hRn hRw hvσ1 hBv' le_rfl hX1 hLX
    have hR1 : (1 : ℝ) ≤ R n := by
      have e2 := hRn1 n
      have e3 : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith only [e2, e3]
    have hacc1 : (p n).modelAccuracy ≤ min ε₀ (1 / 2) := (hacc n).trans hacn
    have hDm' : DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (p n).modelRadius := by
      linarith only [hrad n, hTEn]
    have hncK := hnc0 (H := (K n).toHistory) (q := p n) (T₀ := T₀ n) (recordsK n)
      (hacc1.trans (min_le_left _ _)) (le_trans (by omega) (hord n)) (hcanK n)
    have hderFn := hderF n
    rw [hG n] at hderFn
    have hL2 : (2 : ℝ) ≤ L n := (le_max_right _ _).trans hLX2
    have hLρ : 8 * localPropagationRadius C2' ≤ L n :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hLX2
    have hLc : 4 * (max Rad 0 + 8 * (1 / (2 * max (Ctime' : ℝ) 1)) /
        min (min (rX / 50) (localPropagationRadius C2' / 2))
          (min 1 (1 / (2 * Real.sqrt 3 * (9 + 2 * Real.exp 4))))) + 4 ≤ L n :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hLX2
    have hwinJ : ∀ s : ℝ, v - (L n / 2) ^ 2 / R n ≤ s → (σ n : ℝ) - L n ^ 2 / R n ≤ s := by
      intro s hs
      have hLa : -σ₁ + 1 ≤ L n := by linarith only [hLX, le_max_right B 0]
      have hσ0 : σ₁ < 0 := lt_of_le_of_lt h12 hσ₂
      have hsq := mul_le_mul hLa hLa (by linarith only [hσ0]) hL0
      have hA' : 0 ≤ σ₁ + 3 / 4 * L n ^ 2 := by
        nlinarith only [hsq, sq_nonneg (σ₁ - 1 / 3)]
      have hdiv : 0 ≤ (σ₁ + 3 / 4 * L n ^ 2) / R n := div_nonneg hA' hRn.le
      have heq : (σ₁ + 3 / 4 * L n ^ 2) / R n =
          σ₁ / R n + L n ^ 2 / R n - (L n / 2) ^ 2 / R n := by
        rw [add_div, mul_div_assoc, div_pow]
        ring
      linarith only [hvσ1, hdiv, heq, hs]
    exact RetainedCoreHistory.slabDeriv hC2 hCg (K n) (hfin n) (haT n) (hsT n)
      (has n) (seedTrace n) (y n) hR1 (hgood n) (recordsK n) (hcanK n) hncK
      (hacc1.trans (min_le_right _ _)) hDm' h9 (hscaleK n) (hslabK n) hderFn hrX hr6 (hsmall n)
      (hclock n) (haP n) (hpin n) (hOldX n)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hdσ)) hLρ hLc hL2 hv1 hv2 hvσ
      hvtK hwinJ h1 h2 w z
      hwseed2 (DifferentialGeometry.riemannianBallOf_mono _ _ hrrx hz) i first hf Btr v' hv' ha hLτ (hT₀n.trans e1)
      ((hT₀X n).trans ha) ((hRa n).trans (mul_le_mul_of_nonneg_left ha hRn.le)) hg hRx

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.slice_scalar_dichotomy_of_traced_region
    {ε : ℝ} (hεle : ε ≤ coneAccuracy) {κ C1 C2 : ℝ} (hκ : 0 < κ) {Ctime Cgrad : ℝ≥0}
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {Cg : ℝ} (hCg : 1 ≤ Cg) {η₃ Lc : ℝ}
    (hη₃ : 0 < η₃) (hLc : 0 < Lc)
    {K : ℕ → RetainedCoreHistory.{u}}
    (hfin : ∀ n, (K n).time (Fin.last (K n).eventCount) < (K n).horizon)
    {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    (hG : ∀ n, G n = ((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl)
    {Q T₀ tK : ℕ → ℝ} {p pF : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n)}
    (recordsF : ∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n))
    {a₀ : ℕ → ℝ}
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((K n).initialMetric 0) x)
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hδF : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      (pF n).delta ((K n).time i.succ) ≤ 1 / ((n : ℝ) + 1))
    (hacc : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (p n).modelOrder)
    (hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
      ((recordsK n i hi).static b).neck.scale)
    (hbirthA : ∀ᶠ n in atTop, ∀ i hi b,
      1 ≤ a₀ n * ((recordsK n i hi).static b).neck.scale)
    (hpinchK0 : ∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
      ((K n).toHistory.event i).incoming.flow
      (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀ n)) phi)
    (hslabK : ∀ n (j₀ : Fin (K n).eventCount),
      ((K n).toHistory.event j₀).incoming.DerivativeBoundBefore Ctime (Q n)
        (min ((K n).time j₀.succ) (tK n)))
    (hpinchF : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩ Ici (T₀ n)) phi)
    (hderF : ∀ n, (G n).DerivativeBoundBefore Ctime (Q n) (min (K n).horizon (tK n)))
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (y : ∀ n, ((K n).toHistory.stageAt (σ
      n)).Carrier)
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hRn1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - B / R n)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n)
    (hTnK : ∀ n, (Tn n : ℝ) ≤ tK n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (ρV : ℕ → ℝ) (hρV : Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop)
 :
    ∀ A Dd : ℝ, 1 ≤ A → 0 < Dd → ∃ QB Dcap D₂ Rad Bw : ℝ, 0 ≤ QB ∧
      Dcap + 1 + (2 * Dd * Lc * Real.sqrt (2 * A) + 1) ≤ D₂ ∧
      ∀ l : Filter ℕ, l ≤ atTop → ∀ σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw : ℝ, 0 < Dw →
      (∀ᶠ n in l,
      ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
        (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) + σ₁ / R n ≤ v →
      ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v) ((K
        n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono hvs) x,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedTrace n).point ((K n).toHistory.activeStage v) ((K n).toHistory.activeStage_mono
              hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((K n).toHistory.activeStage v) le_rfl ((K n).toHistory.activeStage_mono hvs))
              ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n)) ((K
                n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n))) →
      (∀ᶠ n in l,
      ∀ (j' : Fin (K n).toHistory.eventCount) (v : ℝ), (K n).toHistory.time j'.castSucc < v →
        v < (K n).toHistory.time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ
        n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (K n).toHistory.activeStage (σ n))
        (tr : BackwardPointTrace (K n).toHistory j'.castSucc ((K n).toHistory.activeStage (σ n)) hjσ
          x₁),
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)) (w : ((K n).toHistory.stage
          j'.castSucc).Carrier),
        riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric v)
            ((seedTrace n).point j'.castSucc h1 h2) w ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n)) ((K
                n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal ((L n / 4 + Dd) / Real.sqrt (R n)) →
        riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric v)
            (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
        R n ≤ ((K n).toHistory.event j').incoming.flow.scalar v w →
          (∀ x ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.metric v) w
                (Rad / Real.sqrt (((K n).toHistory.event j').incoming.flow.scalar v w)),
            Cg * R n < ((K n).toHistory.event j').incoming.flow.scalar v x →
            ∃ W : SpatialCanonicalWitness (((K n).toHistory.event j').incoming.flow.metric v)
              ε C1 C2 x, W.capTubeHasNeckChart ε) ∧
          (∀ x ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.metric v) w
                (Rad / Real.sqrt (((K n).toHistory.event j').incoming.flow.scalar v w)),
            ∀ v' ∈ Ioo ((K n).toHistory.time j'.castSucc) v,
            v - Bw / ((K n).toHistory.event j').incoming.flow.scalar v w ≤ v' →
            Cg * R n < ((K n).toHistory.event j').incoming.flow.scalar v' x →
            (v - v') * max (Cg * R n) (((K n).toHistory.event j').incoming.flow.scalar v x) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
              |Evolution.Curvature.scalarDifferential ((K n).toHistory.event j').incoming.flow v' x ξ| ≤
                Cgrad * ((K n).toHistory.event j').incoming.flow.scalar v' x *
                  Real.sqrt (((K n).toHistory.event j').incoming.flow.scalar v' x) *
                  Real.sqrt ((((K n).toHistory.event j').incoming.flow.metric v').inner x ξ ξ))
                    ∧
          (∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon),
            v - Bw / ((K n).toHistory.event j').incoming.flow.scalar v w ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
            (K n).toHistory.time j'.castSucc < τ → (τ : ℝ) < (K n).toHistory.time j'.succ →
            ∀ z ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.metric v) w
                  (Rad / Real.sqrt (((K n).toHistory.event j').incoming.flow.scalar v w)),
            (v - τ) * max (Cg * R n) (((K n).toHistory.event j').incoming.flow.scalar v z) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            ∀ zz : ((K n).toHistory.stageAt τ).Carrier, HEq zz z →
            ∀ b : ℝ, 0 < b → b ≤ ρV n → (K n).toHistory.isParabolicallyRmControlledBall τ zz b →
              ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((K n).toHistory.stageAt τ).Carrier
                  ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
                  (riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
                    zz b)) ∧
          (∀ x ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.metric v) w
                (Rad / Real.sqrt (((K n).toHistory.event j').incoming.flow.scalar v w)),
            ∀ v' ∈ Ioo ((K n).toHistory.time j'.castSucc) v,
            v - Bw / ((K n).toHistory.event j').incoming.flow.scalar v w ≤ v' →
            Cg * R n < ((K n).toHistory.event j').incoming.flow.scalar v' x →
            (v - v') * max (Cg * R n) (((K n).toHistory.event j').incoming.flow.scalar v x) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            |derivWithin (fun s => ((K n).toHistory.event j').incoming.flow.scalar s x)
                (Iic v') v'| ≤
              Ctime * ((K n).toHistory.event j').incoming.flow.scalar v' x ^ 2) ∧
          (∀ (i : Fin (K n).toHistory.eventCount) (first : Fin ((K n).toHistory.eventCount + 1))
              (hf : first ≤ i.castSucc) (hij : i.castSucc < j'.castSucc),
            ∀ z ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.metric v) w
                (Rad / Real.sqrt (((K n).toHistory.event j').incoming.flow.scalar v w)),
            ∀ Btr : BackwardPointTrace (K n).toHistory first j'.castSucc (hf.trans hij.le) z,
            ∀ v' ∈ Ioo ((K n).toHistory.time i.castSucc) ((K n).toHistory.time i.succ),
            v - Bw / ((K n).toHistory.event j').incoming.flow.scalar v w ≤ v' →
            (v - v') * max (Cg * R n) (((K n).toHistory.event j').incoming.flow.scalar v z) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            Cg * R n < ((K n).toHistory.event i).incoming.flow.scalar v'
              (Btr.point i.castSucc hf hij.le) →
            |derivWithin (fun s => ((K n).toHistory.event i).incoming.flow.scalar s
                (Btr.point i.castSucc hf hij.le)) (Iic v') v'| ≤
              Ctime * ((K n).toHistory.event i).incoming.flow.scalar v'
                (Btr.point i.castSucc hf hij.le) ^ 2)) →
      (∀ᶠ n in l,
      ∀ (v : ℝ), (K n).time (Fin.last (K n).eventCount) < v →
        v < (K n).horizon → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ
        n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : (Fin.last (K n).eventCount) ≤ (K n).toHistory.activeStage (σ n))
        (tr : BackwardPointTrace (K n).toHistory (Fin.last (K n).eventCount) ((K
          n).toHistory.activeStage (σ n)) hjσ x₁),
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ (Fin.last (K n).eventCount))
        (h2 : (Fin.last (K n).eventCount) ≤ (K n).toHistory.activeStage (Tn n)) (w : ((K
          n).toHistory.stage (Fin.last (K n).eventCount)).Carrier),
        riemannianEDistOf ((G n).flow.metric v)
            ((seedTrace n).point (Fin.last (K n).eventCount) h1 h2) w ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n)) ((K
                n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal ((L n / 4 + Dd) / Real.sqrt (R n)) →
        riemannianEDistOf ((G n).flow.metric v)
            (tr.point (Fin.last (K n).eventCount) le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R
              n)) →
        R n ≤ (G n).flow.scalar v w →
          (∀ x ∈ riemannianBallOf ((G n).flow.metric v) w
                (Rad / Real.sqrt ((G n).flow.scalar v w)),
            Cg * R n < (G n).flow.scalar v x →
            ∃ W : SpatialCanonicalWitness ((G n).flow.metric v)
              ε C1 C2 x, W.capTubeHasNeckChart ε) ∧
          (∀ x ∈ riemannianBallOf ((G n).flow.metric v) w
                (Rad / Real.sqrt ((G n).flow.scalar v w)),
            ∀ v' ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) v,
            v - Bw / (G n).flow.scalar v w ≤ v' →
            Cg * R n < (G n).flow.scalar v' x →
            (v - v') * max (Cg * R n) ((G n).flow.scalar v x) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
              |Evolution.Curvature.scalarDifferential (G n).flow v' x ξ| ≤
                Cgrad * (G n).flow.scalar v' x *
                  Real.sqrt ((G n).flow.scalar v' x) *
                  Real.sqrt (((G n).flow.metric v').inner x ξ ξ)) ∧
          (∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon),
            v - Bw / (G n).flow.scalar v w ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
            (K n).time (Fin.last (K n).eventCount) < τ → (τ : ℝ) < (K n).horizon →
            ∀ z ∈ riemannianBallOf ((G n).flow.metric v) w
                  (Rad / Real.sqrt ((G n).flow.scalar v w)),
            (v - τ) * max (Cg * R n) ((G n).flow.scalar v z) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            ∀ zz : ((K n).toHistory.stageAt τ).Carrier, HEq zz z →
            ∀ b : ℝ, 0 < b → b ≤ ρV n → (K n).toHistory.isParabolicallyRmControlledBall τ zz b →
              ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((K n).toHistory.stageAt τ).Carrier
                  ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
                  (riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
                    zz b)) ∧
          (∀ x ∈ riemannianBallOf ((G n).flow.metric v) w
                (Rad / Real.sqrt ((G n).flow.scalar v w)),
            ∀ v' ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) v,
            v - Bw / (G n).flow.scalar v w ≤ v' →
            Cg * R n < (G n).flow.scalar v' x →
            (v - v') * max (Cg * R n) ((G n).flow.scalar v x) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            |derivWithin (fun s => (G n).flow.scalar s x) (Iic v') v'| ≤
              Ctime * (G n).flow.scalar v' x ^ 2) ∧
          (∀ (i : Fin (K n).eventCount) (first : Fin ((K n).eventCount + 1))
              (hf : first ≤ i.castSucc),
            ∀ z ∈ riemannianBallOf ((G n).flow.metric v) w
                (Rad / Real.sqrt ((G n).flow.scalar v w)),
            ∀ Btr : BackwardPointTrace (K n).toHistory first (Fin.last (K n).eventCount)
              (hf.trans (Fin.castSucc_lt_last i).le) z,
            ∀ v' ∈ Ioo ((K n).time i.castSucc) ((K n).time i.succ),
            v - Bw / (G n).flow.scalar v w ≤ v' →
            (v - v') * max (Cg * R n) ((G n).flow.scalar v z) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            Cg * R n < ((K n).toHistory.event i).incoming.flow.scalar v'
              (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le) →
            |derivWithin (fun s => ((K n).toHistory.event i).incoming.flow.scalar s
                (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le)) (Iic v') v'| ≤
              Ctime * ((K n).toHistory.event i).incoming.flow.scalar v'
                (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le) ^ 2)) →
      ∀ᶠ n in l,
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ
        n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hvt : v ≤ σ n), (σ n : ℝ) + σ₁ / R n ≤ v →
        (v : ℝ) ≤ σ n + σ₂ / R n → (K n).toHistory.time ((K n).toHistory.activeStage v) < v →
      ∀ tr₁ : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v) ((K
        n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono hvt) x₁,
        metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
          (tr₁.point ((K n).toHistory.activeStage v) le_rfl ((K n).toHistory.activeStage_mono hvt))
            ≤ A * R n →
        ∃ CWP : ((K n).toHistory.stage ((K n).toHistory.activeStage v)).Carrier → Prop,
          (∀ w, riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
              (tr₁.point ((K n).toHistory.activeStage v) le_rfl ((K n).toHistory.activeStage_mono
                hvt)) w <
              ENNReal.ofReal (Dd / Real.sqrt (R n)) → ¬ CWP w →
            R n ≤ metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) w →
              ∀ x,
            riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) w x <
              ENNReal.ofReal ((2 * Dd * Real.sqrt A + 1) /
                Real.sqrt (metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage
                  v) v) w)) →
            metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) x ≤
              QB * metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v) w)
                ∧
          (∀ w, riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
              (tr₁.point ((K n).toHistory.activeStage v) le_rfl ((K n).toHistory.activeStage_mono
                hvt)) w <
              ENNReal.ofReal (Dd / Real.sqrt (R n)) → CWP w →
            ∃ (Ξ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂ → ((K n).toHistory.stage ((K n).toHistory.activeStage
              v)).Carrier)
              (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ) (z₀ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂),
              Injective Ξ ∧ Ξ z₀ = w ∧ ‖z₀.val‖ < Dcap + 1 ∧
              ∃ (lam : ℝ) (hlam : 0 < lam) (Q : StandardSolution) (τw : ℝ),
                τw ∈ Icc (0 : ℝ) (1 / 2) ∧
                ∀ (u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂) (m : ℕ), m ≤ 2 →
                  metricDerivNorm m (localPullMetric (scaleMetric lam hlam
                      ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)) Ξ hΞ)
                    ((Q.val.metric τw).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂))
                    (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂)) u < η₃) := by
  intro A Dd hA hDd
  obtain ⟨Cbirth, hCbirth, hP⟩ :=
    RetainedCoreHistory.slice_dichotomy_late_Cg_window_local_bothG hεle
    κ C1
    C2 hκ Ctime Cgrad Cg (lt_of_lt_of_le zero_lt_one hCg) hphi hη₃ hLc
  obtain ⟨QB, Dcap, D₂, hbounds⟩ := hP A Dd hA hDd
  have hQB := hbounds.1
  have hD₂ := hbounds.2.1
  obtain ⟨Λ, Rad, Bw, Rmin, ζmin, δ₀, m₀, hdata⟩ := hbounds.2.2
  have hζ := hdata.2.2.1
  have hδ₀ := hdata.2.2.2.1
  have hmain := hdata.2.2.2.2.1
  have hmainF := hdata.2.2.2.2.2
  refine ⟨QB, Dcap, D₂, Rad, Bw, hQB, hD₂, fun l hl σ₁ σ₂ h12 hσ₂ Dw hDw hdl hUl hUFl => ?_⟩
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono hRn1 hnat
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ δ₀ := h0.eventually (ge_mem_nhds hδ₀)
  have hacc' : ∀ᶠ n in atTop, (p n).modelAccuracy ≤ ζmin :=
    (h0.eventually (ge_mem_nhds hζ)).mono fun n hn => (hacc n).trans hn
  have hrad' : ∀ᶠ n in atTop, Rmin ≤ (p n).modelRadius :=
    (hnat.eventually_ge_atTop Rmin).mono fun n hn => hn.trans (hrad n)
  have hord' : ∀ᶠ n in atTop, m₀ ≤ (p n).modelOrder :=
    (eventually_ge_atTop m₀).mono fun n hn => le_trans (by omega) (hord n)
  have hbirth : ∀ᶠ n : ℕ in atTop, ∀ i hi b,
      max ((n : ℝ) + 1) (Q n) ≤ Cbirth * ((recordsK n i hi).static b).neck.scale ∧
      1 ≤ a₀ n * ((recordsK n i hi).static b).neck.scale := by
    filter_upwards [hnat.eventually_ge_atTop (1 / Cbirth), hbirthA] with n hn1 hbA i hi b
    have hs := hscaleK n i hi b
    have hC1 : 1 ≤ ((n : ℝ) + 1) * Cbirth := (div_le_iff₀ hCbirth).1 hn1
    have hq : (n : ℝ) + 1 ≤ max ((n : ℝ) + 1) (Q n) := le_max_left _ _
    refine ⟨?_, hbA i hi b⟩
    calc max ((n : ℝ) + 1) (Q n) = max ((n : ℝ) + 1) (Q n) * 1 := by ring
      _ ≤ max ((n : ℝ) + 1) (Q n) * (((n : ℝ) + 1) * Cbirth) :=
        mul_le_mul_of_nonneg_left hC1 ((add_nonneg n.cast_nonneg zero_le_one).trans hq)
      _ = ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) * Cbirth := by ring
      _ ≤ ((recordsK n i hi).static b).neck.scale * Cbirth :=
        mul_le_mul_of_nonneg_right hs hCbirth.le
      _ = Cbirth * ((recordsK n i hi).static b).neck.scale := by ring
  have hT1 : 0 < -σ₁ := neg_pos.mpr (lt_of_le_of_lt h12 hσ₂)
  have hRσ : ∀ᶠ n in atTop, Λ - σ₁ ≤ R n * σ n := by
    filter_upwards [hwin (max (Λ - σ₁) 1) (lt_max_of_lt_right one_pos)] with n hn
    have ha0 : (0 : ℝ) ≤ aSeed n := (aSeed n).2.1
    have hRn := hRpos n
    have h1 : max (Λ - σ₁) 1 / R n ≤ (σ n : ℝ) := sub_nonneg.mp (ha0.trans hn)
    calc
      Λ - σ₁ ≤ max (Λ - σ₁) 1 := le_max_left _ _
      _ ≤ (σ n : ℝ) * R n := (div_le_iff₀ hRn).mp h1
      _ = R n * σ n := mul_comm _ _
  filter_upwards [Filter.Eventually.filter_mono hl hδ, Filter.Eventually.filter_mono hl hrad',
    Filter.Eventually.filter_mono hl hord', Filter.Eventually.filter_mono hl hacc',
    Filter.Eventually.filter_mono hl hbirth,
    Filter.Eventually.filter_mono hl (hR.eventually_ge_atTop Λ),
    Filter.Eventually.filter_mono hl hRσ,
    Filter.Eventually.filter_mono hl (hρV.eventually_ge_atTop Λ),
    Filter.Eventually.filter_mono hl (hL.eventually_ge_atTop (4 * Dd)),
    Filter.Eventually.filter_mono hl (hwin (-σ₁) hT1),
    Filter.Eventually.filter_mono hl (hT₀ (Bw - σ₁)), hdl, hUl,
    hUFl]
    with n e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  intro x₁ hx₁ v hvt hv1 hv2 hage tr₁ _
  have hvwin : (σ n : ℝ) - -σ₁ / R n ≤ v := by
    rw [neg_div, sub_neg_eq_add]
    exact hv1
  have hav : aSeed n ≤ v := show (aSeed n : ℝ) ≤ v from e10.trans hvwin
  have hT₀v : T₀ n ≤ v - Bw / R n := by
    have : (Bw - σ₁) / R n = Bw / R n - σ₁ / R n := sub_div _ _ _
    rw [this] at e11
    linarith only [e11, hv1]
  have hvtK : (v : ℝ) ≤ tK n :=
    (show (v : ℝ) ≤ Tn n from hvt.trans (hsT n)).trans (hTnK n)
  have hΛv : Λ ≤ R n * v := by
    have hRv : R n * ((σ n : ℝ) + σ₁ / R n) ≤ R n * v :=
      mul_le_mul_of_nonneg_left hv1 (hRpos n).le
    have hRne := (hRpos n).ne'
    have heq : R n * ((σ n : ℝ) + σ₁ / R n) = R n * σ n + σ₁ := by
      field_simp
    linarith only [hRv, heq, e7]
  have hLnonneg : 0 ≤ L n :=
    (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) hDd.le).trans e9
  have hL0 : 0 ≤ L n / 4 / Real.sqrt (R n) :=
    div_nonneg (div_nonneg hLnonneg (by norm_num)) (Real.sqrt_nonneg _)
  have hQpos : 0 < max ((n : ℝ) + 1) (Q n) :=
    lt_of_lt_of_le (add_pos_of_nonneg_of_pos n.cast_nonneg zero_lt_one) (le_max_left _ _)
  have hdistAdd (d : ENNReal) :
      (d + ENNReal.ofReal (L n / 4 / Real.sqrt (R n))) +
          ENNReal.ofReal (Dd / Real.sqrt (R n)) ≤
        d + ENNReal.ofReal ((L n / 4 + Dd) / Real.sqrt (R n)) := by
    rw [add_assoc, ← ENNReal.ofReal_add hL0 (div_nonneg hDd.le (Real.sqrt_nonneg _)),
      ← add_div]
  by_cases hlastF : (K n).toHistory.activeStage v = Fin.last (K n).eventCount
  · have ht1 : (K n).time (Fin.last (K n).eventCount) < v := by
      have h := hage
      rw [hlastF] at h
      exact h
    have ht2 : (v : ℝ) < (K n).horizon := by
      have h1 : σ₂ / R n < 0 := div_neg_of_neg_of_pos hσ₂ (hRpos n)
      have h2 : (σ n : ℝ) ≤ (K n).horizon := (σ n).2.2
      linarith only [hv2, h1, h2]
    have h1 : (K n).toHistory.activeStage (aSeed n) ≤ Fin.last (K n).eventCount := Fin.le_last _
    have h2 : Fin.last (K n).eventCount ≤ (K n).toHistory.activeStage (Tn n) :=
      hlastF.symm.le.trans ((K n).toHistory.activeStage_mono (hvt.trans (hsT n)))
    have hs := DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq (seedTrace n) hlastF ((K n).toHistory.activeStage_mono hav)
      ((K n).toHistory.activeStage_mono (hvt.trans (hsT n))) h1 h2
    have hfn : (K n).toHistory.activeStage v ≤ Fin.last (K n).eventCount := le_of_eq hlastF
    have hjσ : Fin.last (K n).eventCount ≤ (K n).toHistory.activeStage (σ n) :=
      hlastF.symm.le.trans ((K n).toHistory.activeStage_mono hvt)
    have hzj := DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq tr₁ hlastF le_rfl ((K n).toHistory.activeStage_mono hvt)
      (hfn.trans le_rfl) hjσ
    refine hmainF (K n) (T₀ n) (recordsK n) (hcanK n) e2 e3 e4 (hpinchK0 n) (recordsF n)
      (1 / ((n : ℝ) + 1)) (hδF n) e1 (max ((n : ℝ) + 1) (Q n)) (a₀ n)
      hQpos (fun x => (hHI n x).1)
      (fun x => (hHI n x).2) e5 (hfin n) (G n) (hG n) (hpinchF n)
      (fun i _ y' t' ht hR' => hslabK n i y' t' ⟨ht.1, lt_min ht.2 (ht.2.trans_le
        (((K n).time_strictMono.monotone (Fin.le_last i.succ)).trans (ht1.le.trans hvtK)))⟩
        ((le_max_right _ _).trans_lt hR')) v ht1 ht2
      (fun y' t' ht hR' => hderF n y' t' ⟨ht.1, lt_min (ht.2.trans ht2) (ht.2.trans_le hvtK)⟩
        ((le_max_right _ _).trans_lt hR'))
      (R n) (ρV n) (hRpos n) e6 hΛv e8
      hT₀v _ hlastF
      (tr₁.point _ le_rfl _) _ _ hs _ (e12 x₁ hx₁ v hav hvt hv1 tr₁)
      ((tr₁.restrictFirst hfn hjσ).point (Fin.last (K n).eventCount) le_rfl hjσ) hzj ?_
    intro w hw hzw hRw
    have H := e14 v ht1 ht2 hv1 hv2 x₁ hx₁ hjσ (tr₁.restrictFirst hfn hjσ) h1 h2 w
      (hw.trans (hdistAdd _)) hzw hRw
    obtain ⟨u1, u2, u3, u4, u5⟩ := H
    exact ⟨u1, u2, u3, u4, fun i first hf z hz Btr v' hv' hBv' hg hR =>
      u5 (Fin.castLE (Nat.le_of_lt_succ (Fin.last (K n).eventCount).isLt) i)
        (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ (Fin.last (K n).eventCount).isLt))
          first)
        (Fin.le_def.mpr (Fin.le_def.mp hf)) z hz
        ((K n).backwardPointTraceOfPrefix (Fin.last (K n).eventCount) Btr) v' hv' hBv' hg hR⟩
  have hlast : (K n).toHistory.activeStage v ≠ Fin.last (K n).eventCount := hlastF
  obtain ⟨j', hj'⟩ := Fin.exists_castSucc_eq.mpr hlast
  have ht1 : (K n).time j'.castSucc < v := by
    change (K n).toHistory.time j'.castSucc < v
    rw [hj']
    exact hage
  have ht2 : (v : ℝ) < (K n).time j'.succ := by
    have hlt : ((K n).toHistory.activeStage v : ℕ) < (K n).toHistory.eventCount := by
      rw [← hj']
      exact j'.isLt
    have h := (K n).toHistory.activeStage_before_next v hlt
    have heq : (⟨((K n).toHistory.activeStage v : ℕ) + 1, by omega⟩ :
        Fin ((K n).toHistory.eventCount + 1)) = j'.succ := by
      apply Fin.ext
      simp only [← hj', Fin.val_castSucc, Fin.val_succ]
    rwa [heq] at h
  have h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc := by
    rw [hj']
    exact (K n).toHistory.activeStage_mono hav
  have h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n) := by
    rw [hj']
    exact (K n).toHistory.activeStage_mono (hvt.trans (hsT n))
  have hs := DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq (seedTrace n) hj'.symm ((K n).toHistory.activeStage_mono hav)
    ((K n).toHistory.activeStage_mono (hvt.trans (hsT n))) h1 h2
  have hfn : (K n).toHistory.activeStage v ≤ j'.castSucc := le_of_eq hj'.symm
  have hjσ : j'.castSucc ≤ (K n).toHistory.activeStage (σ n) :=
    (le_of_eq hj').trans ((K n).toHistory.activeStage_mono hvt)
  have hzj := DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq tr₁ hj'.symm le_rfl ((K n).toHistory.activeStage_mono hvt)
    (hfn.trans le_rfl) hjσ
  refine hmain (K n) (T₀ n) (recordsK n) (hcanK n) e2 e3 e4 (hpinchK0 n) (recordsF n)
    (1 / ((n : ℝ) + 1)) (hδF n) e1 (max ((n : ℝ) + 1) (Q n)) (a₀ n)
    hQpos (fun x => (hHI n x).1)
    (fun x => (hHI n x).2) e5 j'
    (fun i hi y' t' ht hR' => hslabK n i y' t' ⟨ht.1, lt_min ht.2 (ht.2.trans_le
      ((LongTime.time_succ_le_of_castSucc_lt (K n) hi).trans (ht1.le.trans hvtK)))⟩
      ((le_max_right _ _).trans_lt hR')) v ht1 ht2
    (fun y' t' ht hR' => hslabK n j' y' t' ⟨ht.1, lt_min (ht.2.trans ht2) (ht.2.trans_le hvtK)⟩
      ((le_max_right _ _).trans_lt hR'))
    (R n) (ρV n) (hRpos n) e6 hΛv e8
    hT₀v _ hj'.symm
    (tr₁.point _ le_rfl _) _ _ hs _ (e12 x₁ hx₁ v hav hvt hv1 tr₁)
    ((tr₁.restrictFirst hfn hjσ).point j'.castSucc le_rfl hjσ) hzj ?_
  intro w hw hzw hRw
  have H := e13 j' v ht1 ht2 hv1 hv2 x₁ hx₁ hjσ (tr₁.restrictFirst hfn hjσ) h1 h2 w
    (hw.trans (hdistAdd _)) hzw hRw
  obtain ⟨u1, u2, u3, u4, u5⟩ := H
  exact ⟨u1, u2, u3, u4, fun i first hf z hz Btr v' hv' hBv' hg hR =>
    u5 (Fin.castLE (Nat.le_of_lt_succ j'.castSucc.isLt) i)
      (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j'.castSucc.isLt)) first)
      (Fin.le_def.mpr (Fin.le_def.mp hf)) (Fin.lt_def.mpr i.isLt) z hz
      ((K n).backwardPointTraceOfPrefix j'.castSucc Btr) v' hv' hBv' hg hR⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backward_scalar_bound_of_slice_data
    {ε : ℝ} (hεle : ε ≤ coneAccuracy) {κ C1 C2 : ℝ} (hκ : 0 < κ) {Ctime Cgrad : ℝ≥0}
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) {Cg : ℝ} (hCg : 1 ≤ Cg)
    {K : ℕ → RetainedCoreHistory.{u}}
    (hfin : ∀ n, (K n).time (Fin.last (K n).eventCount) < (K n).horizon)
    {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    (hG : ∀ n, G n = ((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl)
    {Q T₀ tK : ℕ → ℝ} {p pF : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n)}
    (recordsF : ∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n))
    {a₀ : ℕ → ℝ}
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((K n).initialMetric 0) x)
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hδF : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      (pF n).delta ((K n).time i.succ) ≤ 1 / ((n : ℝ) + 1))
    (hacc : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (p n).modelOrder)
    (hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
      ((recordsK n i hi).static b).neck.scale)
    (hbirthA : ∀ᶠ n in atTop, ∀ i hi b,
      1 ≤ a₀ n * ((recordsK n i hi).static b).neck.scale)
    (hpinchK0 : ∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
      ((K n).toHistory.event i).incoming.flow
      (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀ n)) phi)
    (hslabK : ∀ n (j₀ : Fin (K n).eventCount),
      ((K n).toHistory.event j₀).incoming.DerivativeBoundBefore Ctime (Q n)
        (min ((K n).time j₀.succ) (tK n)))
    (hpinchF : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩ Ici (T₀ n)) phi)
    (hderF : ∀ n, (G n).DerivativeBoundBefore Ctime (Q n) (min (K n).horizon (tK n)))
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (y : ∀ n, ((K n).toHistory.stageAt (σ
      n)).Carrier)
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hRn1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - B / R n)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n)
    (hTnK : ∀ n, (Tn n : ℝ) ≤ tK n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (ρV : ℕ → ℝ) (hρV : Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop)
    (hdistQC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n)
        (2 * D / Real.sqrt (R n)) (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
        (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v) ((K
        n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono hvs) x,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedTrace n).point ((K n).toHistory.activeStage v) ((K n).toHistory.activeStage_mono
              hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((K n).toHistory.activeStage v) le_rfl ((K n).toHistory.activeStage_mono hvs))
              ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n)) ((K
                n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n)))
    (hUVC : ∀ Rad B σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n) (2 * Dw / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ (j' : Fin (K n).toHistory.eventCount) (v : ℝ), (K n).toHistory.time j'.castSucc < v →
        v < (K n).toHistory.time j'.succ → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ
        n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : j'.castSucc ≤ (K n).toHistory.activeStage (σ n))
        (tr : BackwardPointTrace (K n).toHistory j'.castSucc ((K n).toHistory.activeStage (σ n)) hjσ
          x₁),
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ j'.castSucc)
        (h2 : j'.castSucc ≤ (K n).toHistory.activeStage (Tn n)) (w : ((K n).toHistory.stage
          j'.castSucc).Carrier),
        riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric v)
            ((seedTrace n).point j'.castSucc h1 h2) w ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n)) ((K
                n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal ((L n / 4 + Dd) / Real.sqrt (R n)) →
        riemannianEDistOf (((K n).toHistory.event j').incoming.flow.metric v)
            (tr.point j'.castSucc le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R n)) →
        R n ≤ ((K n).toHistory.event j').incoming.flow.scalar v w →
          (∀ x ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.metric v) w
                (Rad / Real.sqrt (((K n).toHistory.event j').incoming.flow.scalar v w)),
            Cg * R n < ((K n).toHistory.event j').incoming.flow.scalar v x →
            ∃ W : SpatialCanonicalWitness (((K n).toHistory.event j').incoming.flow.metric v)
              ε C1 C2 x, W.capTubeHasNeckChart ε) ∧
          (∀ x ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.metric v) w
                (Rad / Real.sqrt (((K n).toHistory.event j').incoming.flow.scalar v w)),
            ∀ v' ∈ Ioo ((K n).toHistory.time j'.castSucc) v,
            v - B / ((K n).toHistory.event j').incoming.flow.scalar v w ≤ v' →
            Cg * R n < ((K n).toHistory.event j').incoming.flow.scalar v' x →
            (v - v') * max (Cg * R n) (((K n).toHistory.event j').incoming.flow.scalar v x) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
              |Evolution.Curvature.scalarDifferential ((K n).toHistory.event j').incoming.flow v' x ξ| ≤
                Cgrad * ((K n).toHistory.event j').incoming.flow.scalar v' x *
                  Real.sqrt (((K n).toHistory.event j').incoming.flow.scalar v' x) *
                  Real.sqrt ((((K n).toHistory.event j').incoming.flow.metric v').inner x ξ ξ))
                    ∧
          (∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon),
            v - B / ((K n).toHistory.event j').incoming.flow.scalar v w ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
            (K n).toHistory.time j'.castSucc < τ → (τ : ℝ) < (K n).toHistory.time j'.succ →
            ∀ z ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.metric v) w
                  (Rad / Real.sqrt (((K n).toHistory.event j').incoming.flow.scalar v w)),
            (v - τ) * max (Cg * R n) (((K n).toHistory.event j').incoming.flow.scalar v z) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            ∀ zz : ((K n).toHistory.stageAt τ).Carrier, HEq zz z →
            ∀ b : ℝ, 0 < b → b ≤ ρV n → (K n).toHistory.isParabolicallyRmControlledBall τ zz b →
              ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((K n).toHistory.stageAt τ).Carrier
                  ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
                  (riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
                    zz b)) ∧
          (∀ x ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.metric v) w
                (Rad / Real.sqrt (((K n).toHistory.event j').incoming.flow.scalar v w)),
            ∀ v' ∈ Ioo ((K n).toHistory.time j'.castSucc) v,
            v - B / ((K n).toHistory.event j').incoming.flow.scalar v w ≤ v' →
            Cg * R n < ((K n).toHistory.event j').incoming.flow.scalar v' x →
            (v - v') * max (Cg * R n) (((K n).toHistory.event j').incoming.flow.scalar v x) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            |derivWithin (fun s => ((K n).toHistory.event j').incoming.flow.scalar s x)
                (Iic v') v'| ≤
              Ctime * ((K n).toHistory.event j').incoming.flow.scalar v' x ^ 2) ∧
          (∀ (i : Fin (K n).toHistory.eventCount) (first : Fin ((K n).toHistory.eventCount + 1))
              (hf : first ≤ i.castSucc) (hij : i.castSucc < j'.castSucc),
            ∀ z ∈ riemannianBallOf (((K n).toHistory.event j').incoming.flow.metric v) w
                (Rad / Real.sqrt (((K n).toHistory.event j').incoming.flow.scalar v w)),
            ∀ Btr : BackwardPointTrace (K n).toHistory first j'.castSucc (hf.trans hij.le) z,
            ∀ v' ∈ Ioo ((K n).toHistory.time i.castSucc) ((K n).toHistory.time i.succ),
            v - B / ((K n).toHistory.event j').incoming.flow.scalar v w ≤ v' →
            (v - v') * max (Cg * R n) (((K n).toHistory.event j').incoming.flow.scalar v z) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            Cg * R n < ((K n).toHistory.event i).incoming.flow.scalar v'
              (Btr.point i.castSucc hf hij.le) →
            |derivWithin (fun s => ((K n).toHistory.event i).incoming.flow.scalar s
                (Btr.point i.castSucc hf hij.le)) (Iic v') v'| ≤
              Ctime * ((K n).toHistory.event i).incoming.flow.scalar v'
                (Btr.point i.castSucc hf hij.le) ^ 2))
    (hUVCF : ∀ Rad B σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ Dw Dd T Kc : ℝ, 0 < Dw → 0 < Dd → -σ₁ < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n) (2 * Dw / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ (v : ℝ), (K n).time (Fin.last (K n).eventCount) < v →
        v < (K n).horizon → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ
        n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : (Fin.last (K n).eventCount) ≤ (K n).toHistory.activeStage (σ n))
        (tr : BackwardPointTrace (K n).toHistory (Fin.last (K n).eventCount) ((K
          n).toHistory.activeStage (σ n)) hjσ x₁),
      ∀ (h1 : (K n).toHistory.activeStage (aSeed n) ≤ (Fin.last (K n).eventCount))
        (h2 : (Fin.last (K n).eventCount) ≤ (K n).toHistory.activeStage (Tn n)) (w : ((K
          n).toHistory.stage (Fin.last (K n).eventCount)).Carrier),
        riemannianEDistOf ((G n).flow.metric v)
            ((seedTrace n).point (Fin.last (K n).eventCount) h1 h2) w ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n)) ((K
                n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal ((L n / 4 + Dd) / Real.sqrt (R n)) →
        riemannianEDistOf ((G n).flow.metric v)
            (tr.point (Fin.last (K n).eventCount) le_rfl hjσ) w < ENNReal.ofReal (Dd / Real.sqrt (R
              n)) →
        R n ≤ (G n).flow.scalar v w →
          (∀ x ∈ riemannianBallOf ((G n).flow.metric v) w
                (Rad / Real.sqrt ((G n).flow.scalar v w)),
            Cg * R n < (G n).flow.scalar v x →
            ∃ W : SpatialCanonicalWitness ((G n).flow.metric v)
              ε C1 C2 x, W.capTubeHasNeckChart ε) ∧
          (∀ x ∈ riemannianBallOf ((G n).flow.metric v) w
                (Rad / Real.sqrt ((G n).flow.scalar v w)),
            ∀ v' ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) v,
            v - B / (G n).flow.scalar v w ≤ v' →
            Cg * R n < (G n).flow.scalar v' x →
            (v - v') * max (Cg * R n) ((G n).flow.scalar v x) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
              |Evolution.Curvature.scalarDifferential (G n).flow v' x ξ| ≤
                Cgrad * (G n).flow.scalar v' x *
                  Real.sqrt ((G n).flow.scalar v' x) *
                  Real.sqrt (((G n).flow.metric v').inner x ξ ξ)) ∧
          (∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon),
            v - B / (G n).flow.scalar v w ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
            (K n).time (Fin.last (K n).eventCount) < τ → (τ : ℝ) < (K n).horizon →
            ∀ z ∈ riemannianBallOf ((G n).flow.metric v) w
                  (Rad / Real.sqrt ((G n).flow.scalar v w)),
            (v - τ) * max (Cg * R n) ((G n).flow.scalar v z) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            ∀ zz : ((K n).toHistory.stageAt τ).Carrier, HEq zz z →
            ∀ b : ℝ, 0 < b → b ≤ ρV n → (K n).toHistory.isParabolicallyRmControlledBall τ zz b →
              ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((K n).toHistory.stageAt τ).Carrier
                  ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
                  (riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
                    zz b)) ∧
          (∀ x ∈ riemannianBallOf ((G n).flow.metric v) w
                (Rad / Real.sqrt ((G n).flow.scalar v w)),
            ∀ v' ∈ Ioo ((K n).time (Fin.last (K n).eventCount)) v,
            v - B / (G n).flow.scalar v w ≤ v' →
            Cg * R n < (G n).flow.scalar v' x →
            (v - v') * max (Cg * R n) ((G n).flow.scalar v x) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            |derivWithin (fun s => (G n).flow.scalar s x) (Iic v') v'| ≤
              Ctime * (G n).flow.scalar v' x ^ 2) ∧
          (∀ (i : Fin (K n).eventCount) (first : Fin ((K n).eventCount + 1))
              (hf : first ≤ i.castSucc),
            ∀ z ∈ riemannianBallOf ((G n).flow.metric v) w
                (Rad / Real.sqrt ((G n).flow.scalar v w)),
            ∀ Btr : BackwardPointTrace (K n).toHistory first (Fin.last (K n).eventCount)
              (hf.trans (Fin.castSucc_lt_last i).le) z,
            ∀ v' ∈ Ioo ((K n).time i.castSucc) ((K n).time i.succ),
            v - B / (G n).flow.scalar v w ≤ v' →
            (v - v') * max (Cg * R n) ((G n).flow.scalar v z) ≤
              1 / (2 * max (Ctime : ℝ) 1) →
            Cg * R n < ((K n).toHistory.event i).incoming.flow.scalar v'
              (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le) →
            |derivWithin (fun s => ((K n).toHistory.event i).incoming.flow.scalar s
                (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le)) (Iic v') v'| ≤
              Ctime * ((K n).toHistory.event i).incoming.flow.scalar v'
                (Btr.point i.castSucc hf (Fin.castSucc_lt_last i).le) ^ 2)) :
    ∀ A Dd : ℝ, 0 < A → 0 < Dd → ∃ C : ℝ, ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ σ' : ℝ, σ' < 0 → ∀ Dw : ℝ, 0 < Dw → ∀ T Kc : ℝ, -σ' < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n)
        (2 * Dw / Real.sqrt (R n)) (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x₁ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ
        n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ x₂ ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n)) (σ
        n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hvt : v ≤ σ n), (v : ℝ) = σ n + σ' / R n →
      ∀ (tr₁ : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v) ((K
        n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono hvt) x₁)
        (tr₂ : BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v) ((K
          n).toHistory.activeStage (σ n))
          ((K n).toHistory.activeStage_mono hvt) x₂),
        metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            (tr₁.point ((K n).toHistory.activeStage v) le_rfl ((K n).toHistory.activeStage_mono
              hvt)) ≤ A * R n →
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            (tr₁.point ((K n).toHistory.activeStage v) le_rfl ((K n).toHistory.activeStage_mono
              hvt))
            (tr₂.point ((K n).toHistory.activeStage v) le_rfl ((K n).toHistory.activeStage_mono
              hvt)) <
          ENNReal.ofReal (Dd / Real.sqrt (R n)) →
        metricScalarAt ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            (tr₂.point ((K n).toHistory.activeStage v) le_rfl ((K n).toHistory.activeStage_mono
              hvt)) ≤
          C * R n := by
  obtain ⟨η₃, Cup, Lc, hη₃, hCup, hLc, hB⟩ :=
    EventData.ObservedHistory.backward_scalar_le_of_slice_dichotomy.{u}
  have hR1 : ∀ᶠ n in atTop, 1 ≤ R n := Eventually.of_forall fun n => by
    have h1 := hRn1 n
    have h3 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  refine hB K σ y R hRpos hR1 ?_
  intro A Dd hA hDd
  obtain ⟨QB, Dcap, D₂, Rad, Bw, hQB, hD₂, hcore⟩ :=
    EventData.ObservedHistory.slice_scalar_dichotomy_of_traced_region hεle hκ hphi hCg hη₃ hLc hfin hG recordsF
      hHI hcanK hδF hacc hrad hord hscaleK hbirthA hpinchK0 hslabK hpinchF hderF σ y R hRpos hRn1
      hT₀
      Tn aSeed haT hsT hTnK has pT seedTrace L hL hwin ρV hρV A Dd hA hDd
  refine ⟨QB, Dcap, D₂, hQB, hD₂, fun φ hφ σ₁ σ₂ h12 hσ₂ Dw hDw T Kc hT hKc htr => ?_⟩
  refine hcore (map φ atTop) hφ.tendsto_atTop σ₁ σ₂ h12 hσ₂ Dw hDw ?_
    (hUVC Rad Bw σ₁ σ₂ h12 hσ₂ φ hφ Dw Dd T Kc hDw hDd hT hKc htr)
    (hUVCF Rad Bw σ₁ σ₂ h12 hσ₂ φ hφ Dw Dd T Kc hDw hDd hT hKc htr)
  filter_upwards [hdistQC φ hφ Dw T Kc hDw (by linarith) hKc htr] with n hn
  intro x hx v hav hvs hv tr
  refine hn x hx v hav hvs ?_ tr
  have h1 : -T / R n ≤ σ₁ / R n := div_le_div_of_nonneg_right (by linarith) (hRpos n).le
  rw [sub_eq_add_neg, ← neg_div]
  linarith

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.backward_scalar_bound_of_guarded_selection
    {ε : ℝ} (hεle : ε ≤ coneAccuracy) {κ C1 C2 : ℝ} (hκ : 0 < κ) {Ctime' : ℝ≥0}
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) {Cg : ℝ} (hCg : 1 ≤ Cg)
    {K : ℕ → RetainedCoreHistory.{u}}
    (hfin : ∀ n, (K n).time (Fin.last (K n).eventCount) < (K n).horizon)
    {G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
      ((K n).time (Fin.last (K n).eventCount)) (K n).horizon}
    (hG : ∀ n, G n = ((K n).finalSlab (hfin n)).restrictIncoming le_rfl (hfin n) le_rfl)
    {Q T₀ tK : ℕ → ℝ} {p pF : ℕ → CutoffParameters}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n)}
    (recordsF : ∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n))
    {a₀ : ℕ → ℝ}
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((K n).initialMetric 0) x)
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hδF : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      (pF n).delta ((K n).time i.succ) ≤ 1 / ((n : ℝ) + 1))
    (hacc : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (p n).modelOrder)
    (hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
      ((recordsK n i hi).static b).neck.scale)
    (hbirthA : ∀ᶠ n in atTop, ∀ i hi b,
      1 ≤ a₀ n * ((recordsK n i hi).static b).neck.scale)
    (hpinchK0 : ∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
      ((K n).toHistory.event i).incoming.flow
      (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀ n)) phi)
    (hslabK : ∀ n (j₀ : Fin (K n).eventCount),
      ((K n).toHistory.event j₀).incoming.DerivativeBoundBefore Ctime' (Q n)
        (min ((K n).time j₀.succ) (tK n)))
    (hpinchF : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩ Ici (T₀ n)) phi)
    (hderF : ∀ n, (G n).DerivativeBoundBefore Ctime' (Q n) (min (K n).horizon (tK n)))
    (Kh : ℕ → EventData.ObservedHistory.{u}) (hKh : Kh = fun n => (K n).toHistory)
    (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier)
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hRn1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - B / R n)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n)
    (hTnK : ∀ n, (Tn n : ℝ) ≤ tK n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (ρV : ℕ → ℝ) (hρV : Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop)
    (hdistQC : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvs) x,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n)))
    (hC2 : 0 ≤ C2) {Aκ : ℝ} (r : ℕ → ℝ)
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
        (Kh n).HasSpatialCanonicalTimeControl ε C1 C2 Ctime' v z)
    (hroom : ∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (hdistσ : ∀ᶠ n in atTop,
      riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
          ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
            ((Kh n).activeStage_mono (hsT n))) (y n) +
        ENNReal.ofReal ((L n + 1) / Real.sqrt (R n)) ≤ ENNReal.ofReal (Aκ * r n))
    (hκR : ∀ᶠ n in atTop, ∀ (j : Fin (Kh n).eventCount) (c : ((Kh n).stage j.castSucc).Carrier)
      (U : Set ((Kh n).stage j.castSucc).Carrier) (a t ρU : ℝ),
      (Tn n : ℝ) - r n ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
      (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
        ∀ z ∈ U, ∀ zz cc : ((Kh n).stageAt τ).Carrier, HEq zz z → HEq cc c →
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) cc zz <
            ENNReal.ofReal ρU) →
      (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
        ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((Kh n).stageAt τ).Carrier, HEq cc c →
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
              ((seedTrace n).point ((Kh n).activeStage τ) ((Kh n).activeStage_mono hav)
                ((Kh n).activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
            ENNReal.ofReal (Aκ * r n)) →
      ∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
        ∀ z ∈ U, ∀ zz : ((Kh n).stageAt τ).Carrier, HEq zz z →
        ∀ b : ℝ, 0 < b → b ≤ ρV n → (Kh n).isParabolicallyRmControlledBall τ zz b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh n).stageAt τ).Carrier
              ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
              (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b))
    (hκRF : ∀ᶠ n in atTop, ∀ (c : ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier)
      (U : Set ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier) (a t ρU : ℝ),
      (Tn n : ℝ) - r n ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
      (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Kh n).time (Fin.last (Kh n).eventCount) < τ → (τ : ℝ) < (Kh n).horizon →
        ∀ z ∈ U, ∀ zz cc : ((Kh n).stageAt τ).Carrier, HEq zz z → HEq cc c →
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) cc zz <
            ENNReal.ofReal ρU) →
      (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Kh n).time (Fin.last (Kh n).eventCount) < τ → (τ : ℝ) < (Kh n).horizon →
        ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((Kh n).stageAt τ).Carrier, HEq cc c →
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
              ((seedTrace n).point ((Kh n).activeStage τ) ((Kh n).activeStage_mono hav)
                ((Kh n).activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
            ENNReal.ofReal (Aκ * r n)) →
      ∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Kh n).time (Fin.last (Kh n).eventCount) < τ → (τ : ℝ) < (Kh n).horizon →
        ∀ z ∈ U, ∀ zz : ((Kh n).stageAt τ).Carrier, HEq zz z →
        ∀ b : ℝ, 0 < b → b ≤ ρV n → (Kh n).isParabolicallyRmControlledBall τ zz b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh n).stageAt τ).Carrier
              ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
              (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b))
    {rX : ℝ} (hrX : 0 < rX)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) rX)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - rX ^ 2)
    (aP : ℕ → ℝ) (haP : ∀ n, 0 ≤ aP n)
    (hpin : ∀ n (s : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt s).Carrier),
      InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage s) s) (aP n + s) x)
    (hRa : ∀ n, 1 ≤ R n * aSeed n)
    (T₀X : ℕ → ℝ) (hT₀X : ∀ n, T₀X n ≤ aSeed n)
    (hOldX : ∀ n (e : Fin (Kh n).eventCount), T₀X n ≤ (Kh n).time e.succ →
      ((Kh n).event e).old = ((Kh n).event e).transition.trace.retainedCore)
    :
    ∀ A Dd : ℝ, 0 < A → 0 < Dd → ∃ C : ℝ, ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ σ' : ℝ, σ' < 0 → ∀ Dw : ℝ, 0 < Dw → ∀ T K : ℝ, -σ' < T → 0 ≤ K →
      (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * Dw / Real.sqrt (R n))
        (T / R n) (K * R n)) →
      ∀ᶠ n in map φ atTop,
      ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ x₂ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hvt : v ≤ σ n), (v : ℝ) = σ n + σ' / R n →
      ∀ (tr₁ : BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvt) x₁)
        (tr₂ : BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvt) x₂),
        metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
            (tr₁.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) ≤ A * R n →
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            (tr₁.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt))
            (tr₂.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) <
          ENNReal.ofReal (Dd / Real.sqrt (R n)) →
        metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
            (tr₂.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) ≤
          C * R n := by
  subst hKh
  have hUVC := EventData.ObservedHistory.hasSpatialCanonicalTimeControl_of_guardedSelection (Ctime' := Ctime') (Cg := Cg) hC2
    (fun n => (K n).toHistory) Tn aSeed σ haT hsT has pT seedTrace y R L r ρV hRpos hL hgood hwin
    hroom hdistσ hκR rfl hCg hRn1 hcanK hacc hrad hord hscaleK hslabK hTnK hT₀ hrX hsmall hclock
    aP haP hpin hRa T₀X hT₀X hOldX
  have hUVCF := EventData.ObservedHistory.terminal_slab_scalar_control_of_guarded_selection (Ctime' := Ctime') (Cg := Cg)
      hC2
    hfin hG Tn aSeed σ haT hsT has pT seedTrace y R L r ρV hRpos hL hgood hwin hroom hdistσ hκRF
    hCg hRn1 hrX hsmall hclock aP haP hpin hRa hcanK hacc hrad hord hscaleK hslabK hderF hTnK hT₀
    T₀X hT₀X hOldX
  exact EventData.ObservedHistory.backward_scalar_bound_of_slice_data hεle hκ hphi hCg hfin hG
    recordsF hHI hcanK hδF hacc hrad hord hscaleK hbirthA hpinchK0 hslabK hpinchF hderF σ y R hRpos
    hRn1 hT₀ Tn aSeed haT hsT hTnK has pT seedTrace L hL hwin ρV hρV hdistQC hUVC hUVCF

end DifferentialGeometry.RicciFlow.Surgery.Topology
