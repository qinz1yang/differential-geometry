module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaBarrierWindowCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.PhysicalWeightedMinimumPort
public import DifferentialGeometry.Geometry.Geodesic.ConformalPlane.CompleteMinimizingGeodesic
public import DifferentialGeometry.Topology.Semicontinuity.Semicontinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaReducedLength

@[expose] public section
section KappaClockAttainSource

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem physicalWeightedCost_exists_min_at_clock
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    (T B Bsharp r A v : ℝ) (hr : 0 < r) (hv : 0 < v)
    (hroom : (2 * Bsharp / 3) * v ^ 3 < r)
    (hupper : T ∈ H.stageDomain last)
    (hscalar : ∀ j : H.StageInterval first last,
      ∀ s ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      ∀ y : (H.stage j.val).Carrier,
        -B ≤ metricScalarAt (H.stageMetric j.val (T - s ^ 2)) y)
    (hsharp : ∀ j : H.StageInterval first last,
      ∀ s ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val),
      ∀ y : (H.stage j.val).Carrier,
        -Bsharp ≤ metricScalarAt (H.stageMetric j.val (T - s ^ 2)) y)
    (x : (H.stage last).Carrier) (O : (H.stage first).Carrier) :
    ∃ q : (H.stage first).Carrier,
      sInf (Set.range (H.physicalWeightedCost first last hle T B r A v x O)) =
        H.physicalWeightedCost first last hle T B r A v x O q := by
  classical
  let X := (H.stage first).Carrier
  let cost : X → WithTop ℝ := fun z => H.regularizedCost first last hle T B 0 v x z
  let dist : X → ENNReal := fun z => riemannianEDistOf (H.stageMetric first (T - v ^ 2)) O z
  let shift : ℝ := A * (1 - 2 * v ^ 2 / r ^ 2)
  let arg : X → ℝ := fun z => (dist z).toReal / r - shift
  let phi := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.value
  let W : X → WithTop ℝ := fun z => H.physicalWeightedCost first last hle T B r A v x O z
  let κ : ℝ := r - (2 * Bsharp / 3) * v ^ 3
  have hκ : 0 < κ := sub_pos.mpr hroom
  have hρ : 0 < 2 * v * κ := by positivity
  have hdist : Continuous dist :=
    DifferentialGeometry.Geometry.continuous_riemannianEDistOf _ O
  have hupper' : T - (0 : ℝ) ^ 2 ∈ H.stageDomain last := by
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using hupper
  have hcost : LowerSemicontinuous cost :=
    H.lowerSemicontinuous_regularizedCost first last hle T B 0 v hupper' hscalar x
  have hcostfloor (z : X) : ((-(2 * Bsharp / 3) * v ^ 3 : ℝ) : WithTop ℝ) ≤ cost z := by
    dsimp only [cost]
    rw [H.regularizedCost_congr_scalar_lower_bound first last hle T B Bsharp 0 v
      hscalar hsharp x z]
    simpa only [zero_pow (by decide : 3 ≠ 0), sub_zero] using
      H.regularizedCost_ge first last hle T Bsharp 0 v x z
  have hshifted (z : X) (L : ℝ) (hL : cost z = (L : WithTop ℝ)) :
      2 * v * κ ≤ 2 * v * L + 2 * r * v := by
    have hl := hcostfloor z
    rw [hL] at hl
    have hl' := WithTop.coe_le_coe.mp hl
    have hLr : κ ≤ L + r := by dsimp only [κ]; linarith
    nlinarith
  have hargInside (z : X) (hz : dist z < ENNReal.ofReal (r * (shift + 1 / 10))) :
      arg z < 1 / 10 := by
    have hd := ENNReal.toReal_lt_of_lt_ofReal hz
    dsimp only [arg]
    apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ hr).mpr
    nlinarith
  have hWformula (z : X) (hz : dist z < ENNReal.ofReal (r * (shift + 1 / 10))) :
      W z = WithTop.map (fun L : ℝ => phi (arg z) * (2 * v * L + 2 * r * v)) (cost z) := by
    simp only [W, physicalWeightedCost, cost, phi, arg, dist, shift, ite_eq_left hz]
  have hnonneg (z : X) : (0 : WithTop ℝ) ≤ W z := by
    by_cases hz : dist z < ENNReal.ofReal (r * (shift + 1 / 10))
    · rw [hWformula z hz]
      cases hL : cost z using WithTop.recTopCoe with
      | top => simp only [WithTop.map_top]; exact le_top
      | coe L =>
        have hZ := hshifted z L hL
        have hp := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.pos (hargInside z hz)
        simp only [WithTop.map_coe]
        exact WithTop.coe_le_coe.mpr (mul_nonneg hp.le (hρ.le.trans hZ))
    · simp only [W, physicalWeightedCost, dist, shift, ite_eq_right hz]
      exact le_top
  have hcompact (bound : ℝ) : IsCompact {z : X | W z ≤ (bound : WithTop ℝ)} := by
    obtain ⟨θ, hθ, hphiθ⟩ : ∃ θ : ℝ, θ < 1 / 10 ∧ bound / (2 * v * κ) < phi θ := by
      have he := (DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.tendsto_at_pole.eventually
        (eventually_gt_atTop (bound / (2 * v * κ)))).and self_mem_nhdsWithin
      obtain ⟨θ, hp, hθ⟩ := he.exists
      exact ⟨θ, hθ, hp⟩
    let Rθ : ℝ := r * (shift + θ)
    let K : Set X := {z | 0 ≤ Rθ ∧ dist z ≤ ENNReal.ofReal Rθ}
    have hKclosed : IsClosed K :=
      isClosed_const.inter (isClosed_le hdist continuous_const)
    have hKcompact : IsCompact K := hKclosed.isCompact
    have hcapture (z : X) (hz : W z ≤ (bound : WithTop ℝ)) : z ∈ K := by
      have hinside : dist z < ENNReal.ofReal (r * (shift + 1 / 10)) := by
        by_contra hnot
        have htop : W z = ⊤ := by
          simp only [W, physicalWeightedCost, dist, shift, ite_eq_right hnot]
        exact WithTop.not_top_le_coe bound (htop ▸ hz)
      have harg := hargInside z hinside
      have hfinite : cost z ≠ ⊤ := by
        intro htop
        rw [hWformula z hinside, htop, WithTop.map_top] at hz
        exact WithTop.not_top_le_coe bound hz
      obtain ⟨L, hL⟩ := WithTop.ne_top_iff_exists.mp hfinite
      have hreal : phi (arg z) * (2 * v * L + 2 * r * v) ≤ bound := by
        rw [hWformula z hinside, ← hL, WithTop.map_coe] at hz
        exact WithTop.coe_le_coe.mp hz
      have hZ := hshifted z L hL.symm
      have hargθ : arg z < θ := by
        by_contra hnot
        have hp := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.monotoneOn hθ harg
          (le_of_not_gt hnot)
        have hp0 := DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.pos harg
        have hlow := mul_le_mul_of_nonneg_left hZ hp0.le
        have hmul := mul_le_mul_of_nonneg_right hp hρ.le
        have hstrict := (div_lt_iff₀ hρ).mp hphiθ
        nlinarith
      have hrealDist : (dist z).toReal < Rθ := by
        have hh := (div_lt_iff₀ hr).mp ((sub_lt_iff_lt_add).mp hargθ)
        dsimp only [arg, Rθ] at hh ⊢
        nlinarith
      have hRpos : 0 < Rθ := (ENNReal.toReal_nonneg).trans_lt hrealDist
      exact ⟨hRpos.le, (ENNReal.lt_ofReal_iff_toReal_lt
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hinside.le)).mpr hrealDist |>.le⟩
    have hKarg (z : K) : arg z.val ≤ θ := by
      have hd := ENNReal.toReal_le_of_le_ofReal z.property.1 z.property.2
      dsimp only [arg]
      apply (sub_le_iff_le_add).mpr
      apply (div_le_iff₀ hr).mpr
      dsimp only [Rθ] at hd
      nlinarith
    have hKinside (z : K) : dist z.val < ENNReal.ofReal (r * (shift + 1 / 10)) := by
      have hRlt : Rθ < r * (shift + 1 / 10) := by
        dsimp only [Rθ]
        nlinarith
      have hRpos : 0 < r * (shift + 1 / 10) := z.property.1.trans_lt hRlt
      exact z.property.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hRpos).mpr hRlt)
    have hKdist : Continuous (fun z : K => (dist z.val).toReal) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      have hcomp : ContinuousAt (fun z : K => dist z.val) z :=
        hdist.continuousAt.comp continuous_subtype_val.continuousAt
      exact (ENNReal.continuousAt_toReal
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top z.property.2)).comp
        (f := fun z : K => dist z.val) (x := z) hcomp
    have hKphi : Continuous (fun z : K => phi (arg z.val)) :=
      DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.contDiffOn.continuousOn.comp_continuous
        ((hKdist.div_const r).sub continuous_const)
        (fun z => (hKarg z).trans_lt hθ)
    have hKlsc : LowerSemicontinuous (fun z : K => W z.val) := by
      have hh := DifferentialGeometry.Topology.lowerSemicontinuous_positive_affine_map
        (fun z : K => cost z.val) (hcost.comp continuous_subtype_val)
        (fun z : K => phi (arg z.val) * (2 * v))
        (fun z : K => phi (arg z.val) * (2 * r * v))
        (hKphi.mul continuous_const)
        (hKphi.mul continuous_const)
        (fun z => mul_pos (DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier.pos
          ((hKarg z).trans_lt hθ)) (mul_pos (by norm_num) hv))
      convert hh using 1
      funext z
      rw [hWformula z.val (hKinside z)]
      congr 1
      funext L
      ring
    have hclosed : IsClosed {z : K | W z.val ≤ (bound : WithTop ℝ)} :=
      lowerSemicontinuous_iff_isClosed_preimage.mp hKlsc _
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hKcompact
    have himg := hclosed.isCompact.image continuous_subtype_val
    convert himg using 1
    ext z
    constructor
    · intro hz
      exact ⟨⟨z, hcapture z hz⟩, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz
  have hWlsc : LowerSemicontinuous W := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro bound
    cases bound using WithTop.recTopCoe with
    | top => simpa only [Iic_top, preimage_univ] using isClosed_univ
    | coe bound => exact (hcompact bound).isClosed
  have hbdd : BddBelow (range W) := ⟨0, by rintro _ ⟨y, rfl⟩; exact hnonneg y⟩
  obtain ⟨y, _, hy⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨O, mem_univ O⟩ isCompact_univ (hWlsc.lowerSemicontinuousOn univ)
  refine ⟨y, le_antisymm (csInf_le hbdd (mem_range_self y)) ?_⟩
  apply le_csInf ⟨_, mem_range_self O⟩
  rintro _ ⟨z, rfl⟩
  exact hy (mem_univ z)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end KappaClockAttainSource

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def WindowBarrierSpec (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (a₀ E A r₀ qcan Λ ρ : ℝ) (Ctime : ℝ≥0) (c : ℝ × ℝ × ℝ × ℕ) : Prop :=
  0 < c.1 ∧ 0 < c.2.1 ∧ 0 < c.2.2.1 ∧
  ∀ (H : EventData.ObservedHistory.{u}), Nonempty (InitialIdentification P₀ g₀ H) →
  ∀ (parameters : CutoffParameters),
    c.2.2.2 ≤ parameters.modelOrder → c.2.2.1 ≤ parameters.modelRadius →
    parameters.modelAccuracy ≤ c.2.1 → parameters.recenterConstant ≤ Λ →
  ∀ records : ∀ j, GeometricCutoffRecord H j parameters,
    (∀ i b, ((records i).static b).hasCanonicalWindow) →
  ∀ (t : Icc (0 : ℝ) H.horizon),
    (∀ j : Fin H.eventCount, t.val - E ^ 2 ≤ H.time j.succ → H.time j.succ ≤ t.val →
      parameters.delta (H.time j.succ) ≤ c.1) →
    (∀ j : Fin H.eventCount, t.val - E ^ 2 ≤ H.time j.succ → H.time j.succ ≤ t.val →
      parameters.neckRadius (H.time j.succ) ≤ ρ) →
    (∀ (j : Fin (H.eventCount + 1)) (y : (H.stage j).Carrier), t.val - E ^ 2 ≤ H.time j →
      ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s < t.val →
        qcan < metricScalarAt (H.stageMetric j s) y →
          |derivWithin (fun z => metricScalarAt (H.stageMetric j z) y) (Iic s) s| ≤
            Ctime * metricScalarAt (H.stageMetric j s) y ^ 2) →
  ∀ (p : (H.stageAt t).Carrier), H.isParabolicallyRmControlledBall t p r₀ →
  ∀ (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ), v ≤ E →
  ∀ q : (H.stage first).Carrier,
    H.regularizedCost first (H.activeStage t) hle t (3 / a₀) 0 v p q < (A : WithTop ℝ) →
    q ∈ H.regularMinimizerEndpoints first (H.activeStage t) hle t (3 / a₀) v p

theorem exists_windowBarrierSpec (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ a₀ : ℝ, 0 < a₀ ∧
    (∀ (H : EventData.ObservedHistory.{u}), InitialIdentification P₀ g₀ H →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) ∧
        ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) ∧
    ∀ (E A r₀ qcan Λ ρ : ℝ) (Ctime : ℝ≥0), 0 ≤ E → 0 < r₀ → 0 < qcan → 0 < Λ → 0 < ρ →
    ∃ c : ℝ × ℝ × ℝ × ℕ, WindowBarrierSpec P₀ g₀ a₀ E A r₀ qcan Λ ρ Ctime c := by
  obtain ⟨a₀, ha₀, hinitial⟩ := exists_pos_fixedHamiltonIveyRegion_for_identified_histories P₀ g₀
  refine ⟨a₀, ha₀, hinitial, ?_⟩
  intro E A r₀ qcan Λ ρ Ctime hE hr₀ hqcan hΛ hρ
  obtain ⟨m₀, R₀, ε₀, δ₀, hR₀, hε₀, hδ₀, hbarrier⟩ :=
    EventData.ObservedHistory.exists_window_regularCrossing_minimizer.{u}
      A E r₀ qcan a₀ Λ ρ Ctime hE hr₀ hqcan ha₀ hΛ hρ
  refine ⟨(δ₀, ε₀, R₀, m₀), hδ₀, hε₀, hR₀, ?_⟩
  intro H hid parameters hm hradius haccuracy hrecenter records hcanonical t hδ hρp hderiv
    p hball first hle v hvE q hcost
  obtain ⟨identification⟩ := hid
  have hstart := hinitial H identification
  exact hbarrier H parameters hm hradius haccuracy hrecenter records hstart.1 hstart.2 t hδ hρp
    hderiv p hball first hle v hvE (fun i _ _ b => hcanonical i b) q hcost

def windowBarrierA₀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) : ℝ :=
  Classical.choose (exists_windowBarrierSpec P₀ g₀)

theorem windowBarrierA₀_spec (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    0 < windowBarrierA₀ P₀ g₀ ∧
    (∀ (H : EventData.ObservedHistory.{u}), InitialIdentification P₀ g₀ H →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) (windowBarrierA₀ P₀ g₀) x) ∧
        ∀ x, -3 / windowBarrierA₀ P₀ g₀ ≤ metricScalarAt (H.initialMetric 0) x) ∧
    ∀ (E A r₀ qcan Λ ρ : ℝ) (Ctime : ℝ≥0), 0 ≤ E → 0 < r₀ → 0 < qcan → 0 < Λ → 0 < ρ →
    ∃ c : ℝ × ℝ × ℝ × ℕ,
      WindowBarrierSpec P₀ g₀ (windowBarrierA₀ P₀ g₀) E A r₀ qcan Λ ρ Ctime c :=
  Classical.choose_spec (exists_windowBarrierSpec P₀ g₀)

def windowBarrierConsts (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (E A r₀ qcan Λ ρ : ℝ) (Ctime : ℝ≥0) : ℝ × ℝ × ℝ × ℕ :=
  if h : 0 ≤ E ∧ 0 < r₀ ∧ 0 < qcan ∧ 0 < Λ ∧ 0 < ρ then
    Classical.choose ((windowBarrierA₀_spec P₀ g₀).2.2 E A r₀ qcan Λ ρ Ctime h.1 h.2.1
      h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else (1, 1, 1, 0)

theorem windowBarrierConsts_spec (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    {E A r₀ qcan Λ ρ : ℝ} (Ctime : ℝ≥0) (hE : 0 ≤ E) (hr₀ : 0 < r₀) (hqcan : 0 < qcan)
    (hΛ : 0 < Λ) (hρ : 0 < ρ) :
    WindowBarrierSpec P₀ g₀ (windowBarrierA₀ P₀ g₀) E A r₀ qcan Λ ρ Ctime
      (windowBarrierConsts P₀ g₀ E A r₀ qcan Λ ρ Ctime) := by
  have h : 0 ≤ E ∧ 0 < r₀ ∧ 0 < qcan ∧ 0 < Λ ∧ 0 < ρ := ⟨hE, hr₀, hqcan, hΛ, hρ⟩
  unfold windowBarrierConsts
  rw [dite_eq_left h]
  exact Classical.choose_spec ((windowBarrierA₀_spec P₀ g₀).2.2 E A r₀ qcan Λ ρ Ctime
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

theorem scalarFloor_min (R : RetainedCoreHistory.{u}) {Bf a₀ : ℝ} (ha₀ : 0 < a₀)
    (hBf : ScalarFloor R Bf) {params : CutoffParameters}
    (records : ∀ i, GeometricCutoffRecord R.toHistory i params)
    (hfixed : ∀ x, InFixedHamiltonIveyRegion (R.toHistory.initialMetric 0) a₀ x)
    (hscalar : ∀ x, -3 / a₀ ≤ metricScalarAt (R.toHistory.initialMetric 0) x) :
    ∀ (j : Fin (R.toHistory.eventCount + 1)), ∀ s ∈ R.toHistory.stageDomain j,
      ∀ y : (R.toHistory.stage j).Carrier,
        -(min Bf (3 / a₀)) ≤ metricScalarAt (R.toHistory.stageMetric j s) y := by
  intro j s hs y
  have hHI := (R.toHistory.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hfixed
    hscalar).1 j s hs y
  have hs0 : 0 ≤ s := (R.toHistory.stageDomain_subset j hs).1
  have hratio : 3 / (a₀ + s) ≤ 3 / a₀ :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) ha₀ (le_add_of_nonneg_right hs0)
  have h1 : -(3 / a₀) ≤ metricScalarAt (R.toHistory.stageMetric j s) y :=
    (show -(3 / a₀) ≤ -3 / (a₀ + s) by simpa only [neg_div] using neg_le_neg hratio).trans
      hHI.2
  have h2 : -Bf ≤ metricScalarAt (R.toHistory.stageMetric j s) y := hBf j s hs y
  rw [neg_le]
  rw [neg_le] at h1 h2
  exact le_min h2 h1

theorem windowBarrier_slice {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (R : RetainedCoreHistory.{u}) (hid : Nonempty (InitialIdentification P g R.toHistory))
    (params : CutoffParameters) (records : ∀ i, GeometricCutoffRecord R.toHistory i params)
    (hcanon : ∀ i b, ((records i).static b).hasCanonicalWindow)
    {E A r₀ qcan ρ : ℝ} {Ctime : ℝ≥0} (hE : 0 ≤ E) (hr₀ : 0 < r₀) (hqcan : 0 < qcan)
    (hρ : 0 < ρ)
    (haccuracy : params.modelAccuracy ≤
      (windowBarrierConsts P g E A r₀ qcan params.recenterConstant ρ Ctime).2.1)
    (hradius : (windowBarrierConsts P g E A r₀ qcan params.recenterConstant ρ Ctime).2.2.1
      ≤ params.modelRadius)
    (horder : (windowBarrierConsts P g E A r₀ qcan params.recenterConstant ρ Ctime).2.2.2
      ≤ params.modelOrder)
    (t : Icc (0 : ℝ) R.toHistory.horizon)
    (hδ : ∀ j : Fin R.toHistory.eventCount, t.val - E ^ 2 ≤ R.toHistory.time j.succ →
      R.toHistory.time j.succ ≤ t.val → params.delta (R.toHistory.time j.succ) ≤
        (windowBarrierConsts P g E A r₀ qcan params.recenterConstant ρ Ctime).1)
    (hneck : ∀ j : Fin R.toHistory.eventCount, t.val - E ^ 2 ≤ R.toHistory.time j.succ →
      R.toHistory.time j.succ ≤ t.val → params.neckRadius (R.toHistory.time j.succ) ≤ ρ)
    (hderiv : ∀ (j : Fin (R.toHistory.eventCount + 1)) (y : (R.toHistory.stage j).Carrier),
      t.val - E ^ 2 ≤ R.toHistory.time j →
      ∀ s ∈ Ioo (R.toHistory.time j) (R.toHistory.stageEndTime j), s < t.val →
        qcan < metricScalarAt (R.toHistory.stageMetric j s) y →
          |derivWithin (fun z => metricScalarAt (R.toHistory.stageMetric j z) y) (Iic s) s| ≤
            Ctime * metricScalarAt (R.toHistory.stageMetric j s) y ^ 2)
    (x : (R.toHistory.stageAt t).Carrier)
    (hball : R.toHistory.isParabolicallyRmControlledBall t x r₀)
    {Bf : ℝ} (hBf : ScalarFloor R Bf)
    (s : Icc (0 : ℝ) R.toHistory.horizon) (q : (R.toHistory.stageAt s).Carrier)
    (hvE : Real.sqrt ((t : ℝ) - s) ≤ E)
    (hcost : sliceCost R Bf t s x q < (A : WithTop ℝ)) :
    IsRegularMinimizerEnd R Bf t s x q := by
  have hΛ : 0 < params.recenterConstant :=
    lt_of_lt_of_le (by norm_num) params.recenterConstant_ge_four
  obtain ⟨ha₀, hinit, -⟩ := windowBarrierA₀_spec P g
  set a₀ := windowBarrierA₀ P g
  obtain ⟨identification⟩ := hid
  have hstart := hinit R.toHistory identification
  have hfloor := scalarFloor_min R ha₀ hBf records hstart.1 hstart.2
  have hspec := (windowBarrierConsts_spec P g (A := A) Ctime hE hr₀ hqcan hΛ hρ).2.2.2
  unfold sliceCost at hcost
  split_ifs at hcost with hle
  · rw [EventData.ObservedHistory.regularizedCost_eq_of_scalar_lower_bound_le hfloor _ _ hle _
      (min_le_left Bf (3 / a₀)) (min_le_right Bf (3 / a₀))] at hcost
    have hmem := hspec R.toHistory ⟨identification⟩ params horder hradius haccuracy le_rfl
      records hcanon t hδ hneck hderiv x hball (R.toHistory.activeStage s) hle
      (Real.sqrt ((t : ℝ) - s)) hvE q hcost
    refine ⟨hle, ?_⟩
    rw [EventData.ObservedHistory.regularMinimizerEndpoints_eq_of_scalar_lower_bound_le hfloor _ _ hle _
      (min_le_left Bf (3 / a₀)) (min_le_right Bf (3 / a₀))]
    exact hmem
  · exact absurd hcost (not_lt.mpr le_top)

theorem cutoffValue_attained {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (R : RetainedCoreHistory.{u}) (hid : Nonempty (InitialIdentification P g R.toHistory))
    {params : CutoffParameters} (records : ∀ i, GeometricCutoffRecord R.toHistory i params)
    {Bf : ℝ} (hBf : ScalarFloor R Bf) {r A : ℝ}
    {t b : Icc (0 : ℝ) R.toHistory.horizon} (hbt : b ≤ t) {p : (R.toHistory.stageAt t).Carrier}
    (seedTrace : BackwardPointTrace R.toHistory (R.toHistory.activeStage b)
      (R.toHistory.activeStage t) (R.toHistory.activeStage_mono hbt) p)
    (x : (R.toHistory.stageAt t).Carrier) {v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (hv2 : v ^ 2 ≤ r ^ 2 / 2) (hT : 2 * r ^ 2 < (t : ℝ))
    (h : b ≤ clockSlice R t v ∧ clockSlice R t v ≤ t) :
    ∃ q, cutoffValue R Bf r A hbt seedTrace x v q =
      cutoffMin R Bf r A hbt seedTrace x v := by
  obtain ⟨a₀, ha₀, hinitial⟩ := exists_pos_fixedHamiltonIveyRegion_for_identified_histories P g
  obtain ⟨identification⟩ := hid
  have hstart := hinitial R.toHistory identification
  have hHI := (R.toHistory.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hstart.1
    hstart.2).1
  have hle : R.toHistory.activeStage (clockSlice R t v) ≤ R.toHistory.activeStage t :=
    R.toHistory.activeStage_mono h.2
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hT0 : 0 < (t : ℝ) := by linarith
  have hden : 0 < a₀ + (t : ℝ) / 2 := by positivity
  have hvr : v < r := by nlinarith [mul_pos hv hr]
  have hroom : (2 * (3 / (a₀ + (t : ℝ) / 2)) / 3) * v ^ 3 < r := by
    have hkey : 2 * v ^ 3 < r * (a₀ + (t : ℝ) / 2) := by nlinarith [mul_pos hv hr]
    have heq : (2 * (3 / (a₀ + (t : ℝ) / 2)) / 3) * v ^ 3 = 2 * v ^ 3 / (a₀ + (t : ℝ) / 2) := by
      field_simp
    rw [heq]
    exact (div_lt_iff₀ hden).mpr hkey
  have hscalar (j : R.toHistory.StageInterval (R.toHistory.activeStage (clockSlice R t v))
      (R.toHistory.activeStage t)) (s : ℝ)
      (hs : s ∈ Ioo (R.toHistory.regularizedStageStart (t : ℝ) 0 j.val)
        (R.toHistory.regularizedStageEnd (t : ℝ) v j.val))
      (y : (R.toHistory.stage j.val).Carrier) :
      -Bf ≤ metricScalarAt (R.toHistory.stageMetric j.val ((t : ℝ) - s ^ 2)) y :=
    hBf j.val ((t : ℝ) - s ^ 2) (R.toHistory.mapsTo_regularizedStage_Ioo (t : ℝ) 0 v j.val hs) y
  have hsharp (j : R.toHistory.StageInterval (R.toHistory.activeStage (clockSlice R t v))
      (R.toHistory.activeStage t)) (s : ℝ)
      (hs : s ∈ Ioo (R.toHistory.regularizedStageStart (t : ℝ) 0 j.val)
        (R.toHistory.regularizedStageEnd (t : ℝ) v j.val))
      (y : (R.toHistory.stage j.val).Carrier) :
      -(3 / (a₀ + (t : ℝ) / 2)) ≤
        metricScalarAt (R.toHistory.stageMetric j.val ((t : ℝ) - s ^ 2)) y := by
    have hs0 : 0 ≤ s := (Real.sqrt_nonneg _).trans hs.1.le
    have hend : R.toHistory.regularizedStageEnd (t : ℝ) v j.val ≤ v := by
      have hh : (t : ℝ) - max ((t : ℝ) - v ^ 2) (R.toHistory.time j.val) ≤ v ^ 2 := by
        have hm := le_max_left ((t : ℝ) - v ^ 2) (R.toHistory.time j.val)
        linarith
      exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq hv.le)
    have hsv : s ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hs0 (hs.2.le.trans hend) 2
    have hrecent : (t : ℝ) / 2 ≤ (t : ℝ) - s ^ 2 := by linarith
    have htimeDen : 0 < a₀ + ((t : ℝ) - s ^ 2) := by linarith
    have hR := (hHI j.val ((t : ℝ) - s ^ 2)
      (R.toHistory.mapsTo_regularizedStage_Ioo (t : ℝ) 0 v j.val hs) y).2
    have hnear : 3 / (a₀ + ((t : ℝ) - s ^ 2)) ≤ 3 / (a₀ + (t : ℝ) / 2) := by
      apply (div_le_div_iff₀ htimeDen hden).mpr
      linarith
    exact (show -(3 / (a₀ + (t : ℝ) / 2)) ≤ -3 / (a₀ + ((t : ℝ) - s ^ 2)) by
      simpa only [neg_div] using neg_le_neg hnear).trans hR
  obtain ⟨q, hq⟩ := EventData.ObservedHistory.physicalWeightedCost_exists_min_at_clock R.toHistory
    (R.toHistory.activeStage (clockSlice R t v)) (R.toHistory.activeStage t) hle (t : ℝ) Bf
    (3 / (a₀ + (t : ℝ) / 2)) r A v hr hv hroom (R.toHistory.activeStage_mem t) hscalar hsharp x
    (seedTrace.point (R.toHistory.activeStage (clockSlice R t v))
      (R.toHistory.activeStage_mono h.1) (R.toHistory.activeStage_mono h.2))
  have hfun : cutoffValue R Bf r A hbt seedTrace x v =
      fun q => R.toHistory.physicalWeightedCost (R.toHistory.activeStage (clockSlice R t v))
        (R.toHistory.activeStage t) hle (t : ℝ) Bf r A v x
        (seedTrace.point (R.toHistory.activeStage (clockSlice R t v))
          (R.toHistory.activeStage_mono h.1) (R.toHistory.activeStage_mono h.2)) q := by
    funext q
    unfold cutoffValue
    rw [dite_eq_left h]
  refine ⟨q, ?_⟩
  unfold cutoffMin
  rw [hfun]
  exact hq.symm

def kappaWindowConsts (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (ΛA : ℝ)
    (nr qcan ρbar : ℝ → ℝ) (Λrec : ℝ) (Ctime : ℝ≥0) (t : ℝ) : ℝ × ℝ × ℝ × ℕ :=
  windowBarrierConsts P₀ g₀ (Real.sqrt (t / 2)) (ΛA * Real.sqrt (t / 2)) (nr t / 100)
    (qcan t) Λrec (ρbar t) Ctime

def KappaWindowScale (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) (α : ℝ → ℝ → ℝ) (nr Λ qcan ρbar : ℝ → ℝ) (Ctime : ℝ≥0) : Prop :=
  ∀ A, 0 < A → ∀ t : ℝ, 0 < t →
    params.modelAccuracy ≤
        (kappaWindowConsts P₀ g₀ (Λ A) nr qcan ρbar params.recenterConstant Ctime t).2.1 ∧
      (kappaWindowConsts P₀ g₀ (Λ A) nr qcan ρbar params.recenterConstant Ctime t).2.2.1 ≤
        params.modelRadius ∧
      (kappaWindowConsts P₀ g₀ (Λ A) nr qcan ρbar params.recenterConstant Ctime t).2.2.2 ≤
        params.modelOrder ∧
      ∀ s ∈ Icc (t / 2) t,
        α A s ≤ (kappaWindowConsts P₀ g₀ (Λ A) nr qcan ρbar params.recenterConstant Ctime
          t).1

theorem halfClock_slice_facts (R : RetainedCoreHistory.{u})
    {t b : Icc (0 : ℝ) R.toHistory.horizon} {r v : ℝ} (hT : 2 * r ^ 2 < (t : ℝ))
    (hb : (b : ℝ) = (t : ℝ) - r ^ 2) (hv : v ∈ Ioc 0 (r / Real.sqrt 2)) :
    v ^ 2 ≤ r ^ 2 / 2 ∧ (clockSlice R t v : ℝ) = (t : ℝ) - v ^ 2 ∧
      Real.sqrt ((t : ℝ) - clockSlice R t v) = v ∧
      v ≤ Real.sqrt ((t : ℝ) / 2) ∧
      (b ≤ clockSlice R t v ∧ clockSlice R t v ≤ t) := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hv2 : v ^ 2 ≤ r ^ 2 / 2 := by
    have h1 : v ^ 2 ≤ (r / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hv.1.le hv.2 2
    rwa [div_pow, Real.sq_sqrt (by norm_num)] at h1
  have hval := clockSlice_val R t (v := v) (by nlinarith)
  refine ⟨hv2, hval, ?_, ?_, ?_, ?_⟩
  · rw [hval, show (t : ℝ) - ((t : ℝ) - v ^ 2) = v ^ 2 by ring, Real.sqrt_sq hv.1.le]
  · apply Real.le_sqrt_of_sq_le
    nlinarith
  · change (b : ℝ) ≤ (clockSlice R t v : ℝ)
    rw [hval, hb]
    nlinarith
  · change (clockSlice R t v : ℝ) ≤ (t : ℝ)
    rw [hval]
    nlinarith [sq_nonneg v]

theorem surgeryActionBarrier_of_window {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr Λ : ℝ → ℝ}
    (params : CutoffParameters)
    (records : ∀ n i, GeometricCutoffRecord (F.tower.history n).toHistory i params)
    (hcanon : ∀ n i b, ((records n i).static b).hasCanonicalWindow)
    (hδ : ∀ s, 0 ≤ s → params.delta s ≤ δ s)
    (hΛ : ∀ A, 0 < A → 0 < Λ A) (hnr : ∀ t, 0 < t → 0 < nr t)
    (qcan ρbar : ℝ → ℝ) (hqcan : ∀ t, 0 < t → 0 < qcan t) (hρbar : ∀ t, 0 < t → 0 < ρbar t)
    (hneck : ∀ t s, 0 < t → t / 2 ≤ s → s ≤ t → params.neckRadius s ≤ ρbar t)
    (Ctime : ℝ≥0)
    (hderiv : ∀ n, ∀ (t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
      (j : Fin ((F.tower.history n).toHistory.eventCount + 1))
      (y : ((F.tower.history n).toHistory.stage j).Carrier),
      (t : ℝ) / 2 ≤ (F.tower.history n).toHistory.time j →
      ∀ s ∈ Ioo ((F.tower.history n).toHistory.time j)
        ((F.tower.history n).toHistory.stageEndTime j), s < t.val →
        qcan t < metricScalarAt ((F.tower.history n).toHistory.stageMetric j s) y →
          |derivWithin (fun z => metricScalarAt ((F.tower.history n).toHistory.stageMetric j z) y)
              (Iic s) s| ≤
            Ctime * metricScalarAt ((F.tower.history n).toHistory.stageMetric j s) y ^ 2)
    (hscale : KappaWindowScale P g params α nr Λ qcan ρbar Ctime) :
    SurgeryActionBarrier F δ α nr Λ := by
  intro A hA n R H t p r hr hacc hsmall hvol b hbt hb seedTrace x hx ϱ₀ hϱ₀ hball Bf hBf v hv
  have hr0 : 0 < r := hsmall.1
  have ht0 : 0 < (t : ℝ) := by nlinarith
  have hid : Nonempty (InitialIdentification P g R.toHistory) := ⟨F.tower.initial n⟩
  obtain ⟨hv2, -, hsq, hvE, hslice⟩ := halfClock_slice_facts R hr hb hv
  refine ⟨?_, fun _ => cutoffValue_attained R hid (records n) hBf hbt seedTrace x hr0
    hv.1 hv2 hr hslice⟩
  intro q hq
  obtain ⟨haccuracy, hradius, horder, hα⟩ := hscale A hA t ht0
  have hE2 : (t : ℝ) - Real.sqrt ((t : ℝ) / 2) ^ 2 = (t : ℝ) / 2 := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hnr0 : 0 < nr t / 100 := by have := hnr t ht0; positivity
  have hball' : H.isParabolicallyRmControlledBall t x (nr t / 100) :=
    EventData.ObservedHistory.isParabolicallyRmControlledBall.mono_radius _ hball hnr0 hϱ₀
  have hrt : r ≤ Real.sqrt ((t : ℝ) / 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  refine windowBarrier_slice R hid params (records n) (hcanon n) (Real.sqrt_nonneg _) hnr0
    (hqcan t ht0) (hρbar t ht0) haccuracy hradius horder t ?_ ?_ ?_ x hball' hBf _ q ?_ ?_
  · intro j hj1 hj2
    rw [hE2] at hj1
    have htime0 : 0 ≤ H.time j.succ := by linarith
    exact (hδ _ htime0).trans ((hacc _ ⟨hj1, hj2⟩).le.trans (hα _ ⟨hj1, hj2⟩))
  · intro j hj1 hj2
    rw [hE2] at hj1
    exact hneck t _ ht0 hj1 hj2
  · intro j y hj s hs hst hqs
    rw [hE2] at hj
    exact hderiv n t j y hj s hs hst hqs
  · rw [hsq]
    exact hvE
  · refine lt_of_le_of_lt hq (WithTop.coe_lt_coe.mpr ?_)
    have hΛA := hΛ A hA
    nlinarith

def kappaBarrierLevel (C₂ : ℝ → ℝ) (A : ℝ) : ℝ :=
  4 * Real.exp (C₂ A / 2 + 32 / Real.sqrt 2)

theorem kappaBarrierLevel_pos (C₂ : ℝ → ℝ) (A : ℝ) : 0 < kappaBarrierLevel C₂ A := by
  unfold kappaBarrierLevel
  positivity

theorem boundedReducedLength_of_window {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr C₂ : ℝ → ℝ}
    (hC₂ : ∀ A, 0 < A → 0 ≤ C₂ A) (hK2 : LocalizedLCutoffInequality F nr C₂)
    (params : CutoffParameters)
    (records : ∀ n i, GeometricCutoffRecord (F.tower.history n).toHistory i params)
    (hcanon : ∀ n i b, ((records n i).static b).hasCanonicalWindow)
    (hδ : ∀ s, 0 ≤ s → params.delta s ≤ δ s) (hnr : ∀ t, 0 < t → 0 < nr t)
    (qcan ρbar : ℝ → ℝ) (hqcan : ∀ t, 0 < t → 0 < qcan t) (hρbar : ∀ t, 0 < t → 0 < ρbar t)
    (hneck : ∀ t s, 0 < t → t / 2 ≤ s → s ≤ t → params.neckRadius s ≤ ρbar t)
    (Ctime : ℝ≥0)
    (hderiv : ∀ n, ∀ (t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
      (j : Fin ((F.tower.history n).toHistory.eventCount + 1))
      (y : ((F.tower.history n).toHistory.stage j).Carrier),
      (t : ℝ) / 2 ≤ (F.tower.history n).toHistory.time j →
      ∀ s ∈ Ioo ((F.tower.history n).toHistory.time j)
        ((F.tower.history n).toHistory.stageEndTime j), s < t.val →
        qcan t < metricScalarAt ((F.tower.history n).toHistory.stageMetric j s) y →
          |derivWithin (fun z => metricScalarAt ((F.tower.history n).toHistory.stageMetric j z) y)
              (Iic s) s| ≤
            Ctime * metricScalarAt ((F.tower.history n).toHistory.stageMetric j s) y ^ 2)
    (hscale : KappaWindowScale P g params α nr (kappaBarrierLevel C₂) qcan ρbar
      Ctime) :
    BoundedReducedLengthNearSeed F δ α nr (boundedLengthConst C₂) :=
  boundedReducedLength_of_maxPrinciple hC₂ (fun _ _ => le_rfl) hK2
    (surgeryActionBarrier_of_window params records hcanon hδ
      (fun A _ => kappaBarrierLevel_pos C₂ A) hnr qcan ρbar hqcan hρbar hneck Ctime hderiv
      hscale)

end DifferentialGeometry.RicciFlow.LongTime
