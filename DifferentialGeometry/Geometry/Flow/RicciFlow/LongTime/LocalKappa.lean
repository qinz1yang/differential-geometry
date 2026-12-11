module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedTraceVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ParabolicSeedVolumePort
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargerBallCanonicalSupply

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def LocalKappaAt {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ)
    (A κ : ℝ) : Prop :=
  ∀ n, let H := (F.tower.history n).toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    2 * r ^ 2 < (t : ℝ) →
    (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
    hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ρ' : ℝ, nr t / 100 ≤ ρ' → ρ' ≤ r → H.isParabolicallyRmControlledBall t x ρ' →
      ENNReal.ofReal (κ * ρ' ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) x ρ'

def LocalKappaSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ) : Prop :=
  ∀ A, 0 < A → ∃ κ, 0 < κ ∧ LocalKappaAt F δ α nr A κ

def LocalKappaLateAt {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (nr : ℝ → ℝ) (A κ : ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧
  ∀ n, let H := (F.tower.history n).toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    T ≤ (t : ℝ) →
    2 * r ^ 2 < (t : ℝ) →
    hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ρ' : ℝ, nr t / 100 ≤ ρ' → ρ' ≤ r → H.isParabolicallyRmControlledBall t x ρ' →
      ENNReal.ofReal (κ * ρ' ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) x ρ'

def LocalKappaLateSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (nr : ℝ → ℝ) : Prop :=
  ∀ A, 0 < A → ∃ κ, 0 < κ ∧ LocalKappaLateAt F nr A κ

def LocalKappaWindowAt {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (nr : ℝ → ℝ) (A κ : ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧
  ∀ n, let H := (F.tower.history n).toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    T ≤ (t : ℝ) →
    2 * r ^ 2 < (t : ℝ) →
    hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t), (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
      (H.activeStage_mono haT) p,
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
      (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
      (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
      (A * r),
    ∀ ρ' : ℝ, nr v / 100 ≤ ρ' → ρ' < r / 100 → H.isParabolicallyRmControlledBall v x ρ' →
      ENNReal.ofReal (κ * ρ' ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) x ρ'

theorem LocalKappaLateAt.mono {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {nr : ℝ → ℝ} {A A' κ κ' : ℝ}
    (h : LocalKappaLateAt F nr A κ) (hA' : 0 < A') (hAA : A' ≤ A) (hκ : κ' ≤ κ) :
    LocalKappaLateAt F nr A' κ' := by
  obtain ⟨T, hT, hK⟩ := h
  refine ⟨T, hT, ?_⟩
  intro n H t p r hTt hr hsmall hvol x hx ρ' hlow hup hball
  have hr0 : 0 < r := hsmall.1
  have hρ' : 0 < ρ' := hball.1
  have hinv : A⁻¹ ≤ A'⁻¹ := inv_anti₀ hA' hAA
  have hvol' : ENNReal.ofReal (A⁻¹ * r ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hinv (by positivity))).trans hvol
  have hx' := DifferentialGeometry.riemannianBallOf_mono _ p (mul_le_mul_of_nonneg_right hAA hr0.le) hx
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hκ (by positivity))).trans
    (hK n t p r hTt hr hsmall hvol' x hx' ρ' hlow hup hball)

theorem localKappaLateAt_of_envelope {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr : ℝ → ℝ} {A κ : ℝ}
    (hacc : LargerBallAccuracySupply δ α) (hA : 0 < A)
    (h : LocalKappaAt F δ α nr A κ) : LocalKappaLateAt F nr A κ := by
  refine ⟨A, hA, ?_⟩
  intro n H t p r hT hr hsmall hvol x hx ρ' hlow hup hball
  exact h n t p r hr (accuracy_on_late_half hacc hA hT) hsmall hvol x hx ρ' hlow hup hball

theorem localKappaLateSupply_of_envelope {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr : ℝ → ℝ}
    (hacc : LargerBallAccuracySupply δ α) (h : LocalKappaSupply F δ α nr) :
    LocalKappaLateSupply F nr := by
  intro A hA
  obtain ⟨κ, hκ, hK⟩ := h A hA
  exact ⟨κ, hκ, localKappaLateAt_of_envelope hacc hA hK⟩

theorem localKappaLateAt_of_le_quarter {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (nr : ℝ → ℝ) {A : ℝ} (hA : 0 < A) (hA4 : A ≤ 1 / 4) :
    LocalKappaLateAt F nr A (A⁻¹ * Real.exp (-3) / 4096) := by
  refine ⟨1, one_pos, ?_⟩
  intro n H t p r _ _ hsmall hvol x hx ρ' _ hup hball
  have hr : 0 < r := hsmall.1
  have hρ' : 0 < ρ' := hball.1
  have hx4 : x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (r / 4) :=
    DifferentialGeometry.riemannianBallOf_mono _ p (by nlinarith only [hA4, hr]) hx
  set c : ℝ := A⁻¹ * Real.exp (-3) / 512 with hc
  have hc0 : 0 ≤ c := by positivity
  have hnear := fun (s : ℝ) (hs : 0 < s) (hsr : s ≤ r / 2) =>
    hasSmallParabolicCurvature.volume_lower_of_nearby_center hsmall hvol hx4 hs hsr
  have hcoef : A⁻¹ * Real.exp (-3) / 4096 = c / 8 := by rw [hc]; ring
  rw [hcoef]
  rcases le_or_gt ρ' (r / 2) with hρr | hρr
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (hnear ρ' hρ' hρr)
    have h3 : 0 ≤ ρ' ^ 3 := by positivity
    nlinarith only [hc0, h3, hc]
  · have hhalf := hnear (r / 2) (by positivity) le_rfl
    refine (ENNReal.ofReal_le_ofReal ?_).trans (hhalf.trans
      (MeasureTheory.measure_mono (DifferentialGeometry.riemannianBallOf_mono _ _ hρr.le)))
    have hρ3 : ρ' ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hρ'.le hup 3
    have : c / 8 * ρ' ^ 3 ≤ c / 8 * r ^ 3 := mul_le_mul_of_nonneg_left hρ3 (by positivity)
    calc c / 8 * ρ' ^ 3 ≤ c / 8 * r ^ 3 := this
      _ = c * (r / 2) ^ 3 := by ring

theorem localKappaWindow_of_late {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {nr : ℝ → ℝ}
    (h : LocalKappaLateSupply F nr) :
    ∀ A, 0 < A → ∃ κ, 0 < κ ∧ LocalKappaWindowAt F nr A κ := by
  intro A hA
  set A' : ℝ := 51200 * Real.exp 57 * A with hA'
  have hA'0 : 0 < A' := by positivity
  obtain ⟨κ, hκ, T', hT', hK⟩ := h A' hA'0
  refine ⟨κ, hκ, 4 / 3 * T', by positivity, ?_⟩
  intro n H t p r hTt hr hsmall hvol aSeed haT hclock seedTrace v hav hvt hv x hx ρ' hlow hup
    hball
  have hr0 : 0 < r := hsmall.1
  obtain ⟨hseedV, hvolV, htimeV⟩ :=
    hasSmallParabolicCurvature.earlier_seed_on_half_depth haT p r A hr hclock hsmall hvol seedTrace v hav hvt hv
  set O := seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)
  have hexp : 1 ≤ Real.exp 57 := Real.one_le_exp (by norm_num)
  have hTv : T' ≤ (v : ℝ) := by nlinarith only [hTt, hv, hr, sq_nonneg r]
  have hinv : A'⁻¹ ≤ A⁻¹ * Real.exp (-57) / 512 := by
    rw [hA', Real.exp_neg]
    have he : 0 < Real.exp 57 := Real.exp_pos 57
    rw [mul_inv, mul_inv]
    have : (51200 : ℝ)⁻¹ ≤ 1 / 512 := by norm_num
    calc (51200 : ℝ)⁻¹ * (Real.exp 57)⁻¹ * A⁻¹ ≤ 1 / 512 * (Real.exp 57)⁻¹ * A⁻¹ := by
          gcongr
      _ = A⁻¹ * (Real.exp 57)⁻¹ / 512 := by ring
  have hvolA' : ENNReal.ofReal (A'⁻¹ * (r / 100) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) O (r / 100) :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hinv (by positivity))).trans hvolV
  have hball' : A * r ≤ A' * (r / 100) := by
    rw [hA']
    ring_nf
    have hexp1 : 1 ≤ Real.exp 57 := Real.one_le_exp (by norm_num)
    have hcoef : (1 : ℝ) ≤ 512 * Real.exp 57 := by nlinarith only [hexp1]
    have hAr : 0 ≤ A * r := (mul_pos hA hr0).le
    have h := mul_le_mul_of_nonneg_right hcoef hAr
    nlinarith only [h]
  have hx' := DifferentialGeometry.riemannianBallOf_mono _ O hball' hx
  exact hK n v O (r / 100) hTv htimeV hseedV hvolA' x hx' ρ' hlow hup.le hball

end DifferentialGeometry.RicciFlow.LongTime
