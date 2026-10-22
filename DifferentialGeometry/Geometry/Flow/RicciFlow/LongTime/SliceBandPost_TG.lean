import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.SurgeryKernelHistory
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NeckMiddleSphereNK
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PostStageGeneralST
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingSliceBandNK

set_option autoImplicit false
noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Cast

def castChart_TG {A X : OrientedThreeStage.{u}} {Y : Type*} [TopologicalSpace Y] (h : X = A)
    (c : C(Y, A.Carrier)) : C(Y, X.Carrier) :=
  ⟨fun y => carrierHomeo_CPD2 h.symm (c y), (carrierHomeo_CPD2 h.symm).continuous.comp c.continuous⟩

def castHeight_TG {A X : OrientedThreeStage.{u}} (h : X = A) (Z : A.Carrier → ℝ) :
    X.Carrier → ℝ :=
  fun x => Z (carrierHomeo_CPD2 h x)

theorem carrierHomeo_symm_cancel_TG {A X : OrientedThreeStage.{u}} (h : X = A) (x : X.Carrier) :
    carrierHomeo_CPD2 h.symm (carrierHomeo_CPD2 h x) = x := by
  subst h
  rfl

theorem carrierHomeo_cancel_TG {A X : OrientedThreeStage.{u}} (h : X = A) (a : A.Carrier) :
    carrierHomeo_CPD2 h (carrierHomeo_CPD2 h.symm a) = a := by
  subst h
  rfl

theorem inner_eq_of_heq_homeo_TG {A X : OrientedThreeStage.{u}} (h : X = A) {gX : X.Metric}
    {gA : A.Metric} (hg : HEq gX gA) (p : X.Carrier) (v w : TangentSpace ThreeModel p) :
    gX.inner p v w = gA.inner (carrierHomeo_CPD2 h p) v w := by
  subst h
  rw [eq_of_heq hg]
  rfl

theorem scaleMetric_heq_TG {A X : OrientedThreeStage.{u}} (h : X = A) {gX : X.Metric}
    {gA : A.Metric} (hg : HEq gX gA) (c : ℝ) (hc : 0 < c) :
    HEq (scaleMetric c hc gX) (scaleMetric c hc gA) := by
  subst h
  rw [eq_of_heq hg]

theorem band_transport_TG {A X : OrientedThreeStage.{u}} (h : X = A) {gA : A.Metric}
    {gX : X.Metric} (hg : HEq gX gA) {δ a C : ℝ} {c : C(neckBuffer δ, A.Carrier)}
    {Z : A.Carrier → ℝ} (h1 : IsOpen (Set.range c))
    (h2 : ContMDiffOn ThreeModel 𝓘(ℝ, ℝ) ∞ Z (Set.range c))
    (h3 : closure {p : A.Carrier | p ∈ Set.range c ∧ |Z p| < 20} ⊆ Set.range c)
    (h4 : ∀ p ∈ Set.range c, |Z p| < 20 → a ≤ metricScalarAt gA p)
    (h5 : ∀ p ∈ Set.range c, |Z p| < 20 → ∀ w : TangentSpace ThreeModel p,
      (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ C * gA.inner p w w) :
    IsOpen (Set.range (castChart_TG h c)) ∧
      ContMDiffOn ThreeModel 𝓘(ℝ, ℝ) ∞ (castHeight_TG h Z) (Set.range (castChart_TG h c)) ∧
      closure {p : X.Carrier | p ∈ Set.range (castChart_TG h c) ∧
          |castHeight_TG h Z p| < 20} ⊆ Set.range (castChart_TG h c) ∧
      (∀ p ∈ Set.range (castChart_TG h c), |castHeight_TG h Z p| < 20 →
        a ≤ metricScalarAt gX p) ∧
      (∀ p ∈ Set.range (castChart_TG h c), |castHeight_TG h Z p| < 20 →
        ∀ w : TangentSpace ThreeModel p,
          (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (castHeight_TG h Z) p w) ^ 2 ≤
            C * gX.inner p w w) := by
  subst h
  rw [eq_of_heq hg]
  exact ⟨h1, h2, h3, h4, h5⟩

end Cast

section Stage

variable {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ)

theorem activeStage_eq_castSucc_TG (H : ObservedHistory.{u}) (i : Fin H.eventCount) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) H.horizon) (h0 : H.time i.castSucc ≤ s) (h1 : s < H.time i.succ) :
    H.activeStage ⟨s, hs⟩ = i.castSucc := by
  refine H.activeStage_eq_of_maximal ⟨s, hs⟩ i.castSucc h0 (fun k hk => ?_)
  by_contra hlt
  have hsk : i.succ ≤ k := Fin.castSucc_lt_iff_succ_le.mp (not_le.mp hlt)
  exact absurd (lt_of_lt_of_le h1 ((H.time_strictMono.monotone hsk).trans hk)) (lt_irrefl _)

theorem postStage_eq_castSucc_TG (i : Fin (F.tower.history n).toHistory.eventCount) {s : ℝ}
    (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ) :
    postStage F.observation s = (F.tower.history n).toHistory.stage i.castSucc := by
  have hs : s ∈ Icc (0 : ℝ) (F.tower.history n).toHistory.horizon :=
    ⟨(ObservedHistory.time_nonneg _ _).trans h0,
      (h1.trans_le (ObservedHistory.time_le_horizon_at _ _)).le⟩
  refine (postStage_eq_stageAt_tower_ST F n ⟨s, hs⟩).trans ?_
  exact congrArg (F.tower.history n).toHistory.stage
    (activeStage_eq_castSucc_TG _ i hs h0 h1)

theorem postMetric_heq_flow_TG (i : Fin (F.tower.history n).toHistory.eventCount) {s : ℝ}
    (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ) :
    HEq (postMetric F.observation s)
      (((F.tower.history n).toHistory.event i).incoming.flow.base.metric s) := by
  have hs : s ∈ Icc (0 : ℝ) (F.tower.history n).toHistory.horizon :=
    ⟨(ObservedHistory.time_nonneg _ _).trans h0,
      (h1.trans_le (ObservedHistory.time_le_horizon_at _ _)).le⟩
  refine (postMetric_heq_stageMetric_tower_ST F n ⟨s, hs⟩).trans ?_
  have hact := activeStage_eq_castSucc_TG (F.tower.history n).toHistory i hs h0 h1
  have key : ∀ j j' : Fin ((F.tower.history n).toHistory.eventCount + 1), j = j' →
      HEq ((F.tower.history n).toHistory.stageMetric j s)
        ((F.tower.history n).toHistory.stageMetric j' s) := by
    intro j j' hjj
    subst hjj
    exact HEq.rfl
  refine (key _ _ hact).trans ?_
  simp only [ObservedHistory.stageMetric, Fin.lastCases_castSucc]
  exact HEq.rfl

end Stage

section Band

variable {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ)
  {i : Fin (F.tower.history n).toHistory.eventCount} {δ : ℝ} {k : ℕ}
  {neck : NormalizedNeck ((F.tower.history n).toHistory.event i).terminal.metric δ k} {r : ℝ}
  (B : IncomingBackwardNeck (F.tower.history n).toHistory i neck r)

def postSliceChart_TG {s : ℝ} (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ) :
    C(neckBuffer δ, (postStage F.observation s).Carrier) :=
  castChart_TG (postStage_eq_castSucc_TG F n i h0 h1) B.sliceChart_NK

def postSliceHeight_TG {s : ℝ} (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ) :
    (postStage F.observation s).Carrier → ℝ :=
  castHeight_TG (postStage_eq_castSucc_TG F n i h0 h1) B.sliceHeight_NK

def postSliceMetric_TG (s : ℝ) :
    SmoothRiemannianMetric ThreeModel (postStage F.observation s).Carrier :=
  scaleMetric (r ^ 2)⁻¹ (inv_pos.mpr (pow_pos B.radius_pos 2)) (postMetric F.observation s)

theorem postSliceMetric_heq_TG {s : ℝ} (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ) :
    HEq (postSliceMetric_TG F n B s) (B.sliceMetric_NK s) :=
  scaleMetric_heq_TG (postStage_eq_castSucc_TG F n i h0 h1) (postMetric_heq_flow_TG F n i h0 h1)
    _ _

theorem range_postSliceChart_TG {s : ℝ}
    (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ) :
    Set.range (postSliceChart_TG F n B h0 h1) =
      carrierHomeo_CPD2 (postStage_eq_castSucc_TG F n i h0 h1) ⁻¹' Set.range B.sliceChart_NK := by
  ext p
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (carrierHomeo_cancel_TG _ _).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change carrierHomeo_CPD2 (postStage_eq_castSucc_TG F n i h0 h1).symm (B.sliceChart_NK y) = p
    rw [hy]
    exact carrierHomeo_symm_cancel_TG _ _

theorem postSliceHeight_apply_TG {s : ℝ} (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ)
    (p : (postStage F.observation s).Carrier) :
    postSliceHeight_TG F n B h0 h1 p =
      B.sliceHeight_NK (carrierHomeo_CPD2 (postStage_eq_castSucc_TG F n i h0 h1) p) := rfl

theorem postSliceMetric_inner_TG (s : ℝ) (p : (postStage F.observation s).Carrier)
    (v w : TangentSpace ThreeModel p) :
    (postSliceMetric_TG F n B s).inner p v w =
      (r ^ 2)⁻¹ * (postMetric F.observation s).inner p v w :=
  scaleMetric_inner _ _ _ _ _ _

theorem postSliceMetric_inner_eq_TG {s : ℝ}
    (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s)
    (h1 : s < (F.tower.history n).toHistory.time i.succ) (p : (postStage F.observation s).Carrier)
    (v w : TangentSpace ThreeModel p) :
    (postSliceMetric_TG F n B s).inner p v w =
      (B.sliceMetric_NK s).inner (carrierHomeo_CPD2 (postStage_eq_castSucc_TG F n i h0 h1) p)
        v w :=
  inner_eq_of_heq_homeo_TG (postStage_eq_castSucc_TG F n i h0 h1)
    (postSliceMetric_heq_TG F n B h0 h1) p v w

theorem slice_band_estimates_post_TG (hk : 2 ≤ k) (hδ : δ ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : ℝ) (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s),
      (F.tower.history n).toHistory.time i.succ - d ≤ s →
      ∀ h1 : s < (F.tower.history n).toHistory.time i.succ,
      IsOpen (Set.range (postSliceChart_TG F n B h0 h1)) ∧
      ContMDiffOn ThreeModel 𝓘(ℝ, ℝ) ∞ (postSliceHeight_TG F n B h0 h1)
        (Set.range (postSliceChart_TG F n B h0 h1)) ∧
      closure {p : (postStage F.observation s).Carrier |
          p ∈ Set.range (postSliceChart_TG F n B h0 h1) ∧
            |postSliceHeight_TG F n B h0 h1 p| < 20} ⊆
        Set.range (postSliceChart_TG F n B h0 h1) ∧
      (∀ p ∈ Set.range (postSliceChart_TG F n B h0 h1), |postSliceHeight_TG F n B h0 h1 p| < 20 →
        3 / 5 ≤ metricScalarAt (postSliceMetric_TG F n B s) p) ∧
      (∀ p ∈ Set.range (postSliceChart_TG F n B h0 h1), |postSliceHeight_TG F n B h0 h1 p| < 20 →
        ∀ w : TangentSpace ThreeModel p,
          (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (postSliceHeight_TG F n B h0 h1) p w) ^ 2 ≤
            2 * (postSliceMetric_TG F n B s).inner p w w) := by
  obtain ⟨d, hd, h⟩ := B.slice_band_estimates_NK hk hδ
  refine ⟨d, hd, fun s h0 hs1 h1 => ?_⟩
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h s hs1 h1
  exact band_transport_TG (postStage_eq_castSucc_TG F n i h0 h1)
    (postSliceMetric_heq_TG F n B h0 h1) h1' h2' h3' h4' h5'

theorem not_mem_middle_sphere_of_slice_post_TG (hk : 2 ≤ k) (hδ : δ ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : ℝ) (h0 : (F.tower.history n).toHistory.time i.castSucc ≤ s),
      (F.tower.history n).toHistory.time i.succ - d ≤ s →
      ∀ h1 : s < (F.tower.history n).toHistory.time i.succ,
      ∀ q : C(closedDisk, (postStage F.observation s).Carrier),
        DiskSmoothInterior (E := ThreeSpace) q →
        (∀ θ : loopCircle, diskTrace q θ ∉
          closure {p : (postStage F.observation s).Carrier |
            p ∈ Set.range (postSliceChart_TG F n B h0 h1) ∧
              |postSliceHeight_TG F n B h0 h1 p| < 20}) →
        (∀ (z₀ : ℂ) (ρ : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < ρ →
          IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
            diskEDist_NK (postSliceMetric_TG F n B s) q z₀ z ≤ ENNReal.ofReal ρ} →
          (∃ z ∈ Metric.ball (0 : ℂ) 1,
            diskEDist_NK (postSliceMetric_TG F n B s) q z₀ z = ENNReal.ofReal ρ) →
          (∀ z ∈ Metric.ball (0 : ℂ) 1,
            diskEDist_NK (postSliceMetric_TG F n B s) q z₀ z ≤ ENNReal.ofReal ρ →
            ∀ᶠ w in 𝓝 z, 1 / 2 ≤
              metricScalarAt (postSliceMetric_TG F n B s) (diskExtension q w)) →
          ρ ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2)))) →
        ∀ ζ : closedDisk, ¬ (q ζ ∈ Set.range (postSliceChart_TG F n B h0 h1) ∧
          postSliceHeight_TG F n B h0 h1 (q ζ) = 0) := by
  obtain ⟨d, hd, h⟩ := slice_band_estimates_post_TG F n B hk hδ
  refine ⟨d, hd, fun s h0 hs1 h1 q hq htrace hIMS05 => ?_⟩
  obtain ⟨hN, hZ, hcl, hR, hdz⟩ := h s h0 hs1 h1
  refine not_mem_middle_sphere_of_stability_bound_NK (postSliceMetric_TG F n B s) hq hN
    (hZ.of_le (by exact_mod_cast le_top)) hcl ?_ ?_ htrace hIMS05
  · exact fun p hp hz w => by
      have h5 := hdz p hp hz w
      have h0' := metric_inner_self_nonneg (postSliceMetric_TG F n B s) p w
      linarith
  · exact fun p hp hz => (by norm_num : (1 : ℝ) / 2 ≤ 3 / 5).trans (hR p hp hz)

end Band

end DifferentialGeometry.RicciFlow.LongTime
