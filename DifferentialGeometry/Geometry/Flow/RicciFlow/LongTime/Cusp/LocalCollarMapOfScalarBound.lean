module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.CollarScalarNegativityEventually
public import DifferentialGeometry.Analysis.Order.FinitePositive
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.NeckBandPost
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Surjectivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.RetainedConfinement
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryTpwTopRange

public section

section

set_option autoImplicit false
noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem retained_band_data (N : ℕ) (i : Fin (F.observation.history N).eventCount)
    {p : CutoffParameters} (R : GeometricCutoffRecord (F.observation.history N) i p)
    (hδ : ∀ b : ((F.observation.history N).event i).RetainedBoundaryIndex,
      R.delta b.1.1 ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : ℝ) (hs0 : 0 ≤ s) (hsh : s ≤ (F.observation.history N).horizon)
      (hact : (F.observation.history N).activeStage ⟨s, hs0, hsh⟩ = i.castSucc),
      (F.observation.history N).time i.succ - d ≤ s → s < (F.observation.history N).time i.succ →
      ∀ b : ((F.observation.history N).event i).RetainedBoundaryIndex,
        ∃ (Nb : Set (postStage F.observation s).Carrier)
          (Zb : (postStage F.observation s).Carrier → ℝ) (c : ℝ) (hc : 0 < c),
        IsOpen Nb ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) 1 Zb Nb ∧
        closure {x | x ∈ Nb ∧ |Zb x| < 20} ⊆ Nb ∧
        (∀ x ∈ Nb, |Zb x| < 20 → ∀ w : TangentSpace (𝓡 3) x,
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Zb x w) ^ 2 ≤
            4 * (scaleMetric c hc (postMetric F.observation s)).inner x w w) ∧
        (∀ x ∈ Nb, |Zb x| < 20 →
          1 / 2 ≤ metricScalarAt (scaleMetric c hc (postMetric F.observation s)) x) ∧
        sliceHomeo F.observation N i s hs0 hsh hact '' neckSlab R b {50} ⊆
          {x | x ∈ Nb ∧ Zb x = 0} := by
  have hex : ∀ b : ((F.observation.history N).event i).RetainedBoundaryIndex, ∃ d : ℝ, 0 < d ∧
      ∀ (s : ℝ) (h0 : (F.observation.history N).time i.castSucc ≤ s),
      (F.observation.history N).time i.succ - d ≤ s →
      ∀ h1 : s < (F.observation.history N).time i.succ,
      IsOpen (Set.range (postSliceChart F N (R.backward b.1.1) h0 h1)) ∧
      ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ∞ (postSliceHeight F N (R.backward b.1.1) h0 h1)
        (Set.range (postSliceChart F N (R.backward b.1.1) h0 h1)) ∧
      ∀ c₀ w : ℝ, |c₀| + w ≤ (R.delta b.1.1)⁻¹ →
        closure {x : (postStage F.observation s).Carrier |
            x ∈ Set.range (postSliceChart F N (R.backward b.1.1) h0 h1) ∧
              |postSliceHeight F N (R.backward b.1.1) h0 h1 x - c₀| < w} ⊆
          Set.range (postSliceChart F N (R.backward b.1.1) h0 h1) ∧
        (∀ x ∈ Set.range (postSliceChart F N (R.backward b.1.1) h0 h1),
          |postSliceHeight F N (R.backward b.1.1) h0 h1 x - c₀| < w →
          3 / 5 ≤ metricScalarAt (postSliceMetric F N (R.backward b.1.1) s) x) ∧
        (∀ x ∈ Set.range (postSliceChart F N (R.backward b.1.1) h0 h1),
          |postSliceHeight F N (R.backward b.1.1) h0 h1 x - c₀| < w →
          ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
          (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ)
            (postSliceHeight F N (R.backward b.1.1) h0 h1) x v) ^ 2 ≤
            2 * (postSliceMetric F N (R.backward b.1.1) s).inner x v v) :=
    fun b => slice_band_estimates_center_post F N (R.backward b.1.1)
      (R.two_le_order b.1.1) (hδ b)
  choose d hd hband using hex
  obtain ⟨d₀, hd₀, hle⟩ := DifferentialGeometry.Analysis.Order.exists_pos_forall_le_of_finite d hd
  refine ⟨d₀, hd₀, fun s hs0 hsh hact hs1 hs2 b => ?_⟩
  have h0 : (F.observation.history N).time i.castSucc ≤ s := by
    have := (F.observation.history N).activeStage_time_le ⟨s, hs0, hsh⟩
    rwa [hact] at this
  have hsb : (F.observation.history N).time i.succ - d b ≤ s := by linarith [hle b]
  obtain ⟨hopen, hsmooth, hrest⟩ := hband b s h0 hsb hs2
  have hδb : (40000 : ℝ) ≤ (R.delta b.1.1)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (R.delta_pos b.1.1)]
    simpa using hδ b
  have hcw : |retainedSign b * 51| + 20 ≤ (R.delta b.1.1)⁻¹ := by
    rw [abs_mul, abs_retainedSign, one_mul, abs_of_pos (by norm_num)]
    linarith
  obtain ⟨hcl, hR, hdz⟩ := hrest _ 20 hcw
  have hr : 0 < (R.nominalRadius ⟨b.1.1⟩ ^ 2)⁻¹ :=
    inv_pos.mpr (pow_pos (R.backward b.1.1).radius_pos 2)
  refine ⟨_, fun x => postSliceHeight F N (R.backward b.1.1) h0 hs2 x -
    retainedSign b * 51, _, hr, hopen, ?_, hcl, ?_, ?_, ?_⟩
  · exact (hsmooth.sub contMDiffOn_const).of_le (by exact_mod_cast le_top)
  · intro x hx hxb w
    rw [DifferentialGeometry.Topology.Manifold.MFDeriv.mfderiv_sub_const
      (f := postSliceHeight F N (R.backward b.1.1) h0 hs2) (x := x)
      (retainedSign b * 51)]
    have hnn : 0 ≤ (postSliceMetric F N (R.backward b.1.1) s).inner x w w := by
      rcases eq_or_ne w 0 with hw | hw
      · rw [hw]
        simp
      · exact ((postSliceMetric F N (R.backward b.1.1) s).pos x w hw).le
    change _ ≤ 4 * (postSliceMetric F N (R.backward b.1.1) s).inner x w w
    exact (hdz x hx hxb w).trans (by linarith)
  · intro x hx hxb
    have := hR x hx hxb
    change 1 / 2 ≤ metricScalarAt (postSliceMetric F N (R.backward b.1.1) s) x
    linarith
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hyr, hyZ⟩ := neckSlab_fifty_height R b hy
    have hcancel : carrierHomeo (postStage_eq_castSucc F N i h0 hs2)
        (sliceHomeo F.observation N i s hs0 hsh hact y) = y :=
      carrierHomeo_cancel (postStage_eq_castSucc F N i h0 hs2) y
    refine ⟨?_, ?_⟩
    · obtain ⟨y', rfl⟩ := hyr
      exact ⟨y', rfl⟩
    · change (R.backward b.1.1).sliceHeight (carrierHomeo
        (postStage_eq_castSucc F N i h0 hs2)
        (sliceHomeo F.observation N i s hs0 hsh hact y)) - retainedSign b * 51 = 0
      rw [hcancel, hyZ]
      ring

end DifferentialGeometry.RicciFlow.LongTime
end

end

set_option autoImplicit false
noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.MinimalSurface DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem hpkt_of_leaves {δ : ℝ → ℝ} (H : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (M : PrescribedCuspMeridianTop cores)
    (h6E : ∃ T₁ : ℝ, ∀ (s : ℝ) (hs : M.exterior.start ≤ s), T₁ ≤ s →
      ∀ (U : TopologicalSpace.Opens (postStage F.observation s).Carrier)
          (G : SmoothRiemannianMetric (𝓡 3) U) (γU : freeLoop U) (q : C(closedDisk, U)),
          IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
          IsMorreyDisk G γU q →
          (∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
            G.inner y = ((postMetric F.observation s).restrictOpen U).inner y) →
          DiskWeakJordanTrace (M.transported s hs)
            ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(U, (postStage F.observation s).Carrier)).comp q) →
          range ((⟨Subtype.val, continuous_subtype_val⟩ :
            C(U, (postStage F.observation s).Carrier)).comp q) ⊆ M.exterior.region s →
          (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
            ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(U, (postStage F.observation s).Carrier)).comp q) z ∈
              interior (M.exterior.region s)) →
          (∀ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q →
            ∀ z ∈ Metric.ball (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z)) →
          ∀ σ : ℝ, 0 < σ → ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
            IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ diskEDist (postMetric F.observation s)
              ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(U, (postStage F.observation s).Carrier)).comp q) z₀ z ≤ ENNReal.ofReal r} →
            (∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist (postMetric F.observation s)
              ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(U, (postStage F.observation s).Carrier)).comp q) z₀ z = ENNReal.ofReal r) →
            (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist (postMetric F.observation s)
              ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(U, (postStage F.observation s).Carrier)).comp q) z₀ z ≤ ENNReal.ofReal r →
              ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt (postMetric F.observation s) (diskExtension
                ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(U, (postStage F.observation s).Carrier)).comp q) w)) →
            r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * σ))) :
    ∃ T₁ : ℝ, M.exterior.start ≤ T₁ ∧
    ∀ (t₀ : ℝ) (ht₀ : M.exterior.start ≤ t₀), T₁ ≤ t₀ → t₀ ∈ F.observation.eventTimes →
    ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ (s : ℝ) (hs : M.exterior.start ≤ s), T₁ ≤ s →
      t₀ - η < s → s < t₀ →
      ∃ (K₀ : Set (postStage F.observation s).Carrier)
        (φ : (postStage F.observation s).Carrier → (postStage F.observation t₀).Carrier),
        IsOpen K₀ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ K₀ ∧
        MapsTo φ (K₀ ∩ M.exterior.region s) (M.exterior.region t₀) ∧
        (∀ θ, φ (M.transported s hs θ) = M.transported t₀ ht₀ θ) ∧
        (∀ p ∈ K₀, ∀ w : TangentSpace (𝓡 3) p,
          (postMetric F.observation t₀).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w)
              (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
            Real.exp ε * (postMetric F.observation s).inner p w w) ∧
        ∀ (U : TopologicalSpace.Opens (postStage F.observation s).Carrier)
          (G : SmoothRiemannianMetric (𝓡 3) U) (γU : freeLoop U) (q : C(closedDisk, U)),
          IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
          IsMorreyDisk G γU q →
          (∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
            G.inner y = ((postMetric F.observation s).restrictOpen U).inner y) →
          DiskWeakJordanTrace (M.transported s hs)
            ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(U, (postStage F.observation s).Carrier)).comp q) →
          range ((⟨Subtype.val, continuous_subtype_val⟩ :
            C(U, (postStage F.observation s).Carrier)).comp q) ⊆ M.exterior.region s →
          (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
            ((⟨Subtype.val, continuous_subtype_val⟩ :
              C(U, (postStage F.observation s).Carrier)).comp q) z ∈
              interior (M.exterior.region s)) →
          (∀ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q →
            ∀ z ∈ Metric.ball (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z)) →
          range ((⟨Subtype.val, continuous_subtype_val⟩ :
            C(U, (postStage F.observation s).Carrier)).comp q) ⊆ K₀ := by
  obtain ⟨Bc, hBc⟩ := Cusp.exists_late_collar H hdec
  obtain ⟨Bδ, hBδ⟩ := hdec (1 / 40000) (by norm_num)
  obtain ⟨Tn, hTn⟩ := M.eventually_scalar_neg_on_collar
  obtain ⟨T6, hT6⟩ := h6E
  have hA := le_max_left (M.exterior.start + 1) (max (max (Bc + 1) (Bδ + 1)) (max Tn T6))
  have hB := le_max_right (M.exterior.start + 1) (max (max (Bc + 1) (Bδ + 1)) (max Tn T6))
  have hB1 := le_max_left (max (Bc + 1) (Bδ + 1)) (max Tn T6)
  have hB2 := le_max_right (max (Bc + 1) (Bδ + 1)) (max Tn T6)
  have hc1 := le_max_left (Bc + 1) (Bδ + 1)
  have hc2 := le_max_right (Bc + 1) (Bδ + 1)
  have hn1 := le_max_left Tn T6
  have hn2 := le_max_right Tn T6
  refine ⟨max (M.exterior.start + 1)
    (max (max (Bc + 1) (Bδ + 1)) (max Tn T6)), by linarith, ?_⟩
  intro t₀ ht₀ hT hE ε hε
  have hτ₀' : M.exterior.start < t₀ := by linarith
  obtain ⟨N, Fs, Ls, hFL, J, hJh, hst, hτJ, a, b, hJab, hτab, hEab, Φ, C, ha, -, hJo, ⟨w₀⟩, -, -,
    -, -, -, hleft, hright, hγι, hKD⟩ := exists_tpw_Top_range cores M hτ₀'
  obtain ⟨i, hi, rfl, rfl⟩ := window_event_stages F.observation N hE hJo hJh hτJ hleft hright
  have hcol : ∀ b : ((F.observation.history N).event i).RetainedBoundaryIndex,
      100 < (((H.records N i).static b).delta)⁻¹ := fun b =>
    hBc N i b (by
      change Bc < (F.observation.history N).time i.succ
      rw [hi]
      linarith)
  have hδb : ∀ b : ((F.observation.history N).event i).RetainedBoundaryIndex,
      (H.records N i).delta b.1.1 ≤ 1 / 40000 := fun b => by
    have h1 := (H.records N i).delta_le b.1.1
    rw [H.accuracy_eq] at h1
    have h2 : Bδ < (F.observation.history N).time i.succ := by
      rw [hi]
      linarith
    exact h1.trans (hBδ _ h2).le
  obtain ⟨KD, hKDc, hconf⟩ :=
    exists_retained_confinement M N i (H.records N i) hcol hFL J hJh hst
  obtain ⟨d₁, hd₁, hslab⟩ :=
    scalar_nonneg_on_retained_slab F.observation N i (H.records N i) hδb
  obtain ⟨d₂, hd₂, hband⟩ := retained_band_data N i (H.records N i) hδb
  obtain ⟨η, hη, hmet⟩ := hKD KD hKDc ε hε
  have hm1 := min_le_left (min η (min d₁ d₂)) (t₀ - a)
  have hm2 := min_le_right (min η (min d₁ d₂)) (t₀ - a)
  have hm3 := min_le_left η (min d₁ d₂)
  have hm4 := min_le_right η (min d₁ d₂)
  have hm5 := min_le_left d₁ d₂
  have hm6 := min_le_right d₁ d₂
  refine ⟨min (min η (min d₁ d₂)) (t₀ - a), lt_min (lt_min hη (lt_min hd₁ hd₂)) (by linarith),
    fun s hs hTs hlo hhi => ?_⟩
  have hsab : s ∈ Icc a b := ⟨by linarith, (hhi.trans_le hτab.2).le⟩
  have habs : |s - t₀| < η := by
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨hopen, hsmooth, hmaps, htrans, hmetric⟩ := hmet s hsab hhi habs w₀
  have hsJ : s ∈ J := hJab hsab
  have hact := hleft s (hJh s hsJ).1 (hJh s hsJ).2 hsJ hhi
  have hs1 : (F.observation.history N).time i.succ - d₁ ≤ s := by
    rw [hi]
    linarith
  have hs1' : (F.observation.history N).time i.succ - d₂ ≤ s := by
    rw [hi]
    linarith
  have hs2 : s < (F.observation.history N).time i.succ := by
    rw [hi]
    exact hhi
  refine ⟨_, _, hopen, hsmooth, hmaps, htrans,
    fun p hp w => hmetric p (image_mono interior_subset hp) w, ?_⟩
  intro U G γU q hsm hMor hloc htr hW hint himm
  exact hconf s hs hsJ hact (hγι s hsab) (hTn s hs (by linarith))
    (hslab s (hJh s hsJ).1 (hJh s hsJ).2 hact hs1 hs2)
    (hband s (hJh s hsJ).1 (hJh s hsJ).2 hact hs1' hs2) (hT6 s hs (by linarith))
    U G γU q hsm hMor hloc htr hW hint himm

end DifferentialGeometry.RicciFlow.LongTime
