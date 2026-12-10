module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BufferedCores
public import DifferentialGeometry.Analysis.FiniteSum.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PatchMono
public import DifferentialGeometry.Analysis.Calculus.DyadicSmoothing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ShortGeodesicDeepExterior
public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel

public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime


theorem exists_bufferedCores_of_family {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (hHG03 : ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H))
    (hfam : ∃ (count : ℕ) (model : Fin count → FiniteVolumeHyperbolicModel.{u})
      (start : Fin count → ℝ) (α : Fin count → ℝ → ℝ)
      (Ω : ∀ i, TopologicalSpace.Opens (ℝ × (model i).Carrier))
      (map : ∀ i (t : ℝ), start i ≤ t → (model i).Carrier → (postStage F.observation t).Carrier),
      (∀ i, 0 < start i) ∧
      (∀ i t, start i ≤ t → 0 < α i t) ∧ (∀ i, AntitoneOn (α i) (Ici (start i))) ∧
      (∀ i (ε : ℝ), 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α i t < ε) ∧
      (∀ i t (ht : start i ≤ t),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map i t ht) (sourceSlice (Ω i) t)) ∧
      (∀ i t (ht : start i ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : sourceSlice (Ω i) t => map i t ht x)) ∧
      (∀ i t, start i ≤ t → riemannianBallOf (model i).metric (model i).basepoint
        (2 * (α i t)⁻¹) ⊆ sourceSlice (Ω i) t) ∧
      (∀ i t (ht : start i ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α i t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (model i).metric (model i).basepoint (2 * (α i t)⁻¹),
          Geometry.Hyperbolic.ckErr (model i) (postMetric F.observation t) t⁻¹ (map i t ht) k p < α i t) ∧
      (∀ i t (_ht : start i ≤ t), ∀ x ∈ sourceSlice (Ω i) t,
        Nonempty (PersistentModelPatch F (model i) (start i) (α i)
          (sourceSlice (Ω i)) (map i) t x)) ∧
      (∃ Td : ℝ, ∀ t (i j : Fin count) (hi : start i ≤ t) (hj : start j ≤ t), Td ≤ t → i ≠ j →
        Disjoint (map i t hi '' (sourceSlice (Ω i) t : Set (model i).Carrier))
          (map j t hj '' (sourceSlice (Ω j) t : Set (model j).Carrier))) ∧
      (∃ w0 : ℝ, 0 < w0 ∧ ∃ (β : ℝ → ℝ) (Tc : ℝ), (∀ t, Tc ≤ t → 0 < β t) ∧
        AntitoneOn β (Ici Tc) ∧ (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → β t < ε) ∧
        ∀ t (ht0 : 0 < t), Tc ≤ t → ∀ w' : ℝ, β t ≤ w' → w' ≤ w0 →
          ∀ (p : (postStage F.observation t).Carrier) (r : ℝ), 0 < r →
            CurvatureRadius.curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) p =
              ENNReal.ofReal r →
            ENNReal.ofReal (w' * r ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr ht0) (postMetric F.observation t)) p r →
            ∃ (i : Fin count) (hi : start i ≤ t),
              p ∈ map i t hi '' riemannianBallOf (model i).metric (model i).basepoint w'⁻¹)) :
    ∃ B : BufferedPersistentCores F K,
      Nonempty (∀ i : Fin B.count, HyperbolicTruncation (B.model i)) := by
  obtain ⟨count, model, start, α, Ω, map, hs0, hα0, hαanti, hαdec, hsmooth, hemb, hball, herr,
    hpatch, ⟨Td, hdisj⟩, ⟨w0, hw0, β, Tc, hβ0, hβanti, hβdec, hcov⟩⟩ := hfam
  have hc : (0 : ℝ) < 2 * ((count : ℝ) + 1) := by positivity
  choose Tw hTw using fun i => hαdec i (w0 / (2 * ((count : ℝ) + 1))) (div_pos hw0 hc)
  obtain ⟨Tb, hTb⟩ := hβdec (w0 / 2) (by positivity)
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℝ, s = 1 + |Td| + |Tc| + |Tb| + (∑ j, |start j|) + ∑ j, |Tw j| :=
    ⟨_, rfl⟩
  have habs : 0 ≤ |Td| ∧ 0 ≤ |Tc| ∧ 0 ≤ |Tb| ∧ 0 ≤ ∑ j, |start j| ∧ 0 ≤ ∑ j, |Tw j| :=
    ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, Finset.sum_nonneg fun j _ => abs_nonneg _,
      Finset.sum_nonneg fun j _ => abs_nonneg _⟩
  have hs0pos : 0 < s₀ := by rw [hs₀]; linarith [habs.1, habs.2.1, habs.2.2.1, habs.2.2.2.1]
  have hstart : ∀ i, start i ≤ s₀ := fun i => by
    rw [hs₀]; linarith [(le_abs_self (start i)).trans
      (Finset.single_le_sum (f := fun j => |start j|) (fun j _ => abs_nonneg (start j))
        (Finset.mem_univ i)),
      habs.1, habs.2.1, habs.2.2.1, habs.2.2.2.2]
  have hTwle : ∀ i, Tw i ≤ s₀ := fun i => by
    rw [hs₀]; linarith [(le_abs_self (Tw i)).trans
      (Finset.single_le_sum (f := fun j => |Tw j|) (fun j _ => abs_nonneg (Tw j))
        (Finset.mem_univ i)),
      habs.1, habs.2.1, habs.2.2.1, habs.2.2.2.1]
  have hTd : Td ≤ s₀ := by
    rw [hs₀]; linarith [le_abs_self Td, habs.2.1, habs.2.2.1, habs.2.2.2.1, habs.2.2.2.2]
  have hTc : Tc ≤ s₀ := by
    rw [hs₀]; linarith [le_abs_self Tc, habs.1, habs.2.2.1, habs.2.2.2.1, habs.2.2.2.2]
  have hTble : Tb ≤ s₀ := by
    rw [hs₀]; linarith [le_abs_self Tb, habs.1, habs.2.1, habs.2.2.2.1, habs.2.2.2.2]
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, ∀ t, A t = β t + ∑ i, α i t := ⟨_, fun _ => rfl⟩
  have hαpos : ∀ i t, s₀ ≤ t → 0 < α i t := fun i t ht => hα0 i t ((hstart i).trans ht)
  have hβpos : ∀ t, s₀ ≤ t → 0 < β t := fun t ht => hβ0 t (hTc.trans ht)
  have hαle : ∀ i t, s₀ ≤ t → α i t ≤ A t := fun i t ht => by
    rw [hA]
    have := Finset.single_le_sum (f := fun j => α j t) (fun j _ => (hαpos j t ht).le)
      (Finset.mem_univ i)
    linarith [hβpos t ht]
  have hβle : ∀ t, s₀ ≤ t → β t ≤ A t := fun t ht => by
    rw [hA]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (hαpos j t ht).le]
  have hApos : ∀ t, s₀ ≤ t → 0 < A t := fun t ht => (hβpos t ht).trans_le (hβle t ht)
  have hAw0 : ∀ t, s₀ ≤ t → A t ≤ w0 := fun t ht => by
    rw [hA]
    have h1 := DifferentialGeometry.Analysis.sum_le_half (fun i => α i t) hw0 fun i => (hTw i t ((hTwle i).trans ht)).le
    linarith [hTb t (hTble.trans ht)]
  have hinv : ∀ i t, s₀ ≤ t → (A t)⁻¹ ≤ (α i t)⁻¹ := fun i t ht =>
    inv_anti₀ (hαpos i t ht) (hαle i t ht)
  have hball' : ∀ i t (ht : s₀ ≤ t) (c : ℝ), c ≤ 2 →
      riemannianBallOf (model i).metric (model i).basepoint (c * (A t)⁻¹) ⊆
        sourceSlice (Ω i) t := fun i t ht c hc2 => by
    refine (riemannianBallOf_mono _ _ ?_).trans (hball i t ((hstart i).trans ht))
    have h1 := hinv i t ht
    have h2 : 0 < (A t)⁻¹ := inv_pos.mpr (hApos t ht)
    nlinarith
  have hballα : ∀ i t (ht : s₀ ≤ t) (c : ℝ), c ≤ 2 →
      riemannianBallOf (model i).metric (model i).basepoint (c * (A t)⁻¹) ⊆
        riemannianBallOf (model i).metric (model i).basepoint (2 * (α i t)⁻¹) :=
    fun i t ht c hc2 => riemannianBallOf_mono _ _ (by
      have h1 := hinv i t ht
      have h2 : 0 < (A t)⁻¹ := inv_pos.mpr (hApos t ht)
      nlinarith)
  have hk : ∀ i t (_ : s₀ ≤ t) (k : ℕ), k ≤ max K ⌈(A t)⁻¹⌉₊ → k ≤ max K ⌈(α i t)⁻¹⌉₊ :=
    fun i t ht k hk => hk.trans (max_le_max le_rfl (Nat.ceil_mono (hinv i t ht)))
  have hanti : AntitoneOn A (Ici s₀) := fun a ha b hb hab => by
    rw [hA, hA]
    have hβab := hβanti (mem_Ici.mpr (hTc.trans ha)) (mem_Ici.mpr (hTc.trans hb)) hab
    have hsum : ∑ i, α i b ≤ ∑ i, α i a := Finset.sum_le_sum fun i _ =>
      hαanti i (mem_Ici.mpr ((hstart i).trans ha)) (mem_Ici.mpr ((hstart i).trans hb)) hab
    linarith
  have hdecay : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → A t < ε := fun ε hε => by
    choose Te hTe using fun i => hαdec i (ε / (2 * ((count : ℝ) + 1))) (div_pos hε hc)
    obtain ⟨Tβ, hTβ⟩ := hβdec (ε / 2) (by positivity)
    refine ⟨|Tβ| + ∑ j, |Te j|, fun t ht => ?_⟩
    have hs : 0 ≤ ∑ j, |Te j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    rw [hA]
    have h1 := DifferentialGeometry.Analysis.sum_le_half (fun i => α i t) hε fun i =>
      (hTe i t (by
        have hTs := (le_abs_self (Te i)).trans
          (Finset.single_le_sum (f := fun j => |Te j|) (fun j _ => abs_nonneg (Te j))
            (Finset.mem_univ i))
        linarith [hTs, abs_nonneg Tβ])).le
    linarith [hTβ t (by linarith [le_abs_self Tβ])]
  refine ⟨{
    count := count
    model := model
    start := s₀
    start_pos := hs0pos
    accuracy := A
    accuracy_pos := hApos
    accuracy_antitone := hanti
    accuracy_decay := hdecay
    domain := fun i t => sourceSlice (Ω i) t
    map := fun i t ht => map i t ((hstart i).trans ht)
    smooth := fun i t ht => hsmooth i t _
    embedding := fun i t ht => hemb i t _
    advertised_ball := fun i t ht => by
      simpa only [one_mul] using hball' i t ht 1 (by norm_num)
    exhausts := fun i S hS => by
      obtain ⟨R, hR, hSR⟩ := FiniteVolumeHyperbolicModel.exists_ball_of_isCompact hS
      obtain ⟨T1, hT1⟩ := hαdec i R⁻¹ (inv_pos.mpr hR)
      refine ⟨max s₀ T1, fun t ht => hSR.trans ?_⟩
      have hts : s₀ ≤ t := (le_max_left _ _).trans ht
      refine (riemannianBallOf_mono _ _ ?_).trans (hball i t ((hstart i).trans hts))
      have h1 : R < (α i t)⁻¹ :=
        (lt_inv_comm₀ (hαpos i t hts) hR).mp (hT1 t ((le_max_right _ _).trans ht))
      linarith
    disjoint := fun t ht i j hij => hdisj t i j _ _ (hTd.trans ht) hij
    metric_error := fun i t ht => by
      intro h error k hk' p hp
      exact (herr i t ((hstart i).trans ht) k (hk i t ht k hk') p
        (hballα i t ht 1 (by norm_num) (by simpa only [one_mul] using hp))).trans_le
        (hαle i t ht)
    thick_covered := fun t ht p r hr hcr hvol => by
      obtain ⟨i, hi, hp⟩ := hcov t (hs0pos.trans_le ht) (hTc.trans ht) (A t) (hβle t ht)
        (hAw0 t ht) p r hr hcr hvol
      exact ⟨i, hp⟩
    static_patches := fun i t ht x hx =>
      persistentModelPatch_mono (hpatch i t ((hstart i).trans ht) x hx) (hstart i)
        (fun t' ht' => (hαpos i t' ht').le) (fun t' ht' => hαle i t' ht') (fun _ _ => le_rfl)
    buffer_domain := fun i t ht => hball' i t ht 2 le_rfl
    buffer_error := fun i t ht => by
      intro h error k hk' p hp
      exact (herr i t ((hstart i).trans ht) k (hk i t ht k hk') p
        (hballα i t ht 2 le_rfl hp)).trans_le (hαle i t ht) }, ⟨?_⟩⟩
  exact fun i => Classical.choice (hHG03 _)

end DifferentialGeometry.RicciFlow.LongTime
