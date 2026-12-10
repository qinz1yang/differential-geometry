module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PatchCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickRadiusTransfer
public import DifferentialGeometry.Topology.Manifold.Embedding
public import DifferentialGeometry.Topology.Separation.NormalClosureSeparation
public import DifferentialGeometry.Geometry.Collapse.InducedVolumeComparison
public import DifferentialGeometry.Geometry.Metric.Pullback.EmbeddingPullback
public import DifferentialGeometry.Analysis.ParameterSelection.SlowRadius

public section

section x_descaf_design_110_14

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem riemannianClosedBallOf_subset_ballOf (H : FiniteVolumeHyperbolicModel.{u})
    {r r' : ℝ} (hr : 0 ≤ r) (h : r < r') :
    riemannianClosedBallOf H.metric H.basepoint r ⊆ riemannianBallOf H.metric H.basepoint r' :=
  fun _ hx => lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt h)).mpr h)

theorem disjoint_fixed_radius {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (hHG03 : ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H))
    (wstar : ℝ) (hw : 0 < wstar) {count : ℕ} (model : Fin count → FiniteVolumeHyperbolicModel.{u})
    (start : Fin count → ℝ) (Ω : ∀ i, TopologicalSpace.Opens (ℝ × (model i).Carrier))
    (map : ∀ i (t : ℝ), start i ≤ t → (model i).Carrier → (postStage F.observation t).Carrier)
    (hstart : ∀ i, 0 < start i)
    (hinv2 : ∀ i, ∃ (β : ℝ → ℝ) (Ω' : TopologicalSpace.Opens (ℝ × (model i).Carrier)),
      (∀ t, start i ≤ t → 0 < β t) ∧ (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → β t < ε) ∧
      (∀ t (ht : start i ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map i t ht) (sourceSlice Ω' t)) ∧
      (∀ t (ht : start i ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : sourceSlice Ω' t => map i t ht x)) ∧
      (∀ t, start i ≤ t → riemannianBallOf (model i).metric (model i).basepoint (2 * (β t)⁻¹) ⊆
        sourceSlice Ω' t) ∧
      (∀ t (ht : start i ≤ t), ∀ k : ℕ, k ≤ max K ⌈(β t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (model i).metric (model i).basepoint (2 * (β t)⁻¹),
          Geometry.Hyperbolic.ckErr (model i) (postMetric F.observation t) t⁻¹ (map i t ht) k p < β t) ∧
      (∀ t, start i ≤ t → (sourceSlice (Ω i) t : Set (model i).Carrier) ⊆
        riemannianBallOf (model i).metric (model i).basepoint (2 * β t)⁻¹)) :
    ∃ R0 : Fin count → ℝ, ∀ (H : FiniteVolumeHyperbolicModel.{u}) (sH : ℝ) (hsH : 0 < sH)
      (αH : ℝ → ℝ) (ΩH : TopologicalSpace.Opens (ℝ × H.Carrier))
      (mapH : (t : ℝ) → sH ≤ t → H.Carrier → (postStage F.observation t).Carrier),
      (∀ t, sH ≤ t → 0 < αH t) → (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → αH t < ε) →
      (∀ t (ht : sH ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mapH t ht) (sourceSlice ΩH t)) →
      (∀ t, sH ≤ t → riemannianBallOf H.metric H.basepoint (2 * (αH t)⁻¹) ⊆ sourceSlice ΩH t) →
      (∀ t (ht : sH ≤ t), ∀ y ∈ riemannianBallOf H.metric H.basepoint 1, ∃ r : ℝ, 0 < r ∧
        CurvatureRadius.curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (hsH.trans_le ht))
          (postMetric F.observation t)) (mapH t ht y) = ENNReal.ofReal r ∧
        ENNReal.ofReal (wstar * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹
          (inv_pos.mpr (hsH.trans_le ht)) (postMetric F.observation t)) (mapH t ht y) r) →
      (∀ i : Fin count, ∃ T : ℝ, ∀ t (hn : sH ≤ t) (hi : start i ≤ t), T ≤ t →
        mapH t hn H.basepoint ∉
          map i t hi '' riemannianBallOf (model i).metric (model i).basepoint (R0 i)) →
      ∀ R : ℝ, (∃ w : ℝ, 0 < w ∧ ∃ T : ℝ, ∀ t (ht : sH ≤ t), T ≤ t →
        ∀ y ∈ riemannianBallOf H.metric H.basepoint R, ∃ r : ℝ, 0 < r ∧
          CurvatureRadius.curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (hsH.trans_le ht))
            (postMetric F.observation t)) (mapH t ht y) = ENNReal.ofReal r ∧
          ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹
            (inv_pos.mpr (hsH.trans_le ht)) (postMetric F.observation t)) (mapH t ht y) r) →
      ∃ T : ℝ, ∀ t (i : Fin count) (hi : start i ≤ t) (hn : sH ≤ t), T ≤ t →
        Disjoint (map i t hi '' (sourceSlice (Ω i) t : Set (model i).Carrier))
          (mapH t hn '' riemannianBallOf H.metric H.basepoint R) := by
  choose β Ω' hβpos hβdec hsm hem hba hck hinv using hinv2
  have key := fun i => thick_transfer F K (model i) (Classical.choice (hHG03 (model i)))
    (start i) (hstart i) (β i) (Ω' i) (map i) (hβpos i) (hβdec i) (hem i) (hsm i) (hba i) (hck i)
  choose w0 hw0 T7 hT7 using key
  refine ⟨fun i => (min wstar (w0 i))⁻¹ + 1, ?_⟩
  intro H sH hsH αH ΩH mapH hαpos hαdec hHsm hHba hthick hesc R hlow
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, fun t i hi hn _ => Set.disjoint_left.mpr fun z _ hz => ?_⟩
    obtain ⟨y, hy, -⟩ := hz
    have hy' : riemannianEDistOf H.metric H.basepoint y < ENNReal.ofReal R := hy
    rw [ENNReal.ofReal_of_nonpos hR] at hy'
    exact ENNReal.not_lt_zero hy'
  obtain ⟨w, hwpos, TL, hTL⟩ := hlow
  have hv : ∀ i, 0 < min w (w0 i) := fun i => lt_min hwpos (hw0 i)
  choose Tb hTb using fun i => hβdec i (min w (w0 i) / 2) (half_pos (hv i))
  choose Te hTe using hesc
  obtain ⟨Tα, hTα⟩ := hαdec (2 / R) (div_pos two_pos hR)
  refine ⟨max (max TL Tα) (∑ i, (|T7 i| + |Tb i| + |Te i|)), ?_⟩
  intro t i hi hn hT
  have hle : |T7 i| + |Tb i| + |Te i| ≤ t :=
    (Finset.single_le_sum (f := fun j => |T7 j| + |Tb j| + |Te j|) (fun j _ => by positivity)
      (Finset.mem_univ i)).trans ((le_max_right _ _).trans hT)
  have hT7i : T7 i ≤ t := (le_abs_self _).trans (by linarith [abs_nonneg (Tb i), abs_nonneg (Te i)])
  have hTbi : Tb i ≤ t := (le_abs_self _).trans (by linarith [abs_nonneg (T7 i), abs_nonneg (Te i)])
  have hTei : Te i ≤ t := (le_abs_self _).trans (by linarith [abs_nonneg (T7 i), abs_nonneg (Tb i)])
  have hTLt : TL ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTαt : Tα ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hb := hβpos i t hi
  set ρ : ℝ := (2 * β i t)⁻¹ with hρ
  have hρpos : 0 < ρ := inv_pos.mpr (by positivity)
  have hρ1 : ρ < (β i t)⁻¹ := by
    rw [hρ, mul_inv]; nlinarith [inv_pos.mpr hb]
  have hρ2 : ρ < 2 * (β i t)⁻¹ := by nlinarith [inv_pos.mpr hb]
  have hCB : riemannianClosedBallOf (model i).metric (model i).basepoint ρ ⊆
      riemannianBallOf (model i).metric (model i).basepoint (β i t)⁻¹ :=
    riemannianClosedBallOf_subset_ballOf _ hρpos.le hρ1
  have hBC : riemannianBallOf (model i).metric (model i).basepoint ρ ⊆
      riemannianClosedBallOf (model i).metric (model i).basepoint ρ := fun x hx => by
    simp only [riemannianBallOf, riemannianClosedBallOf, Set.mem_ofPred_eq] at hx ⊢; exact hx.le
  have hCU : riemannianClosedBallOf (model i).metric (model i).basepoint ρ ⊆ sourceSlice (Ω' i) t :=
    (riemannianClosedBallOf_subset_ballOf _ hρpos.le hρ2).trans (hba i t hi)
  have hAopen : IsOpen (map i t hi '' riemannianBallOf (model i).metric (model i).basepoint ρ) :=
    DifferentialGeometry.Topology.Manifold.isOpen_image_of_isSmoothEmbedding_opens _ (map i t hi)
      rfl (hem i t hi) (Geometry.Metric.isOpen_riemannianBallOf (model i).metric (model i).basepoint ρ)
      (hBC.trans hCU)
  have htr : ∀ (v : ℝ), 0 < v → v ≤ w0 i → ∀ q ∈ riemannianClosedBallOf (model i).metric
      (model i).basepoint ρ, ∀ r : ℝ, 0 < r →
      CurvatureRadius.curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ((hstart i).trans_le hi))
        (postMetric F.observation t)) (map i t hi q) = ENNReal.ofReal r →
      ENNReal.ofReal (v * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr ((hstart i).trans_le hi))
        (postMetric F.observation t)) (map i t hi q) r →
      q ∈ riemannianBallOf (model i).metric (model i).basepoint v⁻¹ :=
    fun v hv0 hvle q hq r hr hcr hvol => hT7 i t hi hT7i v hv0 hvle q (hCB hq) r hr hcr hvol
  have hRα : R < 2 * (αH t)⁻¹ := by
    have h1 := hTα t hTαt
    have hαpos := hαpos t hn
    rw [lt_div_iff₀ hR] at h1
    rw [← div_eq_mul_inv, lt_div_iff₀ hαpos]; linarith
  have hBH : riemannianBallOf H.metric H.basepoint R ⊆ sourceSlice ΩH t :=
    (riemannianBallOf_mono _ _ hRα.le).trans (hHba t hn)
  have hNconn : IsPreconnected (mapH t hn '' riemannianBallOf H.metric H.basepoint R) :=
    ((isPathConnected_riemannianBallOf H.metric H.basepoint hR).image'
      ((hHsm t hn).continuousOn.mono hBH)).isConnected.isPreconnected
  have hbase : H.basepoint ∈ riemannianBallOf H.metric H.basepoint R := by
    change riemannianEDistOf H.metric H.basepoint H.basepoint < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR
  have hx0 : mapH t hn H.basepoint ∉ map i t hi '' riemannianBallOf (model i).metric
      (model i).basepoint ρ := by
    rintro ⟨q, hq, hqe⟩
    apply hTe i t hn hi hTei
    refine ⟨q, ?_, hqe⟩
    have hb1 : H.basepoint ∈ riemannianBallOf H.metric H.basepoint 1 := by
      change riemannianEDistOf H.metric H.basepoint H.basepoint < ENNReal.ofReal 1
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr one_pos
    obtain ⟨r, hr, hcr, hvol⟩ := hthick t hn H.basepoint hb1
    rw [← hqe] at hcr hvol
    have hv0 : 0 < min wstar (w0 i) := lt_min hw (hw0 i)
    have hmem := htr (min wstar (w0 i)) hv0 (min_le_right _ _) q (hBC hq) r hr hcr
      ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (by positivity : (0 : ℝ) ≤ r ^ 3))).trans hvol)
    exact riemannianBallOf_mono _ _ (by linarith) hmem
  refine Set.disjoint_left.mpr fun z hz hzN => ?_
  obtain ⟨x, hx, rfl⟩ := hz
  have hzA : map i t hi x ∈ map i t hi '' riemannianBallOf (model i).metric (model i).basepoint ρ :=
    ⟨x, hinv i t hi hx, rfl⟩
  obtain ⟨q, hqC, hqB, hqN⟩ := DifferentialGeometry.Topology.exists_mem_diff_of_isPreconnected_image (map i t hi) hBC
    ((model i).complete.closedEBall_isCompact _ _)
    ((hsm i t hi).continuousOn.mono hCU) hAopen hNconn ⟨H.basepoint, hbase, rfl⟩ hx0
    ⟨_, hzN, hzA⟩
  obtain ⟨y, hy, hye⟩ := hqN
  obtain ⟨r, hr, hcr, hvol⟩ := hTL t hn hTLt y hy
  rw [hye] at hcr hvol
  have hmem := htr (min w (w0 i)) (hv i) (min_le_right _ _) q hqC r hr hcr
    ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (by positivity : (0 : ℝ) ≤ r ^ 3))).trans hvol)
  have hβv : 2 * β i t ≤ min w (w0 i) := by linarith [hTb i t hTbi]
  have hvρ : (min w (w0 i))⁻¹ ≤ ρ := by
    rw [hρ]; exact inv_anti₀ (by positivity) hβv
  exact hqB (riemannianBallOf_mono _ _ hvρ hmem)

end DifferentialGeometry.RicciFlow.LongTime
end
end x_descaf_design_110_14

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_slow_radius (H : FiniteVolumeHyperbolicModel.{u}) {sH : ℝ} (hsH : 0 < sH)
    (a : ℝ → ℝ) (hpos : ∀ t, sH ≤ t → 0 < a t) (hanti : AntitoneOn a (Ici sH))
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → a t < ε)
    (D : ℝ → ℝ → Prop) (hD : ∀ R : ℝ, ∃ T : ℝ, ∀ t, T ≤ t → D R t) :
    ∃ (L : ℝ → ℝ) (U : Set (ℝ × H.Carrier)), IsOpen U ∧
      (∀ t, sH ≤ t → ∀ x, (t, x) ∈ U ↔ x ∈ riemannianBallOf H.metric H.basepoint (L t)) ∧
      (∀ t, 0 < L t) ∧ MonotoneOn L (Ici sH) ∧
      (∀ M : ℝ, ∃ T : ℝ, ∀ t, T ≤ t → sH ≤ t → M < L t) ∧
      (∀ t, sH ≤ t → L t ≤ (2 * a t)⁻¹) ∧
      ∃ Td : ℝ, ∀ t, Td ≤ t → sH ≤ t → D (L t) t := by
  classical
  have ha0 := hpos sH le_rfl
  have hℓ0 : 0 < (2 * a sH)⁻¹ := inv_pos.mpr (by positivity)
  let Lk : ℕ → ℝ := fun k => (2 * a sH)⁻¹ + k
  have hLk : ∀ k, 0 < Lk k := fun k => by positivity
  have hLkm : Monotone Lk := fun j k hjk => by
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    simp only [Lk]; linarith
  choose T1 hT1 using fun k : ℕ => hD (Lk k)
  choose T2 hT2 using fun k : ℕ => hdec (2 * Lk k)⁻¹ (inv_pos.mpr (by positivity))
  let S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, (|T1 (j + 1)| + |T2 (j + 1)|)
  have hSm : Monotone S := fun j k hjk => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hjk) (fun _ _ _ => by positivity)
  have hS0 : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg fun _ _ => by positivity
  have hST : ∀ j, |T1 (j + 1)| + |T2 (j + 1)| ≤ S (j + 1) := fun j =>
    Finset.single_le_sum (f := fun j => |T1 (j + 1)| + |T2 (j + 1)|) (fun _ _ => by positivity)
      (Finset.self_mem_range_succ j)
  let τ : ℕ → ℝ := fun k => sH - 1 + k + S k
  have hτge : ∀ k, sH - 1 + k ≤ τ k := fun k => by simp only [τ]; linarith [hS0 k]
  have hT1τ : ∀ j, T1 (j + 1) ≤ τ (j + 1) := fun j => by
    simp only [τ]; push_cast
    linarith [le_abs_self (T1 (j + 1)), abs_nonneg (T2 (j + 1)), hST j]
  have hT2τ : ∀ j, T2 (j + 1) ≤ τ (j + 1) := fun j => by
    simp only [τ]; push_cast
    linarith [le_abs_self (T2 (j + 1)), abs_nonneg (T1 (j + 1)), hST j]
  let N : ℝ → ℕ := fun t => ⌈t - sH + 1⌉₊
  have hN : ∀ k t, τ k < t → k ≤ N t := fun k t h => by
    have h1 : (k : ℝ) ≤ ⌈t - sH + 1⌉₊ := by linarith [hτge k, Nat.le_ceil (t - sH + 1)]
    exact_mod_cast h1
  let κ : ℝ → ℕ := fun t => Nat.findGreatest (fun k => τ k < t) (N t)
  have hτ0 : ∀ t, sH ≤ t → τ 0 < t := fun t ht => by simp [τ, S]; linarith
  have hspec : ∀ t, sH ≤ t → τ (κ t) < t := fun t ht =>
    Nat.findGreatest_spec (P := fun k => τ k < t) (Nat.zero_le _) (hτ0 t ht)
  have hle : ∀ k t, τ k < t → k ≤ κ t := fun k t h => Nat.le_findGreatest (hN k t h) h
  refine ⟨fun t => Lk (κ t), ⋃ k, Ioi (τ k) ×ˢ riemannianBallOf H.metric H.basepoint (Lk k),
    isOpen_iUnion fun k => isOpen_Ioi.prod (Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint (Lk k)), ?_,
    fun t => hLk _, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    simp only [mem_iUnion, mem_prod, mem_Ioi]
    constructor
    · rintro ⟨k, hk, hx⟩
      exact riemannianBallOf_mono _ _ (hLkm (hle k t hk)) hx
    · intro hx; exact ⟨κ t, hspec t ht, hx⟩
  · intro s hs t ht hst
    exact hLkm (hle _ t ((hspec s hs).trans_le hst))
  · intro M
    refine ⟨τ ⌈M⌉₊ + 1, fun t hT ht => ?_⟩
    have hk := hle ⌈M⌉₊ t (by linarith)
    have h1 : (⌈M⌉₊ : ℝ) ≤ κ t := by exact_mod_cast hk
    simp only [Lk]; linarith [Nat.le_ceil M]
  · intro t ht
    have hat := hpos t ht
    change Lk (κ t) ≤ (2 * a t)⁻¹
    rcases Nat.eq_zero_or_pos (κ t) with h0 | hpos'
    · rw [h0]; simp only [Lk, Nat.cast_zero, add_zero]
      exact inv_anti₀ (by positivity) (by linarith [hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht])
    · obtain ⟨j, hj⟩ : ∃ j, κ t = j + 1 := ⟨κ t - 1, by omega⟩
      have hτj : τ (j + 1) < t := by rw [← hj]; exact hspec t ht
      have h2 := hT2 (j + 1) t (by linarith [hT2τ j])
      rw [hj, le_inv_comm₀ (hLk _) (by positivity)]
      rw [mul_inv] at h2
      linarith
  · refine ⟨τ 1 + 1, fun t hT ht => ?_⟩
    have h1 : 1 ≤ κ t := hle 1 t (by linarith)
    obtain ⟨j, hj⟩ : ∃ j, κ t = j + 1 := ⟨κ t - 1, by omega⟩
    have hτj : τ (j + 1) < t := by rw [← hj]; exact hspec t ht
    simp only
    rw [hj]
    exact hT1 (j + 1) t (by linarith [hT1τ j])

theorem patch_mono_alpha {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {H : FiniteVolumeHyperbolicModel.{u}} {T : ℝ} (hT : 0 < T)
    {α α' : ℝ → ℝ} (hαα : ∀ t, T ≤ t → 0 ≤ α t ∧ α t ≤ α' t)
    {domain : ℝ → TopologicalSpace.Opens H.Carrier}
    {f : (t : ℝ) → T ≤ t → H.Carrier → (postStage F.observation t).Carrier} {t₀ : ℝ} {x₀ : H.Carrier}
    (hp : Nonempty (PersistentModelPatch F H T α domain f t₀ x₀)) :
    Nonempty (PersistentModelPatch F H T α' domain f t₀ x₀) := by
  obtain ⟨p⟩ := hp
  exact ⟨{ p with
    speed := by
      intro t ht hTt x hx
      have h1 := p.speed t ht hTt x hx
      obtain ⟨h0, hle⟩ := hαα t hTt
      have h3 : 0 < (t : ℝ) := hT.trans_le hTt
      dsimp only at h1 ⊢
      refine lt_of_lt_of_le h1 ?_
      gcongr }⟩

theorem hstep {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (hHG03 : ∀ H : FiniteVolumeHyperbolicModel.{u}, Nonempty (HyperbolicTruncation H))
    (HLOW : ∀ (H : FiniteVolumeHyperbolicModel.{u}) (sH : ℝ) (hsH : 0 < sH) (αH : ℝ → ℝ)
      (ΩH : TopologicalSpace.Opens (ℝ × H.Carrier))
      (mapH : (t : ℝ) → sH ≤ t → H.Carrier → (postStage F.observation t).Carrier),
      (∀ t, sH ≤ t → 0 < αH t) → (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → αH t < ε) →
      (∀ t (ht : sH ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mapH t ht) (sourceSlice ΩH t)) →
      (∀ t (ht : sH ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice ΩH t => mapH t ht x)) →
      (∀ t, sH ≤ t → riemannianBallOf H.metric H.basepoint (2 * (αH t)⁻¹) ⊆ sourceSlice ΩH t) →
      (∀ t (ht : sH ≤ t), ∀ k : ℕ, k ≤ max K ⌈(αH t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (αH t)⁻¹),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (mapH t ht) k p < αH t) →
      ∀ R : ℝ, ∃ w : ℝ, 0 < w ∧ ∃ T : ℝ, ∀ t (ht : sH ≤ t), T ≤ t →
        ∀ y ∈ riemannianBallOf H.metric H.basepoint R, ∃ r : ℝ, 0 < r ∧
          CurvatureRadius.curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (hsH.trans_le ht))
            (postMetric F.observation t)) (mapH t ht y) = ENNReal.ofReal r ∧
          ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹
            (inv_pos.mpr (hsH.trans_le ht)) (postMetric F.observation t)) (mapH t ht y) r)
    :
    ∀ wstar : ℝ, 0 < wstar →
      ∀ (count : ℕ) (model : Fin count → FiniteVolumeHyperbolicModel.{u})
        (start : Fin count → ℝ) (α : Fin count → ℝ → ℝ)
        (Ω : ∀ i, TopologicalSpace.Opens (ℝ × (model i).Carrier))
        (map : ∀ i (t : ℝ), start i ≤ t → (model i).Carrier → (postStage F.observation t).Carrier),
        (      (∀ i, 0 < start i) ∧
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
          (sourceSlice (Ω i)) (map i) t x))) →
        (∀ i, (∃ (β : ℝ → ℝ) (Ω' : TopologicalSpace.Opens (ℝ × (model i).Carrier)),
      (∀ t, start i ≤ t → 0 < β t) ∧ (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → β t < ε) ∧
      (∀ t (ht : start i ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map i t ht) (sourceSlice Ω' t)) ∧
      (∀ t (ht : start i ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : sourceSlice Ω' t => map i t ht x)) ∧
      (∀ t, start i ≤ t → riemannianBallOf (model i).metric (model i).basepoint (2 * (β t)⁻¹) ⊆
        sourceSlice Ω' t) ∧
      (∀ t (ht : start i ≤ t), ∀ k : ℕ, k ≤ max K ⌈(β t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (model i).metric (model i).basepoint (2 * (β t)⁻¹),
          Geometry.Hyperbolic.ckErr (model i) (postMetric F.observation t) t⁻¹ (map i t ht) k p < β t) ∧
      (∀ t, start i ≤ t → (sourceSlice (Ω i) t : Set (model i).Carrier) ⊆
        riemannianBallOf (model i).metric (model i).basepoint (2 * β t)⁻¹))) →
              (∃ Td : ℝ, ∀ t (i j : Fin count) (hi : start i ≤ t) (hj : start j ≤ t), Td ≤ t → i ≠ j →
        Disjoint (map i t hi '' (sourceSlice (Ω i) t : Set (model i).Carrier))
          (map j t hj '' (sourceSlice (Ω j) t : Set (model j).Carrier))) →
        ∃ R0 : Fin count → ℝ, ∀ (H : FiniteVolumeHyperbolicModel.{u}) (sH : ℝ) (hsH : 0 < sH)
          (αH : ℝ → ℝ) (ΩH : TopologicalSpace.Opens (ℝ × H.Carrier))
          (mapH : (t : ℝ) → sH ≤ t → H.Carrier → (postStage F.observation t).Carrier),
          (        (∀ t, sH ≤ t → 0 < αH t) ∧ AntitoneOn αH (Ici sH) ∧
        (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → αH t < ε) ∧
        (∀ t (ht : sH ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mapH t ht) (sourceSlice ΩH t)) ∧
        (∀ t (ht : sH ≤ t),
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice ΩH t => mapH t ht x)) ∧
        (∀ t, sH ≤ t →
          riemannianBallOf H.metric H.basepoint (2 * (αH t)⁻¹) ⊆ sourceSlice ΩH t) ∧
        (∀ t (ht : sH ≤ t), ∀ k : ℕ, k ≤ max K ⌈(αH t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (αH t)⁻¹),
            Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (mapH t ht) k p < αH t) ∧
        (∀ Ω' : TopologicalSpace.Opens (ℝ × H.Carrier), Ω' ≤ ΩH →
          ∀ t (_ht : sH ≤ t), ∀ x ∈ sourceSlice Ω' t,
            Nonempty (PersistentModelPatch F H sH αH (sourceSlice Ω') mapH t x)) ∧
        (∀ t (ht : sH ≤ t), ∀ y ∈ riemannianBallOf H.metric H.basepoint 1, ∃ r : ℝ, 0 < r ∧
          CurvatureRadius.curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (hsH.trans_le ht))
            (postMetric F.observation t)) (mapH t ht y) = ENNReal.ofReal r ∧
          ENNReal.ofReal (wstar * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹
            (inv_pos.mpr (hsH.trans_le ht)) (postMetric F.observation t)) (mapH t ht y) r)) →
          (∀ i : Fin count, ∃ T : ℝ, ∀ t (hn : sH ≤ t) (hi : start i ≤ t), T ≤ t →
            mapH t hn H.basepoint ∉
              map i t hi '' riemannianBallOf (model i).metric (model i).basepoint (R0 i)) →
          ∃ (αn : ℝ → ℝ) (Ωn : TopologicalSpace.Opens (ℝ × H.Carrier)),
            (∀ t, sH ≤ t → 0 < αn t) ∧ AntitoneOn αn (Ici sH) ∧
            (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → αn t < ε) ∧
            (∀ t (ht : sH ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mapH t ht) (sourceSlice Ωn t)) ∧
            (∀ t (ht : sH ≤ t),
              IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ωn t => mapH t ht x)) ∧
            (∀ t, sH ≤ t → riemannianBallOf H.metric H.basepoint (2 * (αn t)⁻¹) ⊆ sourceSlice Ωn t) ∧
            (∀ t (ht : sH ≤ t), ∀ k : ℕ, k ≤ max K ⌈(αn t)⁻¹⌉₊ →
              ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (αn t)⁻¹),
                Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (mapH t ht) k p < αn t) ∧
            (∀ t (_ht : sH ≤ t), ∀ x ∈ sourceSlice Ωn t,
              Nonempty (PersistentModelPatch F H sH αn (sourceSlice Ωn) mapH t x)) ∧
            (∃ (β : ℝ → ℝ) (Ω' : TopologicalSpace.Opens (ℝ × (H).Carrier)),
      (∀ t, sH ≤ t → 0 < β t) ∧ (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → β t < ε) ∧
      (∀ t (ht : sH ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mapH t ht) (sourceSlice Ω' t)) ∧
      (∀ t (ht : sH ≤ t), IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : sourceSlice Ω' t => mapH t ht x)) ∧
      (∀ t, sH ≤ t → riemannianBallOf (H).metric (H).basepoint (2 * (β t)⁻¹) ⊆
        sourceSlice Ω' t) ∧
      (∀ t (ht : sH ≤ t), ∀ k : ℕ, k ≤ max K ⌈(β t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf (H).metric (H).basepoint (2 * (β t)⁻¹),
          Geometry.Hyperbolic.ckErr (H) (postMetric F.observation t) t⁻¹ (mapH t ht) k p < β t) ∧
      (∀ t, sH ≤ t → (sourceSlice Ωn t : Set (H).Carrier) ⊆
        riemannianBallOf (H).metric (H).basepoint (2 * β t)⁻¹)) ∧
            ∃ Td : ℝ, ∀ t (i : Fin count) (hi : start i ≤ t) (hn : sH ≤ t), Td ≤ t →
              Disjoint (map i t hi '' (sourceSlice (Ω i) t : Set (model i).Carrier))
                (mapH t hn '' (sourceSlice Ωn t : Set H.Carrier)) := by
  intro wstar hw count model start α Ω map h9 hinv2 _hdisj
  obtain ⟨R0, hR0⟩ := disjoint_fixed_radius F K hHG03 wstar hw model start Ω map h9.1 hinv2
  refine ⟨R0, ?_⟩
  intro H sH hsH αH ΩH mapH hH cesc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hH
  have c7' : ∀ t (ht : sH ≤ t), ∀ k : ℕ, k ≤ max K ⌈(αH t)⁻¹⌉₊ →
      ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (αH t)⁻¹),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (mapH t ht) k p < αH t := c7
  have hlow := HLOW H sH hsH αH ΩH mapH c1 c3 c4 c5 c6 c7'
  obtain ⟨L, U, hU, hUt, hLpos, hLmono, hLinf, hLa, Td, hTd⟩ :=
    DifferentialGeometry.Analysis.ParameterSelection.exists_slow_radius
      (fun R => riemannianBallOf H.metric H.basepoint R)
      (fun R => Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint R)
      (fun R R' hRR' => riemannianBallOf_mono H.metric H.basepoint hRR')
      hsH αH c1 c2 c3
      (fun R t => ∀ (i : Fin count) (hi : start i ≤ t) (hn : sH ≤ t),
        Disjoint (map i t hi '' (sourceSlice (Ω i) t : Set (model i).Carrier))
          (mapH t hn '' riemannianBallOf H.metric H.basepoint R))
      (fun R => by
        obtain ⟨T, hT⟩ := hR0 H sH hsH αH ΩH mapH c1 c3 c4 c6 c9 cesc R (hlow R)
        exact ⟨T, fun t ht i hi hn => hT t i hi hn ht⟩)
  let Ωn : TopologicalSpace.Opens (ℝ × H.Carrier) := ΩH ⊓ ⟨U, hU⟩
  have hsub : ∀ t, (sourceSlice Ωn t : Set H.Carrier) ⊆ sourceSlice ΩH t :=
    fun t x hx => hx.1
  have hLle2 : ∀ t, sH ≤ t → L t ≤ 2 * (αH t)⁻¹ := fun t ht => by
    have h := hLa t ht
    rw [mul_inv] at h
    nlinarith [inv_pos.mpr (c1 t ht)]
  have hsl : ∀ t, sH ≤ t →
      (sourceSlice Ωn t : Set H.Carrier) = riemannianBallOf H.metric H.basepoint (L t) := by
    intro t ht
    ext x
    constructor
    · intro hx; exact (hUt t ht x).mp hx.2
    · intro hx
      exact ⟨c6 t ht (riemannianBallOf_mono _ _ (hLle2 t ht) hx), (hUt t ht x).mpr hx⟩
  have hαn : ∀ t, 2 * (2 / L t)⁻¹ = L t := fun t => by
    have := (hLpos t).ne'; field_simp
  have hαle : ∀ t, sH ≤ t → αH t ≤ 2 / L t := fun t ht => by
    have h1 := c1 t ht
    have h2 := hLpos t
    rw [le_div_iff₀ h2]
    have h3 := mul_le_mul_of_nonneg_left (hLa t ht) (by positivity : (0 : ℝ) ≤ 2 * αH t)
    rw [mul_inv_cancel₀ (by positivity)] at h3
    nlinarith
  refine ⟨fun t => 2 / L t, Ωn, fun t _ => div_pos two_pos (hLpos t), ?_, ?_,
    fun t ht => (c4 t ht).mono (hsub t),
    fun t ht => Geometry.Metric.Pullback.isSmoothEmbedding_restrict_open (mapH t ht) (sourceSlice ΩH t)
      (sourceSlice Ωn t) (hsub t) (c5 t ht), ?_, ?_, ?_,
    ⟨αH, ΩH, c1, c3, c4, c5, c6, c7', fun t ht => by
      rw [hsl t ht]; exact riemannianBallOf_mono _ _ (hLa t ht)⟩, Td, ?_⟩
  · intro s hs t ht hst
    have h1 := hLpos s
    have h2 := hLmono hs ht hst
    change 2 / L t ≤ 2 / L s
    gcongr
  · intro ε hε
    obtain ⟨T, hT⟩ := hLinf (2 / ε)
    refine ⟨max T sH, fun t ht => ?_⟩
    have h1 := hT t ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht)
    have h2 := hLpos t
    rw [div_lt_iff₀ hε] at h1
    rw [div_lt_iff₀ h2]
    linarith
  · intro t ht
    rw [hαn t, hsl t ht]
  · intro t ht k hk p hp
    rw [hαn t] at hp
    have hceil : ⌈(2 / L t)⁻¹⌉₊ ≤ ⌈(αH t)⁻¹⌉₊ :=
      Nat.ceil_mono (inv_anti₀ (c1 t ht) (hαle t ht))
    exact (c7' t ht k (hk.trans (max_le_max le_rfl hceil)) p
      (riemannianBallOf_mono _ _ (hLle2 t ht) hp)).trans_le (hαle t ht)
  · intro t ht x hx
    exact patch_mono_alpha hsH (fun s hs => ⟨(c1 s hs).le, hαle s hs⟩) (c8 Ωn inf_le_left t ht x hx)
  · intro t i hi hn hT
    exact (hTd t hT hn i hi hn).mono_right (image_mono (hsl t hn).le)

end DifferentialGeometry.RicciFlow.LongTime
