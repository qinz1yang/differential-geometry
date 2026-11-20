module

public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PatchCore
public import DifferentialGeometry.Analysis.Calculus.DyadicSmoothing
public import DifferentialGeometry.Geometry.Metric.Comparison.ApproximateIsometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CoverCkErr

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem nearIso {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (Hold : FiniteVolumeHyperbolicModel.{u}) (K : ℕ) (start : ℝ) (hstart : 0 < start)
    (mold : (t : ℝ) → start ≤ t → Hold.Carrier → (postStage F.observation t).Carrier)
    (α : ℝ → ℝ) (Ω : TopologicalSpace.Opens (ℝ × Hold.Carrier))
    (hαpos : ∀ t, start ≤ t → 0 < α t)
    (hαlim : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α t < ε)
    (hsm : ∀ t (ht : start ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mold t ht) (sourceSlice Ω t))
    (hemb : ∀ t (ht : start ≤ t),
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ω t => mold t ht x))
    (hball : ∀ t, start ≤ t →
      riemannianBallOf Hold.metric Hold.basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t)
    (hck : ∀ t (ht : start ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
      ∀ p ∈ riemannianBallOf Hold.metric Hold.basepoint (2 * (α t)⁻¹),
        Geometry.Hyperbolic.ckErr Hold (postMetric F.observation t) t⁻¹ (mold t ht) k p < α t)
    (R L : ℝ) (hL : 0 < L) :
    ∃ T1 : ℝ, ∀ s (hs : start ≤ s), T1 ≤ s →
      α s < 1 / 2 ∧
      (∀ q ∈ riemannianBallOf Hold.metric Hold.basepoint (R - L), ∀ {A : ℝ}, A < L / 2 →
        ∀ y : (postStage F.observation s).Carrier,
        riemannianEDistOf (scaleMetric s⁻¹ (inv_pos.mpr (hstart.trans_le hs)) (postMetric F.observation s))
          (mold s hs q) y < ENNReal.ofReal A →
        ∃ q' ∈ riemannianBallOf Hold.metric Hold.basepoint R, mold s hs q' = y ∧
          riemannianEDistOf Hold.metric q q' ≤ ENNReal.ofReal (1 / Real.sqrt (1 - α s)) *
            riemannianEDistOf (scaleMetric s⁻¹ (inv_pos.mpr (hstart.trans_le hs)) (postMetric F.observation s))
              (mold s hs q) y) ∧
      (∀ q ∈ riemannianBallOf Hold.metric Hold.basepoint (R - L), ∀ q' : Hold.Carrier,
        riemannianEDistOf Hold.metric q q' < ENNReal.ofReal L →
        riemannianEDistOf (scaleMetric s⁻¹ (inv_pos.mpr (hstart.trans_le hs)) (postMetric F.observation s))
          (mold s hs q) (mold s hs q') ≤
          ENNReal.ofReal (Real.sqrt (1 + α s)) * riemannianEDistOf Hold.metric q q') := by
  obtain ⟨T1, hT1⟩ := hαlim (min (1 / 2) (1 / (|R| + 1))) (lt_min (by norm_num) (by positivity))
  refine ⟨max T1 start, fun s hs hsT => ?_⟩
  have hs1 : T1 ≤ s := (le_max_left _ _).trans hsT
  have hαr := hT1 s hs1
  have hα0 := hαpos s hs
  have hαhalf : α s < 1 / 2 := lt_of_lt_of_le hαr (min_le_left _ _)
  have hαR : α s < 1 / (|R| + 1) := lt_of_lt_of_le hαr (min_le_right _ _)
  have hRlt : R < 2 * (α s)⁻¹ := by
    have h1 : |R| + 1 < (α s)⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) hα0]
      simpa [one_div] using hαR
    have := le_abs_self R
    have hpos : 0 < (α s)⁻¹ := inv_pos.mpr hα0
    linarith
  have hspos : 0 < s := hstart.trans_le hs
  let gs : SmoothRiemannianMetric (𝓡 3) (postStage F.observation s).Carrier :=
    scaleMetric s⁻¹ (inv_pos.mpr hspos) (postMetric F.observation s)
  refine ⟨hαhalf, ?_⟩
  let U : TopologicalSpace.Opens Hold.Carrier :=
    ⟨riemannianBallOf Hold.metric Hold.basepoint (2 * (α s)⁻¹), Geometry.Metric.isOpen_riemannianBallOf Hold.metric Hold.basepoint (2 * (α s)⁻¹)⟩
  have hUs : (U : Set Hold.Carrier) ⊆ sourceSlice Ω s := hball s hs
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (mold s hs) (U : Set Hold.Carrier) := (hsm s hs).mono hUs
  have hinj : Set.InjOn (mold s hs) (U : Set Hold.Carrier) := by
    intro a ha b hb hab
    have := (hemb s hs).isEmbedding.injective (a₁ := ⟨a, hUs ha⟩) (a₂ := ⟨b, hUs hb⟩) hab
    exact congrArg Subtype.val this
  have hlow : ∀ p ∈ (U : Set Hold.Carrier), ∀ w : TangentSpace (𝓡 3) p,
      (1 - α s) * Hold.metric.inner p w w ≤
        (gs).inner (mold s hs p)
          (mfderiv (𝓡 3) (𝓡 3) (mold s hs) p w) (mfderiv (𝓡 3) (𝓡 3) (mold s hs) p w) := by
    intro p hp w
    have h0 := hck s hs 0 (Nat.zero_le _) p hp
    have := pullback_inner_ge_of_ckErr Hold (postMetric F.observation s) s⁻¹ (mold s hs) p h0 w
    exact this
  have hup : ∀ p ∈ (U : Set Hold.Carrier), ∀ w : TangentSpace (𝓡 3) p,
      (gs).inner (mold s hs p)
          (mfderiv (𝓡 3) (𝓡 3) (mold s hs) p w) (mfderiv (𝓡 3) (𝓡 3) (mold s hs) p w) ≤
        (1 + α s) * Hold.metric.inner p w w := by
    intro p hp w
    have h0 := hck s hs 0 (Nat.zero_le _) p hp
    have := pullback_inner_le_of_ckErr Hold (postMetric F.observation s) s⁻¹ (mold s hs) p h0 w
    exact this
  have hpos1 : 0 < 1 - α s := by linarith
  have hsq : 1 / 2 < Real.sqrt (1 - α s) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hsqpos : 0 < Real.sqrt (1 - α s) := by linarith
  have hpos2 : 0 ≤ 1 + α s := by linarith
  have hpos2pos : 0 < 1 + α s := by linarith
  obtain ⟨Φ, hΦs, hΦ⟩ := exists_partialDiffeomorph_of_lower Hold _ (mold s hs) U hf hinj
    (δ := α s) (by linarith) hlow
  have hcpt : ∀ (x : Hold.Carrier) (ρ : ℝ), IsCompact (riemannianClosedBallOf Hold.metric x ρ) :=
    fun x ρ => Hold.complete.closedEBall_isCompact x ρ
  have hRU : riemannianClosedBallOf Hold.metric Hold.basepoint R ⊆ (U : Set Hold.Carrier) := by
    intro x hx
    exact lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (by
      have : 0 < (α s)⁻¹ := inv_pos.mpr hα0
      linarith)).mpr hRlt)
  have hmemC : ∀ (x : Hold.Carrier) (ρ : ℝ), x ∈ riemannianBallOf Hold.metric Hold.basepoint ρ →
      x ∈ riemannianClosedBallOf Hold.metric Hold.basepoint ρ := by
    intro x ρ hx
    simp only [riemannianClosedBallOf, riemannianBallOf, Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  have hRLof : ∀ q ∈ riemannianBallOf Hold.metric Hold.basepoint (R - L), 0 < R - L := fun q hq =>
    ENNReal.ofReal_pos.mp (lt_of_le_of_lt (by simp) hq)
  have hsub : ∀ q ∈ riemannianBallOf Hold.metric Hold.basepoint (R - L),
      riemannianClosedBallOf Hold.metric q L ⊆ (U : Set Hold.Carrier) := fun q hq =>
    (riemannianClosedBallOf_subset_of_add_radius_le Hold.metric (r := R - L) (ρ := L)
      (hRLof q hq).le hL.le (by linarith) (hmemC q (R - L) hq)).trans hRU
  refine ⟨?_, ?_⟩
  · intro q hq A hA y hy
    have hAL : A < L * Real.sqrt (1 - α s) :=
    hA.trans (by simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left hsq hL)
    obtain ⟨q', hq', hq'y⟩ := DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeHyperbolicModel.mem_image_ball_of_lower_metric_bound Hold _ (mold s hs) U hf hinj (δ := α s)
      (by linarith) hlow hL hRU hAL ⟨q, hq, hy⟩
    refine ⟨q', hq', hq'y, ?_⟩
    have hA0 : 0 < A := by
      by_contra hA0
      rw [ENNReal.ofReal_of_nonpos (not_lt.mp hA0)] at hy
      exact absurd hy (by simp)
    rw [← hΦ] at hy
    have hmain := (DifferentialGeometry.Geometry.Metric.edist_le_of_metric_bounds Hold.metric
      (gs) Φ
      (q := q) (R := L) (L := Real.sqrt (1 - α s))
      (U := Real.sqrt (1 + α s)) (r := A)
      hL hsqpos (Real.sqrt_pos.mpr hpos2pos) hA0 hAL
      (hcpt q L) (by rw [hΦs]; exact hsub q hq)
      (fun x hx v => by
        have h1 := hlow x (hsub q hq hx) v
        rw [Real.sq_sqrt hpos1.le, hΦ]
        exact h1)
      (fun x hx v => by
        have h1 := hup x (hsub q hq hx) v
        rw [Real.sq_sqrt hpos2, hΦ]
        exact h1)).2 y hy
    have hsymm : Φ.symm y = q' := by
      rw [← hq'y, ← hΦ]
      exact Φ.left_inv' (hΦs ▸ hRU (hmemC q' R hq'))
    rw [hsymm, hΦ] at hmain
    exact hmain
  · intro q hq q' hd
    have hmain := (DifferentialGeometry.Geometry.Metric.edist_le_of_metric_bounds Hold.metric
      (gs) Φ
      (q := q) (R := L) (L := Real.sqrt (1 - α s))
      (U := Real.sqrt (1 + α s)) (r := L * Real.sqrt (1 - α s) / 2)
      hL hsqpos (Real.sqrt_pos.mpr hpos2pos) (by positivity)
      (by nlinarith [mul_pos hL hsqpos])
      (hcpt q L) (by rw [hΦs]; exact hsub q hq)
      (fun x hx v => by
        have h1 := hlow x (hsub q hq hx) v
        rw [Real.sq_sqrt hpos1.le, hΦ]
        exact h1)
      (fun x hx v => by
        have h1 := hup x (hsub q hq hx) v
        rw [Real.sq_sqrt hpos2, hΦ]
        exact h1)).1 q' hd
    rw [hΦ] at hmain
    exact hmain

end DifferentialGeometry.RicciFlow.LongTime
