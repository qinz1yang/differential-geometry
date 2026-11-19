module

public import DifferentialGeometry.Analysis.Estimates.ElementaryBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RecentCutoffDriverResidualSupply

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem early_recent_dir {q : CutoffParameters} (hanti : AntitoneOn q.neckRadius (Ici 0))
    {t T : ℝ} (ht : 0 ≤ t) (htT : 2 * t ≤ T) :
    (q.neckRadius (2 * t) ^ 2)⁻¹ ≤ (q.neckRadius T ^ 2)⁻¹ := by
  have h2t : (0 : ℝ) ≤ 2 * t := by linarith
  have hT : (0 : ℝ) ≤ T := h2t.trans htT
  exact DifferentialGeometry.Analysis.Calculus.antitoneOn_inv_sq hanti
    (fun x hx => q.neckRadius_pos x hx) (Set.mem_Ici.mpr h2t) (Set.mem_Ici.mpr hT) htT

theorem threshold_le_slabTime_sub_oneHundredthSq {T₀ c a Tn σ L R T₀K : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (hR : ∀ n, 0 < R n) (hlate : ∀ n, T₀ n ≤ c n * a n) (hclock : ∀ n, a n = Tn n - 1 ^ 2)
    (h1 : ∀ n, 1 ≤ a n) (hroom : ∀ n, Tn n - 1 ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (hT : ∀ n, T₀K n ≤ max 1 (T₀ n / c n)) :
    ∀ n, T₀K n ≤ σ n - (1 / 100 : ℝ) ^ 2 := fun n => by
  have hLR : 0 ≤ L n ^ 2 / R n := div_nonneg (sq_nonneg _) (hR n).le
  have hTa : T₀ n / c n ≤ a n := (div_le_iff₀ (hc n)).2 (by rw [mul_comm]; exact hlate n)
  have hm : max 1 (T₀ n / c n) ≤ a n := max_le (h1 n) hTa
  have := hclock n
  have := hroom n
  have := hT n
  nlinarith

theorem seedStartTime_le_slabTime_sub_oneHundredthSq {c a Tn σ L R : ℕ → ℝ} (hc : ∀ n, 0 < c n) (hR : ∀ n, 0 < R n)
    (hclock : ∀ n, a n = Tn n - 1 ^ 2) (h1 : ∀ n, 1 ≤ a n)
    (hroom : ∀ n, Tn n - 1 ^ 2 / 2 ≤ σ n - L n ^ 2 / R n) :
    ∀ n, max 1 (c n * a n / c n) ≤ σ n - (1 / 100 : ℝ) ^ 2 :=
  threshold_le_slabTime_sub_oneHundredthSq (T₀ := fun n => c n * a n) (T₀K := fun n => max 1 (c n * a n / c n))
    hc hR (fun _ => le_rfl) hclock h1 hroom (fun _ => le_rfl)

theorem t0K_tail_aSeed {c a σ R : ℕ → ℝ} (hc : ∀ n, 0 < c n) (h1 : ∀ n, 1 ≤ a n)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, a n ≤ σ n - T / R n) :
    ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, max 1 (c n * a n / c n) ≤ σ n - T / R n := by
  intro T hT
  filter_upwards [hwin T hT] with n hn
  rw [DifferentialGeometry.Analysis.Estimates.max_one_mul_div_cancel (hc n) (h1 n)]
  exact hn

theorem birthN_aSeed {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hrcs : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply records)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) (hδq : Tendsto q.delta atTop (𝓝 0))
    (ind : ℕ → ℕ) (Nf : ℕ → ℝ) {T₀ c aS Tn Tno : ℕ → ℝ}
    (hTr : ∀ n, recentThrN hrcs Nf n ≤ T₀ n)
    (hT₀Λ : ∀ n, lateLambdaThr q hδq ≤ T₀ n) (hT0k : ∀ n, T₀ n ≤ c n * aS n)
    (hc : ∀ n, 0 < c n) (hTno : ∀ n, Tno n = c n * Tn n) (hTno0 : ∀ n, 0 ≤ Tno n)
    (h2c : ∀ n, 2 * c n < Tno n) (haS : ∀ n, aS n = Tn n - 1 ^ 2)
    (n : ℕ) (i : Fin (F.tower.history (ind n)).eventCount)
    (hi : c n * aS n ≤ (F.tower.history (ind n)).time i.succ)
    (b : ((F.tower.history (ind n)).toHistory.event i).RetainedBoundaryIndex) :
    max ((n : ℝ) + 1) (Nf n) * (q.neckRadius (Tno n) ^ 2)⁻¹ ≤
      ((records (ind n) i).static b).neck.scale := by
  have hM1 : 1 ≤ max ((n : ℝ) + 1) (Nf n) :=
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n]) (le_max_left _ _)
  have hcut : Tno n - c n = c n * aS n := by
    rw [haS n, hTno n]; ring
  have hlate : Tno n ≤ 2 * (F.tower.history (ind n)).time i.succ := by
    have := h2c n
    linarith
  have hseed : T₀ n ≤ Tno n := by
    have := hc n
    linarith [hT0k n]
  set η : ℝ := 1 / (2 * max ((n : ℝ) + 1) (Nf n)) with hηdef
  have hηpos : 0 < η := by positivity
  have hηN : 2 * η ^ 2 * max ((n : ℝ) + 1) (Nf n) ≤ 1 := by
    have heq : 2 * η ^ 2 * max ((n : ℝ) + 1) (Nf n) = 1 / (2 * max ((n : ℝ) + 1) (Nf n)) := by
      rw [hηdef]; field_simp
    rw [heq, div_le_one (by positivity)]
    linarith
  obtain ⟨-, hrec⟩ := Classical.choose_spec (hrcs η (by positivity))
  exact sepRhoPlus'_of_recentSupply (records (ind n) i) b hanti
    (lateLambda_of_thr q hδq (((hT₀Λ n).trans (hT0k n)).trans hi))
    hηpos.le hηN (hTno0 n) ((hTr n).trans hseed) hlate
    (fun t ht hm h => hrec t ht (ind n) i hm h)

theorem exists_cutoff_records_of_seed_threshold {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hrcs : DifferentialGeometry.RicciFlow.LongTime.RecentCutoffSupply records)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) (hδq : Tendsto q.delta atTop (𝓝 0))
    (hfine : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : CutoffParameters,
      D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
      ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
          T₀ ≤ (F.tower.history n).time i.succ →
          GeometricCutoffRecord (F.tower.history n).toHistory i p,
        (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
        ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (Nf ζ Rn δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ) (hζ : ∀ n, 0 < ζ n) (hδ₀ : ∀ n, 0 < δ₀ n) :
    ∃ Θ : ℕ → ℝ, ∀ T₀ : ℕ → ℝ, (∀ n, Θ n ≤ T₀ n) →
      ∀ (ind : ℕ → ℕ) (c σ L R Tn Tno aS : ℕ → ℝ) (hc : ∀ n, 0 < c n),
      (∀ n, Tno n = c n * Tn n) → (∀ n, 0 ≤ Tno n) → (∀ n, 2 * c n < Tno n) →
      (∀ n, aS n = Tn n - 1 ^ 2) → (∀ n, 1 ≤ aS n) → (∀ n, T₀ n ≤ c n * aS n) →
      (∀ n, Tn n - 1 ^ 2 / 2 ≤ σ n - L n ^ 2 / R n) → (∀ n : ℕ, (n : ℝ) + 1 ≤ R n) →
      (∀ n, R n ≤ c n * (q.neckRadius (Tno n) ^ 2)⁻¹) →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, aS n ≤ σ n - T / R n) →
      ∃ (p : ℕ → CutoffParameters)
        (recKHo : ∀ n (i : Fin (F.tower.history (ind n)).eventCount),
          c n * aS n ≤ (F.tower.history (ind n)).time i.succ →
          GeometricCutoffRecord (F.tower.history (ind n)).toHistory i (p n)),
        (∀ n, (p n).modelAccuracy ≤ ζ n) ∧ (∀ n, Rn n ≤ (p n).modelRadius) ∧
        (∀ n, m₀ n ≤ (p n).modelOrder) ∧
        (∀ n i hi b, ((recKHo n i hi).static b).hasCanonicalWindow) ∧
        (∀ n (i : Fin ((F.tower.history (ind n)).rescale (c n) (hc n)).eventCount),
          max 1 (c n * aS n / c n) ≤
            ((F.tower.history (ind n)).rescale (c n) (hc n)).time i.succ →
          (q.rescale (c n) (hc n)).delta
            (((F.tower.history (ind n)).rescale (c n) (hc n)).time i.succ) ≤ δ₀ n) ∧
        (∀ n (i : Fin ((F.tower.history (ind n)).rescale (c n) (hc n)).eventCount)
          (hi : max 1 (c n * aS n / c n) ≤
            ((F.tower.history (ind n)).rescale (c n) (hc n)).time i.succ) b,
          max ((n : ℝ) + 1) (Nf n) * max ((n : ℝ) + 1)
              ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ ≤
            ((((F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n) i hi).static b
              ).neck.scale)) ∧
        (∀ n (i : Fin ((F.tower.history (ind n)).rescale (c n) (hc n)).eventCount)
          (hi : max 1 (c n * aS n / c n) ≤
            ((F.tower.history (ind n)).rescale (c n) (hc n)).time i.succ) b,
          1 ≤ a₀ / c n *
            ((((F.tower.history (ind n)).recordsKRescale (hc n) (recKHo n) i hi).static b
              ).neck.scale)) ∧
        (∀ n x, InFixedHamiltonIveyRegion
            (((F.tower.history (ind n)).rescale (c n) (hc n)).initialMetric 0) (a₀ / c n) x ∧
          -3 / (a₀ / c n) ≤ metricScalarAt
            (((F.tower.history (ind n)).rescale (c n) (hc n)).initialMetric 0) x) ∧
        (∀ n, max 1 (c n * aS n / c n) ≤ σ n - (1 / 100 : ℝ) ^ 2) ∧
        (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, max 1 (c n * aS n / c n) ≤ σ n - T / R n) := by
  classical
  obtain ⟨Ts, hTs⟩ := lateScale_of_delta records hanti hδq
    (S := max 1 (1 / a₀)) (le_max_left _ _)
  choose Tf hTf using fun n => hfine (Rn n) (ζ n) (m₀ n) (hζ n)
  have hd : ∀ n, ∃ T : ℝ, ∀ s ≥ T, q.delta s ≤ δ₀ n := fun n =>
    Filter.eventually_atTop.mp (hδq.eventually (ge_mem_nhds (hδ₀ n)))
  choose Td hTd using hd
  refine ⟨fun n => max (Tf n) (max (recentThrN hrcs Nf n) (max (Td n)
    (max (lateLambdaThr q hδq) Ts))), ?_⟩
  intro T₀ hT ind c σ L R Tn Tno aS hc hTno hTno0 h2c haS h1 hT0k hroom hRr hRρ hwin
  choose p hpD hpacc hpord rec' hcan hsc using fun n => hTf n (ind n)
  have hRpos : ∀ n, 0 < R n := fun n =>
    lt_of_lt_of_le (Nat.cast_add_one_pos n) (hRr n)
  have hK : ∀ n s, c n * aS n ≤ s → T₀ n ≤ s := fun n s h => (hT0k n).trans h
  have hle1 : ∀ n s, T₀ n ≤ s → Tf n ≤ s := fun n s h =>
    ((le_max_left _ _).trans (hT n)).trans h
  have hle3 : ∀ n s, T₀ n ≤ s → Td n ≤ s := fun n s h =>
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (hT n)).trans h
  have hle5 : ∀ n s, T₀ n ≤ s → Ts ≤ s := fun n s h =>
    (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (hT n)).trans h
  have hrec : ∀ n (i : Fin (F.tower.history (ind n)).eventCount),
      c n * aS n ≤ (F.tower.history (ind n)).time i.succ →
      Tf n ≤ (F.tower.history (ind n)).time i.succ := fun n i hi => hle1 n _ (hK n _ hi)
  have hTrN : ∀ n, recentThrN hrcs Nf n ≤ T₀ n := fun n =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hT n)
  have hΛN : ∀ n, lateLambdaThr q hδq ≤ T₀ n := fun n =>
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (hT n)
  have hρK : ∀ n, ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹ =
      c n * (q.neckRadius (Tno n) ^ 2)⁻¹ := by
    intro n
    change ((q.neckRadius (c n * Tn n) / Real.sqrt (c n)) ^ 2)⁻¹ = _
    rw [← hTno n, div_pow, Real.sq_sqrt (hc n).le, inv_div, div_eq_mul_inv]
  have hcoarse : ∀ n (i : Fin (F.tower.history (ind n)).eventCount)
      (hi : c n * aS n ≤ (F.tower.history (ind n)).time i.succ) b,
      max ((n : ℝ) + 1) (Nf n) * (q.neckRadius (Tno n) ^ 2)⁻¹ ≤
        ((rec' n i (hrec n i hi)).static b).neck.scale := by
    intro n i hi b
    rw [hsc n i (hrec n i hi) b]
    exact birthN_aSeed records hrcs hanti hδq ind Nf hTrN hΛN hT0k hc hTno hTno0 h2c haS
      n i hi b
  refine ⟨p, fun n i hi => rec' n i (hrec n i hi), hpacc, hpD, hpord,
    fun n i hi b => hcan n i (hrec n i hi) b, ?_, ?_, ?_, ?_,
    seedStartTime_le_slabTime_sub_oneHundredthSq hc hRpos haS h1 hroom, t0K_tail_aSeed hc h1 hwin⟩
  · intro n i hi
    exact (F.tower.history (ind n)).hδF_rescale (hc n) (pF := q)
      (T₀ := c n * aS n) (δ := δ₀ n)
      (fun i' hi' => hTd n _ (hle3 n _ (hK n _ hi'))) i hi
  · intro n i hi b
    have habs : ((n : ℝ) + 1) / c n ≤ (q.neckRadius (Tno n) ^ 2)⁻¹ := by
      rw [div_le_iff₀ (hc n), mul_comm]
      exact (hRr n).trans (hRρ n)
    have key := (F.tower.history (ind n)).hscaleK_rescale (hc n)
      (fun i' hi' => rec' n i' (hrec n i' hi')) (T₀ := c n * aS n)
      (A := max ((n : ℝ) + 1) (Nf n)) (B := (n : ℝ) + 1) (Q := (q.neckRadius (Tno n) ^ 2)⁻¹)
      (fun i' hi' b' => by
        rw [max_eq_right habs]
        exact hcoarse n i' hi' b') i hi b
    rw [hρK n]
    exact key
  · intro n i hi b
    refine (F.tower.history (ind n)).hbirthA_rescale (hc n)
      (fun i' hi' => rec' n i' (hrec n i' hi')) (T₀ := c n * aS n)
      (a₀ := a₀) (fun i' hi' b' => ?_) i hi b
    have hS := hTs (ind n) i' (hle5 n _ (hK n _ hi')) b'
    change 1 ≤ a₀ * ((rec' n i' (hrec n i' hi')).static b').neck.scale
    rw [hsc n i' (hrec n i' hi') b']
    have h1' : 1 / a₀ ≤ ((records (ind n) i').static b').neck.scale :=
      (le_max_right _ _).trans hS
    rw [div_le_iff₀ ha₀] at h1'
    linarith
  · intro n x
    exact (F.tower.history (ind n)).inFixedHamiltonIveyRegion_rescale (hc n) (fun x' => hHI (ind n) x') x

theorem seedStartTime_le_slabTime_sub_oneHundredthSq_eventually {c a Tn σ L R : ℕ → ℝ} (hc : ∀ n, 0 < c n) (hR : ∀ n, 0 < R n)
    (hclock : ∀ n, a n = Tn n - 1 ^ 2) (h1 : ∀ n, 1 ≤ a n)
    (hroom : ∀ n, Tn n - 1 ^ 2 / 2 ≤ σ n - L n ^ 2 / R n) :
    ∀ᶠ n in atTop, max 1 (c n * a n / c n) ≤ σ n - (1 / 100 : ℝ) ^ 2 :=
  Filter.Eventually.of_forall (seedStartTime_le_slabTime_sub_oneHundredthSq hc hR hclock h1 hroom)

end DifferentialGeometry.RicciFlow.Surgery.Topology
