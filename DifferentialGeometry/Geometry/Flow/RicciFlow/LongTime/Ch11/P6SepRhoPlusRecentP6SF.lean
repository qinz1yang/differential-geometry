import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SepRhoPlusFixV2P6SF
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SepWindowLateCXW

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_subseq_ge_P6SF {Tno : ℕ → ℝ} (h : Tendsto Tno atTop atTop) (Θ : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, Θ n ≤ Tno (φ n) :=
  Filter.extraction_forall_of_eventually (fun n => h.eventually_ge_atTop (Θ n))

theorem nominal_le_ceiling_of_recent_P6SF {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : CutoffParameters} (R : GeometricCutoffRecord H i p)
    (hanti : AntitoneOn p.neckRadius (Ici 0)) {η Tr T : ℝ} (hη : 0 ≤ η) (hT : 0 ≤ T)
    (hTr : Tr ≤ T) (hlate : T ≤ 2 * H.time i.succ)
    (hrec : ∀ t : ℝ, Tr ≤ t → H.time i.succ ∈ Icc (t / 2) t →
      ∀ h, R.nominalRadius h ≤ η * p.neckRadius t) :
    ∀ h, R.nominalRadius h ≤ η * p.neckRadius T := by
  intro h
  rcases le_or_gt (H.time i.succ) T with hle | hlt
  · exact hrec T hTr ⟨by linarith, hle⟩ h
  · have ht0 := H.time_nonneg i.succ
    refine (hrec _ (hTr.trans hlt.le) ⟨by linarith, le_rfl⟩ h).trans ?_
    exact mul_le_mul_of_nonneg_left
      (hanti (mem_Ici.mpr hT) (mem_Ici.mpr ht0) hlt.le) hη

theorem sepRhoPlus'_of_recentSupply_P6SF {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {p : CutoffParameters} (R : GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) (hanti : AntitoneOn p.neckRadius (Ici 0))
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    {η Tr T N : ℝ} (hη : 0 ≤ η) (hηN : 2 * η ^ 2 * N ≤ 1) (hT : 0 ≤ T) (hTr : Tr ≤ T)
    (hlate : T ≤ 2 * H.time i.succ)
    (hrec : ∀ t : ℝ, Tr ≤ t → H.time i.succ ∈ Icc (t / 2) t →
      ∀ h, R.nominalRadius h ≤ η * p.neckRadius t) :
    N * (p.neckRadius T ^ 2)⁻¹ ≤ (R.static b).neck.scale :=
  sepRhoPlus'_of_recent_P6SF R b hΛδ (p.neckRadius_pos T hT)
    (nominal_le_ceiling_of_recent_P6SF R hanti hη hT hTr hlate hrec) hηN

theorem hscaleK_of_recent_P6SF {K : ℕ → RetainedCoreHistory.{u}} {T₀ : ℕ → ℝ}
    {p : ℕ → CutoffParameters}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n))
    {Tn Tr η : ℕ → ℝ} (hTn0 : ∀ n, 0 ≤ Tn n) (hT₀ : ∀ n, Tn n ≤ 2 * T₀ n)
    (hanti : ∀ n, AntitoneOn (p n).neckRadius (Ici 0))
    (hΛδ : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      (p n).recenterConstant * (p n).delta ((K n).time i.succ) ≤ 1 / 2)
    (habs : ∀ n : ℕ, (n : ℝ) + 1 ≤ ((p n).neckRadius (Tn n) ^ 2)⁻¹)
    (hη : ∀ n, 0 ≤ η n) (hηN : ∀ n : ℕ, 2 * η n ^ 2 * ((n : ℝ) + 1) ≤ 1)
    (hTr : ∀ n, Tr n ≤ Tn n)
    (hrec : ∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) (t : ℝ),
      Tr n ≤ t → (K n).time i.succ ∈ Icc (t / 2) t →
      ∀ h, (recordsK n i hi).nominalRadius h ≤ η n * (p n).neckRadius t) :
    ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) ((p n).neckRadius (Tn n) ^ 2)⁻¹ ≤
      ((recordsK n i hi).static b).neck.scale := by
  intro n i hi b
  rw [max_eq_right (habs n)]
  exact sepRhoPlus'_of_recentSupply_P6SF (recordsK n i hi) b (hanti n) (hΛδ n i hi) (hη n)
    (hηN n) (hTn0 n) (hTr n) ((hT₀ n).trans (by linarith)) (hrec n i hi)

theorem sepRhoPlusK_branch_of_recent_P6SF {K : ℕ → RetainedCoreHistory.{u}}
    {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    {T₀ : ℕ → ℝ} {p : ℕ → CutoffParameters}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      GeometricCutoffRecord (K n).toHistory i (p n))
    {c Tno Tn R Tr η : ℕ → ℝ} {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) (hR : ∀ n, 0 < R n)
    (hc : ∀ n, 0 < c n) (hTn : ∀ n, Tn n = Tno n / c n) (h2 : ∀ n, 2 * c n < Tno n)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, Tn n - 1 ^ 2 / 2 ≤ t n - T / R n)
    (hanti : ∀ n, AntitoneOn (p n).neckRadius (Ici 0))
    (hΛδ : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      (p n).recenterConstant * (p n).delta ((K n).time i.succ) ≤ 1 / 2)
    (hρ0 : ∀ᶠ n in atTop, 8 * θ₀ * (p n).neckRadius 0 ^ 2 ≤ Tn n)
    (habs : ∀ n : ℕ, (n : ℝ) + 1 ≤ ((p n).neckRadius (Tn n) ^ 2)⁻¹)
    (hη : ∀ n, 0 ≤ η n) (hηN : ∀ n : ℕ, 2 * η n ^ 2 * ((n : ℝ) + 1) ≤ 1)
    (hTr : ∀ n, Tr n ≤ Tn n)
    (hrec : ∀ n (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) (s : ℝ),
      Tr n ≤ s → (K n).time i.succ ∈ Icc (s / 2) s →
      ∀ h, (recordsK n i hi).nominalRadius h ≤ η n * (p n).neckRadius s) :
    ∀ B : ℝ, 0 < B → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex),
        i.succ ≤ (j n).castSucc →
        (t n - B / R n ≤ (K n).time i.succ ∨
          t n - (K n).time i.succ ≤ θ₀ * (((recordsK n i hi).static b).neck.scale)⁻¹) →
        ((n : ℝ) + 1) * max ((n : ℝ) + 1) ((p n).neckRadius (Tn n) ^ 2)⁻¹ ≤
          ((recordsK n i hi).static b).neck.scale := by
  intro B hB
  filter_upwards [hwin B hB, hρ0] with n hw hρn
  intro i hi b hij hbr
  have hcn := hc n
  have hTn2 : 2 < Tn n := by
    rw [hTn n, lt_div_iff₀ hcn]
    linarith [h2 n]
  have hBR : 0 ≤ B / R n := div_nonneg hB.le (hR n).le
  have hlate : Tn n ≤ 2 * (K n).time i.succ := by
    rcases hbr with hwb | hyc
    · linarith
    · have hage := youngCap_age_lt_P6SF (recordsK n i hi) b (hanti n) (hΛδ n i hi) hθ₀ hyc
      nlinarith
  rw [max_eq_right (habs n)]
  exact sepRhoPlus'_of_recentSupply_P6SF (recordsK n i hi) b (hanti n) (hΛδ n i hi) (hη n)
    (hηN n) (by linarith) (hTr n) hlate (hrec n i hi)

theorem hpastJ6_of_recent_P6SF {H : RetainedCoreHistory.{u}} {p : CutoffParameters}
    {T₀ σ N c Tr η : ℝ}
    (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
      GeometricCutoffRecord H.toHistory i p)
    (hanti : AntitoneOn p.neckRadius (Ici 0)) (hσ0 : 0 ≤ σ) (hN : 0 < N) (hc : 0 < c)
    (hρc : p.neckRadius σ ^ 2 ≤ c / N) (hlate : σ ≤ 2 * T₀)
    (hη : 0 ≤ η) (hηN : 2 * η ^ 2 * N ≤ 1) (hTr : Tr ≤ σ)
    (hrec : ∀ i hi (t : ℝ), Tr ≤ t → H.time i.succ ∈ Icc (t / 2) t →
      ∀ h, (records i hi).nominalRadius h ≤ η * p.neckRadius t)
    (hΛδ : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
      p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2) :
    ∀ i hi b, N * max (N / c) (p.neckRadius σ ^ 2)⁻¹ ≤ ((records i hi).static b).neck.scale := by
  intro i hi b
  have hρ := p.neckRadius_pos σ hσ0
  have habs : N / c ≤ (p.neckRadius σ ^ 2)⁻¹ := by
    rw [div_le_iff₀ hc, inv_mul_eq_div, le_div_iff₀ (pow_pos hρ 2)]
    have := (le_div_iff₀ hN).mp hρc
    linarith
  rw [max_eq_right habs]
  have hl : σ ≤ 2 * H.time i.succ := hlate.trans (by linarith)
  exact sepRhoPlus'_of_recentSupply_P6SF (records i hi) b hanti (hΛδ i hi) hη hηN hσ0 hTr hl
    (hrec i hi)

theorem j6_on_tail_of_recent_P6SF {Ho : ℕ → RetainedCoreHistory.{u}} {q : CutoffParameters}
    {T₀ c σ L R Tno Tn : ℕ → ℝ}
    (recordsK : ∀ n (i : Fin (Ho n).eventCount),
      max (T₀ n) (c n * (σ n - L n / R n)) ≤ (Ho n).time i.succ →
        GeometricCutoffRecord (Ho n).toHistory i q)
    (hc : ∀ n, 0 < c n) (hTn : ∀ n, Tn n = Tno n / c n)
    (h2 : ∀ n, 2 * c n < Tno n) (hNT : ∀ n : ℕ, (n : ℝ) + 1 ≤ Tno n)
    (hR1 : ∀ n, 1 ≤ R n) (hL : ∀ n, Tn n - 1 ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) (hdelta : Tendsto q.delta atTop (𝓝 0))
    (hρc : ∀ n : ℕ, q.neckRadius (Tno n) ^ 2 ≤ c n / ((n : ℝ) + 1))
    (hrecent : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ s : ℝ, T ≤ s →
      ∀ n (i : Fin (Ho n).eventCount)
        (hi : max (T₀ n) (c n * (σ n - L n / R n)) ≤ (Ho n).time i.succ),
        (Ho n).time i.succ ∈ Icc (s / 2) s →
        ∀ h, (recordsK n i hi).nominalRadius h ≤ ε * q.neckRadius s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ (n : ℕ) i hi b,
      ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c (φ n))
        (max (((n : ℝ) + 1) / c (φ n)) (q.neckRadius (Tno (φ n)) ^ 2)⁻¹) ≤
      ((recordsK (φ n) i hi).static b).neck.scale := by
  have hTno : Tendsto Tno atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [hNT n]) tendsto_natCast_atTop_atTop
  obtain ⟨Tδ, _, hδlate⟩ := exists_late_recenter_CXW hdelta
  let η : ℕ → ℝ := fun n => 1 / (2 * ((n : ℝ) + 1))
  have hηpos : ∀ n, 0 < η n := fun n => by positivity
  have hηN : ∀ n : ℕ, 2 * η n ^ 2 * ((n : ℝ) + 1) ≤ 1 := fun n => by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : 0 < (n : ℝ) + 1 := by linarith
    have heq : 2 * η n ^ 2 * ((n : ℝ) + 1) = 1 / (2 * ((n : ℝ) + 1)) := by
      dsimp only [η]
      field_simp
    rw [heq]
    rw [div_le_one (by positivity)]
    linarith
  choose Tr _hTr0 hTrp using fun n => hrecent (η n) (hηpos n)
  obtain ⟨φ, hφ, hφT⟩ := exists_subseq_ge_P6SF hTno (fun n => max (Tr n) (2 * Tδ))
  refine ⟨φ, hφ, ?_⟩
  intro n i hi b
  rw [← max_assoc, max_self]
  have hk := hφT n
  have hTrk : Tr n ≤ Tno (φ n) := (le_max_left _ _).trans hk
  have hδk : Tδ ≤ Tno (φ n) / 2 := by linarith [(le_max_right _ _).trans hk]
  have hTno0 : 0 ≤ Tno (φ n) := by linarith [hc (φ n), h2 (φ n)]
  have hlate : Tno (φ n) ≤ 2 * max (T₀ (φ n)) (c (φ n) * (σ (φ n) - L (φ n) / R (φ n))) := by
    have := late_of_Ldomain_P6SF (hc (φ n)) (hTn (φ n)) (h2 (φ n)) (hR1 (φ n)) (hL (φ n))
      (le_max_right (T₀ (φ n)) (c (φ n) * (σ (φ n) - L (φ n) / R (φ n))))
    linarith
  have hnφ : (n : ℝ) + 1 ≤ ((φ n : ℕ) : ℝ) + 1 := by
    have : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ.id_le n
    linarith
  have hρc' : q.neckRadius (Tno (φ n)) ^ 2 ≤ c (φ n) / ((n : ℝ) + 1) :=
    (hρc (φ n)).trans (div_le_div_of_nonneg_left (hc (φ n)).le (Nat.cast_add_one_pos n) hnφ)
  refine hpastJ6_of_recent_P6SF (recordsK (φ n)) hanti hTno0 (Nat.cast_add_one_pos n)
    (hc (φ n)) hρc' hlate (hηpos n).le (hηN n) hTrk
    (fun i' hi' s hs hm h => hTrp n s hs (φ n) i' hi' hm h) ?_ i hi b
  intro i' hi'
  apply hδlate
  have := late_of_Ldomain_P6SF (hc (φ n)) (hTn (φ n)) (h2 (φ n)) (hR1 (φ n)) (hL (φ n))
    (le_max_right (T₀ (φ n)) (c (φ n) * (σ (φ n) - L (φ n) / R (φ n)))) |>.le
  linarith [(le_max_right _ _).trans hk, hi', hlate]

theorem recent_rescale_P6SF {K : RetainedCoreHistory.{u}} {c : ℝ} (hc : 0 < c)
    {q : CutoffParameters} {T₀ Tr η : ℝ}
    (recs : ∀ i : Fin K.eventCount, T₀ ≤ K.time i.succ →
      GeometricCutoffRecord K.toHistory i q)
    (hrec : ∀ i hi (t : ℝ), Tr ≤ t → K.time i.succ ∈ Icc (t / 2) t →
      ∀ h, (recs i hi).nominalRadius h ≤ η * q.neckRadius t)
    (i : Fin (K.rescale_P6N c hc).eventCount)
    (hi : max 1 (T₀ / c) ≤ (K.rescale_P6N c hc).time i.succ)
    (t : ℝ) (ht : Tr / c ≤ t) (hm : (K.rescale_P6N c hc).time i.succ ∈ Icc (t / 2) t) :
    ∀ h, (K.recordsKRescale_P6X3 hc recs i hi).nominalRadius h ≤
      η * (q.rescale_P6N c hc).neckRadius t := by
  intro h
  have hi0 : T₀ ≤ K.time i.succ := RetainedCoreHistory.le_time_of_rescale_P6X3 hc
    (t := K.time i.succ) hi
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have htm : (K.rescale_P6N c hc).time i.succ = K.time i.succ / c := rfl
  rw [htm] at hm
  obtain ⟨hm1, hm2⟩ := hm
  rw [div_le_iff₀ hc] at hm2
  rw [le_div_iff₀ hc] at hm1
  have hTr : Tr ≤ c * t := by
    rw [div_le_iff₀ hc] at ht
    linarith
  have hm1' : c * t / 2 ≤ K.time i.succ := by
    calc c * t / 2 = t / 2 * c := by ring
      _ ≤ _ := hm1
  have hm2' : K.time i.succ ≤ c * t := by
    calc K.time i.succ ≤ t * c := hm2
      _ = c * t := by ring
  have hb := hrec i hi0 (c * t) hTr ⟨hm1', hm2'⟩ h
  change (recs i hi0).nominalRadius h / Real.sqrt c ≤ η * (q.neckRadius (c * t) / Real.sqrt c)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb hs.le

end DifferentialGeometry.RicciFlow.Surgery.Topology
