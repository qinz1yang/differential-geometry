module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import DifferentialGeometry.Analysis.Calculus.TimeSmoothingTheta

@[expose] public section

section TimeSmoothingGlue

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Calculus

variable {M N : Type*}

def smoothingPiece (θ : ℝ → ℝ) (a : ℝ) (f : M → N)
    (E : ℝ × M → M) (q : ℝ × M) : N := f (E (θ (q.1 / a), q.2))

def dyadicSmoothing (T : ℝ) (θ : ℝ → ℝ) (f : ℕ → M → N)
    (E : ℕ → ℝ × M → M) (q : ℝ × M) : N :=
  let j := dyadicIndex T q.1
  smoothingPiece θ (dyadicTime T j) (f j) (E j) q

theorem dyadicSmoothing_eq {T : ℝ} (hT : 0 < T) (θ : ℝ → ℝ)
    (f : ℕ → M → N) (E : ℕ → ℝ × M → M) {j : ℕ} {q : ℝ × M}
    (ht : q.1 ∈ Ico (dyadicTime T j) (dyadicTime T (j + 1))) :
    dyadicSmoothing T θ f E q =
      smoothingPiece θ (dyadicTime T j) (f j) (E j) q := by
  simp only [dyadicSmoothing, dyadicIndex_eq hT ht]

theorem dyadicSmoothing_eqOn_seam {T : ℝ} (hT : 0 < T) (θ : ℝ → ℝ)
    (hθ0 : ∀ s, s ≤ 7 / 4 → θ s = 0)
    (hθ1 : ∀ s, 15 / 8 ≤ s → θ s = 1)
    (f : ℕ → M → N) (E : ℕ → ℝ × M → M) (U : Set M)
    (hE0 : ∀ j p, p ∈ U → E j (0, p) = p)
    (hjoin : ∀ j p, p ∈ U → f j (E j (1, p)) = f (j + 1) p) (j : ℕ) :
    EqOn (dyadicSmoothing T θ f E) (fun q : ℝ × M => f (j + 1) q.2)
      (Ioo ((15 / 8) * dyadicTime T j)
        ((7 / 4) * dyadicTime T (j + 1)) ×ˢ U) := by
  intro q hq
  have ha := dyadicTime_pos hT j
  have hb := dyadicTime_pos hT (j + 1)
  by_cases ht : q.1 < dyadicTime T (j + 1)
  · rw [dyadicSmoothing_eq hT θ f E ⟨by linarith [hq.1.1], ht⟩]
    unfold smoothingPiece
    rw [hθ1 _ ((le_div_iff₀ ha).mpr (by linarith [hq.1.1]))]
    exact hjoin j q.2 hq.2
  · have ht' : q.1 < dyadicTime T (j + 1 + 1) := by
      rw [dyadicTime_succ]
      linarith [hq.1.2]
    rw [dyadicSmoothing_eq hT θ f E ⟨le_of_not_gt ht, ht'⟩]
    unfold smoothingPiece
    rw [hθ0 _ ((div_le_iff₀ hb).mpr (by linarith [hq.1.2])), hE0 _ _ hq.2]

theorem dyadicSmoothing_eqOn_seam_of_adjacent {T : ℝ} (hT : 0 < T) (θ : ℝ → ℝ)
    (hθ0 : ∀ s, s ≤ 7 / 4 → θ s = 0)
    (hθ1 : ∀ s, 15 / 8 ≤ s → θ s = 1)
    (f : ℕ → M → N) (E : ℕ → ℝ × M → M) (U : Set M) (j : ℕ)
    (hE0 : ∀ p, p ∈ U → E (j + 1) (0, p) = p)
    (hjoin : ∀ p, p ∈ U → f j (E j (1, p)) = f (j + 1) p) :
    EqOn (dyadicSmoothing T θ f E) (fun q : ℝ × M => f (j + 1) q.2)
      (Ioo ((15 / 8) * dyadicTime T j)
        ((7 / 4) * dyadicTime T (j + 1)) ×ˢ U) := by
  intro q hq
  have ha := dyadicTime_pos hT j
  have hb := dyadicTime_pos hT (j + 1)
  by_cases ht : q.1 < dyadicTime T (j + 1)
  · rw [dyadicSmoothing_eq hT θ f E ⟨by linarith [hq.1.1], ht⟩]
    unfold smoothingPiece
    rw [hθ1 _ ((le_div_iff₀ ha).mpr (by linarith [hq.1.1]))]
    exact hjoin q.2 hq.2
  · have ht' : q.1 < dyadicTime T (j + 1 + 1) := by
      rw [dyadicTime_succ]
      linarith [hq.1.2]
    rw [dyadicSmoothing_eq hT θ f E ⟨le_of_not_gt ht, ht'⟩]
    unfold smoothingPiece
    rw [hθ0 _ ((div_le_iff₀ hb).mpr (by linarith [hq.1.2])), hE0 _ hq.2]

theorem smoothingPieces_eqOn_seam {T : ℝ} (hT : 0 < T) (θ : ℝ → ℝ)
    (hθ0 : ∀ s, s ≤ 7 / 4 → θ s = 0)
    (hθ1 : ∀ s, 15 / 8 ≤ s → θ s = 1)
    (f : ℕ → M → N) (E : ℕ → ℝ × M → M) (U : Set M)
    (hE0 : ∀ j p, p ∈ U → E j (0, p) = p)
    (hjoin : ∀ j p, p ∈ U → f j (E j (1, p)) = f (j + 1) p) (j : ℕ) :
    EqOn (smoothingPiece θ (dyadicTime T j) (f j) (E j))
      (smoothingPiece θ (dyadicTime T (j + 1)) (f (j + 1)) (E (j + 1)))
      (Ioo ((15 / 8) * dyadicTime T j)
        ((7 / 4) * dyadicTime T (j + 1)) ×ˢ U) := by
  intro q hq
  unfold smoothingPiece
  rw [hθ1 _ ((le_div_iff₀ (dyadicTime_pos hT j)).mpr (by linarith [hq.1.1])),
    hθ0 _ ((div_le_iff₀ (dyadicTime_pos hT (j + 1))).mpr (by linarith [hq.1.2])),
    hE0 _ _ hq.2, hjoin _ _ hq.2]

section Germ
variable [TopologicalSpace M]

theorem dyadicSmoothing_eventuallyEq_piece {T : ℝ} (hT : 0 < T) (θ : ℝ → ℝ)
    (hθ0 : ∀ s, s ≤ 7 / 4 → θ s = 0) (hθ1 : ∀ s, 15 / 8 ≤ s → θ s = 1)
    (f : ℕ → M → N) (E : ℕ → ℝ × M → M) {U : Set M} (hU : IsOpen U)
    (hE0 : ∀ j p, p ∈ U → E j (0, p) = p)
    (hjoin : ∀ j p, p ∈ U → f j (E j (1, p)) = f (j + 1) p)
    {q : ℝ × M} (hq : q ∈ Ioi T ×ˢ U) :
    dyadicSmoothing T θ f E =ᶠ[𝓝 q]
      smoothingPiece θ (dyadicTime T (dyadicIndex T q.1))
        (f (dyadicIndex T q.1)) (E (dyadicIndex T q.1)) := by
  let j := dyadicIndex T q.1
  change _ =ᶠ[𝓝 q] smoothingPiece θ (dyadicTime T j) (f j) (E j)
  have ht := dyadicIndex_mem hT hq.1.le
  change q.1 ∈ Ico (dyadicTime T j) (dyadicTime T (j + 1)) at ht
  by_cases hi : dyadicTime T j < q.1
  · filter_upwards [(isOpen_Ioo.prod hU).mem_nhds ⟨⟨hi, ht.2⟩, hq.2⟩] with z hz
    exact dyadicSmoothing_eq hT θ f E ⟨hz.1.1.le, hz.1.2⟩
  · have htime : q.1 = dyadicTime T j := le_antisymm (le_of_not_gt hi) ht.1
    have hj0 : j ≠ 0 := by
      intro hj0
      simp only [hj0, dyadicTime_zero] at htime
      exact (ne_of_gt hq.1) htime
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have htime' : q.1 = dyadicTime T (k + 1) := by simpa only [hk] using htime
    have hb : q ∈ Ioo ((15 / 8) * dyadicTime T k)
        ((7 / 4) * dyadicTime T (k + 1)) ×ˢ U := by
      refine ⟨?_, hq.2⟩
      rw [htime', dyadicTime_succ]
      constructor <;> nlinarith [dyadicTime_pos hT k]
    filter_upwards [(isOpen_Ioo.prod hU).mem_nhds hb] with z hz
    rw [dyadicSmoothing_eqOn_seam hT θ hθ0 hθ1 f E U hE0 hjoin k hz, hk]
    unfold smoothingPiece
    rw [hθ0 _ ((div_le_iff₀ (dyadicTime_pos hT (k + 1))).mpr
      (by linarith [hz.1.2])), hE0 _ _ hz.2]

theorem dyadicSmoothing_eventuallyEq_localPiece {T a b : ℝ} (hT : 0 < T)
    (ha : T ≤ a) (θ : ℝ → ℝ)
    (hθ0 : ∀ s, s ≤ 7 / 4 → θ s = 0) (hθ1 : ∀ s, 15 / 8 ≤ s → θ s = 1)
    (f : ℕ → M → N) (E : ℕ → ℝ × M → M) {U : Set M} (hU : IsOpen U)
    (hE0 : ∀ j, dyadicTime T j < b → a < dyadicTime T (j + 1) →
      ∀ p ∈ U, E j (0, p) = p)
    (hjoin : ∀ j, a < dyadicTime T (j + 1) → dyadicTime T (j + 1) < b →
      ∀ p ∈ U, f j (E j (1, p)) = f (j + 1) p)
    {q : ℝ × M} (hq : q ∈ Ioo a b ×ˢ U) :
    dyadicSmoothing T θ f E =ᶠ[𝓝 q]
      smoothingPiece θ (dyadicTime T (dyadicIndex T q.1))
        (f (dyadicIndex T q.1)) (E (dyadicIndex T q.1)) := by
  let j := dyadicIndex T q.1
  change _ =ᶠ[𝓝 q] smoothingPiece θ (dyadicTime T j) (f j) (E j)
  have ht := dyadicIndex_mem hT (ha.trans hq.1.1.le)
  change q.1 ∈ Ico (dyadicTime T j) (dyadicTime T (j + 1)) at ht
  by_cases hi : dyadicTime T j < q.1
  · filter_upwards [(isOpen_Ioo.prod hU).mem_nhds ⟨⟨hi, ht.2⟩, hq.2⟩] with z hz
    exact dyadicSmoothing_eq hT θ f E ⟨hz.1.1.le, hz.1.2⟩
  · have htime : q.1 = dyadicTime T j := le_antisymm (le_of_not_gt hi) ht.1
    have hj0 : j ≠ 0 := by
      intro hj0
      simp only [hj0, dyadicTime_zero] at htime
      exact (not_lt_of_ge ha) (htime ▸ hq.1.1)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have htime' : q.1 = dyadicTime T (k + 1) := by simpa only [hk] using htime
    have hleft : a < dyadicTime T (k + 1) := hq.1.1.trans_eq htime'
    have hright : dyadicTime T (k + 1) < b := htime'.symm.trans_lt hq.1.2
    have hnext : a < dyadicTime T (k + 1 + 1) :=
      hleft.trans ((dyadicTime_strictMono hT) (Nat.lt_succ_self _))
    have hz := hE0 (k + 1) hright hnext
    have hj := hjoin k hleft hright
    have hb : q ∈ Ioo ((15 / 8) * dyadicTime T k)
        ((7 / 4) * dyadicTime T (k + 1)) ×ˢ U := by
      refine ⟨?_, hq.2⟩
      rw [htime', dyadicTime_succ]
      constructor <;> nlinarith [dyadicTime_pos hT k]
    filter_upwards [(isOpen_Ioo.prod hU).mem_nhds hb] with z hzbox
    rw [dyadicSmoothing_eqOn_seam_of_adjacent hT θ hθ0 hθ1 f E U k hz hj hzbox, hk]
    unfold smoothingPiece
    rw [hθ0 _ ((div_le_iff₀ (dyadicTime_pos hT (k + 1))).mpr
      (by linarith [hzbox.1.2])), hz _ hzbox.2]

end Germ

section Smooth
variable {V W HM HN : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace HM] [TopologicalSpace HN]
  {I : ModelWithCorners ℝ V HM} {J : ModelWithCorners ℝ W HN}
  [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace N] [ChartedSpace HN N]

theorem contMDiffOn_smoothingPiece {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθrange : ∀ s, θ s ∈ Icc (0 : ℝ) 1) (a : ℝ)
    {f : M → N} {E : ℝ × M → M} {U A : Set M}
    (hf : ContMDiffOn I J ∞ f A) (hE : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ E)
    (himage : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, E (μ, p) ∈ A) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) J ∞ (smoothingPiece θ a f E) (univ ×ˢ U) := by
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => θ (q.1 / a)) :=
    (hθ.comp (contDiff_id.div_const a)).contMDiff.comp contMDiff_fst
  exact hf.comp (hE.comp (hp.prodMk contMDiff_snd)).contMDiffOn
    (fun q hq => himage _ (hθrange _) _ hq.2)

theorem contMDiffOn_dyadicSmoothing {T : ℝ} (hT : 0 < T)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθrange : ∀ s, θ s ∈ Icc (0 : ℝ) 1)
    (hθ0 : ∀ s, s ≤ 7 / 4 → θ s = 0) (hθ1 : ∀ s, 15 / 8 ≤ s → θ s = 1)
    (f : ℕ → M → N) (E : ℕ → ℝ × M → M) {U : Set M} (hU : IsOpen U)
    (A : ℕ → Set M) (hf : ∀ j, ContMDiffOn I J ∞ (f j) (A j))
    (hE : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (E j))
    (himage : ∀ j μ, μ ∈ Icc (0 : ℝ) 1 → ∀ p ∈ U, E j (μ, p) ∈ A j)
    (hE0 : ∀ j p, p ∈ U → E j (0, p) = p)
    (hjoin : ∀ j p, p ∈ U → f j (E j (1, p)) = f (j + 1) p) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) J ∞ (dyadicSmoothing T θ f E) (Ioi T ×ˢ U) := by
  have hpieces (j : ℕ) := contMDiffOn_smoothingPiece hθ hθrange
    (dyadicTime T j) (hf j) (hE j) (himage j)
  have hUV (j : ℕ) : U ⊆ A j := by
    intro p hp
    simpa only [hE0 j p hp] using himage j 0 ⟨le_rfl, zero_le_one⟩ p hp
  intro q hq
  let j := dyadicIndex T q.1
  have ht := dyadicIndex_mem hT hq.1.le
  change q.1 ∈ Ico (dyadicTime T j) (dyadicTime T (j + 1)) at ht
  by_cases hinside : dyadicTime T j < q.1
  · have heq : dyadicSmoothing T θ f E =ᶠ[𝓝 q]
        smoothingPiece θ (dyadicTime T j) (f j) (E j) := by
      filter_upwards [(isOpen_Ioo.prod hU).mem_nhds ⟨⟨hinside, ht.2⟩, hq.2⟩] with z hz
      exact dyadicSmoothing_eq hT θ f E ⟨hz.1.1.le, hz.1.2⟩
    exact ((hpieces j).contMDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hq.2⟩)
      |>.congr_of_eventuallyEq heq).contMDiffWithinAt
  · have htime : q.1 = dyadicTime T j := le_antisymm (le_of_not_gt hinside) ht.1
    have hj0 : j ≠ 0 := by
      intro hj0
      simp only [hj0, dyadicTime_zero] at htime
      exact (ne_of_gt hq.1) htime
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have htime' : q.1 = dyadicTime T (k + 1) := by simpa only [hk] using htime
    have hbox : q ∈ Ioo ((15 / 8) * dyadicTime T k)
        ((7 / 4) * dyadicTime T (k + 1)) ×ˢ U := by
      refine ⟨?_, hq.2⟩
      rw [htime', dyadicTime_succ]
      constructor <;> nlinarith [dyadicTime_pos hT k]
    have heq : dyadicSmoothing T θ f E =ᶠ[𝓝 q]
        (fun z : ℝ × M => f (k + 1) z.2) := by
      filter_upwards [(isOpen_Ioo.prod hU).mem_nhds hbox] with z hz
      exact dyadicSmoothing_eqOn_seam hT θ hθ0 hθ1 f E U hE0 hjoin k hz
    have hs : ContMDiffAt (𝓘(ℝ, ℝ).prod I) J ∞ (fun z : ℝ × M => f (k + 1) z.2) q :=
      ((hf (k + 1)).mono (hUV (k + 1))).contMDiffAt (hU.mem_nhds hq.2)
        |>.comp q contMDiffAt_snd
    exact (hs.congr_of_eventuallyEq heq).contMDiffWithinAt

theorem contMDiffOn_windowSmoothing {T a b : ℝ} (hT : 0 < T) (ha : T ≤ a)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθrange : ∀ s, θ s ∈ Icc (0 : ℝ) 1)
    (hθ0 : ∀ s, s ≤ 7 / 4 → θ s = 0) (hθ1 : ∀ s, 15 / 8 ≤ s → θ s = 1)
    (f : ℕ → M → N) (E : ℕ → ℝ × M → M) {U : Set M} (hU : IsOpen U)
    (A : ℕ → Set M)
    (hf : ∀ j, dyadicTime T j < b → a < dyadicTime T (j + 1) →
      ContMDiffOn I J ∞ (f j) (A j))
    (hE : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (E j))
    (himage : ∀ j, dyadicTime T j < b → a < dyadicTime T (j + 1) →
      ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, E j (μ, p) ∈ A j)
    (hE0 : ∀ j, dyadicTime T j < b → a < dyadicTime T (j + 1) →
      ∀ p ∈ U, E j (0, p) = p)
    (hjoin : ∀ j, a < dyadicTime T (j + 1) → dyadicTime T (j + 1) < b →
      ∀ p ∈ U, f j (E j (1, p)) = f (j + 1) p) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) J ∞ (dyadicSmoothing T θ f E) (Ioo a b ×ˢ U) := by
  intro q hq
  let j := dyadicIndex T q.1
  have ht := dyadicIndex_mem hT (ha.trans hq.1.1.le)
  have hjb : dyadicTime T j < b := ht.1.trans_lt hq.1.2
  have haj : a < dyadicTime T (j + 1) := hq.1.1.trans ht.2
  have hpiece := contMDiffOn_smoothingPiece hθ hθrange (dyadicTime T j)
    (hf j hjb haj) (hE j) (himage j hjb haj)
  have heq := dyadicSmoothing_eventuallyEq_localPiece hT ha θ hθ0 hθ1 f E hU hE0 hjoin hq
  exact ((hpiece.contMDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hq.2⟩)).congr_of_eventuallyEq heq).contMDiffWithinAt

end Smooth

theorem smoothingPieces_timeJets {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : ℝ} (hT : 0 < T) (θ : ℝ → ℝ)
    (hθ0 : ∀ s, s ≤ 7 / 4 → θ s = 0) (hθ1 : ∀ s, 15 / 8 ≤ s → θ s = 1)
    (f : ℕ → M → N) (E : ℕ → ℝ × M → M) (U : Set M)
    (hE0 : ∀ j p, p ∈ U → E j (0, p) = p)
    (hjoin : ∀ j p, p ∈ U → f j (E j (1, p)) = f (j + 1) p)
    (j : ℕ) (p : M) (hp : p ∈ U) (χ : N → W) (n : ℕ) :
    iteratedDeriv n (fun t => χ (smoothingPiece θ (dyadicTime T j)
      (f j) (E j) (t, p))) (dyadicTime T (j + 1)) =
    iteratedDeriv n (fun t => χ (smoothingPiece θ (dyadicTime T (j + 1))
      (f (j + 1)) (E (j + 1)) (t, p))) (dyadicTime T (j + 1)) := by
  apply Filter.EventuallyEq.iteratedDeriv_eq
  have hleft : (15 / 8) * dyadicTime T j < dyadicTime T (j + 1) := by
    rw [dyadicTime_succ]
    nlinarith [dyadicTime_pos hT j]
  have hright : dyadicTime T (j + 1) < (7 / 4) * dyadicTime T (j + 1) := by
    nlinarith [dyadicTime_pos hT (j + 1)]
  filter_upwards [Ioo_mem_nhds hleft hright] with t ht
  exact congrArg χ (smoothingPieces_eqOn_seam hT θ hθ0 hθ1 f E U hE0 hjoin j ⟨ht, hp⟩)

end DifferentialGeometry.Analysis.Calculus
end

end TimeSmoothingGlue


open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Calculus

variable {M N : Type*}

theorem dyadicSmoothing_tail {T : ℝ} (hT : 0 < T) (θ : ℝ → ℝ)
    (f : ℕ → M → N) (E : ℕ → ℝ × M → M) (N₀ : ℕ) {q : ℝ × M}
    (hq : dyadicTime T N₀ ≤ q.1) :
    dyadicSmoothing T θ f E q =
      dyadicSmoothing (dyadicTime T N₀) θ
        (fun j => f (N₀ + j)) (fun j => E (N₀ + j)) q := by
  let j := dyadicIndex (dyadicTime T N₀) q.1
  have hj := dyadicIndex_mem (dyadicTime_pos hT N₀) hq
  change q.1 ∈ Ico (dyadicTime (dyadicTime T N₀) j)
    (dyadicTime (dyadicTime T N₀) (j + 1)) at hj
  have hj' : q.1 ∈ Ico (dyadicTime T (N₀ + j)) (dyadicTime T (N₀ + j + 1)) := by
    simpa only [dyadicTime_add, Nat.add_assoc] using hj
  rw [dyadicSmoothing_eq hT θ f E hj',
    dyadicSmoothing_eq (dyadicTime_pos hT N₀) θ _ _ hj, dyadicTime_add]

section Domain
variable [TopologicalSpace M]

def exhaustionSpaceTime (U : ℕ → TopologicalSpace.Opens M) (τ : ℕ → ℝ) :
    TopologicalSpace.Opens (ℝ × M) :=
  ⟨⋃ n, Ioi (τ n) ×ˢ (U n : Set M), isOpen_iUnion fun n => isOpen_Ioi.prod (U n).isOpen⟩

def sourceSlice (Ω : TopologicalSpace.Opens (ℝ × M)) (t : ℝ) :
    TopologicalSpace.Opens M :=
  ⟨{p | (t, p) ∈ Ω}, Ω.isOpen.preimage (continuous_const.prodMk continuous_id)⟩

theorem exhaustionSpaceTime_contains (U : ℕ → TopologicalSpace.Opens M)
    (τ : ℕ → ℝ) (n : ℕ) {t : ℝ} {p : M} (ht : τ n < t) (hp : p ∈ U n) :
    p ∈ sourceSlice (exhaustionSpaceTime U τ) t :=
  mem_iUnion.mpr ⟨n, ht, hp⟩

theorem exists_sourceBox (Ω : TopologicalSpace.Opens (ℝ × M))
    {t₀ τ : ℝ} {p₀ : M} (ht₀ : 0 < t₀) (hτ : t₀ < τ) (hq : (t₀, p₀) ∈ Ω) :
    ∃ (a b : ℝ) (U : TopologicalSpace.Opens M),
      0 ≤ a ∧ a < t₀ ∧ t₀ < b ∧ b ≤ τ ∧ p₀ ∈ U ∧
      ∀ t ∈ Ioo a b, (U : Set M) ⊆ sourceSlice Ω t := by
  obtain ⟨S, V, hS, htS, hV, hpV, hsub⟩ := mem_nhds_prod_iff'.mp (Ω.isOpen.mem_nhds hq)
  obtain ⟨a, b, ht, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hS.mem_nhds htS)
  refine ⟨max a 0, min b τ, ⟨V, hV⟩, le_max_right _ _,
    max_lt ht.1 ht₀, lt_min ht.2 hτ, min_le_right _ _, hpV, ?_⟩
  intro t ht' p hp
  exact hsub ⟨hab ⟨(le_max_left _ _).trans_lt ht'.1,
    ht'.2.trans_le (min_le_left _ _)⟩, hp⟩

end Domain

section Smooth
variable {V W HM HN : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace HM] [TopologicalSpace HN]
  {I : ModelWithCorners ℝ V HM} {J : ModelWithCorners ℝ W HN}
  [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace N] [ChartedSpace HN N]

theorem contMDiffOn_exhaustionSmoothing {T : ℝ} (hT : 0 < T)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθrange : ∀ s, θ s ∈ Icc (0 : ℝ) 1)
    (hθ0 : ∀ s, s ≤ 7 / 4 → θ s = 0) (hθ1 : ∀ s, 15 / 8 ≤ s → θ s = 1)
    (f : ℕ → M → N) (E : ℕ → ℝ × M → M)
    (U : ℕ → TopologicalSpace.Opens M) (N₀ : ℕ → ℕ) (A : ℕ → ℕ → Set M)
    (hf : ∀ n j, ContMDiffOn I J ∞ (f (N₀ n + j)) (A n j))
    (hE : ∀ n j, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (E (N₀ n + j)))
    (himage : ∀ n j μ, μ ∈ Icc (0 : ℝ) 1 → ∀ p ∈ U n, E (N₀ n + j) (μ, p) ∈ A n j)
    (hE0 : ∀ n j p, p ∈ U n → E (N₀ n + j) (0, p) = p)
    (hjoin : ∀ n j p, p ∈ U n →
      f (N₀ n + j) (E (N₀ n + j) (1, p)) = f (N₀ n + (j + 1)) p) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) J ∞ (dyadicSmoothing T θ f E)
      (exhaustionSpaceTime U (fun n => dyadicTime T (N₀ n))) := by
  apply ContMDiffOn.iUnion_of_isOpen
  · intro n
    have hs := contMDiffOn_dyadicSmoothing (dyadicTime_pos hT (N₀ n))
      hθ hθrange hθ0 hθ1 (fun j => f (N₀ n + j)) (fun j => E (N₀ n + j))
      (U n).isOpen (A n) (hf n) (hE n) (himage n) (hE0 n) (hjoin n)
    exact hs.congr (fun q hq => dyadicSmoothing_tail hT θ f E (N₀ n) hq.1.le)
  · intro n
    exact isOpen_Ioi.prod (U n).isOpen

end Smooth
end DifferentialGeometry.Analysis.Calculus
