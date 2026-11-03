module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public section

open Set

namespace DifferentialGeometry.Analysis.Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem convexHull_insert_inter_hyperplane {s : Set E} {a : E} {ℓ : E →ₗ[ℝ] ℝ} {r : ℝ}
    (hs : ∀ x ∈ s, ℓ x = r) (ha : ℓ a ≠ r) :
    convexHull ℝ (insert a s) ∩ {x | ℓ x = r} = convexHull ℝ s := by
  by_cases hne : s.Nonempty
  · apply Subset.antisymm
    · intro x hx
      rw [mem_inter_iff] at hx
      rw [convexHull_insert hne, mem_convexJoin] at hx
      obtain ⟨b, hb, y, hy, hxy⟩ := hx.1
      rw [mem_singleton_iff] at hb
      subst b
      obtain ⟨u, v, hu, hv, huv, hxeq⟩ := hxy
      have hyr : ℓ y = r :=
        convexHull_min (fun z hz => hs z hz) (convex_hyperplane ℓ.isLinear r) hy
      have hxr : ℓ (u • a + v • y) = r := by
        simpa only [mem_ofPred_eq, hxeq] using hx.2
      simp only [map_add, map_smul, smul_eq_mul, hyr] at hxr
      have hu' : u = 1 - v := by linarith
      have hfac : (1 - v) * (ℓ a - r) = 0 := by
        rw [hu'] at hxr
        nlinarith
      have hv1 : v = 1 := by
        rcases mul_eq_zero.mp hfac with h | h
        · linarith
        · exact absurd (sub_eq_zero.mp h) ha
      have hu0 : u = 0 := by linarith
      rw [hu0, hv1, zero_smul, one_smul, zero_add] at hxeq
      rwa [← hxeq]
    · exact subset_inter (convexHull_mono (show s ⊆ insert a s from by intro x hx; exact Or.inr hx))
        (convexHull_min (fun x hx => hs x hx) (convex_hyperplane ℓ.isLinear r))
  · rw [not_nonempty_iff_eq_empty] at hne
    subst s
    simp [ha]

private theorem exists_combo_of_mem_convexHull_insert_finset [DecidableEq E] {p : E}
    {σ : Finset E} (hpσ : p ∉ σ) {x : E}
    (hx : x ∈ convexHull ℝ ((insert p σ : Finset E) : Set E)) :
    x = p ∨ ∃ z ∈ convexHull ℝ (σ : Set E), ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ x = p + s • (z - p) := by
  obtain ⟨μ, hμ₀, hμ₁, hμx⟩ := Finset.mem_convexHull'.mp hx
  rw [Finset.sum_insert hpσ] at hμ₁ hμx
  have hτ₀ : 0 ≤ ∑ v ∈ σ, μ v :=
    Finset.sum_nonneg fun v hv => hμ₀ v (Finset.mem_insert_of_mem hv)
  by_cases h1 : μ p = 1
  · left
    have hzero : ∀ v ∈ σ, μ v = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
        hμ₀ v (Finset.mem_insert_of_mem hv)).mp ?_
      linarith
    rw [← hμx, h1, one_smul, Finset.sum_eq_zero fun v hv => by rw [hzero v hv, zero_smul],
      add_zero]
  right
  have hlt : μ p < 1 := lt_of_le_of_ne (by linarith) h1
  have hs : 0 < 1 - μ p := by linarith
  refine ⟨∑ v ∈ σ, ((1 - μ p)⁻¹ * μ v) • v, ?_, 1 - μ p, hs, ?_, ?_⟩
  · refine (convex_convexHull ℝ _).sum_mem
      (fun v hv => mul_nonneg (inv_pos.mpr hs).le (hμ₀ v (Finset.mem_insert_of_mem hv))) ?_
      fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    rw [← Finset.mul_sum]
    have : ∑ v ∈ σ, μ v = 1 - μ p := by linarith
    rw [this, inv_mul_cancel₀ hs.ne']
  · linarith [hμ₀ p (Finset.mem_insert_self p σ)]
  · rw [smul_sub, Finset.smul_sum]
    simp_rw [smul_smul, mul_inv_cancel_left₀ hs.ne']
    rw [← hμx]
    simp only [sub_smul, one_smul]
    abel

private theorem convexHull_insert_union_convexHull_insert_of_midpoint_finset [DecidableEq E]
    {F : Finset E} {c d m : E} (hm : c + d = m + m) (hcF : c ∉ F) (hdF : d ∉ F)
    (hmF : m ∉ F) (hcm : c ≠ m) (hdm : d ≠ m) (hcd : c ≠ d) :
    convexHull ℝ ((insert c (insert m F) : Finset E) : Set E) ∪
        convexHull ℝ ((insert d (insert m F) : Finset E) : Set E) =
      convexHull ℝ ((insert c (insert d F) : Finset E) : Set E) := by
  have hhalf : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d = m := by
    rw [← smul_add, hm, ← two_smul ℝ m, smul_smul]
    norm_num
  have hmseg : m ∈ convexHull ℝ ((insert c (insert d F) : Finset E) : Set E) := by
    rw [← hhalf]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ∀ t : ℝ, (2 * t) • m = t • c + t • d := by
    intro t
    rw [mul_comm, mul_smul, two_smul, ← hm, smul_add]
  have hside : ∀ e : E, e = c ∨ e = d →
      convexHull ℝ ((insert e (insert m F) : Finset E) : Set E) ⊆
        convexHull ℝ ((insert c (insert d F) : Finset E) : Set E) := by
    intro e he
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro v hv
    rw [Finset.coe_insert, Finset.coe_insert, Set.mem_insert_iff, Set.mem_insert_iff] at hv
    rcases hv with rfl | rfl | hv
    · refine subset_convexHull ℝ _ ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff]
      rcases he with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact hmseg
    · refine subset_convexHull ℝ _ ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff]
      exact Or.inr (Or.inr hv)
  refine Subset.antisymm (union_subset (hside c (Or.inl rfl)) (hside d (Or.inr rfl))) ?_
  intro x hx
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
  have hcni : c ∉ insert d F := by simp [hcd, hcF]
  rw [Finset.sum_insert hcni, Finset.sum_insert hdF] at hw1 hwx
  have hcmi : c ∉ insert m F := by simp [hcm, hcF]
  have hdmi : d ∉ insert m F := by simp [hdm, hdF]
  have hwc : 0 ≤ w c := hw0 c (by simp)
  have hwd : 0 ≤ w d := hw0 d (by simp)
  have hwF : ∀ v ∈ F, 0 ≤ w v := fun v hv => hw0 v (by simp [hv])
  rcases le_total (w d) (w c) with h | h
  · have hcongr : ∀ v ∈ F,
        (if v = c then w c - w d else if v = m then 2 * w d else w v) = w v := by
      intro v hv
      rw [ite_eq_right (fun hh : v = c => hcF (hh ▸ hv)), ite_eq_right (fun hh : v = m => hmF (hh ▸ hv))]
    refine Or.inl (Finset.mem_convexHull'.mpr
      ⟨fun v => if v = c then w c - w d else if v = m then 2 * w d else w v, ?_, ?_, ?_⟩)
    · intro v hv
      dsimp only
      split_ifs with h1 h2
      · linarith
      · linarith
      · rw [Finset.mem_insert, Finset.mem_insert] at hv
        rcases hv with rfl | rfl | hv
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exact hwF v hv
    · rw [Finset.sum_insert hcmi, Finset.sum_insert hmF, ite_eq_left rfl, ite_eq_right (Ne.symm hcm),
        ite_eq_left rfl, Finset.sum_congr rfl hcongr]
      linarith
    · rw [Finset.sum_insert hcmi, Finset.sum_insert hmF]
      dsimp only
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hcm), ite_eq_left rfl,
        Finset.sum_congr rfl (fun v hv => by rw [hcongr v hv]), h2 (w d), ← hwx]
      module
  · have hcongr : ∀ v ∈ F,
        (if v = d then w d - w c else if v = m then 2 * w c else w v) = w v := by
      intro v hv
      rw [ite_eq_right (fun hh : v = d => hdF (hh ▸ hv)), ite_eq_right (fun hh : v = m => hmF (hh ▸ hv))]
    refine Or.inr (Finset.mem_convexHull'.mpr
      ⟨fun v => if v = d then w d - w c else if v = m then 2 * w c else w v, ?_, ?_, ?_⟩)
    · intro v hv
      dsimp only
      split_ifs with h1 h2
      · linarith
      · linarith
      · rw [Finset.mem_insert, Finset.mem_insert] at hv
        rcases hv with rfl | rfl | hv
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exact hwF v hv
    · rw [Finset.sum_insert hdmi, Finset.sum_insert hmF, ite_eq_left rfl, ite_eq_right (Ne.symm hdm),
        ite_eq_left rfl, Finset.sum_congr rfl hcongr]
      linarith
    · rw [Finset.sum_insert hdmi, Finset.sum_insert hmF]
      dsimp only
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hdm), ite_eq_left rfl,
        Finset.sum_congr rfl (fun v hv => by rw [hcongr v hv]), h2 (w c), ← hwx]
      module

theorem convexHull_insert_union_convexHull_insert_of_midpoint {c d m : E}
    (hm : c + d = m + m) {s : Set E} (hc : c ∉ s) (hd : d ∉ s) (hm' : m ∉ s) :
    convexHull ℝ (insert c (insert m s)) ∪ convexHull ℝ (insert d (insert m s)) =
      convexHull ℝ (insert c (insert d s)) := by
  classical
  by_cases hcm : c = m
  · have hdm : d = m := by
      apply add_left_cancel (a := m)
      simpa only [hcm] using hm
    subst c
    subst d
    simp
  have hdm : d ≠ m := by
    intro h
    apply hcm
    apply add_right_cancel (b := m)
    simpa only [h] using hm
  have hcd : c ≠ d := by
    intro h
    apply hcm
    have h2 : (2 : ℝ) • c = (2 : ℝ) • m := by
      rw [two_smul, two_smul]
      simpa only [h] using hm
    exact smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) h2
  let T : Set E := insert c (insert d s)
  have hcT : c ∈ convexHull ℝ T := subset_convexHull ℝ T (by simp [T])
  have hdT : d ∈ convexHull ℝ T := subset_convexHull ℝ T (by simp [T])
  have hmT : m ∈ convexHull ℝ T := by
    have hhalf : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d = m := by
      rw [← smul_add, hm, ← two_smul ℝ m, smul_smul]
      norm_num
    rw [← hhalf]
    exact (convex_convexHull ℝ T) hcT hdT (by norm_num) (by norm_num) (by norm_num)
  apply Set.Subset.antisymm
  · apply Set.union_subset
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro y hy
      rw [mem_insert_iff] at hy
      rcases hy with rfl | rfl | hy
      · exact hcT
      · exact hmT
      · exact subset_convexHull ℝ T (by simp [T, hy])
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro y hy
      rw [mem_insert_iff] at hy
      rcases hy with rfl | rfl | hy
      · exact hdT
      · exact hmT
      · exact subset_convexHull ℝ T (by simp [T, hy])
  · intro x hx
    rw [convexHull_eq_union_convexHull_finite_subsets] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨F, hFsub, hxF⟩ := hx
    by_cases hcF : c ∈ F
    · by_cases hdF : d ∈ F
      · let F₀ := (F.erase c).erase d
        have hF₀sub : (F₀ : Set E) ⊆ s := by
          intro y hy
          have hyd : y ≠ d := (Finset.mem_erase.mp hy).1
          have hyc : y ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hyF : y ∈ F := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
          have hyT : y ∈ (insert c (insert d s) : Set E) :=
            hFsub (Finset.mem_coe.mpr hyF)
          rw [mem_insert_iff] at hyT
          rcases hyT with hyTc | hyTd | hys
          · subst y
            exact (hyc rfl).elim
          · subst y
            exact (hyd rfl).elim
          · exact hys
        have hFsub' : (F : Set E) ⊆ (insert c (insert d F₀) : Finset E) := by
          intro y hy
          by_cases hyc : y = c
          · subst y
            exact Finset.mem_coe.mpr (Finset.mem_insert_self c (insert d F₀))
          · by_cases hyd : y = d
            · subst y
              exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_insert_self d F₀))
            · have hyF₀ : y ∈ F₀ := by
                refine Finset.mem_erase.mpr ⟨hyd, ?_⟩
                exact Finset.mem_erase.mpr ⟨hyc, hy⟩
              exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem hyF₀))
        have hconv : x ∈ convexHull ℝ ((insert c (insert d F₀) : Finset E) : Set E) :=
          convexHull_mono hFsub' hxF
        have hcF₀ : c ∉ F₀ := by
          intro h
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        have hdF₀ : d ∉ F₀ := by
          intro h
          exact (Finset.mem_erase.mp h).1 rfl
        have hmF₀ : m ∉ F₀ := by
          intro h
          exact hm' (hF₀sub (Finset.mem_coe.mpr h))
        have hunion := convexHull_insert_union_convexHull_insert_of_midpoint_finset hm
          hcF₀ hdF₀ hmF₀ hcm hdm hcd
        rw [← hunion] at hconv
        rcases hconv with hleft | hright
        · left
          refine convexHull_mono ?_ hleft
          intro y hy
          have hy' : y = c ∨ y = m ∨ y ∈ (F₀ : Set E) := by
            simpa only [Finset.mem_coe, Finset.mem_insert] using hy
          rw [mem_insert_iff]
          rcases hy' with rfl | rfl | hyF₀
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (hF₀sub hyF₀))
        · right
          refine convexHull_mono ?_ hright
          intro y hy
          have hy' : y = d ∨ y = m ∨ y ∈ (F₀ : Set E) := by
            simpa only [Finset.mem_coe, Finset.mem_insert] using hy
          rw [mem_insert_iff]
          rcases hy' with rfl | rfl | hyF₀
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (hF₀sub hyF₀))
      · left
        refine convexHull_mono ?_ hxF
        intro y hy
        have hyT : y ∈ (insert c (insert d s) : Set E) := hFsub hy
        rw [mem_insert_iff] at hyT ⊢
        rcases hyT with hyTc | hyTd | hys
        · subst y
          exact Or.inl rfl
        · subst y
          exact (hdF hy).elim
        · exact Or.inr (Or.inr hys)
    · right
      refine convexHull_mono ?_ hxF
      intro y hy
      have hyT : y ∈ (insert c (insert d s) : Set E) := hFsub hy
      rw [mem_insert_iff] at hyT ⊢
      rcases hyT with hyTc | hyTd | hys
      · subst y
        exact (hcF hy).elim
      · subst y
        exact Or.inl rfl
      · exact Or.inr (Or.inr hys)

end DifferentialGeometry.Analysis.Convex
