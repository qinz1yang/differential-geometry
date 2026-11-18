module

public import DifferentialGeometry.Analysis.Order.DiscreteInvariant
public import DifferentialGeometry.Analysis.Calculus.TimeSmoothingTheta
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Order

open DifferentialGeometry.Analysis.Calculus

universe v

theorem first_exit_le_of_conditional_chain {α : Type*} [ConditionallyCompleteLinearOrder α]
    {f b : ℝ → α} {a σ : ℝ} {X : α} (ha : a ≤ σ)
    (hbud : ∀ s ∈ Icc a σ, b s < X)
    (hchain : ∀ s ∈ Icc a σ, (∀ s' ∈ Ioc s σ, f s' < X) → f s ≤ b s)
    (husc : ∀ s ∈ Ioc a σ, (∀ s' ∈ Icc s σ, f s' < X) →
      ∃ s₁ ∈ Ico a s, ∀ s' ∈ Icc s₁ s, f s' < X) :
    ∀ s ∈ Icc a σ, f s ≤ b s := by
  let S : Set ℝ := {s | a ≤ s ∧ s ≤ σ ∧ ∀ s' ∈ Icc s σ, f s' < X}
  have hσle : f σ ≤ b σ := hchain σ ⟨ha, le_rfl⟩ (by
    intro t ht
    exact (not_lt_of_ge ht.2 ht.1).elim)
  have hσX : f σ < X := lt_of_le_of_lt hσle (hbud σ ⟨ha, le_rfl⟩)
  have hσS : σ ∈ S := by
    refine ⟨ha, le_rfl, fun s' hs' => ?_⟩
    have h : s' = σ := le_antisymm hs'.2 hs'.1
    rwa [h]
  have hne : S.Nonempty := ⟨σ, hσS⟩
  have hbdd : BddBelow S := ⟨a, fun s hs => hs.1⟩
  have haS : a ≤ sInf S := le_csInf hne fun s hs => hs.1
  have hSσ : sInf S ≤ σ := csInf_le hbdd hσS
  have hup : ∀ s' ∈ Ioc (sInf S) σ, f s' < X := by
    intro s' hs'
    obtain ⟨s, hsS, hss'⟩ := exists_lt_of_csInf_lt hne hs'.1
    exact hsS.2.2 s' ⟨hss'.le, hs'.2⟩
  have hSlt : f (sInf S) < X :=
    lt_of_le_of_lt (hchain _ ⟨haS, hSσ⟩ hup) (hbud _ ⟨haS, hSσ⟩)
  have hSeq : sInf S = a := by
    by_contra hne'
    have hlt : a < sInf S := lt_of_le_of_ne haS (Ne.symm hne')
    obtain ⟨s₁, hs₁, hnear⟩ := husc _ ⟨hlt, hSσ⟩ fun s' hs' => by
      rcases hs'.1.lt_or_eq with h | h
      · exact hup s' ⟨h, hs'.2⟩
      · rw [← h]
        exact hSlt
    have hs₁S : s₁ ∈ S := by
      refine ⟨hs₁.1, hs₁.2.le.trans hSσ, fun s' hs' => ?_⟩
      rcases le_or_gt s' (sInf S) with h | h
      · exact hnear s' ⟨hs'.1, h⟩
      · exact hup s' ⟨h, hs'.2⟩
    have := csInf_le hbdd hs₁S
    linarith [hs₁.2]
  intro s hs
  refine hchain s hs fun s' hs' => hup s' ⟨?_, hs'.2⟩
  rw [hSeq]
  exact hs.1.trans_lt hs'.1

theorem no_reentry_dyadic {X : ℝ → Type v} (T : ℝ) (hT : 0 < T)
    (x : ∀ t, T ≤ t → X t) (C0 C1 : ∀ t, Set (X t))
    (hband : ∀ t (ht : T ≤ t), x t ht ∈ C1 t → x t ht ∈ C0 t)
    (hdrift : ∀ r t (hr : T ≤ r) (ht : T ≤ t), r ≤ t → t ≤ 2 * r → x t ht ∈ C0 t → x r hr ∈ C1 r)
    (hstart : x T le_rfl ∉ C1 T) : ∀ t (ht : T ≤ t), x t ht ∉ C1 t := by
  intro t ht
  let R : ℝ → ℝ → Prop := fun r s => T ≤ r ∧ T ≤ s ∧ r ≤ s ∧ s ≤ 2 * r
  let C0' : Set ℝ := fun s => ∃ hs : T ≤ s, x s hs ∈ C0 s
  let C1' : Set ℝ := fun s => ∃ hs : T ≤ s, x s hs ∈ C1 s
  have hsub : C1' ⊆ C0' := by
    rintro s ⟨hs, hmem⟩
    exact ⟨hs, hband s hs hmem⟩
  have hstep : ∀ {a b}, R a b → b ∈ C0' → a ∈ C1' := by
    rintro a b ⟨ha, hb, hab, hba⟩ ⟨_, hmem⟩
    exact ⟨ha, hdrift a b ha hb hab hba hmem⟩
  have hx : T ∉ C1' := by
    rintro ⟨hT', hmem⟩
    have hp : hT' = le_rfl := Subsingleton.elim _ _
    exact hstart (by simpa [hp] using hmem)
  have hge : ∀ k : ℕ, T ≤ 2 ^ k * T := fun k =>
    le_mul_of_one_le_left hT.le (one_le_pow₀ (by norm_num))
  have hdy : ∀ k : ℕ, Relation.ReflTransGen R T (2 ^ k * T) := by
    intro k
    induction k with
    | zero => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen R T T)
    | succ k ih =>
      refine ih.tail ⟨hge k, hge (k + 1), ?_, ?_⟩
      · rw [pow_succ]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k, hT]
      · rw [pow_succ]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k, hT]
  let k := dyadicIndex T t
  have hk := dyadicIndex_mem hT ht
  have hfinal : R (2 ^ k * T) t := by
    refine ⟨hge k, ht, hk.1, ?_⟩
    calc
      t ≤ dyadicTime T (k + 1) := hk.2.le
      _ = 2 * dyadicTime T k := dyadicTime_succ T k
      _ = 2 * (2 ^ k * T) := rfl
  have hpath : Relation.ReflTransGen R T t := (hdy k).tail hfinal
  have hbarrier := DifferentialGeometry.Analysis.not_mem_of_reflTransGen_barrier
    R C0' C1' hsub hstep hx hpath
  intro hmem
  exact hbarrier ⟨ht, hmem⟩

theorem downward_bootstrap {v0 v1 : ℝ} (hv01 : v0 ≤ v1) (Q : ℝ → Prop)
    (hclosed : IsClosed (Icc v0 v1 ∩ {v | Q v})) (h1 : Q v1)
    (hstep : ∀ u ∈ Ioc v0 v1, (∀ v ∈ Icc u v1, Q v) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Icc v0 v1, u - δ ≤ v → Q v) :
    ∀ v ∈ Icc v0 v1, Q v := by
  let G : Set ℝ := {u | v0 ≤ u ∧ u ≤ v1 ∧ ∀ v ∈ Icc u v1, Q v}
  have hv1G : v1 ∈ G :=
    ⟨hv01, le_rfl, fun v hv => by rw [le_antisymm hv.2 hv.1]; exact h1⟩
  have hGsubI : G ⊆ Icc v0 v1 := fun u hu => ⟨hu.1, hu.2.1⟩
  have hGclosed : IsClosed G := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hxI : x ∈ Icc v0 v1 :=
      closure_minimal hGsubI isClosed_Icc hx
    have hsub : G ⊆ Icc v0 v1 ∩ {v | Q v} := by
      intro u hu
      exact ⟨⟨hu.1, hu.2.1⟩, hu.2.2 u ⟨le_rfl, hu.2.1⟩⟩
    have hxq : Q x := by
      have hxcl : x ∈ closure (Icc v0 v1 ∩ {v | Q v}) := closure_mono hsub hx
      exact (hclosed.closure_subset hxcl).2
    refine ⟨hxI.1, hxI.2, ?_⟩
    intro y hy
    rcases lt_or_eq_of_le hy.1 with hxy | rfl
    · rw [mem_closure_iff] at hx
      obtain ⟨u, ⟨huy, huG⟩⟩ := hx (Iio y) isOpen_Iio (by simpa using hxy)
      exact huG.2.2 y ⟨huy.le, hy.2⟩
    · exact hxq
  have hGclosedI : IsClosed (G ∩ Icc v0 v1) := by
    rw [inter_eq_left.mpr hGsubI]
    exact hGclosed
  have hv0G : v0 ∈ G := by
    refine IsClosed.mem_of_ge_of_forall_exists_lt hGclosedI hv1G hv01 ?_
    intro x hx
    obtain ⟨δ, hδ, hδQ⟩ := hstep x hx.2 hx.1.2.2
    refine ⟨max v0 (x - δ / 2), ?_, ?_⟩
    · refine ⟨le_max_left _ _, ?_, ?_⟩
      · exact max_le (hx.1.1.trans hx.2.2) (by linarith [hx.2.2])
      · intro v hv
        have hxδ : x - δ ≤ max v0 (x - δ / 2) := by
          have : x - δ ≤ x - δ / 2 := by linarith
          exact this.trans (le_max_right _ _)
        exact hδQ v ⟨(le_max_left _ _).trans hv.1, hv.2⟩ (hxδ.trans hv.1)
    · exact ⟨le_max_left _ _, max_lt hx.2.1 (by linarith)⟩
  intro v hv
  exact hv0G.2.2 v hv

theorem compact_forward_first_exit {a b : ℝ} {f : ℝ → ℝ≥0∞} {L R : ℝ≥0∞}
    (hcont : ContinuousOn f (Icc a b)) (hLR : L < R) (hinit : f a < R)
    (hboost : ∀ v ∈ Icc a b, (∀ w ∈ Ico a v, f w < R) → f v ≤ L) :
    ∀ v ∈ Icc a b, f v < R := by
  by_contra hfail
  push Not at hfail
  obtain ⟨v, hv, hfv⟩ := hfail
  have hAc : IsCompact {t | t ∈ Icc a b ∧ R ≤ f t} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const hcont)
      (fun q hq => hq.1)
  obtain ⟨t, ht, hmin⟩ := hAc.exists_isLeast ⟨v, hv, hfv⟩
  have hta : a < t := lt_of_le_of_ne ht.1.1 (by
    intro h
    exact (not_le_of_gt hinit) (h ▸ ht.2))
  have hbefore : ∀ w ∈ Ico a t, f w < R := by
    intro w hw
    by_contra hbad
    exact (not_le_of_gt hw.2) (hmin ⟨⟨hw.1, hw.2.le.trans ht.1.2⟩, le_of_not_gt hbad⟩)
  exact (not_le_of_gt hLR) (ht.2.trans (hboost t ht.1 hbefore))

theorem compact_backward_first_exit {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {a b : ℝ} {f : ℝ × X → ℝ≥0∞} {L R : ℝ≥0∞}
    (hcont : ContinuousOn f (Icc a b ×ˢ (univ : Set X))) (hLR : L < R)
    (hfinal : ∀ x, f (b, x) < R)
    (hboost : ∀ v ∈ Icc a b,
      (∀ w ∈ Icc v b, ∀ x, f (w, x) < R) → ∀ x, f (v, x) ≤ L) :
    ∀ v ∈ Icc a b, ∀ x, f (v, x) < R := by
  by_contra hfail
  push Not at hfail
  obtain ⟨v, hv, x, hx⟩ := hfail
  let A := {q : ℝ × X | q ∈ Icc a b ×ˢ (univ : Set X) ∧ R ≤ f q}
  have hAc : IsCompact A :=
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset
      ((isClosed_Icc.prod isClosed_univ).isClosed_le continuousOn_const hcont)
      (fun q hq => hq.1)
  obtain ⟨q, hq, hmax⟩ := hAc.exists_isMaxOn ⟨(v, x), ⟨hv, mem_univ _⟩, hx⟩
    continuous_fst.continuousOn
  have hqb : q.1 < b := lt_of_le_of_ne hq.1.1.2 (by
    intro heq
    exact (not_le_of_gt (hfinal q.2)) (heq ▸ hq.2))
  have hafter : ∀ w ∈ Ioc q.1 b, ∀ z, f (w, z) < R := by
    intro w hw z
    by_contra hbad
    have hmem : (w, z) ∈ A := ⟨⟨⟨hq.1.1.1.trans hw.1.le, hw.2⟩, mem_univ _⟩,
      le_of_not_gt hbad⟩
    exact (not_le_of_gt hw.1) (hmax hmem)
  have hle : ∀ w ∈ Ioc q.1 b, f (w, q.2) ≤ L := by
    intro w hw
    exact hboost w ⟨hq.1.1.1.trans hw.1.le, hw.2⟩
      (fun z hz => hafter z ⟨hw.1.trans_le hz.1, hz.2⟩) q.2
  have hc : ContinuousOn (fun w => f (w, q.2)) (closure (Ioc q.1 b)) := by
    rw [closure_Ioc hqb.ne]
    exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun w hw => ⟨⟨hq.1.1.1.trans hw.1, hw.2⟩, mem_univ _⟩)
  have hqL : f q ≤ L := le_on_closure hle hc continuousOn_const (by
    rw [closure_Ioc hqb.ne]
    exact ⟨le_rfl, hqb.le⟩)
  exact (not_le_of_gt hLR) (hq.2.trans hqL)

end DifferentialGeometry.Analysis.Order
