module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Order.Interval.Set.LinearOrder
public import Mathlib.Tactic

@[expose] public section

namespace Set

theorem mem_Icc_iff_exists_mem_Icc_adjacent
    {α : Type*} [LinearOrder α] {s : ℕ → α} (hs : Monotone s)
    {n : ℕ} (hn : 0 < n) {t : α} :
    t ∈ Icc (s 0) (s n) ↔ ∃ i < n, t ∈ Icc (s i) (s (i + 1)) := by
  constructor
  · have hcover : ∀ m : ℕ, t ∈ Icc (s 0) (s (m + 1)) →
        ∃ i < m + 1, t ∈ Icc (s i) (s (i + 1)) := by
      intro m
      induction m with
      | zero =>
          intro ht
          exact ⟨0, Nat.zero_lt_one, ht⟩
      | succ m ih =>
          intro ht
          by_cases htm : t ≤ s (m + 1)
          · obtain ⟨i, hi, hti⟩ := ih ⟨ht.1, htm⟩
            exact ⟨i, Nat.lt_succ_of_lt hi, hti⟩
          · exact ⟨m + 1, Nat.lt_succ_self _, ⟨(lt_of_not_ge htm).le, ht.2⟩⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hcover m
  · rintro ⟨i, hi, ht⟩
    exact ⟨(hs (Nat.zero_le i)).trans ht.1, ht.2.trans (hs (Nat.succ_le_of_lt hi))⟩

theorem forall_mem_Icc_of_uniform_forward_propagation
    {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    [Archimedean α] {a b δ : α} {P : α → Prop} (hδ : 0 < δ) (ha : P a)
    (hstep : ∀ s ∈ Icc a b, P s → ∀ t ∈ Icc s (min (s + δ) b), P t) :
    ∀ t ∈ Icc a b, P t := by
  have hprefix : ∀ n : ℕ, ∀ t ∈ Icc a b, t ≤ a + n • δ → P t := by
    intro n
    induction n with
    | zero =>
        intro t ht hbound
        have hta : t = a := le_antisymm (by simpa using hbound) ht.1
        simpa only [hta] using ha
    | succ n ih =>
        intro t ht hbound
        by_cases hprev : t ≤ a + n • δ
        · exact ih t ht hprev
        · have hst : a + n • δ ≤ t := (lt_of_not_ge hprev).le
          have hs : a + n • δ ∈ Icc a b :=
            ⟨le_add_of_nonneg_right (nsmul_nonneg hδ.le n), hst.trans ht.2⟩
          apply hstep (a + n • δ) hs (ih _ hs le_rfl) t
          refine ⟨hst, le_min ?_ ht.2⟩
          simpa only [succ_nsmul, ← add_assoc] using hbound
  intro t ht
  obtain ⟨n, hn⟩ := Archimedean.arch (t - a) hδ
  apply hprefix n t ht
  calc
    t = (t - a) + a := (sub_add_cancel t a).symm
    _ ≤ n • δ + a := add_le_add hn le_rfl
    _ = a + n • δ := add_comm _ _

theorem forall_mem_Icc_of_local_forward_propagation
    {a b : ℝ} {P : ℝ → Prop} (ha : P a)
    (hleft : ∀ s ∈ Icc a b, (∀ t, a ≤ t → t < s → P t) → P s)
    (hstep : ∀ s ∈ Ico a b, P s →
      ∃ δ, 0 < δ ∧ ∀ t ∈ Icc s (min (s + δ) b), P t) :
    ∀ t ∈ Icc a b, P t := by
  by_cases hab : a ≤ b
  · let A : Set ℝ := {t | t ∈ Icc a b ∧ ∀ u ∈ Icc a t, P u}
    have haA : a ∈ A := by
      refine ⟨⟨le_rfl, hab⟩, ?_⟩
      intro u hu
      have hua : u = a := le_antisymm hu.2 hu.1
      simpa only [hua] using ha
    have hne : A.Nonempty := ⟨a, haA⟩
    have hbdd : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
    let c := sSup A
    have hcI : c ∈ Icc a b :=
      ⟨le_csSup hbdd haA, csSup_le hne fun t ht => ht.1.2⟩
    have hcA : c ∈ A := by
      refine ⟨hcI, ?_⟩
      intro u hu
      by_cases huc : u = c
      · subst u
        apply hleft c hcI
        intro t hat htc
        obtain ⟨v, hvA, htv⟩ := exists_lt_of_lt_csSup hne htc
        exact hvA.2 t ⟨hat, htv.le⟩
      · have huc' : u < c := lt_of_le_of_ne hu.2 huc
        obtain ⟨v, hvA, huv⟩ := exists_lt_of_lt_csSup hne huc'
        exact hvA.2 u ⟨hu.1, huv.le⟩
    have hcb : c = b := by
      by_contra hne_b
      have hclt : c < b := lt_of_le_of_ne hcI.2 hne_b
      obtain ⟨δ, hδ, hprop⟩ := hstep c ⟨hcI.1, hclt⟩ (hcA.2 c ⟨hcI.1, le_rfl⟩)
      let q := min (c + δ) b
      have hcq : c < q := lt_min (by linarith) hclt
      have hqA : q ∈ A := by
        refine ⟨⟨?_, min_le_right _ _⟩, ?_⟩
        · exact hcI.1.trans (le_min (le_add_of_nonneg_right hδ.le) hcI.2)
        · intro u hu
          by_cases huc : u ≤ c
          · exact hcA.2 u ⟨hu.1, huc⟩
          · exact hprop u ⟨(lt_of_not_ge huc).le, hu.2⟩
      exact (not_le_of_gt hcq) (le_csSup hbdd hqA)
    intro t ht
    exact hcA.2 t ⟨ht.1, hcb.symm ▸ ht.2⟩
  · intro t ht
    exact False.elim (hab (ht.1.trans ht.2))

end Set

theorem MonotoneOn.eq_on_Ioo_of_eq_one_of_isClosed_le_one
    {q : ℝ → ℕ} {a b s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hclosed : ∀ v ∈ Set.Ioo s b, IsClosed ({t | q t ≤ 1} ∩ Set.Icc s v))
    (hzero : ∀ t ∈ Set.Ioo a b, q t = 0 → ∀ u ∈ Set.Ioo a b, q u = 0)
    (hforward : ∀ t ∈ Set.Ioo a b, q t = 1 →
      ∃ c ∈ Set.Ioo t b, ∀ u ∈ Set.Ico t c, q u ≤ 1)
    (hmono : MonotoneOn q (Set.Ioo a b))
    (hq : q s = 1) : ∀ t ∈ Set.Ioo a b, q t = 1 := by
  have hright (v : ℝ) (hv : v ∈ Set.Ioo s b) : q v ≤ 1 := by
    apply (hclosed v hv).mem_of_ge_of_forall_exists_gt (s := {t | q t ≤ 1})
      (by simp [hq]) hv.1.le
    rintro t ⟨htq, hst, htv⟩
    change q t ≤ 1 at htq
    have ht : t ∈ Set.Ioo a b := ⟨hs.1.trans_le hst, htv.trans hv.2⟩
    have hqt : q t = 1 := by
      have : 1 ≤ q t := by simpa [hq] using hmono hs ht hst
      omega
    obtain ⟨c, ⟨htc, hcb⟩, hc⟩ := hforward t ht hqt
    obtain ⟨u, htu, hu⟩ := exists_between (lt_min htc htv)
    exact ⟨u, hc u ⟨htu.le, (lt_min_iff.mp hu).1⟩,
      htu, (lt_min_iff.mp hu).2.le⟩
  intro t ht
  rcases le_total t s with hts | hst
  · have hle : q t ≤ 1 := by simpa [hq] using hmono ht hs hts
    have hne : q t ≠ 0 := by
      intro hz
      have := hzero t ht hz s hs
      omega
    omega
  · rcases eq_or_lt_of_le hst with rfl | hst
    · exact hq
    · have hle := hright t ⟨hst, ht.2⟩
      have hge : 1 ≤ q t := by simpa [hq] using hmono hs ht hst.le
      omega
