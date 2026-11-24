module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

open Set

namespace DifferentialGeometry.Analysis

theorem signed_interval_parameter_eq_iff {rho : ℝ → ℝ}
    (hinj : Function.Injective rho) (hzero : rho (1 / 4) = 0)
    (hbound : MapsTo rho (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1))
    (s t : Bool) (r r' : Icc (1 / 4 : ℝ) 1) :
    (1 + (if s then rho r.val else -rho r.val)) / 2 =
        (1 + (if t then rho r'.val else -rho r'.val)) / 2 ↔
      (s = t ∧ r = r') ∨ (r.val = 1 / 4 ∧ r'.val = 1 / 4) := by
  have hnonneg : ∀ x : Icc (1 / 4 : ℝ) 1, 0 ≤ rho x.val :=
    fun x => (hbound x.property).1
  have hleft : ∀ x : Icc (1 / 4 : ℝ) 1, rho x.val = 0 →
      x = (⟨1 / 4, by norm_num⟩ : Icc (1 / 4 : ℝ) 1) := by
    intro x hx
    apply Subtype.ext
    exact hinj (by rw [hx, hzero])
  constructor
  · intro h
    have h' : (if s then rho r.val else -rho r.val) =
        (if t then rho r'.val else -rho r'.val) := by linarith
    by_cases hst : s = t
    · left
      refine ⟨hst, ?_⟩
      subst t
      cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h' ⊢
      · apply Subtype.ext
        exact hinj (by linarith)
      · apply Subtype.ext
        exact hinj (by linarith)
    · right
      have hs : rho r.val = 0 ∧ rho r'.val = 0 := by
        cases s <;> cases t <;>
          simp only [Bool.false_eq_true, ite_false, ite_true] at h' ⊢
        · exact False.elim (hst rfl)
        · constructor <;> linarith [hnonneg r, hnonneg r']
        · constructor <;> linarith [hnonneg r, hnonneg r']
        · exact False.elim (hst rfl)
      constructor
      · simpa using congrArg Subtype.val (hleft r hs.1)
      · simpa using congrArg Subtype.val (hleft r' hs.2)
  · rintro (⟨rfl, rfl⟩ | ⟨hr, hr'⟩)
    · rfl
    · rw [hr, hr', hzero]
      simp only [neg_zero, ite_self]

theorem forall_on_Icc_of_forall_Ioc {tstar d : ℝ} (hd : 0 < d) {P : ℝ → Prop}
    (h : ∀ t, tstar < t → t ≤ tstar + d → P t) :
    ∀ t ∈ Icc (tstar + d / 2) (tstar + d), P t := by
  intro t ht
  exact h t (by linarith [ht.1, hd]) (by linarith [ht.2])

theorem forall_of_forall_on_Icc {tstar d : ℝ} {P : ℝ → Prop}
    (h : ∀ t ∈ Icc (tstar + d / 2) (tstar + d), P t) :
    ∀ t, tstar + d / 2 ≤ t → t ≤ tstar + d → P t :=
  fun t h₁ h₂ => h t ⟨h₁, h₂⟩

theorem not_le_zero_and_zero_mem_Ioo {a b : ℝ} :
    ¬ (b ≤ 0 ∧ (0 : ℝ) ∈ Ioo a b) := by
  rintro ⟨hb, h0⟩
  exact absurd h0.2 (not_lt.mpr hb)

theorem not_exists_pastWindow_containing_zero :
    ¬ ∃ a b : ℝ, b ≤ 0 ∧ (0 : ℝ) ∈ Ioo a b := by
  rintro ⟨a, b, hb, h0⟩
  exact absurd h0.2 (not_lt.mpr hb)

end DifferentialGeometry.Analysis

namespace Set

theorem Icc_subset_iff_Ico_subset_and_mem {α : Type*} [LinearOrder α]
    {s : Set α} {a b : α} (hab : a ≤ b) :
    Icc a b ⊆ s ↔ Ico a b ⊆ s ∧ b ∈ s := by
  constructor
  · intro h
    exact ⟨fun x hx => h ⟨hx.1, hx.2.le⟩, h (right_mem_Icc.mpr hab)⟩
  · rintro ⟨h₁, h₂⟩ x hx
    rcases eq_or_lt_of_le hx.2 with hxb | hxb
    · simpa only [hxb] using h₂
    · exact h₁ ⟨hx.1, hxb⟩

end Set

section IntervalDecomposition

set_option autoImplicit false

noncomputable section

open Set Function Topology

namespace DifferentialGeometry.Analysis

private theorem Ioo_subset_of_frontier_eq_empty {A : Set ℝ} {a b : ℝ}
    (hfr : Ioo a b ∩ frontier A = ∅) {x : ℝ} (hxA : x ∈ A) (hx : x ∈ Ioo a b) :
    Ioo a b ⊆ A := by
  intro y hy
  by_contra hyA
  have hpre : IsPreconnected (Ioo a b) := isPreconnected_Ioo
  have hcov : Ioo a b ⊆ interior A ∪ (closure A)ᶜ := by
    intro z hz
    by_cases hzc : z ∈ closure A
    · left
      by_contra hzi
      have : z ∈ frontier A := ⟨hzc, hzi⟩
      have h2 : z ∈ Ioo a b ∩ frontier A := ⟨hz, this⟩
      rw [hfr] at h2
      exact h2
    · right
      exact hzc
  have h1 : (Ioo a b ∩ interior A).Nonempty := by
    refine ⟨x, hx, ?_⟩
    by_contra hxi
    have : x ∈ frontier A := ⟨subset_closure hxA, hxi⟩
    have h2 : x ∈ Ioo a b ∩ frontier A := ⟨hx, this⟩
    rw [hfr] at h2
    exact h2
  have h2 : (Ioo a b ∩ (closure A)ᶜ).Nonempty := by
    refine ⟨y, hy, ?_⟩
    intro hyc
    have hyi : y ∈ interior A := by
      by_contra hyi
      have : y ∈ frontier A := ⟨hyc, hyi⟩
      have h3 : y ∈ Ioo a b ∩ frontier A := ⟨hy, this⟩
      rw [hfr] at h3
      exact h3
    exact hyA (interior_subset hyi)
  obtain ⟨z, hz, hzi, hzc⟩ := hpre (interior A) (closure A)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl hcov h1 h2
  exact hzc (subset_closure (interior_subset hzi))

private theorem Ioo_subset_connectedComponentIn {A : Set ℝ} {x c ε : ℝ}
    (hc : c ∈ connectedComponentIn A x) (hε : 0 < ε) (hIoo : Ioo (c - ε) (c + ε) ⊆ A) :
    Ioo (c - ε) (c + ε) ⊆ connectedComponentIn A x := by
  have h := isPreconnected_Ioo.subset_connectedComponentIn (x := c)
    ⟨by linarith, by linarith⟩ hIoo
  rwa [← connectedComponentIn_eq hc] at h

private theorem connectedComponentIn_eq_Icc {A : Set ℝ} {a b : ℝ} (hA : IsClosed A) (hAb : A ⊆ Icc a b) {x : ℝ}
    (hx : x ∈ A) :
    sInf (connectedComponentIn A x) ∈ connectedComponentIn A x ∧
      sSup (connectedComponentIn A x) ∈ connectedComponentIn A x ∧
      connectedComponentIn A x =
        Icc (sInf (connectedComponentIn A x)) (sSup (connectedComponentIn A x)) := by
  set K := connectedComponentIn A x with hK
  have hKA : K ⊆ A := connectedComponentIn_subset A x
  have hKne : K.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hKpre : IsPreconnected K := isPreconnected_connectedComponentIn
  have hKcl : IsClosed K := by
    have h1 : closure K ⊆ K := by
      have h2 : closure K ⊆ A := closure_minimal hKA hA
      exact hKpre.closure.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
        h2
    exact closure_subset_iff_isClosed.1 h1
  have hbdd : BddAbove K := ⟨b, fun y hy => (hAb (hKA hy)).2⟩
  have hbdd' : BddBelow K := ⟨a, fun y hy => (hAb (hKA hy)).1⟩
  have hs : sInf K ∈ K := hKcl.csInf_mem hKne hbdd'
  have he : sSup K ∈ K := hKcl.csSup_mem hKne hbdd
  refine ⟨hs, he, Subset.antisymm (fun y hy => ⟨csInf_le hbdd' hy, le_csSup hbdd hy⟩) ?_⟩
  exact hKpre.Icc_subset hs he

theorem exists_Icc_decomposition_of_finite_frontier {A F : Set ℝ} {a b : ℝ} (hA : IsClosed A)
    (hAb : A ⊆ Icc a b)
    (hF : F.Finite) (hfr : frontier A ⊆ F)
    (hiso : ∀ t ∈ A, ∀ δ > 0, ∃ t' ∈ A, t' ≠ t ∧ |t' - t| < δ) :
    ∃ (N : ℕ) (s e : Fin N → ℝ), (∀ i, s i < e i) ∧
      (∀ i, s i ∈ frontier A ∧ e i ∈ frontier A) ∧ A = ⋃ i, Icc (s i) (e i) ∧
      Pairwise fun i j => Disjoint (Icc (s i) (e i)) (Icc (s j) (e j)) := by
  classical
  let P : Set (ℝ × ℝ) := {p | ∃ x ∈ A, p = (sInf (connectedComponentIn A x),
    sSup (connectedComponentIn A x))}
  have hbdd : ∀ x, BddBelow (connectedComponentIn A x) := fun x =>
    ⟨a, fun y hy => (hAb (connectedComponentIn_subset A x hy)).1⟩
  have hbdd' : ∀ x, BddAbove (connectedComponentIn A x) := fun x =>
    ⟨b, fun y hy => (hAb (connectedComponentIn_subset A x hy)).2⟩
  have hfrs : ∀ x ∈ A, sInf (connectedComponentIn A x) ∈ frontier A := fun x hx => by
    obtain ⟨hinf, -, -⟩ := connectedComponentIn_eq_Icc hA hAb hx
    have hsA : sInf (connectedComponentIn A x) ∈ A := connectedComponentIn_subset A x hinf
    refine ⟨subset_closure hsA, fun hint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hint
    have hIoo : Ioo (sInf (connectedComponentIn A x) - ε) (sInf (connectedComponentIn A x) + ε) ⊆
        A := fun z hz => interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2]))
    have hsub : Ioo (sInf (connectedComponentIn A x) - ε)
        (sInf (connectedComponentIn A x) + ε) ⊆ connectedComponentIn A x :=
      Ioo_subset_connectedComponentIn hinf hε hIoo
    have hmem : sInf (connectedComponentIn A x) - ε / 2 ∈ connectedComponentIn A x :=
      hsub ⟨by linarith, by linarith⟩
    have := csInf_le (hbdd x) hmem
    linarith
  have hfre : ∀ x ∈ A, sSup (connectedComponentIn A x) ∈ frontier A := fun x hx => by
    obtain ⟨-, hsup, -⟩ := connectedComponentIn_eq_Icc hA hAb hx
    have hsA : sSup (connectedComponentIn A x) ∈ A := connectedComponentIn_subset A x hsup
    refine ⟨subset_closure hsA, fun hint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hint
    have hIoo : Ioo (sSup (connectedComponentIn A x) - ε) (sSup (connectedComponentIn A x) + ε) ⊆
        A := fun z hz => interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2]))
    have hsub : Ioo (sSup (connectedComponentIn A x) - ε)
        (sSup (connectedComponentIn A x) + ε) ⊆ connectedComponentIn A x :=
      Ioo_subset_connectedComponentIn hsup hε hIoo
    have hmem : sSup (connectedComponentIn A x) + ε / 2 ∈ connectedComponentIn A x :=
      hsub ⟨by linarith, by linarith⟩
    have := le_csSup (hbdd' x) hmem
    linarith
  have hlt : ∀ x ∈ A, sInf (connectedComponentIn A x) < sSup (connectedComponentIn A x) := by
    intro x hx
    by_contra hnlt
    have hle : sInf (connectedComponentIn A x) ≤ sSup (connectedComponentIn A x) :=
      (csInf_le (hbdd x) (mem_connectedComponentIn hx)).trans
        (le_csSup (hbdd' x) (mem_connectedComponentIn hx))
    have heq : sInf (connectedComponentIn A x) = sSup (connectedComponentIn A x) :=
      le_antisymm hle (not_lt.1 hnlt)
    obtain ⟨hinf, -, hcomp⟩ := connectedComponentIn_eq_Icc hA hAb hx
    set c := sInf (connectedComponentIn A x) with hc
    have hcA : c ∈ A := connectedComponentIn_subset A x hinf
    have hcF : c ∈ F := hfr (hfrs x hx)
    have hKc : connectedComponentIn A x = {c} := by
      rw [hcomp, ← heq]
      exact Icc_self c
    have hxc : x = c := by
      have : x ∈ connectedComponentIn A x := mem_connectedComponentIn hx
      rw [hKc] at this
      exact this
    have hFc : IsClosed (F \ {c}) := (hF.sdiff).isClosed
    obtain ⟨δ, hδ, hδF⟩ := Metric.isOpen_iff.1 hFc.isOpen_compl c (fun h => h.2 rfl)
    have hnoF : ∀ z, |z - c| < δ → z ≠ c → z ∉ F := by
      intro z hz hzc hzF
      have hzball : z ∈ Metric.ball c δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact hz
      exact hδF hzball ⟨hzF, hzc⟩
    obtain ⟨t', ht'A, ht'ne, ht'δ⟩ := hiso c hcA δ hδ
    have ht'abs := abs_lt.1 ht'δ
    rcases lt_or_gt_of_ne ht'ne with hlt' | hgt'
    · have hfr' : Ioo (c - δ) c ∩ frontier A = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro z ⟨hz, hzf⟩
        exact hnoF z (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]) (ne_of_lt hz.2)
          (hfr hzf)
      have hsub1 := Ioo_subset_of_frontier_eq_empty hfr' ht'A
        ⟨by linarith [ht'abs.1], hlt'⟩
      have hIcc : Icc t' c ⊆ A := by
        intro z hz
        rcases eq_or_lt_of_le hz.2 with hzc | hzc
        · rw [hzc]; exact hcA
        · rcases eq_or_lt_of_le hz.1 with hzt | hzt
          · rw [← hzt]; exact ht'A
          · exact hsub1 ⟨by linarith [ht'abs.1], hzc⟩
      have hsub2 : Icc t' c ⊆ connectedComponentIn A x := by
        rw [hxc]
        exact isPreconnected_Icc.subset_connectedComponentIn ⟨hlt'.le, le_rfl⟩ hIcc
      rw [hKc] at hsub2
      exact ht'ne (hsub2 ⟨le_rfl, hlt'.le⟩)
    · have hfr' : Ioo c (c + δ) ∩ frontier A = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro z ⟨hz, hzf⟩
        exact hnoF z (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]) (ne_of_gt hz.1)
          (hfr hzf)
      have hsub1 := Ioo_subset_of_frontier_eq_empty hfr' ht'A
        ⟨hgt', by linarith [ht'abs.2]⟩
      have hIcc : Icc c t' ⊆ A := by
        intro z hz
        rcases eq_or_lt_of_le hz.1 with hzc | hzc
        · rw [← hzc]; exact hcA
        · rcases eq_or_lt_of_le hz.2 with hzt | hzt
          · rw [hzt]; exact ht'A
          · exact hsub1 ⟨hzc, by linarith [ht'abs.2]⟩
      have hsub2 : Icc c t' ⊆ connectedComponentIn A x := by
        rw [hxc]
        exact isPreconnected_Icc.subset_connectedComponentIn ⟨le_rfl, hgt'.le⟩ hIcc
      rw [hKc] at hsub2
      exact ht'ne.symm (hsub2 ⟨hgt'.le, le_rfl⟩).symm
  have hPfin : P.Finite := by
    refine (hF.prod hF).subset ?_
    rintro p ⟨x, hx, rfl⟩
    exact ⟨hfr (hfrs x hx), hfr (hfre x hx)⟩
  have hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (Icc p.1 p.2) (Icc q.1 q.2) := by
    rintro p ⟨x, hx, rfl⟩ q ⟨x', hx', rfl⟩ hpq
    rw [Set.disjoint_left]
    intro y hy hy'
    apply hpq
    obtain ⟨-, -, hc1⟩ := connectedComponentIn_eq_Icc hA hAb hx
    obtain ⟨-, -, hc2⟩ := connectedComponentIn_eq_Icc hA hAb hx'
    have hy1 : y ∈ connectedComponentIn A x := by rw [hc1]; exact hy
    have hy2 : y ∈ connectedComponentIn A x' := by rw [hc2]; exact hy'
    have := (connectedComponentIn_eq hy1).trans (connectedComponentIn_eq hy2).symm
    rw [this]
  have : Finite ↥P := hPfin.to_subtype
  obtain ⟨N, ⟨eq⟩⟩ := Finite.exists_equiv_fin ↥P
  have hP : ∀ i, ∃ x ∈ A, ((eq.symm i : P) : ℝ × ℝ) =
      (sInf (connectedComponentIn A x), sSup (connectedComponentIn A x)) :=
    fun i => (eq.symm i).2
  refine ⟨N, fun i => ((eq.symm i : P) : ℝ × ℝ).1, fun i => ((eq.symm i : P) : ℝ × ℝ).2,
    fun i => ?_, fun i => ?_, ?_, fun i j hij => ?_⟩
  · obtain ⟨x, hx, hp⟩ := hP i
    change ((eq.symm i : P) : ℝ × ℝ).1 < ((eq.symm i : P) : ℝ × ℝ).2
    rw [hp]
    exact hlt x hx
  · obtain ⟨x, hx, hp⟩ := hP i
    change ((eq.symm i : P) : ℝ × ℝ).1 ∈ frontier A ∧ ((eq.symm i : P) : ℝ × ℝ).2 ∈ frontier A
    rw [hp]
    exact ⟨hfrs x hx, hfre x hx⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨-, -, hc⟩ := connectedComponentIn_eq_Icc hA hAb hy
      let q : P := ⟨(sInf (connectedComponentIn A y), sSup (connectedComponentIn A y)), y, hy, rfl⟩
      refine mem_iUnion.2 ⟨eq q, ?_⟩
      change y ∈ Icc ((eq.symm (eq q) : P) : ℝ × ℝ).1 ((eq.symm (eq q) : P) : ℝ × ℝ).2
      rw [Equiv.symm_apply_apply]
      change y ∈ Icc (sInf (connectedComponentIn A y)) (sSup (connectedComponentIn A y))
      rw [← hc]
      exact mem_connectedComponentIn hy
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      obtain ⟨x, hx, hp⟩ := hP i
      obtain ⟨-, -, hc⟩ := connectedComponentIn_eq_Icc hA hAb hx
      have h1 : y ∈ connectedComponentIn A x := by
        rw [hc]
        change y ∈ Icc ((eq.symm i : P) : ℝ × ℝ).1 ((eq.symm i : P) : ℝ × ℝ).2 at hi
        rw [hp] at hi
        exact hi
      exact connectedComponentIn_subset A x h1
  · exact hdisj _ (eq.symm i).2 _ (eq.symm j).2 (fun h => hij (eq.symm.injective (Subtype.ext h)))


end DifferentialGeometry.Analysis
end
end IntervalDecomposition

section IntervalPartition

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem exists_strictMono_partition_avoiding_finite {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {F : Set ℝ} (hF : F.Finite) :
    ∃ (N : ℕ) (q : ℕ → ℝ), 0 < N ∧ q 0 = a ∧ q N = b ∧
      (∀ i < N, q i < q (i + 1) ∧ q (i + 1) - q i < δ) ∧
      (∀ i, 0 < i → i < N → q i ∉ F) ∧ (∀ i ≤ N, q i ∈ Icc a b) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (b - a) / δ)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  set L := (b - a) / N with hL
  have hLpos : 0 < L := div_pos (by linarith) hNpos
  have hNL : (N : ℝ) * L = b - a := by rw [hL]; field_simp
  have hLδ : L < δ / 2 := by
    rw [hL, div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  have hpick : ∀ i : ℕ, ∃ x ∈ Ioo (a + i * L - L / 4) (a + i * L + L / 4), x ∉ F := fun i =>
    ((Set.Ioo_infinite (by linarith)).sdiff hF).nonempty
  let q : ℕ → ℝ := fun i => if i = 0 then a else if i < N then Classical.choose (hpick i) else b
  have hq0 : q 0 = a := by simp [q]
  have hqN : q N = b := by simp [q, hN0.ne']
  have hqi : ∀ i, 0 < i → i < N → q i ∈ Ioo (a + i * L - L / 4) (a + i * L + L / 4) ∧ q i ∉ F :=
    fun i hi hiN => by
      simp only [q, ite_eq_right hi.ne', ite_eq_left hiN]
      exact Classical.choose_spec (hpick i)
  have hlow : ∀ i ≤ N, a + i * L - L / 4 ≤ q i ∨ i = 0 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact Or.inr rfl
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact Or.inl (hqi i hpos hlt).1.1.le
    · left
      rw [hqN, hNL]
      linarith
  have hup : ∀ i ≤ N, q i ≤ a + i * L + L / 4 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hq0]; simp; linarith
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact (hqi i hpos hlt).1.2.le
    · rw [hqN, hNL]
      linarith
  have hlow' : ∀ i ≤ N, a + i * L - L / 4 ≤ q i ∧ (0 < i → a + i * L - L / 4 < q i ∨ i = N) := by
    intro i hi
    constructor
    · rcases hlow i hi with h | rfl
      · exact h
      · rw [hq0]; simp; linarith
    · intro hpos
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact Or.inl (hqi i hpos hlt).1.1
      · exact Or.inr rfl
  refine ⟨N, q, hN0, hq0, hqN, fun i hi => ?_, fun i hi hiN => (hqi i hi hiN).2, fun i hi => ?_⟩
  · have h1 := hup i hi.le
    have h2 := (hlow' (i + 1) hi).1
    have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h2
    constructor
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rcases (hlow' 1 hi).2 one_pos with h | h
        · rw [hq0]; push_cast at h; linarith
        · have h' : q (0 + 1) = b := by rw [zero_add, h]; exact hqN
          rw [hq0, h']
          exact hab
      · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | heq
        · have h3 := (hqi (i + 1) (Nat.succ_pos _) hlt).1.1
          rw [hcast] at h3
          have h4 := (hqi i hpos hi).1.2
          linarith
        · have h' : q (i + 1) = b := by rw [show i + 1 = N from heq]; exact hqN
          rw [h']
          have h4 := (hqi i hpos hi).1.2
          have : (i : ℝ) + 1 = N := by exact_mod_cast heq
          nlinarith
    · have h3 := hup (i + 1) hi
      rw [hcast] at h3
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hq0]; push_cast at h3; linarith
      · have h4 := (hqi i hpos hi).1.1
        linarith
  · constructor
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hq0]
      · have := (hlow' i hi).1
        have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hpos
        nlinarith
    · have := hup i hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · have hi1 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hlt
        nlinarith
      · rw [hqN]

end DifferentialGeometry.Analysis
end
end IntervalPartition
