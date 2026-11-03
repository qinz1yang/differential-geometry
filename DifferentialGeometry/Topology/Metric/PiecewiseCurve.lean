module

public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.Topology.Metric

private theorem lipschitzWith_of_ordered_dist
    {X : Type*} [MetricSpace X] (K : ℝ≥0) (f : ℝ → X)
    (h : ∀ s t : ℝ, s ≤ t → dist (f s) (f t) ≤ K * (t - s)) :
    LipschitzWith K f := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rcases le_total s t with hst | hts
  · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      using h s t hst
  · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts), dist_comm]
      using h t s hts

private theorem lipschitzWith_glue
    {X : Type*} [MetricSpace X] (K : ℝ≥0) {f g : ℝ → X}
    (hf : LipschitzWith K f) (hg : LipschitzWith K g)
    (c : ℝ) (hc : f c = g c) :
    LipschitzWith K (fun t => if t ≤ c then f t else g t) := by
  have hf' (s t : ℝ) (hst : s ≤ t) : dist (f s) (f t) ≤ K * (t - s) := by
    simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      using hf.dist_le_mul s t
  have hg' (s t : ℝ) (hst : s ≤ t) : dist (g s) (g t) ≤ K * (t - s) := by
    simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      using hg.dist_le_mul s t
  apply lipschitzWith_of_ordered_dist
  intro s t hst
  by_cases ht : t ≤ c
  · simp only [ite_eq_left (hst.trans ht), ite_eq_left ht]
    exact hf' s t hst
  · by_cases hs : s ≤ c
    · simp only [ite_eq_left hs, ite_eq_right ht]
      calc
        dist (f s) (g t) ≤ dist (f s) (f c) + dist (f c) (g t) := dist_triangle _ _ _
        _ = dist (f s) (f c) + dist (g c) (g t) := by rw [hc]
        _ ≤ K * (c - s) + K * (t - c) :=
          add_le_add (hf' s c hs) (hg' c t (le_of_not_ge ht))
        _ = K * (t - s) := by ring
    · simp only [ite_eq_right hs, ite_eq_right ht]
      exact hg' s t hst

theorem exists_glued_mesh_curve
    {X : Type*} [MetricSpace X]
    (K : ℝ≥0) (N : ℕ) (time : ℕ → ℝ) (htime : StrictMono time)
    (node : ℕ → X) (segment : ℕ → ℝ → X) (F : X → ℝ) (err : ℝ)
    (herr : 0 ≤ err) (hzero : F (node 0) = time 0)
    (hleft : ∀ i < N, segment i (time i) = node i)
    (hright : ∀ i < N, segment i (time (i + 1)) = node (i + 1))
    (hlip : ∀ i < N, LipschitzWith K (segment i))
    (hlevel : ∀ i < N, ∀ t ∈ Icc (time i) (time (i + 1)),
      t ≤ F (segment i t) ∧ F (segment i t) ≤ t + err) :
    ∃ curve : ℝ → X, LipschitzWith K curve ∧ curve (time 0) = node 0 ∧
      (∀ i ≤ N, curve (time i) = node i) ∧
      (∀ i < N, EqOn curve (segment i) (Icc (time i) (time (i + 1)))) ∧
      ∀ t ∈ Icc (time 0) (time N), t ≤ F (curve t) ∧ F (curve t) ≤ t + err := by
  classical
  let partialCurve : ℕ → ℝ → X := fun n =>
    Nat.rec (fun _ => node 0)
      (fun i previous t => if t ≤ time i then previous t else segment i t) n
  have hprefix : ∀ n ≤ N, LipschitzWith K (partialCurve n) ∧
      partialCurve n (time n) = node n ∧ partialCurve n (time 0) = node 0 ∧
      (∀ i < n, EqOn (partialCurve n) (segment i) (Icc (time i) (time (i + 1)))) ∧
      ∀ t ∈ Icc (time 0) (time n),
        t ≤ F (partialCurve n t) ∧ F (partialCurve n t) ≤ t + err := by
    intro n
    induction n with
    | zero =>
      intro _hN
      refine ⟨?_, rfl, rfl, ?_, ?_⟩
      · apply LipschitzWith.of_dist_le_mul
        intro s t
        change dist (node 0) (node 0) ≤ K * dist s t
        simpa only [dist_self] using mul_nonneg K.coe_nonneg (dist_nonneg : 0 ≤ dist s t)
      · intro i hi
        exact False.elim (Nat.not_lt_zero i hi)
      · intro t ht
        have heq : t = time 0 := le_antisymm ht.2 ht.1
        change t ≤ F (node 0) ∧ F (node 0) ≤ t + err
        rw [heq, hzero]
        exact ⟨le_rfl, le_add_of_nonneg_right herr⟩
    | succ n ih =>
      intro hn
      have hnlt : n < N := Nat.lt_of_succ_le hn
      obtain ⟨hLip, hend, hstart, hpieces, hlevels⟩ := ih (Nat.le_of_succ_le hn)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change LipschitzWith K (fun t => if t ≤ time n then partialCurve n t else segment n t)
        exact lipschitzWith_glue K hLip (hlip n hnlt) (time n)
          (hend.trans (hleft n hnlt).symm)
      · change (if time (n + 1) ≤ time n then partialCurve n (time (n + 1))
          else segment n (time (n + 1))) = node (n + 1)
        rw [ite_eq_right (not_le.mpr (htime (Nat.lt_succ_self n))), hright n hnlt]
      · change (if time 0 ≤ time n then partialCurve n (time 0) else segment n (time 0)) = node 0
        rw [ite_eq_left (htime.monotone (Nat.zero_le n)), hstart]
      · intro i hi t ht
        by_cases hin : i < n
        · change (if t ≤ time n then partialCurve n t else segment n t) = segment i t
          rw [ite_eq_left (ht.2.trans (htime.monotone (Nat.succ_le_of_lt hin)))]
          exact hpieces i hin ht
        · have heq : i = n := by omega
          subst i
          change (if t ≤ time n then partialCurve n t else segment n t) = segment n t
          by_cases htleft : t ≤ time n
          · have heq : t = time n := le_antisymm htleft ht.1
            rw [heq, ite_eq_left le_rfl, hend, hleft n hnlt]
          · rw [ite_eq_right htleft]
      · intro t ht
        change t ≤ F (if t ≤ time n then partialCurve n t else segment n t) ∧
          F (if t ≤ time n then partialCurve n t else segment n t) ≤ t + err
        by_cases htn : t ≤ time n
        · simp only [ite_eq_left htn]
          exact hlevels t ⟨ht.1, htn⟩
        · simp only [ite_eq_right htn]
          exact hlevel n hnlt t ⟨le_of_not_ge htn, ht.2⟩
  obtain ⟨hLip, hend, hstart, hpieces, hlevels⟩ := hprefix N le_rfl
  refine ⟨partialCurve N, hLip, hstart, ?_, hpieces, hlevels⟩
  intro i hi
  rcases eq_or_lt_of_le hi with rfl | hi
  · exact hend
  · exact (hpieces i hi ⟨le_rfl, htime.monotone (Nat.le_succ i)⟩).trans (hleft i hi)

end DifferentialGeometry.Topology.Metric
