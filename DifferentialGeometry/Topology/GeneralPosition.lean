module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.Normed.Affine.AffineSubspace

@[expose] public section

open Set Topology Metric

namespace DifferentialGeometry.Topology

private theorem interior_affineSpan_finset_eq_empty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Finset E}
    (hs : s.card ≤ Module.finrank ℝ E) :
    interior (affineSpan ℝ (s : Set E) : Set E) = ∅ := by
  classical
  rcases s.eq_empty_or_nonempty with h0 | hpos
  · subst h0
    simp
  apply AffineSubspace.interior_eq_empty
  intro htop
  have hdir := congrArg AffineSubspace.direction htop
  rw [direction_affineSpan, AffineSubspace.direction_top] at hdir
  have hfin := congrArg (fun S : Submodule ℝ E => Module.finrank ℝ S) hdir
  simp only [finrank_top] at hfin
  have hposcard : 0 < s.card := Finset.card_pos.mpr hpos
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by omega⟩
  have hle := finrank_vectorSpan_image_finset_le ℝ (id : E → E) s hn
  rw [Finset.image_id] at hle
  omega

theorem exists_generic_polygonal_path_of_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {K O₀ O₁ : Set E} (hK : IsClosed K) (hO₀ : IsOpen O₀)
    (hO₁ : IsOpen O₁) {p q : E} (hp : p ∈ O₀) (hq : q ∈ O₁) (hpq : JoinedIn Kᶜ p q)
    (F : Finset E) {H : Set (Set E)} (hH : H.Finite) (hHc : ∀ B ∈ H, IsClosed B)
    (hHi : ∀ B ∈ H, interior B = ∅) :
    ∃ (N : ℕ) (w : ℕ → E), 0 < N ∧ w 0 ∈ O₀ ∧ w N ∈ O₁ ∧
      (∀ k < N, segment ℝ (w k) (w (k + 1)) ⊆ Kᶜ) ∧
      (∀ k ≤ N, ∀ B ∈ H, w k ∉ B) ∧
      ∀ k ≤ N, ∀ s : Finset E, s ⊆ F ∪ (Finset.range k).image w →
        s.card ≤ Module.finrank ℝ E → w k ∉ affineSpan ℝ (s : Set E) := by
  classical
  set γ := hpq.somePath with hγdef
  have hγ : ∀ t, γ t ∈ Kᶜ := hpq.somePath_mem
  have hrange : IsCompact (range γ) := isCompact_range γ.continuous
  obtain ⟨ε, hε, hεsub⟩ :=
    hrange.exists_cthickening_subset_open hK.isOpen_compl (range_subset_iff.mpr hγ)
  obtain ⟨δ, hδ, hδγ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set y : ℕ → E := fun k => γ (projIcc 0 1 zero_le_one ((k : ℝ) / N)) with hydef
  have hy0 : y 0 = p := by
    simp only [hydef, Nat.cast_zero, zero_div]
    rw [projIcc_left]
    exact γ.source
  have hyN : y N = q := by
    simp only [hydef]
    rw [div_self hNr.ne', projIcc_right]
    exact γ.target
  have hyk : ∀ k < N, dist (y k) (y (k + 1)) < ε / 3 := by
    intro k hk
    apply hδγ
    have hk1 : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast hk.le)⟩
    have hk2 : ((k + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast hk)⟩
    rw [projIcc_of_mem _ hk1, projIcc_of_mem _ hk2, Subtype.dist_eq]
    change dist ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) < δ
    rw [Real.dist_eq, Nat.cast_add, Nat.cast_one, ← sub_div, abs_div, abs_of_pos hNr]
    have : |(k : ℝ) - (k + 1)| = 1 := by
      rw [show (k : ℝ) - (k + 1) = -1 by ring, abs_neg, abs_one]
    rw [this]
    rw [div_lt_iff₀ hNr]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have hchoose : ∀ (G : Finset E) (O : Set E), IsOpen O → O.Nonempty →
      ∃ x ∈ O, (∀ B ∈ H, x ∉ B) ∧
        ∀ s : Finset E, s ⊆ G → s.card ≤ Module.finrank ℝ E →
          x ∉ affineSpan ℝ (s : Set E) := by
    intro G O hO hne
    set S := H ∪ ((G.powerset.filter fun s : Finset E => s.card ≤ Module.finrank ℝ E).image
      fun s : Finset E => (affineSpan ℝ (↑s : Set E) : Set E) : Set (Set E)) with hS
    have hSf : S.Finite := hH.union (Finset.finite_toSet _)
    have hSc : ∀ B ∈ S, IsClosed B := by
      rintro B (hB | hB)
      · exact hHc B hB
      · obtain ⟨s, -, rfl⟩ := Finset.mem_coe.mp hB |> Finset.mem_image.mp
        exact AffineSubspace.closed_of_finiteDimensional _
    have hSi : ∀ B ∈ S, interior B = ∅ := by
      rintro B (hB | hB)
      · exact hHi B hB
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_coe.mp hB |> Finset.mem_image.mp
        exact interior_affineSpan_finset_eq_empty (Finset.mem_filter.mp hs).2
    have hZ : interior (⋃₀ S) = ∅ := by
      have hScU : IsClosed (⋃₀ S) := hSf.isClosed_sUnion hSc
      have hnow : IsNowhereDense (⋃₀ S) := by
        let _ : Finite S := hSf.to_subtype
        have := IsNowhereDense.iUnion (f := fun B : S => (B : Set E)) (fun B => by
          rw [IsClosed.isNowhereDense_iff (hSc B B.2)]
          exact hSi B B.2)
        simpa [Set.sUnion_eq_iUnion] using this
      rwa [IsNowhereDense, hScU.closure_eq] at hnow
    by_contra hno
    obtain ⟨x, hx⟩ := hne
    have hnot : ∀ y ∈ O, ∃ B ∈ S, y ∈ B := by
      intro y hy
      by_contra h
      apply hno
      refine ⟨y, hy, ?_, ?_⟩
      · intro B hB hyB
        exact h ⟨B, Or.inl hB, hyB⟩
      · intro s hs hcard hys
        refine h ⟨affineSpan ℝ (s : Set E), Or.inr ?_, hys⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, hcard⟩, rfl⟩)
    have hsub : O ⊆ ⋃₀ S := fun y hy => by
      obtain ⟨B, hB, hyB⟩ := hnot y hy
      exact ⟨B, hB, hyB⟩
    have hxint : x ∈ interior (⋃₀ S) := interior_maximal hsub hO hx
    rw [hZ] at hxint
    exact hxint
  have hrec : ∀ m ≤ N, ∃ w : ℕ → E, ∀ k ≤ m,
      w k ∈ ball (y k) (ε / 3) ∧ (k = 0 → w k ∈ O₀) ∧
      (k = N → w k ∈ O₁) ∧ (∀ B ∈ H, w k ∉ B) ∧
      ∀ s : Finset E, s ⊆ F ∪ (Finset.range k).image w →
        s.card ≤ Module.finrank ℝ E → w k ∉ affineSpan ℝ (s : Set E) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨x, ⟨hxb, hxO⟩, hxB, hxs⟩ := hchoose F (ball (y 0) (ε / 3) ∩ O₀)
        (isOpen_ball.inter hO₀) ⟨p, by rw [← hy0]; exact mem_ball_self (by positivity), hp⟩
      refine ⟨fun _ => x, fun k hk => ?_⟩
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      refine ⟨hxb, fun _ => hxO, fun h => absurd h hN0.ne, hxB, fun s hs hcard => ?_⟩
      exact hxs s (by simpa using hs) hcard
    | succ m ih =>
      intro hm
      obtain ⟨w, hw⟩ := ih (by omega)
      set O := ball (y (m + 1)) (ε / 3) ∩ (if m + 1 = N then O₁ else univ) with hOdef
      have hOo : IsOpen O := isOpen_ball.inter (by split_ifs; exacts [hO₁, isOpen_univ])
      have hOne : O.Nonempty := by
        refine ⟨y (m + 1), mem_ball_self (by positivity), ?_⟩
        split_ifs with h
        · rw [h, hyN]
          exact hq
        · exact mem_univ _
      obtain ⟨x, ⟨hxb, hxO⟩, hxB, hxs⟩ :=
        hchoose (F ∪ (Finset.range (m + 1)).image w) O hOo hOne
      refine ⟨Function.update w (m + 1) x, fun k hk => ?_⟩
      have himg : ∀ j ≤ m + 1, (Finset.range j).image (Function.update w (m + 1) x) =
          (Finset.range j).image w := by
        intro j hj
        refine Finset.image_congr fun i hi => ?_
        have : i ≠ m + 1 := by
          have := Finset.mem_range.mp hi
          omega
        exact Function.update_of_ne this _ _
      rcases (Nat.lt_or_eq_of_le hk) with hk' | hk'
      · have hkm : k ≤ m := by omega
        have hne : k ≠ m + 1 := by omega
        rw [Function.update_of_ne hne, himg k (by omega)]
        exact hw k hkm
      · subst hk'
        rw [Function.update_self, himg (m + 1) le_rfl]
        refine ⟨hxb, fun h => absurd h (Nat.succ_ne_zero m), fun h => ?_, hxB, hxs⟩
        rw [ite_eq_left h] at hxO
        exact hxO
  obtain ⟨w, hw⟩ := hrec N le_rfl
  refine ⟨N, w, hN0, (hw 0 (Nat.zero_le _)).2.1 rfl, (hw N le_rfl).2.2.1 rfl, ?_,
    fun k hk => (hw k hk).2.2.2.1, fun k hk => (hw k hk).2.2.2.2⟩
  intro k hk
  have h1 := (hw k hk.le).1
  have h2 := (hw (k + 1) hk).1
  have h3 := hyk k hk
  have hsub : segment ℝ (w k) (w (k + 1)) ⊆ ball (y k) ε := by
    refine (convex_ball (y k) ε).segment_subset ?_ ?_
    · exact ball_subset_ball (by linarith) h1
    · rw [mem_ball] at h2 ⊢
      have := dist_triangle (w (k + 1)) (y (k + 1)) (y k)
      rw [dist_comm (y (k + 1))] at this
      linarith
  intro z hz
  apply hεsub
  exact mem_cthickening_of_dist_le z (y k) ε _ ⟨_, rfl⟩ (le_of_lt (hsub hz))

private theorem disjoint_segment_of_notMem_affineSpan {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v e₁ e₂ : E}
    (hu : u ∉ affineSpan ℝ ({e₁, e₂} : Set E))
    (hv : v ∉ affineSpan ℝ ({u, e₁, e₂} : Set E)) :
    Disjoint (segment ℝ u v) (segment ℝ e₁ e₂) := by
  refine Set.disjoint_left.mpr fun x hxuv hxe => ?_
  have hxA : x ∈ affineSpan ℝ ({e₁, e₂} : Set E) :=
    convexHull_subset_affineSpan _ (by rw [convexHull_pair]; exact hxe)
  rw [segment_eq_image'] at hxuv
  obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := hxuv
  rcases ht0.lt_or_eq with htpos | htz
  · apply hv
    have hsub : affineSpan ℝ ({e₁, e₂} : Set E) ≤ affineSpan ℝ ({u, e₁, e₂} : Set E) :=
      affineSpan_mono ℝ (subset_insert _ _)
    have huA : u ∈ affineSpan ℝ ({u, e₁, e₂} : Set E) :=
      mem_affineSpan ℝ (mem_insert _ _)
    have hv' : v = AffineMap.lineMap u (u + t • (v - u)) (1 / t) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul, one_div,
        inv_mul_cancel₀ htpos.ne', one_smul]
      abel
    rw [hv']
    exact AffineMap.lineMap_mem _ huA (hsub hxA)
  · subst htz
    simp only [zero_smul, add_zero] at hxA
    exact hu hxA

private theorem inter_segment_subset_of_notMem_affineSpan {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b c : E}
    (hc : c ∉ affineSpan ℝ ({a, b} : Set E)) : segment ℝ a b ∩ segment ℝ b c ⊆ {b} := by
  rintro x ⟨hxab, hxbc⟩
  rw [segment_eq_image'] at hxbc
  obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := hxbc
  rcases ht0.lt_or_eq with htpos | htz
  · exfalso
    apply hc
    have hxA : b + t • (c - b) ∈ affineSpan ℝ ({a, b} : Set E) :=
      convexHull_subset_affineSpan _ (by rw [convexHull_pair]; exact hxab)
    have hbA : b ∈ affineSpan ℝ ({a, b} : Set E) := mem_affineSpan ℝ (mem_insert_of_mem _ rfl)
    have hc' : c = AffineMap.lineMap b (b + t • (c - b)) (1 / t) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul, one_div,
        inv_mul_cancel₀ htpos.ne', one_smul]
      abel
    rw [hc']
    exact AffineMap.lineMap_mem _ hbA hxA
  · subst htz
    simp

theorem generic_polygonal_path_facts_of_three_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {w : ℕ → E} {N m : ℕ} {F : Finset E} (hm : 3 ≤ m)
    (hgen : ∀ k ≤ N, ∀ s : Finset E, s ⊆ F ∪ (Finset.range k).image w → s.card ≤ m →
      w k ∉ affineSpan ℝ (s : Set E)) :
    (∀ k < N, ∀ e₁ ∈ F, ∀ e₂ ∈ F,
      Disjoint (segment ℝ (w k) (w (k + 1))) (segment ℝ e₁ e₂)) ∧
    (∀ i k, k < N → i + 1 < k →
      Disjoint (segment ℝ (w i) (w (i + 1))) (segment ℝ (w k) (w (k + 1)))) ∧
    (∀ k, k + 1 < N →
      segment ℝ (w k) (w (k + 1)) ∩ segment ℝ (w (k + 1)) (w (k + 2)) ⊆ {w (k + 1)}) ∧
    (∀ k, 0 < k → k < N → w (k + 1) ∉ affineSpan ℝ ({w (k - 1), w k} : Set E)) := by
  classical
  have hmem : ∀ i k, i < k → w i ∈ F ∪ (Finset.range k).image w := fun i k hik =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hik, rfl⟩)
  refine ⟨fun k hk e₁ he₁ e₂ he₂ => ?_, fun i k hk hik => ?_, fun k hk => ?_,
    fun k hk0 hk => ?_⟩
  · refine disjoint_segment_of_notMem_affineSpan ?_ ?_
    · have := hgen k hk.le {e₁, e₂} (by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact Finset.mem_union_left _ he₁
        · rw [Finset.mem_singleton.mp he]
          exact Finset.mem_union_left _ he₂) (le_trans Finset.card_le_two (by omega : (2 : ℕ) ≤ m))
      simpa using this
    · have := hgen (k + 1) hk {w k, e₁, e₂} (by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hmem k (k + 1) (Nat.lt_succ_self k)
        rcases Finset.mem_insert.mp he with rfl | he
        · exact Finset.mem_union_left _ he₁
        · rw [Finset.mem_singleton.mp he]
          exact Finset.mem_union_left _ he₂) (le_trans Finset.card_le_three (by omega : (3 : ℕ) ≤ m))
      simpa using this
  · refine (disjoint_segment_of_notMem_affineSpan ?_ ?_).symm
    · have := hgen k hk.le {w i, w (i + 1)} (by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hmem i k (by omega)
        · rw [Finset.mem_singleton.mp he]
          exact hmem (i + 1) k hik) (le_trans Finset.card_le_two (by omega : (2 : ℕ) ≤ m))
      simpa using this
    · have := hgen (k + 1) hk {w k, w i, w (i + 1)} (by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hmem k (k + 1) (Nat.lt_succ_self k)
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hmem i (k + 1) (by omega)
        · rw [Finset.mem_singleton.mp he]
          exact hmem (i + 1) (k + 1) (by omega)) (le_trans Finset.card_le_three (by omega : (3 : ℕ) ≤ m))
      simpa using this
  · refine inter_segment_subset_of_notMem_affineSpan ?_
    have := hgen (k + 2) hk {w k, w (k + 1)} (by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hmem k (k + 2) (by omega)
      · rw [Finset.mem_singleton.mp he]
        exact hmem (k + 1) (k + 2) (by omega)) (le_trans Finset.card_le_two (by omega : (2 : ℕ) ≤ m))
    simpa using this
  · have := hgen (k + 1) hk {w (k - 1), w k} (by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hmem (k - 1) (k + 1) (by omega)
      · rw [Finset.mem_singleton.mp he]
        exact hmem k (k + 1) (by omega)) (le_trans Finset.card_le_two (by omega : (2 : ℕ) ≤ m))
    simpa using this

end DifferentialGeometry.Topology
