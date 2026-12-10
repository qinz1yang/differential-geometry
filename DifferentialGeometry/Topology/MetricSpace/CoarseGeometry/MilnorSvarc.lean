module

public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import DifferentialGeometry.Topology.MetricSpace.CoarseGeometry.QuasiIsometricEmbedding
public import DifferentialGeometry.Topology.MetricSpace.CoarseGeometry.UniformContinuity

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology.CoarseGeometry.MetricSpace

open Set Filter
open scoped _root_.Topology

theorem exists_isQuasiIsometry_orbitMap_of_cocompact
    {X Γ : Type*} [MetricSpace X] [ProperSpace X] [GeodesicSpace X]
    [Group Γ] [MulAction Γ X] [IsIsometricSMul Γ X]
    (hproper : ∀ x : X, ∀ K : Set X, IsCompact K → {γ : Γ | γ • x ∈ K}.Finite)
    (x₀ : X) (D : ℝ) (hD : ∀ x : X, ∃ γ : Γ, dist x (γ • x₀) ≤ D) :
    ∃ (S : Set Γ) (_ : S.Finite) (hS : Subgroup.closure S = ⊤),
      letI := (Group.Generators.ofSet hS).normedGroup
      IsQuasiIsometricEmbedding (2 * D + 1) 3 (fun γ : Γ => γ • x₀) ∧
        ∀ x : X, ∃ γ : Γ, dist x (γ • x₀) ≤ D := by
  classical
  let B : ℝ := 2 * D + 1
  let S : Set Γ := {γ | dist x₀ (γ • x₀) ≤ B}
  have hDnn : 0 ≤ D := by
    obtain ⟨γ, hγ⟩ := hD x₀
    exact dist_nonneg.trans hγ
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    linarith
  have hBnn : 0 ≤ B := zero_le_one.trans hB1
  have hmem_one : (1 : Γ) ∈ S := by
    dsimp only [S]
    simpa using hBnn
  have hSfin : S.Finite := by
    have h := hproper x₀ (Metric.closedBall x₀ B) (isCompact_closedBall x₀ B)
    simpa [S, Metric.mem_closedBall, dist_comm] using h
  have hexists_word : ∀ γ : Γ,
      ∃ l : List Γ, (∀ x ∈ l, x ∈ S) ∧ l.prod = γ ∧
        l.length = Nat.ceil (dist x₀ (γ • x₀)) + 2 := by
    intro γ
    by_cases hy : γ • x₀ = x₀
    · have hγS : γ ∈ S := by
        change dist x₀ (γ • x₀) ≤ B
        rw [hy]
        exact (dist_self x₀).le.trans hBnn
      refine ⟨[γ, 1], ?_, by simp, by simp [hy]⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hγS
      · exact hmem_one
    · let y : X := γ • x₀
      let T : ℝ := dist x₀ y
      have hTpos : 0 < T := by
        dsimp only [T, y]
        exact dist_pos.mpr (Ne.symm hy)
      let n : ℕ := Nat.ceil T
      have hnpos : 0 < n := Nat.ceil_pos.mpr hTpos
      have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
      have hTn : T ≤ (n : ℝ) := Nat.le_ceil T
      obtain ⟨p, hp0, hpT, hpdist⟩ :=
        GeodesicSpace.exists_geodesic (x := x₀) (y := y) (Ne.symm hy)
      let g : ℕ → Γ := fun i => Classical.choose (hD (p ((i : ℝ) / n * T)))
      have hg : ∀ i : ℕ, dist (p ((i : ℝ) / n * T)) (g i • x₀) ≤ D :=
        fun i => Classical.choose_spec (hD (p ((i : ℝ) / n * T)))
      let s : ℕ → Γ := fun i => (g i)⁻¹ * g (i + 1)
      have hstep : ∀ i : ℕ, i < n →
          dist (p ((i : ℝ) / n * T)) (p (((i + 1 : ℕ) : ℝ) / n * T)) ≤ 1 := by
        intro i _
        rw [hpdist]
        have hcalc : (i : ℝ) / n * T - ((i + 1 : ℕ) : ℝ) / n * T = -(T / n) := by
          push_cast
          field_simp [hnR.ne']
          ring
        rw [hcalc, abs_neg, abs_of_nonneg (div_nonneg hTpos.le hnR.le), div_le_one hnR]
        exact hTn
      have hs : ∀ i : ℕ, i < n → s i ∈ S := by
        intro i hi
        dsimp only [S]
        have hgi : dist (g i • x₀) (p ((i : ℝ) / n * T)) ≤ D := by
          simpa [dist_comm] using hg i
        have hgi1 := hg (i + 1)
        have hstepi := hstep i hi
        have hdist : dist (g i • x₀) (g (i + 1) • x₀) ≤ B := by
          calc dist (g i • x₀) (g (i + 1) • x₀)
              ≤ dist (g i • x₀) (p ((i : ℝ) / n * T)) +
                  dist (p ((i : ℝ) / n * T)) (p (((i + 1 : ℕ) : ℝ) / n * T)) +
                  dist (p (((i + 1 : ℕ) : ℝ) / n * T)) (g (i + 1) • x₀) :=
                dist_triangle4 _ _ _ _
            _ ≤ D + 1 + D := by linarith
            _ = B := by dsimp only [B]; ring
        have hdist' : dist x₀ ((g i)⁻¹ • (g (i + 1) • x₀)) ≤ B := by
          rw [← dist_smul (g i) x₀ ((g i)⁻¹ • (g (i + 1) • x₀))]
          simpa [smul_smul] using hdist
        simpa [s, mul_smul] using hdist'
      have hg0 : g 0 ∈ S := by
        dsimp only [S]
        have h0 := hg 0
        have hp0' : p (((0 : ℕ) : ℝ) / n * T) = x₀ := by simpa using hp0
        rw [hp0'] at h0
        have hDle : D ≤ B := by dsimp only [B]; linarith
        exact h0.trans hDle
      let sfin : Γ := (g n)⁻¹ * γ
      have hsfinal : sfin ∈ S := by
        dsimp only [S]
        have hn_eq : p ((n : ℝ) / n * T) = y := by
          rw [div_self hnR.ne', one_mul]
          exact hpT
        have hnD := hg n
        rw [hn_eq] at hnD
        have hdist : dist (g n • x₀) y ≤ D := by simpa [dist_comm] using hnD
        have hdist' : dist x₀ ((g n)⁻¹ • y) ≤ D := by
          rw [← dist_smul (g n) x₀ ((g n)⁻¹ • y)]
          simpa [smul_smul] using hdist
        have hDle : D ≤ B := by dsimp only [B]; linarith
        simpa [sfin, mul_smul] using hdist'.trans hDle
      have hprod : ((List.range n).map s).prod = (g 0)⁻¹ * g n := by
        induction n with
        | zero => simp [s]
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.prod_append, ih]
          simp [s]
      have hγeq : g 0 * ((List.range n).map s).prod * sfin = γ := by
        rw [hprod]
        simp [sfin]
      let l : List Γ := [g 0] ++ (List.range n).map s ++ [sfin]
      refine ⟨l, ?_, ?_, ?_⟩
      · intro x hx
        simp only [l, List.mem_append, List.mem_cons, List.mem_map,
          List.mem_range, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | ⟨i, hi, rfl⟩) | rfl
        · exact hg0
        · exact hs i hi
        · exact hsfinal
      · simp only [l, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
        exact hγeq
      · simp [l]
        rfl
  have hlist_mem : ∀ l : List Γ, (∀ x ∈ l, x ∈ S) →
      l.prod ∈ Subgroup.closure S := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hl
      have ha : a ∈ Subgroup.closure S := Subgroup.subset_closure (hl a (by simp))
      have ht : t.prod ∈ Subgroup.closure S := ih (fun x hx => hl x (by simp [hx]))
      simpa using Subgroup.mul_mem (Subgroup.closure S) ha ht
  have hgen : Subgroup.closure S = ⊤ := by
    rw [eq_top_iff]
    intro γ _
    obtain ⟨l, hl, hprod, -⟩ := hexists_word γ
    rw [← hprod]
    exact hlist_mem l hl
  let P : Group.Generators Γ S := Group.Generators.ofSet hgen
  have hword_le_of_list : ∀ l : List Γ, (∀ x ∈ l, x ∈ S) → P.wordLength l.prod ≤ l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hl
      have haS : a ∈ S := hl a (by simp)
      have ht : ∀ x ∈ t, x ∈ S := fun x hx => hl x (by simp [hx])
      have ha : P.wordLength a ≤ 1 := by
        rw [Group.Generators.wordLength_le_iff]
        refine ⟨[(⟨a, haS⟩, true)], by simp, ?_⟩
        simp only [Group.Generators.wordProd_singleton]
        rfl
      have hmul := P.wordLength_mul_le (g := a) (h := t.prod)
      have htle := ih ht
      calc P.wordLength (a :: t).prod = P.wordLength (a * t.prod) := rfl
        _ ≤ P.wordLength a + P.wordLength t.prod := hmul
        _ ≤ 1 + t.length := add_le_add ha htle
        _ = (a :: t).length := by rw [List.length_cons, Nat.add_comm]
  have hword_bound : ∀ δ : Γ, P.wordLength δ ≤ Nat.ceil (dist x₀ (δ • x₀)) + 2 := by
    intro δ
    obtain ⟨l, hl, hprod, hlen⟩ := hexists_word δ
    have hle := hword_le_of_list l hl
    rw [hprod, hlen] at hle
    exact hle
  have hdisp_gen : ∀ a : S, dist x₀ ((a : Γ) • x₀) ≤ B := fun a => a.property
  have hdisp_inv : ∀ a : S, dist x₀ (((a : Γ)⁻¹) • x₀) ≤ B := by
    intro a
    have h := hdisp_gen a
    have hinv : dist x₀ (((a : Γ)⁻¹) • x₀) = dist ((a : Γ) • x₀) x₀ := by
      rw [← dist_smul (a : Γ) x₀ (((a : Γ)⁻¹) • x₀)]
      simp [smul_smul]
    rw [hinv, dist_comm]
    exact h
  have hword_disp : ∀ l : List (S × Bool), dist x₀ ((P.wordProd l) • x₀) ≤ B * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons p t ih =>
      rcases p with ⟨a, b⟩
      have hfirst : dist x₀ ((cond b (a : Γ) ((a : Γ)⁻¹)) • x₀) ≤ B := by
        cases b with
        | false =>
          dsimp only [cond, Bool.false_eq_true]
          exact hdisp_inv a
        | true => simpa using hdisp_gen a
      have hsecond : dist ((cond b (a : Γ) ((a : Γ)⁻¹)) • x₀)
          (((cond b (a : Γ) ((a : Γ)⁻¹)) * P.wordProd t) • x₀) =
          dist x₀ ((P.wordProd t) • x₀) := by
        rw [mul_smul]
        exact dist_smul _ _ _
      calc dist x₀ ((P.wordProd ((a, b) :: t)) • x₀)
          ≤ dist x₀ ((cond b (a : Γ) ((a : Γ)⁻¹)) • x₀) +
              dist ((cond b (a : Γ) ((a : Γ)⁻¹)) • x₀)
                (((cond b (a : Γ) ((a : Γ)⁻¹)) * P.wordProd t) • x₀) := by
            rw [Group.Generators.wordProd_cons]
            exact dist_triangle _ _ _
        _ ≤ B + B * t.length := by
            rw [hsecond]
            linarith
        _ = B * (((a, b) :: t).length : ℝ) := by simp; ring
  have hdispδ : ∀ δ : Γ, dist x₀ (δ • x₀) ≤ B * (P.wordLength δ : ℝ) := by
    intro δ
    obtain ⟨l, hgeo, hprod⟩ := P.exists_isGeodesic δ
    calc dist x₀ (δ • x₀) = dist x₀ ((P.wordProd l) • x₀) := by rw [hprod]
      _ ≤ B * l.length := hword_disp l
      _ = B * (P.wordLength δ : ℝ) := by
        have hlen : l.length = P.wordLength δ := by rw [← hgeo.eq, hprod]
        rw [hlen]
  let : NormedGroup Γ := (Group.Generators.ofSet hgen).normedGroup
  have hdist1 : ∀ δ : Γ, dist (1 : Γ) δ = (P.wordLength δ : ℝ) := by
    intro δ
    rw [dist_eq_norm_inv_mul]
    change (P.wordLength (1⁻¹ * δ) : ℝ) = (P.wordLength δ : ℝ)
    simp
  have hword_orbit : ∀ δ : Γ, dist (1 : Γ) δ ≤ dist x₀ (δ • x₀) + 3 := by
    intro δ
    rw [hdist1]
    have h := hword_bound δ
    have hceil : (Nat.ceil (dist x₀ (δ • x₀)) : ℝ) < dist x₀ (δ • x₀) + 1 :=
      Nat.ceil_lt_add_one dist_nonneg
    have hcast : (P.wordLength δ : ℝ) ≤ (Nat.ceil (dist x₀ (δ • x₀)) + 2 : ℕ) := by
      exact_mod_cast h
    push_cast at hcast
    linarith
  have horbit_eq : ∀ γ γ' : Γ,
      dist (γ • x₀) (γ' • x₀) = dist x₀ ((γ⁻¹ * γ') • x₀) := by
    intro γ γ'
    simpa [smul_smul] using (dist_smul γ x₀ ((γ⁻¹ * γ') • x₀))
  have hdistΓ_eq : ∀ γ γ' : Γ, dist γ γ' = dist (1 : Γ) (γ⁻¹ * γ') := by
    intro γ γ'
    rw [dist_eq_norm_inv_mul, dist_eq_norm_inv_mul]
    simp only [inv_one, one_mul]
  refine ⟨S, hSfin, hgen, ?_⟩
  refine ⟨⟨hB1, by norm_num, ?_, ?_⟩, fun x => hD x⟩
  · intro γ γ'
    rw [horbit_eq, hdistΓ_eq, hdist1]
    linarith [hdispδ (γ⁻¹ * γ')]
  · intro γ γ'
    have h := hword_orbit (γ⁻¹ * γ')
    have hBinv : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1
    have hBinv0 : 0 ≤ B⁻¹ := inv_nonneg.mpr hBnn
    have hle : B⁻¹ * dist (1 : Γ) (γ⁻¹ * γ') ≤ dist (1 : Γ) (γ⁻¹ * γ') := by
      calc B⁻¹ * dist (1 : Γ) (γ⁻¹ * γ') ≤ 1 * dist (1 : Γ) (γ⁻¹ * γ') :=
            mul_le_mul_of_nonneg_right hBinv dist_nonneg
        _ = dist (1 : Γ) (γ⁻¹ * γ') := one_mul _
    rw [horbit_eq, hdistΓ_eq]
    linarith

end DifferentialGeometry.Topology.CoarseGeometry.MetricSpace
