/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import DifferentialGeometry.Topology.PiecewiseLinear.AdmissibleVertexMapVocabulary
public import DifferentialGeometry.Topology.PiecewiseLinear.ArrangementGeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.FreeGermVocabulary
public import DifferentialGeometry.Topology.PiecewiseLinear.GluedDoublePointFaces
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSingularLocalTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.WallChartTransition
public import DifferentialGeometry.Topology.PiecewiseLinear.WallSystemCellTopology

@[expose] public section

section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dimH_iUnion_lt_of_finite {X ι : Type*} [EMetricSpace X] [Finite ι] {s : ι → Set X}
    {c : ENNReal} (hc : 0 < c) (hs : ∀ i, dimH (s i) < c) : dimH (⋃ i, s i) < c := by
  cases nonempty_fintype ι
  rw [dimH_iUnion]
  exact lt_of_le_of_lt
    (iSup_le fun i => Finset.le_sup (f := fun i => dimH (s i)) (Finset.mem_univ i))
    ((Finset.sup_lt_iff (lt_of_le_of_lt bot_le hc)).mpr fun i _ => hs i)

theorem dimH_biUnion_inter_lt {X κ : Type*} [EMetricSpace X] {K : Set κ} (hK : K.Finite)
    (B : κ → Set X) (L : Set X) {c : ENNReal} (hc : 0 < c)
    (hB : ∀ k ∈ K, dimH (B k ∩ L) < c) : dimH ((⋃ k ∈ K, B k) ∩ L) < c := by
  have : Finite K := hK.to_subtype
  rw [iUnion₂_inter, biUnion_eq_iUnion]
  exact dimH_iUnion_lt_of_finite hc fun k => hB k k.2

theorem exists_dimH_inter_lt_forall_of_finite {X κ : Type*} [EMetricSpace X] {K : Set κ}
    (hK : K.Finite) (L : Set X) {c : ENNReal} (hc : 0 < c) (P : κ → X → Prop)
    (h : ∀ k ∈ K, ∃ B : Set X, dimH (B ∩ L) < c ∧ ∀ x ∈ L, x ∉ B → P k x) :
    ∃ B : Set X, dimH (B ∩ L) < c ∧ ∀ x ∈ L, x ∉ B → ∀ k ∈ K, P k x := by
  choose! B hB hP using h
  refine ⟨⋃ k ∈ K, B k, dimH_biUnion_inter_lt hK B L hc hB, fun x hx hxB k hk => ?_⟩
  exact hP k hk x hx fun hxk => hxB (mem_biUnion hk hxk)

theorem dimH_inter_lt_of_finrank_direction_lt [FiniteDimensional ℝ E]
    {L A : AffineSubspace ℝ E}
    (h : Module.finrank ℝ A.direction < Module.finrank ℝ L.direction) :
    dimH ((A : Set E) ∩ L) < Module.finrank ℝ L.direction := by
  rcases (A : Set E).eq_empty_or_nonempty with hA | hA
  · rw [hA, empty_inter, dimH_empty]
    exact_mod_cast (Nat.zero_le _).trans_lt h
  · calc dimH ((A : Set E) ∩ L) ≤ dimH (A : Set E) := dimH_mono inter_subset_left
      _ = Module.finrank ℝ (vectorSpan ℝ (A : Set E)) :=
        Real.Convex.dimH_eq_finrank_vectorSpan A.convex hA
      _ < Module.finrank ℝ L.direction := by
        rw [← AffineSubspace.direction_eq_vectorSpan]
        exact_mod_cast h

theorem dimH_inter_lt_of_not_le [FiniteDimensional ℝ E] {L A : AffineSubspace ℝ E}
    (hL : 0 < Module.finrank ℝ L.direction) (h : ¬L ≤ A) :
    dimH ((A : Set E) ∩ L) < Module.finrank ℝ L.direction := by
  have hrank : Module.finrank ℝ (A ⊓ L).direction < Module.finrank ℝ L.direction := by
    rcases (((A ⊓ L : AffineSubspace ℝ E)) : Set E).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · rw [(AffineSubspace.coe_eq_bot_iff _).mp he, AffineSubspace.direction_bot, finrank_bot]
      exact hL
    · rw [AffineSubspace.direction_inf_of_mem_inf hp]
      refine lt_of_le_of_ne (Submodule.finrank_mono inf_le_right) fun heq => h ?_
      have hdir : A.direction ⊓ L.direction = L.direction :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right heq
      have hle : L.direction ≤ A.direction := by
        rw [← hdir]
        exact inf_le_left
      obtain ⟨hpA, hpL⟩ := (AffineSubspace.mem_inf_iff p A L).mp hp
      intro q hq
      have hqp : q -ᵥ p ∈ A.direction := hle (AffineSubspace.vsub_mem_direction hq hpL)
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hqp hpA
      rwa [vsub_vadd] at hmem
  have heq : (A : Set E) ∩ L = ((A ⊓ L : AffineSubspace ℝ E) : Set E) ∩ L := by
    ext q
    exact ⟨fun hq => ⟨⟨hq.1, hq.2⟩, hq.2⟩, fun hq => hq.1⟩
  rw [heq]
  exact dimH_inter_lt_of_finrank_direction_lt hrank

theorem exists_mem_inter_notMem_of_dimH_inter_lt [FiniteDimensional ℝ E]
    (L : AffineSubspace ℝ E) {x₀ : E} (hx₀ : x₀ ∈ L) {U : Set E} (hU : U ∈ 𝓝 x₀) {B : Set E}
    (hB : dimH (B ∩ L) < Module.finrank ℝ L.direction) : ∃ x ∈ L, x ∈ U ∧ x ∉ B := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hconv : Convex ℝ ((L : Set E) ∩ ball x₀ r) := L.convex.inter (convex_ball x₀ r)
  have hx₀s : x₀ ∈ (L : Set E) ∩ ball x₀ r := ⟨hx₀, mem_ball_self hr⟩
  have hspan : vectorSpan ℝ ((L : Set E) ∩ ball x₀ r) = L.direction := by
    refine le_antisymm ?_ fun v hv => ?_
    · rw [AffineSubspace.direction_eq_vectorSpan]
      exact vectorSpan_mono ℝ inter_subset_left
    · by_cases hv0 : v = 0
      · rw [hv0]
        exact Submodule.zero_mem _
      have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      obtain ⟨c, hc⟩ : ∃ c : ℝ, c = r / (2 * ‖v‖) := ⟨_, rfl⟩
      have hcpos : 0 < c := by
        rw [hc]
        exact div_pos hr (mul_pos two_pos hn)
      have hcv : c * ‖v‖ = r / 2 := by
        rw [hc]
        field_simp
      have hmem : c • v +ᵥ x₀ ∈ (L : Set E) ∩ ball x₀ r := by
        refine ⟨AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem c hv) hx₀, ?_⟩
        rw [mem_ball, dist_eq_norm, vadd_eq_add, add_sub_cancel_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos hcpos, hcv]
        exact half_lt_self hr
      have h1 := vsub_mem_vectorSpan ℝ hmem hx₀s
      rw [vadd_vsub] at h1
      have h2 := (vectorSpan ℝ ((L : Set E) ∩ ball x₀ r)).smul_mem c⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul] at h2
  have hdim : dimH ((L : Set E) ∩ ball x₀ r) = Module.finrank ℝ L.direction := by
    rw [Real.Convex.dimH_eq_finrank_vectorSpan hconv ⟨x₀, hx₀s⟩, hspan]
  by_contra hcon
  push Not at hcon
  have hsub : (L : Set E) ∩ ball x₀ r ⊆ B ∩ L := fun x hx => ⟨hcon x hx.1 (hrU hx.2), hx.1⟩
  have hle := dimH_mono hsub
  rw [hdim] at hle
  exact absurd hB (not_lt.mpr hle)

theorem exists_mem_openCell_notMem_affineSubspaces_notMem_ranges {κ ι η F : Type*} [Finite κ]
    [Finite ι] [Finite η] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (l : κ → E →ᵃ[ℝ] ℝ) (A : ι → AffineSubspace ℝ E)
    (f : η → F → E) (x : E) (hA : ∀ i, ¬arrangementLayer l x ≤ A i)
    (hf : ∀ j, ContDiff ℝ 1 (f j))
    (hF : Module.finrank ℝ F < Module.finrank ℝ (arrangementDirection l x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ openCell l (signVec l x), dist y x < ε ∧ (∀ i, y ∉ A i) ∧
      ∀ j, y ∉ range (f j) := by
  have hLdir : (arrangementLayer l x).direction = arrangementDirection l x :=
    direction_arrangementLayer l x
  have hm : 0 < Module.finrank ℝ (arrangementLayer l x).direction := by
    rw [hLdir]
    exact (Nat.zero_le _).trans_lt hF
  obtain ⟨V, hV, hVcell⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (openCell_mem_nhdsWithin_arrangementLayer l x)
  have hpos : (0 : ENNReal) < Module.finrank ℝ (arrangementLayer l x).direction := by
    exact_mod_cast hm
  have hB : dimH (((⋃ i, (A i : Set E)) ∪ ⋃ j, range (f j)) ∩ arrangementLayer l x) <
      Module.finrank ℝ (arrangementLayer l x).direction := by
    rw [union_inter_distrib_right, dimH_union, max_lt_iff, iUnion_inter, iUnion_inter]
    refine ⟨dimH_iUnion_lt_of_finite hpos fun i => dimH_inter_lt_of_not_le hm (hA i),
      dimH_iUnion_lt_of_finite hpos fun j => ?_⟩
    calc dimH (range (f j) ∩ arrangementLayer l x) ≤ dimH (range (f j)) :=
          dimH_mono inter_subset_left
      _ ≤ Module.finrank ℝ F := ((hf j).differentiable one_ne_zero).dimH_range_le
      _ < Module.finrank ℝ (arrangementLayer l x).direction := by
          rw [hLdir]
          exact_mod_cast hF
  obtain ⟨y, hyL, hyU, hyB⟩ := exists_mem_inter_notMem_of_dimH_inter_lt
    (arrangementLayer l x) (self_mem_arrangementLayer l x)
    (Filter.inter_mem hV (ball_mem_nhds x hε)) hB
  exact ⟨y, hVcell ⟨hyU.1, hyL⟩, mem_ball.mp hyU.2,
    fun i hi => hyB (Or.inl (mem_iUnion.mpr ⟨i, hi⟩)),
    fun j hj => hyB (Or.inr (mem_iUnion.mpr ⟨j, hj⟩))⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Matrix

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem dotProduct_cross_eq_zero_of_mem_affineSpan_triple {z a b x : Fin 3 → ℝ}
    (hx : x ∈ affineSpan ℝ {z, a, b}) : (x - z) ⬝ᵥ ((a - z) ⨯₃ (b - z)) = 0 := by
  have hz : z ∈ ({z, a, b} : Set (Fin 3 → ℝ)) := mem_insert z _
  have hdir : x -ᵥ z ∈ vectorSpan ℝ ({z, a, b} : Set (Fin 3 → ℝ)) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ _ hz)
  rw [vectorSpan_eq_span_vsub_set_right ℝ hz, vsub_eq_sub] at hdir
  refine Submodule.span_induction (p := fun w _ => w ⬝ᵥ ((a - z) ⨯₃ (b - z)) = 0)
    ?_ ?_ ?_ ?_ hdir
  · rintro w ⟨q, hq, rfl⟩
    rcases hq with rfl | rfl | rfl
    · simp
    · change (q - z) ⬝ᵥ _ = 0
      exact dot_self_cross _ _
    · change (q - z) ⬝ᵥ _ = 0
      exact dot_cross_self _ _
  · exact zero_dotProduct _
  · intro u v _ _ hu hv
    rw [add_dotProduct, hu, hv, add_zero]
  · intro c u _ hu
    rw [smul_dotProduct, hu, smul_zero]

theorem mem_affineSpan_pair_of_cross_eq_zero {z a b : Fin 3 → ℝ} (hab : a ≠ b)
    (h : (a - z) ⨯₃ (b - z) = 0) : z ∈ line[ℝ, a, b] := by
  have hdep : ¬LinearIndependent ℝ ![a - z, b - z] := by
    rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
    exact h
  rw [LinearIndependent.pair_iff] at hdep
  push Not at hdep
  obtain ⟨s, t, hst, hne⟩ := hdep
  have hsum : s + t ≠ 0 := by
    intro h0
    have ht : t = -s := by linarith
    have hs : s • (a - b) = 0 := by
      rw [ht] at hst
      linear_combination (norm := module) hst
    rcases smul_eq_zero.mp hs with h1 | h1
    · exact hne h1 (by rw [ht, h1, neg_zero])
    · exact hab (sub_eq_zero.mp h1)
  have hc : (s + t) * (t / (s + t)) = t := by field_simp
  have hz : z = AffineMap.lineMap a b (t / (s + t)) := by
    rw [AffineMap.lineMap_apply_module']
    apply smul_right_injective (Fin 3 → ℝ) hsum
    change (s + t) • z = (s + t) • ((t / (s + t)) • (b - a) + a)
    rw [smul_add, smul_smul, hc]
    linear_combination (norm := module) -hst
  rw [hz]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

theorem mem_of_mem_affineSpan_triple_inter {z a₁ a₂ b₁ b₂ x : Fin 3 → ℝ} (ha : a₁ ≠ a₂)
    (hb : b₁ ≠ b₂) (hb₁ : b₁ ∉ line[ℝ, a₁, a₂]) (hxa : x ∈ affineSpan ℝ {z, a₁, a₂})
    (hxb : x ∈ affineSpan ℝ {z, b₁, b₂}) :
    x ∈ line[ℝ, a₁, a₂] ∨ x ∈ line[ℝ, b₁, b₂] ∨ x ∈ affineSpan ℝ {a₁, a₂, b₁} ∨
      ∃ s : ℝ, x = z + s • (((a₁ - z) ⨯₃ (a₂ - z)) ⨯₃ ((b₁ - z) ⨯₃ (b₂ - z))) := by
  have h₁ := dotProduct_cross_eq_zero_of_mem_affineSpan_triple hxa
  have h₂ := dotProduct_cross_eq_zero_of_mem_affineSpan_triple hxb
  by_cases hn₁ : (a₁ - z) ⨯₃ (a₂ - z) = 0
  · left
    have hz := mem_affineSpan_pair_of_cross_eq_zero ha hn₁
    refine (affineSpan_le.mpr ?_) hxa
    rintro q (rfl | rfl | rfl)
    · exact hz
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
  by_cases hn₂ : (b₁ - z) ⨯₃ (b₂ - z) = 0
  · right
    left
    have hz := mem_affineSpan_pair_of_cross_eq_zero hb hn₂
    refine (affineSpan_le.mpr ?_) hxb
    rintro q (rfl | rfl | rfl)
    · exact hz
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
  right
  right
  by_cases hN : ((a₁ - z) ⨯₃ (a₂ - z)) ⨯₃ ((b₁ - z) ⨯₃ (b₂ - z)) = 0
  · left
    set n₁ := (a₁ - z) ⨯₃ (a₂ - z) with hn₁def
    set n₂ := (b₁ - z) ⨯₃ (b₂ - z) with hn₂def
    have hdep : ¬LinearIndependent ℝ ![n₁, n₂] := by
      rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
      exact hN
    rw [LinearIndependent.pair_iff' hn₁] at hdep
    push Not at hdep
    obtain ⟨c, hc⟩ := hdep
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hn₂ hc.symm
    have hv₁ : (b₁ - z) ⬝ᵥ n₁ = 0 := by
      have h := dot_self_cross (b₁ - z) (b₂ - z)
      rw [← hn₂def, ← hc, dotProduct_smul, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hc0
    have hu₁ : (a₁ - z) ⬝ᵥ n₁ = 0 := dot_self_cross _ _
    have hu₂ : (a₂ - z) ⬝ᵥ n₁ = 0 := dot_cross_self _ _
    let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y => y ⬝ᵥ n₁
        map_add' := fun u v => add_dotProduct u v n₁
        map_smul' := fun r u => smul_dotProduct r u n₁ }
    have hfn : f n₁ ≠ 0 := by
      change n₁ ⬝ᵥ n₁ ≠ 0
      exact fun h => hn₁ (dotProduct_self_eq_zero.mp h)
    have hrange : LinearMap.range f = ⊤ := by
      refine eq_top_iff.mpr fun r _ => ⟨(r / f n₁) • n₁, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hfn]
    have hker : Module.finrank ℝ (LinearMap.ker f) = 2 := by
      have h := LinearMap.finrank_range_add_finrank_ker f
      rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
      omega
    have hP : a₂ - a₁ ∈ LinearMap.ker f := by
      change (a₂ - a₁) ⬝ᵥ n₁ = 0
      have heq : a₂ - a₁ = (a₂ - z) - (a₁ - z) := by abel
      rw [heq, sub_dotProduct, hu₂, hu₁, sub_zero]
    have hQ : b₁ - a₁ ∈ LinearMap.ker f := by
      change (b₁ - a₁) ⬝ᵥ n₁ = 0
      have heq : b₁ - a₁ = (b₁ - z) - (a₁ - z) := by abel
      rw [heq, sub_dotProduct, hv₁, hu₁, sub_zero]
    have hy : x - a₁ ∈ LinearMap.ker f := by
      change (x - a₁) ⬝ᵥ n₁ = 0
      have heq : x - a₁ = (x - z) - (a₁ - z) := by abel
      rw [heq, sub_dotProduct, h₁, hu₁, sub_zero]
    have hind : LinearIndependent ℝ ![a₂ - a₁, b₁ - a₁] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      by_cases ht : t = 0
      · rw [ht, zero_smul, add_zero] at hst
        refine ⟨(smul_eq_zero.mp hst).resolve_right (sub_ne_zero.mpr ha.symm), ht⟩
      · exfalso
        apply hb₁
        have hb₁eq : b₁ = AffineMap.lineMap a₁ a₂ (-(s / t)) := by
          rw [AffineMap.lineMap_apply_module']
          apply smul_right_injective (Fin 3 → ℝ) ht
          change t • b₁ = t • ((-(s / t)) • (a₂ - a₁) + a₁)
          have hts : t * (-(s / t)) = -s := by field_simp
          rw [smul_add, smul_smul, hts]
          linear_combination (norm := module) hst
        rw [hb₁eq]
        exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have hspan : Submodule.span ℝ (range ![a₂ - a₁, b₁ - a₁]) = LinearMap.ker f := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro q ⟨i, rfl⟩
        fin_cases i
        · exact hP
        · exact hQ
      · rw [finrank_span_eq_card hind, hker, Fintype.card_fin]
    rw [← hspan, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
      singleton_union, Submodule.mem_span_pair] at hy
    obtain ⟨α, β, hαβ⟩ := hy
    have hdir : α • (a₂ - a₁) + β • (b₁ - a₁) ∈
        (affineSpan ℝ ({a₁, a₂, b₁} : Set (Fin 3 → ℝ))).direction := by
      rw [direction_affineSpan]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
      · exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hdir
      (subset_affineSpan ℝ ({a₁, a₂, b₁} : Set (Fin 3 → ℝ)) (mem_insert a₁ _))
    rw [hαβ, vadd_eq_add, sub_add_cancel] at hmem
    exact hmem
  · right
    set N := ((a₁ - z) ⨯₃ (a₂ - z)) ⨯₃ ((b₁ - z) ⨯₃ (b₂ - z)) with hNdef
    have hcr : N ⨯₃ (x - z) = 0 := by
      rw [← cross_anticomm, hNdef, cross_cross_eq_smul_sub_smul', h₂, dotProduct_comm, h₁,
        zero_smul, zero_smul, sub_zero, neg_zero]
    have hdep : ¬LinearIndependent ℝ ![N, x - z] := by
      rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
      exact hcr
    rw [LinearIndependent.pair_iff' hN] at hdep
    push Not at hdep
    obtain ⟨s, hs⟩ := hdep
    exact ⟨s, by rw [hs]; abel⟩

theorem exists_contDiff_of_mem_affineSpan_triple_inter
    (p d a₁ a₂ b₁ b₂ : EuclideanSpace ℝ (Fin 3)) (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hb₁ : b₁ ∉ line[ℝ, a₁, a₂]) :
    ∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 f ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        x ∈ affineSpan ℝ {p + t • d, a₁, a₂} → x ∈ affineSpan ℝ {p + t • d, b₁, b₂} →
          x ∈ line[ℝ, a₁, a₂] ∨ x ∈ line[ℝ, b₁, b₂] ∨ x ∈ affineSpan ℝ {a₁, a₂, b₁} ∨
            x ∈ range f := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] (Fin 3 → ℝ) := e.toLinearEquiv.toLinearMap.toAffineMap
  let A' : (Fin 3 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    e.symm.toLinearEquiv.toLinearMap.toAffineMap
  have hmap : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)},
      x ∈ affineSpan ℝ S → e x ∈ affineSpan ℝ (e '' S) := by
    intro S x hx
    have h := AffineSubspace.mem_map_of_mem A hx
    rw [AffineSubspace.map_span] at h
    exact h
  have hmap' : ∀ {S : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ},
      x ∈ affineSpan ℝ S → e.symm x ∈ affineSpan ℝ (e.symm '' S) := by
    intro S x hx
    have h := AffineSubspace.mem_map_of_mem A' hx
    rw [AffineSubspace.map_span] at h
    exact h
  have hback : ∀ (S : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)),
      e x ∈ affineSpan ℝ (e '' S) → x ∈ affineSpan ℝ S := by
    intro S x hx
    have h := hmap' hx
    rwa [e.symm_apply_apply, ← image_comp, show e.symm ∘ e = id from funext e.symm_apply_apply,
      image_id] at h
  let C : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) ≃ₗ[ℝ] _).toLinearMap
        ∘ₗ crossProduct)
  have hC : ∀ u v : Fin 3 → ℝ, C u v = u ⨯₃ v := fun _ _ => rfl
  let z : ℝ → Fin 3 → ℝ := fun t => e (p + t • d)
  let g : ℝ × ℝ → Fin 3 → ℝ := fun ts =>
    z ts.1 + ts.2 • C (C (e a₁ - z ts.1) (e a₂ - z ts.1)) (C (e b₁ - z ts.1) (e b₂ - z ts.1))
  have hz : ContDiff ℝ 1 fun ts : ℝ × ℝ => z ts.1 :=
    e.contDiff.comp (contDiff_const.add (contDiff_fst.smul contDiff_const))
  have hsub : ∀ q : EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 fun ts : ℝ × ℝ => e q - z ts.1 :=
    fun q => contDiff_const.sub hz
  have hcross : ∀ {u v : ℝ × ℝ → Fin 3 → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
      ContDiff ℝ 1 fun ts => C (u ts) (v ts) :=
    fun hu hv => (C.contDiff.comp hu).clm_apply hv
  have hg : ContDiff ℝ 1 g :=
    hz.add (contDiff_snd.smul (hcross (hcross (hsub a₁) (hsub a₂)) (hcross (hsub b₁) (hsub b₂))))
  refine ⟨fun ts => e.symm (g ts), e.symm.contDiff.comp hg, fun t x hxa hxb => ?_⟩
  have hxa' : e x ∈ affineSpan ℝ {z t, e a₁, e a₂} := by
    have h := hmap hxa
    rwa [image_insert_eq, image_insert_eq, image_singleton] at h
  have hxb' : e x ∈ affineSpan ℝ {z t, e b₁, e b₂} := by
    have h := hmap hxb
    rwa [image_insert_eq, image_insert_eq, image_singleton] at h
  have hb₁' : e b₁ ∉ line[ℝ, e a₁, e a₂] := by
    intro h
    apply hb₁
    apply hback
    rwa [image_insert_eq, image_singleton]
  rcases mem_of_mem_affineSpan_triple_inter (e.injective.ne ha) (e.injective.ne hb) hb₁' hxa'
      hxb' with h | h | h | ⟨s, hs⟩
  · left
    apply hback
    rwa [image_insert_eq, image_singleton]
  · right
    left
    apply hback
    rwa [image_insert_eq, image_singleton]
  · right
    right
    left
    apply hback
    rwa [image_insert_eq, image_insert_eq, image_singleton]
  · right
    right
    right
    refine ⟨(t, s), ?_⟩
    change e.symm (g (t, s)) = x
    rw [← e.symm_apply_apply x, hs]
    rfl

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

theorem sum_smul_mem_affineSpan_image {s : Finset ι} {w : ι → ℝ} (hw : ∑ u ∈ s, w u = 1)
    (ψ : ι → E) : ∑ u ∈ s, w u • ψ u ∈ affineSpan ℝ (ψ '' ↑s) := by
  have h := affineCombination_mem_affineSpan_image hw (s' := (s : Set ι))
    (fun i hi hni => (hni hi).elim) ψ
  rwa [Finset.affineCombination_eq_linear_combination s ψ w hw] at h

theorem mem_affineSpan_insert_image_erase_of_sum_smul [DecidableEq ι] {α : Finset ι} {v : ι}
    (hv : v ∈ α) {w : ι → ℝ} (hw : ∑ u ∈ α, w u = 1) (hwv : w v ≠ 0) (ψ : ι → E) :
    ψ v ∈ affineSpan ℝ (insert (∑ u ∈ α, w u • ψ u) (ψ '' ↑(α.erase v))) := by
  set z := ∑ u ∈ α, w u • ψ u with hz
  have hsplit : z = w v • ψ v + ∑ u ∈ α.erase v, w u • ψ u :=
    (Finset.add_sum_erase α (fun u => w u • ψ u) hv).symm
  have hsum : ∑ u ∈ α.erase v, w u = 1 - w v := by
    rw [← hw, ← Finset.add_sum_erase α w hv]
    ring
  have key : ∑ u ∈ α.erase v, w u • (z - ψ u) = w v • (ψ v - z) := by
    rw [Finset.sum_congr rfl (fun u _ => smul_sub (w u) z (ψ u)), Finset.sum_sub_distrib,
      ← Finset.sum_smul, hsum, smul_sub]
    linear_combination (norm := module) hsplit
  have hdir : ψ v -ᵥ z ∈ (affineSpan ℝ (insert z (ψ '' ↑(α.erase v)))).direction := by
    rw [direction_affineSpan, vsub_eq_sub, ← inv_smul_smul₀ hwv (ψ v - z), ← key]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ ?_)
    exact vsub_mem_vectorSpan ℝ (mem_insert z _) (mem_insert_of_mem z (mem_image_of_mem ψ hu))
  have hz' : z ∈ affineSpan ℝ (insert z (ψ '' ↑(α.erase v))) :=
    subset_affineSpan ℝ _ (mem_insert z _)
  have h := AffineSubspace.vadd_mem_of_mem_direction hdir hz'
  rwa [vsub_vadd] at h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem image_update_eq_insert_image_erase [DecidableEq ι] {α : Finset ι} {v : ι} (hv : v ∈ α)
    (φ : ι → E) (y : E) : Function.update φ v y '' ↑α = insert y (φ '' ↑(α.erase v)) := by
  conv_lhs => rw [← Finset.insert_erase hv]
  rw [Finset.coe_insert, image_insert_eq, Function.update_self]
  congr 1
  exact image_congr fun u hu => Function.update_of_ne (Finset.ne_of_mem_erase hu) y φ

theorem inter_subsingleton_of_not_le [FiniteDimensional ℝ E] {S A : AffineSubspace ℝ E}
    (hS : Module.finrank ℝ S.direction ≤ 1) (h : ¬S ≤ A) : ((S : Set E) ∩ A).Subsingleton := by
  rintro z₁ ⟨hz₁S, hz₁A⟩ z₂ ⟨hz₂S, hz₂A⟩
  by_contra hne
  apply h
  have hle : line[ℝ, z₁, z₂] ≤ S :=
    affineSpan_le.mpr (insert_subset hz₁S (singleton_subset_iff.mpr hz₂S))
  have heq : line[ℝ, z₁, z₂] = S := by
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
      ⟨z₁, left_mem_affineSpan_pair ℝ _ _⟩ hle
    apply Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle)
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hne)]
    exact hS
  rw [← heq]
  exact affineSpan_le.mpr (insert_subset hz₁A (singleton_subset_iff.mpr hz₂A))

theorem finrank_direction_inf_lt_of_not_le [FiniteDimensional ℝ E] {A P : AffineSubspace ℝ E}
    (hA : 0 < Module.finrank ℝ A.direction) (h : ¬A ≤ P) :
    Module.finrank ℝ (P ⊓ A).direction < Module.finrank ℝ A.direction := by
  rcases (((P ⊓ A : AffineSubspace ℝ E)) : Set E).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · rw [(AffineSubspace.coe_eq_bot_iff _).mp he, AffineSubspace.direction_bot, finrank_bot]
    exact hA
  · rw [AffineSubspace.direction_inf_of_mem_inf hp]
    refine lt_of_le_of_ne (Submodule.finrank_mono inf_le_right) fun heq => h ?_
    have hdir : P.direction ⊓ A.direction = A.direction :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right heq
    have hle : A.direction ≤ P.direction := by
      rw [← hdir]
      exact inf_le_left
    obtain ⟨hpP, hpA⟩ := (AffineSubspace.mem_inf_iff p P A).mp hp
    intro q hq
    have hqp : q -ᵥ p ∈ P.direction := hle (AffineSubspace.vsub_mem_direction hq hpA)
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hqp hpP
    rwa [vsub_vadd] at hmem

theorem finrank_direction_affineSpan_image_lt_card {s : Finset ι} (hs : s.Nonempty) (ψ : ι → E) :
    Module.finrank ℝ (affineSpan ℝ (ψ '' ↑s)).direction < s.card := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by have := hs.card_pos; omega⟩
  rw [direction_affineSpan, ← Finset.coe_image]
  have h := finrank_vectorSpan_image_finset_le (k := ℝ) ψ s hn
  omega

theorem eq_of_le_of_finrank_direction_le [FiniteDimensional ℝ E] {A B : AffineSubspace ℝ E}
    (hle : A ≤ B) (hA : (A : Set E).Nonempty)
    (hrank : Module.finrank ℝ B.direction ≤ Module.finrank ℝ A.direction) : A = B :=
  AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle) hrank) hA hle

end Affine

section Steps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [DecidableEq ι]

omit [FiniteDimensional ℝ E] in
theorem exists_affineSubspace_sum_smul_notMem_of_inter_subsingleton {α β : Finset ι} {v : ι}
    (hvα : v ∈ α) (hvβ : v ∉ β) (φ : ι → E) (S : AffineSubspace ℝ E)
    (hS : ((S : Set E) ∩ affineSpan ℝ (φ '' ↑β)).Subsingleton) :
    ∃ B : AffineSubspace ℝ E, Module.finrank ℝ B.direction < α.card ∧
      ∀ x, x ∉ B → ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 →
        ∑ u ∈ β, w' u = 1 →
        ∑ u ∈ α, w u • Function.update φ v x u = ∑ u ∈ β, w' u • Function.update φ v x u →
          ∑ u ∈ α, w u • Function.update φ v x u ∉ S := by
  have hβeq : ∀ (x : E) (w' : ι → ℝ),
      ∑ u ∈ β, w' u • Function.update φ v x u = ∑ u ∈ β, w' u • φ u := fun x w' =>
    Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hu hvβ)]
  by_cases h : ∃ z₀, z₀ ∈ (S : Set E) ∩ affineSpan ℝ (φ '' ↑β)
  · obtain ⟨z₀, hz₀⟩ := h
    refine ⟨affineSpan ℝ (Function.update φ v z₀ '' ↑α),
      finrank_direction_affineSpan_image_lt_card ⟨v, hvα⟩ _, ?_⟩
    intro x hx w w' hw hw1 hw'1 heq hzS
    apply hx
    have hz : ∑ u ∈ α, w u • Function.update φ v x u = z₀ := by
      refine hS ⟨hzS, ?_⟩ hz₀
      rw [heq, hβeq]
      exact sum_smul_mem_affineSpan_image hw'1 φ
    have hmem := mem_affineSpan_insert_image_erase_of_sum_smul hvα hw1 (hw v hvα).ne'
      (Function.update φ v x)
    rw [hz, Function.update_self] at hmem
    rw [image_update_eq_insert_image_erase hvα]
    have himg : Function.update φ v x '' ↑(α.erase v) = φ '' ↑(α.erase v) :=
      image_congr fun u hu => Function.update_of_ne (Finset.ne_of_mem_erase hu) x φ
    rwa [himg] at hmem
  · refine ⟨⊥, ?_, fun x _ w w' _ _ hw'1 heq hzS => h ⟨_, hzS, ?_⟩⟩
    · rw [AffineSubspace.direction_bot, finrank_bot]
      exact Finset.card_pos.mpr ⟨v, hvα⟩
    · rw [heq, hβeq]
      exact sum_smul_mem_affineSpan_image hw'1 φ

omit [FiniteDimensional ℝ E] in
theorem affineIndependent_update_of_notMem_affineSpan_erase {s : Finset ι} {v : ι} (hv : v ∈ s)
    {φ : ι → E} (hs : AffineIndependent ℝ (fun u : (s.erase v) => φ u)) {x : E}
    (hx : x ∉ affineSpan ℝ (φ '' ↑(s.erase v))) :
    AffineIndependent ℝ (fun u : s => Function.update φ v x u) := by
  classical
  have hold := (affineIndependent_image_iff (s.erase v) φ).mp hs
  have himg : s.image (Function.update φ v x) = insert x ((s.erase v).image φ) := by
    conv_lhs => rw [← Finset.insert_erase hv]
    rw [Finset.image_insert, Function.update_self]
    congr 1
    exact Finset.image_congr fun u hu => Function.update_of_ne (Finset.ne_of_mem_erase hu) x φ
  have hneq : ∀ u ∈ s.erase v, x ≠ φ u := fun u hu h =>
    hx (h ▸ subset_affineSpan ℝ _ (mem_image_of_mem φ hu))
  apply (affineIndependent_image_iff s (Function.update φ v x)).mpr
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    by_cases hav : a = v
    · by_cases hbv : b = v
      · exact hav.trans hbv.symm
      · rw [hav, Function.update_self, Function.update_of_ne hbv] at hab
        exact (hneq b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab).elim
    · by_cases hbv : b = v
      · rw [hbv, Function.update_self, Function.update_of_ne hav] at hab
        exact (hneq a (Finset.mem_erase.mpr ⟨hav, ha⟩) hab.symm).elim
      · rw [Function.update_of_ne hav, Function.update_of_ne hbv] at hab
        exact hold.1 (Finset.mem_erase.mpr ⟨hav, ha⟩) (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab
  · rw [himg]
    refine affineIndependent_insert_of_notMem_affineSpan hold.2 ?_
    rwa [Finset.coe_image]

theorem exists_affineSubspace_not_le_affineSpan_update {β : Finset ι} {v b : ι} (hvβ : v ∈ β)
    (hbβ : b ∈ β) (hbv : b ≠ v) (hβ : β.card ≤ 3) (φ : ι → E) (S : AffineSubspace ℝ E)
    (hS : Module.finrank ℝ S.direction = 1) (hb : φ b ∉ S) :
    ∃ B : AffineSubspace ℝ E, Module.finrank ℝ B.direction ≤ 2 ∧
      ∀ x, x ∉ B → ¬S ≤ affineSpan ℝ (Function.update φ v x '' ↑β) := by
  obtain ⟨s₀, hs₀⟩ : (S : Set E).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at hne
    rw [hne, AffineSubspace.direction_bot, finrank_bot] at hS
    exact zero_ne_one hS
  refine ⟨affineSpan ℝ (insert (φ b) (S : Set E)), ?_, ?_⟩
  · rw [direction_affineSpan]
    have h := finrank_vectorSpan_insert_le S (φ b)
    omega
  · intro x hx hle
    apply hx
    have hbA : φ b ∈ affineSpan ℝ (Function.update φ v x '' ↑β) := by
      refine subset_affineSpan ℝ _ ⟨b, hbβ, ?_⟩
      exact Function.update_of_ne hbv x φ
    have hBle : affineSpan ℝ (insert (φ b) (S : Set E)) ≤
        affineSpan ℝ (Function.update φ v x '' ↑β) :=
      affineSpan_le.mpr (insert_subset hbA hle)
    have hBrank : 2 ≤ Module.finrank ℝ (affineSpan ℝ (insert (φ b) (S : Set E))).direction := by
      rw [AffineSubspace.direction_affineSpan_insert hs₀]
      have hlt : S.direction < Submodule.span ℝ {φ b -ᵥ s₀} ⊔ S.direction := by
        refine lt_of_le_of_ne le_sup_right fun heq => hb ?_
        have hmem : φ b -ᵥ s₀ ∈ S.direction := by
          rw [heq]
          exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
        have h := AffineSubspace.vadd_mem_of_mem_direction hmem hs₀
        rwa [vsub_vadd] at h
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    have hArank : Module.finrank ℝ (affineSpan ℝ (Function.update φ v x '' ↑β)).direction ≤ 2 := by
      have := finrank_direction_affineSpan_image_lt_card ⟨v, hvβ⟩ (Function.update φ v x)
      omega
    have heq := eq_of_le_of_finrank_direction_le hBle ⟨φ b, subset_affineSpan ℝ _ (mem_insert _ _)⟩
      (hArank.trans hBrank)
    rw [heq]
    exact subset_affineSpan ℝ _ ⟨v, hvβ, Function.update_self v x φ⟩

omit [FiniteDimensional ℝ E] in
theorem exists_affineSubspace_sum_smul_notMem_of_erase_eq_singleton {α β : Finset ι} {v b : ι}
    (hvβ : v ∈ β) (hβ : β.erase v = {b}) (hvα : v ∉ α) (φ : ι → E) (P : AffineSubspace ℝ E)
    (hPA : Module.finrank ℝ (P ⊓ affineSpan ℝ (φ '' ↑α)).direction ≤ 1) :
    ∃ B : AffineSubspace ℝ E, Module.finrank ℝ B.direction ≤ 2 ∧
      ∀ x, x ∉ B → ∀ w w' : ι → ℝ, ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
        ∑ u ∈ β, w' u = 1 →
        ∑ u ∈ α, w u • Function.update φ v x u = ∑ u ∈ β, w' u • Function.update φ v x u →
          ∑ u ∈ α, w u • Function.update φ v x u ∉ P := by
  have hbv : b ≠ v := by
    have hb : b ∈ β.erase v := by
      rw [hβ]
      exact Finset.mem_singleton_self b
    exact Finset.ne_of_mem_erase hb
  refine ⟨affineSpan ℝ (insert (φ b) ((P ⊓ affineSpan ℝ (φ '' ↑α) : AffineSubspace ℝ E) :
    Set E)), ?_, ?_⟩
  · rw [direction_affineSpan]
    have h := finrank_vectorSpan_insert_le (P ⊓ affineSpan ℝ (φ '' ↑α)) (φ b)
    omega
  · intro x hx w w' hw1 hw' hw'1 heq hzP
    apply hx
    have hαeq : ∑ u ∈ α, w u • Function.update φ v x u = ∑ u ∈ α, w u • φ u :=
      Finset.sum_congr rfl fun u hu => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hu hvα)]
    have hzm : ∑ u ∈ α, w u • Function.update φ v x u ∈ P ⊓ affineSpan ℝ (φ '' ↑α) := by
      refine (AffineSubspace.mem_inf_iff _ _ _).mpr ⟨hzP, ?_⟩
      rw [hαeq]
      exact sum_smul_mem_affineSpan_image hw1 φ
    have hmem := mem_affineSpan_insert_image_erase_of_sum_smul hvβ hw'1 (hw' v hvβ).ne'
      (Function.update φ v x)
    rw [← heq, Function.update_self, hβ, Finset.coe_singleton, image_singleton,
      Function.update_of_ne hbv] at hmem
    refine (affineSpan_le.mpr ?_) hmem
    rintro q (rfl | rfl)
    · exact subset_affineSpan ℝ _ (mem_insert_of_mem _ hzm)
    · exact subset_affineSpan ℝ _ (mem_insert _ _)

theorem not_inf_le_of_notMem_affineSpan_insert_inf {α β : Finset ι} {v a₁ a₂ : ι} (hvα : v ∈ α)
    (hα : α.erase v = {a₁, a₂}) (hvβ : v ∉ β) (hE : Module.finrank ℝ E = 3) (φ : ι → E)
    (P : AffineSubspace ℝ E) (ha : φ a₁ ≠ φ a₂) (ha₁P : φ a₁ ∉ P)
    (hβ2 : 2 ≤ Module.finrank ℝ (affineSpan ℝ (φ '' ↑β)).direction)
    (hβP : Module.finrank ℝ (affineSpan ℝ (φ '' ↑β) ⊓ P).direction ≤ 1) {x : E}
    (hx₁ : x ∉ line[ℝ, φ a₁, φ a₂])
    (hx₂ : x ∉ affineSpan ℝ (insert (φ a₁) ((affineSpan ℝ (φ '' ↑β) ⊓ P :
      AffineSubspace ℝ E) : Set E)))
    {w w' : ι → ℝ} (hw1 : ∑ u ∈ α, w u = 1) (hw'1 : ∑ u ∈ β, w' u = 1)
    (heq : ∑ u ∈ α, w u • Function.update φ v x u = ∑ u ∈ β, w' u • Function.update φ v x u) :
    ¬affineSpan ℝ (Function.update φ v x '' ↑α) ⊓
      affineSpan ℝ (Function.update φ v x '' ↑β) ≤ P := by
  intro hle
  have ha₁ : a₁ ∈ α.erase v := by
    rw [hα]
    exact Finset.mem_insert_self _ _
  have ha₂ : a₂ ∈ α.erase v := by
    rw [hα]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hβimg : Function.update φ v x '' ↑β = φ '' ↑β :=
    image_congr fun u hu => Function.update_of_ne (ne_of_mem_of_not_mem hu hvβ) x φ
  have hαimg : Function.update φ v x '' ↑α = insert x {φ a₁, φ a₂} := by
    rw [image_update_eq_insert_image_erase hvα, hα, Finset.coe_insert, Finset.coe_singleton,
      image_insert_eq, image_singleton]
  rw [hβimg, hαimg] at hle
  set Aα := affineSpan ℝ (insert x ({φ a₁, φ a₂} : Set E)) with hAα
  set Aβ := affineSpan ℝ (φ '' ↑β) with hAβ
  have hAα2 : 2 ≤ Module.finrank ℝ Aα.direction := by
    rw [hAα, ← affineSpan_insert_affineSpan, AffineSubspace.direction_affineSpan_insert
      (left_mem_affineSpan_pair ℝ (φ a₁) (φ a₂))]
    have hline : Module.finrank ℝ (line[ℝ, φ a₁, φ a₂]).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr ha)]
    have hlt : (line[ℝ, φ a₁, φ a₂]).direction <
        Submodule.span ℝ {x -ᵥ φ a₁} ⊔ (line[ℝ, φ a₁, φ a₂]).direction := by
      refine lt_of_le_of_ne le_sup_right fun h => hx₁ ?_
      have hmem : x -ᵥ φ a₁ ∈ (line[ℝ, φ a₁, φ a₂]).direction := by
        rw [h]
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      have h' := AffineSubspace.vadd_mem_of_mem_direction hmem
        (left_mem_affineSpan_pair ℝ (φ a₁) (φ a₂))
      rwa [vsub_vadd] at h'
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hAαle : Module.finrank ℝ Aα.direction ≤ 2 := by
    rw [hAα, direction_affineSpan]
    have h1 := finrank_vectorSpan_insert_le_set ℝ ({φ a₁, φ a₂} : Set E) x
    rw [vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr ha)] at h1
    omega
  have hzα : ∑ u ∈ α, w u • Function.update φ v x u ∈ Aα := by
    rw [hAα, ← hαimg]
    exact sum_smul_mem_affineSpan_image hw1 _
  have hzβ : ∑ u ∈ α, w u • Function.update φ v x u ∈ Aβ := by
    rw [heq, hAβ, ← hβimg]
    exact sum_smul_mem_affineSpan_image hw'1 _
  have hzL : ∑ u ∈ α, w u • Function.update φ v x u ∈ Aα ⊓ Aβ :=
    (AffineSubspace.mem_inf_iff _ _ _).mpr ⟨hzα, hzβ⟩
  have hLrank : 1 ≤ Module.finrank ℝ (Aα ⊓ Aβ).direction := by
    rw [AffineSubspace.direction_inf_of_mem_inf hzL]
    have h := Submodule.finrank_sup_add_finrank_inf_eq Aα.direction Aβ.direction
    have hsup := Submodule.finrank_le (Aα.direction ⊔ Aβ.direction)
    rw [hE] at hsup
    omega
  have hLm : Aα ⊓ Aβ ≤ Aβ ⊓ P := le_inf inf_le_right hle
  have hLeq : Aα ⊓ Aβ = Aβ ⊓ P :=
    eq_of_le_of_finrank_direction_le hLm ⟨_, hzL⟩ (hβP.trans hLrank)
  have hmle : Aβ ⊓ P ≤ Aα := by
    rw [← hLeq]
    exact inf_le_left
  have hBle : affineSpan ℝ (insert (φ a₁) ((Aβ ⊓ P : AffineSubspace ℝ E) : Set E)) ≤ Aα := by
    refine affineSpan_le.mpr (insert_subset ?_ hmle)
    rw [hAα]
    exact subset_affineSpan ℝ _ (mem_insert_of_mem _ (mem_insert _ _))
  have hmem : ∑ u ∈ α, w u • Function.update φ v x u ∈ Aβ ⊓ P := by
    rw [← hLeq]
    exact hzL
  have hBrank : 2 ≤ Module.finrank ℝ
      (affineSpan ℝ (insert (φ a₁) ((Aβ ⊓ P : AffineSubspace ℝ E) : Set E))).direction := by
    rw [AffineSubspace.direction_affineSpan_insert hmem]
    have hlt : (Aβ ⊓ P).direction <
        Submodule.span ℝ {φ a₁ -ᵥ ∑ u ∈ α, w u • Function.update φ v x u} ⊔
          (Aβ ⊓ P).direction := by
      refine lt_of_le_of_ne le_sup_right fun h => ha₁P ?_
      have hd : φ a₁ -ᵥ ∑ u ∈ α, w u • Function.update φ v x u ∈ (Aβ ⊓ P).direction := by
        rw [h]
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      have h' := AffineSubspace.vadd_mem_of_mem_direction hd hmem
      rw [vsub_vadd] at h'
      exact ((AffineSubspace.mem_inf_iff _ _ _).mp h').2
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 : 1 ≤ Module.finrank ℝ (Aβ ⊓ P).direction := by
      rw [← hLeq]
      exact hLrank
    omega
  have hfin := eq_of_le_of_finrank_direction_le hBle
    ⟨φ a₁, subset_affineSpan ℝ _ (mem_insert _ _)⟩ (hAαle.trans hBrank)
  apply hx₂
  rw [hfin, hAα]
  exact subset_affineSpan ℝ _ (mem_insert _ _)

end Steps

section Shared

variable {ι : Type*} [DecidableEq ι]

theorem exists_contDiff_sum_smul_notMem_of_shared_vertex {α β : Finset ι} {v a₁ a₂ b₁ b₂ : ι}
    (hvα : v ∈ α) (hvβ : v ∈ β) (hα : α.erase v = {a₁, a₂}) (hβ : β.erase v = {b₁, b₂})
    (φ : ι → EuclideanSpace ℝ (Fin 3)) (ha : φ a₁ ≠ φ a₂) (hb : φ b₁ ≠ φ b₂)
    (hb₁ : φ b₁ ∉ line[ℝ, φ a₁, φ a₂]) (S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hS : Module.finrank ℝ S.direction = 1) :
    ∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 f ∧
      ∀ x, x ∉ line[ℝ, φ a₁, φ a₂] → x ∉ line[ℝ, φ b₁, φ b₂] →
        x ∉ affineSpan ℝ {φ a₁, φ a₂, φ b₁} → x ∉ range f →
        ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
          ∑ u ∈ β, w' u = 1 →
          ∑ u ∈ α, w u • Function.update φ v x u = ∑ u ∈ β, w' u • Function.update φ v x u →
            ∑ u ∈ α, w u • Function.update φ v x u ∉ S := by
  obtain ⟨p, hp⟩ : (S : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at hne
    rw [hne, AffineSubspace.direction_bot, finrank_bot] at hS
    exact zero_ne_one hS
  obtain ⟨d₀, -, hd₀⟩ := finrank_eq_one_iff'.mp hS
  obtain ⟨f, hf, hfx⟩ := exists_contDiff_of_mem_affineSpan_triple_inter p
    (d₀ : EuclideanSpace ℝ (Fin 3)) (φ a₁) (φ a₂) (φ b₁) (φ b₂) ha hb hb₁
  refine ⟨f, hf, fun x h₁ h₂ h₃ h₄ w w' hw hw1 hw' hw'1 heq hzS => ?_⟩
  obtain ⟨t, ht⟩ := hd₀ ⟨_ -ᵥ p, AffineSubspace.vsub_mem_direction hzS hp⟩
  have hz : ∑ u ∈ α, w u • Function.update φ v x u = p + t • (d₀ : EuclideanSpace ℝ (Fin 3)) := by
    have h := congrArg Subtype.val ht
    simp only [Submodule.coe_smul] at h
    rw [h, vsub_eq_sub]
    abel
  have himg : ∀ {γ : Finset ι} {c₁ c₂ : ι}, γ.erase v = {c₁, c₂} →
      Function.update φ v x '' ↑(γ.erase v) = {φ c₁, φ c₂} := by
    intro γ c₁ c₂ hγ
    have hc₁ : c₁ ∈ γ.erase v := by
      rw [hγ]
      exact Finset.mem_insert_self _ _
    have hc₂ : c₂ ∈ γ.erase v := by
      rw [hγ]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [hγ, Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton,
      Function.update_of_ne (Finset.ne_of_mem_erase hc₁),
      Function.update_of_ne (Finset.ne_of_mem_erase hc₂)]
  have hxa := mem_affineSpan_insert_image_erase_of_sum_smul hvα hw1 (hw v hvα).ne'
    (Function.update φ v x)
  have hxb := mem_affineSpan_insert_image_erase_of_sum_smul hvβ hw'1 (hw' v hvβ).ne'
    (Function.update φ v x)
  rw [Function.update_self, himg hα, hz] at hxa
  rw [Function.update_self, himg hβ, ← heq, hz] at hxb
  rcases hfx t x hxa hxb with h | h | h | h
  · exact h₁ h
  · exact h₂ h
  · exact h₃ h
  · exact h₄ h

end Shared

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Helpers

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finrank_direction_affineSpan_image_add_one_of_affineIndependent {s : Finset ι}
    {φ : ι → E} (hs : AffineIndependent ℝ (fun u : s => φ u)) (hne : s.Nonempty) :
    Module.finrank ℝ (affineSpan ℝ (φ '' ↑s)).direction + 1 = s.card := by
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by have := hne.card_pos; omega⟩
  have h := hs.finrank_vectorSpan (n := n) (by rw [Fintype.card_coe]; exact hn)
  have hrange : Set.range (fun u : s => φ u) = φ '' ↑s := by
    ext y
    simp
  rw [hrange] at h
  rw [direction_affineSpan, h, hn]

theorem ne_of_affineIndependent_of_mem {s : Finset ι} {φ : ι → E}
    (hs : AffineIndependent ℝ (fun u : s => φ u)) {a b : ι} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : φ a ≠ φ b := fun h =>
  hab (congrArg Subtype.val (hs.injective
    (show (fun u : s => φ u) ⟨a, ha⟩ = (fun u : s => φ u) ⟨b, hb⟩ from h)))

theorem notMem_affineSpan_pair_of_affineIndependent {s : Finset ι} {φ : ι → E}
    (hs : AffineIndependent ℝ (fun u : s => φ u)) {a₁ a₂ b : ι} (h₁ : a₁ ∈ s) (h₂ : a₂ ∈ s)
    (hb : b ∈ s) (hb₁ : b ≠ a₁) (hb₂ : b ≠ a₂) : φ b ∉ line[ℝ, φ a₁, φ a₂] := by
  have h := hs.notMem_affineSpan_sdiff ⟨b, hb⟩ {⟨a₁, h₁⟩, ⟨a₂, h₂⟩}
  have hdiff : ({⟨a₁, h₁⟩, ⟨a₂, h₂⟩} : Set s) \ {⟨b, hb⟩} = {⟨a₁, h₁⟩, ⟨a₂, h₂⟩} := by
    apply sdiff_singleton_eq_self
    rintro (h | h)
    · exact hb₁ (congrArg Subtype.val h)
    · exact hb₂ (congrArg Subtype.val h)
  rw [hdiff, image_insert_eq, image_singleton] at h
  exact h

theorem finrank_vectorSpan_pair_le_one (p q : E) :
    Module.finrank ℝ (vectorSpan ℝ ({p, q} : Set E)) ≤ 1 := by
  rw [vectorSpan_pair]
  by_cases h : p -ᵥ q = 0
  · rw [h, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
    omega
  · rw [finrank_span_singleton h]

theorem finrank_vectorSpan_triple_le_two (p q r : E) :
    Module.finrank ℝ (vectorSpan ℝ ({p, q, r} : Set E)) ≤ 2 := by
  have h := finrank_vectorSpan_insert_le_set ℝ ({q, r} : Set E) p
  have h' := finrank_vectorSpan_pair_le_one q r
  omega

theorem dimH_coe_le_finrank_direction [FiniteDimensional ℝ E] (A : AffineSubspace ℝ E) :
    dimH (A : Set E) ≤ Module.finrank ℝ A.direction := by
  rcases (A : Set E).eq_empty_or_nonempty with hA | hA
  · rw [hA, dimH_empty]
    exact zero_le
  · rw [Real.Convex.dimH_eq_finrank_vectorSpan A.convex hA,
      ← AffineSubspace.direction_eq_vectorSpan]

theorem dimH_lt_three_of_finrank_direction_le_two
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) (h : Module.finrank ℝ A.direction ≤ 2) :
    dimH (A : Set (EuclideanSpace ℝ (Fin 3))) < 3 := by
  calc dimH (A : Set (EuclideanSpace ℝ (Fin 3))) ≤ Module.finrank ℝ A.direction :=
        dimH_coe_le_finrank_direction A
    _ ≤ ((2 : ℕ) : ENNReal) := by exact_mod_cast h
    _ < 3 := by norm_num

theorem dimH_lt_two_of_finrank_direction_le_one
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) (h : Module.finrank ℝ A.direction ≤ 1) :
    dimH (A : Set (EuclideanSpace ℝ (Fin 3))) < 2 := by
  calc dimH (A : Set (EuclideanSpace ℝ (Fin 3))) ≤ Module.finrank ℝ A.direction :=
        dimH_coe_le_finrank_direction A
    _ ≤ ((1 : ℕ) : ENNReal) := by exact_mod_cast h
    _ < 2 := by norm_num

theorem dimH_range_lt_three {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ 1 f) :
    dimH (range f) < 3 := by
  have h := (hf.differentiable one_ne_zero).dimH_range_le
  rw [Module.finrank_prod, Module.finrank_self] at h
  calc dimH (range f) ≤ ((1 + 1 : ℕ) : ENNReal) := h
    _ < 3 := by norm_num

theorem guard_update_of_forall_notMem_affineSpan [DecidableEq ι] {U Vf Bv T : Finset ι}
    {Afz : Set ι} [DecidablePred (· ∈ Afz)] (hVf : ∀ u, u ∈ Vf ↔ u ∈ U ∧ u ∉ Afz) {v : ι}
    (hvV : v ∈ Vf) {φ : ι → E}
    (hguard : ∀ s ⊆ U, (∀ u ∈ s, u ∈ Vf → u ∈ T) → s.card ≤ 4 → (s ∩ Bv).card ≤ 3 →
      AffineIndependent ℝ (fun u : s.filter (· ∈ Afz) => φ u) →
        AffineIndependent ℝ (fun u : s => φ u))
    {x : E} (hx : ∀ s ⊆ U, v ∈ s → (∀ u ∈ s, u ∈ Vf → u ∈ insert v T) → s.card ≤ 4 →
      (s ∩ Bv).card ≤ 3 → x ∉ affineSpan ℝ (φ '' ↑(s.erase v))) :
    ∀ s ⊆ U, (∀ u ∈ s, u ∈ Vf → u ∈ insert v T) → s.card ≤ 4 → (s ∩ Bv).card ≤ 3 →
      AffineIndependent ℝ (fun u : s.filter (· ∈ Afz) => Function.update φ v x u) →
        AffineIndependent ℝ (fun u : s => Function.update φ v x u) := by
  intro s hsU hfree h4 h3 hfrz
  have hvA : v ∉ Afz := ((hVf v).mp hvV).2
  have hfrz' : AffineIndependent ℝ (fun u : s.filter (· ∈ Afz) => φ u) := by
    have heq : (fun u : s.filter (· ∈ Afz) => Function.update φ v x u) =
        fun u : s.filter (· ∈ Afz) => φ u :=
      funext fun u => Function.update_of_ne
        (fun h : (u : ι) = v => hvA (h ▸ (Finset.mem_filter.mp u.2).2)) x φ
    rwa [heq] at hfrz
  by_cases hvs : v ∈ s
  · have hs' : AffineIndependent ℝ (fun u : s.erase v => φ u) := by
      refine hguard (s.erase v) ((Finset.erase_subset v s).trans hsU) (fun u hu huV => ?_)
        (Finset.card_erase_le.trans h4) ((Finset.card_le_card fun u hu =>
          Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_inter.mp hu).1,
            (Finset.mem_inter.mp hu).2⟩).trans h3) ?_
      · exact (Finset.mem_insert.mp (hfree u (Finset.mem_of_mem_erase hu) huV)).resolve_left
          (Finset.ne_of_mem_erase hu)
      · have hf : (s.erase v).filter (· ∈ Afz) = s.filter (· ∈ Afz) := by
          rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
          intro h
          exact hvA (Finset.mem_filter.mp h).2
        rw [hf]
        exact hfrz'
    exact affineIndependent_update_of_notMem_affineSpan_erase hvs hs' (hx s hsU hvs hfree h4 h3)
  · have hs : AffineIndependent ℝ (fun u : s => φ u) :=
      hguard s hsU (fun u hu huV => (Finset.mem_insert.mp (hfree u hu huV)).resolve_left
        fun h => hvs (h ▸ hu)) h4 h3 hfrz'
    have heq : (fun u : s => Function.update φ v x u) = fun u : s => φ u :=
      funext fun u => Function.update_of_ne (fun h : (u : ι) = v => hvs (h ▸ u.2)) x φ
    rw [heq]
    exact hs

end Helpers

section Clauses

variable {ι : Type*} [DecidableEq ι]

theorem exists_dimH_lt_tri_update {ιS : Type*} [Finite ιS] {Bv T : Finset ι} {v : ι}
    (φ : ι → EuclideanSpace ℝ (Fin 3)) (S : ιS → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hS : ∀ j, Module.finrank ℝ (S j).direction = 1) (hline : ∀ u ∈ T, ∀ j, φ u ∉ S j)
    (htri : ∀ β ⊆ T, β.card = 3 → ¬β ⊆ Bv → ∀ j, ¬S j ≤ affineSpan ℝ (φ '' ↑β)) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), dimH B < 3 ∧ ∀ x, x ∉ B →
      ∀ β ⊆ insert v T, β.card = 3 → ¬β ⊆ Bv → ∀ j,
        ¬S j ≤ affineSpan ℝ (Function.update φ v x '' ↑β) := by
  have hK : {k : Finset ι × ιS | k.1 ⊆ insert v T}.Finite :=
    ((insert v T).powerset.finite_toSet.prod finite_univ).subset
      fun k hk => ⟨Finset.mem_powerset.mpr hk, mem_univ _⟩
  refine (exists_dimH_inter_lt_forall_of_finite hK univ (c := 3) (by norm_num)
    (fun k x => k.1.card = 3 → ¬k.1 ⊆ Bv →
      ¬S k.2 ≤ affineSpan ℝ (Function.update φ v x '' ↑k.1)) ?_).elim fun B hBB =>
    ⟨B, by simpa using hBB.1, fun x hx β hβ h3 hβB j =>
      hBB.2 x (mem_univ x) hx (β, j) hβ h3 hβB⟩
  rintro ⟨β, j⟩ hβ
  change β ⊆ insert v T at hβ
  by_cases hvβ : v ∈ β
  · by_cases h3 : β.card = 3
    · obtain ⟨b, hb⟩ : (β.erase v).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hvβ, h3]
        norm_num
      have hbT : b ∈ T := (Finset.mem_insert.mp (hβ (Finset.mem_of_mem_erase hb))).resolve_left
        (Finset.ne_of_mem_erase hb)
      obtain ⟨A, hA, hAx⟩ := exists_affineSubspace_not_le_affineSpan_update hvβ
        (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb) h3.le φ (S j) (hS j)
        (hline b hbT j)
      exact ⟨A, by rw [inter_univ]; exact dimH_lt_three_of_finrank_direction_le_two A hA,
        fun x _ hx _ _ => hAx x hx⟩
    · exact ⟨∅, by simp, fun x _ _ h => absurd h h3⟩
  · refine ⟨∅, by simp, fun x _ _ h3 hβB => ?_⟩
    have himg : Function.update φ v x '' ↑β = φ '' ↑β :=
      image_congr fun u hu => Function.update_of_ne (fun h : u = v => hvβ (h ▸ hu)) x φ
    rw [himg]
    exact htri β (fun u hu => (Finset.mem_insert.mp (hβ hu)).resolve_left
      fun h => hvβ (h ▸ hu)) h3 hβB j

theorem exists_dimH_lt_skeleton_update {ιS : Type*} [Finite ιS] {Bv T : Finset ι} {v : ι}
    (hvB : v ∉ Bv) (φ : ι → EuclideanSpace ℝ (Fin 3))
    (S : ιS → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hS : ∀ j, Module.finrank ℝ (S j).direction = 1)
    (hind : ∀ s ⊆ T, s.card ≤ 3 → AffineIndependent ℝ (fun u : s => φ u))
    (hline : ∀ u ∈ T, ∀ j, φ u ∉ S j)
    (htri : ∀ β ⊆ T, β.card = 3 → ¬β ⊆ Bv → ∀ j, ¬S j ≤ affineSpan ℝ (φ '' ↑β))
    (hskel : ∀ α ⊆ T, ∀ β ⊆ T,
      ((α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
        (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β) ∨
        (α.card = 2 ∧ β.card = 2 ∧ α ⊆ Bv ∧ β ⊆ Bv ∧ Disjoint α β)) →
      ∀ j (w w' : ι → ℝ), (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
        ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
          ∑ u ∈ α, w u • φ u ∉ S j) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), dimH B < 3 ∧ ∀ x, x ∉ B →
      ∀ α ⊆ insert v T, ∀ β ⊆ insert v T,
        ((α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
          (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β) ∨
          (α.card = 2 ∧ β.card = 2 ∧ α ⊆ Bv ∧ β ⊆ Bv ∧ Disjoint α β)) →
        ∀ j (w w' : ι → ℝ), (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
          ∑ u ∈ β, w' u = 1 →
          ∑ u ∈ α, w u • Function.update φ v x u = ∑ u ∈ β, w' u • Function.update φ v x u →
            ∑ u ∈ α, w u • Function.update φ v x u ∉ S j := by
  have hsubT : ∀ γ ⊆ insert v T, v ∉ γ → γ ⊆ T := fun γ hγ hv u hu =>
    (Finset.mem_insert.mp (hγ hu)).resolve_left fun h => hv (h ▸ hu)
  have hsumeq : ∀ (γ : Finset ι), v ∉ γ → ∀ (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      ∑ u ∈ γ, w u • Function.update φ v x u = ∑ u ∈ γ, w u • φ u := fun γ hv w x =>
    Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (fun h : u = v => hv (h ▸ hu))]
  have hsub3 : ∀ γ ⊆ T, γ.card = 3 → ¬γ ⊆ Bv → ∀ j,
      ((S j : Set (EuclideanSpace ℝ (Fin 3))) ∩ affineSpan ℝ (φ '' ↑γ)).Subsingleton :=
    fun γ hγ h3 hB j => inter_subsingleton_of_not_le (hS j).le (htri γ hγ h3 hB j)
  have hsub2 : ∀ γ ⊆ T, γ.card = 2 → ∀ j,
      ((S j : Set (EuclideanSpace ℝ (Fin 3))) ∩ affineSpan ℝ (φ '' ↑γ)).Subsingleton := by
    intro γ hγ h2 j
    obtain ⟨b, hb⟩ : γ.Nonempty := by
      rw [← Finset.card_pos, h2]
      norm_num
    have hrank : Module.finrank ℝ (affineSpan ℝ (φ '' ↑γ)).direction ≤ 1 := by
      have := finrank_direction_affineSpan_image_lt_card ⟨b, hb⟩ φ
      omega
    have hnle : ¬affineSpan ℝ (φ '' ↑γ) ≤ S j := fun hle =>
      hline b (hγ hb) j (hle (subset_affineSpan ℝ _ (mem_image_of_mem φ hb)))
    rw [inter_comm]
    exact inter_subsingleton_of_not_le hrank hnle
  have hK : {k : Finset ι × Finset ι × ιS | k.1 ⊆ insert v T ∧ k.2.1 ⊆ insert v T}.Finite :=
    ((insert v T).powerset.finite_toSet.prod
      ((insert v T).powerset.finite_toSet.prod finite_univ)).subset
      fun k hk => ⟨Finset.mem_powerset.mpr hk.1, Finset.mem_powerset.mpr hk.2, mem_univ _⟩
  refine (exists_dimH_inter_lt_forall_of_finite hK univ (c := 3) (by norm_num)
    (fun k x => ((k.1.card = 3 ∧ k.2.1.card = 3 ∧ ¬k.1 ⊆ Bv ∧ ¬k.2.1 ⊆ Bv ∧
        (k.1 ∩ k.2.1).card ≤ 1) ∨
        (k.1.card = 3 ∧ ¬k.1 ⊆ Bv ∧ k.2.1.card = 2 ∧ Disjoint k.1 k.2.1) ∨
        (k.1.card = 2 ∧ k.2.1.card = 2 ∧ k.1 ⊆ Bv ∧ k.2.1 ⊆ Bv ∧ Disjoint k.1 k.2.1)) →
      ∀ (w w' : ι → ℝ), (∀ u ∈ k.1, 0 < w u) → ∑ u ∈ k.1, w u = 1 →
        (∀ u ∈ k.2.1, 0 < w' u) → ∑ u ∈ k.2.1, w' u = 1 →
        ∑ u ∈ k.1, w u • Function.update φ v x u =
          ∑ u ∈ k.2.1, w' u • Function.update φ v x u →
          ∑ u ∈ k.1, w u • Function.update φ v x u ∉ S k.2.2) ?_).elim fun B hBB =>
    ⟨B, by simpa using hBB.1, fun x hx α hα β hβ hk j w w' =>
      hBB.2 x (mem_univ x) hx (α, β, j) ⟨hα, hβ⟩ hk w w'⟩
  rintro ⟨α, β, j⟩ ⟨hα, hβ⟩
  change α ⊆ insert v T at hα
  change β ⊆ insert v T at hβ
  dsimp only
  by_cases hvα : v ∈ α <;> by_cases hvβ : v ∈ β
  · by_cases hTT : α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1
    · obtain ⟨h3α, h3β, -, -, hint⟩ := hTT
      have hαβ : ∀ u ∈ α, u ∈ β → u = v := fun u hu hu' =>
        Finset.card_le_one.mp hint u (Finset.mem_inter.mpr ⟨hu, hu'⟩) v
          (Finset.mem_inter.mpr ⟨hvα, hvβ⟩)
      obtain ⟨a₁, a₂, ha₁₂, hαe⟩ := Finset.card_eq_two.mp
        (by rw [Finset.card_erase_of_mem hvα, h3α] : (α.erase v).card = 2)
      obtain ⟨b₁, b₂, hb₁₂, hβe⟩ := Finset.card_eq_two.mp
        (by rw [Finset.card_erase_of_mem hvβ, h3β] : (β.erase v).card = 2)
      have ha₁ : a₁ ∈ α.erase v := by
        rw [hαe]
        exact Finset.mem_insert_self _ _
      have ha₂ : a₂ ∈ α.erase v := by
        rw [hαe]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hb₁ : b₁ ∈ β.erase v := by
        rw [hβe]
        exact Finset.mem_insert_self _ _
      have hb₂ : b₂ ∈ β.erase v := by
        rw [hβe]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hT : ∀ {γ : Finset ι} {u : ι}, γ ⊆ insert v T → u ∈ γ.erase v → u ∈ T :=
        fun hγ hu => (Finset.mem_insert.mp (hγ (Finset.mem_of_mem_erase hu))).resolve_left
          (Finset.ne_of_mem_erase hu)
      have hb₁α : b₁ ∉ α := fun h =>
        Finset.ne_of_mem_erase hb₁ (hαβ b₁ h (Finset.mem_of_mem_erase hb₁))
      have hb₁a₁ : b₁ ≠ a₁ := fun h => hb₁α (h ▸ Finset.mem_of_mem_erase ha₁)
      have hb₁a₂ : b₁ ≠ a₂ := fun h => hb₁α (h ▸ Finset.mem_of_mem_erase ha₂)
      have hA3 := hind {a₁, a₂, b₁} (by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hT hα ha₁
        · exact hT hα ha₂
        · exact hT hβ hb₁) Finset.card_le_three
      have hB2 := hind {b₁, b₂} (by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hT hβ hb₁
        · exact hT hβ hb₂) (Finset.card_le_two.trans (by norm_num))
      have hne_a : φ a₁ ≠ φ a₂ := ne_of_affineIndependent_of_mem hA3 (by simp) (by simp) ha₁₂
      have hne_b : φ b₁ ≠ φ b₂ := ne_of_affineIndependent_of_mem hB2 (by simp) (by simp) hb₁₂
      have hline₁ : φ b₁ ∉ line[ℝ, φ a₁, φ a₂] :=
        notMem_affineSpan_pair_of_affineIndependent hA3 (by simp) (by simp) (by simp) hb₁a₁ hb₁a₂
      obtain ⟨f, hf, hfx⟩ := exists_contDiff_sum_smul_notMem_of_shared_vertex hvα hvβ hαe hβe φ
        hne_a hne_b hline₁ (S j) (hS j)
      refine ⟨(line[ℝ, φ a₁, φ a₂] : Set (EuclideanSpace ℝ (Fin 3))) ∪ line[ℝ, φ b₁, φ b₂] ∪
        affineSpan ℝ {φ a₁, φ a₂, φ b₁} ∪ range f, ?_, ?_⟩
      · rw [inter_univ, dimH_union, dimH_union, dimH_union]
        refine max_lt (max_lt (max_lt ?_ ?_) ?_) (dimH_range_lt_three hf)
        · refine dimH_lt_three_of_finrank_direction_le_two _ ?_
          rw [direction_affineSpan]
          exact (finrank_vectorSpan_pair_le_one _ _).trans (by norm_num)
        · refine dimH_lt_three_of_finrank_direction_le_two _ ?_
          rw [direction_affineSpan]
          exact (finrank_vectorSpan_pair_le_one _ _).trans (by norm_num)
        · refine dimH_lt_three_of_finrank_direction_le_two _ ?_
          rw [direction_affineSpan]
          exact finrank_vectorSpan_triple_le_two _ _ _
      · intro x _ hx _ w w' hw hw1 hw' hw'1 heq
        exact hfx x (fun h => hx (Or.inl (Or.inl (Or.inl h))))
          (fun h => hx (Or.inl (Or.inl (Or.inr h)))) (fun h => hx (Or.inl (Or.inr h)))
          (fun h => hx (Or.inr h)) w w' hw hw1 hw' hw'1 heq
    · refine ⟨∅, by simp, fun x _ _ hk => ?_⟩
      rcases hk with h | ⟨_, _, _, hdisj⟩ | ⟨_, _, _, _, hdisj⟩
      · exact absurd h hTT
      · exact absurd hvβ (Finset.disjoint_left.mp hdisj hvα)
      · exact absurd hvβ (Finset.disjoint_left.mp hdisj hvα)
  · have hβT := hsubT β hβ hvβ
    by_cases hk : (α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
        (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β)
    · have hsubs : ((S j : Set (EuclideanSpace ℝ (Fin 3))) ∩
          affineSpan ℝ (φ '' ↑β)).Subsingleton := by
        rcases hk with ⟨_, h3β, _, hβB, _⟩ | ⟨_, _, h2β, _⟩
        · exact hsub3 β hβT h3β hβB j
        · exact hsub2 β hβT h2β j
      obtain ⟨A, hA, hAx⟩ :=
        exists_affineSubspace_sum_smul_notMem_of_inter_subsingleton hvα hvβ φ (S j) hsubs
      have hα3 : α.card ≤ 3 := by
        rcases hk with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      exact ⟨A, by rw [inter_univ]; exact dimH_lt_three_of_finrank_direction_le_two A (by omega),
        fun x _ hx _ w w' hw hw1 _ hw'1 heq => hAx x hx w w' hw hw1 hw'1 heq⟩
    · refine ⟨∅, by simp, fun x _ _ hk' => ?_⟩
      rcases hk' with h | h | ⟨_, _, hαB, _, _⟩
      · exact absurd (Or.inl h) hk
      · exact absurd (Or.inr h) hk
      · exact absurd (hαB hvα) hvB
  · have hαT := hsubT α hα hvα
    by_cases hk : (α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
        (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β)
    · have hsubs : ((S j : Set (EuclideanSpace ℝ (Fin 3))) ∩
          affineSpan ℝ (φ '' ↑α)).Subsingleton := by
        rcases hk with ⟨h3α, _, hαB, _, _⟩ | ⟨h3α, hαB, _, _⟩
        · exact hsub3 α hαT h3α hαB j
        · exact hsub3 α hαT h3α hαB j
      obtain ⟨A, hA, hAx⟩ :=
        exists_affineSubspace_sum_smul_notMem_of_inter_subsingleton hvβ hvα φ (S j) hsubs
      have hβ3 : β.card ≤ 3 := by
        rcases hk with ⟨_, h, _⟩ | ⟨_, _, h, _⟩ <;> omega
      refine ⟨A, by rw [inter_univ]; exact dimH_lt_three_of_finrank_direction_le_two A (by omega),
        fun x _ hx _ w w' _ hw1 hw' hw'1 heq => ?_⟩
      rw [heq]
      exact hAx x hx w' w hw' hw'1 hw1 heq.symm
    · refine ⟨∅, by simp, fun x _ _ hk' => ?_⟩
      rcases hk' with h | h | ⟨_, _, _, hβB, _⟩
      · exact absurd (Or.inl h) hk
      · exact absurd (Or.inr h) hk
      · exact absurd (hβB hvβ) hvB
  · refine ⟨∅, by simp, fun x _ _ hk w w' hw hw1 hw' hw'1 heq => ?_⟩
    rw [hsumeq α hvα w x] at heq ⊢
    rw [hsumeq β hvβ w' x] at heq
    exact hskel α (hsubT α hα hvα) β (hsubT β hβ hvβ) hk j w w' hw hw1 hw' hw'1 heq

theorem exists_dimH_lt_fold_update {ιP : Type*} [Finite ιP] {Bv T : Finset ι} {v : ι}
    (φ : ι → EuclideanSpace ℝ (Fin 3)) (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    (P : ιP → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hind : ∀ s ⊆ T, s.card ≤ 3 → AffineIndependent ℝ (fun u : s => φ u))
    (hplane : ∀ u ∈ T, ∀ j, (u ∈ Bv → ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j) → φ u ∉ P j)
    (hfold : ∀ α ⊆ T, ∀ β ⊆ T, α.card = 3 → ¬α ⊆ Bv → β.card = 2 → ¬β ⊆ Bv →
      Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
        ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
          ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
            ∑ u ∈ α, w u • φ u ∉ P j) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), dimH B < 3 ∧ ∀ x, x ∉ B →
      ∀ α ⊆ insert v T, ∀ β ⊆ insert v T, α.card = 3 → ¬α ⊆ Bv → β.card = 2 → ¬β ⊆ Bv →
        Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
          ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
            ∑ u ∈ β, w' u = 1 →
            ∑ u ∈ α, w u • Function.update φ v x u =
              ∑ u ∈ β, w' u • Function.update φ v x u →
              ∑ u ∈ α, w u • Function.update φ v x u ∉ P j := by
  have hsubT : ∀ γ ⊆ insert v T, v ∉ γ → γ ⊆ T := fun γ hγ hv u hu =>
    (Finset.mem_insert.mp (hγ hu)).resolve_left fun h => hv (h ▸ hu)
  have hsumeq : ∀ (γ : Finset ι), v ∉ γ → ∀ (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      ∑ u ∈ γ, w u • Function.update φ v x u = ∑ u ∈ γ, w u • φ u := fun γ hv w x =>
    Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (fun h : u = v => hv (h ▸ hu))]
  have hK : {k : Finset ι × Finset ι × ιP | k.1 ⊆ insert v T ∧ k.2.1 ⊆ insert v T}.Finite :=
    ((insert v T).powerset.finite_toSet.prod
      ((insert v T).powerset.finite_toSet.prod finite_univ)).subset
      fun k hk => ⟨Finset.mem_powerset.mpr hk.1, Finset.mem_powerset.mpr hk.2, mem_univ _⟩
  refine (exists_dimH_inter_lt_forall_of_finite hK univ (c := 3) (by norm_num)
    (fun k x => k.1.card = 3 → ¬k.1 ⊆ Bv → k.2.1.card = 2 → ¬k.2.1 ⊆ Bv →
      Disjoint k.1 k.2.1 → ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P k.2.2 →
        ∀ w w' : ι → ℝ, (∀ u ∈ k.1, 0 < w u) → ∑ u ∈ k.1, w u = 1 →
          (∀ u ∈ k.2.1, 0 < w' u) → ∑ u ∈ k.2.1, w' u = 1 →
          ∑ u ∈ k.1, w u • Function.update φ v x u =
            ∑ u ∈ k.2.1, w' u • Function.update φ v x u →
            ∑ u ∈ k.1, w u • Function.update φ v x u ∉ P k.2.2) ?_).elim fun B hBB =>
    ⟨B, by simpa using hBB.1, fun x hx α hα β hβ h3 hαB h2 hβB hd j =>
      hBB.2 x (mem_univ x) hx (α, β, j) ⟨hα, hβ⟩ h3 hαB h2 hβB hd⟩
  rintro ⟨α, β, j⟩ ⟨hα, hβ⟩
  change α ⊆ insert v T at hα
  change β ⊆ insert v T at hβ
  dsimp only
  by_cases hvα : v ∈ α <;> by_cases hvβ : v ∈ β
  · exact ⟨∅, by simp, fun x _ _ _ _ _ _ hd => absurd hvβ (Finset.disjoint_left.mp hd hvα)⟩
  · have hβT := hsubT β hβ hvβ
    by_cases hk : α.card = 3 ∧ β.card = 2 ∧ ¬β ⊆ Bv
    · obtain ⟨h3α, h2β, hβB⟩ := hk
      obtain ⟨b, hbβ, hbB⟩ := Finset.not_subset.mp hβB
      have hbP : φ b ∉ P j := hplane b (hβT hbβ) j fun h => absurd h hbB
      have hrank : Module.finrank ℝ (affineSpan ℝ (φ '' ↑β)).direction ≤ 1 := by
        have := finrank_direction_affineSpan_image_lt_card ⟨b, hbβ⟩ φ
        omega
      have hnle : ¬affineSpan ℝ (φ '' ↑β) ≤ P j := fun hle =>
        hbP (hle (subset_affineSpan ℝ _ (mem_image_of_mem φ hbβ)))
      have hsubs : ((P j : Set (EuclideanSpace ℝ (Fin 3))) ∩
          affineSpan ℝ (φ '' ↑β)).Subsingleton := by
        rw [inter_comm]
        exact inter_subsingleton_of_not_le hrank hnle
      obtain ⟨A, hA, hAx⟩ :=
        exists_affineSubspace_sum_smul_notMem_of_inter_subsingleton hvα hvβ φ (P j) hsubs
      exact ⟨A, by rw [inter_univ]; exact dimH_lt_three_of_finrank_direction_le_two A (by omega),
        fun x _ hx _ _ _ _ _ _ w w' hw hw1 _ hw'1 heq => hAx x hx w w' hw hw1 hw'1 heq⟩
    · exact ⟨∅, by simp, fun x _ _ h3 _ h2 hβB => absurd ⟨h3, h2, hβB⟩ hk⟩
  · have hαT := hsubT α hα hvα
    by_cases hk : α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2
    · obtain ⟨h3α, hαB, h2β⟩ := hk
      obtain ⟨b, hβe⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_erase_of_mem hvβ, h2β] : (β.erase v).card = 1)
      obtain ⟨a, haα, haB⟩ := Finset.not_subset.mp hαB
      have haP : φ a ∉ P j := hplane a (hαT haα) j fun h => absurd h haB
      have hαind := hind α hαT h3α.le
      have hαrank := finrank_direction_affineSpan_image_add_one_of_affineIndependent hαind
        ⟨a, haα⟩
      have hnle : ¬affineSpan ℝ (φ '' ↑α) ≤ P j := fun hle =>
        haP (hle (subset_affineSpan ℝ _ (mem_image_of_mem φ haα)))
      have hPA : Module.finrank ℝ (P j ⊓ affineSpan ℝ (φ '' ↑α)).direction ≤ 1 := by
        have := finrank_direction_inf_lt_of_not_le (by omega) hnle
        omega
      obtain ⟨A, hA, hAx⟩ :=
        exists_affineSubspace_sum_smul_notMem_of_erase_eq_singleton hvβ hβe hvα φ (P j) hPA
      exact ⟨A, by rw [inter_univ]; exact dimH_lt_three_of_finrank_direction_le_two A hA,
        fun x _ hx _ _ _ _ _ _ w w' _ hw1 hw' hw'1 heq => hAx x hx w w' hw1 hw' hw'1 heq⟩
    · exact ⟨∅, by simp, fun x _ _ h3 hαB h2 => absurd ⟨h3, hαB, h2⟩ hk⟩
  · refine ⟨∅, by simp, fun x _ _ h3 hαB h2 hβB hd hker w w' hw hw1 hw' hw'1 heq => ?_⟩
    rw [hsumeq α hvα w x] at heq ⊢
    rw [hsumeq β hvβ w' x] at heq
    exact hfold α (hsubT α hα hvα) β (hsubT β hβ hvβ) h3 hαB h2 hβB hd j hker w w' hw hw1 hw'
      hw'1 heq

theorem exists_dimH_lt_cross_update {ιP : Type*} [Finite ιP] {Bv T : Finset ι} {v : ι}
    (φ : ι → EuclideanSpace ℝ (Fin 3)) (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    (P : ιP → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hind : ∀ s ⊆ T, s.card ≤ 3 → AffineIndependent ℝ (fun u : s => φ u))
    (hplane : ∀ u ∈ T, ∀ j, (u ∈ Bv → ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j) → φ u ∉ P j)
    (hcross : ∀ α ⊆ T, ∀ β ⊆ T, α.card = 3 → β.card = 3 → ¬α ⊆ Bv → ¬β ⊆ Bv →
      Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
        ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
          ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
            ∑ u ∈ α, w u • φ u ∈ P j →
              ¬affineSpan ℝ (φ '' ↑α) ⊓ affineSpan ℝ (φ '' ↑β) ≤ P j) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), dimH B < 3 ∧ ∀ x, x ∉ B →
      ∀ α ⊆ insert v T, ∀ β ⊆ insert v T, α.card = 3 → β.card = 3 → ¬α ⊆ Bv → ¬β ⊆ Bv →
        Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
          ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
            ∑ u ∈ β, w' u = 1 →
            ∑ u ∈ α, w u • Function.update φ v x u =
              ∑ u ∈ β, w' u • Function.update φ v x u →
              ∑ u ∈ α, w u • Function.update φ v x u ∈ P j →
                ¬affineSpan ℝ (Function.update φ v x '' ↑α) ⊓
                  affineSpan ℝ (Function.update φ v x '' ↑β) ≤ P j := by
  have hsubT : ∀ γ ⊆ insert v T, v ∉ γ → γ ⊆ T := fun γ hγ hv u hu =>
    (Finset.mem_insert.mp (hγ hu)).resolve_left fun h => hv (h ▸ hu)
  have hsumeq : ∀ (γ : Finset ι), v ∉ γ → ∀ (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      ∑ u ∈ γ, w u • Function.update φ v x u = ∑ u ∈ γ, w u • φ u := fun γ hv w x =>
    Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (fun h : u = v => hv (h ▸ hu))]
  have himgeq : ∀ (γ : Finset ι), v ∉ γ → ∀ x : EuclideanSpace ℝ (Fin 3),
      Function.update φ v x '' ↑γ = φ '' ↑γ := fun γ hv x =>
    image_congr fun u hu => Function.update_of_ne (fun h : u = v => hv (h ▸ hu)) x φ
  have hbad : ∀ γ δ : Finset ι, v ∈ γ → v ∉ δ → γ ⊆ insert v T → δ ⊆ T → γ.card = 3 →
      δ.card = 3 → ¬δ ⊆ Bv → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
      ∃ B : Set (EuclideanSpace ℝ (Fin 3)), dimH B < 3 ∧ ∀ x, x ∉ B →
        ∀ w w' : ι → ℝ, ∑ u ∈ γ, w u = 1 → ∑ u ∈ δ, w' u = 1 →
          ∑ u ∈ γ, w u • Function.update φ v x u =
            ∑ u ∈ δ, w' u • Function.update φ v x u →
            ¬affineSpan ℝ (Function.update φ v x '' ↑γ) ⊓
              affineSpan ℝ (Function.update φ v x '' ↑δ) ≤ P j := by
    intro γ δ hvγ hvδ hγ hδ h3γ h3δ hδB j hker
    obtain ⟨a₁, a₂, ha₁₂, hγe⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem hvγ, h3γ] : (γ.erase v).card = 2)
    have hT : ∀ {u : ι}, u ∈ γ.erase v → u ∈ T := fun hu =>
      (Finset.mem_insert.mp (hγ (Finset.mem_of_mem_erase hu))).resolve_left
        (Finset.ne_of_mem_erase hu)
    have ha₁ : a₁ ∈ γ.erase v := by
      rw [hγe]
      exact Finset.mem_insert_self _ _
    have ha₂ : a₂ ∈ γ.erase v := by
      rw [hγe]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hA2 := hind {a₁, a₂} (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hT ha₁
      · exact hT ha₂) (Finset.card_le_two.trans (by norm_num))
    have hne : φ a₁ ≠ φ a₂ := ne_of_affineIndependent_of_mem hA2 (by simp) (by simp) ha₁₂
    have ha₁P : φ a₁ ∉ P j := hplane a₁ (hT ha₁) j fun _ => hker
    have hδind := hind δ hδ h3δ.le
    obtain ⟨b, hbδ, hbB⟩ := Finset.not_subset.mp hδB
    have hδrank := finrank_direction_affineSpan_image_add_one_of_affineIndependent hδind
      ⟨b, hbδ⟩
    have hbP : φ b ∉ P j := hplane b (hδ hbδ) j fun h => absurd h hbB
    have hnle : ¬affineSpan ℝ (φ '' ↑δ) ≤ P j := fun hle =>
      hbP (hle (subset_affineSpan ℝ _ (mem_image_of_mem φ hbδ)))
    have hδP : Module.finrank ℝ (affineSpan ℝ (φ '' ↑δ) ⊓ P j).direction ≤ 1 := by
      have := finrank_direction_inf_lt_of_not_le (by omega) hnle
      rw [inf_comm]
      omega
    refine ⟨(line[ℝ, φ a₁, φ a₂] : Set (EuclideanSpace ℝ (Fin 3))) ∪
      affineSpan ℝ (insert (φ a₁) ((affineSpan ℝ (φ '' ↑δ) ⊓ P j :
        AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))),
      ?_, ?_⟩
    · rw [dimH_union]
      refine max_lt ?_ ?_
      · refine dimH_lt_three_of_finrank_direction_le_two _ ?_
        rw [direction_affineSpan]
        exact (finrank_vectorSpan_pair_le_one _ _).trans (by norm_num)
      · refine dimH_lt_three_of_finrank_direction_le_two _ ?_
        rw [direction_affineSpan]
        have := finrank_vectorSpan_insert_le (affineSpan ℝ (φ '' ↑δ) ⊓ P j) (φ a₁)
        omega
    · intro x hx w w' hw1 hw'1 heq
      exact not_inf_le_of_notMem_affineSpan_insert_inf hvγ hγe hvδ finrank_euclideanSpace_fin φ
        (P j) hne ha₁P (by omega) hδP (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h)) hw1
        hw'1 heq
  have hK : {k : Finset ι × Finset ι × ιP | k.1 ⊆ insert v T ∧ k.2.1 ⊆ insert v T}.Finite :=
    ((insert v T).powerset.finite_toSet.prod
      ((insert v T).powerset.finite_toSet.prod finite_univ)).subset
      fun k hk => ⟨Finset.mem_powerset.mpr hk.1, Finset.mem_powerset.mpr hk.2, mem_univ _⟩
  refine (exists_dimH_inter_lt_forall_of_finite hK univ (c := 3) (by norm_num)
    (fun k x => k.1.card = 3 → k.2.1.card = 3 → ¬k.1 ⊆ Bv → ¬k.2.1 ⊆ Bv →
      Disjoint k.1 k.2.1 → ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P k.2.2 →
        ∀ w w' : ι → ℝ, (∀ u ∈ k.1, 0 < w u) → ∑ u ∈ k.1, w u = 1 →
          (∀ u ∈ k.2.1, 0 < w' u) → ∑ u ∈ k.2.1, w' u = 1 →
          ∑ u ∈ k.1, w u • Function.update φ v x u =
            ∑ u ∈ k.2.1, w' u • Function.update φ v x u →
            ∑ u ∈ k.1, w u • Function.update φ v x u ∈ P k.2.2 →
              ¬affineSpan ℝ (Function.update φ v x '' ↑k.1) ⊓
                affineSpan ℝ (Function.update φ v x '' ↑k.2.1) ≤ P k.2.2) ?_).elim fun B hBB =>
    ⟨B, by simpa using hBB.1, fun x hx α hα β hβ h3α h3β hαB hβB hd j =>
      hBB.2 x (mem_univ x) hx (α, β, j) ⟨hα, hβ⟩ h3α h3β hαB hβB hd⟩
  rintro ⟨α, β, j⟩ ⟨hα, hβ⟩
  change α ⊆ insert v T at hα
  change β ⊆ insert v T at hβ
  dsimp only
  by_cases hvα : v ∈ α <;> by_cases hvβ : v ∈ β
  · exact ⟨∅, by simp, fun x _ _ _ _ _ _ hd => absurd hvβ (Finset.disjoint_left.mp hd hvα)⟩
  · by_cases hk : α.card = 3 ∧ β.card = 3 ∧ ¬β ⊆ Bv ∧ ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j
    · obtain ⟨h3α, h3β, hβB, hker⟩ := hk
      obtain ⟨A, hA, hAx⟩ := hbad α β hvα hvβ hα (hsubT β hβ hvβ) h3α h3β hβB j hker
      exact ⟨A, by rwa [inter_univ], fun x _ hx _ _ _ _ _ _ w w' _ hw1 _ hw'1 heq _ =>
        hAx x hx w w' hw1 hw'1 heq⟩
    · exact ⟨∅, by simp, fun x _ _ h3α h3β _ hβB _ hker => absurd ⟨h3α, h3β, hβB, hker⟩ hk⟩
  · by_cases hk : α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j
    · obtain ⟨h3α, h3β, hαB, hker⟩ := hk
      obtain ⟨A, hA, hAx⟩ := hbad β α hvβ hvα hβ (hsubT α hα hvα) h3β h3α hαB j hker
      refine ⟨A, by rwa [inter_univ], fun x _ hx _ _ _ _ _ _ w w' _ hw1 _ hw'1 heq _ => ?_⟩
      rw [inf_comm]
      exact hAx x hx w' w hw'1 hw1 heq.symm
    · exact ⟨∅, by simp, fun x _ _ h3α h3β hαB _ _ hker => absurd ⟨h3α, h3β, hαB, hker⟩ hk⟩
  · refine ⟨∅, by simp, fun x _ _ h3α h3β hαB hβB hd hker w w' hw hw1 hw' hw'1 heq hzP => ?_⟩
    rw [himgeq α hvα x, himgeq β hvβ x]
    rw [hsumeq α hvα w x] at heq hzP
    rw [hsumeq β hvβ w' x] at heq
    exact hcross α (hsubT α hα hvα) β (hsubT β hβ hvβ) h3α h3β hαB hβB hd j hker w w' hw hw1
      hw' hw'1 heq hzP

theorem exists_dimH_lt_skeleton_update_boundary {ιS : Type*} [Finite ιS] {Bv T : Finset ι}
    {v : ι} (hvB : v ∈ Bv) (hTB : T ⊆ Bv) (φ : ι → EuclideanSpace ℝ (Fin 3))
    (S : ιS → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hline : ∀ u ∈ T, ∀ j, φ u ∉ S j)
    (hskel : ∀ α ⊆ T, ∀ β ⊆ T,
      ((α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
        (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β) ∨
        (α.card = 2 ∧ β.card = 2 ∧ α ⊆ Bv ∧ β ⊆ Bv ∧ Disjoint α β)) →
      ∀ j (w w' : ι → ℝ), (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
        ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
          ∑ u ∈ α, w u • φ u ∉ S j) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)), dimH B < 2 ∧ ∀ x, x ∉ B →
      ∀ α ⊆ insert v T, ∀ β ⊆ insert v T,
        ((α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
          (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β) ∨
          (α.card = 2 ∧ β.card = 2 ∧ α ⊆ Bv ∧ β ⊆ Bv ∧ Disjoint α β)) →
        ∀ j (w w' : ι → ℝ), (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
          ∑ u ∈ β, w' u = 1 →
          ∑ u ∈ α, w u • Function.update φ v x u = ∑ u ∈ β, w' u • Function.update φ v x u →
            ∑ u ∈ α, w u • Function.update φ v x u ∉ S j := by
  have hsubT : ∀ γ ⊆ insert v T, v ∉ γ → γ ⊆ T := fun γ hγ hv u hu =>
    (Finset.mem_insert.mp (hγ hu)).resolve_left fun h => hv (h ▸ hu)
  have hins : ∀ γ ⊆ insert v T, γ ⊆ Bv := fun γ hγ u hu =>
    (Finset.mem_insert.mp (hγ hu)).elim (fun h => h ▸ hvB) fun h => hTB h
  have hsumeq : ∀ (γ : Finset ι), v ∉ γ → ∀ (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      ∑ u ∈ γ, w u • Function.update φ v x u = ∑ u ∈ γ, w u • φ u := fun γ hv w x =>
    Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (fun h : u = v => hv (h ▸ hu))]
  have hsub2 : ∀ γ ⊆ T, γ.card = 2 → ∀ j,
      ((S j : Set (EuclideanSpace ℝ (Fin 3))) ∩ affineSpan ℝ (φ '' ↑γ)).Subsingleton := by
    intro γ hγ h2 j
    obtain ⟨b, hb⟩ : γ.Nonempty := by
      rw [← Finset.card_pos, h2]
      norm_num
    have hrank : Module.finrank ℝ (affineSpan ℝ (φ '' ↑γ)).direction ≤ 1 := by
      have := finrank_direction_affineSpan_image_lt_card ⟨b, hb⟩ φ
      omega
    have hnle : ¬affineSpan ℝ (φ '' ↑γ) ≤ S j := fun hle =>
      hline b (hγ hb) j (hle (subset_affineSpan ℝ _ (mem_image_of_mem φ hb)))
    rw [inter_comm]
    exact inter_subsingleton_of_not_le hrank hnle
  have hK : {k : Finset ι × Finset ι × ιS | k.1 ⊆ insert v T ∧ k.2.1 ⊆ insert v T}.Finite :=
    ((insert v T).powerset.finite_toSet.prod
      ((insert v T).powerset.finite_toSet.prod finite_univ)).subset
      fun k hk => ⟨Finset.mem_powerset.mpr hk.1, Finset.mem_powerset.mpr hk.2, mem_univ _⟩
  refine (exists_dimH_inter_lt_forall_of_finite hK univ (c := 2) (by norm_num)
    (fun k x => ((k.1.card = 3 ∧ k.2.1.card = 3 ∧ ¬k.1 ⊆ Bv ∧ ¬k.2.1 ⊆ Bv ∧
        (k.1 ∩ k.2.1).card ≤ 1) ∨
        (k.1.card = 3 ∧ ¬k.1 ⊆ Bv ∧ k.2.1.card = 2 ∧ Disjoint k.1 k.2.1) ∨
        (k.1.card = 2 ∧ k.2.1.card = 2 ∧ k.1 ⊆ Bv ∧ k.2.1 ⊆ Bv ∧ Disjoint k.1 k.2.1)) →
      ∀ (w w' : ι → ℝ), (∀ u ∈ k.1, 0 < w u) → ∑ u ∈ k.1, w u = 1 →
        (∀ u ∈ k.2.1, 0 < w' u) → ∑ u ∈ k.2.1, w' u = 1 →
        ∑ u ∈ k.1, w u • Function.update φ v x u =
          ∑ u ∈ k.2.1, w' u • Function.update φ v x u →
          ∑ u ∈ k.1, w u • Function.update φ v x u ∉ S k.2.2) ?_).elim fun B hBB =>
    ⟨B, by simpa using hBB.1, fun x hx α hα β hβ hk j w w' =>
      hBB.2 x (mem_univ x) hx (α, β, j) ⟨hα, hβ⟩ hk w w'⟩
  rintro ⟨α, β, j⟩ ⟨hα, hβ⟩
  change α ⊆ insert v T at hα
  change β ⊆ insert v T at hβ
  dsimp only
  have hαB := hins α hα
  have hβB := hins β hβ
  by_cases hk : α.card = 2 ∧ β.card = 2 ∧ Disjoint α β
  · obtain ⟨h2α, h2β, hd⟩ := hk
    by_cases hvα : v ∈ α
    · have hvβ : v ∉ β := fun h => Finset.disjoint_left.mp hd hvα h
      obtain ⟨A, hA, hAx⟩ := exists_affineSubspace_sum_smul_notMem_of_inter_subsingleton hvα hvβ
        φ (S j) (hsub2 β (hsubT β hβ hvβ) h2β j)
      exact ⟨A, by rw [inter_univ]; exact dimH_lt_two_of_finrank_direction_le_one A (by omega),
        fun x _ hx _ w w' hw hw1 _ hw'1 heq => hAx x hx w w' hw hw1 hw'1 heq⟩
    · by_cases hvβ : v ∈ β
      · obtain ⟨A, hA, hAx⟩ := exists_affineSubspace_sum_smul_notMem_of_inter_subsingleton hvβ
          hvα φ (S j) (hsub2 α (hsubT α hα hvα) h2α j)
        refine ⟨A, by rw [inter_univ]; exact dimH_lt_two_of_finrank_direction_le_one A (by omega),
          fun x _ hx _ w w' _ hw1 hw' hw'1 heq => ?_⟩
        rw [heq]
        exact hAx x hx w' w hw' hw'1 hw1 heq.symm
      · refine ⟨∅, by simp, fun x _ _ hk w w' hw hw1 hw' hw'1 heq => ?_⟩
        rw [hsumeq α hvα w x] at heq ⊢
        rw [hsumeq β hvβ w' x] at heq
        exact hskel α (hsubT α hα hvα) β (hsubT β hβ hvβ) hk j w w' hw hw1 hw' hw'1 heq
  · refine ⟨∅, by simp, fun x _ _ hk' => ?_⟩
    rcases hk' with ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨h2α, h2β, _, _, hd⟩
    · exact absurd hαB h
    · exact absurd hαB h
    · exact absurd ⟨h2α, h2β, hd⟩ hk

end Clauses

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem finrank_direction_affineSpan_image_le_card_sub_one {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (ψ : ι → E) :
    Module.finrank ℝ (affineSpan ℝ (ψ '' ↑s)).direction ≤ s.card - 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.coe_empty, image_empty, AffineSubspace.span_empty, AffineSubspace.direction_bot,
      finrank_bot]
    exact Nat.zero_le _
  · have := finrank_direction_affineSpan_image_lt_card hs ψ
    omega

theorem exists_small_vertexMap_generic_lines_planes_in_halfSpace {ι ιS ιP : Type*}
    [DecidableEq ι] [Finite ιS] [Finite ιP] (U Vf Bv : Finset ι) (Afz : Set ι)
    [DecidablePred (· ∈ Afz)] (hVf : ∀ u, u ∈ Vf ↔ u ∈ U ∧ u ∉ Afz)
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (φ₀ : ι → EuclideanSpace ℝ (Fin 3))
    (hφ₀ : ∀ u ∈ U, (ℓ (φ₀ u) = 0 ↔ u ∈ Bv) ∧ 0 ≤ ℓ (φ₀ u))
    (S : ιS → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hS : ∀ j, Module.finrank ℝ (S j).direction = 1)
    (P : ιP → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hP : ∀ j, Module.finrank ℝ (P j).direction ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ι → EuclideanSpace ℝ (Fin 3), EqOn φ φ₀ (↑Vf)ᶜ ∧ (∀ u, dist (φ u) (φ₀ u) < ε) ∧
      (∀ u ∈ Vf, (u ∈ Bv → ℓ (φ u) = 0) ∧ (u ∉ Bv → 0 < ℓ (φ u))) ∧
      (∀ s ⊆ U, s.card ≤ 4 → (s ∩ Bv).card ≤ 3 →
        AffineIndependent ℝ (fun u : s.filter (· ∈ Afz) => φ u) →
          AffineIndependent ℝ (fun u : s => φ u)) ∧
      (∀ u ∈ Vf, ∀ j, (u ∈ Bv → ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j) → φ u ∉ P j) ∧
      (∀ α ⊆ Vf, ∀ β ⊆ Vf,
        ((α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
          (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β) ∨
          (α.card = 2 ∧ β.card = 2 ∧ α ⊆ Bv ∧ β ⊆ Bv ∧ Disjoint α β)) →
        ∀ j (w w' : ι → ℝ), (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
          ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
            ∑ u ∈ α, w u • φ u ∉ S j) ∧
      (∀ α ⊆ Vf, ∀ β ⊆ Vf, α.card = 3 → ¬α ⊆ Bv → β.card = 2 → ¬β ⊆ Bv →
        Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
          ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
            ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
              ∑ u ∈ α, w u • φ u ∉ P j) ∧
      (∀ α ⊆ Vf, ∀ β ⊆ Vf, α.card = 3 → β.card = 3 → ¬α ⊆ Bv → ¬β ⊆ Bv →
        Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
          ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
            ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
              ∑ u ∈ α, w u • φ u ∈ P j →
                ¬affineSpan ℝ (φ '' ↑α) ⊓ affineSpan ℝ (φ '' ↑β) ≤ P j) := by
  have hker2 : Module.finrank ℝ (LinearMap.ker ℓ) = 2 := by
    have hrange : LinearMap.range ℓ = ⊤ := by
      obtain ⟨q, hq⟩ : ∃ q, ℓ q ≠ 0 := by
        by_contra h
        push Not at h
        exact hℓ (LinearMap.ext h)
      refine eq_top_iff.mpr fun r _ => ⟨(r / ℓ q) • q, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hq]
    have h := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h
    omega
  let Inv : Finset ι → (ι → EuclideanSpace ℝ (Fin 3)) → Prop := fun T φ =>
    EqOn φ φ₀ (↑T)ᶜ ∧ (∀ u, dist (φ u) (φ₀ u) < ε) ∧
      (∀ u ∈ T, (u ∈ Bv → ℓ (φ u) = 0) ∧ (u ∉ Bv → 0 < ℓ (φ u))) ∧
      (∀ s ⊆ U, (∀ u ∈ s, u ∈ Vf → u ∈ T) → s.card ≤ 4 → (s ∩ Bv).card ≤ 3 →
        AffineIndependent ℝ (fun u : s.filter (· ∈ Afz) => φ u) →
          AffineIndependent ℝ (fun u : s => φ u)) ∧
      (∀ u ∈ T, ∀ j, φ u ∉ S j) ∧
      (∀ u ∈ T, ∀ j, (u ∈ Bv → ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j) → φ u ∉ P j) ∧
      (∀ β ⊆ T, β.card = 3 → ¬β ⊆ Bv → ∀ j, ¬S j ≤ affineSpan ℝ (φ '' ↑β)) ∧
      (∀ α ⊆ T, ∀ β ⊆ T,
        ((α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
          (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β) ∨
          (α.card = 2 ∧ β.card = 2 ∧ α ⊆ Bv ∧ β ⊆ Bv ∧ Disjoint α β)) →
        ∀ j (w w' : ι → ℝ), (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
          ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
            ∑ u ∈ α, w u • φ u ∉ S j) ∧
      (∀ α ⊆ T, ∀ β ⊆ T, α.card = 3 → ¬α ⊆ Bv → β.card = 2 → ¬β ⊆ Bv →
        Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
          ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
            ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
              ∑ u ∈ α, w u • φ u ∉ P j) ∧
      (∀ α ⊆ T, ∀ β ⊆ T, α.card = 3 → β.card = 3 → ¬α ⊆ Bv → ¬β ⊆ Bv →
        Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
          ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
            ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
              ∑ u ∈ α, w u • φ u ∈ P j →
                ¬affineSpan ℝ (φ '' ↑α) ⊓ affineSpan ℝ (φ '' ↑β) ≤ P j)
  have hbase : Inv ∅ φ₀ := by
    refine ⟨fun _ _ => rfl, fun u => by simpa using hε,
      fun u hu => absurd hu (Finset.notMem_empty u), ?_,
      fun u hu => absurd hu (Finset.notMem_empty u), fun u hu => absurd hu (Finset.notMem_empty u),
      ?_, ?_, ?_, ?_⟩
    · intro s hsU hfree _ _ hfrz
      have hall : ∀ u ∈ s, u ∈ Afz := fun u hu => by
        by_contra hA
        exact Finset.notMem_empty u (hfree u hu ((hVf u).mpr ⟨hsU hu, hA⟩))
      rwa [Finset.filter_true_of_mem hall] at hfrz
    · intro β hβ h3
      rw [Finset.subset_empty.mp hβ] at h3
      simp at h3
    · intro α hα β _ hk
      rw [Finset.subset_empty.mp hα] at hk
      simp at hk
    · intro α hα β _ h3
      rw [Finset.subset_empty.mp hα] at h3
      simp at h3
    · intro α hα β _ h3
      rw [Finset.subset_empty.mp hα] at h3
      simp at h3
  have hKg : ∀ (T : Finset ι) (v : ι), {s : Finset ι | s ⊆ U ∧ v ∈ s ∧
      (∀ u ∈ s, u ∈ Vf → u ∈ insert v T) ∧ s.card ≤ 4 ∧ (s ∩ Bv).card ≤ 3}.Finite :=
    fun T v => U.powerset.finite_toSet.subset fun s hs => Finset.mem_powerset.mpr hs.1
  have hphase1 : ∀ T : Finset ι, T ⊆ Vf.filter (· ∈ Bv) → ∃ φ, Inv T φ := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨φ₀, hbase⟩
    | @insert v T hvT ih =>
      intro hsub
      obtain ⟨φ, hfix, hclose, hlay, hguard, hline, hplane, htri, hskel, hfold, hcross⟩ :=
        ih ((Finset.subset_insert v T).trans hsub)
      have hvmem := Finset.mem_filter.mp (hsub (Finset.mem_insert_self v T))
      have hvV : v ∈ Vf := hvmem.1
      have hvB : v ∈ Bv := hvmem.2
      have hTB : T ⊆ Bv := fun u hu =>
        (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hu))).2
      have hvU : v ∈ U := ((hVf v).mp hvV).1
      have hφ₀v : ℓ (φ₀ v) = 0 := ((hφ₀ v hvU).1).mpr hvB
      have hzeroB : ∀ u ∈ U, ℓ (φ u) = 0 → u ∈ Bv := fun u huU hu => by
        by_cases huT : u ∈ T
        · exact hTB huT
        · rw [hfix huT] at hu
          exact ((hφ₀ u huU).1).mp hu
      obtain ⟨L0, hL0⟩ : ∃ L0 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
          L0 = (LinearMap.ker ℓ).toAffineSubspace := ⟨_, rfl⟩
      have hL0dir : Module.finrank ℝ L0.direction = 2 := by
        rw [hL0, Submodule.toAffineSubspace_direction, hker2]
      have hmemL0 : ∀ q, q ∈ L0 ↔ ℓ q = 0 := fun q => by
        rw [hL0, Submodule.mem_toAffineSubspace, LinearMap.mem_ker]
      have hpos : (0 : ENNReal) < Module.finrank ℝ L0.direction := by
        rw [hL0dir]
        norm_num
      have hpos' : 0 < Module.finrank ℝ L0.direction := by
        rw [hL0dir]
        norm_num
      obtain ⟨Bk, hBk, hBkx⟩ := exists_dimH_lt_skeleton_update_boundary hvB hTB φ S hline hskel
      obtain ⟨Bg, hBg⟩ : ∃ Bg : Set (EuclideanSpace ℝ (Fin 3)), Bg = ⋃ s ∈ {s : Finset ι |
          s ⊆ U ∧ v ∈ s ∧ (∀ u ∈ s, u ∈ Vf → u ∈ insert v T) ∧ s.card ≤ 4 ∧
            (s ∩ Bv).card ≤ 3}, (affineSpan ℝ (φ '' ↑(s.erase v)) : Set _) := ⟨_, rfl⟩
      have hBgsmall : dimH (Bg ∩ L0) < Module.finrank ℝ L0.direction := by
        rw [hBg]
        refine dimH_biUnion_inter_lt (hKg T v) _ _ hpos fun s hs =>
          dimH_inter_lt_of_not_le hpos' ?_
        obtain ⟨hsU, hvs, -, h4, h3⟩ := hs
        intro hle
        have h1 : 2 ≤ Module.finrank ℝ (affineSpan ℝ (φ '' ↑(s.erase v))).direction := by
          have := Submodule.finrank_mono (AffineSubspace.direction_le hle)
          rwa [hL0dir] at this
        have h2 := finrank_direction_affineSpan_image_le_card_sub_one (s.erase v) φ
        have hce := Finset.card_erase_of_mem hvs
        have heq : L0 = affineSpan ℝ (φ '' ↑(s.erase v)) :=
          eq_of_le_of_finrank_direction_le hle ⟨0, (hmemL0 0).mpr (map_zero ℓ)⟩ (by omega)
        have hsB : s ⊆ Bv := by
          intro u hu
          by_cases huv : u = v
          · rw [huv]
            exact hvB
          · have hu' : u ∈ s.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
            have hmem : φ u ∈ L0 := by
              rw [heq]
              exact subset_affineSpan ℝ _ (mem_image_of_mem φ hu')
            exact hzeroB u (hsU hu) ((hmemL0 _).mp hmem)
        rw [Finset.inter_eq_left.mpr hsB] at h3
        omega
      have hBSsmall : dimH ((⋃ j, (S j : Set (EuclideanSpace ℝ (Fin 3)))) ∩ L0) <
          Module.finrank ℝ L0.direction := by
        rw [iUnion_inter]
        refine dimH_iUnion_lt_of_finite hpos fun j => ?_
        calc dimH ((S j : Set (EuclideanSpace ℝ (Fin 3))) ∩ L0) ≤
              dimH (S j : Set (EuclideanSpace ℝ (Fin 3))) := dimH_mono inter_subset_left
          _ < 2 := dimH_lt_two_of_finrank_direction_le_one (S j) (hS j).le
          _ = Module.finrank ℝ L0.direction := by
              rw [hL0dir]
              norm_num
      have hBPsmall : dimH ((⋃ j ∈ {j | ¬L0 ≤ P j}, (P j : Set (EuclideanSpace ℝ (Fin 3)))) ∩
          L0) < Module.finrank ℝ L0.direction :=
        dimH_biUnion_inter_lt (toFinite _) _ _ hpos fun j hj => dimH_inter_lt_of_not_le hpos' hj
      have hBksmall : dimH (Bk ∩ L0) < Module.finrank ℝ L0.direction :=
        calc dimH (Bk ∩ L0) ≤ dimH Bk := dimH_mono inter_subset_left
          _ < 2 := hBk
          _ = Module.finrank ℝ L0.direction := by
              rw [hL0dir]
              norm_num
      have hsmall : dimH ((Bg ∪ (⋃ j, (S j : Set (EuclideanSpace ℝ (Fin 3)))) ∪
          (⋃ j ∈ {j | ¬L0 ≤ P j}, (P j : Set (EuclideanSpace ℝ (Fin 3)))) ∪ Bk) ∩ L0) <
          Module.finrank ℝ L0.direction := by
        rw [union_inter_distrib_right, union_inter_distrib_right, union_inter_distrib_right,
          dimH_union, dimH_union, dimH_union]
        exact max_lt (max_lt (max_lt hBgsmall hBSsmall) hBPsmall) hBksmall
      obtain ⟨x, hxL, hxU, hxB⟩ := exists_mem_inter_notMem_of_dimH_inter_lt L0
        ((hmemL0 _).mpr hφ₀v) (ball_mem_nhds _ hε) hsmall
      have hinsB : insert v T ⊆ Bv := Finset.insert_subset hvB hTB
      refine ⟨Function.update φ v x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        have huv : u ≠ v := fun h => hu (by
          rw [h]
          exact Finset.mem_coe.mpr (Finset.mem_insert_self v T))
        rw [Function.update_of_ne huv]
        exact hfix fun h => hu (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
      · intro u
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          exact mem_ball.mp hxU
        · rw [Function.update_of_ne huv]
          exact hclose u
      · intro u hu
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          exact ⟨fun _ => (hmemL0 x).mp hxL, fun h => absurd hvB h⟩
        · rw [Function.update_of_ne huv]
          exact hlay u ((Finset.mem_insert.mp hu).resolve_left huv)
      · exact guard_update_of_forall_notMem_affineSpan hVf hvV hguard
          fun s hsU hvs hfree h4 h3 hxs => hxB (Or.inl (Or.inl (Or.inl (by
            rw [hBg]
            exact mem_biUnion (show s ∈ {s : Finset ι | s ⊆ U ∧ v ∈ s ∧
              (∀ u ∈ s, u ∈ Vf → u ∈ insert v T) ∧ s.card ≤ 4 ∧ (s ∩ Bv).card ≤ 3} from
                ⟨hsU, hvs, hfree, h4, h3⟩) hxs))))
      · intro u hu j
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          exact fun h => hxB (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, h⟩))))
        · rw [Function.update_of_ne huv]
          exact hline u ((Finset.mem_insert.mp hu).resolve_left huv) j
      · intro u hu j hpre
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          have hnle : ¬L0 ≤ P j := by
            rw [hL0]
            exact hpre (huv ▸ hvB)
          exact fun h => hxB (Or.inl (Or.inr (mem_biUnion hnle h)))
        · rw [Function.update_of_ne huv]
          exact hplane u ((Finset.mem_insert.mp hu).resolve_left huv) j hpre
      · intro β hβ _ hβB
        exact absurd (hβ.trans hinsB) hβB
      · exact hBkx x fun h => hxB (Or.inr h)
      · intro α hα _ _ _ hαB
        exact absurd (hα.trans hinsB) hαB
      · intro α hα _ _ _ _ hαB
        exact absurd (hα.trans hinsB) hαB
  have hphase2 : ∀ T : Finset ι, T ⊆ Vf.filter (· ∉ Bv) →
      ∃ φ, Inv (Vf.filter (· ∈ Bv) ∪ T) φ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨φ, hφ⟩ := hphase1 _ subset_rfl
      exact ⟨φ, by rwa [Finset.union_empty]⟩
    | @insert v T hvT ih =>
      intro hsub
      obtain ⟨φ, hfix, hclose, hlay, hguard, hline, hplane, htri, hskel, hfold, hcross⟩ :=
        ih ((Finset.subset_insert v T).trans hsub)
      have hvmem := Finset.mem_filter.mp (hsub (Finset.mem_insert_self v T))
      have hvV : v ∈ Vf := hvmem.1
      have hvB : v ∉ Bv := hvmem.2
      have hvU : v ∈ U := ((hVf v).mp hvV).1
      have hφ₀v : 0 < ℓ (φ₀ v) := lt_of_le_of_ne (hφ₀ v hvU).2
        fun h => hvB (((hφ₀ v hvU).1).mp h.symm)
      have hT'V : Vf.filter (· ∈ Bv) ∪ T ⊆ Vf := Finset.union_subset (Finset.filter_subset _ _)
        fun u hu => (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hu))).1
      rw [Finset.union_insert]
      obtain ⟨T', hT'⟩ : ∃ T' : Finset ι, T' = Vf.filter (· ∈ Bv) ∪ T := ⟨_, rfl⟩
      rw [← hT'] at hfix hlay hguard hline hplane htri hskel hfold hcross hT'V ⊢
      have hind : ∀ s ⊆ T', s.card ≤ 3 → AffineIndependent ℝ (fun u : s => φ u) := by
        intro s hs h3
        refine hguard s (fun u hu => ((hVf u).mp (hT'V (hs hu))).1) (fun u hu _ => hs hu)
          (by omega) ((Finset.card_le_card Finset.inter_subset_left).trans h3) ?_
        have hempty : IsEmpty (s.filter (· ∈ Afz)) := ⟨fun u =>
          ((hVf u).mp (hT'V (hs (Finset.mem_filter.mp u.2).1))).2 (Finset.mem_filter.mp u.2).2⟩
        exact affineIndependent_of_subsingleton ℝ _
      obtain ⟨Bt, hBt, hBtx⟩ := exists_dimH_lt_tri_update (v := v) φ S hS hline htri
      obtain ⟨Bs, hBs, hBsx⟩ := exists_dimH_lt_skeleton_update hvB φ S hS hind hline htri hskel
      obtain ⟨Bf, hBf, hBfx⟩ := exists_dimH_lt_fold_update (v := v) φ ℓ P hind hplane hfold
      obtain ⟨Bc, hBc, hBcx⟩ := exists_dimH_lt_cross_update (v := v) φ ℓ P hind hplane hcross
      obtain ⟨Bg, hBg⟩ : ∃ Bg : Set (EuclideanSpace ℝ (Fin 3)), Bg = ⋃ s ∈ {s : Finset ι |
          s ⊆ U ∧ v ∈ s ∧ (∀ u ∈ s, u ∈ Vf → u ∈ insert v T') ∧ s.card ≤ 4 ∧
            (s ∩ Bv).card ≤ 3}, (affineSpan ℝ (φ '' ↑(s.erase v)) : Set _) := ⟨_, rfl⟩
      have hBgsmall : dimH Bg < 3 := by
        have h := dimH_biUnion_inter_lt (hKg T' v)
          (fun s => (affineSpan ℝ (φ '' ↑(s.erase v)) : Set (EuclideanSpace ℝ (Fin 3)))) univ
          (c := 3) (by norm_num) fun s hs => by
            rw [inter_univ]
            refine dimH_lt_three_of_finrank_direction_le_two _ ?_
            have h1 := finrank_direction_affineSpan_image_le_card_sub_one (s.erase v) φ
            have h2 := Finset.card_erase_of_mem hs.2.1
            have h3 := hs.2.2.2.1
            omega
        rw [inter_univ] at h
        rw [hBg]
        exact h
      have hBSsmall : dimH (⋃ j, (S j : Set (EuclideanSpace ℝ (Fin 3)))) < 3 :=
        dimH_iUnion_lt_of_finite (by norm_num) fun j =>
          dimH_lt_three_of_finrank_direction_le_two (S j) (by rw [hS j]; norm_num)
      have hBPsmall : dimH (⋃ j, (P j : Set (EuclideanSpace ℝ (Fin 3)))) < 3 :=
        dimH_iUnion_lt_of_finite (by norm_num) fun j =>
          dimH_lt_three_of_finrank_direction_le_two (P j) (hP j)
      have hsmall3 : dimH (Bg ∪ (⋃ j, (S j : Set (EuclideanSpace ℝ (Fin 3)))) ∪
          (⋃ j, (P j : Set (EuclideanSpace ℝ (Fin 3)))) ∪ Bt ∪ Bs ∪ Bf ∪ Bc) < 3 := by
        rw [dimH_union, dimH_union, dimH_union, dimH_union, dimH_union, dimH_union]
        exact max_lt (max_lt (max_lt (max_lt (max_lt (max_lt hBgsmall hBSsmall) hBPsmall) hBt)
          hBs) hBf) hBc
      have hsmall : dimH ((Bg ∪ (⋃ j, (S j : Set (EuclideanSpace ℝ (Fin 3)))) ∪
          (⋃ j, (P j : Set (EuclideanSpace ℝ (Fin 3)))) ∪ Bt ∪ Bs ∪ Bf ∪ Bc) ∩
            (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))) <
          Module.finrank ℝ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))).direction := by
        rw [AffineSubspace.top_coe, inter_univ, AffineSubspace.direction_top, finrank_top,
          finrank_euclideanSpace_fin]
        exact_mod_cast hsmall3
      have hUx : ball (φ₀ v) ε ∩ {q | 0 < ℓ q} ∈ 𝓝 (φ₀ v) :=
        Filter.inter_mem (ball_mem_nhds _ hε) ((isOpen_lt continuous_const
          (LinearMap.continuous_of_finiteDimensional ℓ)).mem_nhds hφ₀v)
      obtain ⟨x, -, hxU, hxB⟩ := exists_mem_inter_notMem_of_dimH_inter_lt ⊤
        (AffineSubspace.mem_top ℝ (EuclideanSpace ℝ (Fin 3)) (φ₀ v)) hUx hsmall
      refine ⟨Function.update φ v x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        have huv : u ≠ v := fun h => hu (by
          rw [h]
          exact Finset.mem_coe.mpr (Finset.mem_insert_self v T'))
        rw [Function.update_of_ne huv]
        exact hfix fun h => hu (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
      · intro u
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          exact mem_ball.mp hxU.1
        · rw [Function.update_of_ne huv]
          exact hclose u
      · intro u hu
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          exact ⟨fun h => absurd h hvB, fun _ => hxU.2⟩
        · rw [Function.update_of_ne huv]
          exact hlay u ((Finset.mem_insert.mp hu).resolve_left huv)
      · exact guard_update_of_forall_notMem_affineSpan hVf hvV hguard
          fun s hsU hvs hfree h4 h3 hxs => hxB (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inl (by
              rw [hBg]
              exact mem_biUnion (show s ∈ {s : Finset ι | s ⊆ U ∧ v ∈ s ∧
                (∀ u ∈ s, u ∈ Vf → u ∈ insert v T') ∧ s.card ≤ 4 ∧ (s ∩ Bv).card ≤ 3} from
                  ⟨hsU, hvs, hfree, h4, h3⟩) hxs)))))))
      · intro u hu j
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          exact fun h => hxB (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr (mem_iUnion.mpr ⟨j, h⟩)))))))
        · rw [Function.update_of_ne huv]
          exact hline u ((Finset.mem_insert.mp hu).resolve_left huv) j
      · intro u hu j hpre
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          exact fun h => hxB (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, h⟩))))))
        · rw [Function.update_of_ne huv]
          exact hplane u ((Finset.mem_insert.mp hu).resolve_left huv) j hpre
      · exact hBtx x fun h => hxB (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact hBsx x fun h => hxB (Or.inl (Or.inl (Or.inr h)))
      · exact hBfx x fun h => hxB (Or.inl (Or.inr h))
      · exact hBcx x fun h => hxB (Or.inr h)
  have hfinal := hphase2 (Vf.filter (· ∉ Bv)) subset_rfl
  have hVeq : Vf.filter (· ∈ Bv) ∪ Vf.filter (· ∉ Bv) = Vf :=
    Finset.filter_union_filter_not_eq _ _
  rw [hVeq] at hfinal
  obtain ⟨φ, hfix, hclose, hlay, hguard, -, hplane, -, hskel, hfold, hcross⟩ := hfinal
  exact ⟨φ, hfix, hclose, hlay, fun s hsU h4 h3 => hguard s hsU (fun u _ hu => hu) h4 h3, hplane,
    hskel, hfold, hcross⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem simplicialMap_eq_of_eqOn_affineMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Geometry.SimplicialComplex ℝ E) (f : E → F)
    {s : Finset E} (hs : s ∈ K.faces) {A : E →ᵃ[ℝ] F} (hA : EqOn f A (convexHull ℝ (s : Set E)))
    {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) : simplicialMap K f x = f x := by
  rw [simplicialMap_eq_of_mem K f hs hx, hA hx]
  have hw := sum_weights hx
  have h1 : ∑ v ∈ s, weights s x v • v = s.affineCombination ℝ id (weights s x) :=
    (Finset.affineCombination_eq_linear_combination s id (weights s x) hw).symm
  have h2 : ∑ v ∈ s, weights s x v • A v = s.affineCombination ℝ (A ∘ id) (weights s x) :=
    (Finset.affineCombination_eq_linear_combination s (A ∘ id) (weights s x) hw).symm
  calc ∑ v ∈ s, weights s x v • f v
      = ∑ v ∈ s, weights s x v • A v := Finset.sum_congr rfl fun v hv => by
          rw [hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]
    _ = A (∑ v ∈ s, weights s x v • v) := by
        rw [h1, h2, Finset.map_affineCombination s id (weights s x) hw A]
    _ = A x := by rw [sum_weights_smul hx]

open Classical in
theorem faces_cases_of_simplicialMap_eq_of_guard
    {R Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker ℓ) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (htri : ∀ σ ∈ R.faces, σ.card = 3 → ¬σ ⊆ Bv)
    {σ₁ σ₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hσ₁ : σ₁ ∈ R.faces) (hσ₂ : σ₂ ∈ R.faces)
    (hfr₁ : ∀ v ∈ σ₁, v ∉ Ac.space) (hfr₂ : ∀ v ∈ σ₂, v ∉ Ac.space)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} (hx₁ : x₁ ∈ Analysis.Convex.openSimplex σ₁) (hx₂ : x₂ ∈ Analysis.Convex.openSimplex σ₂)
    (hne : x₁ ≠ x₂) (heq : simplicialMap R φ x₁ = simplicialMap R φ x₂) :
    (σ₁.card = 3 ∧ σ₂.card = 3 ∧ (σ₁ ∩ σ₂).card ≤ 1) ∨
      (σ₁.card = 2 ∧ σ₂.card = 3 ∧ Disjoint σ₁ σ₂) ∨
      (σ₁.card = 3 ∧ σ₂.card = 2 ∧ Disjoint σ₁ σ₂) ∨
      (σ₁.card = 2 ∧ σ₂.card = 2 ∧ Disjoint σ₁ σ₂ ∧ σ₁ ∪ σ₂ ⊆ Bv) := by
  have hvert : ∀ σ ∈ R.faces, (σ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices :=
    fun σ hσ v hv => R.down_closed hσ (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hv))
      (Finset.singleton_nonempty v)
  have hcard3 : ∀ σ ∈ R.faces, σ.card ≤ 3 := by
    intro σ hσ
    have h := (R.indep hσ).card_le_finrank_succ
    have h2 := Submodule.finrank_le
      (vectorSpan ℝ (Set.range ((↑) : σ → EuclideanSpace ℝ (Fin 2))))
    rw [Fintype.card_coe] at h
    rw [finrank_euclideanSpace_fin] at h2
    omega
  have hx₁h := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull σ₁ hx₁
  have hx₂h := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull σ₂ hx₂
  have key : (σ₁ ∪ σ₂).card ≤ 4 → ((σ₁ ∪ σ₂) ∩ Bv).card ≤ 3 → False := by
    intro h4 h3
    have hsR : ((σ₁ ∪ σ₂ : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices := by
      rw [Finset.coe_union]
      exact union_subset (hvert σ₁ hσ₁) (hvert σ₂ hσ₂)
    have hfree : ∀ v ∈ σ₁ ∪ σ₂, v ∉ Ac.space := by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · exact hfr₁ v h
      · exact hfr₂ v h
    exact hne (eq_of_simplicialMap_eq_of_affineIndependent R φ hσ₁ hσ₂ hx₁h hx₂h
      (affineIndependent_of_wallGuard hℓ hguard hsR h4 h3 hfree) heq)
  have hc₁ := hcard3 σ₁ hσ₁
  have hc₂ := hcard3 σ₂ hσ₂
  have hui := Finset.card_union_add_card_inter σ₁ σ₂
  by_cases hB : σ₁ ∪ σ₂ ⊆ Bv
  · have h1 : σ₁.card ≤ 2 := by
      by_contra h
      exact htri σ₁ hσ₁ (by omega) (Finset.subset_union_left.trans hB)
    have h2 : σ₂.card ≤ 2 := by
      by_contra h
      exact htri σ₂ hσ₂ (by omega) (Finset.subset_union_right.trans hB)
    have hinter : (σ₁ ∪ σ₂) ∩ Bv = σ₁ ∪ σ₂ := Finset.inter_eq_left.mpr hB
    by_cases h4 : (σ₁ ∪ σ₂).card ≤ 3
    · exact (key (by omega) (by rw [hinter]; exact h4)).elim
    · have hdis : (σ₁ ∩ σ₂).card = 0 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega,
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hdis), hB⟩))
  · have hlt : ((σ₁ ∪ σ₂) ∩ Bv).card < (σ₁ ∪ σ₂).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
        fun h => hB ?_⟩)
      rw [← h]
      exact Finset.inter_subset_right
    have h5 : 5 ≤ (σ₁ ∪ σ₂).card := by
      by_contra h
      exact key (by omega) (by omega)
    by_cases h0 : (σ₁ ∩ σ₂).card = 0
    · have hdisj : Disjoint σ₁ σ₂ :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
      have hcases : (σ₁.card = 3 ∧ σ₂.card = 3) ∨ (σ₁.card = 2 ∧ σ₂.card = 3) ∨
          (σ₁.card = 3 ∧ σ₂.card = 2) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2, by omega⟩
      · exact Or.inr (Or.inl ⟨h1, h2, hdisj⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, hdisj⟩))
    · exact Or.inl ⟨by omega, by omega, by omega⟩

section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

theorem not_subset_boundary_of_card_eq_three_of_eqOn_affineMap (D : SingularTwoCell M)
    {BdM V : Set M} (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hVec : V ⊆ ec.source) (hBdchart : ∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0)
    {Rc R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))} (hsub : IsSubdivision R Rc)
    (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    (hB0 : ∀ v ∈ R.vertices, v ∈ Bv → ℓ (ec (D v)) = 0)
    {σ : Finset (EuclideanSpace ℝ (Fin 2))} (hσ : σ ∈ R.faces) (h3 : σ.card = 3)
    {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : EqOn (fun x => ec (D x)) A (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))))) :
    ¬σ ⊆ Bv := by
  intro hB
  have hσR : ∀ z ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))), z ∈ Rc.space :=
    fun z hz => hsub.space_eq ▸ R.convexHull_subset_space hσ hz
  have hzero : convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (ℓ.toAffineMap.comp A) ⁻¹' {0} := by
    refine convexHull_min (fun v hv => ?_) ((convex_singleton (0 : ℝ)).affine_preimage _)
    have hvV : v ∈ R.vertices := R.down_closed hσ (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)
    have h0 : ℓ (ec (D v)) = 0 := hB0 v hvV (hB hv)
    have hAv : ec (D v) = A v := hA (subset_convexHull ℝ _ hv)
    rw [hAv] at h0
    exact h0
  have hint : interior (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) = Analysis.Convex.openSimplex σ :=
    interior_convexHull_eq_openSimplex (R.indep hσ) (by rw [h3, finrank_euclideanSpace_fin])
  have hc := centroid_mem_openSimplex (R.nonempty_of_mem_faces hσ)
  rw [← hint] at hc
  have hcR := hσR _ (interior_subset hc)
  have hcS : σ.centroid ℝ id ∈ interior D.domain :=
    interior_mono (fun z hz => hRdom (hσR z hz)) hc
  have hAc : ec (D (σ.centroid ℝ id)) = A (σ.centroid ℝ id) := hA (interior_subset hc)
  have hℓc : ℓ (ec (D (σ.centroid ℝ id))) = 0 := by
    rw [hAc]
    exact hzero (interior_subset hc)
  have hBd : D (σ.centroid ℝ id) ∈ BdM := (hBdchart _ (hVec (hRV hcR))).mpr hℓc
  have hfr : σ.centroid ℝ id ∈ frontier D.domain := by
    rw [← hproper]
    exact ⟨hRdom hcR, hBd⟩
  exact hfr.2 hcS

open Classical in
theorem notMem_wallSystemSkeleton_of_generic (D : SingularTwoCell M) {Eb : Set M}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {Q : Geometry.SimplicialComplex ℝ Ea}
    {ρ : M → Ea} {Rc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    (hsub : IsSubdivision R Rc) {Bv Vf : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker ℓ) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (htri : ∀ σ ∈ R.faces, σ.card = 3 → ¬σ ⊆ Bv)
    (hsubVf : ∀ σ ∈ R.faces, (∀ v ∈ σ, v ∉ Ac.space) → σ ⊆ Vf)
    (hgR : ∀ x ∈ Rc.space, regionGluedMap D ec R φ Rc x ∈ Eb ∧
      ec (regionGluedMap D ec R φ Rc x) = simplicialMap R φ x)
    {ιS : Type*} (S : ιS → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hSk : ∀ y ∈ Eb, y ∈ wallSystemSkeleton Q ρ → ∃ j, ec y ∈ S j)
    (hskel : ∀ α ⊆ Vf, ∀ β ⊆ Vf,
      ((α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
        (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β) ∨
        (α.card = 2 ∧ β.card = 2 ∧ α ⊆ Bv ∧ β ⊆ Bv ∧ Disjoint α β)) →
      ∀ j (w w' : EuclideanSpace ℝ (Fin 2) → ℝ), (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 →
        (∀ u ∈ β, 0 < w' u) → ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
          ∑ u ∈ α, w u • φ u ∉ S j) :
    ∀ y ∈ doublePointSet (regionGluedMap D ec R φ Rc) D.domain,
      FreeSourceGerm R Ac (regionGluedMap D ec R φ Rc) D.domain y →
        y ∉ wallSystemSkeleton Q ρ := by
  rintro y ⟨x₁, hx₁S, x₂, hx₂S, hne, hgx₁, hgx₂⟩ hfree hyskel
  have hG₁ := hfree x₁ ⟨hx₁S, hgx₁⟩
  have hG₂ := hfree x₂ ⟨hx₂S, hgx₂⟩
  have hx₁R : x₁ ∈ R.space := mem_of_mem_nhdsWithin hx₁S hG₁.1
  have hx₂R : x₂ ∈ R.space := mem_of_mem_nhdsWithin hx₂S hG₂.1
  have hRx₁ : x₁ ∈ Rc.space := hsub.space_eq ▸ hx₁R
  have hRx₂ : x₂ ∈ Rc.space := hsub.space_eq ▸ hx₂R
  have hσ₁ := carrierFace_mem hx₁R
  have hσ₂ := carrierFace_mem hx₂R
  have hx₁o := mem_openSimplex_carrierFace hx₁R
  have hx₂o := mem_openSimplex_carrierFace hx₂R
  have hfr₁ := hG₁.2 _ hσ₁ (mem_convexHull_carrierFace hx₁R)
  have hfr₂ := hG₂.2 _ hσ₂ (mem_convexHull_carrierFace hx₂R)
  have hpeq : simplicialMap R φ x₁ = simplicialMap R φ x₂ := by
    rw [← (hgR x₁ hRx₁).2, ← (hgR x₂ hRx₂).2, hgx₁, hgx₂]
  have hcases := faces_cases_of_simplicialMap_eq_of_guard hℓ hguard htri hσ₁ hσ₂ hfr₁ hfr₂
    hx₁o hx₂o hne hpeq
  have hyE : y ∈ Eb := hgx₁ ▸ (hgR x₁ hRx₁).1
  obtain ⟨j, hj⟩ := hSk y hyE hyskel
  have hzS : simplicialMap R φ x₁ ∈ S j := by
    rw [← (hgR x₁ hRx₁).2, hgx₁]
    exact hj
  have hx₁h := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull _ hx₁o
  have hx₂h := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull _ hx₂o
  have hw₁p : ∀ v ∈ carrierFace R x₁, 0 < weights (carrierFace R x₁) x₁ v := fun v hv =>
    ((mem_openSimplex_iff_weights_pos (R.indep hσ₁) subset_rfl hx₁h).mp hx₁o v hv).mpr hv
  have hw₂p : ∀ v ∈ carrierFace R x₂, 0 < weights (carrierFace R x₂) x₂ v := fun v hv =>
    ((mem_openSimplex_iff_weights_pos (R.indep hσ₂) subset_rfl hx₂h).mp hx₂o v hv).mpr hv
  have hp₁ := simplicialMap_eq_of_mem R φ hσ₁ hx₁h
  have hp₂ := simplicialMap_eq_of_mem R φ hσ₂ hx₂h
  have hσ₁V := hsubVf _ hσ₁ hfr₁
  have hσ₂V := hsubVf _ hσ₂ hfr₂
  have hsums : ∑ v ∈ carrierFace R x₁, weights (carrierFace R x₁) x₁ v • φ v =
      ∑ v ∈ carrierFace R x₂, weights (carrierFace R x₂) x₂ v • φ v := by
    rw [← hp₁, ← hp₂, hpeq]
  have hz₁ : ∑ v ∈ carrierFace R x₁, weights (carrierFace R x₁) x₁ v • φ v ∈ S j := by
    rw [← hp₁]
    exact hzS
  have hz₂ : ∑ v ∈ carrierFace R x₂, weights (carrierFace R x₂) x₂ v • φ v ∈ S j := by
    rw [← hp₂, ← hpeq]
    exact hzS
  rcases hcases with ⟨h3₁, h3₂, hint⟩ | ⟨h2₁, h3₂, hd⟩ | ⟨h3₁, h2₂, hd⟩ | ⟨h2₁, h2₂, hd, hB⟩
  · exact hskel _ hσ₁V _ hσ₂V (Or.inl ⟨h3₁, h3₂, htri _ hσ₁ h3₁, htri _ hσ₂ h3₂, hint⟩) j _ _
      hw₁p (sum_weights hx₁h) hw₂p (sum_weights hx₂h) hsums hz₁
  · exact hskel _ hσ₂V _ hσ₁V (Or.inr (Or.inl ⟨h3₂, htri _ hσ₂ h3₂, h2₁, hd.symm⟩)) j _ _
      hw₂p (sum_weights hx₂h) hw₁p (sum_weights hx₁h) hsums.symm hz₂
  · exact hskel _ hσ₁V _ hσ₂V (Or.inr (Or.inl ⟨h3₁, htri _ hσ₁ h3₁, h2₂, hd⟩)) j _ _
      hw₁p (sum_weights hx₁h) hw₂p (sum_weights hx₂h) hsums hz₁
  · exact hskel _ hσ₁V _ hσ₂V (Or.inr (Or.inr ⟨h2₁, h2₂, Finset.subset_union_left.trans hB,
      Finset.subset_union_right.trans hB, hd⟩)) j _ _ hw₁p (sum_weights hx₁h) hw₂p
      (sum_weights hx₂h) hsums hz₁

open Classical in
theorem notMem_wallSystemCell_of_generic_edge (D : SingularTwoCell M) {BdM Eb : Set M}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hker : Module.finrank ℝ (LinearMap.ker ℓ) = 2)
    (hBdchart : ∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0) {Q : Geometry.SimplicialComplex ℝ Ea}
    {ρ : M → Ea} {Rc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    (hsub : IsSubdivision R Rc) (hRdom : Rc.space ⊆ D.domain)
    {Bv Vf : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker ℓ) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (htri : ∀ σ ∈ R.faces, σ.card = 3 → ¬σ ⊆ Bv)
    (hℓv : ∀ v ∈ R.vertices, (v ∈ Bv → ℓ (φ v) = 0) ∧ (v ∉ Bv → 0 < ℓ (φ v)))
    (hsubVf : ∀ σ ∈ R.faces, (∀ v ∈ σ, v ∉ Ac.space) → σ ⊆ Vf)
    (hgR : ∀ x ∈ Rc.space, regionGluedMap D ec R φ Rc x ∈ Eb ∧
      regionGluedMap D ec R φ Rc x ∈ ec.source ∧
        ec (regionGluedMap D ec R φ Rc x) = simplicialMap R φ x)
    {ιP : Type*} (P : ιP → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hP : ∀ j, Module.finrank ℝ (P j).direction ≤ 2)
    (hPw : ∀ y ∈ Eb, ∀ w ∈ wallSystemWalls Q, y ∈ wallSystemCell ρ w →
      ∃ j, ∀ x ∈ wallSystemCell ρ w, ec x ∈ P j)
    (hfold : ∀ α ⊆ Vf, ∀ β ⊆ Vf, α.card = 3 → ¬α ⊆ Bv → β.card = 2 → ¬β ⊆ Bv →
      Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
        ∀ w w' : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 →
          (∀ u ∈ β, 0 < w' u) → ∑ u ∈ β, w' u = 1 →
          ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u → ∑ u ∈ α, w u • φ u ∉ P j) :
    ∀ y ∈ doublePointSet (regionGluedMap D ec R φ Rc) D.domain,
      IsFreeDoubleGerm R Ac (regionGluedMap D ec R φ Rc) D.domain BdM y →
        ∀ σ ∈ R.faces, σ.card ≤ 2 →
          y ∈ regionGluedMap D ec R φ Rc ''
              (Rc.space ∩ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) →
            ∀ w ∈ wallSystemWalls Q, y ∉ wallSystemCell ρ w := by
  intro y hyd hfree σ hσ hσ2 hyim w hw hyw
  obtain ⟨hyB, hfr⟩ := hfree
  obtain ⟨x₁, ⟨hRx₁, hx₁σ⟩, hgx₁⟩ := hyim
  obtain ⟨a, haS, b, hbS, hab, hga, hgb⟩ := hyd
  obtain ⟨x₂, hx₂S, hne, hgx₂⟩ : ∃ x₂ ∈ D.domain, x₁ ≠ x₂ ∧
      regionGluedMap D ec R φ Rc x₂ = y := by
    by_cases hax : a = x₁
    · exact ⟨b, hbS, fun h => hab (hax.trans h), hgb⟩
    · exact ⟨a, haS, fun h => hax h.symm, hga⟩
  have hx₁S : x₁ ∈ D.domain := hRdom hRx₁
  have hG₁ := hfr x₁ ⟨hx₁S, hgx₁⟩
  have hG₂ := hfr x₂ ⟨hx₂S, hgx₂⟩
  have hx₁R : x₁ ∈ R.space := mem_of_mem_nhdsWithin hx₁S hG₁.1
  have hx₂R : x₂ ∈ R.space := mem_of_mem_nhdsWithin hx₂S hG₂.1
  have hRx₂ : x₂ ∈ Rc.space := hsub.space_eq ▸ hx₂R
  have hσ₁ := carrierFace_mem hx₁R
  have hσ₂ := carrierFace_mem hx₂R
  have hx₁o := mem_openSimplex_carrierFace hx₁R
  have hx₂o := mem_openSimplex_carrierFace hx₂R
  have hfr₁ := hG₁.2 _ hσ₁ (mem_convexHull_carrierFace hx₁R)
  have hfr₂ := hG₂.2 _ hσ₂ (mem_convexHull_carrierFace hx₂R)
  have hc₁ : (carrierFace R x₁).card ≤ 2 :=
    (Finset.card_le_card (carrierFace_subset hx₁R hσ hx₁σ)).trans hσ2
  have hpeq : simplicialMap R φ x₁ = simplicialMap R φ x₂ := by
    rw [← (hgR x₁ hRx₁).2.2, ← (hgR x₂ hRx₂).2.2, hgx₁, hgx₂]
  have hcases := faces_cases_of_simplicialMap_eq_of_guard hℓ hguard htri hσ₁ hσ₂ hfr₁ hfr₂
    hx₁o hx₂o hne hpeq
  have hx₁h := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull _ hx₁o
  have hx₂h := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull _ hx₂o
  have hw₁p : ∀ v ∈ carrierFace R x₁, 0 < weights (carrierFace R x₁) x₁ v := fun v hv =>
    ((mem_openSimplex_iff_weights_pos (R.indep hσ₁) subset_rfl hx₁h).mp hx₁o v hv).mpr hv
  have hw₂p : ∀ v ∈ carrierFace R x₂, 0 < weights (carrierFace R x₂) x₂ v := fun v hv =>
    ((mem_openSimplex_iff_weights_pos (R.indep hσ₂) subset_rfl hx₂h).mp hx₂o v hv).mpr hv
  have hp₁ := simplicialMap_eq_of_mem R φ hσ₁ hx₁h
  have hp₂ := simplicialMap_eq_of_mem R φ hσ₂ hx₂h
  have hvert : ∀ v ∈ carrierFace R x₁, v ∈ R.vertices := fun v hv =>
    R.down_closed hσ₁ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hℓz : ℓ (simplicialMap R φ x₁) =
      ∑ v ∈ carrierFace R x₁, weights (carrierFace R x₁) x₁ v * ℓ (φ v) := by
    rw [hp₁, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hzy : simplicialMap R φ x₁ = ec y := by
    rw [← (hgR x₁ hRx₁).2.2, hgx₁]
  have hysrc : y ∈ ec.source := hgx₁ ▸ (hgR x₁ hRx₁).2.1
  have hyE : y ∈ Eb := hgx₁ ▸ (hgR x₁ hRx₁).1
  have hnotB : ¬carrierFace R x₁ ⊆ Bv := fun hB => hyB ((hBdchart y hysrc).mpr (by
    rw [← hzy, hℓz]
    exact Finset.sum_eq_zero fun u hu => by rw [((hℓv u (hvert u hu)).1 (hB hu)), mul_zero]))
  have hpos : 0 < ℓ (simplicialMap R φ x₁) := by
    rw [hℓz]
    obtain ⟨v, hvσ, hvB⟩ := Finset.not_subset.mp hnotB
    refine Finset.sum_pos' (fun u hu => mul_nonneg (hw₁p u hu).le ?_)
      ⟨v, hvσ, mul_pos (hw₁p v hvσ) ((hℓv v (hvert v hvσ)).2 hvB)⟩
    by_cases huB : u ∈ Bv
    · exact ((hℓv u (hvert u hu)).1 huB).ge
    · exact ((hℓv u (hvert u hu)).2 huB).le
  rcases hcases with ⟨h3₁, -, -⟩ | ⟨h2₁, h3₂, hd⟩ | ⟨h3₁, -, -⟩ | ⟨-, -, -, hB⟩
  · omega
  · obtain ⟨j, hj⟩ := hPw y hyE w hw hyw
    have hzP : simplicialMap R φ x₁ ∈ P j := by
      rw [hzy]
      exact hj y hyw
    by_cases hkerle : (LinearMap.ker ℓ).toAffineSubspace ≤ P j
    · have heq := eq_of_le_of_finrank_direction_le hkerle
        ⟨0, Submodule.mem_toAffineSubspace.mpr (Submodule.zero_mem _)⟩
        (by rw [Submodule.toAffineSubspace_direction, hker]; exact hP j)
      rw [← heq] at hzP
      exact hpos.ne' (LinearMap.mem_ker.mp (Submodule.mem_toAffineSubspace.mp hzP))
    · have hz₂ : ∑ v ∈ carrierFace R x₂, weights (carrierFace R x₂) x₂ v • φ v ∈ P j := by
        rw [← hp₂, ← hpeq]
        exact hzP
      exact hfold _ (hsubVf _ hσ₂ hfr₂) _ (hsubVf _ hσ₁ hfr₁) h3₂ (htri _ hσ₂ h3₂) h2₁ hnotB
        hd.symm j hkerle _ _ hw₂p (sum_weights hx₂h) hw₁p (sum_weights hx₁h)
        (by rw [← hp₁, ← hp₂, hpeq]) hz₂
  · omega
  · exact hnotB (Finset.subset_union_left.trans hB)

open Classical in
theorem exists_wallSystemCells_of_generic_crossing (D : SingularTwoCell M) {BdM C : Set M}
    {ι : Type} (ecf : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓf : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) (Eb Eb' : ι → Set M)
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)} (i₀ : ι)
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ecf ℓf Eb Eb')
    (hker : Module.finrank ℝ (LinearMap.ker (ℓf i₀)) = 2)
    {Rc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    (hsub : IsSubdivision R Rc) (hRdom : Rc.space ⊆ D.domain)
    {Bv Vf : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker (ℓf i₀)) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (htri : ∀ σ ∈ R.faces, σ.card = 3 → ¬σ ⊆ Bv)
    (hℓv : ∀ v ∈ R.vertices, (v ∈ Bv → ℓf i₀ (φ v) = 0) ∧ (v ∉ Bv → 0 < ℓf i₀ (φ v)))
    (hsubVf : ∀ σ ∈ R.faces, (∀ v ∈ σ, v ∉ Ac.space) → σ ⊆ Vf)
    (hgR : ∀ x ∈ Rc.space, regionGluedMap D (ecf i₀) R φ Rc x ∈ Eb i₀ ∧
      regionGluedMap D (ecf i₀) R φ Rc x ∈ (ecf i₀).source ∧
        ecf i₀ (regionGluedMap D (ecf i₀) R φ Rc x) = simplicialMap R φ x)
    {ιP : Type*} (P : ιP → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hP : ∀ j, Module.finrank ℝ (P j).direction ≤ 2)
    (hPw : ∀ y ∈ Eb i₀, ∀ w ∈ wallSystemWalls Q, y ∈ wallSystemCell ρ w →
      ∃ j, ∀ x ∈ wallSystemCell ρ w, ecf i₀ x ∈ P j)
    (hplane : ∀ u ∈ Vf, ∀ j, (u ∈ Bv → ¬(LinearMap.ker (ℓf i₀)).toAffineSubspace ≤ P j) →
      φ u ∉ P j)
    (hcross : ∀ α ⊆ Vf, ∀ β ⊆ Vf, α.card = 3 → β.card = 3 → ¬α ⊆ Bv → ¬β ⊆ Bv →
      Disjoint α β → ∀ j, ¬(LinearMap.ker (ℓf i₀)).toAffineSubspace ≤ P j →
        ∀ w w' : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 →
          (∀ u ∈ β, 0 < w' u) → ∑ u ∈ β, w' u = 1 →
          ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u → ∑ u ∈ α, w u • φ u ∈ P j →
            ¬affineSpan ℝ (φ '' ↑α) ⊓ affineSpan ℝ (φ '' ↑β) ≤ P j)
    (hskelgen : ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
      FreeSourceGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain y →
        y ∉ wallSystemSkeleton Q ρ) :
    ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
      IsFreeInteriorDoubleGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain BdM y →
        ∀ w ∈ wallSystemWalls Q, y ∈ wallSystemCell ρ w →
          ∃ cm ∈ wallSystemCells Q, ∃ cp ∈ wallSystemCells Q, cm ≠ cp ∧
            y ∈ wallSystemCell ρ cm ∧ y ∈ wallSystemCell ρ cp ∧
            ∀ U ∈ 𝓝 y,
              (doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain ∩ U ∩
                wallSystemCellInt ρ cm).Nonempty ∧
              (doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain ∩ U ∩
                wallSystemCellInt ρ cp).Nonempty := by
  set ec := ecf i₀ with hecdef
  set ℓ := ℓf i₀ with hℓdef
  have hℓ : ℓ ≠ 0 := hsys.normalNe i₀
  intro y hyd hint w hw hyw
  obtain ⟨⟨hyB, hfr⟩, hint3⟩ := hint
  have hyskel := hskelgen y hyd hfr
  obtain ⟨x₁, hx₁S, x₂, hx₂S, hne, hgx₁, hgx₂⟩ := hyd
  obtain ⟨σ₁, hσ₁, h3₁, hx₁i⟩ := hint3 x₁ ⟨hx₁S, hgx₁⟩
  obtain ⟨σ₂, hσ₂, h3₂, hx₂i⟩ := hint3 x₂ ⟨hx₂S, hgx₂⟩
  have hint₁ : interior (convexHull ℝ (σ₁ : Set (EuclideanSpace ℝ (Fin 2)))) =
      Analysis.Convex.openSimplex σ₁ :=
    interior_convexHull_eq_openSimplex (R.indep hσ₁) (by rw [h3₁, finrank_euclideanSpace_fin])
  have hint₂ : interior (convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2)))) =
      Analysis.Convex.openSimplex σ₂ :=
    interior_convexHull_eq_openSimplex (R.indep hσ₂) (by rw [h3₂, finrank_euclideanSpace_fin])
  have hx₁o : x₁ ∈ Analysis.Convex.openSimplex σ₁ := hint₁ ▸ hx₁i
  have hx₂o : x₂ ∈ Analysis.Convex.openSimplex σ₂ := hint₂ ▸ hx₂i
  have hRx₁ : x₁ ∈ Rc.space :=
    hsub.space_eq ▸ R.convexHull_subset_space hσ₁ (interior_subset hx₁i)
  have hRx₂ : x₂ ∈ Rc.space :=
    hsub.space_eq ▸ R.convexHull_subset_space hσ₂ (interior_subset hx₂i)
  have hfr₁ := (hfr x₁ ⟨hx₁S, hgx₁⟩).2 σ₁ hσ₁ (interior_subset hx₁i)
  have hfr₂ := (hfr x₂ ⟨hx₂S, hgx₂⟩).2 σ₂ hσ₂ (interior_subset hx₂i)
  have hpeq : simplicialMap R φ x₁ = simplicialMap R φ x₂ := by
    rw [← (hgR x₁ hRx₁).2.2, ← (hgR x₂ hRx₂).2.2, hgx₁, hgx₂]
  have hint12 : (σ₁ ∩ σ₂).card ≤ 1 := by
    rcases faces_cases_of_simplicialMap_eq_of_guard hℓ hguard htri hσ₁ hσ₂ hfr₁ hfr₂ hx₁o
      hx₂o hne hpeq with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
    · exact h
    · omega
    · omega
    · omega
  have hσne : σ₁ ≠ σ₂ := fun h => by
    rw [h, Finset.inter_self] at hint12
    omega
  have hx₁h := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull _ hx₁o
  have hx₂h := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull _ hx₂o
  have hw₁p : ∀ v ∈ σ₁, 0 < weights σ₁ x₁ v := fun v hv =>
    ((mem_openSimplex_iff_weights_pos (R.indep hσ₁) subset_rfl hx₁h).mp hx₁o v hv).mpr hv
  have hw₂p : ∀ v ∈ σ₂, 0 < weights σ₂ x₂ v := fun v hv =>
    ((mem_openSimplex_iff_weights_pos (R.indep hσ₂) subset_rfl hx₂h).mp hx₂o v hv).mpr hv
  have hp₁ := simplicialMap_eq_of_mem R φ hσ₁ hx₁h
  have hp₂ := simplicialMap_eq_of_mem R φ hσ₂ hx₂h
  have hσ₁V := hsubVf _ hσ₁ hfr₁
  have hσ₂V := hsubVf _ hσ₂ hfr₂
  have hzy : simplicialMap R φ x₁ = ec y := by
    rw [← (hgR x₁ hRx₁).2.2, hgx₁]
  have hysrc : y ∈ ec.source := hgx₁ ▸ (hgR x₁ hRx₁).2.1
  have hyE : y ∈ Eb i₀ := hgx₁ ▸ (hgR x₁ hRx₁).1
  obtain ⟨cm, hcm, cp, hcp, hcmp, hwm, hwp, ν, U', hU'o, hyU', -, -, -, -, -, hνw, -, -, hνm,
    hνp⟩ := hsys.exists_wallChart_sides i₀ hw hyw hyskel hyE
  refine ⟨cm, hcm, cp, hcp, hcmp, convexHull_mono (Finset.coe_subset.mpr hwm) hyw,
    convexHull_mono (Finset.coe_subset.mpr hwp) hyw, ?_⟩
  obtain ⟨j, hPcell⟩ := hPw y hyE w hw hyw
  have hvert : ∀ v ∈ σ₁, v ∈ R.vertices := fun v hv =>
    R.down_closed hσ₁ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  set z := simplicialMap R φ x₁ with hzdef
  have hzP : z ∈ P j := by
    rw [hzy]
    exact hPcell y hyw
  have hℓz : 0 < ℓ z := by
    rw [hp₁, map_sum]
    simp only [map_smul, smul_eq_mul]
    obtain ⟨v, hvσ, hvB⟩ := Finset.not_subset.mp (htri σ₁ hσ₁ h3₁)
    refine Finset.sum_pos' (fun u hu => mul_nonneg (hw₁p u hu).le ?_)
      ⟨v, hvσ, mul_pos (hw₁p v hvσ) ((hℓv v (hvert v hvσ)).2 hvB)⟩
    by_cases huB : u ∈ Bv
    · exact ((hℓv u (hvert u hu)).1 huB).ge
    · exact ((hℓv u (hvert u hu)).2 huB).le
  have hkerle : ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j := fun hle => by
    have heq := eq_of_le_of_finrank_direction_le hle
      ⟨0, Submodule.mem_toAffineSubspace.mpr (Submodule.zero_mem _)⟩
      (by rw [Submodule.toAffineSubspace_direction, hker]; exact hP j)
    have hz0 : z ∈ (LinearMap.ker ℓ).toAffineSubspace := by
      rw [heq]
      exact hzP
    exact hℓz.ne' (LinearMap.mem_ker.mp (Submodule.mem_toAffineSubspace.mp hz0))
  have hnotle : ¬affineSpan ℝ (φ '' ↑σ₁) ⊓ affineSpan ℝ (φ '' ↑σ₂) ≤ P j := by
    by_cases hd : Disjoint σ₁ σ₂
    · exact hcross _ hσ₁V _ hσ₂V h3₁ h3₂ (htri σ₁ hσ₁ h3₁) (htri σ₂ hσ₂ h3₂) hd j hkerle _ _
        hw₁p (sum_weights hx₁h) hw₂p (sum_weights hx₂h) (by rw [← hp₁, ← hp₂, hpeq])
        (by rw [← hp₁]; exact hzP)
    · obtain ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hd
      intro hle
      exact hplane v (hσ₁V hv₁) j (fun _ => hkerle) (hle ((AffineSubspace.mem_inf_iff _ _ _).mpr
        ⟨subset_affineSpan ℝ _ (mem_image_of_mem φ hv₁),
          subset_affineSpan ℝ _ (mem_image_of_mem φ hv₂)⟩))
  obtain ⟨q, hqL, hqnot⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  obtain ⟨hq₁, hq₂⟩ := (AffineSubspace.mem_inf_iff _ _ _).mp hqL
  set d := q - z with hd
  have hdir : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}
      {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}, σ ∈ R.faces →
      σ.card = 3 → EqOn (simplicialMap R φ) A (convexHull ℝ (σ : Set _)) →
      ∀ q' ∈ affineSpan ℝ (φ '' ↑σ), ∀ z' ∈ affineSpan ℝ (φ '' ↑σ),
        ∃ e : EuclideanSpace ℝ (Fin 2), A.linear e = q' - z' := by
    intro σ A hσ h3 hA q' hq' z' hz'
    have himg : φ '' ↑σ = A '' ↑σ := image_congr fun v hv => by
      rw [← hA (subset_convexHull ℝ _ hv), simplicialMap_vertex R φ
        (R.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))]
    have hrange : Set.range ((↑) : σ → EuclideanSpace ℝ (Fin 2)) =
        (σ : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext
      simp
    have htop : affineSpan ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
      rw [← hrange]
      exact (R.indep hσ).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by rw [Fintype.card_coe, h3, finrank_euclideanSpace_fin])
    have hmem : q' -ᵥ z' ∈ (affineSpan ℝ (φ '' ↑σ)).direction :=
      AffineSubspace.vsub_mem_direction hq' hz'
    rw [himg, ← AffineSubspace.map_span, htop, AffineSubspace.map_direction,
      AffineSubspace.direction_top] at hmem
    obtain ⟨e, -, he⟩ := Submodule.mem_map.mp hmem
    exact ⟨e, he⟩
  obtain ⟨A₁, hA₁⟩ := exists_affineMap_eqOn_simplicialMap R φ hσ₁
  obtain ⟨A₂, hA₂⟩ := exists_affineMap_eqOn_simplicialMap R φ hσ₂
  have hz₁ : z ∈ affineSpan ℝ (φ '' ↑σ₁) := by
    rw [hp₁]
    exact sum_smul_mem_affineSpan_image (sum_weights hx₁h) φ
  have hz₂ : z ∈ affineSpan ℝ (φ '' ↑σ₂) := by
    rw [hpeq, hp₂]
    exact sum_smul_mem_affineSpan_image (sum_weights hx₂h) φ
  obtain ⟨e₁, he₁⟩ := hdir hσ₁ h3₁ hA₁ q hq₁ z hz₁
  obtain ⟨e₂, he₂⟩ := hdir hσ₂ h3₂ hA₂ q hq₂ z hz₂
  have hAx : ∀ {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}
      {x e : EuclideanSpace ℝ (Fin 2)}, A x = z → A.linear e = d → ∀ t : ℝ,
        A (x + t • e) = z + t • d := by
    intro A x e hx he t
    rw [add_comm x, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, map_smul, he, hx,
      add_comm]
  have hA₁x : A₁ x₁ = z := (hA₁ (interior_subset hx₁i)).symm
  have hA₂x : A₂ x₂ = z := by
    rw [← hA₂ (interior_subset hx₂i), hpeq]
  have hzt : z ∈ ec.target := by
    rw [hzy]
    exact ec.map_source hysrc
  have hy0 : ec.symm z = y := by
    rw [hzy, ec.left_inv hysrc]
  have hev : ∀ Uy ∈ 𝓝 y, ∀ᶠ t in 𝓝 (0 : ℝ),
      x₁ + t • e₁ ∈ interior (convexHull ℝ (σ₁ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      x₂ + t • e₂ ∈ interior (convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      z + t • d ∈ ec.target ∧ ec.symm (z + t • d) ∈ Uy ∩ U' := by
    intro Uy hUy
    have hc₁ : Continuous fun t : ℝ => x₁ + t • e₁ := by fun_prop
    have hc₂ : Continuous fun t : ℝ => x₂ + t • e₂ := by fun_prop
    have hcz : Continuous fun t : ℝ => z + t • d := by fun_prop
    have hsymm : ContinuousAt (fun t : ℝ => ec.symm (z + t • d)) 0 :=
      (ec.continuousAt_symm hzt).comp_of_eq hcz.continuousAt (by simp)
    refine (hc₁.continuousAt.eventually_mem ?_).and ((hc₂.continuousAt.eventually_mem ?_).and
      ((hcz.continuousAt.eventually_mem ?_).and (hsymm.eventually_mem ?_)))
    · simpa using isOpen_interior.mem_nhds hx₁i
    · simpa using isOpen_interior.mem_nhds hx₂i
    · simpa using ec.open_target.mem_nhds hzt
    · show Uy ∩ U' ∈ 𝓝 (ec.symm (z + (0 : ℝ) • d))
      rw [zero_smul, add_zero, hy0]
      exact Filter.inter_mem hUy (hU'o.mem_nhds hyU')
  have hdp : ∀ t : ℝ,
      x₁ + t • e₁ ∈ interior (convexHull ℝ (σ₁ : Set (EuclideanSpace ℝ (Fin 2)))) →
      x₂ + t • e₂ ∈ interior (convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2)))) →
      ec.symm (z + t • d) ∈ doublePointSet (regionGluedMap D ec R φ Rc) D.domain := by
    intro t h₁ h₂
    have hR₁ : x₁ + t • e₁ ∈ Rc.space :=
      hsub.space_eq ▸ R.convexHull_subset_space hσ₁ (interior_subset h₁)
    have hR₂ : x₂ + t • e₂ ∈ Rc.space :=
      hsub.space_eq ▸ R.convexHull_subset_space hσ₂ (interior_subset h₂)
    have hg₁ : regionGluedMap D ec R φ Rc (x₁ + t • e₁) = ec.symm (z + t • d) := by
      rw [regionGluedMap_of_mem D ec R φ hR₁, hA₁ (interior_subset h₁), hAx hA₁x he₁ t]
    have hg₂ : regionGluedMap D ec R φ Rc (x₂ + t • e₂) = ec.symm (z + t • d) := by
      rw [regionGluedMap_of_mem D ec R φ hR₂, hA₂ (interior_subset h₂), hAx hA₂x he₂ t]
    refine ⟨x₁ + t • e₁, hRdom hR₁, x₂ + t • e₂, hRdom hR₂, fun heq => hσne ?_, hg₁, hg₂⟩
    have ho₁ : x₁ + t • e₁ ∈ Analysis.Convex.openSimplex σ₁ := hint₁ ▸ h₁
    have ho₂ : x₁ + t • e₁ ∈ Analysis.Convex.openSimplex σ₂ := by
      rw [heq, ← hint₂]
      exact h₂
    exact Finset.Subset.antisymm
      (face_subset_of_mem_openSimplex_of_mem_convexHull R hσ₁ hσ₂ ho₁
        (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull σ₂ ho₂))
      (face_subset_of_mem_openSimplex_of_mem_convexHull R hσ₂ hσ₁ ho₂
        (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull σ₁ ho₁))
  have hνz : ν z = 0 := by
    rw [hzy]
    exact (hνw y hyU').mp hyw
  have hνt : ∀ t : ℝ, ν (z + t • d) = t * ν.linear d := fun t => by
    rw [add_comm, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, hνz, add_zero, map_smul,
      smul_eq_mul]
  have hνd : ν.linear d ≠ 0 := by
    intro h0
    obtain ⟨t, ⟨-, -, h₃, h₄⟩, ht⟩ := (((hev U' (hU'o.mem_nhds hyU')).filter_mono
      nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
    have hν0 : ν (ec (ec.symm (z + t • d))) = 0 := by
      rw [ec.right_inv h₃, hνt, h0, mul_zero]
    have hyw' : ec.symm (z + t • d) ∈ wallSystemCell ρ w := (hνw _ h₄.2).mpr hν0
    have hmemP : z + t • d ∈ P j := by
      have h := hPcell _ hyw'
      rwa [ec.right_inv h₃] at h
    have hdP : d ∈ (P j).direction := by
      have hv := AffineSubspace.vsub_mem_direction hmemP hzP
      rw [vsub_eq_sub, add_sub_cancel_left] at hv
      have h := (P j).direction.smul_mem t⁻¹ hv
      rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul] at h
    apply hqnot
    have h := AffineSubspace.vadd_mem_of_mem_direction hdP hzP
    rwa [vadd_eq_add, hd, sub_add_cancel] at h
  intro Uy hUy
  obtain ⟨t₁, ⟨h₁, h₂, h₃, h₄⟩, ht₁⟩ := (((hev Uy hUy).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  obtain ⟨t₂, ⟨k₁, k₂, k₃, k₄⟩, ht₂⟩ := (((hev Uy hUy).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Iio (0 : ℝ)) (a := 0))).exists
  have hν₁ : ν (ec (ec.symm (z + t₁ • d))) = t₁ * ν.linear d := by
    rw [ec.right_inv h₃, hνt]
  have hν₂ : ν (ec (ec.symm (z + t₂ • d))) = t₂ * ν.linear d := by
    rw [ec.right_inv k₃, hνt]
  have ht₁' : 0 < t₁ := ht₁
  have ht₂' : t₂ < 0 := ht₂
  rcases lt_or_gt_of_ne hνd with hneg | hpos
  · exact ⟨⟨_, ⟨hdp t₁ h₁ h₂, h₄.1⟩, hνm _ h₄.2 (by
        rw [hν₁]
        exact mul_neg_of_pos_of_neg ht₁' hneg)⟩,
      ⟨_, ⟨hdp t₂ k₁ k₂, k₄.1⟩, hνp _ k₄.2 (by
        rw [hν₂]
        exact mul_pos_of_neg_of_neg ht₂' hneg)⟩⟩
  · exact ⟨⟨_, ⟨hdp t₂ k₁ k₂, k₄.1⟩, hνm _ k₄.2 (by
        rw [hν₂]
        exact mul_neg_of_neg_of_pos ht₂' hpos)⟩,
      ⟨_, ⟨hdp t₁ h₁ h₂, h₄.1⟩, hνp _ h₄.2 (by
        rw [hν₁]
        exact mul_pos ht₁' hpos)⟩⟩

open Classical in
theorem exists_wallGenericVertexMap (D : SingularTwoCell M) {BdM C V : Set M} {ι : Type}
    (ecf : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓf : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) (Eb Eb' : ι → Set M)
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)} (i₀ : ι)
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ecf ℓf Eb Eb')
    (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C) (hVec : V ⊆ (ecf i₀).source)
    (hVE : closure V ⊆ interior (Eb i₀))
    (Rc Lc Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (hLR : Lc.faces ⊆ Rc.faces) (hAR : Ac.faces ⊆ Rc.faces)
    (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (hsub : IsSubdivision R Rc) (hRsfin : R.faces.Finite)
    (hlinear : ∀ s ∈ R.faces,
      ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
        EqOn (fun x => ecf i₀ (D x)) A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      AdmissibleVertexMap D (ecf i₀) (ℓf i₀) Lc Ac R Bv φ τ ∧
        (∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
          (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
            (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker (ℓf i₀)) + 1 →
            AffineIndependent ℝ
              (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
            AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2)))) ∧
        (∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
          FreeSourceGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain y →
            y ∉ wallSystemSkeleton Q ρ) ∧
        (∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
          IsFreeDoubleGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain BdM y →
            ∀ σ ∈ R.faces, σ.card ≤ 2 →
              y ∈ regionGluedMap D (ecf i₀) R φ Rc ''
                  (Rc.space ∩ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) →
                ∀ w ∈ wallSystemWalls Q, y ∉ wallSystemCell ρ w) ∧
        ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
          IsFreeInteriorDoubleGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain BdM y →
            ∀ w ∈ wallSystemWalls Q, y ∈ wallSystemCell ρ w →
              ∃ cm ∈ wallSystemCells Q, ∃ cp ∈ wallSystemCells Q, cm ≠ cp ∧
                y ∈ wallSystemCell ρ cm ∧ y ∈ wallSystemCell ρ cp ∧
                ∀ U ∈ 𝓝 y,
                  (doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain ∩ U ∩
                    wallSystemCellInt ρ cm).Nonempty ∧
                  (doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain ∩ U ∩
                    wallSystemCellInt ρ cp).Nonempty := by
  let _ := hLR
  let _ := hAR
  set ec := ecf i₀ with hecdef
  set ℓ := ℓf i₀ with hℓdef
  have hℓ : ℓ ≠ 0 := hsys.normalNe i₀
  have hker2 : Module.finrank ℝ (LinearMap.ker ℓ) = 2 := by
    have hrange : LinearMap.range ℓ = ⊤ := by
      obtain ⟨q, hq⟩ : ∃ q, ℓ q ≠ 0 := by
        by_contra h
        push Not at h
        exact hℓ (LinearMap.ext h)
      refine eq_top_iff.mpr fun r _ => ⟨(r / ℓ q) • q, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hq]
    have h := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h
    omega
  have hvfin : R.vertices.Finite := Set.Finite.preimage Finset.singleton_injective.injOn hRsfin
  have hvert : ∀ σ ∈ R.faces, ∀ v ∈ σ, v ∈ R.vertices := fun σ hσ v hv =>
    R.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  obtain ⟨Bv, hBvR, hBvL, -, -, hB0, hBpos⟩ := exists_admissibleVertexMap_of_adaptedChart D
    hproper hmapC ec ℓ hVec (hsys.chartC i₀) (hsys.chartBd i₀) Rc Lc Ac R hRsfin hsub hRdom hRV
    hLspace one_pos
  obtain ⟨U, hU⟩ : ∃ U : Finset (EuclideanSpace ℝ (Fin 2)), U = hvfin.toFinset := ⟨_, rfl⟩
  have hmemU : ∀ v, v ∈ U ↔ v ∈ R.vertices := fun v => by
    rw [hU]
    exact hvfin.mem_toFinset
  obtain ⟨Vf, hVfdef⟩ : ∃ Vf : Finset (EuclideanSpace ℝ (Fin 2)),
      Vf = U.filter fun v => v ∉ Ac.space := ⟨_, rfl⟩
  have hVf : ∀ u, u ∈ Vf ↔ u ∈ U ∧ u ∉ Ac.space := fun u => by
    rw [hVfdef, Finset.mem_filter]
  have hφ₀ : ∀ u ∈ U, (ℓ (ec (D u)) = 0 ↔ u ∈ Bv) ∧ 0 ≤ ℓ (ec (D u)) := by
    intro u hu
    have huR := (hmemU u).mp hu
    by_cases huB : u ∈ Bv
    · exact ⟨⟨fun _ => huB, fun _ => hB0 u huR huB⟩, (hB0 u huR huB).ge⟩
    · exact ⟨⟨fun h => absurd h (hBpos u huR huB).ne', fun h => absurd h huB⟩,
        (hBpos u huR huB).le⟩
  have hAc : ∀ c : Finset Ea, ∃ A : Ea →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3), c ∈ Q.faces →
      wallSystemCell ρ c ⊆ Eb' i₀ → ∀ x ∈ wallSystemCell ρ c, ec x = A (ρ x) := by
    intro c
    by_cases h : c ∈ Q.faces ∧ wallSystemCell ρ c ⊆ Eb' i₀
    · obtain ⟨A, hA⟩ := hsys.chartAffine i₀ c h.1 h.2
      exact ⟨A, fun _ _ => hA⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Af hAf using hAc
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
  obtain ⟨SS, hSS⟩ : ∃ SS : Set (Finset Ea × Ea × Ea),
      SS = {q | q.1 ∈ Q.faces ∧ q.2.1 ∈ q.1 ∧ q.2.2 ∈ q.1} := ⟨_, rfl⟩
  have hSSfin : SS.Finite := by
    rw [hSS]
    refine (hsys.finiteFaces.prod ((hsys.finiteFaces.biUnion fun c _ => c.finite_toSet).prod
      (hsys.finiteFaces.biUnion fun c _ => c.finite_toSet))).subset fun q hq => ?_
    exact ⟨hq.1, mem_biUnion hq.1 hq.2.1, mem_biUnion hq.1 hq.2.2⟩
  have : Finite SS := hSSfin.to_subtype
  obtain ⟨dv, hdv⟩ : ∃ dv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3), dv = fun a b => if b = a then e₀ else b - a := ⟨_, rfl⟩
  have hdvne : ∀ a b, dv a b ≠ 0 := by
    intro a b
    rw [hdv]
    dsimp only
    split_ifs with h
    · exact he₀
    · exact sub_ne_zero.mpr h
  have hdvmem : ∀ a b, b -ᵥ a ∈ ℝ ∙ dv a b := by
    intro a b
    rw [hdv]
    dsimp only
    split_ifs with h
    · rw [h, vsub_self]
      exact Submodule.zero_mem _
    · exact Submodule.mem_span_singleton_self _
  obtain ⟨S, hSdef⟩ : ∃ S : SS → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
      S = fun q => AffineSubspace.mk' (Af q.1.1 q.1.2.1)
        (ℝ ∙ dv (Af q.1.1 q.1.2.1) (Af q.1.1 q.1.2.2)) := ⟨_, rfl⟩
  have hS : ∀ j, Module.finrank ℝ (S j).direction = 1 := fun j => by
    rw [hSdef]
    dsimp only
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton (hdvne _ _)
  obtain ⟨SP, hSP⟩ : ∃ SP : Set (Finset Ea × Finset Ea),
      SP = {q | q.1 ∈ Q.faces ∧ q.2 ∈ Q.faces ∧ q.2 ⊆ q.1 ∧ q.2.card = 3} := ⟨_, rfl⟩
  have hSPfin : SP.Finite := by
    rw [hSP]
    exact (hsys.finiteFaces.prod hsys.finiteFaces).subset fun q hq => ⟨hq.1, hq.2.1⟩
  have : Finite SP := hSPfin.to_subtype
  obtain ⟨P, hPdef⟩ : ∃ P : SP → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
      P = fun q => affineSpan ℝ (Af q.1.1 '' ↑q.1.2) := ⟨_, rfl⟩
  have hmemSP : ∀ q, q ∈ SP → q.2.card = 3 := fun q hq => by
    rw [hSP] at hq
    exact hq.2.2.2
  have hP : ∀ j, Module.finrank ℝ (P j).direction ≤ 2 := fun j => by
    have h := finrank_direction_affineSpan_image_le_card_sub_one j.1.2 (Af j.1.1)
    have h3 : j.1.2.card = 3 := hmemSP j.1 j.2
    rw [hPdef]
    dsimp only
    omega
  have hRcomp : IsCompact Rc.space := by
    rw [← hsub.space_eq]
    exact hRsfin.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hKc : IsCompact ((fun x => ec (D x)) '' Rc.space) :=
    hRcomp.image_of_continuousOn (ec.continuousOn.comp (D.continuousOn.mono hRdom)
      fun x hx => hVec (hRV hx))
  have hOopen : IsOpen (ec '' (interior (Eb i₀) ∩ ec.source)) :=
    ec.isOpen_image_of_subset_source (isOpen_interior.inter ec.open_source) inter_subset_right
  have hKO : (fun x => ec (D x)) '' Rc.space ⊆ ec '' (interior (Eb i₀) ∩ ec.source) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨D x, ⟨hVE (subset_closure (hRV hx)), hVec (hRV hx)⟩, rfl⟩
  obtain ⟨δ, hδ, hδO⟩ := hKc.exists_cthickening_subset_open hOopen hKO
  obtain ⟨φ, hfix, hclose, hlay, hguard, hplane, hskel, hfold, hcross⟩ :=
    exists_small_vertexMap_generic_lines_planes_in_halfSpace U Vf Bv Ac.space hVf ℓ hℓ
      (fun v => ec (D v)) hφ₀ S hS P hP (lt_min hτ hδ)
  have hℓv : ∀ v ∈ R.vertices, (v ∈ Bv → ℓ (φ v) = 0) ∧ (v ∉ Bv → 0 < ℓ (φ v)) := by
    intro v hv
    by_cases hvV : v ∈ Vf
    · exact hlay v hvV
    · rw [hfix hvV]
      exact ⟨hB0 v hv, hBpos v hv⟩
  have hadm : AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ :=
    ⟨hBvR, hBvL, fun v _ => lt_of_lt_of_le (hclose v) (min_le_left _ _),
      fun v _ hvA => hfix fun h => ((hVf v).mp h).2 hvA, fun v hv hvB => (hℓv v hv).1 hvB,
      fun v hv hvB => (hℓv v hv).2 hvB⟩
  have hguardleaf : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker ℓ) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))) := by
    intro s hs h4 h3 hind
    exact hguard s (fun v hv => (hmemU v).mpr (hs hv)) h4 (by rw [hker2] at h3; exact h3) hind
  have htri : ∀ σ ∈ R.faces, σ.card = 3 → ¬σ ⊆ Bv := fun σ hσ h3 => by
    obtain ⟨A, hA⟩ := hlinear σ hσ
    exact not_subset_boundary_of_card_eq_three_of_eqOn_affineMap D ec ℓ hproper hVec
      (hsys.chartBd i₀) hsub hRdom hRV hB0 hσ h3 hA
  have hp₀ : ∀ x ∈ Rc.space, simplicialMap R (fun v => ec (D v)) x = ec (D x) := by
    intro x hx
    have hxR : x ∈ R.space := by
      rw [hsub.space_eq]
      exact hx
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hxR
    obtain ⟨A, hA⟩ := hlinear s hs
    exact simplicialMap_eq_of_eqOn_affineMap R _ hs hA hxs
  have hgR : ∀ x ∈ Rc.space, regionGluedMap D ec R φ Rc x ∈ Eb i₀ ∧
      regionGluedMap D ec R φ Rc x ∈ ec.source ∧
        ec (regionGluedMap D ec R φ Rc x) = simplicialMap R φ x := by
    intro x hx
    have hxR : x ∈ R.space := by
      rw [hsub.space_eq]
      exact hx
    have hd := dist_simplicialMap_lt_of_dist_vertices_lt R (φ := φ) (ψ := fun v => ec (D v))
      (fun v _ => lt_of_lt_of_le (hclose v) (min_le_right _ _)) hxR
    rw [hp₀ x hx] at hd
    obtain ⟨q, ⟨hqE, hqs⟩, hq⟩ := hδO (mem_cthickening_of_dist_le _ (ec (D x)) δ _
      ⟨x, hx, rfl⟩ hd.le)
    rw [regionGluedMap_of_mem D ec R φ hx, ← hq, ec.left_inv hqs]
    exact ⟨interior_subset hqE, hqs, rfl⟩
  have hsubVf : ∀ σ ∈ R.faces, (∀ v ∈ σ, v ∉ Ac.space) → σ ⊆ Vf := fun σ hσ hfr v hv =>
    (hVf v).mpr ⟨(hmemU v).mpr (hvert σ hσ v hv), hfr v hv⟩
  have hSk : ∀ y ∈ Eb i₀, y ∈ wallSystemSkeleton Q ρ → ∃ j, ec y ∈ S j := by
    intro y hyE hyskel
    unfold wallSystemSkeleton at hyskel
    obtain ⟨e, ⟨he, he2⟩, hye⟩ := mem_iUnion₂.mp hyskel
    obtain ⟨c, hc, hec⟩ := hsys.memCell e he
    have hyc : y ∈ wallSystemCell ρ c := convexHull_mono (Finset.coe_subset.mpr hec) hye
    have hcE : wallSystemCell ρ c ⊆ Eb' i₀ := hsys.starLayer i₀ c hc ⟨y, hyc, hyE⟩
    have hecy : ec y = Af c (ρ y) := hAf c hc.1 hcE y hyc
    have hene : e.Nonempty := Q.nonempty_of_mem_faces he
    obtain ⟨e0, e1, he0, he1, hesub⟩ : ∃ e0 e1, e0 ∈ e ∧ e1 ∈ e ∧ e ⊆ {e0, e1} := by
      obtain ⟨a, ha⟩ := hene
      by_cases hsub1 : e ⊆ {a}
      · exact ⟨a, a, ha, ha, fun v hv => Finset.mem_insert_of_mem (hsub1 hv)⟩
      · obtain ⟨b, hb, hba⟩ := Finset.not_subset.mp hsub1
        have hab : b ≠ a := fun h => hba (by rw [h]; exact Finset.mem_singleton_self a)
        refine ⟨a, b, ha, hb, fun u hu => ?_⟩
        by_contra hu'
        have hsub3 : ({a, b, u} : Finset Ea) ⊆ e := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact hu
        have hcard : ({a, b, u} : Finset Ea).card = 3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'
          rw [Finset.card_insert_of_notMem (by simp [hab.symm, Ne.symm hu'.1]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hu'.2]), Finset.card_singleton]
        have := Finset.card_le_card hsub3
        omega
    have hq : ((c, e0, e1) : Finset Ea × Ea × Ea) ∈ SS := by
      rw [hSS]
      exact ⟨hc.1, hec he0, hec he1⟩
    refine ⟨⟨_, hq⟩, ?_⟩
    rw [hecy, hSdef]
    dsimp only
    have hρ : ρ y ∈ convexHull ℝ ({e0, e1} : Set Ea) := by
      refine convexHull_mono ?_ hye
      rw [← Finset.coe_pair]
      exact Finset.coe_subset.mpr hesub
    have himg := mem_image_of_mem (Af c) hρ
    rw [AffineMap.image_convexHull, image_pair] at himg
    refine convexHull_min ?_ (AffineSubspace.convex _) himg
    rintro _ (rfl | rfl)
    · exact AffineSubspace.self_mem_mk' _ _
    · exact AffineSubspace.mem_mk'.mpr (hdvmem _ _)
  have hPw : ∀ y ∈ Eb i₀, ∀ w ∈ wallSystemWalls Q, y ∈ wallSystemCell ρ w →
      ∃ j, ∀ x ∈ wallSystemCell ρ w, ec x ∈ P j := by
    intro y hyE w hw hyw
    obtain ⟨c, hc, hwc⟩ := hsys.memCell w hw.1
    have hyc : y ∈ wallSystemCell ρ c := convexHull_mono (Finset.coe_subset.mpr hwc) hyw
    have hcE : wallSystemCell ρ c ⊆ Eb' i₀ := hsys.starLayer i₀ c hc ⟨y, hyc, hyE⟩
    have hq : ((c, w) : Finset Ea × Finset Ea) ∈ SP := by
      rw [hSP]
      exact ⟨hc.1, hw.1, hwc, hw.2⟩
    refine ⟨⟨_, hq⟩, fun x hx => ?_⟩
    rw [hAf c hc.1 hcE x (convexHull_mono (Finset.coe_subset.mpr hwc) hx), hPdef]
    dsimp only
    refine convexHull_subset_affineSpan _ ?_
    rw [← AffineMap.image_convexHull]
    exact mem_image_of_mem _ hx
  have hskelgen := notMem_wallSystemSkeleton_of_generic D ec ℓ hℓ hsub hguardleaf htri hsubVf
    (fun x hx => ⟨(hgR x hx).1, (hgR x hx).2.2⟩) S hSk hskel
  exact ⟨Bv, φ, hadm, hguardleaf, hskelgen,
    notMem_wallSystemCell_of_generic_edge D ec ℓ hℓ hker2 (hsys.chartBd i₀) hsub hRdom
      hguardleaf htri hℓv hsubVf hgR P hP hPw hfold,
    exists_wallSystemCells_of_generic_crossing D ecf ℓf Eb Eb' i₀ hsys hker2 hsub hRdom
      hguardleaf htri hℓv hsubVf hgR P hP hPw hplane hcross hskelgen⟩

end MetricAmbient

end DifferentialGeometry.Topology.PiecewiseLinear
