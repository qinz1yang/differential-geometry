/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.Nat.Nth
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

@[expose] public section

section

open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_geometricLink_pair_openSegment_of_eventually_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hG : IsCombinatorialManifold 1 G) {q d : E} (hq : {q} ∈ G.faces) (hd : d ≠ 0)
    (hlocal : ∀ᶠ x in 𝓝 q,
      x ∈ G.space ↔ x - q ∈ Submodule.span ℝ ({d} : Set E)) :
    ∃ a b : E, a ≠ b ∧
      {a} ∈ (SimplicialComplex.geometricLink G {q}).faces ∧
      {b} ∈ (SimplicialComplex.geometricLink G {q}).faces ∧
      q ∈ openSegment ℝ a b := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let P := Submodule.span ℝ ({d} : Set E)
  have hdP : d ∈ P := Submodule.subset_span (by simp)
  have hray (e : E) (he : e ∈ P) :
      ∀ᶠ t : ℝ in 𝓝 0, 0 < t → q + t • e ∈ G.space := by
    have hc : Continuous (fun t : ℝ => q + t • e) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Filter.Tendsto (fun t : ℝ => q + t • e) (𝓝 0) (𝓝 q) := by
      simpa only [zero_smul, add_zero] using hc.tendsto 0
    filter_upwards [htend.eventually hlocal] with t ht
    intro _
    apply ht.mpr
    simpa only [add_sub_cancel_left] using P.smul_mem t he
  obtain ⟨c, hc, haL⟩ :=
    exists_ray_mem_geometricLink_space_of_eventually G hq hd (hray d hdP)
  obtain ⟨e, he, hbL⟩ := exists_ray_mem_geometricLink_space_of_eventually G hq
    (neg_ne_zero.mpr hd) (hray (-d) (P.neg_mem hdP))
  let a := q + c • d
  let b := q + e • (-d)
  have hcard : ∀ s ∈ G.faces, s.card ≤ 2 := by
    intro s hs
    simpa only [Nat.reduceAdd] using hG.card_le G hs
  have haN : a ≠ q ∧ {q, a} ∈ G.faces := by
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard q] at haL
    exact haL
  have hbN : b ≠ q ∧ {q, b} ∈ G.faces := by
    rw [geometricLink_space_eq_neighbors_of_card_le G hcard q] at hbL
    exact hbL
  have haF : {a} ∈ (SimplicialComplex.geometricLink G {q}).faces := by
    apply (SimplicialComplex.mem_geometricLink_singleton G q {a}).mpr
    exact ⟨Finset.singleton_nonempty a, by simpa using haN.1.symm, haN.2⟩
  have hbF : {b} ∈ (SimplicialComplex.geometricLink G {q}).faces := by
    apply (SimplicialComplex.mem_geometricLink_singleton G q {b}).mpr
    exact ⟨Finset.singleton_nonempty b, by simpa using hbN.1.symm, hbN.2⟩
  have hab : a ≠ b := by
    intro hab'
    have hvec : c • d = e • (-d) := by
      change q + c • d = q + e • (-d) at hab'
      exact add_left_cancel hab'
    have hzero : (c + e) • d = 0 := by
      rw [add_smul, hvec, smul_neg, neg_add_cancel]
    exact (ne_of_gt (add_pos hc he)) ((smul_eq_zero.mp hzero).resolve_right hd)
  let t := c / (c + e)
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos hc (add_pos hc he)
    · rw [div_lt_one (add_pos hc he)]
      linarith
  have hcoeff : c - t * (e + c) = 0 := by
    dsimp only [t]
    rw [add_comm e c, div_mul_cancel₀ c (ne_of_gt (add_pos hc he)), sub_self]
  have hline : AffineMap.lineMap a b t = q := by
    rw [AffineMap.lineMap_apply_module']
    calc
      t • (b - a) + a = q + (c - t * (e + c)) • d := by
        dsimp only [a, b]
        module
      _ = q := by rw [hcoeff, zero_smul, add_zero]
  refine ⟨a, b, hab, haF, hbF, ?_⟩
  rw [← hline]
  exact lineMap_mem_openSegment ℝ a b ht

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eventually_mem_closedStar_iff (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (p : E)
    :
    ∀ᶠ x in 𝓝 p, x ∈ closedStar K p ↔ x ∈ K.space := by
  obtain ⟨V, hV, hVstar⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (closedStar_mem_nhdsWithin K p)
  filter_upwards [hV] with x hx
  exact ⟨fun h => closedStar_subset_space K p h, fun h => hVstar ⟨hx, h⟩⟩

theorem geometricLink_space_eq_inter_submodule_of_eventually [DecidableEq E]
    (K M : Geometry.SimplicialComplex ℝ E) [Finite M.faces] (hM : M.faces ⊆ K.faces)
    {p : E} (hp : {p} ∈ M.faces) (P : Submodule ℝ E)
    (hlocal : ∀ᶠ x in 𝓝 p, x ∈ M.space ↔ x - p ∈ P) :
    (SimplicialComplex.geometricLink M {p}).space =
      (SimplicialComplex.geometricLink K {p}).space ∩ {x | x - p ∈ P} := by
  have hsub : (SimplicialComplex.geometricLink M {p}).space ⊆
      (SimplicialComplex.geometricLink K {p}).space := by
    apply space_mono_of_faces_subset
    intro s hs
    obtain ⟨hne, hp, hs⟩ := (SimplicialComplex.mem_geometricLink_singleton M p s).mp hs
    exact (SimplicialComplex.mem_geometricLink_singleton K p s).mpr ⟨hne, hp, hM hs⟩
  have hstar : ∀ᶠ x in 𝓝 p, x ∈ closedStar M p ↔ x - p ∈ P := by
    filter_upwards [eventually_mem_closedStar_iff M p, hlocal] with x hx hy
    exact hx.trans hy
  have hray (z : E) : Filter.Tendsto (fun r : ℝ => p + r • (z - p)) (𝓝[>] 0) (𝓝 p) := by
    have hcont : Continuous (fun r : ℝ => p + r • (z - p)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply Subset.antisymm
  · intro z hz
    obtain ⟨r, hrLocal, hr, hr1⟩ := ((hray z).eventually hlocal).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ)) |>.exists
    have hzP := hrLocal.mp (mem_convexHull_insert_of_mem_geometricLink_space M hz hr.le hr1.le)
    have hsmul : r • (z - p) ∈ P := by simpa only [add_sub_cancel_left] using hzP
    have hzP' : z - p ∈ P := by
      have h := P.smul_mem r⁻¹ hsmul
      simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using h
    exact ⟨hsub hz, hzP'⟩
  · rintro z ⟨hzK, hzP⟩
    obtain ⟨r, hrStar, hr, hr1⟩ := ((hray z).eventually hstar).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ)) |>.exists
    have hxstar : p + r • (z - p) ∈ closedStar M p := hrStar.mpr (by
      simpa only [add_sub_cancel_left] using P.smul_mem r hzP)
    rw [closedStar_eq_coneComplex_space M hp] at hxstar
    rcases (mem_coneComplex_space_iff _).mp hxstar with hx | ⟨w, hw, t, ht, -, hwt⟩
    · have hzero : r • (z - p) = 0 := by simpa only [add_eq_left] using hx
      have hzp := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hr.ne')
      exact (notMem_geometricLink_space K (hzp ▸ hzK)).elim
    · have hzw := (isRadiallyInjective_geometricLink K).eq_of_add_smul_eq hzK (hsub hw) hr ht hwt
      exact hzw.symm ▸ hw

theorem exists_pair_geometricLink_inter_span_singleton [dE : DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {p : E} (hp : {p} ∈ K.faces)
    (hK : K.space ∈ 𝓝 p) {d : E} (hd : d ≠ 0) :
    ∃ a b : E, a ≠ b ∧ (SimplicialComplex.geometricLink K {p}).space ∩
      {x | x - p ∈ Submodule.span ℝ ({d} : Set E)} = {a, b} := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  have hdir (v : E) : ∀ᶠ r : ℝ in 𝓝 0, 0 < r → p + r • v ∈ K.space := by
    have hcont : Continuous (fun r : ℝ => p + r • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Filter.Tendsto (fun r : ℝ => p + r • v) (𝓝 0) (𝓝 p) := by
      simpa only [zero_smul, add_zero] using hcont.tendsto 0
    exact (htend.eventually_mem hK).mono fun _ h _ => h
  obtain ⟨a, ha, haK⟩ := exists_ray_mem_geometricLink_space_of_eventually K hp hd (hdir d)
  obtain ⟨b, hb, hbK⟩ := exists_ray_mem_geometricLink_space_of_eventually K hp (neg_ne_zero.mpr hd)
      (hdir (-d))
  have hab : p + a • d ≠ p + b • (-d) := by
    intro h
    have hvec : a • d = b • (-d) := add_left_cancel h
    have hzero : (a + b) • d = 0 := by rw [add_smul, hvec, smul_neg, neg_add_cancel]
    exact (ne_of_gt (add_pos ha hb)) ((smul_eq_zero.mp hzero).resolve_right hd)
  refine ⟨p + a • d, p + b • (-d), hab, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxd⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hxd
    rcases lt_trichotomy t 0 with htneg | htzero | htpos
    · have hbx : p + b • (-d) = p + ((-b) / t) • (x - p) := by
        rw [← ht, smul_smul, div_mul_cancel₀ _ htneg.ne, neg_smul, smul_neg]
      have heq := isRadiallyInjective_geometricLink K x hx _ hbK ((-b) / t)
        (div_pos_of_neg_of_neg (neg_neg_of_pos hb) htneg) hbx
      exact Or.inr heq.symm
    · have hxp : x = p := by rw [htzero, zero_smul] at ht; exact sub_eq_zero.mp ht.symm
      exact (notMem_geometricLink_space K (hxp ▸ hx)).elim
    · have hax : p + a • d = p + (a / t) • (x - p) := by
        rw [← ht, smul_smul, div_mul_cancel₀ _ htpos.ne']
      have heq := isRadiallyInjective_geometricLink K x hx _ haK (a / t) (div_pos ha htpos) hax
      exact Or.inl heq.symm
  · rintro (rfl | rfl)
    · exact ⟨haK, Submodule.mem_span_singleton.mpr ⟨a, by simp only [add_sub_cancel_left]⟩⟩
    · exact ⟨hbK, Submodule.mem_span_singleton.mpr ⟨-b, by
        simp only [add_sub_cancel_left, neg_smul, smul_neg]⟩⟩

theorem exists_pair_geometricLink_fiber_of_eventually_plane
    [FiniteDimensional ℝ E] [dE : DecidableEq E]
    (K M : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite M.faces]
    (hM : M.faces ⊆ K.faces) {p : E} (hp : {p} ∈ M.faces) (hK : K.space ∈ 𝓝 p)
    (P : Submodule ℝ E) (hP : Module.finrank ℝ P = 2)
    (hlocal : ∀ᶠ x in 𝓝 p, x ∈ M.space ↔ x - p ∈ P)
    (ℓ : E →ₗ[ℝ] ℝ) (hpℓ : ℓ p = 0) {v : E} (hvP : v ∈ P) (hvℓ : ℓ v ≠ 0) :
    (∃ a b : E, a ≠ b ∧ (SimplicialComplex.geometricLink M {p}).space ∩ {x | ℓ x = 0} = {a, b}) ∧
      (∃ x ∈ (SimplicialComplex.geometricLink M {p}).space, 0 < ℓ x) ∧
      (∃ x ∈ (SimplicialComplex.geometricLink M {p}).space, ℓ x < 0) := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  have hℓ : ℓ ≠ 0 := fun h => hvℓ (by rw [h, LinearMap.zero_apply])
  have hsup : P ⊔ LinearMap.ker ℓ = ⊤ := sup_ker_eq_top_of_apply_ne_zero P ℓ hvP hvℓ
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hℓ
  have hinf : Module.finrank ℝ (P ⊓ LinearMap.ker ℓ : Submodule ℝ E) = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P (LinearMap.ker ℓ)
    rw [hsup, finrank_top, hP] at h
    omega
  let I := P ⊓ LinearMap.ker ℓ
  have : Nontrivial I := Module.nontrivial_of_finrank_pos (by
    rw [show Module.finrank ℝ I = 1 from hinf]
    norm_num)
  obtain ⟨d, hd⟩ := exists_ne (0 : I)
  have hd0 : (d : E) ≠ 0 := fun h => hd (Subtype.ext h)
  have hspan : I = Submodule.span ℝ ({(d : E)} : Set E) :=
    eq_span_singleton_of_mem_of_finrank_eq_one hinf d.property hd0
  have hlink := geometricLink_space_eq_inter_submodule_of_eventually K M hM hp P hlocal
  have hpair : ∃ a b : E, a ≠ b ∧
      (SimplicialComplex.geometricLink M {p}).space ∩ {x | ℓ x = 0} = {a, b} := by
    obtain ⟨a, b, hab, hpair⟩ := exists_pair_geometricLink_inter_span_singleton K (hM hp) hK hd0
    refine ⟨a, b, hab, ?_⟩
    rw [← hpair, ← hspan, hlink]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, I, Submodule.mem_inf, LinearMap.mem_ker,
      map_sub, hpℓ, sub_zero]
    tauto
  have hray (w : E) (hw : w ≠ 0) :
      ∃ s : ℝ, 0 < s ∧ p + s • w ∈ (SimplicialComplex.geometricLink K {p}).space := by
    apply exists_ray_mem_geometricLink_space_of_eventually K (hM hp) hw
    have hcont : Continuous (fun s : ℝ => p + s • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Filter.Tendsto (fun s : ℝ => p + s • w) (𝓝 0) (𝓝 p) := by
      simpa only [zero_smul, add_zero] using hcont.tendsto 0
    exact (htend.eventually_mem hK).mono fun _ h _ => h
  let w := (ℓ v)⁻¹ • v
  have hwP : w ∈ P := P.smul_mem _ hvP
  have hwℓ : ℓ w = 1 := by simp only [w, map_smul, smul_eq_mul, inv_mul_cancel₀ hvℓ]
  have hw : w ≠ 0 := fun h => one_ne_zero (hwℓ.symm.trans (by rw [h, map_zero]))
  obtain ⟨s, hs, hsK⟩ := hray w hw
  obtain ⟨t, ht, htK⟩ := hray (-w) (neg_ne_zero.mpr hw)
  refine ⟨hpair, ⟨p + s • w, ?_, ?_⟩, ⟨p + t • (-w), ?_, ?_⟩⟩
  · rw [hlink]
    exact ⟨hsK, by simpa only [mem_ofPred_eq, add_sub_cancel_left] using P.smul_mem s hwP⟩
  · simpa only [map_add, hpℓ, map_smul, hwℓ, smul_eq_mul, mul_one, zero_add] using hs
  · rw [hlink]
    exact ⟨htK, by simpa only [mem_ofPred_eq, add_sub_cancel_left] using P.smul_mem t (P.neg_mem
        hwP)⟩
  · simpa only [map_add, hpℓ, map_smul, map_neg, hwℓ, smul_eq_mul, mul_neg, mul_one,
      zero_add, neg_lt_zero] using ht
end DifferentialGeometry.Topology.PiecewiseLinear
