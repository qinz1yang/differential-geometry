/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.Connected.CompactRegion
import DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed
import DifferentialGeometry.Topology.PiecewiseLinear.BallUnionFrontier
import DifferentialGeometry.Topology.PiecewiseLinear.BicollarEmbedding
import DifferentialGeometry.Topology.PiecewiseLinear.BallSeparation

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isConnected_compl_of_isPLBall_three {B : Set E3} (hB : IsPLBall 3 B) :
    IsConnected Bᶜ := by
  have hc : IsClosed B := hB.isPolyhedron.isClosed
  have hcomp : IsCompact B := hB.isPolyhedron.isCompact
  exact isConnected_compl_of_isBicollared_frontier hc
    (hcomp.of_isClosed_subset isClosed_frontier hc.frontier_subset)
    hB.isPLSphere_frontier.isConnected hB.interior_nonempty
    (nonempty_compl.mpr hcomp.ne_univ) hB.isBicollared_frontier

theorem IsPLBall.subset_of_isCompact_frontier_subset {A B : Set E3} (hB : IsPLBall 3 B)
    (hA : IsCompact A) (h : frontier A ⊆ B) : A ⊆ B :=
  subset_of_isCompact_of_frontier_subset_of_isPreconnected_compl hA hB.isPolyhedron.isCompact
    (isConnected_compl_of_isPLBall_three hB).isPreconnected h

theorem IsPLBall.subset_of_disjoint_interior_frontier {A B : Set E3} (hB : IsPLBall 3 B)
    (hA : IsClosed A) (hfr : Disjoint (interior B) (frontier A))
    (hne : (interior B ∩ A).Nonempty) : B ⊆ A := by
  have hdim : Module.finrank ℝ E3 = 2 + 1 := by simp
  have hsub : interior B ⊆ A :=
    IsPreconnected.subset_of_disjoint_frontier
      (hB.isConnected_interior_of_finrank hdim).isPreconnected hne hfr
  rw [← hB.closure_interior_of_finrank hdim]
  exact closure_minimal hsub hA

theorem subset_interior_or_subset_compl_of_disjoint_frontier {A X : Set E3} (hX : IsClosed X)
    (hA : IsPreconnected A) (hAX : Disjoint A (frontier X)) : A ⊆ interior X ∨ A ⊆ Xᶜ := by
  by_cases hne : (A ∩ interior X).Nonempty
  · exact Or.inl (subset_interior_of_isPreconnected_of_disjoint_frontier hA hAX hne)
  · refine Or.inr fun z hz hzX => hne ⟨z, hz, ?_⟩
    by_contra hzi
    exact Set.disjoint_left.mp hAX hz ⟨hX.closure_eq.symm ▸ hzX, hzi⟩

theorem mem_interior_union_of_inter_frontier_eq {P Y O : Set E3} (hP : IsPLBall 3 P)
    (hY : IsPLBall 3 Y) (hO : IsOpen O) (hPY : O ∩ frontier P = O ∩ frontier Y)
    (hint : Disjoint (interior P) (interior Y)) {y : E3} (hyO : y ∈ O)
    (hy : y ∈ frontier P) : y ∈ interior (P ∪ Y) := by
  have hdim : Module.finrank ℝ E3 = 2 + 1 := by simp
  have hPreg : P ⊆ closure (interior P) := by
    rw [hP.closure_interior_of_finrank hdim]
  have hYreg : Y ⊆ closure (interior Y) := by
    rw [hY.closure_interior_of_finrank hdim]
  let _ : LocallyConnectedSpace (frontier P) :=
    IsPolyhedron.locallyConnectedSpace hP.isPLSphere_frontier.isPolyhedron
  exact DifferentialGeometry.Topology.mem_interior_union_of_inter_frontier_eq
    hP.isBicollared_frontier hP.isPolyhedron.isClosed hY.isPolyhedron.isClosed
    hPreg hYreg hO hPY hint hyO hy

theorem frontier_union_subset_of_theta {P D Ea Eb Ya J : Set E3} (hP : IsPLBall 3 P)
    (hYa : IsPLBall 3 Ya) (hE : Ea ∪ Eb = frontier P) (hEab : Ea ∩ Eb = J)
    (hDP : D ∩ P = J) (hYaf : frontier Ya = D ∪ Ea) (hEbc : IsClosed Eb) (hDc : IsClosed D)
    (hPa : Disjoint (interior P) Ya) : frontier (P ∪ Ya) ⊆ D ∪ Eb := by
  have hPc : IsClosed P := hP.isPolyhedron.isClosed
  have hYac : IsClosed Ya := hYa.isPolyhedron.isClosed
  have hEaP : Ea ⊆ P := fun z hz => hPc.frontier_subset (hE ▸ Or.inl hz)
  have hside : ∀ z ∈ Ea, z ∉ J → z ∈ interior (P ∪ Ya) := by
    intro z hz hzJ
    have hO : IsOpen (D ∪ Eb)ᶜ := (hDc.union hEbc).isOpen_compl
    have hzO : z ∈ (D ∪ Eb)ᶜ := by
      rintro (hzD | hzE)
      · exact hzJ (hDP ▸ ⟨hzD, hEaP hz⟩)
      · exact hzJ (hEab ▸ ⟨hz, hzE⟩)
    have hfr : (D ∪ Eb)ᶜ ∩ frontier P = (D ∪ Eb)ᶜ ∩ frontier Ya := by
      rw [← hE, hYaf]
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_union]
      tauto
    exact mem_interior_union_of_inter_frontier_eq hP hYa hO hfr
      (hPa.mono_right interior_subset) hzO (hE ▸ Or.inl hz)
  intro z hz
  have hzU : z ∈ P ∪ Ya := (hPc.union hYac).frontier_subset hz
  have hzJ : ∀ w ∈ J, w ∈ D ∪ Eb := fun w hw => Or.inr (hEab ▸ hw).2
  have hEa : z ∈ Ea → z ∈ D ∪ Eb := by
    intro hzE
    by_cases hzJ' : z ∈ J
    · exact hzJ z hzJ'
    · exact absurd (hside z hzE hzJ') hz.2
  rcases hzU with hzP | hzY
  · have hzf : z ∈ frontier P := by
      refine ⟨subset_closure hzP, fun hzi => hz.2 ?_⟩
      exact interior_mono subset_union_left hzi
    rw [← hE] at hzf
    rcases hzf with h | h
    · exact hEa h
    · exact Or.inr h
  · have hzf : z ∈ frontier Ya := by
      refine ⟨subset_closure hzY, fun hzi => hz.2 ?_⟩
      exact interior_mono subset_union_right hzi
    rw [hYaf] at hzf
    rcases hzf with h | h
    · exact Or.inl h
    · exact hEa h

theorem union_eq_and_disjoint_or_of_theta {P D E₁ E₂ Y₁ Y₂ J : Set E3} (hP : IsPLBall 3 P)
    (hY₁ : IsPLBall 3 Y₁) (hY₂ : IsPLBall 3 Y₂) (hE : E₁ ∪ E₂ = frontier P)
    (hE₁₂ : E₁ ∩ E₂ = J) (hDP : D ∩ P = J) (hY₁f : frontier Y₁ = D ∪ E₁)
    (hY₂f : frontier Y₂ = D ∪ E₂) (hE₁c : IsClosed E₁) (hE₂c : IsClosed E₂)
    (hDc : IsClosed D) (hE₁J : (E₁ \ J).Nonempty) :
    (P ∪ Y₁ = Y₂ ∧ Disjoint (interior P) Y₁) ∨ (P ∪ Y₂ = Y₁ ∧ Disjoint (interior P) Y₂) := by
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  exact isPLBall_union_eq_or_of_frontier_eq_union (E := E3) (n := 3)
    (by norm_num) hdim hP hY₁ hY₂ hP.isBicollared_frontier hY₁.isBicollared_frontier
    hY₂.isBicollared_frontier hE hE₁₂ hDP hY₁f hY₂f hE₁c hE₂c hDc hE₁J

theorem bentSide_of_chart {P Y U : Set E3} {φ : E3 → ℝ × ℝ × ℝ} {r ε : ℝ} {p : E3}
    (hU : IsOpen U) (hpU : p ∈ U) (hr : 0 < r) (hφ : IsPLHomeomorphOn φ U (Metric.ball 0 r))
    (hφp : φ p = 0) (hε : ε = 1 ∨ ε = -1) (hY : IsPLBall 3 Y)
    (hYU : ∀ y ∈ U, y ∈ frontier Y ↔
      ((φ y).2.2 = 0 ∧ (φ y).2.1 ≤ 0) ∨ ((φ y).2.1 = 0 ∧ 0 ≤ ε * (φ y).2.2))
    (hPU : ∀ y ∈ U, 0 < (φ y).2.1 → y ∈ interior P) :
    (Disjoint (interior P) Y → ∀ y ∈ U, (φ y).2.1 < 0 → 0 < ε * (φ y).2.2 →
      y ∈ interior Y) ∧
    (interior P ⊆ Y → ∀ y ∈ U, (φ y).2.1 < 0 → 0 < ε * (φ y).2.2 → y ∉ Y) := by
  have hdim : Module.finrank ℝ E3 = 2 + 1 := by simp
  have hYc : IsClosed Y := hY.isPolyhedron.isClosed
  have hYreg : closure (interior Y) = Y := hY.closure_interior_of_finrank hdim
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  set ψ := Function.invFunOn φ U with hψdef
  have hψc : ContinuousOn ψ (Metric.ball 0 r) := hφ.isPiecewiseAffineOn_invFunOn.continuousOn
  have hψU : ∀ z ∈ Metric.ball (0 : ℝ × ℝ × ℝ) r, ψ z ∈ U ∧ φ (ψ z) = z := fun z hz =>
    ⟨hφ.bijOn.surjOn.mapsTo_invFunOn hz, hφ.bijOn.invOn_invFunOn.2 hz⟩
  have hφU : ∀ y ∈ U, φ y ∈ Metric.ball (0 : ℝ × ℝ × ℝ) r ∧ ψ (φ y) = y := fun y hy =>
    ⟨hφ.bijOn.mapsTo hy, hφ.bijOn.invOn_invFunOn.1 hy⟩
  have hl1 : IsLinearMap ℝ (fun z : ℝ × ℝ × ℝ => z.2.1) :=
    { map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  have hl2 : IsLinearMap ℝ (fun z : ℝ × ℝ × ℝ => ε * z.2.2) :=
    { map_add := fun x y => by simp only [Prod.snd_add]; ring
      map_smul := fun c x => by simp only [Prod.smul_snd, smul_eq_mul]; ring }
  set Qb : Set (ℝ × ℝ × ℝ) := Metric.ball 0 r ∩ ({z | z.2.1 < 0} ∩ {z | 0 < ε * z.2.2})
    with hQbdef
  set R₁ : Set (ℝ × ℝ × ℝ) := Metric.ball 0 r ∩ {z | 0 < z.2.1} with hR₁def
  set R₂ : Set (ℝ × ℝ × ℝ) := Metric.ball 0 r ∩ {z | ε * z.2.2 < 0} with hR₂def
  have hQb : Convex ℝ Qb := (convex_ball 0 r).inter
    ((convex_halfSpace_lt hl1 0).inter (convex_halfSpace_gt hl2 0))
  have hR₁ : Convex ℝ R₁ := (convex_ball 0 r).inter (convex_halfSpace_gt hl1 0)
  have hR₂ : Convex ℝ R₂ := (convex_ball 0 r).inter (convex_halfSpace_lt hl2 0)
  have hball : ∀ a b c : ℝ, |a| < r → |b| < r → |c| < r →
      ((a, b, c) : ℝ × ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ × ℝ) r := by
    intro a b c ha hb hc
    simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs]
    exact max_lt ha (max_lt hb hc)
  set z₀ : ℝ × ℝ × ℝ := (0, r / 2, 0) with hz₀def
  set z₁ : ℝ × ℝ × ℝ := (0, r / 4, -(ε * (r / 4))) with hz₁def
  have hr0 : |(0 : ℝ)| < r := by rw [abs_zero]; exact hr
  have hz₀R : z₀ ∈ R₁ := ⟨hball _ _ _ hr0 (by rw [abs_lt]; constructor <;> linarith) hr0,
    show (0 : ℝ) < r / 2 by linarith⟩
  have hz₁b : z₁ ∈ Metric.ball (0 : ℝ × ℝ × ℝ) r := by
    refine hball _ _ _ hr0 (by rw [abs_lt]; constructor <;> linarith) ?_
    rcases hε with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith
  have hz₁R₁ : z₁ ∈ R₁ := ⟨hz₁b, show (0 : ℝ) < r / 4 by linarith⟩
  have hz₁R₂ : z₁ ∈ R₂ := by
    refine ⟨hz₁b, show ε * -(ε * (r / 4)) < 0 from ?_⟩
    rcases hε with rfl | rfl <;> linarith
  have hQc : IsPreconnected (ψ '' Qb) :=
    hQb.isPreconnected.image ψ (hψc.mono inter_subset_left)
  have hRc : IsPreconnected (ψ '' (R₁ ∪ R₂)) :=
    (IsPreconnected.union z₁ hz₁R₁ hz₁R₂ hR₁.isPreconnected hR₂.isPreconnected).image ψ
      (hψc.mono (union_subset inter_subset_left inter_subset_left))
  have hQfr : Disjoint (ψ '' Qb) (frontier Y) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, ⟨hzb, hz1, hz2⟩, rfl⟩ hfr
    have hz1' : z.2.1 < 0 := hz1
    have hz2' : 0 < ε * z.2.2 := hz2
    obtain ⟨hzU, hφz⟩ := hψU z hzb
    rcases (hYU _ hzU).mp hfr with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hφz] at h1
      rw [h1, mul_zero] at hz2'
      exact lt_irrefl 0 hz2'
    · rw [hφz] at h1
      exact (ne_of_lt hz1') h1
  have hRfr : Disjoint (ψ '' (R₁ ∪ R₂)) (frontier Y) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ hfr
    obtain ⟨hzU, hφz⟩ := hψU z (union_subset inter_subset_left inter_subset_left hz)
    have h := (hYU _ hzU).mp hfr
    rw [hφz] at h
    rcases hz with ⟨-, hz1⟩ | ⟨-, hz2⟩
    · have hz1' : 0 < z.2.1 := hz1
      rcases h with ⟨-, h1⟩ | ⟨h1, -⟩
      · linarith
      · linarith
    · have hz2' : ε * z.2.2 < 0 := hz2
      rcases h with ⟨h1, -⟩ | ⟨-, h1⟩
      · rw [h1, mul_zero] at hz2'
        exact lt_irrefl 0 hz2'
      · linarith
  have hcover : ∀ y ∈ U, y ∈ ψ '' Qb ∨ y ∈ ψ '' (R₁ ∪ R₂) ∨ y ∈ frontier Y := by
    intro y hy
    obtain ⟨hyb, hψy⟩ := hφU y hy
    by_cases h1 : 0 < (φ y).2.1
    · exact Or.inr (Or.inl ⟨φ y, Or.inl ⟨hyb, h1⟩, hψy⟩)
    by_cases h2 : ε * (φ y).2.2 < 0
    · exact Or.inr (Or.inl ⟨φ y, Or.inr ⟨hyb, h2⟩, hψy⟩)
    push Not at h1 h2
    by_cases h3 : (φ y).2.1 < 0 ∧ 0 < ε * (φ y).2.2
    · exact Or.inl ⟨φ y, ⟨hyb, h3.1, h3.2⟩, hψy⟩
    · refine Or.inr (Or.inr ((hYU y hy).mpr ?_))
      rcases lt_or_eq_of_le h1 with h1' | h1'
      · have h4 : ε * (φ y).2.2 = 0 := le_antisymm (not_lt.mp fun h => h3 ⟨h1', h⟩) h2
        rcases mul_eq_zero.mp h4 with h | h
        · exact absurd h hε0
        · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h1', h2⟩
  obtain ⟨hy₀U, hφy₀⟩ := hψU z₀ hz₀R.1
  have hy₀P : ψ z₀ ∈ interior P := hPU _ hy₀U (by rw [hφy₀]; exact hz₀R.2)
  have hy₀R : ψ z₀ ∈ ψ '' (R₁ ∪ R₂) := ⟨z₀, Or.inl hz₀R, rfl⟩
  have hpY : p ∈ frontier Y := (hYU p hpU).mpr (Or.inl ⟨by simp [hφp], by simp [hφp]⟩)
  have hpYY : p ∈ Y := hYc.frontier_subset hpY
  constructor
  · intro hdis y hy hy1 hy2
    have hR : ψ '' (R₁ ∪ R₂) ⊆ Yᶜ := by
      rcases subset_interior_or_subset_compl_of_disjoint_frontier hYc hRc hRfr with h | h
      · exact (Set.disjoint_left.mp hdis hy₀P (interior_subset (h hy₀R))).elim
      · exact h
    have hQ : ψ '' Qb ⊆ interior Y := by
      rcases subset_interior_or_subset_compl_of_disjoint_frontier hYc hQc hQfr with h | h
      · exact h
      · exfalso
        have hpc : p ∈ closure (interior Y) := hYreg.symm ▸ hpYY
        obtain ⟨w, hwU, hwi⟩ := mem_closure_iff.mp hpc U hU hpU
        rcases hcover w hwU with hw | hw | hw
        · exact h hw (interior_subset hwi)
        · exact hR hw (interior_subset hwi)
        · exact hw.2 hwi
    obtain ⟨hyb, hψy⟩ := hφU y hy
    exact hQ ⟨φ y, ⟨hyb, hy1, hy2⟩, hψy⟩
  · intro hPY y hy hy1 hy2 hyY
    have hR : ψ '' (R₁ ∪ R₂) ⊆ interior Y := by
      rcases subset_interior_or_subset_compl_of_disjoint_frontier hYc hRc hRfr with h | h
      · exact h
      · exact (h hy₀R (hPY hy₀P)).elim
    obtain ⟨hyb, hψy⟩ := hφU y hy
    have hyQ : y ∈ ψ '' Qb := ⟨φ y, ⟨hyb, hy1, hy2⟩, hψy⟩
    have hQ : ψ '' Qb ⊆ interior Y := by
      rcases subset_interior_or_subset_compl_of_disjoint_frontier hYc hQc hQfr with h | h
      · exact h
      · exact (h hyQ hyY).elim
    have hUY : U ⊆ Y := by
      intro w hw
      rcases hcover w hw with h | h | h
      · exact interior_subset (hQ h)
      · exact interior_subset (hR h)
      · exact hYc.frontier_subset h
    exact hpY.2 (mem_interior.mpr ⟨U, hUY, hU, hpU⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
