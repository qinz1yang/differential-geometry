/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallUnionFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.CompressionDiskNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.CompressionPocket
public import DifferentialGeometry.Topology.PiecewiseLinear.CrossingTraceCircles
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsAnnularSplitBall
public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarBoundaryCollars
public import DifferentialGeometry.Topology.PiecewiseLinear.WedgeLift

public section
section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isPLHomeomorphOn_comp_of_norm_eq {U : Set E3} {φ : E3 → ℝ × ℝ × ℝ} {ρ : ℝ}
    (hφ : IsPLHomeomorphOn φ U (Metric.ball 0 ρ)) (L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ)
    (hL : ∀ z, ‖L z‖ = ‖z‖) : IsPLHomeomorphOn (fun y => L (φ y)) U (Metric.ball 0 ρ) := by
  have hball : (fun z => L z) '' Metric.ball (0 : ℝ × ℝ × ℝ) ρ = Metric.ball 0 ρ := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_ball_zero_iff, hL]
      exact mem_ball_zero_iff.mp hz
    · intro z hz
      refine ⟨L.symm z, ?_, L.apply_symm_apply z⟩
      rw [mem_ball_zero_iff, ← hL, L.apply_symm_apply]
      exact mem_ball_zero_iff.mp hz
  have h := hφ.trans (isPLHomeomorphOn_linearEquiv L Metric.isOpen_ball)
  rw [hball] at h
  exact h

theorem side_of_frontier_plane_snd_snd {X U : Set E3} {x : E3} {φ : E3 → ℝ × ℝ × ℝ} {ρ : ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hφ : IsPLHomeomorphOn φ U (Metric.ball 0 ρ))
    (hφx : φ x = 0) (hBU : ∀ y ∈ U, y ∈ frontier X ↔ (φ y).2.2 = 0) (hXc : IsClosed X)
    (hX : x ∈ closure (interior X)) :
    (∀ y ∈ U, y ∈ X ↔ 0 ≤ (φ y).2.2) ∨ ∀ y ∈ U, y ∈ X ↔ (φ y).2.2 ≤ 0 := by
  let S : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun z => (z.1, z.2.2, z.2.1)
      invFun := fun z => (z.1, z.2.2, z.2.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hS : ∀ z, S z = (z.1, z.2.2, z.2.1) := fun _ => rfl
  have hSn : ∀ z, ‖S z‖ = ‖z‖ := fun z => by
    rw [hS, Prod.norm_def, Prod.norm_def, Prod.norm_def z, Prod.norm_def z.2, max_comm ‖z.2.2‖]
  have hφ' := isPLHomeomorphOn_comp_of_norm_eq hφ S hSn
  rcases side_of_frontier_plane hU hxU hφ' (by rw [hφx]; rfl)
    (fun y hy => by rw [hBU y hy, hS]) hXc hX with h | h
  · exact Or.inl fun y hy => by rw [h y hy, hS]
  · exact Or.inr fun y hy => by rw [h y hy, hS]

theorem exists_quadrantChart {P V D : Set E3} {q : (Fin 3 → ℝ) → E3} (hP : IsPLBall 3 P)
    (hV : IsPLBall 3 V) (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDV : D ⊆ frontier V) (hDP : D ∩ P = q '' stdSimplexBoundary 2) {p : E3}
    (hp : p ∈ q '' stdSimplexBoundary 2) (hcross : HasPLCrossingAt (frontier V) (frontier P) p) :
    ∃ (U : Set E3) (φ : E3 → ℝ × ℝ × ℝ) (r : ℝ), IsOpen U ∧ p ∈ U ∧ 0 < r ∧
      IsPLHomeomorphOn φ U (Metric.ball 0 r) ∧ φ p = 0 ∧ ∀ y ∈ U,
        (y ∈ frontier V ↔ (φ y).2.2 = 0) ∧ (y ∈ frontier P ↔ (φ y).2.1 = 0) ∧
        (y ∈ P ↔ 0 ≤ (φ y).2.1) ∧ (y ∈ V ↔ (φ y).2.2 ≤ 0) ∧
        (y ∈ D ↔ (φ y).2.2 = 0 ∧ (φ y).2.1 ≤ 0) := by
  classical
  set J := q '' stdSimplexBoundary 2 with hJdef
  have hJD : J ⊆ D := (image_mono fun _ hx => by exact hx.1).trans hq.image_eq.subset
  have hΦ : IsPLSphere 2 (frontier V) := hV.isPLSphere_frontier
  have hPc : IsClosed P := hP.isPolyhedron.isClosed
  have hVc : IsClosed V := hV.isPolyhedron.isClosed
  have hPreg : closure (interior P) = P := hP.closure_interior_of_finrank (by simp)
  have hVreg : closure (interior V) = V := hV.closure_interior_of_finrank (by simp)
  have hpD : p ∈ D := hJD hp
  have hpP : p ∈ P := by
    have : p ∈ D ∩ P := by rw [hDP]; exact hp
    exact this.2
  have hpV : p ∈ V := hVc.frontier_subset (hDV hpD)
  obtain ⟨U, φ₀, ρ, hU, hpU, hρ, hφ₀, hφ₀p, hloc₀⟩ := hcross.exists_lineChart (hDV hpD)
    (hΦ.exists_isOpen_inter_homeomorph_of_two (hDV hpD)) hPc (by rw [hPreg]; exact hpP)
  obtain ⟨a, ha, hPa⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ y ∈ U, y ∈ P ↔ 0 ≤ a * (φ₀ y).2.1 := by
    rcases side_of_frontier_plane hU hpU hφ₀ hφ₀p (fun y hy => (hloc₀ y hy).2) hPc
      (by rw [hPreg]; exact hpP) with h | h
    · exact ⟨1, Or.inl rfl, fun y hy => by rw [h y hy, one_mul]⟩
    · refine ⟨-1, Or.inr rfl, fun y hy => ?_⟩
      rw [h y hy]
      constructor <;> intro h' <;> linarith
  obtain ⟨b, hb, hVb⟩ : ∃ b : ℝ, (b = 1 ∨ b = -1) ∧ ∀ y ∈ U, y ∈ V ↔ b * (φ₀ y).2.2 ≤ 0 := by
    rcases side_of_frontier_plane_snd_snd hU hpU hφ₀ hφ₀p (fun y hy => (hloc₀ y hy).1) hVc
      (by rw [hVreg]; exact hpV) with h | h
    · refine ⟨-1, Or.inr rfl, fun y hy => ?_⟩
      rw [h y hy]
      constructor <;> intro h' <;> linarith
    · exact ⟨1, Or.inl rfl, fun y hy => by rw [h y hy, one_mul]⟩
  let L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun z => (z.1, a * z.2.1, b * z.2.2)
      invFun := fun z => (z.1, a * z.2.1, b * z.2.2)
      map_add' := fun z w => by
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [Prod.snd_add, Prod.fst_add] <;> ring
      map_smul' := fun c z => by
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [Prod.smul_snd, Prod.smul_fst,
          smul_eq_mul, RingHom.id_apply] <;> ring
      left_inv := fun z => by
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · change a * (a * z.2.1) = z.2.1
          rcases ha with rfl | rfl <;> ring
        · change b * (b * z.2.2) = z.2.2
          rcases hb with rfl | rfl <;> ring
      right_inv := fun z => by
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · change a * (a * z.2.1) = z.2.1
          rcases ha with rfl | rfl <;> ring
        · change b * (b * z.2.2) = z.2.2
          rcases hb with rfl | rfl <;> ring }
  have hLz : ∀ z, L z = (z.1, a * z.2.1, b * z.2.2) := fun _ => rfl
  have habs : ∀ c : ℝ, (c = 1 ∨ c = -1) → ∀ t : ℝ, ‖c * t‖ = ‖t‖ := by
    intro c hc t
    rcases hc with rfl | rfl <;> simp
  have hLn : ∀ z, ‖L z‖ = ‖z‖ := fun z => by
    rw [hLz, Prod.norm_def, Prod.norm_def, Prod.norm_def z, Prod.norm_def z.2, habs a ha,
      habs b hb]
  set φ := fun y => L (φ₀ y) with hφdef
  have hφ : IsPLHomeomorphOn φ U (Metric.ball 0 ρ) := isPLHomeomorphOn_comp_of_norm_eq hφ₀ L hLn
  have hφ1 : ∀ y, (φ y).2.1 = a * (φ₀ y).2.1 := fun _ => rfl
  have hφ2 : ∀ y, (φ y).2.2 = b * (φ₀ y).2.2 := fun _ => rfl
  have hmul0 : ∀ c : ℝ, (c = 1 ∨ c = -1) → ∀ t : ℝ, c * t = 0 ↔ t = 0 := by
    intro c hc t
    rcases hc with rfl | rfl <;> constructor <;> intro h <;> linarith
  have hlocΦ : ∀ y ∈ U, y ∈ frontier V ↔ (φ y).2.2 = 0 := fun y hy => by
    rw [hφ2, hmul0 b hb, (hloc₀ y hy).1]
  have hlocS : ∀ y ∈ U, y ∈ frontier P ↔ (φ y).2.1 = 0 := fun y hy => by
    rw [hφ1, hmul0 a ha, (hloc₀ y hy).2]
  have hlocP : ∀ y ∈ U, y ∈ P ↔ 0 ≤ (φ y).2.1 := fun y hy => by rw [hφ1, hPa y hy]
  have hlocV : ∀ y ∈ U, y ∈ V ↔ (φ y).2.2 ≤ 0 := fun y hy => by rw [hφ2, hVb y hy]
  have hφp : φ p = 0 := by
    change L (φ₀ p) = 0
    rw [hφ₀p, map_zero]
  have hJfr : J ⊆ frontier P := by
    intro z hz
    have hzP : z ∈ P := by
      have : z ∈ D ∩ P := by rw [hDP]; exact hz
      exact this.2
    rw [hPc.frontier_eq]
    refine ⟨hzP, fun hzi => ?_⟩
    obtain ⟨w, hwP, hwD, hwJ⟩ := mem_closure_iff.mp
      (mem_closure_sdiff_image_stdSimplexBoundary hq hz) (interior P) isOpen_interior hzi
    exact hwJ (show w ∈ J by rw [← hDP]; exact ⟨hwD, interior_subset hwP⟩)
  have hDsub : ∀ y ∈ U, y ∈ D → (φ y).2.2 = 0 ∧ (φ y).2.1 ≤ 0 := by
    intro y hy hyD
    refine ⟨(hlocΦ y hy).mp (hDV hyD), ?_⟩
    by_contra hpos
    push Not at hpos
    have hyJ : y ∈ J := by
      rw [← hDP]
      exact ⟨hyD, (hlocP y hy).mpr hpos.le⟩
    have := (hlocS y hy).mp (hJfr hyJ)
    linarith
  have hDc : IsClosed D := (IsPLBall.isPolyhedron ⟨q, hq⟩).isClosed
  have hDint : ∀ x ∈ D \ J, ∀ᶠ y' in 𝓝 x, y' ∈ frontier V → y' ∈ D := by
    rintro x ⟨hxD, hxJ⟩
    have hDE : D ∩ closure (frontier V \ D) = J :=
      hΦ.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hDV
    have hxE : x ∉ closure (frontier V \ D) := fun h => hxJ (hDE ▸ ⟨hxD, h⟩)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxE] with y' hy' hy'V
    by_contra hy'D
    exact hy' (subset_closure ⟨hy'V, hy'D⟩)
  set ψ := Function.invFunOn φ U with hψdef
  have hφψ : ∀ z ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ρ, φ (ψ z) = z := fun z hz =>
    hφ.bijOn.invOn_invFunOn.2 hz
  have hψφ : ∀ y ∈ U, ψ (φ y) = y := fun y hy => hφ.bijOn.invOn_invFunOn.1 hy
  have hψU : ∀ z ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ρ, ψ z ∈ U := fun z hz =>
    hφ.bijOn.surjOn.mapsTo_invFunOn hz
  have hψc : ContinuousOn ψ (Metric.ball 0 ρ) := hφ.isPiecewiseAffineOn_invFunOn.continuousOn
  set H₀ : Set (ℝ × ℝ × ℝ) := Metric.ball 0 ρ ∩ {z | z.2.2 = 0 ∧ z.2.1 < 0} with hH₀def
  have hH₀conn : IsPreconnected H₀ := by
    refine (Convex.inter (convex_ball 0 ρ) ?_).isPreconnected
    intro a ha b hb s t hs ht hst
    change (s • a + t • b).2.2 = 0 ∧ (s • a + t • b).2.1 < 0
    refine ⟨?_, ?_⟩
    · simp [ha.1, hb.1]
    · have h1 : (s • a + t • b).2.1 = s * a.2.1 + t * b.2.1 := by simp
      rw [h1]
      rcases eq_or_lt_of_le hs with hs0 | hs0
      · rw [← hs0] at hst ⊢
        have ht1 : t = 1 := by linarith
        rw [ht1]
        linarith [hb.2]
      · have h2 : s * a.2.1 < 0 := mul_neg_of_pos_of_neg hs0 ha.2
        have h3 : t * b.2.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hb.2.le
        linarith
  set G : Set E3 := {y | ∀ᶠ y' in 𝓝 y, y' ∈ frontier V → y' ∈ D} with hGdef
  have hGo : IsOpen G := isOpen_setOfPred_eventually_nhds
  have huo : IsOpen (φ '' (U ∩ G)) :=
    hφ.isOpen_image_of_isOpen Metric.isOpen_ball (hU.inter hGo) inter_subset_left
  have hvo : IsOpen (φ '' (U \ D)) :=
    hφ.isOpen_image_of_isOpen Metric.isOpen_ball (hU.sdiff hDc) sdiff_subset
  have hcover : H₀ ⊆ φ '' (U ∩ G) ∪ φ '' (U \ D) := by
    intro z hz
    have hyU := hψU z hz.1
    by_cases hyD : ψ z ∈ D
    · refine Or.inl ⟨ψ z, ⟨hyU, ?_⟩, hφψ z hz.1⟩
      have hyJ : ψ z ∉ J := by
        intro hyJ
        have := (hlocS (ψ z) hyU).mp (hJfr hyJ)
        rw [hφψ z hz.1] at this
        exact absurd this (ne_of_lt hz.2.2)
      exact hDint (ψ z) ⟨hyD, hyJ⟩
    · exact Or.inr ⟨ψ z, ⟨hyU, hyD⟩, hφψ z hz.1⟩
  have hdisj : H₀ ∩ (φ '' (U ∩ G) ∩ φ '' (U \ D)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro z ⟨hz, ⟨y, ⟨hyU, hyG⟩, rfl⟩, ⟨y', ⟨hy'U, hy'D⟩, hyy'⟩⟩
    have hyy : y' = y := hφ.bijOn.injOn hy'U hyU hyy'
    rw [hyy] at hy'D
    have hyV : y ∈ frontier V := (hlocΦ y hyU).mpr hz.2.1
    exact hy'D (hyG.self_of_nhds hyV)
  have hne : (H₀ ∩ φ '' (U ∩ G)).Nonempty := by
    obtain ⟨y, hyU, hyD, hyJ⟩ := mem_closure_iff.mp
      (mem_closure_sdiff_image_stdSimplexBoundary hq hp) U hU hpU
    obtain ⟨h1, h2⟩ := hDsub y hyU hyD
    have h3 : (φ y).2.1 ≠ 0 := fun h => hyJ (show y ∈ J by
      rw [← hDP]
      exact ⟨hyD, (hlocP y hyU).mpr h.ge⟩)
    exact ⟨φ y, ⟨hφ.bijOn.mapsTo hyU, h1, lt_of_le_of_ne h2 h3⟩, y,
      ⟨hyU, hDint y ⟨hyD, hyJ⟩⟩, rfl⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hH₀conn _ _ huo hvo hcover hdisj with
    hsub | hsub
  · have hH₀D : ∀ z ∈ H₀, ψ z ∈ D := by
      intro z hz
      obtain ⟨y, ⟨hyU, hyG⟩, hyz⟩ := hsub hz
      have hyV : y ∈ frontier V := (hlocΦ y hyU).mpr (by rw [hyz]; exact hz.2.1)
      rw [← hyz, hψφ y hyU]
      exact hyG.self_of_nhds hyV
    refine ⟨U, φ, ρ, hU, hpU, hρ, hφ, hφp, fun y hy => ⟨hlocΦ y hy, hlocS y hy, hlocP y hy,
      hlocV y hy, ⟨hDsub y hy, fun ⟨hz0, hz1⟩ => ?_⟩⟩⟩
    have hzball : φ y ∈ Metric.ball (0 : ℝ × ℝ × ℝ) ρ := hφ.bijOn.mapsTo hy
    rcases eq_or_lt_of_le hz1 with h0 | hneg
    · have hcl : φ y ∈ closure H₀ := by
        have hcont : Continuous (fun t : ℝ => φ y + t • ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) := by
          fun_prop
        have htend : Filter.Tendsto (fun t : ℝ => φ y + t • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))
            (𝓝[>] 0) (𝓝 (φ y)) := by
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto htend ?_
        filter_upwards [htend.eventually_mem (Metric.isOpen_ball.mem_nhds hzball),
          self_mem_nhdsWithin] with t htb ht
        refine ⟨htb, ?_, ?_⟩
        · simp [hz0]
        · have ht' : (0 : ℝ) < t := ht
          simp [h0, ht']
      have hmem := (hψc.continuousAt (Metric.isOpen_ball.mem_nhds hzball)).continuousWithinAt
        |>.mem_closure_image hcl
      have hsubD : ψ '' H₀ ⊆ D := by
        rintro _ ⟨z, hz, rfl⟩
        exact hH₀D z hz
      have := closure_minimal hsubD hDc hmem
      rwa [hψφ y hy] at this
    · have := hH₀D (φ y) ⟨hzball, hz0, hneg⟩
      rwa [hψφ y hy] at this
  · obtain ⟨z, hz, hzu⟩ := hne
    obtain ⟨y, ⟨hyU, hyD⟩, hyz⟩ := hsub hz
    obtain ⟨y', ⟨hy'U, hy'G⟩, hy'z⟩ := hzu
    have hyy : y' = y := hφ.bijOn.injOn hy'U hyU (hy'z.trans hyz.symm)
    have hyV : y' ∈ frontier V := (hlocΦ y' hy'U).mpr (by rw [hy'z]; exact hz.2.1)
    exact absurd (hyy ▸ hy'G.self_of_nhds hyV) hyD

theorem IsPLHomeomorphOn.restrict_ball {U : Set E3} {φ : E3 → ℝ × ℝ × ℝ} {r r' : ℝ}
    (hφ : IsPLHomeomorphOn φ U (Metric.ball 0 r)) (hU : IsOpen U) (hr' : r' ≤ r) :
    IsOpen (U ∩ φ ⁻¹' Metric.ball 0 r') ∧
      IsPLHomeomorphOn φ (U ∩ φ ⁻¹' Metric.ball 0 r') (Metric.ball 0 r') := by
  have hP₀ : IsOpen (U ∩ φ ⁻¹' Metric.ball 0 r') :=
    hφ.isPiecewiseAffineOn.continuousOn.isOpen_inter_preimage hU Metric.isOpen_ball
  have hsub : U ∩ φ ⁻¹' Metric.ball 0 r' ⊆ U := inter_subset_left
  have hballs : Metric.ball (0 : ℝ × ℝ × ℝ) r ∩ Metric.ball 0 r' = Metric.ball 0 r' :=
    inter_eq_right.mpr (Metric.ball_subset_ball hr')
  have himg : φ '' (U ∩ φ ⁻¹' Metric.ball 0 r') = Metric.ball (0 : ℝ × ℝ × ℝ) r' := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro z hz
      have hzr : z ∈ Metric.ball (0 : ℝ × ℝ × ℝ) r := Metric.ball_subset_ball hr' hz
      obtain ⟨x, hx, rfl⟩ := hφ.bijOn.surjOn hzr
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
  have hinj : InjOn φ (U ∩ φ ⁻¹' Metric.ball 0 r') := hφ.bijOn.injOn.mono hsub
  have hb : BijOn φ (U ∩ φ ⁻¹' Metric.ball 0 r') (φ '' (U ∩ φ ⁻¹' Metric.ball 0 r')) :=
    hinj.bijOn_image
  rw [himg] at hb
  refine ⟨hP₀, hb, fun x hx => ?_, ?_⟩
  · have hw := (hφ.isPiecewiseAffineOn x (hsub hx)).inter_of_mem_nhds (hP₀.mem_nhds hx)
    rwa [inter_eq_right.mpr hsub] at hw
  · have hpa : IsPiecewiseAffineOn (Function.invFunOn φ U) (Metric.ball 0 r') := by
      intro y hy
      have h := (hφ.isPiecewiseAffineOn_invFunOn y
        (Metric.ball_subset_ball hr' hy)).inter_of_mem_nhds (Metric.isOpen_ball.mem_nhds hy)
      rwa [hballs] at h
    refine hpa.congr fun y hy => ?_
    rw [← himg] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hinj.leftInvOn_invFunOn hx, hφ.bijOn.injOn.leftInvOn_invFunOn (hsub hx)]

theorem exists_sideCollar {P V D E E' F G : Set E3} {q : (Fin 3 → ℝ) → E3}
    (hP : IsPLBall 3 P) (hV : IsPLBall 3 V) (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDV : D ⊆ frontier V) (hDP : D ∩ P = q '' stdSimplexBoundary 2)
    (hcross : ∀ p ∈ q '' stdSimplexBoundary 2, HasPLCrossingAt (frontier V) (frontier P) p)
    {qE : (Fin 3 → ℝ) → E3} (hqE : IsPLHomeomorphOn qE (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) E)
    (hqEJ : qE '' stdSimplexBoundary 2 = q '' stdSimplexBoundary 2)
    (hEE' : E ∪ E' = frontier P) (hEE'J : E ∩ E' = q '' stdSimplexBoundary 2)
    (hE'c : IsClosed E') (hF : IsClosed F) (hFD : Disjoint F D) (hG : IsOpen G)
    (hDG : q '' stdSimplexBoundary 2 ⊆ G) :
    ∃ (ρ : E3 × ℝ → E3) (A B : Set E3) (ε : ℝ),
      IsPLHomeomorphOn ρ ((q '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) A ∧
      (∀ x ∈ q '' stdSimplexBoundary 2, ρ (x, 0) = x) ∧ A ⊆ E ∧ A ⊆ G ∧ IsPLBall 2 B ∧
      E = B ∪ A ∧ A ∩ B = ρ '' ((q '' stdSimplexBoundary 2) ×ˢ {(1 : ℝ)}) ∧
      A ∩ D = q '' stdSimplexBoundary 2 ∧ A ∩ (frontier V ∪ F) ⊆ q '' stdSimplexBoundary 2 ∧
      (ε = 1 ∨ ε = -1) ∧ (∀ y ∈ A, y ∉ q '' stdSimplexBoundary 2 → (y ∈ V ↔ ε = -1)) ∧
      (∀ p ∈ q '' stdSimplexBoundary 2, ∃ (U : Set E3) (φ : E3 → ℝ × ℝ × ℝ) (r : ℝ),
        IsOpen U ∧ p ∈ U ∧ 0 < r ∧ IsPLHomeomorphOn φ U (Metric.ball 0 r) ∧ φ p = 0 ∧
        ∀ y ∈ U, (y ∈ D ∪ A ↔
          ((φ y).2.2 = 0 ∧ (φ y).2.1 ≤ 0) ∨ ((φ y).2.1 = 0 ∧ 0 ≤ ε * (φ y).2.2)) ∧
          (y ∈ frontier P ∪ frontier V ∪ F ↔ (φ y).2.1 = 0 ∨ (φ y).2.2 = 0) ∧
          (y ∈ P ↔ 0 ≤ (φ y).2.1) ∧ (y ∈ V ↔ (φ y).2.2 ≤ 0)) ∧
      ∀ z ∈ (D ∪ ρ '' ((q '' stdSimplexBoundary 2) ×ˢ Icc 0 (1 / 2))) \
        q '' stdSimplexBoundary 2, ∃ O : Set E3, IsOpen O ∧ z ∈ O ∧
          O ∩ (frontier P ∪ frontier V ∪ F) ⊆ D ∪ A := by
  classical
  set J := q '' stdSimplexBoundary 2 with hJdef
  have hJD : J ⊆ D := (image_mono fun _ hx => by exact hx.1).trans hq.image_eq.subset
  have hJF : ∀ x ∈ J, x ∉ F := fun x hx hxF => Set.disjoint_left.mp hFD hxF (hJD hx)
  have hJsph : IsPLSphere 1 J := hq.isPLSphere_image_stdSimplexBoundary (n := 1)
  have hPc : IsClosed P := hP.isPolyhedron.isClosed
  have hEc : IsClosed E := (IsPLBall.isPolyhedron ⟨qE, hqE⟩).isClosed
  have hES : E ⊆ frontier P := hEE' ▸ subset_union_left
  have hSP : frontier P ⊆ P := hPc.frontier_subset
  have hloc : ∀ p ∈ J, ∃ (U : Set E3) (φ : E3 → ℝ × ℝ × ℝ) (r : ℝ), IsOpen U ∧ p ∈ U ∧
      0 < r ∧ IsPLHomeomorphOn φ U (Metric.ball 0 r) ∧ φ p = 0 ∧ U ⊆ Fᶜ ∧ U ⊆ G ∧ ∀ y ∈ U,
        (y ∈ frontier V ↔ (φ y).2.2 = 0) ∧ (y ∈ frontier P ↔ (φ y).2.1 = 0) ∧
        (y ∈ P ↔ 0 ≤ (φ y).2.1) ∧ (y ∈ V ↔ (φ y).2.2 ≤ 0) ∧
        (y ∈ D ↔ (φ y).2.2 = 0 ∧ (φ y).2.1 ≤ 0) := by
    intro p hp
    obtain ⟨U₀, φ, r₀, hU₀, hpU₀, hr₀, hφ₀, hφp, hq₀⟩ :=
      exists_quadrantChart hP hV hq hDV hDP hp (hcross p hp)
    have hopen : IsOpen (φ '' (U₀ ∩ (Fᶜ ∩ G))) :=
      hφ₀.isOpen_image_of_isOpen Metric.isOpen_ball (hU₀.inter (hF.isOpen_compl.inter hG))
        inter_subset_left
    have h0 : (0 : ℝ × ℝ × ℝ) ∈ φ '' (U₀ ∩ (Fᶜ ∩ G)) :=
      ⟨p, ⟨hpU₀, hJF p hp, hDG hp⟩, hφp⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have hr' : 0 < min r r₀ := lt_min hr hr₀
    obtain ⟨hUo, hφ'⟩ := hφ₀.restrict_ball hU₀ (min_le_right r r₀)
    have hsmall : ∀ y ∈ U₀ ∩ φ ⁻¹' Metric.ball 0 (min r r₀), y ∈ Fᶜ ∩ G := by
      intro y hy
      obtain ⟨y', ⟨hy'U, hy'FG⟩, hy'y⟩ :=
        hball (Metric.ball_subset_ball (min_le_left r r₀) hy.2)
      rw [hφ₀.bijOn.injOn hy'U hy.1 hy'y] at hy'FG
      exact hy'FG
    refine ⟨U₀ ∩ φ ⁻¹' Metric.ball 0 (min r r₀), φ, min r r₀, hUo,
      ⟨hpU₀, by rw [mem_preimage, hφp]; exact Metric.mem_ball_self hr'⟩, hr', hφ', hφp,
      fun y hy => (hsmall y hy).1, fun y hy => (hsmall y hy).2, fun y hy => hq₀ y hy.1⟩
  choose! Up φp rp hUp hpUp hrp hφpl hφpp hUpF hUpG hqp using hloc
  set Ocol := ⋃ p ∈ J, Up p with hOcoldef
  have hOcol : IsOpen Ocol := isOpen_biUnion fun p hp => hUp p hp
  have hJOcol : J ⊆ Ocol := fun p hp => mem_iUnion₂.mpr ⟨p, hp, hpUp p hp⟩
  have hOcolG : Ocol ⊆ G := iUnion₂_subset fun p hp => hUpG p hp
  have hOcolF : Ocol ⊆ Fᶜ := iUnion₂_subset fun p hp => hUpF p hp
  have hSPhi : ∀ y ∈ Ocol, y ∈ frontier P → y ∈ frontier V → y ∈ J := by
    intro y hy hyP hyV
    obtain ⟨p, hp, hyU⟩ := mem_iUnion₂.mp hy
    obtain ⟨h1, h2, h3, -, h5⟩ := hqp p hp y hyU
    have hw := h1.mp hyV
    have hv := h2.mp hyP
    have hyD : y ∈ D := h5.mpr ⟨hw, hv.le⟩
    rw [← hDP]
    exact ⟨hyD, h3.mpr hv.ge⟩
  have hUcol : E ∩ Ocol ∈ 𝓝ˢ[E] (qE '' stdSimplexBoundary 2) := by
    rw [hqEJ]
    exact mem_nhdsSetWithin.mpr ⟨Ocol, hOcol, hJOcol, fun y hy => ⟨hy.2, hy.1⟩⟩
  obtain ⟨A, B, ρ₀, -, hB, hAU, hEBA, hρ₀, hρ₀1, hAB, hAnhds, -⟩ :=
    hqE.exists_disk_boundary_collar hUcol
  rw [hqEJ] at hρ₀ hρ₀1 hAB hAnhds
  have hJpoly : IsPolyhedron (J ×ˢ Icc (0 : ℝ) 1) := hJsph.isPolyhedron.prod
    isHPolytope_Icc.isPolyhedron
  let aff : (E3 × ℝ) →ᵃ[ℝ] (E3 × ℝ) :=
    { toFun := fun w => (w.1, 1 - w.2)
      linear := (LinearMap.fst ℝ E3 ℝ).prod (-(LinearMap.snd ℝ E3 ℝ))
      map_vadd' := fun w v => by
        refine Prod.ext ?_ ?_
        · change v.1 + w.1 = v.1 + w.1
          rfl
        · change 1 - (v.2 + w.2) = -v.2 + (1 - w.2)
          ring }
  have hflip : IsPLHomeomorphOn (fun w : E3 × ℝ => (w.1, 1 - w.2)) (J ×ˢ Icc (0 : ℝ) 1)
      (J ×ˢ Icc (0 : ℝ) 1) := by
    refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hJpoly
      (((isPiecewiseAffineOn_of_affine aff isOpen_univ).mono_of_isPolyhedron hJpoly
        (subset_univ _)).congr fun _ _ => rfl) ?_
    refine ⟨fun w hw => ⟨hw.1, by linarith [hw.2.2], by linarith [hw.2.1]⟩,
      fun w _ w' _ h => ?_, fun w hw => ⟨(w.1, 1 - w.2),
        ⟨hw.1, by linarith [hw.2.2], by linarith [hw.2.1]⟩, by simp⟩⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    exact Prod.ext h1 (by linarith)
  set ρ : E3 × ℝ → E3 := fun w => ρ₀ (w.1, 1 - w.2) with hρdef
  have hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (0 : ℝ) 1) A := hflip.trans hρ₀
  have hρ0 : ∀ x ∈ J, ρ (x, 0) = x := fun x hx => by
    change ρ₀ (x, 1 - 0) = x
    rw [sub_zero]
    exact hρ₀1 x hx
  have hAB' : A ∩ B = ρ '' (J ×ˢ {(1 : ℝ)}) := by
    rw [hAB]
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      refine ⟨(x, 1), ⟨hx, rfl⟩, ?_⟩
      change ρ₀ (x, 1 - 1) = ρ₀ (x, t)
      rw [ht0, sub_self]
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht1 : t = 1 := ht
      refine ⟨(x, 0), ⟨hx, rfl⟩, ?_⟩
      change ρ₀ (x, 0) = ρ₀ (x, 1 - t)
      rw [ht1, sub_self]
  have hAE : A ⊆ E := fun y hy => (hAU hy).1
  have hAOcol : A ⊆ Ocol := fun y hy => (hAU hy).2
  have hJA : J ⊆ A := fun x hx => by
    rw [← hρ0 x hx]
    exact hρ.bijOn.mapsTo ⟨hx, le_rfl, zero_le_one⟩
  have hAD : A ∩ D = J := by
    apply Subset.antisymm
    · rintro y ⟨hyA, hyD⟩
      rw [← hDP]
      exact ⟨hyD, hSP (hES (hAE hyA))⟩
    · exact fun x hx => ⟨hJA hx, hJD hx⟩
  have hAVF : A ∩ (frontier V ∪ F) ⊆ J := by
    rintro y ⟨hyA, hyV | hyF⟩
    · exact hSPhi y (hAOcol hyA) (hES (hAE hyA)) hyV
    · exact absurd hyF (hOcolF (hAOcol hyA))
  have hAne : ∀ y ∈ A, y ∉ J → ∃ x ∈ J, ∃ t ∈ Ioc (0 : ℝ) 1, y = ρ (x, t) := by
    intro y hy hyJ
    rw [← hρ.image_eq] at hy
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hy
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · have ht0 : t = 0 := h0.symm
      exact absurd (show ρ (x, t) ∈ J by rw [ht0, hρ0 x hx]; exact hx) hyJ
    · exact ⟨x, hx, t, ⟨h0, ht.2⟩, rfl⟩
  set Aop := ρ '' (J ×ˢ Ioc (0 : ℝ) 1) with hAopdef
  have hAopsub : Aop ⊆ A := image_mono (prod_mono Subset.rfl Ioc_subset_Icc_self) |>.trans
    hρ.image_eq.subset
  have hAopJ : ∀ y ∈ Aop, y ∉ J := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ hJ
    obtain ⟨x', hx', hx'e⟩ : ∃ x' ∈ J, ρ (x', 0) = ρ (x, t) := ⟨ρ (x, t), hJ, hρ0 _ hJ⟩
    have h := hρ.bijOn.injOn ⟨hx', le_rfl, zero_le_one⟩ ⟨hx, ht.1.le, ht.2⟩ hx'e
    have := congrArg Prod.snd h
    simp only at this
    linarith [ht.1]
  have hAopc : IsPreconnected Aop :=
    (hJsph.isConnected.isPreconnected.prod isPreconnected_Ioc).image _
      (hρ.isPiecewiseAffineOn.continuousOn.mono (prod_mono Subset.rfl Ioc_subset_Icc_self))
  have hAopfr : Disjoint Aop (frontier V) := Set.disjoint_left.mpr fun y hy hyV =>
    hAopJ y hy (hAVF ⟨hAopsub hy, Or.inl hyV⟩)
  obtain ⟨ε, hε, hεV⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ y ∈ A, y ∉ J → (y ∈ V ↔ ε = -1) := by
    by_cases hex : ∃ y ∈ Aop, y ∈ V
    · obtain ⟨y₀, hy₀, hy₀V⟩ := hex
      have hsub := IsPreconnected.subset_of_disjoint_frontier hAopc ⟨y₀, hy₀, hy₀V⟩ hAopfr
      refine ⟨-1, Or.inr rfl, fun y hy hyJ => ⟨fun _ => rfl, fun _ => ?_⟩⟩
      obtain ⟨x, hx, t, ht, rfl⟩ := hAne y hy hyJ
      exact hsub ⟨(x, t), ⟨hx, ht⟩, rfl⟩
    · push Not at hex
      refine ⟨1, Or.inl rfl, fun y hy hyJ => ⟨fun hyV => ?_, fun h => by norm_num at h⟩⟩
      obtain ⟨x, hx, t, ht, rfl⟩ := hAne y hy hyJ
      exact absurd hyV (hex _ ⟨(x, t), ⟨hx, ht⟩, rfl⟩)
  obtain ⟨OA, hOA, hJOA, hOAE⟩ := mem_nhdsSetWithin.mp hAnhds
  have hJV : J ⊆ frontier V := hJD.trans hDV
  have hBc : IsClosed B := hB.isPolyhedron.isClosed
  refine ⟨ρ, A, B, ε, hρ, hρ0, hAE, hAOcol.trans hOcolG, hB, hEBA, hAB', hAD, hAVF, hε, hεV,
    fun p hp => ?_, fun z hz => ?_⟩
  · have hU := hUp p hp
    have hpU := hpUp p hp
    have hφ := hφpl p hp
    have hφ0 := hφpp p hp
    have hopen : IsOpen (φp p '' (Up p ∩ OA)) :=
      hφ.isOpen_image_of_isOpen Metric.isOpen_ball (hU.inter hOA) inter_subset_left
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hopen 0 ⟨p, ⟨hpU, hJOA hp⟩, hφ0⟩
    have hr' : 0 < min r₁ (rp p) := lt_min hr₁ (hrp p hp)
    obtain ⟨hU'o, hφ'⟩ := hφ.restrict_ball hU (min_le_right r₁ (rp p))
    set U' := Up p ∩ φp p ⁻¹' Metric.ball 0 (min r₁ (rp p)) with hU'def
    have hsmall : ∀ y ∈ U', y ∈ OA := by
      intro y hy
      obtain ⟨y', ⟨hy'U, hy'A⟩, hy'y⟩ :=
        hball₁ (Metric.ball_subset_ball (min_le_left r₁ (rp p)) hy.2)
      rw [hφ.bijOn.injOn hy'U hy.1 hy'y] at hy'A
      exact hy'A
    have hpU' : p ∈ U' := ⟨hpU, by rw [mem_preimage, hφ0]; exact Metric.mem_ball_self hr'⟩
    have hAside : ∀ y ∈ Up p, y ∈ A → y ∉ J → (φp p y).2.1 = 0 ∧ 0 < ε * (φp p y).2.2 := by
      intro y hyU hyA hyJ
      obtain ⟨h1, h2, -, h4, -⟩ := hqp p hp y hyU
      have hv : (φp p y).2.1 = 0 := h2.mp (hES (hAE hyA))
      have hVε := hεV y hyA hyJ
      have hw0 : (φp p y).2.2 ≠ 0 := fun hw => hyJ (hAVF ⟨hyA, Or.inl (h1.mpr hw)⟩)
      refine ⟨hv, ?_⟩
      rcases hε with hε1 | hε1
      · have hnV : y ∉ V := fun hyV => by
          have h := hVε.mp hyV
          rw [hε1] at h
          norm_num at h
        have hw : 0 < (φp p y).2.2 := lt_of_not_ge fun h => hnV (h4.mpr h)
        rw [hε1]
        linarith
      · have hyV : y ∈ V := hVε.mpr hε1
        have hw : (φp p y).2.2 < 0 := lt_of_le_of_ne (h4.mp hyV) hw0
        rw [hε1]
        linarith
    set ψ := Function.invFunOn (φp p) (Up p) with hψdef
    have hψc : ContinuousOn ψ (Metric.ball 0 (rp p)) := hφ.isPiecewiseAffineOn_invFunOn.continuousOn
    have hφψ : ∀ z ∈ Metric.ball (0 : ℝ × ℝ × ℝ) (rp p), φp p (ψ z) = z := fun z hz =>
      hφ.bijOn.invOn_invFunOn.2 hz
    have hψφ : ∀ y ∈ Up p, ψ (φp p y) = y := fun y hy => hφ.bijOn.invOn_invFunOn.1 hy
    have hψU : ∀ z ∈ Metric.ball (0 : ℝ × ℝ × ℝ) (rp p), ψ z ∈ Up p := fun z hz =>
      hφ.bijOn.surjOn.mapsTo_invFunOn hz
    have hrr : Metric.ball (0 : ℝ × ℝ × ℝ) (min r₁ (rp p)) ⊆ Metric.ball 0 (rp p) :=
      Metric.ball_subset_ball (min_le_right _ _)
    set H : Set (ℝ × ℝ × ℝ) := Metric.ball 0 (min r₁ (rp p)) ∩
      {z | z.2.1 = 0 ∧ 0 < ε * z.2.2} with hHdef
    have hHc : IsPreconnected H := by
      refine (Convex.inter (convex_ball 0 _) ?_).isPreconnected
      intro a ha b hb s t hs ht hst
      refine ⟨?_, ?_⟩
      · change s * a.2.1 + t * b.2.1 = 0
        rw [ha.1, hb.1]
        ring
      · change 0 < ε * (s * a.2.2 + t * b.2.2)
        have heq : ε * (s * a.2.2 + t * b.2.2) = s * (ε * a.2.2) + t * (ε * b.2.2) := by ring
        rw [heq]
        rcases eq_or_lt_of_le hs with hs0 | hs0
        · rw [← hs0] at hst ⊢
          have ht1 : t = 1 := by linarith
          rw [ht1]
          linarith [hb.2]
        · have h1 : 0 < s * (ε * a.2.2) := mul_pos hs0 ha.2
          have h2 : 0 ≤ t * (ε * b.2.2) := mul_nonneg ht hb.2.le
          linarith
    have hψH : ∀ z ∈ H, ψ z ∈ frontier P ∧ ψ z ∉ J := by
      intro z hz
      have hzr := hrr hz.1
      obtain ⟨h1, h2, -, -, -⟩ := hqp p hp (ψ z) (hψU z hzr)
      refine ⟨h2.mpr (by rw [hφψ z hzr]; exact hz.2.1), fun hJ => ?_⟩
      have hw := h1.mp (hJV hJ)
      rw [hφψ z hzr] at hw
      have := hz.2.2
      rw [hw, mul_zero] at this
      exact lt_irrefl 0 this
    have hsplitH : ψ '' H ⊆ E'ᶜ ∨ ψ '' H ⊆ Eᶜ := by
      refine isPreconnected_iff_subset_of_disjoint.mp
        (hHc.image ψ (hψc.mono fun z hz => hrr hz.1)) E'ᶜ Eᶜ hE'c.isOpen_compl
        hEc.isOpen_compl ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        by_cases h1 : ψ z ∈ E
        · exact Or.inl fun h2 => (hψH z hz).2 (by rw [← hEE'J]; exact ⟨h1, h2⟩)
        · exact Or.inr h1
      · refine eq_empty_iff_forall_notMem.mpr ?_
        rintro _ ⟨⟨z, hz, rfl⟩, h1, h2⟩
        have hS := (hψH z hz).1
        rw [← hEE'] at hS
        rcases hS with h | h
        · exact h2 h
        · exact h1 h
    have hHE : ψ '' H ⊆ E'ᶜ := by
      rcases hsplitH with h | h
      · exact h
      · exfalso
        have hcw : ContinuousWithinAt (fun t : ℝ => ρ (p, t)) (Icc (0 : ℝ) 1) 0 := by
          have hf : ContinuousWithinAt (fun t : ℝ => (p, t)) (Icc (0 : ℝ) 1) 0 :=
            (by fun_prop : Continuous fun t : ℝ => (p, t)).continuousWithinAt
          have hmaps : MapsTo (fun t : ℝ => (p, t)) (Icc (0 : ℝ) 1) (J ×ˢ Icc (0 : ℝ) 1) :=
            fun t ht => ⟨hp, ht⟩
          have h1 : ContinuousWithinAt ρ (J ×ˢ Icc (0 : ℝ) 1) ((fun t : ℝ => (p, t)) 0) :=
            hρ.isPiecewiseAffineOn.continuousOn _ ⟨hp, le_rfl, zero_le_one⟩
          exact ContinuousWithinAt.comp (f := fun t : ℝ => (p, t)) (x := 0) h1 hf hmaps
        obtain ⟨e, he, hOe⟩ := Metric.mem_nhds_iff.mp (hU'o.mem_nhds hpU')
        obtain ⟨δ, hδ, hδe⟩ := Metric.continuousWithinAt_iff.mp hcw e he
        set t₀ := min (δ / 2) 1 with ht₀def
        have ht₀pos : 0 < t₀ := lt_min (half_pos hδ) one_pos
        have ht₀1 : t₀ ≤ 1 := min_le_right _ _
        have ht₀δ : t₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
        have hmem := hδe (x := t₀) ⟨ht₀pos.le, ht₀1⟩ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht₀pos]
          exact ht₀δ)
        have hρp : ρ (p, 0) = p := hρ0 p hp
        rw [hρp] at hmem
        have hy₀U : ρ (p, t₀) ∈ U' := hOe hmem
        have hy₀A : ρ (p, t₀) ∈ A := hρ.bijOn.mapsTo ⟨hp, ht₀pos.le, ht₀1⟩
        have hy₀J : ρ (p, t₀) ∉ J := hAopJ _ ⟨(p, t₀), ⟨hp, ht₀pos, ht₀1⟩, rfl⟩
        obtain ⟨hv, hw⟩ := hAside _ hy₀U.1 hy₀A hy₀J
        have hz₀ : φp p (ρ (p, t₀)) ∈ H := ⟨hy₀U.2, hv, hw⟩
        have := h ⟨_, hz₀, hψφ _ hy₀U.1⟩
        exact this (hAE hy₀A)
    refine ⟨U', φp p, min r₁ (rp p), hU'o, hpU', hr', hφ', hφ0, fun y hy => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hqp p hp y hy.1
    refine ⟨⟨fun hyDA => ?_, fun hbent => ?_⟩, ⟨fun hT => ?_, fun hT => ?_⟩, h3, h4⟩
    · rcases hyDA with hyD | hyA
      · exact Or.inl (h5.mp hyD)
      · by_cases hyJ : y ∈ J
        · have hw : (φp p y).2.2 = 0 := h1.mp (hJV hyJ)
          exact Or.inr ⟨h2.mp (hES (hAE hyA)), by rw [hw, mul_zero]⟩
        · obtain ⟨hv, hw⟩ := hAside y hy.1 hyA hyJ
          exact Or.inr ⟨hv, hw.le⟩
    · rcases hbent with hb | ⟨hv, hw⟩
      · exact Or.inl (h5.mpr hb)
      · rcases eq_or_lt_of_le hw with hw0 | hw0
        · have hw' : (φp p y).2.2 = 0 := by
            rcases hε with h | h <;> rw [h] at hw0 <;> linarith
          exact Or.inl (h5.mpr ⟨hw', hv.le⟩)
        · have hyH : φp p y ∈ H := ⟨hy.2, hv, hw0⟩
          have hyE' : y ∉ E' := by
            have := hHE ⟨_, hyH, hψφ y hy.1⟩
            exact this
          have hyS : y ∈ frontier P := h2.mpr hv
          rw [← hEE'] at hyS
          have hyE : y ∈ E := hyS.resolve_right hyE'
          exact Or.inr (hOAE ⟨hsmall y hy, hyE⟩)
    · rcases hT with (hyP | hyV) | hyF
      · exact Or.inl (h2.mp hyP)
      · exact Or.inr (h1.mp hyV)
      · exact absurd hyF (hUpF p hp hy.1)
    · rcases hT with hv | hw
      · exact Or.inl (Or.inl (h2.mpr hv))
      · exact Or.inl (Or.inr (h1.mpr hw))
  · obtain ⟨hzDA, hzJ⟩ := hz
    rcases hzDA with hzD | ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    · have hDE : D ∩ closure (frontier V \ D) = J :=
        hV.isPLSphere_frontier.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hDV
      refine ⟨(closure (frontier V \ D))ᶜ ∩ (frontier P ∪ F)ᶜ,
        isClosed_closure.isOpen_compl.inter (isClosed_frontier.union hF).isOpen_compl,
        ⟨fun h => hzJ (hDE ▸ ⟨hzD, h⟩), ?_⟩, ?_⟩
      · rintro (hzP | hzF)
        · exact hzJ (by rw [← hDP]; exact ⟨hzD, hSP hzP⟩)
        · exact Set.disjoint_left.mp hFD hzF hzD
      · rintro y ⟨⟨hy1, hy2⟩, hyT⟩
        rcases hyT with (hyP | hyV) | hyF
        · exact absurd (Or.inl hyP) hy2
        · by_contra hyD
          exact hy1 (subset_closure ⟨hyV, fun h => hyD (Or.inl h)⟩)
        · exact absurd (Or.inr hyF) hy2
    · have hzA : ρ (x, t) ∈ A := hρ.bijOn.mapsTo ⟨hx, ht.1, ht.2.trans (by norm_num)⟩
      refine ⟨(B ∪ E' ∪ frontier V ∪ F)ᶜ,
        (((hBc.union hE'c).union isClosed_frontier).union hF).isOpen_compl, ?_, ?_⟩
      · rintro (((hzB | hzE') | hzV) | hzF)
        · have hmem : ρ (x, t) ∈ A ∩ B := ⟨hzA, hzB⟩
          rw [hAB'] at hmem
          obtain ⟨⟨x', t'⟩, ⟨hx', ht'⟩, heq⟩ := hmem
          have ht'1 : t' = 1 := ht'
          have h := hρ.bijOn.injOn ⟨hx', by rw [ht'1]; exact ⟨zero_le_one, le_rfl⟩⟩
            ⟨hx, ht.1, ht.2.trans (by norm_num)⟩ heq
          have := congrArg Prod.snd h
          simp only at this
          linarith [ht.2]
        · exact hzJ (by rw [← hEE'J]; exact ⟨hAE hzA, hzE'⟩)
        · exact hzJ (hAVF ⟨hzA, Or.inl hzV⟩)
        · exact hzJ (hAVF ⟨hzA, Or.inr hzF⟩)
      · rintro y ⟨hyO, hyT⟩
        have hyB : y ∉ B := fun h => hyO (Or.inl (Or.inl (Or.inl h)))
        have hyE' : y ∉ E' := fun h => hyO (Or.inl (Or.inl (Or.inr h)))
        have hyV : y ∉ frontier V := fun h => hyO (Or.inl (Or.inr h))
        have hyF : y ∉ F := fun h => hyO (Or.inr h)
        rcases hyT with (hyP | hyV') | hyF'
        · rw [← hEE'] at hyP
          have hyE : y ∈ E := hyP.resolve_right hyE'
          rw [hEBA] at hyE
          exact Or.inr (hyE.resolve_left hyB)
        · exact absurd hyV' hyV
        · exact absurd hyF' hyF

end DifferentialGeometry.Topology.PiecewiseLinear
end
section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_compressionSide {P V D E E' F O : Set E3} {q : (Fin 3 → ℝ) → E3}
    (hP : IsPLBall 3 P) (hV : IsPLBall 3 V) (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDV : D ⊆ frontier V) (hDP : D ∩ P = q '' stdSimplexBoundary 2)
    (hcross : ∀ p ∈ q '' stdSimplexBoundary 2, HasPLCrossingAt (frontier V) (frontier P) p)
    {qE qE' : (Fin 3 → ℝ) → E3} (hqE : IsPLHomeomorphOn qE (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) E)
    (hqEJ : qE '' stdSimplexBoundary 2 = q '' stdSimplexBoundary 2)
    (hqE' : IsPLHomeomorphOn qE' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) E')
    (hqE'J : qE' '' stdSimplexBoundary 2 = q '' stdSimplexBoundary 2)
    (hEE' : E ∪ E' = frontier P) (hEE'J : E ∩ E' = q '' stdSimplexBoundary 2)
    (hF : IsClosed F) (hFD : Disjoint F D) (hO : IsOpen O) (hDO : D ⊆ O) :
    ∃ (L Bo Ah C T : Set E3) (ε : ℝ),
      IsPLBall 2 L ∧ IsPLBall 2 (D ∪ Ah) ∧ IsPLSphere 2 (L ∪ Bo) ∧ IsPLBall 3 T ∧
      frontier T = D ∪ Ah ∪ L ∧ E = Bo ∪ Ah ∧ L ∩ Bo = C ∧ Bo ∩ Ah = C ∧ L ∩ P = C ∧
      (∃ qB : (Fin 3 → ℝ) → E3, IsPLHomeomorphOn qB (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Bo ∧
        qB '' stdSimplexBoundary 2 = C) ∧
      Disjoint Bo (q '' stdSimplexBoundary 2) ∧ Disjoint L D ∧ T ∩ P = Ah ∧ T ⊆ O ∧
      Ah ∩ (frontier V ∪ F) ⊆ q '' stdSimplexBoundary 2 ∧ Disjoint L (frontier V ∪ F) ∧
      (ε = 1 ∨ ε = -1) ∧ (∀ y ∈ interior T, y ∈ V ↔ ε = -1) ∧
      (∀ y ∈ L, y ∉ C → (y ∈ V ↔ ε = -1)) ∧
      (∀ Y : Set E3, IsPLBall 3 Y → frontier Y = D ∪ E →
        (Disjoint (interior P) Y → interior T ⊆ interior Y) ∧
        (interior P ⊆ Y → Disjoint (interior T) Y)) ∧
      ∃ (R Lr : Set E3) (g : E3 → E3), IsOpen R ∧ R ⊆ O ∧ Lr ⊆ O ∧ T ⊆ R ∪ (D ∪ Ah) ∧
        closure R ⊆ R ∪ (D ∪ Ah) ∪ Lr ∧ ContinuousOn g (R ∪ Lr) ∧ (∀ y ∈ Lr, g y = y) ∧
        MapsTo g R R ∧ (∀ y ∈ R, g y ∉ T) ∧ Disjoint R P ∧ Disjoint R (frontier V ∪ F) ∧
        (∀ y ∈ R, y ∈ V ↔ ε = -1) ∧
        ∀ Y : Set E3, IsPLBall 3 Y → frontier Y = D ∪ E →
          (Disjoint (interior P) Y → R ⊆ interior Y) ∧ (interior P ⊆ Y → Disjoint R Y) := by
  classical
  set J := q '' stdSimplexBoundary 2 with hJdef
  set Δ := Convexity.StdSimplex.coordinateSet ℝ (Fin 3) with hΔdef
  have hdim3 : Module.finrank ℝ E3 = 2 + 1 := by simp
  have hJD : J ⊆ D := (image_mono fun _ hx => by exact hx.1).trans hq.image_eq.subset
  have hJsph : IsPLSphere 1 J := hq.isPLSphere_image_stdSimplexBoundary (n := 1)
  have hPc : IsClosed P := hP.isPolyhedron.isClosed
  have hE'c : IsClosed E' := (IsPLBall.isPolyhedron ⟨qE', hqE'⟩).isClosed
  have hEc : IsClosed E := (IsPLBall.isPolyhedron ⟨qE, hqE⟩).isClosed
  have hES : E ⊆ frontier P := hEE' ▸ subset_union_left
  have hE'S : E' ⊆ frontier P := hEE' ▸ subset_union_right
  have hSP : frontier P ⊆ P := hPc.frontier_subset
  have hJE : J ⊆ E := fun x hx => (hEE'J ▸ hx : x ∈ E ∩ E').1
  have hJE' : J ⊆ E' := fun x hx => (hEE'J ▸ hx : x ∈ E ∩ E').2
  obtain ⟨ρ, A, -, ε, hρ, hρ0, hAE, hAO, -, -, -, hAD, hAT, hε, -, hchart, hint⟩ :=
    exists_sideCollar hP hV hq hDV hDP hcross hqE hqEJ hEE' hEE'J hE'c hF hFD hO
      (hJD.trans hDO)
  have hDAO : D ∪ A ⊆ O := union_subset hDO hAO
  have hPT : frontier P ⊆ frontier P ∪ frontier V ∪ F := fun x hx => Or.inl (Or.inl hx)
  have hVT : frontier V ⊆ frontier P ∪ frontier V ∪ F := fun x hx => Or.inl (Or.inr hx)
  obtain ⟨Epl, β, prism, b, μ, σ, c, q', hEpl, hβ, hPrc, hPri, hPrO, -, hbm, hbc, hbi, hbβ,
    hσ, hc, hc1, -, hfree, hμc, hμ01, hμ0, hq', hq'J⟩ :=
    exists_wedgeLift hq hρ hρ0 hAD hO hDAO hε hchart hint hPT hVT
  set C := ρ '' (J ×ˢ {(1 / 2 : ℝ)}) with hCdef
  set Ah := ρ '' (J ×ˢ Icc (0 : ℝ) (1 / 2)) with hAhdef
  set L := (fun x => prism (b x, σ * (c * μ x))) '' Epl with hLdef
  set Tm := frontier P ∪ frontier V ∪ F with hTmdef
  have hIsub : J ×ˢ Icc (0 : ℝ) (1 / 2) ⊆ J ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono Subset.rfl (Icc_subset_Icc le_rfl (by norm_num))
  have hρh := hρ.restrict (hJsph.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hIsub
  have hAhA : Ah ⊆ A := (image_mono hIsub).trans hρ.image_eq.subset
  have hCAh : C ⊆ Ah := image_mono (prod_mono Subset.rfl (by
    rintro t rfl
    exact ⟨by norm_num, le_rfl⟩))
  have hJAh : J ⊆ Ah := fun x hx => ⟨(x, 0), ⟨hx, le_rfl, by norm_num⟩, hρ0 x hx⟩
  have hAhE : Ah ⊆ E := hAhA.trans hAE
  have hAhP : Ah ⊆ P := hAhE.trans (hES.trans hSP)
  have hCJ : Disjoint C J := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ hJ
    have ht' : t = 1 / 2 := ht
    subst ht'
    have h1 : ρ (ρ (x, 1 / 2), 0) = ρ (x, 1 / 2) := hρ0 _ hJ
    have heq := hρ.bijOn.injOn ⟨hJ, le_rfl, zero_le_one⟩ ⟨hx, by norm_num, by norm_num⟩ h1
    have h2 := congrArg Prod.snd heq
    norm_num at h2
  have hCD : Disjoint C D := by
    refine Set.disjoint_left.mpr fun y hyC hyD => ?_
    have hyJ : y ∈ J := hAD.subset ⟨hAhA (hCAh hyC), hyD⟩
    exact Set.disjoint_left.mp hCJ hyC hyJ
  have hAhD : Ah ∩ D = J := by
    apply Subset.antisymm
    · exact (inter_subset_inter_left _ hAhA).trans hAD.subset
    · exact fun x hx => ⟨hJAh hx, hJD hx⟩
  have hAhE' : Ah ∩ E' = qE' '' stdSimplexBoundary 2 := by
    rw [hqE'J]
    apply Subset.antisymm
    · exact (inter_subset_inter_left _ hAhE).trans hEE'J.subset
    · exact fun x hx => ⟨hJAh hx, hJE' hx⟩
  obtain ⟨qh, hqh, hqhJ, -⟩ :=
    hq.exists_isPLHomeomorphOn_union_collar (a := 0) (b := 1 / 2) (by norm_num) hρh hρ0 hAhD
  have hρh' : IsPLHomeomorphOn ρ ((qE' '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) (1 / 2)) Ah := by
    rw [hqE'J]
    exact hρh
  obtain ⟨qhat, hqhat, hqhatJ, -⟩ :=
    hqE'.exists_isPLHomeomorphOn_union_collar (a := 0) (b := 1 / 2) (by norm_num) hρh'
      (by rw [hqE'J]; exact hρ0) hAhE'
  rw [hqE'J] at hqhatJ
  set Ehat := E' ∪ Ah with hEhatdef
  set Bo := closure (frontier P \ Ehat) with hBodef
  have hSph : IsPLSphere 2 (frontier P) := hP.isPLSphere_frontier
  have hEhatS : Ehat ⊆ frontier P := union_subset hE'S (hAhE.trans hES)
  have hBoball : IsPLBall 2 Bo := hSph.isPLBall_closure_sdiff ⟨qhat, hqhat⟩ hEhatS
  obtain ⟨qB, hqB⟩ := hBoball
  have hqBJ := hSph.image_stdSimplexBoundary_complement ⟨qhat, hqhat⟩ hEhatS hqB
  have hEhatBo : Ehat ∩ Bo = C := by
    have h := hSph.inter_closure_sdiff_eq_image_stdSimplexBoundary hqhat hEhatS
    rw [hqhatJ] at h
    exact h
  have hqBC : qB '' stdSimplexBoundary 2 = C := by
    rw [hqBJ, inter_comm]
    exact hEhatBo
  have hBoS : Bo ⊆ frontier P := closure_minimal sdiff_subset isClosed_frontier
  have hBoE : Bo ⊆ E := by
    refine closure_minimal ?_ hEc
    rintro x ⟨hx, hxE⟩
    rw [← hEE'] at hx
    rcases hx with hx | hx
    · exact hx
    · exact (hxE (Or.inl hx)).elim
  have hEBo : E = Bo ∪ Ah := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxA : x ∈ Ah
      · exact Or.inr hxA
      · refine Or.inl (subset_closure ⟨hES hx, ?_⟩)
        rintro (hxE' | hxA')
        · exact hxA (hJAh (hEE'J ▸ ⟨hx, hxE'⟩))
        · exact hxA hxA'
    · exact union_subset hBoE hAhE
  have hCBo : C ⊆ Bo := fun x hx => (hEhatBo ▸ hx : x ∈ Ehat ∩ Bo).2
  have hBoAh : Bo ∩ Ah = C := by
    apply Subset.antisymm
    · rintro x ⟨hxB, hxA⟩
      exact hEhatBo ▸ ⟨Or.inr hxA, hxB⟩
    · exact fun x hx => ⟨hCBo hx, hCAh hx⟩
  have hBoJ : Disjoint Bo J := by
    refine Set.disjoint_left.mpr fun x hxB hxJ => ?_
    have hxC : x ∈ C := hBoAh ▸ ⟨hxB, hJAh hxJ⟩
    exact Set.disjoint_left.mp hCJ hxC hxJ
  have hBoP : Bo ⊆ P := hBoS.trans hSP
  have hL : IsPLBall 2 L := ⟨q', hq'⟩
  have hCL : C ⊆ L := by
    rw [← hq'J, ← hq'.image_eq]
    exact image_mono fun _ hx => hx.1
  have hlift : ∀ x ∈ Epl, 0 < μ x → prism (b x, σ * (c * μ x)) ∉ Tm ∧
      prism (b x, σ * (c * μ x)) ∉ P ∧ (prism (b x, σ * (c * μ x)) ∈ V ↔ ε = -1) := by
    intro x hx hμ
    refine hfree x hx (c * μ x) ⟨mul_pos hc hμ, ?_⟩
    linarith only [hc, mul_le_mul_of_nonneg_left (hμ01 x hx).2 hc.le]
  have hLC : ∀ y ∈ L, y ∈ Tm ∨ y ∈ P → y ∈ C := by
    rintro _ ⟨x, hx, rfl⟩ hy
    change prism (b x, σ * (c * μ x)) ∈ C
    rcases (hμ01 x hx).1.lt_or_eq with hμ | hμ
    · rcases hy with hy | hy
      · exact absurd hy (hlift x hx hμ).1
      · exact absurd hy (hlift x hx hμ).2.1
    · have h0 : prism (b x, σ * (c * μ x)) = β x := by
        rw [← hμ, mul_zero, mul_zero, hbβ x hx]
      rw [h0]
      exact (hμ0 x hx).mp hμ.symm
  have hCP : C ⊆ P := hCAh.trans hAhP
  have hLP : L ∩ P = C := Subset.antisymm (fun y hy => hLC y hy.1 (Or.inr hy.2))
    fun y hy => ⟨hCL hy, hCP hy⟩
  have hLBo : L ∩ Bo = C := Subset.antisymm
    (fun y hy => hLP ▸ ⟨hy.1, hBoP hy.2⟩) fun y hy => ⟨hCL hy, hCBo hy⟩
  have hLD : Disjoint L D := by
    refine Set.disjoint_left.mpr fun y hyL hyD => ?_
    have hyC := hLC y hyL (Or.inl (Or.inl (Or.inr (hDV hyD))))
    exact Set.disjoint_left.mp hCD hyC hyD
  have hLVF : Disjoint L (frontier V ∪ F) := by
    refine Set.disjoint_left.mpr fun y hyL hyVF => ?_
    have hyC : y ∈ C := by
      refine hLC y hyL (Or.inl ?_)
      rcases hyVF with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hyJ := hAT ⟨hAhA (hCAh hyC), hyVF⟩
    exact Set.disjoint_left.mp hCJ hyC hyJ
  have hLV : ∀ y ∈ L, y ∉ C → (y ∈ V ↔ ε = -1) := by
    rintro _ ⟨x, hx, rfl⟩ hyC
    change prism (b x, σ * (c * μ x)) ∈ V ↔ ε = -1
    rcases (hμ01 x hx).1.lt_or_eq with hμ | hμ
    · exact (hlift x hx hμ).2.2
    · refine absurd ?_ hyC
      change prism (b x, σ * (c * μ x)) ∈ C
      have h0 : prism (b x, σ * (c * μ x)) = β x := by
        rw [← hμ, mul_zero, mul_zero, hbβ x hx]
      rw [h0]
      exact (hμ0 x hx).mp hμ.symm
  have hSo : IsPLSphere 2 (L ∪ Bo) :=
    isPLSphere_union_of_inter_eq_image_stdSimplexBoundary hq' hqB (by rw [hq'J]; exact hLBo)
      (by rw [hqBC, hq'J])
  obtain ⟨f, hf⟩ := hEpl
  have hffr : f '' stdSimplexBoundary 2 = frontier Epl :=
    hf.image_stdSimplexBoundary (n := 1)
  have hqhC : qh '' stdSimplexBoundary 2 = C := hqhJ
  have hβfr : β '' frontier Epl = C := by
    rw [← hffr, image_image, ← hqhC]
    exact (hf.trans hβ).image_stdSimplexBoundary_congr (m := 1) hqh
  have hEplc : IsClosed Epl := (IsPLBall.isPolyhedron ⟨f, hf⟩).isClosed
  have hEplcomp : IsCompact Epl := (IsPLBall.isPolyhedron ⟨f, hf⟩).isCompact
  have hμfr : ∀ x ∈ frontier Epl, μ x = 0 := fun x hx =>
    (hμ0 x (hEplc.frontier_subset hx)).mpr (hβfr ▸ mem_image_of_mem β hx)
  have hμpos : ∀ x ∈ interior Epl, 0 < μ x := by
    intro x hx
    refine lt_of_le_of_ne (hμ01 x (interior_subset hx)).1 fun h => ?_
    have hC : β x ∈ C := (hμ0 x (interior_subset hx)).mp h.symm
    rw [← hβfr] at hC
    obtain ⟨x', hx', hxx'⟩ := hC
    have := hβ.bijOn.injOn (hEplc.frontier_subset hx') (interior_subset hx) hxx'
    exact hx'.2 (by rw [this]; exact hx)
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set G : EuclideanSpace ℝ (Fin 2) × ℝ → E3 := fun z => prism (b z.1, σ * z.2) with hGdef
  have hGmaps : MapsTo (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => (b z.1, σ * z.2))
      (Epl ×ˢ Icc (-1 : ℝ) 1) (Δ ×ˢ Icc (-1 : ℝ) 1) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    refine ⟨hbm hx, ?_⟩
    rcases hσ with h | h <;> rw [h] <;> constructor <;> linarith only [ht.1, ht.2]
  have hGc : ContinuousOn G (Epl ×ˢ Icc (-1 : ℝ) 1) :=
    hPrc.comp ((hbc.comp continuous_fst.continuousOn fun w hw => by exact hw.1).prodMk
      (continuous_const.mul continuous_snd).continuousOn) hGmaps
  have hGi : InjOn G (Epl ×ˢ Icc (-1 : ℝ) 1) := by
    intro z hz z' hz' h
    have h1 := hPri (hGmaps hz) (hGmaps hz') h
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    simp only at h2 h3
    exact Prod.ext (hbi hz.1 hz'.1 h2) (mul_left_cancel₀ hσ0 h3)
  set K : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (Epl ×ˢ Icc (0 : ℝ) 1) ∩ (fun z => c * μ z.1 - z.2) ⁻¹' Ici 0 with hKdef
  set K₀ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (interior Epl ×ˢ Ioi (0 : ℝ)) ∩ (fun z => c * μ z.1 - z.2) ⁻¹' Ioi 0 with hK₀def
  have hKsub : K ⊆ Epl ×ˢ Icc (-1 : ℝ) 1 := fun z hz =>
    ⟨hz.1.1, by linarith only [hz.1.2.1], hz.1.2.2⟩
  have hK₀K : K₀ ⊆ K := by
    rintro z ⟨⟨hz1, hz2⟩, hz3⟩
    have hz2' : 0 < z.2 := hz2
    have hz3' : 0 < c * μ z.1 - z.2 := hz3
    have hμ1 := (hμ01 z.1 (interior_subset hz1)).2
    refine ⟨⟨interior_subset hz1, hz2'.le, ?_⟩, show 0 ≤ c * μ z.1 - z.2 from hz3'.le⟩
    linarith only [hz3', hc1, mul_le_mul_of_nonneg_left hμ1 hc.le]
  have hfμ : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => c * μ z.1 - z.2)
      (Epl ×ˢ univ) :=
    (continuousOn_const.mul (hμc.comp continuous_fst.continuousOn fun w hw => by exact hw.1)).sub
      continuous_snd.continuousOn
  have hKc : IsCompact K := by
    refine (hEplcomp.prod isCompact_Icc).of_isClosed_subset ?_ inter_subset_left
    exact (hfμ.mono (prod_mono Subset.rfl (subset_univ _))).preimage_isClosed_of_isClosed
      (hEplc.prod isClosed_Icc) isClosed_Ici
  have hK₀o : IsOpen K₀ :=
    (hfμ.mono (prod_mono interior_subset (subset_univ _))).isOpen_inter_preimage
      (isOpen_interior.prod isOpen_Ioi) isOpen_Ioi
  set T := G '' K with hTdef
  have hTc : IsCompact T := hKc.image_of_continuousOn (hGc.mono hKsub)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = Module.finrank ℝ E3 := by
    simp [Module.finrank_prod]
  have hGK₀ : IsOpen (G '' K₀) :=
    invariance_of_domain_isOpen_image_of_finrank_eq hdim hK₀o (hGc.mono (hK₀K.trans hKsub))
      (hGi.mono (hK₀K.trans hKsub))
  have hGK₀T : G '' K₀ ⊆ interior T := interior_maximal (image_mono hK₀K) hGK₀
  have hG0 : ∀ x ∈ Epl, G (x, 0) = β x := fun x hx => by
    change prism (b x, σ * 0) = β x
    rw [mul_zero]
    exact hbβ x hx
  have hβBh : ∀ x ∈ Epl, β x ∈ D ∪ Ah := fun x hx => hβ.bijOn.mapsTo hx
  have hfrT : frontier T ⊆ D ∪ Ah ∪ L := by
    intro y hy
    obtain ⟨⟨x, t⟩, hz, rfl⟩ := hTc.isClosed.frontier_subset hy
    have hx : x ∈ Epl := hz.1.1
    have ht0 : 0 ≤ t := hz.1.2.1
    have ht1 : 0 ≤ c * μ x - t := hz.2
    have hnot : (x, t) ∉ K₀ := fun h => hy.2 (hGK₀T ⟨(x, t), h, rfl⟩)
    by_cases hxi : x ∈ interior Epl
    · rcases ht0.lt_or_eq with ht | ht
      · have htc : t = c * μ x := by
          by_contra hne
          exact hnot ⟨⟨hxi, ht⟩, show 0 < c * μ x - t by
            rcases (sub_nonneg.mp ht1).lt_or_eq with h | h
            · exact sub_pos.mpr h
            · exact absurd h hne⟩
        exact Or.inr ⟨x, hx, by rw [htc]⟩
      · rw [← ht, hG0 x hx]
        exact Or.inl (hβBh x hx)
    · have hxf : x ∈ frontier Epl := ⟨subset_closure hx, hxi⟩
      have ht' : t = 0 := by
        have := hμfr x hxf
        rw [this, mul_zero] at ht1
        linarith only [ht0, ht1]
      rw [ht', hG0 x hx]
      exact Or.inl (hβBh x hx)
  have hBhL : (D ∪ Ah) ∩ L = C := by
    apply Subset.antisymm
    · rintro y ⟨hyB, hyL⟩
      refine hLC y hyL (Or.inl (Or.inl ?_))
      rcases hyB with h | h
      · exact Or.inr (hDV h)
      · exact Or.inl (hES (hAhE h))
    · exact fun y hy => ⟨Or.inr (hCAh hy), hCL hy⟩
  have hSig : IsPLSphere 2 (D ∪ Ah ∪ L) :=
    isPLSphere_union_of_inter_eq_image_stdSimplexBoundary hqh hq' (by rw [hqhJ]; exact hBhL)
      (by rw [hq'J, hqhJ])
  obtain ⟨Sl, hSl, hSlf, -⟩ := hSig.exists_isPLBall_frontier_eq
  have hSlc : IsClosed Sl := hSl.isPolyhedron.isClosed
  have hTSl : T ⊆ Sl :=
    hSl.subset_of_isCompact_frontier_subset hTc
      (hfrT.trans (by rw [← hSlf]; exact hSlc.frontier_subset))
  obtain ⟨x₀, hx₀⟩ := IsPLBall.interior_nonempty (n := 1) ⟨f, hf⟩
  have hμx₀ := hμpos x₀ hx₀
  have hK₀ne : (x₀, c * μ x₀ / 2) ∈ K₀ :=
    ⟨⟨hx₀, show (0 : ℝ) < c * μ x₀ / 2 by have := mul_pos hc hμx₀; linarith only [this]⟩,
      show (0 : ℝ) < c * μ x₀ - c * μ x₀ / 2 by have := mul_pos hc hμx₀; linarith only [this]⟩
  have hSlT : Sl ⊆ T := by
    refine hSl.subset_of_disjoint_interior_frontier hTc.isClosed
      (disjoint_interior_frontier.mono_right (hfrT.trans hSlf.symm.subset)) ?_
    exact ⟨G (x₀, c * μ x₀ / 2), interior_mono hTSl (hGK₀T ⟨_, hK₀ne, rfl⟩),
      interior_subset (hGK₀T ⟨_, hK₀ne, rfl⟩)⟩
  have hTeq : T = Sl := Subset.antisymm hTSl hSlT
  have hTball : IsPLBall 3 T := by rw [hTeq]; exact hSl
  have hTfr : frontier T = D ∪ Ah ∪ L := by rw [hTeq]; exact hSlf
  have hGfree : ∀ z ∈ K, 0 < z.2 → G z ∉ Tm ∧ G z ∉ P ∧ (G z ∈ V ↔ ε = -1) := by
    rintro ⟨x, t⟩ hz ht
    have hμ1 := (hμ01 x hz.1.1).2
    have ht1 : t ≤ c * μ x := sub_nonneg.mp hz.2
    exact hfree x hz.1.1 t ⟨ht, by linarith only [ht1, hc, mul_le_mul_of_nonneg_left hμ1 hc.le]⟩
  have hTP : T ∩ P = Ah := by
    apply Subset.antisymm
    · rintro _ ⟨⟨⟨x, t⟩, hz, rfl⟩, hyP⟩
      have ht0 : (0 : ℝ) ≤ t := hz.1.2.1
      rcases ht0.lt_or_eq with ht | ht
      · exact absurd hyP (hGfree _ hz ht).2.1
      · have hG : G (x, t) = β x := by rw [← ht]; exact hG0 x hz.1.1
        rw [hG] at hyP ⊢
        rcases hβBh x hz.1.1 with h | h
        · exact hJAh (hDP ▸ ⟨h, hyP⟩)
        · exact h
    · intro y hy
      refine ⟨hTc.isClosed.frontier_subset ?_, hAhP hy⟩
      rw [hTfr]
      exact Or.inl (Or.inr hy)
  have hTO : T ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact hPrO ⟨_, hGmaps (hKsub hz), rfl⟩
  have hintT : ∀ y ∈ interior T, ∃ z ∈ K, 0 < z.2 ∧ G z = y := by
    intro y hy
    obtain ⟨⟨x, t⟩, hz, rfl⟩ := interior_subset hy
    refine ⟨(x, t), hz, ?_, rfl⟩
    have ht0 : (0 : ℝ) ≤ t := hz.1.2.1
    rcases ht0.lt_or_eq with ht | ht
    · exact ht
    · exfalso
      have hfr : G (x, t) ∈ frontier T := by
        rw [hTfr, ← ht, hG0 x hz.1.1]
        exact Or.inl (hβBh x hz.1.1)
      exact hfr.2 hy
  have hTV : ∀ y ∈ interior T, y ∈ V ↔ ε = -1 := by
    intro y hy
    obtain ⟨z, hz, ht, rfl⟩ := hintT y hy
    exact (hGfree z hz ht).2.2
  have hDAhT : D ∪ Ah ⊆ frontier T := fun y hy => hTfr ▸ Or.inl hy
  have hintTDE : Disjoint (interior T) (D ∪ E) := by
    refine Set.disjoint_left.mpr fun y hyi hy => ?_
    rcases hy with hyD | hyE
    · exact (hDAhT (Or.inl hyD)).2 hyi
    · have hyAh : y ∈ Ah := hTP ▸ ⟨interior_subset hyi, hSP (hES hyE)⟩
      exact (hDAhT (Or.inr hyAh)).2 hyi
  set K₂ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (Epl ×ˢ Icc (0 : ℝ) 1) ∩ (fun z => 2 * (c * μ z.1) - z.2) ⁻¹' Ici 0 with hK₂def
  set R₀ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (interior Epl ×ˢ Ioi (0 : ℝ)) ∩ (fun z => 2 * (c * μ z.1) - z.2) ⁻¹' Ioi 0 with hR₀def
  have hcμle : ∀ x ∈ Epl, c * μ x ≤ c := fun x hx => by
    linarith only [hc, mul_le_mul_of_nonneg_left (hμ01 x hx).2 hc.le]
  have hcμ0 : ∀ x ∈ Epl, 0 ≤ c * μ x := fun x hx => mul_nonneg hc.le (hμ01 x hx).1
  have hK₂sub : K₂ ⊆ Epl ×ˢ Icc (-1 : ℝ) 1 := fun z hz =>
    ⟨hz.1.1, by linarith only [hz.1.2.1], hz.1.2.2⟩
  have hR₀K₂ : R₀ ⊆ K₂ := by
    rintro z ⟨⟨hz1, hz2⟩, hz3⟩
    have hz2' : 0 < z.2 := hz2
    have hz3' : 0 < 2 * (c * μ z.1) - z.2 := hz3
    have := hcμle z.1 (interior_subset hz1)
    exact ⟨⟨interior_subset hz1, hz2'.le, by linarith only [hz3', this, hc1]⟩,
      show 0 ≤ 2 * (c * μ z.1) - z.2 from hz3'.le⟩
  have hfμ2 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => 2 * (c * μ z.1) - z.2)
      (Epl ×ˢ univ) :=
    (continuousOn_const.mul (continuousOn_const.mul
      (hμc.comp continuous_fst.continuousOn fun w hw => by exact hw.1))).sub continuous_snd.continuousOn
  have hK₂c : IsCompact K₂ := by
    refine (hEplcomp.prod isCompact_Icc).of_isClosed_subset ?_ inter_subset_left
    exact (hfμ2.mono (prod_mono Subset.rfl (subset_univ _))).preimage_isClosed_of_isClosed
      (hEplc.prod isClosed_Icc) isClosed_Ici
  have hR₀o : IsOpen R₀ :=
    (hfμ2.mono (prod_mono interior_subset (subset_univ _))).isOpen_inter_preimage
      (isOpen_interior.prod isOpen_Ioi) isOpen_Ioi
  set R := G '' R₀ with hRdef
  set Lr := (fun x => G (x, 2 * (c * μ x))) '' Epl with hLrdef
  have hRo : IsOpen R :=
    invariance_of_domain_isOpen_image_of_finrank_eq hdim hR₀o (hGc.mono (hR₀K₂.trans hK₂sub))
      (hGi.mono (hR₀K₂.trans hK₂sub))
  have hGO : ∀ z ∈ Epl ×ˢ Icc (-1 : ℝ) 1, G z ∈ O := fun z hz => hPrO ⟨_, hGmaps hz, rfl⟩
  have hRO : R ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact hGO z (hK₂sub (hR₀K₂ hz))
  have hLrK₂ : ∀ x ∈ Epl, (x, 2 * (c * μ x)) ∈ K₂ := fun x hx =>
    ⟨⟨hx, by linarith only [hcμ0 x hx], by linarith only [hcμle x hx, hc1]⟩,
      show (0 : ℝ) ≤ 2 * (c * μ x) - 2 * (c * μ x) from sub_nonneg.mpr le_rfl⟩
  have hLrO : Lr ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact hGO _ (hK₂sub (hLrK₂ x hx))
  have hTR : T ⊆ R ∪ (D ∪ Ah) := by
    rintro _ ⟨⟨x, t⟩, hz, rfl⟩
    have ht0 : (0 : ℝ) ≤ t := hz.1.2.1
    have ht1 : 0 ≤ c * μ x - t := hz.2
    rcases ht0.lt_or_eq with ht | ht
    · have hxi : x ∈ interior Epl := by
        by_contra hxi
        have hμ := hμfr x ⟨subset_closure hz.1.1, hxi⟩
        rw [hμ, mul_zero] at ht1
        linarith only [ht, ht1]
      have hμp := mul_pos hc (hμpos x hxi)
      exact Or.inl ⟨(x, t), ⟨⟨hxi, ht⟩, show 0 < 2 * (c * μ x) - t by linarith only [hμp, ht1]⟩, rfl⟩
    · refine Or.inr ?_
      rw [← ht, hG0 x hz.1.1]
      exact hβBh x hz.1.1
  have hclR : closure R ⊆ R ∪ (D ∪ Ah) ∪ Lr := by
    have hK₂T : IsCompact (G '' K₂) := hK₂c.image_of_continuousOn (hGc.mono hK₂sub)
    have hsub : closure R ⊆ G '' K₂ := closure_minimal (image_mono hR₀K₂) hK₂T.isClosed
    intro y hy
    obtain ⟨⟨x, t⟩, hz, rfl⟩ := hsub hy
    have hx : x ∈ Epl := hz.1.1
    have ht0 : (0 : ℝ) ≤ t := hz.1.2.1
    have ht1 : 0 ≤ 2 * (c * μ x) - t := hz.2
    by_cases hR : (x, t) ∈ R₀
    · exact Or.inl (Or.inl ⟨_, hR, rfl⟩)
    by_cases htz : t = 0
    · refine Or.inl (Or.inr ?_)
      rw [htz, hG0 x hx]
      exact hβBh x hx
    by_cases htt : t = 2 * (c * μ x)
    · exact Or.inr ⟨x, hx, by rw [htt]⟩
    exfalso
    have ht0' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
    have ht1' : 0 < 2 * (c * μ x) - t := lt_of_le_of_ne ht1 (fun h => htt (by linarith only [h]))
    refine hR ⟨⟨?_, ht0'⟩, ht1'⟩
    by_contra hxi
    have hμ := hμfr x ⟨subset_closure hx, hxi⟩
    rw [hμ] at ht1'
    linarith only [ht0', ht1']
  set Ginv := Function.invFunOn G K₂ with hGinvdef
  have hGiK₂ : InjOn G K₂ := hGi.mono hK₂sub
  have hGinvc : ContinuousOn Ginv (G '' K₂) :=
    continuousOn_invFunOn_image_of_isCompact hK₂c (hGc.mono hK₂sub) hGiK₂
  have hGinv : ∀ z ∈ K₂, Ginv (G z) = z := fun z hz => hGiK₂.leftInvOn_invFunOn hz
  have hGinvm : MapsTo Ginv (G '' K₂) K₂ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hGinv z hz]
    exact hz
  set ψ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun z => (z.1, c * μ z.1 + z.2 / 2) with hψdef
  have hψc : ContinuousOn ψ K₂ :=
    continuous_fst.continuousOn.prodMk ((continuousOn_const.mul
      (hμc.comp continuous_fst.continuousOn fun w hw => by exact hw.1.1)).add
      (continuous_snd.continuousOn.div_const 2))
  have hψm : MapsTo ψ K₂ K₂ := by
    rintro ⟨x, t⟩ hz
    have hx : x ∈ Epl := hz.1.1
    have ht0 : (0 : ℝ) ≤ t := hz.1.2.1
    have ht1 : 0 ≤ 2 * (c * μ x) - t := hz.2
    have h1 := hcμ0 x hx
    have h2 := hcμle x hx
    exact ⟨⟨hx, show 0 ≤ c * μ x + t / 2 by linarith only [h1, ht0],
      show c * μ x + t / 2 ≤ 1 by linarith only [ht1, h2, hc1]⟩,
      show 0 ≤ 2 * (c * μ x) - (c * μ x + t / 2) by linarith only [ht1]⟩
  set g : E3 → E3 := fun y => G (ψ (Ginv y)) with hgdef
  have hgc' : ContinuousOn g (G '' K₂) :=
    (hGc.mono hK₂sub).comp (hψc.comp hGinvc hGinvm) (hψm.comp hGinvm)
  have hRK₂ : R ⊆ G '' K₂ := image_mono hR₀K₂
  have hLrK : Lr ⊆ G '' K₂ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hLrK₂ x hx, rfl⟩
  have hgc : ContinuousOn g (R ∪ Lr) := hgc'.mono (union_subset hRK₂ hLrK)
  have hgLr : ∀ y ∈ Lr, g y = y := by
    rintro _ ⟨x, hx, rfl⟩
    change G (ψ (Ginv (G (x, 2 * (c * μ x))))) = G (x, 2 * (c * μ x))
    rw [hGinv _ (hLrK₂ x hx)]
    change G (x, c * μ x + 2 * (c * μ x) / 2) = G (x, 2 * (c * μ x))
    congr 2
    ring
  have hgR : MapsTo g R R := by
    rintro _ ⟨⟨x, t⟩, hz, rfl⟩
    refine ⟨ψ (x, t), ?_, ?_⟩
    · obtain ⟨⟨hx, ht⟩, ht2⟩ := hz
      have ht' : 0 < t := ht
      have ht2' : 0 < 2 * (c * μ x) - t := ht2
      have h1 := hcμ0 x (interior_subset hx)
      exact ⟨⟨hx, show 0 < c * μ x + t / 2 by linarith only [h1, ht']⟩,
        show 0 < 2 * (c * μ x) - (c * μ x + t / 2) by linarith only [ht2']⟩
    · change G (ψ (x, t)) = G (ψ (Ginv (G (x, t))))
      rw [hGinv _ (hR₀K₂ hz)]
  have hgT : ∀ y ∈ R, g y ∉ T := by
    rintro _ ⟨⟨x, t⟩, hz, rfl⟩ ⟨⟨x', t'⟩, hz', heq⟩
    change G (x', t') = G (ψ (Ginv (G (x, t)))) at heq
    rw [hGinv _ (hR₀K₂ hz)] at heq
    have h := hGi (hKsub hz') (hK₂sub (hψm (hR₀K₂ hz))) heq
    have h' : (x', t') = (x, c * μ x + t / 2) := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    have ht' : 0 < t := hz.1.2
    have ht1 : 0 ≤ c * μ x' - (c * μ x' + t / 2) := hz'.2
    linarith only [ht', ht1]
  have hRfree : ∀ y ∈ R, y ∉ Tm ∧ y ∉ P ∧ (y ∈ V ↔ ε = -1) := by
    rintro _ ⟨⟨x, t⟩, ⟨⟨hx, ht⟩, ht2⟩, rfl⟩
    have ht' : 0 < t := ht
    have ht2' : 0 < 2 * (c * μ x) - t := ht2
    have := hcμle x (interior_subset hx)
    exact hfree x (interior_subset hx) t ⟨ht', by linarith only [this, ht2']⟩
  have hRP : Disjoint R P := Set.disjoint_left.mpr fun y hy => (hRfree y hy).2.1
  have hRVF : Disjoint R (frontier V ∪ F) := by
    refine Set.disjoint_left.mpr fun y hy hyVF => (hRfree y hy).1 ?_
    rcases hyVF with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hRV : ∀ y ∈ R, y ∈ V ↔ ε = -1 := fun y hy => (hRfree y hy).2.2
  have hRDE : Disjoint R (D ∪ E) := by
    refine Set.disjoint_left.mpr fun y hy hyDE => ?_
    rcases hyDE with h | h
    · exact (hRfree y hy).1 (Or.inl (Or.inr (hDV h)))
    · exact (hRfree y hy).2.1 (hSP (hES h))
  have hRc : IsPreconnected R := by
    have heq : R₀ = (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => (z.1, z.2 * (2 * (c * μ z.1)))) ''
        (interior Epl ×ˢ Ioo (0 : ℝ) 1) := by
      ext ⟨x, t⟩
      constructor
      · rintro ⟨⟨hx, ht⟩, ht2⟩
        have ht' : 0 < t := ht
        have ht2' : 0 < 2 * (c * μ x) - t := ht2
        have hpos : 0 < 2 * (c * μ x) := ht'.trans (sub_pos.mp ht2')
        refine ⟨(x, t / (2 * (c * μ x))), ⟨hx, div_pos ht' hpos,
          (div_lt_one hpos).mpr (sub_pos.mp ht2')⟩, ?_⟩
        change (x, t / (2 * (c * μ x)) * (2 * (c * μ x))) = (x, t)
        rw [div_mul_cancel₀ _ hpos.ne']
      · rintro ⟨⟨x', s'⟩, ⟨hx', hs0, hs1⟩, heq⟩
        have h' : (x', s' * (2 * (c * μ x'))) = (x, t) := heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        have hpos : 0 < 2 * (c * μ x') := by
          have := mul_pos hc (hμpos x' hx')
          linarith only [this]
        refine ⟨⟨hx', show 0 < s' * (2 * (c * μ x')) from mul_pos hs0 hpos⟩, ?_⟩
        change 0 < 2 * (c * μ x') - s' * (2 * (c * μ x'))
        nlinarith only [mul_pos (sub_pos.mpr hs1) hpos]
    have hR₀c : IsPreconnected R₀ := by
      rw [heq]
      refine ((IsPLBall.isConnected_interior_of_finrank (n := 1) (by simp)
        ⟨f, hf⟩).isPreconnected.prod isPreconnected_Ioo).image _ ?_
      exact continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.mul
        (continuousOn_const.mul (continuousOn_const.mul
          (hμc.comp continuous_fst.continuousOn fun w hw => interior_subset hw.1))))
    exact hR₀c.image G (hGc.mono (hR₀K₂.trans hK₂sub))
  have hY3 : ∀ Y : Set E3, IsPLBall 3 Y → frontier Y = D ∪ E →
      (Disjoint (interior P) Y → interior T ⊆ interior Y) ∧
      (interior P ⊆ Y → Disjoint (interior T) Y) ∧ (Disjoint (interior P) Y → R ⊆ interior Y) ∧
      (interior P ⊆ Y → Disjoint R Y) := by
    intro Y hY hYf
    obtain ⟨p, hp⟩ := hJsph.nonempty
    obtain ⟨U, φ, r, hU, hpU, hr, hφ, hφp, hloc⟩ := hchart p hp
    have hpBo : p ∉ Bo := fun h => Set.disjoint_left.mp hBoJ h hp
    have hopen : IsOpen (φ '' (U ∩ Boᶜ)) :=
      hφ.isOpen_image_of_isOpen Metric.isOpen_ball (hU.inter isClosed_closure.isOpen_compl)
        inter_subset_left
    have h0 : (0 : ℝ × ℝ × ℝ) ∈ φ '' (U ∩ Boᶜ) := ⟨p, ⟨hpU, hpBo⟩, hφp⟩
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have hr' : 0 < min r₁ r := lt_min hr₁ hr
    obtain ⟨hU₂, hφ₂⟩ := hφ.restrict_ball hU (min_le_right r₁ r)
    set U₂ := U ∩ φ ⁻¹' Metric.ball 0 (min r₁ r) with hU₂def
    have hU₂Bo : ∀ y ∈ U₂, y ∉ Bo := by
      intro y hy
      obtain ⟨y', ⟨hy'U, hy'B⟩, hy'y⟩ := hball (Metric.ball_subset_ball (min_le_left r₁ r) hy.2)
      rw [hφ.bijOn.injOn hy'U hy.1 hy'y] at hy'B
      exact hy'B
    have hpU₂ : p ∈ U₂ := ⟨hpU, by rw [mem_preimage, hφp]; exact Metric.mem_ball_self hr'⟩
    have hYU : ∀ y ∈ U₂, y ∈ frontier Y ↔
        ((φ y).2.2 = 0 ∧ (φ y).2.1 ≤ 0) ∨ ((φ y).2.1 = 0 ∧ 0 ≤ ε * (φ y).2.2) := by
      intro y hy
      rw [← (hloc y hy.1).1, hYf]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · rw [hEBo] at h
          rcases h with h | h
          · exact absurd h (hU₂Bo y hy)
          · exact Or.inr (hAhA h)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (hAE h)
    have hPU : ∀ y ∈ U₂, 0 < (φ y).2.1 → y ∈ interior P := by
      have hopenP : IsOpen (U₂ ∩ φ ⁻¹' {z : ℝ × ℝ × ℝ | 0 < z.2.1}) :=
        hφ₂.isPiecewiseAffineOn.continuousOn.isOpen_inter_preimage hU₂
          (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
      intro y hy hv
      refine interior_maximal (fun w hw => ?_) hopenP ⟨hy, hv⟩
      exact ((hloc w hw.1.1).2.2.1).mpr (le_of_lt hw.2)
    obtain ⟨hpocket, hbig⟩ :=
      bentSide_of_chart (P := P) hU₂ hpU₂ hr' hφ₂ hφp hε hY hYU hPU
    have hpBh : p ∈ D ∪ Ah := Or.inl (hJD hp)
    obtain ⟨xp, hxp, hxpp⟩ := hβ.bijOn.surjOn hpBh
    have hxpi : xp ∈ interior Epl := by
      by_contra hni
      have hC : β xp ∈ C := hβfr ▸ mem_image_of_mem β ⟨subset_closure hxp, hni⟩
      rw [hxpp] at hC
      exact Set.disjoint_left.mp hCJ hC hp
    have hμxp := hμpos xp hxpi
    have hfc : ContinuousAt (fun t : ℝ => G (xp, t)) 0 := by
      have hcon : ContinuousOn (fun t : ℝ => G (xp, t)) (Icc (-1 : ℝ) 1) :=
        hGc.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hxp, ht⟩
      exact hcon.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    have hf0 : G (xp, 0) = p := by rw [hG0 xp hxp, hxpp]
    have hpre : (fun t : ℝ => G (xp, t)) ⁻¹' U₂ ∈ 𝓝 (0 : ℝ) := by
      apply hfc.preimage_mem_nhds
      rw [hf0]
      exact hU₂.mem_nhds hpU₂
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hpre
    set t₁ := min (δ / 2) (c * μ xp / 2) with ht₁def
    have hcμ : 0 < c * μ xp := mul_pos hc hμxp
    have ht₁ : 0 < t₁ := lt_min (by linarith only [hδ]) (by linarith only [hcμ])
    have ht₁δ : t₁ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hδ])
    have ht₁c : t₁ < c * μ xp := lt_of_le_of_lt (min_le_right _ _) (by linarith only [hcμ])
    have hzK₀ : (xp, t₁) ∈ K₀ := ⟨⟨hxpi, ht₁⟩, show 0 < c * μ xp - t₁ from sub_pos.mpr ht₁c⟩
    have hy₁T : G (xp, t₁) ∈ interior T := hGK₀T ⟨_, hzK₀, rfl⟩
    have hy₁U : G (xp, t₁) ∈ U₂ := hδU (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁]
      exact ht₁δ)
    obtain ⟨hy₁Tm, hy₁P, hy₁V⟩ := hGfree _ (hK₀K hzK₀) ht₁
    obtain ⟨-, hlT, hlP, hlV⟩ := hloc _ hy₁U.1
    have hv : (φ (G (xp, t₁))).2.1 < 0 := by
      by_contra h
      exact hy₁P (hlP.mpr (not_lt.mp h))
    have hw0 : (φ (G (xp, t₁))).2.2 ≠ 0 := fun h => hy₁Tm (hlT.mpr (Or.inr h))
    have hw : 0 < ε * (φ (G (xp, t₁))).2.2 := by
      rcases hε with h | h
      · rw [h, one_mul]
        refine lt_of_le_of_ne ?_ (Ne.symm hw0)
        by_contra hneg
        have := hy₁V.mp (hlV.mpr (le_of_lt (not_le.mp hneg)))
        rw [h] at this
        norm_num at this
      · rw [h, neg_one_mul, neg_pos]
        exact lt_of_le_of_ne (hlV.mp (hy₁V.mpr h)) hw0
    have hTconn : IsPreconnected (interior T) :=
      (hTball.isConnected_interior_of_finrank hdim3).isPreconnected
    have hYc : IsClosed Y := hY.isPolyhedron.isClosed
    have hy₁R : G (xp, t₁) ∈ R := ⟨(xp, t₁), ⟨⟨hxpi, ht₁⟩, show 0 < 2 * (c * μ xp) - t₁ by
      linarith only [ht₁c, hcμ]⟩, rfl⟩
    refine ⟨fun hdis => ?_, fun hsub => ?_, fun hdis => ?_, fun hsub => ?_⟩
    · have hy₁Y := hpocket hdis _ hy₁U hv hw
      exact subset_interior_of_isPreconnected_of_disjoint_frontier hTconn (hYf ▸ hintTDE)
        ⟨_, hy₁T, hy₁Y⟩
    · have hy₁Y := hbig hsub _ hy₁U hv hw
      rcases subset_interior_or_subset_compl_of_disjoint_frontier hYc hTconn (hYf ▸ hintTDE)
        with h | h
      · exact absurd (interior_subset (h hy₁T)) hy₁Y
      · exact Set.disjoint_left.mpr fun y hy hyY => h hy hyY
    · have hy₁Y := hpocket hdis _ hy₁U hv hw
      exact subset_interior_of_isPreconnected_of_disjoint_frontier hRc (hYf ▸ hRDE)
        ⟨_, hy₁R, hy₁Y⟩
    · have hy₁Y := hbig hsub _ hy₁U hv hw
      rcases subset_interior_or_subset_compl_of_disjoint_frontier hYc hRc (hYf ▸ hRDE)
        with h | h
      · exact absurd (interior_subset (h hy₁R)) hy₁Y
      · exact Set.disjoint_left.mpr fun y hy hyY => h hy hyY
  refine ⟨L, Bo, Ah, C, T, ε, hL, ⟨qh, hqh⟩, hSo, hTball, hTfr, hEBo, hLBo, hBoAh, hLP,
    ⟨qB, hqB, hqBC⟩, hBoJ, hLD, hTP, hTO, fun y hy => hAT ⟨hAhA hy.1, hy.2⟩, hLVF, hε, hTV,
    hLV, fun Y hY hYf => ⟨(hY3 Y hY hYf).1, (hY3 Y hY hYf).2.1⟩, R, Lr, g, hRo, hRO, hLrO,
    hTR, hclR, hgc, hgLr, hgR, hgT, hRP, hRVF, hRV, fun Y hY hYf => (hY3 Y hY hYf).2.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_shell_of_pocket {P D J Es Eb Ys Yb Ls Lb Bs Bb As Ab Cs Cb Ts Tb : Set E3}
    {qBb : (Fin 3 → ℝ) → E3} (hP : IsPLBall 3 P) (hYs : IsPLBall 3 Ys) (hYb : IsPLBall 3 Yb)
    (hYsf : frontier Ys = D ∪ Es) (hYbf : frontier Yb = D ∪ Eb) (hPYs : P ∪ Ys = Yb)
    (hPs : Disjoint (interior P) Ys) (hE : Es ∪ Eb = frontier P) (hEsb : Es ∩ Eb = J)
    (hDP : D ∩ P = J) (hJne : J.Nonempty)
    (hLs : IsPLBall 2 Ls) (hSs : IsPLSphere 2 (Ls ∪ Bs)) (hTs : IsPLBall 3 Ts)
    (hTsf : frontier Ts = D ∪ As ∪ Ls) (hEsB : Es = Bs ∪ As) (hLBs : Ls ∩ Bs = Cs)
    (hBAs : Bs ∩ As = Cs) (hLPs : Ls ∩ P = Cs) (hBsJ : Disjoint Bs J) (hLsD : Disjoint Ls D)
    (hTPs : Ts ∩ P = As) (hsideS : Disjoint (interior P) Ys → interior Ts ⊆ interior Ys)
    (hDAb : IsPLBall 2 (D ∪ Ab)) (hSb : IsPLSphere 2 (Lb ∪ Bb)) (hTb : IsPLBall 3 Tb)
    (hTbf : frontier Tb = D ∪ Ab ∪ Lb) (hEbB : Eb = Bb ∪ Ab) (hLBb : Lb ∩ Bb = Cb)
    (hBAb : Bb ∩ Ab = Cb) (hLPb : Lb ∩ P = Cb)
    (hqBb : IsPLHomeomorphOn qBb (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Bb)
    (hqBbC : qBb '' stdSimplexBoundary 2 = Cb) (hBbJ : Disjoint Bb J) (hLbD : Disjoint Lb D)
    (hTPb : Tb ∩ P = Ab) (hsideB : interior P ⊆ Yb → Disjoint (interior Tb) Yb) :
    ∃ W X : Set E3, IsPLBall 3 W ∧ IsPLBall 3 X ∧ X ⊆ interior W ∧
      Disjoint (interior P) X ∧ W = P ∪ X ∪ Ts ∪ Tb ∧ frontier W = Lb ∪ Bb ∧
      frontier X = Ls ∪ Bs ∧ X ∪ Ts = Ys ∧ Disjoint Tb (interior Yb) := by
  have hdim : Module.finrank ℝ E3 = 2 + 1 := by simp
  have hPc : IsClosed P := hP.isPolyhedron.isClosed
  have hYsc : IsClosed Ys := hYs.isPolyhedron.isClosed
  have hYbc : IsClosed Yb := hYb.isPolyhedron.isClosed
  have hTsc : IsClosed Ts := hTs.isPolyhedron.isClosed
  have hTbc : IsClosed Tb := hTb.isPolyhedron.isClosed
  have hPreg : closure (interior P) = P := hP.closure_interior_of_finrank hdim
  have hTsreg : closure (interior Ts) = Ts := hTs.closure_interior_of_finrank hdim
  have hTbreg : closure (interior Tb) = Tb := hTb.closure_interior_of_finrank hdim
  have hEsP : Es ⊆ P := fun z hz => hPc.frontier_subset (hE ▸ Or.inl hz)
  have hEbP : Eb ⊆ P := fun z hz => hPc.frontier_subset (hE ▸ Or.inr hz)
  have hJD : J ⊆ D := fun z hz => (hDP ▸ hz : z ∈ D ∩ P).1
  have hTsYs : Ts ⊆ Ys := by
    rw [← hTsreg]
    exact closure_minimal ((hsideS hPs).trans interior_subset) hYsc
  obtain ⟨Ws, hWs, hWsf, -⟩ := hSs.exists_isPLBall_frontier_eq
  have hWsc : IsClosed Ws := hWs.isPolyhedron.isClosed
  have hLsTs : Ls ⊆ Ts := fun z hz => hTsc.frontier_subset (hTsf ▸ Or.inr hz)
  have hWsYs : Ws ⊆ Ys := by
    refine hYs.subset_of_isCompact_frontier_subset hWs.isPolyhedron.isCompact ?_
    rw [hWsf]
    refine union_subset (hLsTs.trans hTsYs) fun z hz => ?_
    exact hYsc.frontier_subset (hYsf ▸ Or.inr (hEsB ▸ Or.inl hz))
  have hnotWs : ∀ z ∈ D ∪ Es, z ∉ Ls ∪ Bs → z ∉ Ws := by
    intro z hz hzS hzW
    have hzi : z ∈ interior Ws := (mem_interior_iff_notMem_frontier hzW).mpr (hWsf ▸ hzS)
    exact (hYsf ▸ hz : z ∈ frontier Ys).2 (interior_mono hWsYs hzi)
  have hDWs : Disjoint D Ws := by
    refine Set.disjoint_left.mpr fun z hzD hzW => hnotWs z (Or.inl hzD) ?_ hzW
    rintro (hzL | hzB)
    · exact Set.disjoint_left.mp hLsD hzL hzD
    · have hzJ : z ∈ J := hDP ▸ ⟨hzD, hEsP (hEsB ▸ Or.inl hzB)⟩
      exact Set.disjoint_left.mp hBsJ hzB hzJ
  have hAsWs : As ∩ Ws ⊆ Cs := by
    rintro z ⟨hzA, hzW⟩
    by_contra hzC
    refine hnotWs z (Or.inr (hEsB ▸ Or.inr hzA)) ?_ hzW
    rintro (hzL | hzB)
    · exact hzC (hLPs ▸ ⟨hzL, hEsP (hEsB ▸ Or.inr hzA)⟩)
    · exact hzC (hBAs ▸ ⟨hzB, hzA⟩)
  obtain ⟨p, hp⟩ := hJne
  have hpWs : p ∉ Ws := fun h => Set.disjoint_left.mp hDWs (hJD hp) h
  have hintTsWs : Disjoint (interior Ts) Ws := by
    have hTconn := (hTs.isConnected_interior_of_finrank hdim).isPreconnected
    have hdisj : Disjoint (interior Ts) (frontier Ws) := by
      rw [hWsf]
      refine Set.disjoint_left.mpr fun z hzi hz => ?_
      rcases hz with hzL | hzB
      · exact (hTsf ▸ Or.inr hzL : z ∈ frontier Ts).2 hzi
      · have hzA : z ∈ As := hTPs ▸ ⟨interior_subset hzi, hEsP (hEsB ▸ Or.inl hzB)⟩
        exact (hTsf ▸ Or.inl (Or.inr hzA) : z ∈ frontier Ts).2 hzi
    rcases subset_interior_or_subset_compl_of_disjoint_frontier hWsc hTconn hdisj with h | h
    · exfalso
      have hpc : p ∈ closure (interior Ts) := by
        rw [hTsreg]
        exact hTsc.frontier_subset (hTsf ▸ Or.inl (Or.inl (hJD hp)))
      obtain ⟨z, hz, hzi⟩ := mem_closure_iff.mp hpc Wsᶜ hWsc.isOpen_compl hpWs
      exact hz (interior_subset (h hzi))
    · exact Set.disjoint_left.mpr fun z hz hzW => h hz hzW
  have hTsWs : Ts ∩ Ws = Ls := by
    apply Subset.antisymm
    · rintro z ⟨hzT, hzW⟩
      by_cases hzi : z ∈ interior Ts
      · exact absurd hzW (Set.disjoint_left.mp hintTsWs hzi)
      · have hzf : z ∈ frontier Ts := ⟨subset_closure hzT, hzi⟩
        rw [hTsf] at hzf
        rcases hzf with (hzD | hzA) | hzL
        · exact absurd hzW (Set.disjoint_left.mp hDWs hzD)
        · exact (hLBs ▸ (hAsWs ⟨hzA, hzW⟩) : z ∈ Ls ∩ Bs).1
        · exact hzL
    · exact fun z hz => ⟨hLsTs hz, hWsc.frontier_subset (hWsf ▸ Or.inl hz)⟩
  have hWsTs : IsPLBall 3 (Ws ∪ Ts) := by
    refine isPLBall_union_of_inter_isPLBall_two hWs hTs ?_ ?_ ?_
    · rw [inter_comm, hTsWs]
      exact hLs
    · rw [inter_comm, hTsWs, hWsf]
      exact subset_union_left
    · rw [inter_comm, hTsWs, hTsf]
      exact subset_union_right
  have hYsWT : Ys = Ws ∪ Ts := by
    apply Subset.antisymm
    · refine hWsTs.subset_of_isCompact_frontier_subset hYs.isPolyhedron.isCompact ?_
      rw [hYsf, hEsB]
      rintro z (hzD | hzB | hzA)
      · exact Or.inr (hTsc.frontier_subset (hTsf ▸ Or.inl (Or.inl hzD)))
      · exact Or.inl (hWsc.frontier_subset (hWsf ▸ Or.inr hzB))
      · exact Or.inr (hTsc.frontier_subset (hTsf ▸ Or.inl (Or.inr hzA)))
    · exact union_subset hWsYs hTsYs
  have hPYb : interior P ⊆ Yb := fun z hz => hPYs ▸ Or.inl (interior_subset hz)
  have hintTb := hsideB hPYb
  have hLbTb : Lb ⊆ Tb := fun z hz => hTbc.frontier_subset (hTbf ▸ Or.inr hz)
  have hLbYb : Lb ∩ Yb ⊆ Cb := by
    rintro z ⟨hzL, hzY⟩
    by_contra hzC
    have hzP : z ∉ P := fun hzP => hzC (hLPb ▸ ⟨hzL, hzP⟩)
    have hzfr : z ∉ frontier Yb := by
      rw [hYbf]
      rintro (hzD | hzE)
      · exact Set.disjoint_left.mp hLbD hzL hzD
      · exact hzP (hEbP hzE)
    have hzi : z ∈ interior Yb := (mem_interior_iff_notMem_frontier hzY).mpr hzfr
    have hzc : z ∈ closure (interior Tb) := by
      rw [hTbreg]
      exact hLbTb hzL
    obtain ⟨w, hwY, hwT⟩ := mem_closure_iff.mp hzc _ isOpen_interior hzi
    exact Set.disjoint_left.mp hintTb hwT (interior_subset hwY)
  have hCbAb : Cb ⊆ Ab := fun z hz => (hBAb ▸ hz : z ∈ Bb ∩ Ab).2
  have hYbTb : Yb ∩ Tb = D ∪ Ab := by
    apply Subset.antisymm
    · rintro z ⟨hzY, hzT⟩
      by_cases hzi : z ∈ interior Tb
      · exact absurd hzY (Set.disjoint_left.mp hintTb hzi)
      · have hzf : z ∈ frontier Tb := ⟨subset_closure hzT, hzi⟩
        rw [hTbf] at hzf
        rcases hzf with hz | hzL
        · exact hz
        · exact Or.inr (hCbAb (hLbYb ⟨hzL, hzY⟩))
    · rintro z (hzD | hzA)
      · exact ⟨hYbc.frontier_subset (hYbf ▸ Or.inl hzD),
          hTbc.frontier_subset (hTbf ▸ Or.inl (Or.inl hzD))⟩
      · exact ⟨hYbc.frontier_subset (hYbf ▸ Or.inr (hEbB ▸ Or.inr hzA)),
          hTbc.frontier_subset (hTbf ▸ Or.inl (Or.inr hzA))⟩
  have hYT : IsPLBall 3 (Yb ∪ Tb) := by
    refine isPLBall_union_of_inter_isPLBall_two hYb hTb (hYbTb ▸ hDAb) ?_ ?_
    · rw [hYbTb, hYbf, hEbB]
      exact union_subset_union_right _ subset_union_right
    · rw [hYbTb, hTbf]
      exact subset_union_left
  obtain ⟨Wb, hWb, hWbf, -⟩ := hSb.exists_isPLBall_frontier_eq
  have hWbc : IsClosed Wb := hWb.isPolyhedron.isClosed
  have hWbsub : Wb ⊆ Yb ∪ Tb := by
    refine hYT.subset_of_isCompact_frontier_subset hWb.isPolyhedron.isCompact ?_
    rw [hWbf]
    rintro z (hzL | hzB)
    · exact Or.inr (hLbTb hzL)
    · exact Or.inl (hYbc.frontier_subset (hYbf ▸ Or.inr (hEbB ▸ Or.inl hzB)))
  have hBbTb : Bb ∩ Tb ⊆ Cb := by
    rintro z ⟨hzB, hzT⟩
    have hzA : z ∈ Ab := hTPb ▸ ⟨hzT, hEbP (hEbB ▸ Or.inl hzB)⟩
    exact hBAb ▸ ⟨hzB, hzA⟩
  have hnotint : ∀ z ∈ Bb, z ∉ Cb → z ∉ interior (Yb ∪ Tb) := by
    intro z hzB hzC hzi
    have hzT : z ∉ Tb := fun h => hzC (hBbTb ⟨hzB, h⟩)
    have hzfr : z ∈ frontier Yb := hYbf ▸ Or.inr (hEbB ▸ Or.inl hzB)
    refine hzfr.2 (mem_interior.mpr ⟨interior (Yb ∪ Tb) ∩ Tbᶜ, ?_,
      isOpen_interior.inter hTbc.isOpen_compl, hzi, hzT⟩)
    rintro w ⟨hw, hwT⟩
    rcases interior_subset hw with h | h
    · exact h
    · exact absurd h hwT
  have hCbint : ∀ z ∈ Cb, z ∉ interior (Yb ∪ Tb) := by
    intro z hzC hzi
    have hzc : z ∈ closure (Bb \ qBb '' stdSimplexBoundary 2) :=
      mem_closure_sdiff_image_stdSimplexBoundary hqBb (hqBbC ▸ hzC)
    rw [hqBbC] at hzc
    obtain ⟨w, hwi, hwB⟩ := mem_closure_iff.mp hzc _ isOpen_interior hzi
    exact hnotint w hwB.1 hwB.2 hwi
  have hdisjW : Disjoint (interior (Yb ∪ Tb)) (frontier Wb) := by
    rw [hWbf]
    refine Set.disjoint_left.mpr fun z hzi hz => ?_
    by_cases hzC : z ∈ Cb
    · exact hCbint z hzC hzi
    rcases hz with hzL | hzB
    · have hzY : z ∉ Yb := fun h => hzC (hLbYb ⟨hzL, h⟩)
      have hzfr : z ∈ frontier Tb := hTbf ▸ Or.inr hzL
      refine hzfr.2 (mem_interior.mpr ⟨interior (Yb ∪ Tb) ∩ Ybᶜ, ?_,
        isOpen_interior.inter hYbc.isOpen_compl, hzi, hzY⟩)
      rintro w ⟨hw, hwY⟩
      rcases interior_subset hw with h | h
      · exact absurd h hwY
      · exact h
    · exact hnotint z hzB hzC hzi
  have hWbeq : Wb = Yb ∪ Tb := by
    refine Subset.antisymm hWbsub (hYT.subset_of_disjoint_interior_frontier hWbc hdisjW ?_)
    obtain ⟨w, hw⟩ := hWb.interior_nonempty
    exact ⟨w, interior_mono hWbsub hw, interior_subset hw⟩
  have hYsEb : Ys ∩ Eb ⊆ J := by
    rintro z ⟨hzY, hzE⟩
    by_contra hzJ
    have hzfr : z ∉ frontier Ys := by
      rw [hYsf]
      rintro (hzD | hzEs)
      · exact hzJ (hDP ▸ ⟨hzD, hEbP hzE⟩)
      · exact hzJ (hEsb ▸ ⟨hzEs, hzE⟩)
    have hzi : z ∈ interior Ys := (mem_interior_iff_notMem_frontier hzY).mpr hzfr
    have hzc : z ∈ closure (interior P) := by
      rw [hPreg]
      exact hEbP hzE
    obtain ⟨w, hwY, hwP⟩ := mem_closure_iff.mp hzc _ isOpen_interior hzi
    exact Set.disjoint_left.mp hPs hwP (interior_subset hwY)
  have hXW : Ws ⊆ interior Wb := by
    intro z hz
    have hzYb : z ∈ Yb := hPYs ▸ Or.inr (hWsYs hz)
    have hzW : z ∈ Wb := hWbeq ▸ Or.inl hzYb
    refine (mem_interior_iff_notMem_frontier hzW).mpr ?_
    rw [hWbf]
    rintro (hzL | hzB)
    · have hzC : z ∈ Cb := hLbYb ⟨hzL, hzYb⟩
      have hzBb : z ∈ Bb := (hLBb ▸ hzC : z ∈ Lb ∩ Bb).2
      exact Set.disjoint_left.mp hBbJ hzBb (hYsEb ⟨hWsYs hz, hEbB ▸ Or.inl hzBb⟩)
    · exact Set.disjoint_left.mp hBbJ hzB (hYsEb ⟨hWsYs hz, hEbB ▸ Or.inl hzB⟩)
  have hTbYb : Disjoint Tb (interior Yb) := by
    refine Set.disjoint_left.mpr fun z hzT hzY => ?_
    by_cases hzi : z ∈ interior Tb
    · exact Set.disjoint_left.mp hintTb hzi (interior_subset hzY)
    · have hzf : z ∈ frontier Tb := ⟨subset_closure hzT, hzi⟩
      have hzfrY : z ∉ frontier Yb := fun h => h.2 hzY
      rw [hTbf] at hzf
      rcases hzf with (hzD | hzA) | hzL
      · exact hzfrY (hYbf ▸ Or.inl hzD)
      · exact hzfrY (hYbf ▸ Or.inr (hEbB ▸ Or.inr hzA))
      · have hzC := hLbYb ⟨hzL, interior_subset hzY⟩
        exact hzfrY (hYbf ▸ Or.inr (hEbB ▸ Or.inl (hLBb ▸ hzC : z ∈ Lb ∩ Bb).2))
  refine ⟨Wb, Ws, hWb, hWs, hXW, hPs.mono_right hWsYs, ?_, hWbf, hWsf, hYsWT.symm, hTbYb⟩
  rw [hWbeq, ← hPYs, hYsWT, ← union_assoc]

theorem exists_compressionShell {P V D F O : Set E3} {q : (Fin 3 → ℝ) → E3}
    (hP : IsPLBall 3 P) (hV : IsPLBall 3 V) (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDV : D ⊆ frontier V) (hDP : D ∩ P = q '' stdSimplexBoundary 2)
    (hcross : ∀ p ∈ q '' stdSimplexBoundary 2, HasPLCrossingAt (frontier V) (frontier P) p)
    (hF : IsClosed F) (hFD : Disjoint F D) (hO : IsOpen O) (hDO : D ⊆ O) :
    ∃ (W X Ein Eout Bin Bout Ain Aout Lin Lout Tin Tout : Set E3),
      IsPLBall 3 W ∧ IsPLBall 3 X ∧ X ⊆ interior W ∧ Disjoint (interior P) X ∧
      W = P ∪ X ∪ Tin ∪ Tout ∧ frontier W = Lout ∪ Bout ∧ frontier X = Lin ∪ Bin ∧
      Ein ∪ Eout = frontier P ∧ Ein ∩ Eout = q '' stdSimplexBoundary 2 ∧
      Ein = Bin ∪ Ain ∧ Eout = Bout ∪ Aout ∧ Bin ∩ Ain ⊆ Lin ∧ Bout ∩ Aout ⊆ Lout ∧
      Disjoint Bin (q '' stdSimplexBoundary 2) ∧ Disjoint Bout (q '' stdSimplexBoundary 2) ∧
      IsClosed Ein ∧ IsClosed Eout ∧ IsClosed Ain ∧ IsClosed Aout ∧ IsClosed Lin ∧
      IsClosed Lout ∧ IsClosed Bin ∧ IsClosed Bout ∧ Ain ∪ Aout ∪ Lin ∪ Lout ∪ Tin ∪ Tout ⊆ O ∧
      (Ain ∪ Aout) ∩ (frontier V ∪ F) ⊆ q '' stdSimplexBoundary 2 ∧
      Disjoint (Lin ∪ Lout) (frontier V ∪ F) ∧ Lin ∩ P ⊆ Bin ∧ Lout ∩ P ⊆ Bout ∧
      IsPLBall 3 (X ∪ Tin) ∧ frontier (X ∪ Tin) = D ∪ Ein ∧
      ∃ (R Lr : Set E3) (g : E3 → E3), IsOpen R ∧ R ⊆ O ∧ Lr ⊆ O ∧
        Tout ⊆ R ∪ (D ∪ Aout) ∧ closure R ⊆ R ∪ (D ∪ Aout) ∪ Lr ∧ ContinuousOn g (R ∪ Lr) ∧
        (∀ y ∈ Lr, g y = y) ∧ MapsTo g R R ∧ (∀ y ∈ R, g y ∉ Tout) ∧ Disjoint R P ∧
        Disjoint R (frontier V ∪ F) ∧ (R ⊆ V ∨ Disjoint R V) ∧ Disjoint R (X ∪ Tin) ∧
        Disjoint (closure R) (interior (X ∪ Tin)) ∧
      ∃ (R' Lr' : Set E3) (g' : E3 → E3), IsOpen R' ∧ R' ⊆ O ∧ Lr' ⊆ O ∧
        Tin ⊆ R' ∪ (D ∪ Ain) ∧ closure R' ⊆ R' ∪ (D ∪ Ain) ∪ Lr' ∧ ContinuousOn g' (R' ∪ Lr') ∧
        (∀ y ∈ Lr', g' y = y) ∧ MapsTo g' R' R' ∧ (∀ y ∈ R', g' y ∉ Tin) ∧ Disjoint R' P ∧
        Disjoint R' (frontier V ∪ F) ∧ (R' ⊆ V ∨ Disjoint R' V) ∧ R' ⊆ interior (X ∪ Tin) ∧
        Disjoint Tout (interior (X ∪ Tin)) ∧ IsPLBall 3 Tout ∧ frontier Tout = D ∪ Aout ∪ Lout ∧
        Tout ∩ P = Aout ∧ Lin ⊆ Tin := by
  classical
  set J := q '' stdSimplexBoundary 2 with hJdef
  have hJD : J ⊆ D := (image_mono fun _ hx => by exact hx.1).trans hq.image_eq.subset
  have hJsph : IsPLSphere 1 J := hq.isPLSphere_image_stdSimplexBoundary (n := 1)
  have hPc : IsClosed P := hP.isPolyhedron.isClosed
  have hDc : IsClosed D := (IsPLBall.isPolyhedron ⟨q, hq⟩).isClosed
  have hJS : J ⊆ frontier P := by
    intro p hp
    have hpP : p ∈ P := (hDP ▸ hp : p ∈ D ∩ P).2
    refine ⟨subset_closure hpP, fun hpi => ?_⟩
    have hpc := mem_closure_sdiff_image_stdSimplexBoundary hq hp
    obtain ⟨z, hzi, hzD, hzJ⟩ := mem_closure_iff.mp hpc _ isOpen_interior hpi
    exact hzJ (hDP.subset ⟨hzD, interior_subset hzi⟩)
  obtain ⟨E₁, E₂, q₁, q₂, hq₁, hq₂, hq₁J, hq₂J, hEu, hEi⟩ :=
    exists_isPLBall_pair_of_isPLSphere_two hP.isPLSphere_frontier hJsph hJS
  have hE₁c : IsClosed E₁ := (IsPLBall.isPolyhedron ⟨q₁, hq₁⟩).isClosed
  have hE₂c : IsClosed E₂ := (IsPLBall.isPolyhedron ⟨q₂, hq₂⟩).isClosed
  obtain ⟨L₁, B₁, A₁, C₁, T₁, ε₁, hL₁, hDA₁, hS₁, hT₁, hT₁f, hE₁B, hLB₁, hBA₁, hLP₁,
    ⟨qB₁, hqB₁, hqB₁C⟩, hB₁J, hL₁D, hTP₁, hT₁O, hA₁VF, hL₁VF, -, -, -, hside₁, R₁, Lr₁, g₁,
    hR₁o, hR₁O, hLr₁O, hT₁R, hclR₁, hg₁c, hg₁Lr, hg₁R, hg₁T, hR₁P, hR₁VF, hR₁V, hR₁Y⟩ :=
    exists_compressionSide hP hV hq hDV hDP hcross hq₁ hq₁J hq₂ hq₂J hEu hEi hF hFD hO hDO
  obtain ⟨L₂, B₂, A₂, C₂, T₂, ε₂, hL₂, hDA₂, hS₂, hT₂, hT₂f, hE₂B, hLB₂, hBA₂, hLP₂,
    ⟨qB₂, hqB₂, hqB₂C⟩, hB₂J, hL₂D, hTP₂, hT₂O, hA₂VF, hL₂VF, -, -, -, hside₂, R₂, Lr₂, g₂,
    hR₂o, hR₂O, hLr₂O, hT₂R, hclR₂, hg₂c, hg₂Lr, hg₂R, hg₂T, hR₂P, hR₂VF, hR₂V, hR₂Y⟩ :=
    exists_compressionSide hP hV hq hDV hDP hcross hq₂ hq₂J hq₁ hq₁J
      (by rw [union_comm]; exact hEu) (by rw [inter_comm]; exact hEi) hF hFD hO hDO
  have hDE : ∀ (Ei : Set E3) (qi : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn qi (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Ei → qi '' stdSimplexBoundary 2 = J →
      Ei ⊆ frontier P → D ∩ Ei = J := by
    intro Ei qi hqi hqiJ hEi
    apply Subset.antisymm
    · exact fun z hz => hDP ▸ ⟨hz.1, hPc.frontier_subset (hEi hz.2)⟩
    · intro z hz
      refine ⟨hJD hz, ?_⟩
      rw [← hqiJ] at hz
      exact hqi.image_eq.subset (image_mono (fun _ hx => by exact hx.1) hz)
  have hE₁S : E₁ ⊆ frontier P := hEu ▸ subset_union_left
  have hE₂S : E₂ ⊆ frontier P := hEu ▸ subset_union_right
  have hZ₁ : IsPLSphere 2 (D ∪ E₁) :=
    isPLSphere_union_of_inter_eq_image_stdSimplexBoundary hq hq₁ (hDE E₁ q₁ hq₁ hq₁J hE₁S)
      hq₁J
  have hZ₂ : IsPLSphere 2 (D ∪ E₂) :=
    isPLSphere_union_of_inter_eq_image_stdSimplexBoundary hq hq₂ (hDE E₂ q₂ hq₂ hq₂J hE₂S)
      hq₂J
  obtain ⟨Y₁, hY₁, hY₁f, -⟩ := hZ₁.exists_isPLBall_frontier_eq
  obtain ⟨Y₂, hY₂, hY₂f, -⟩ := hZ₂.exists_isPLBall_frontier_eq
  obtain ⟨p, hp⟩ := hJsph.nonempty
  have hE₁J : (E₁ \ J).Nonempty := by
    have h := mem_closure_sdiff_image_stdSimplexBoundary hq₁ (hq₁J ▸ hp)
    rw [hq₁J] at h
    exact closure_nonempty_iff.mp ⟨p, h⟩
  have hT₁c : IsClosed T₁ := hT₁.isPolyhedron.isClosed
  have hT₂c : IsClosed T₂ := hT₂.isPolyhedron.isClosed
  have hA₁T : A₁ ⊆ T₁ := fun z hz => (hTP₁ ▸ hz : z ∈ T₁ ∩ P).1
  have hA₂T : A₂ ⊆ T₂ := fun z hz => (hTP₂ ▸ hz : z ∈ T₂ ∩ P).1
  have hL₁T : L₁ ⊆ T₁ := fun z hz => hT₁c.frontier_subset (hT₁f ▸ Or.inr hz)
  have hL₂T : L₂ ⊆ T₂ := fun z hz => hT₂c.frontier_subset (hT₂f ▸ Or.inr hz)
  have hA₁O : A₁ ⊆ O := hA₁T.trans hT₁O
  have hA₂O : A₂ ⊆ O := hA₂T.trans hT₂O
  have hL₁O : L₁ ⊆ O := hL₁T.trans hT₁O
  have hL₂O : L₂ ⊆ O := hL₂T.trans hT₂O
  have hAVF : (A₁ ∪ A₂) ∩ (frontier V ∪ F) ⊆ J := by
    rintro z ⟨hz | hz, hzVF⟩
    · exact hA₁VF ⟨hz, hzVF⟩
    · exact hA₂VF ⟨hz, hzVF⟩
  have hLVF : Disjoint (L₁ ∪ L₂) (frontier V ∪ F) := disjoint_union_left.mpr ⟨hL₁VF, hL₂VF⟩
  have hBAL₁ : B₁ ∩ A₁ ⊆ L₁ := by
    rw [hBA₁, ← hLB₁]
    exact inter_subset_left
  have hBAL₂ : B₂ ∩ A₂ ⊆ L₂ := by
    rw [hBA₂, ← hLB₂]
    exact inter_subset_left
  have hLPB₁ : L₁ ∩ P ⊆ B₁ := by
    rw [hLP₁, ← hLB₁]
    exact inter_subset_right
  have hLPB₂ : L₂ ∩ P ⊆ B₂ := by
    rw [hLP₂, ← hLB₂]
    exact inter_subset_right
  have hA₁c : IsClosed A₁ := hTP₁ ▸ hT₁c.inter hPc
  have hA₂c : IsClosed A₂ := hTP₂ ▸ hT₂c.inter hPc
  have hL₁c : IsClosed L₁ := hL₁.isPolyhedron.isClosed
  have hL₂c : IsClosed L₂ := hL₂.isPolyhedron.isClosed
  have hB₁c : IsClosed B₁ := (IsPLBall.isPolyhedron ⟨qB₁, hqB₁⟩).isClosed
  have hB₂c : IsClosed B₂ := (IsPLBall.isPolyhedron ⟨qB₂, hqB₂⟩).isClosed
  have hVside : ∀ (R : Set E3) (ε : ℝ), (∀ y ∈ R, y ∈ V ↔ ε = -1) → R ⊆ V ∨ Disjoint R V := by
    intro R ε h
    by_cases hε : ε = -1
    · exact Or.inl fun y hy => (h y hy).mpr hε
    · exact Or.inr (Set.disjoint_left.mpr fun y hy hyV => hε ((h y hy).mp hyV))
  rcases union_eq_and_disjoint_or_of_theta hP hY₁ hY₂ hEu hEi hDP hY₁f hY₂f hE₁c hE₂c hDc
    hE₁J with ⟨hPY, hPs⟩ | ⟨hPY, hPs⟩
  · obtain ⟨W, X, hW, hX, hXW, hPX, hWeq, hWf, hXf, hXT, hTbY⟩ :=
      exists_shell_of_pocket hP hY₁ hY₂ hY₁f hY₂f hPY hPs hEu hEi hDP ⟨p, hp⟩ hL₁ hS₁ hT₁
        hT₁f hE₁B hLB₁ hBA₁ hLP₁ hB₁J hL₁D hTP₁ (hside₁ Y₁ hY₁ hY₁f).1 hDA₂ hS₂ hT₂ hT₂f
        hE₂B hLB₂ hBA₂ hLP₂ hqB₂ hqB₂C hB₂J hL₂D hTP₂ (hside₂ Y₂ hY₂ hY₂f).2
    have hRY : Disjoint R₂ Y₂ :=
      (hR₂Y Y₂ hY₂ hY₂f).2 fun z hz => hPY.subset (Or.inl (interior_subset hz))
    have hR'Y : R₁ ⊆ interior (X ∪ T₁) := by
      rw [hXT]
      exact (hR₁Y Y₁ hY₁ hY₁f).1 hPs
    have hYsub : X ∪ T₁ ⊆ Y₂ := by
      rw [hXT]
      exact subset_union_right.trans hPY.subset
    have hcl : Disjoint (closure R₂) (interior (X ∪ T₁)) :=
      ((hRY.mono_right interior_subset).closure_left isOpen_interior).mono_right
        (interior_mono hYsub)
    refine ⟨W, X, E₁, E₂, B₁, B₂, A₁, A₂, L₁, L₂, T₁, T₂, hW, hX, hXW, hPX, hWeq, hWf, hXf,
      hEu, hEi, hE₁B, hE₂B, hBAL₁, hBAL₂, hB₁J, hB₂J, hE₁c, hE₂c, hA₁c, hA₂c, hL₁c, hL₂c,
      hB₁c, hB₂c,
      union_subset (union_subset (union_subset (union_subset (union_subset hA₁O hA₂O) hL₁O) hL₂O)
        hT₁O) hT₂O, hAVF, hLVF, hLPB₁, hLPB₂, by rw [hXT]; exact hY₁, by rw [hXT, hY₁f],
      R₂, Lr₂, g₂, hR₂o, hR₂O, hLr₂O, hT₂R, hclR₂, hg₂c, hg₂Lr, hg₂R, hg₂T, hR₂P, hR₂VF,
      hVside R₂ ε₂ hR₂V, hRY.mono_right hYsub, hcl, R₁, Lr₁, g₁, hR₁o, hR₁O, hLr₁O, hT₁R, hclR₁,
      hg₁c, hg₁Lr, hg₁R, hg₁T, hR₁P, hR₁VF, hVside R₁ ε₁ hR₁V, hR'Y,
      hTbY.mono_right (interior_mono hYsub), hT₂, hT₂f, hTP₂, hL₁T⟩
  · obtain ⟨W, X, hW, hX, hXW, hPX, hWeq, hWf, hXf, hXT, hTbY⟩ :=
      exists_shell_of_pocket hP hY₂ hY₁ hY₂f hY₁f hPY hPs (by rw [union_comm]; exact hEu)
        (by rw [inter_comm]; exact hEi) hDP ⟨p, hp⟩ hL₂ hS₂ hT₂ hT₂f hE₂B hLB₂ hBA₂ hLP₂
        hB₂J hL₂D hTP₂ (hside₂ Y₂ hY₂ hY₂f).1 hDA₁ hS₁ hT₁ hT₁f hE₁B hLB₁ hBA₁ hLP₁ hqB₁
        hqB₁C hB₁J hL₁D hTP₁ (hside₁ Y₁ hY₁ hY₁f).2
    have hRY : Disjoint R₁ Y₁ :=
      (hR₁Y Y₁ hY₁ hY₁f).2 fun z hz => hPY.subset (Or.inl (interior_subset hz))
    have hR'Y : R₂ ⊆ interior (X ∪ T₂) := by
      rw [hXT]
      exact (hR₂Y Y₂ hY₂ hY₂f).1 hPs
    have hYsub : X ∪ T₂ ⊆ Y₁ := by
      rw [hXT]
      exact subset_union_right.trans hPY.subset
    have hcl : Disjoint (closure R₁) (interior (X ∪ T₂)) :=
      ((hRY.mono_right interior_subset).closure_left isOpen_interior).mono_right
        (interior_mono hYsub)
    refine ⟨W, X, E₂, E₁, B₂, B₁, A₂, A₁, L₂, L₁, T₂, T₁, hW, hX, hXW, hPX, hWeq, hWf, hXf,
      by rw [union_comm]; exact hEu, by rw [inter_comm]; exact hEi, hE₂B, hE₁B, hBAL₂, hBAL₁,
      hB₂J, hB₁J, hE₂c, hE₁c, hA₂c, hA₁c, hL₂c, hL₁c, hB₂c, hB₁c,
      union_subset (union_subset (union_subset (union_subset (union_subset hA₂O hA₁O) hL₂O) hL₁O)
        hT₂O) hT₁O, ?_, ?_, hLPB₂, hLPB₁, by rw [hXT]; exact hY₂, by rw [hXT, hY₂f],
      R₁, Lr₁, g₁, hR₁o, hR₁O, hLr₁O, hT₁R, hclR₁, hg₁c, hg₁Lr, hg₁R, hg₁T, hR₁P, hR₁VF,
      hVside R₁ ε₁ hR₁V, hRY.mono_right hYsub, hcl, R₂, Lr₂, g₂, hR₂o, hR₂O, hLr₂O, hT₂R, hclR₂,
      hg₂c, hg₂Lr, hg₂R, hg₂T, hR₂P, hR₂VF, hVside R₂ ε₂ hR₂V, hR'Y,
      hTbY.mono_right (interior_mono hYsub), hT₁, hT₁f, hTP₁, hL₂T⟩
    · rw [union_comm]
      exact hAVF
    · rw [union_comm]
      exact hLVF

end DifferentialGeometry.Topology.PiecewiseLinear
