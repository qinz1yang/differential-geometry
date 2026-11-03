module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Tactic

@[expose] public section

open Set Metric Filter

namespace DifferentialGeometry.Analysis

theorem mapsTo_closedBall_of_norm_le_on_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E → E} {γ : ℝ → E} {x₀ : E} {a L δ : ℝ}
    (hL : 0 ≤ L) (hγ0 : γ 0 = x₀) (hγcont : ContinuousOn γ (Icc 0 δ))
    (hγderiv : ∀ t ∈ Ico 0 δ, HasDerivWithinAt γ (f t (γ t)) (Ici 0) t)
    (hfnorm : ∀ t ∈ Icc 0 δ, ∀ y ∈ closedBall x₀ a, ‖f t y‖ ≤ L)
    (hLδ : L * δ < a) : ∀ s ∈ Icc 0 δ, γ s ∈ closedBall x₀ a := by
  have hdist_continuousOn : ContinuousOn (fun t : ℝ => dist (γ t) x₀) (Icc 0 δ) :=
    continuous_dist.comp_continuousOn (hγcont.prodMk continuousOn_const)
  set g : ℝ → ℝ := fun t => dist (γ t) x₀ - L * t with hg
  have hg_cont : ContinuousOn g (Icc 0 δ) :=
    hdist_continuousOn.sub (continuousOn_const.mul continuousOn_id)
  set S : Set ℝ := {t : ℝ | dist (γ t) x₀ ≤ L * t} with hS
  have hbound_to_openball : ∀ s, s ∈ Ico (0 : ℝ) δ → s ∈ S →
      dist (γ s) x₀ < a := by
    intro s hs hsS
    refine lt_of_le_of_lt hsS ?_
    have hsδ : s ≤ δ := le_of_lt hs.2
    calc L * s ≤ L * δ := by nlinarith [hL]
      _ < a := hLδ
  have hScl : IsClosed (S ∩ Icc (0 : ℝ) δ) := by
    have hpre : IsClosed (Icc (0 : ℝ) δ ∩ g ⁻¹' Iic 0) :=
      hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have heq : Icc (0 : ℝ) δ ∩ g ⁻¹' Iic 0 = S ∩ Icc (0 : ℝ) δ := by
      ext t
      simp only [hS, hg, mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq,
        sub_nonpos]
      tauto
    rwa [heq] at hpre
  have h0S : (0 : ℝ) ∈ S := by
    simp only [hS, mem_ofPred_eq, hγ0, dist_self, mul_zero, le_refl]
  have hgt : ∀ x ∈ S ∩ Ico (0 : ℝ) δ, ∀ y ∈ Ioi x, (S ∩ Ioc x y).Nonempty := by
    rintro x ⟨hxS, hx_mem⟩ y hy
    have hxδ : x < δ := hx_mem.2
    have hx0 : 0 ≤ x := hx_mem.1
    have hopen_x : dist (γ x) x₀ < a := hbound_to_openball x hx_mem hxS
    have hballnbhd : {u : ℝ | dist (γ u) x₀ < a} ∈ nhdsWithin x (Icc (0 : ℝ) δ) := by
      have hcontx : ContinuousWithinAt (fun u : ℝ => dist (γ u) x₀) (Icc 0 δ) x :=
        hdist_continuousOn x ⟨hx0, le_of_lt hxδ⟩
      exact hcontx (isOpen_Iio.mem_nhds hopen_x)
    obtain ⟨ε, hε_pos, hε_sub⟩ : ∃ ε > 0, ∀ u ∈ Icc x (x + ε),
        u ∈ Icc (0 : ℝ) δ ∧ dist (γ u) x₀ ≤ a := by
      rw [mem_nhdsWithin_iff] at hballnbhd
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hballnbhd
      have hm_pos : 0 < min ρ (δ - x) := lt_min hρ_pos (by linarith)
      refine ⟨min ρ (δ - x) / 2, by positivity, fun u hu => ?_⟩
      have hu1 : x ≤ u := hu.1
      have hu2 : u ≤ x + min ρ (δ - x) / 2 := hu.2
      have hux_lt : u - x < min ρ (δ - x) := by
        have : u - x ≤ min ρ (δ - x) / 2 := by linarith
        linarith [hm_pos]
      have hu_le_δ : u ≤ δ := by
        have h1 : u - x < δ - x := lt_of_lt_of_le hux_lt (min_le_right _ _)
        linarith
      have hu_mem : u ∈ Icc (0 : ℝ) δ := ⟨le_trans hx0 hu1, hu_le_δ⟩
      refine ⟨hu_mem, le_of_lt ?_⟩
      have hu_ball : u ∈ ball x ρ := by
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
        exact lt_of_lt_of_le hux_lt (min_le_left _ _)
      have := hρ_sub ⟨hu_ball, hu_mem⟩
      simpa using this
    set z : ℝ := min y (x + ε / 2) with hz
    have hxz : x < z := by
      rw [hz]; exact lt_min hy (by linarith)
    have hzy : z ≤ y := by rw [hz]; exact min_le_left _ _
    have hz_lt : z < x + ε := by
      rw [hz]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hvel : ∀ u ∈ Ico x z, ‖f u (γ u)‖ ≤ L := by
      intro u hu
      have huicc : u ∈ Icc x (x + ε) :=
        ⟨hu.1, le_of_lt (lt_trans hu.2 hz_lt)⟩
      obtain ⟨hu_mem, hu_ball⟩ := hε_sub u huicc
      exact hfnorm u hu_mem (γ u) (by rwa [mem_closedBall])
    have hz_le_δ : z ≤ δ := by
      have hxe : x + ε ≤ δ :=
        (hε_sub (x + ε) ⟨by linarith, le_refl _⟩).1.2
      linarith [hz_lt]
    have hseg : ‖γ z - γ x‖ ≤ L * (z - x) := by
      have hcont_xz : ContinuousOn γ (Icc x z) :=
        hγcont.mono (fun u hu => ⟨le_trans hx0 hu.1, le_trans hu.2 hz_le_δ⟩)
      have hderiv_xz : ∀ u ∈ Ico x z, HasDerivWithinAt γ (f u (γ u)) (Ici u) u := by
        intro u hu
        have hu_mem : u ∈ Ico (0 : ℝ) δ :=
          ⟨le_trans hx0 hu.1, lt_of_lt_of_le hu.2 hz_le_δ⟩
        exact (hγderiv u hu_mem).mono_of_mem_nhdsWithin
          (by
            apply mem_of_superset (self_mem_nhdsWithin)
            intro w hw; exact le_trans (le_trans hx0 hu.1) hw)
      exact norm_image_sub_le_of_norm_deriv_right_le_segment hcont_xz hderiv_xz hvel z
        (right_mem_Icc.2 (le_of_lt hxz))
    refine ⟨z, ?_, hxz, hzy⟩
    simp only [hS, mem_ofPred_eq]
    calc dist (γ z) x₀ ≤ dist (γ z) (γ x) + dist (γ x) x₀ := dist_triangle _ _ _
      _ = ‖γ z - γ x‖ + dist (γ x) x₀ := by rw [dist_eq_norm]
      _ ≤ L * (z - x) + L * x := by gcongr; exact hxS
      _ = L * z := by ring
  have hmain : Icc (0 : ℝ) δ ⊆ S :=
    hScl.Icc_subset_of_forall_exists_gt h0S hgt
  intro s hs
  rw [mem_closedBall]
  rcases eq_or_lt_of_le hs.2 with hsδ | hsδ
  · have hsS : s ∈ S := hmain hs
    refine le_of_lt (lt_of_le_of_lt hsS ?_)
    rw [hsδ]; exact hLδ
  · exact le_of_lt (hbound_to_openball s ⟨hs.1, hsδ⟩ (hmain hs))

end DifferentialGeometry.Analysis
