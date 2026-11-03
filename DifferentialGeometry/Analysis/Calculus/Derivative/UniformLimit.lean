module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section

open Filter
open Asymptotics
open scoped Topology

namespace ContinuousMap

variable {X F ι : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasDerivAt_comp_of_tendsto {l : Filter ι} [NeBot l]
    {f g : ι → C(X, F)} {u v : C(X, F)} {q : ℝ → X}
    (hf : Tendsto f l (𝓝 u)) (hg : Tendsto g l (𝓝 v))
    (hd : ∀ᶠ i in l, ∀ x : ℝ, HasDerivAt (fun t => f i (q t)) (g i (q x)) x)
    (x : ℝ) : HasDerivAt (fun t => u (q t)) (v (q x)) x := by
  apply hasDerivAt_of_tendstoUniformly
    ((tendsto_iff_tendstoUniformly.mp hg).comp q) hd
  intro t
  exact (tendsto_iff_tendstoUniformly.mp hf).tendsto_at (q t)

end ContinuousMap

namespace DifferentialGeometry.Analysis

theorem hasDerivWithinAt_of_tendsto_of_tendstoUniformlyOn_deriv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set ℝ} (hs : Convex ℝ s) {t : ℝ} (ht : t ∈ s)
    {f f' : ℕ → ℝ → F} {g h : ℝ → F}
    (hderiv : ∃ k0, ∀ k ≥ k0, ∀ u ∈ s, HasDerivWithinAt (f k) (f' k u) s u)
    (hfg : ∀ u ∈ s, Tendsto (fun k => f k u) atTop (𝓝 (g u)))
    (huniform : ∀ ε > 0, ∃ k0, ∀ k ≥ k0, ∀ u ∈ s, ‖f' k u - h u‖ < ε) :
    HasDerivWithinAt g (h t) s t := by
  obtain ⟨kd, hkd⟩ := hderiv
  rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  have hc4 : (0 : ℝ) < c / 4 := by positivity
  obtain ⟨ku, hku⟩ := huniform (c / 4) hc4
  let N : ℕ := max kd ku
  have hNderiv : ∀ u ∈ s, HasDerivWithinAt (f N) (f' N u) s u :=
    fun u hu => hkd N (le_max_left _ _) u hu
  have hNunif : ∀ u ∈ s, ‖f' N u - h u‖ < c / 4 :=
    fun u hu => hku N (le_max_right _ _) u hu
  have hA : ∀ u ∈ s, ‖f N u - g u - (f N t - g t)‖ ≤ 2 * (c / 4) * ‖u - t‖ := by
    intro u hu
    have hAm : ∀ m ≥ N,
        ‖f N u - f m u - (f N t - f m t)‖ ≤ 2 * (c / 4) * ‖u - t‖ := by
      intro m hm
      have hφ : ∀ r ∈ s, HasDerivWithinAt (fun r' => f N r' - f m r')
          (f' N r - f' m r) s r :=
        fun r hr => (hNderiv r hr).sub (hkd m (le_trans (le_max_left _ _) hm) r hr)
      have hbound : ∀ r ∈ s, ‖f' N r - f' m r‖ ≤ 2 * (c / 4) := by
        intro r hr
        have h1 := hNunif r hr
        have h2 := hku m (le_trans (le_max_right _ _) hm) r hr
        calc ‖f' N r - f' m r‖
            = ‖(f' N r - h r) - (f' m r - h r)‖ := by congr 1; abel
          _ ≤ ‖f' N r - h r‖ + ‖f' m r - h r‖ := norm_sub_le _ _
          _ ≤ c / 4 + c / 4 := add_le_add h1.le h2.le
          _ = 2 * (c / 4) := by ring
      have hmvt := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbound ht hu
      simpa only [Real.norm_eq_abs] using hmvt
    have hlim : Tendsto (fun m => ‖f N u - f m u - (f N t - f m t)‖)
        atTop (𝓝 ‖f N u - g u - (f N t - g t)‖) :=
      (((tendsto_const_nhds.sub (hfg u hu)).sub
        (tendsto_const_nhds.sub (hfg t ht)))).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact hAm m hm
  have hB := hNderiv t ht
  rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff] at hB
  have hBev := hB hc4
  have hC : ‖f' N t - h t‖ < c / 4 := hNunif t ht
  filter_upwards [hBev, self_mem_nhdsWithin] with u hu_taylor hu_mem
  have hAu := hA u hu_mem
  have hdecomp : g u - g t - (u - t) • h t
      = -(f N u - g u - (f N t - g t))
        + (f N u - f N t - (u - t) • f' N t)
        + ((u - t) • (f' N t - h t)) := by
    rw [smul_sub]
    abel
  have htri : ‖g u - g t - (u - t) • h t‖
      ≤ ‖f N u - g u - (f N t - g t)‖
        + ‖f N u - f N t - (u - t) • f' N t‖
        + ‖(u - t) • (f' N t - h t)‖ := by
    rw [hdecomp]
    refine le_trans (norm_add_le _ _) ?_
    have habs2 := norm_add_le (-(f N u - g u - (f N t - g t)))
      (f N u - f N t - (u - t) • f' N t)
    rw [norm_neg] at habs2
    linarith
  have hCterm : ‖(u - t) • (f' N t - h t)‖ ≤ ‖u - t‖ * (c / 4) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hC.le (abs_nonneg _)
  have hnn : (0 : ℝ) ≤ ‖u - t‖ := norm_nonneg _
  calc ‖g u - g t - (u - t) • h t‖
      ≤ 2 * (c / 4) * ‖u - t‖ + (c / 4) * ‖u - t‖ + ‖u - t‖ * (c / 4) := by
        linarith
    _ = c * ‖u - t‖ := by ring

end DifferentialGeometry.Analysis
