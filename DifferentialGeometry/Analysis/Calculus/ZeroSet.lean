module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

theorem eventually_eq_zero_iff_coord_eq_of_fderiv_injective {m s : ℕ}
    (F : (Fin m → ℝ) → EuclideanSpace ℝ (Fin s))
    (y₀ : Fin m → ℝ) (hF : ContDiffAt ℝ 1 F y₀) (J : Finset (Fin m))
    (hP : ∀ᶠ y in 𝓝 y₀, (∀ j ∈ J, y j = y₀ j) → F y = 0)
    (hinj : ∀ v : Fin m → ℝ, (∀ j, j ∉ J → v j = 0) → fderiv ℝ F y₀ v = 0 → v = 0) :
    ∀ᶠ y in 𝓝 y₀, F y = 0 ↔ ∀ j ∈ J, y j = y₀ j := by
  classical
  set L := fderiv ℝ F y₀ with hL
  let Q : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    LinearMap.pi (fun j => if j ∈ J then LinearMap.proj j else 0)
  have hQ : ∀ v j, Q v j = if j ∈ J then v j else 0 := by
    intro v j
    by_cases hj : j ∈ J <;> simp [Q, hj]
  let T : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) × (Fin m → ℝ) :=
    (L.toLinearMap ∘ₗ Q).prod (LinearMap.id - Q)
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : L (Q v) = 0 := congrArg Prod.fst hv
    have h2 : v - Q v = 0 := congrArg Prod.snd hv
    have hQv : Q v = 0 := by
      apply hinj
      · intro j hj
        rw [hQ]
        simp [hj]
      · exact h1
    rw [hQv, sub_zero] at h2
    exact h2
  obtain ⟨K, hKpos, hK⟩ := (LinearMap.injective_iff_antilipschitz T).1 hTinj
  have hbound : ∀ w : Fin m → ℝ, (∀ j, j ∉ J → w j = 0) → ‖w‖ ≤ (K : ℝ) * ‖L w‖ := by
    intro w hw
    have hQw : Q w = w := by
      funext j
      rw [hQ]
      by_cases hj : j ∈ J
      · simp [hj]
      · simp [hj, hw j hj]
    have hTw : T w = (L w, 0) := by
      change (L (Q w), w - Q w) = (L w, 0)
      rw [hQw, sub_self]
    have := hK.le_mul_dist w 0
    rw [map_zero, dist_zero_right, dist_zero_right, hTw, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _)] at this
    exact this
  let π : (Fin m → ℝ) → (Fin m → ℝ) := fun y j => if j ∈ J then y₀ j else y j
  have hπcont : Continuous π := by
    refine continuous_pi fun j => ?_
    by_cases hj : j ∈ J
    · simp only [π, hj, ite_true]; exact continuous_const
    · simp only [π, hj, ite_false]; exact continuous_apply j
  have hπ0 : π y₀ = y₀ := by
    funext j; simp only [π]; split_ifs <;> rfl
  have hπP : ∀ y, ∀ j ∈ J, π y j = y₀ j := by
    intro y j hj; simp only [π, hj, ite_true]
  have hstrict := (hF.hasStrictFDerivAt (by norm_num)).isLittleO
  have hc : (0 : ℝ) < 1 / (2 * (K : ℝ)) := by
    have : (0 : ℝ) < K := hKpos
    positivity
  have hest := hstrict.def hc
  have htend : Tendsto (fun y => (y, π y)) (𝓝 y₀) (𝓝 (y₀, y₀)) := by
    have : Continuous (fun y => (y, π y)) := continuous_id.prodMk hπcont
    have h := this.tendsto y₀
    simpa [hπ0] using h
  have hPπ : ∀ᶠ y in 𝓝 y₀, F (π y) = 0 := by
    have h := (hπcont.tendsto y₀).eventually (hπ0.symm ▸ hP)
    filter_upwards [h] with y hy
    exact hy (fun j hj => by rw [hπ0]; exact hπP y j hj)
  filter_upwards [htend.eventually hest, hPπ, hP] with y hy hFπ hPy
  refine ⟨fun hFy => ?_, hPy⟩
  simp only [hFy, hFπ, sub_zero, zero_sub, norm_neg] at hy
  set w := y - π y with hw
  have hwJ : ∀ j, j ∉ J → w j = 0 := by
    intro j hj
    simp only [hw, Pi.sub_apply, π, hj, ite_false, sub_self]
  have hb := hbound w hwJ
  have hKr : (0 : ℝ) < K := hKpos
  have hw0 : ‖w‖ = 0 := by
    have h1 : ‖w‖ ≤ (K : ℝ) * (1 / (2 * (K : ℝ)) * ‖w‖) :=
      hb.trans (mul_le_mul_of_nonneg_left hy hKr.le)
    have h2 : (K : ℝ) * (1 / (2 * (K : ℝ)) * ‖w‖) = ‖w‖ / 2 := by
      field_simp
    rw [h2] at h1
    linarith [norm_nonneg w]
  have hw00 : w = 0 := norm_eq_zero.1 hw0
  intro j hj
  have := congrFun hw00 j
  simp only [hw, Pi.sub_apply, Pi.zero_apply, π, hj, ite_true, sub_eq_zero] at this
  exact this

end DifferentialGeometry.Analysis.Calculus
