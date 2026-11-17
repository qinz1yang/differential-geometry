module

public import DifferentialGeometry.Analysis.Calculus.Manifold.MFDeriv
public import DifferentialGeometry.Topology.Manifold.AddCircle
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

theorem exists_fixed_point_mfderiv_neg (φ : AddCircle (1 : ℝ) ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ AddCircle (1 : ℝ))
    (F : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (hF1 : ∀ t, F (t + 1) = F t + 1)
    (hneg : ∀ t : ℝ, φ (t : AddCircle (1 : ℝ)) = -(F t : AddCircle (1 : ℝ))) :
    ∃ t₀ : ℝ, φ (t₀ : AddCircle (1 : ℝ)) = t₀ ∧
      ∀ v, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (t₀ : AddCircle (1 : ℝ)) v = (-deriv F t₀) • v := by
  have hFn : ∀ (n : ℕ) (t : ℝ), F (t + n) = F t + n := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [Nat.cast_succ, ← add_assoc, hF1, ih]
      ring
  have hFc : Continuous F := F.continuous
  let G : ℝ → ℝ := fun t => F t + t
  obtain ⟨N, hN⟩ : ∃ N : ℕ, |F 0| ≤ N := ⟨⌈|F 0|⌉₊, Nat.le_ceil _⟩
  have hGN : 0 ≤ G N := by
    have := hFn N 0
    simp only [zero_add] at this
    simp only [G, this]
    have := neg_abs_le (F 0)
    linarith
  have hGmN : G (-N) ≤ 0 := by
    have h := hFn N (-N)
    simp only [neg_add_cancel] at h
    simp only [G]
    have := le_abs_self (F 0)
    linarith
  obtain ⟨t₀, -, ht₀⟩ := intermediate_value_Icc (show (-N : ℝ) ≤ N by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith) ((hFc.add continuous_id).continuousOn) ⟨hGmN, hGN⟩
  have hfix : φ (t₀ : AddCircle (1 : ℝ)) = t₀ := by
    rw [hneg, ← AddCircle.coe_neg]
    congr 1
    change F t₀ + t₀ = 0 at ht₀
    linarith
  refine ⟨t₀, hfix, ?_⟩
  have hcomp : (φ ∘ fun t : ℝ => (t : AddCircle (1 : ℝ))) =
      (fun t : ℝ => (t : AddCircle (1 : ℝ))) ∘ fun t => -F t := by
    funext t
    simp only [Function.comp_apply, hneg, AddCircle.coe_neg]
  have hdF : HasFDerivAt (fun t => -F t)
      (-(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv F t₀))) t₀ :=
    ((F.contMDiff.contDiff.differentiable (by simp) t₀).hasDerivAt.hasFDerivAt).neg
  have hcoe := mfderiv_coe_eq_of_coe_eq (x := -F t₀) (y := t₀) (by
    rw [AddCircle.coe_neg, ← hneg, hfix])
  let D := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) t₀
  have hL := mfderiv_comp (I' := 𝓘(ℝ, ℝ)) t₀ ((φ.contMDiff.mdifferentiable (by simp)) _)
    ((AddCircle.contMDiff_coe.mdifferentiable (by simp)) t₀)
  have hR := mfderiv_comp (I' := 𝓘(ℝ, ℝ)) t₀
    ((AddCircle.contMDiff_coe.mdifferentiable (by simp)) (-F t₀))
    (hdF.differentiableAt.mdifferentiableAt)
  rw [hcomp, hR, hcoe, hdF.hasMFDerivAt.mfderiv] at hL
  intro v
  obtain ⟨u, rfl⟩ := (AddCircle.bijective_mfderiv_coe t₀).2 v
  have hu := congrArg (fun L => L u) hL
  change D (-((show ℝ from u) * deriv F t₀)) =
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (t₀ : AddCircle (1 : ℝ)) (D u) at hu
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (t₀ : AddCircle (1 : ℝ)) (D u) = (-deriv F t₀) • D u
  rw [← hu, show -((show ℝ from u) * deriv F t₀) = (-deriv F t₀) • (show ℝ from u) by
    rw [smul_eq_mul]; ring]
  exact D.map_smul (-deriv F t₀) u

end DifferentialGeometry.Topology
