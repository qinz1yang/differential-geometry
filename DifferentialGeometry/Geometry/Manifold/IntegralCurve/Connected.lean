module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

public section

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold Topology

namespace DifferentialGeometry.Geometry.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]

theorem isMIntegralCurveOn_eqOn_of_isPreconnected [I.Boundaryless]
    {v : (x : M) → TangentSpace I x} {γ₁ γ₂ : ℝ → M} {K : Set ℝ}
    (hK : IsOpen K) (hKc : IsPreconnected K) {t₀ : ℝ} (ht₀ : t₀ ∈ K)
    (hv : ∀ t ∈ K, ContMDiffAt I I.tangent 1
      (fun x => (⟨x, v x⟩ : TangentBundle I M)) (γ₁ t))
    (h₁ : IsMIntegralCurveOn γ₁ v K) (h₂ : IsMIntegralCurveOn γ₂ v K)
    (heq : γ₁ t₀ = γ₂ t₀) : EqOn γ₁ γ₂ K := by
  classical
  let s : Set ℝ := {t | γ₁ t = γ₂ t} ∩ K
  suffices hsub : K ⊆ s from fun t ht => (hsub ht).1
  apply hKc.subset_of_closure_inter_subset (s := K) (u := s) _
    ⟨t₀, ht₀, heq, ht₀⟩
  · rw [show s = {t | γ₁ t = γ₂ t} ∩ K from rfl, inter_comm,
      ← Subtype.image_preimage_val, inter_comm, ← Subtype.image_preimage_val,
      image_subset_image_iff Subtype.val_injective, preimage_ofPred_eq (p := fun t => γ₁ t = γ₂ t)]
    intro t ht
    rw [mem_preimage, ← closure_subtype] at ht
    revert ht t
    apply IsClosed.closure_subset (isClosed_eq _ _)
    · rw [continuous_iff_continuousAt]
      rintro ⟨_, ht⟩
      apply ContinuousAt.comp _ continuousAt_subtype_val
      rw [Subtype.coe_mk]
      exact (h₁.continuousWithinAt ht).continuousAt (hK.mem_nhds ht)
    · rw [continuous_iff_continuousAt]
      rintro ⟨_, ht⟩
      apply ContinuousAt.comp _ continuousAt_subtype_val
      rw [Subtype.coe_mk]
      exact (h₂.continuousWithinAt ht).continuousAt (hK.mem_nhds ht)
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    have hmem := hK.mem_nhds ht.2
    have heq' : γ₁ =ᶠ[𝓝 t] γ₂ :=
      isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
        (hv t ht.2) (h₁.isMIntegralCurveAt hmem) (h₂.isMIntegralCurveAt hmem) ht.1
    exact (heq'.and hmem).mono fun _ hx => hx

end DifferentialGeometry.Geometry.Manifold
