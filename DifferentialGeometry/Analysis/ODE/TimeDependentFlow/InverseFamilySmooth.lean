module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem contMDiffOn_inverseFamily {Φ : ℝ → (M ≃ₘ⟮I, I⟯ M)} {U : Set ℝ}
    (h : IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (q.1, (Φ q.1 : M → M) q.2)) (U ×ˢ (Set.univ : Set M))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => ((Φ q.1).symm : M → M) q.2) (U ×ˢ (Set.univ : Set M)) := by
  intro q hq
  let F : ℝ × M → ℝ × M := fun r => (r.1, (Φ r.1 : M → M) r.2)
  let G : ℝ × M → ℝ × M := fun r => (r.1, ((Φ r.1).symm : M → M) r.2)
  have hF_inj : Function.Injective F := by
    rintro ⟨s, x⟩ ⟨t, y⟩ hxy
    have hst : s = t := congrArg Prod.fst hxy
    subst t
    have hval : (Φ s : M → M) x = (Φ s : M → M) y := congrArg Prod.snd hxy
    have hxy' : x = y := (Φ s).injective hval
    subst y
    rfl
  have hFG : ∀ r : ℝ × M, F (G r) = r := by
    rintro ⟨t, x⟩
    simp only [F, G, Diffeomorph.apply_symm_apply]
  let p : ℝ × M := (q.1, ((Φ q.1).symm : M → M) q.2)
  have hp : p ∈ U ×ˢ (Set.univ : Set M) := ⟨hq.1, Set.mem_univ _⟩
  have hloc : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ F p := h ⟨p, hp⟩
  have hFp : F p = q := by
    simp only [F, p, Diffeomorph.apply_symm_apply]
  have hp_source : F p ∈ hloc.localInverse.source := hloc.localInverse_mem_source
  have hG_event : G =ᶠ[𝓝 (F p)] hloc.localInverse := by
    filter_upwards [hloc.localInverse_open_source.mem_nhds hp_source] with r hr
    exact hF_inj ((hFG r).trans (hloc.localInverse_right_inv hr).symm)
  have hlocal_smooth :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ hloc.localInverse (F p) :=
    hloc.contMDiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)
  have hG_at : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ G (F p) :=
    hlocal_smooth.congr_of_eventuallyEq hG_event
  have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (Prod.snd ∘ G) (F p) :=
    contMDiffAt_snd.comp (F p) hG_at
  rw [hFp] at hsnd
  exact (hsnd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => rfl)).contMDiffWithinAt

end DifferentialGeometry.Analysis.ODE
