module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Topology.Embedding.AmbientIsotopy

@[expose] public section

open Set Manifold
open scoped ContDiff Manifold Topology

namespace Manifold

variable {E F H S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace S] [ChartedSpace H S]
  {I : ModelWithCorners ℝ F H} [I.Boundaryless] [IsManifold I ∞ S] [CompactSpace S]

theorem exists_supported_diffeomorph_matching_annulus_ends
    {e : S × unitInterval → E}
    (he : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ e)
    (hemb : ∀ t : unitInterval,
      IsSmoothEmbedding I 𝓘(ℝ, E) ∞ (fun p : S => e (p, t)))
    {U : Set E} (hU : IsOpen U) (heU : e '' univ ⊆ U) :
    ∃ F : E ≃ₘ[ℝ] E,
      (∀ p : S, F (e (p, 0)) = e (p, 1)) ∧
      ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  let f : ℝ × S → E := fun q => e (q.2, projIcc 0 1 zero_le_one q.1)
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ f (Icc (0 : ℝ) 1 ×ˢ univ) := by
    apply he.comp_contMDiffOn
    exact contMDiff_snd.contMDiffOn.prodMk
      (contMDiffOn_projIcc.comp contMDiff_fst.contMDiffOn (fun q hq => hq.1))
  have hembf : ∀ t ∈ Icc (0 : ℝ) 1,
      IsSmoothEmbedding I 𝓘(ℝ, E) ∞ (fun p : S => f (t, p)) := by
    intro t ht
    simpa only [f] using hemb (projIcc 0 1 zero_le_one t)
  have hfU : f '' (Icc (0 : ℝ) 1 ×ˢ univ) ⊆ U := by
    rintro z ⟨q, hq, rfl⟩
    exact heU ⟨(q.2, projIcc 0 1 zero_le_one q.1), mem_univ _, rfl⟩
  obtain ⟨Φ, -, -, -, hΦe, K, hK, hKU, hfix⟩ :=
    exists_contDiff_compact_ambient_isotopy_Icc (a := (0 : ℝ)) (b := 1) hf hembf hU hfU
  refine ⟨Φ 1, ?_, K, hK, hKU, (hfix 1).1, (hfix 1).2⟩
  intro p
  have h := (hΦe 1 ⟨zero_le_one, le_rfl⟩ p).1
  have h₀ : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := Subtype.ext (by simp)
  have h₁ : projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := Subtype.ext (by simp)
  simpa only [f, h₀, h₁] using h

end Manifold
