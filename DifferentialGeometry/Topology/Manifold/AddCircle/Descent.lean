module

public import Mathlib.Algebra.Ring.Periodic
public import DifferentialGeometry.Topology.Manifold.AddCircle.ParameterDerivative
public import DifferentialGeometry.Topology.Manifold.Quotient

@[expose] public section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace AddCircle

theorem contMDiff_periodic_lift {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hper : Function.Periodic β 1) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ hper.lift := by
  apply AddCircle.isLocalDiffeomorph_coe.contMDiff_of_comp_of_surjective
    QuotientAddGroup.mk_surjective
  · change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ β
    exact hβ.contMDiff

end AddCircle

namespace AddCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

theorem contMDiffOn_of_comp_coe {U : Set K} {f : K × AddCircle (1 : ℝ) → N}
    (hf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) J ∞
      (fun p : K × ℝ => f (p.1, (p.2 : AddCircle (1 : ℝ)))) (U ×ˢ univ)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) J ∞ f (U ×ˢ univ) := by
  rintro ⟨k, z⟩ hz
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  let hloc := isLocalDiffeomorph_coe x
  let ψ : K × AddCircle (1 : ℝ) → K × ℝ := fun p => (p.1, hloc.localInverse p.2)
  let g : K × ℝ → N := fun p => f (p.1, (p.2 : AddCircle (1 : ℝ)))
  have hleft : hloc.localInverse (x : AddCircle (1 : ℝ)) = x :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hmap : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ ψ
      (k, (x : AddCircle (1 : ℝ))) :=
    contMDiffAt_fst.prodMk (hloc.contMDiffAt_localInverse.comp
      (k, (x : AddCircle (1 : ℝ))) contMDiffAt_snd)
  have hg : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) J ∞ g (U ×ˢ univ)
      (ψ (k, (x : AddCircle (1 : ℝ)))) := hf _ ⟨hz.1, mem_univ _⟩
  have hcomp : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) J ∞ (g ∘ ψ)
      (U ×ˢ univ) (k, (x : AddCircle (1 : ℝ))) :=
    hg.comp (k, (x : AddCircle (1 : ℝ))) hmap.contMDiffWithinAt
      (show MapsTo ψ (U ×ˢ univ) (U ×ˢ univ) from fun p hp => ⟨hp.1, mem_univ _⟩)
  apply hcomp.congr_of_eventuallyEq
  · apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)] with p hp
    change f p = f (p.1, (hloc.localInverse p.2 : AddCircle (1 : ℝ)))
    rw [hloc.localInverse_right_inv hp]
  · change f (k, (x : AddCircle (1 : ℝ))) =
      f (k, (hloc.localInverse (x : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ)))
    rw [hleft]

end AddCircle

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

theorem contMDiffOn_prod_circle_iff {U : Set K} {f : K × AddCircle (1 : ℝ) → N} :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) J ∞ f (U ×ˢ univ) ↔
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) J ∞
        (fun p : K × ℝ => f (p.1, (p.2 : AddCircle (1 : ℝ)))) (U ×ˢ univ) := by
  constructor
  · intro hf
    have hΦ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : K × ℝ => (p.1, (p.2 : AddCircle (1 : ℝ)))) (U ×ˢ univ) :=
      contMDiffOn_fst.prodMk (AddCircle.contMDiff_coe.comp contMDiff_snd).contMDiffOn
    exact hf.comp hΦ (fun p hp => ⟨hp.1, mem_univ _⟩)
  · exact AddCircle.contMDiffOn_of_comp_coe

theorem contMDiff_prod_circle_iff {γ : ℝ → C(AddCircle (1 : ℝ), N)} :
    ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) J ∞
        (fun p : ℝ × AddCircle (1 : ℝ) => γ p.1 p.2) ↔
      ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞
        (fun p : ℝ × ℝ => γ p.2 (p.1 : AddCircle (1 : ℝ))) := by
  constructor
  · intro h
    have hswap : ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) J ∞
        (fun p : ℝ × ℝ => γ p.1 (p.2 : AddCircle (1 : ℝ))) :=
      h.comp (contMDiff_fst.prodMk (AddCircle.contMDiff_coe.comp contMDiff_snd))
    have hswap' : ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) J ∞
        (fun p : ℝ × ℝ => γ p.2 (p.1 : AddCircle (1 : ℝ))) :=
      hswap.comp (contMDiff_snd.prodMk contMDiff_fst)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hswap'
    exact hswap'
  · intro h
    have h' : ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) J ∞
        (fun p : ℝ × ℝ => γ p.2 (p.1 : AddCircle (1 : ℝ))) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h
    have hswap : ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) J ∞
        (fun p : ℝ × ℝ => γ p.1 (p.2 : AddCircle (1 : ℝ))) :=
      h'.comp (contMDiff_snd.prodMk contMDiff_fst)
    have hOn : ContMDiffOn ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) J ∞
        (fun p : ℝ × AddCircle (1 : ℝ) => γ p.1 p.2) (univ ×ˢ univ) :=
      (contMDiffOn_prod_circle_iff (I := 𝓘(ℝ, ℝ)) (J := J) (K := ℝ) (N := N)
        (f := fun p : ℝ × AddCircle (1 : ℝ) => γ p.1 p.2)).mpr hswap.contMDiffOn
    rw [univ_prod_univ] at hOn
    exact contMDiffOn_univ.mp hOn

end DifferentialGeometry.Topology
