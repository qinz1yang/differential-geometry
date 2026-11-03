module

public import DifferentialGeometry.Topology.Manifold.Diffeomorph.VerticalCompression
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.SupportedExtension

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Manifold Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem exists_supported_vertical_extension_of_germ
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [CompactSpace N] [T2Space N]
    (A : PartialDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (N × ℝ) (N × ℝ) ∞)
    {r R ε : ℝ} (hr : 0 < r) (hrR : r < R) (hε : 0 < ε)
    (hsource : univ ×ˢ Icc (-R) R ⊆ A.source)
    (G : Diffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (N × ℝ) (N × ℝ) ∞)
    (hG : ∀ q : N × ℝ, |q.2| < ε → G q = A q)
    (U : Set (N × ℝ)) (hband : univ ×ˢ Icc (-R) R ⊆ U)
    (himage : A '' (univ ×ˢ Icc (-R) R) ⊆ U)
    (K₀ : Set (N × ℝ)) (hK₀ : IsCompact K₀) (hK₀band : K₀ ⊆ U)
    (hGfix : EqOn G id K₀ᶜ) :
    ∃ F : Diffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (N × ℝ) (N × ℝ) ∞,
      (∀ q : N × ℝ, |q.2| ≤ r → F q = A q) ∧
      ∃ K : Set (N × ℝ), IsCompact K ∧ K ⊆ U ∧
        EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  classical
  have hGfixi : EqOn G.symm id K₀ᶜ :=
    fun _ hx => (G.toEquiv.symm_apply_eq).2 (hGfix hx).symm
  have hR : 0 < R := hr.trans hrR
  obtain ⟨C, hC, K, hK, hKR, hCfix, hCfixi⟩ :=
    exists_supported_vertical_compression (J := J) (N := N) hr hrR (lt_min hε hR)
  have hKs : K ⊆ A.source := by
    intro q hq
    have hqR := (hKR hq).2
    exact hsource ⟨mem_univ _, hqR.1.le, hqR.2.le⟩
  obtain ⟨H, _, _, hHeq, hAK, _, hHfix⟩ :=
    A.exists_diffeomorph_family_extension (IP := 𝓘(ℝ)) (fun _ : ℝ => C)
      (C.contMDiff.comp contMDiff_snd) (C.symm.contMDiff.comp contMDiff_snd)
      hK hKs (fun _ q hq => hCfix hq)
  have hHtrack (q : N × ℝ) (hq : q ∈ A.source) : H 0 (A q) = A (C q) := by
    rw [(hHeq 0 (A q)).1]
    have htarget : A q ∈ A.target := A.map_source hq
    change (if A q ∈ A.target then A (C (A.symm (A q))) else A q) = _
    rw [ite_eq_left htarget]
    exact congrArg (fun x => A (C x)) (A.left_inv hq)
  let F := (C.trans G).trans (H 0).symm
  have hmatch (q : N × ℝ) (hq : |q.2| ≤ r) : F q = A q := by
    have hqsource : q ∈ A.source := hsource ⟨mem_univ _,
      (neg_le_neg hrR.le).trans (abs_le.mp hq).1, (abs_le.mp hq).2.trans hrR.le⟩
    have hsmall := hC q hq
    have hCG : G (C q) = A (C q) := hG (C q) (hsmall.trans_le (min_le_left _ _))
    change (H 0).symm (G (C q)) = _
    rw [hCG, ← hHtrack q hqsource, Diffeomorph.symm_apply_apply]
  have hKband : K ⊆ U := by
    intro q hq
    exact hband ⟨mem_univ _, (hKR hq).2.1.le, (hKR hq).2.2.le⟩
  have hAKband : A '' K ⊆ U := by
    apply (image_mono ?_).trans himage
    intro q hq
    exact ⟨mem_univ _, (hKR hq).2.1.le, (hKR hq).2.2.le⟩
  refine ⟨F, hmatch, K ∪ K₀ ∪ A '' K, (hK.union hK₀).union hAK,
    union_subset (union_subset hKband hK₀band) hAKband, ?_, ?_⟩
  · intro q hq
    have hnK : q ∉ K := fun hx => hq (Or.inl (Or.inl hx))
    have hnK₀ : q ∉ K₀ := fun hx => hq (Or.inl (Or.inr hx))
    have hnAK : q ∉ A '' K := fun hx => hq (Or.inr hx)
    change (H 0).symm (G (C q)) = q
    rw [hCfix hnK, id_eq, hGfix hnK₀, id_eq, (hHfix 0 q hnAK).2]
  · intro q hq
    have hnK : q ∉ K := fun hx => hq (Or.inl (Or.inl hx))
    have hnK₀ : q ∉ K₀ := fun hx => hq (Or.inl (Or.inr hx))
    have hnAK : q ∉ A '' K := fun hx => hq (Or.inr hx)
    change C.symm (G.symm (H 0 q)) = q
    rw [(hHfix 0 q hnAK).1, hGfixi hnK₀, id_eq, hCfixi hnK]
    rfl

end DifferentialGeometry.Topology.Manifold
