module

public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Global.InteriorInterval

@[expose] public section

noncomputable section

open Bundle Set Function Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.ODE.TimeDependentFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]

private theorem contMDiffOn_flow_of_contMDiffOn_vectorField_on_Ioo
    (X : ℝ → ∀ x : M, TangentSpace I x) (T : ℝ)
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (Phi : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hPhi : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Phi s : M → M) x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t ((Phi t : M → M) x)))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Phi q.1 : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) := by
  intro q₀ hq₀
  obtain ⟨ht₀_lo, ht₀_hi⟩ := hq₀.1
  obtain ⟨a, ha0, hat₀⟩ := exists_between ht₀_lo
  obtain ⟨b, ht₀b, hbT⟩ := exists_between ht₀_hi
  obtain ⟨Xt, δ, hδ, hXt_eq, hXt_cont, hXt_auto⟩ :=
    interior_field_global_cutoff_extension_local X T hX ha0 hbT
  obtain ⟨T', hT', Φ, hΦ_initial, hΦ_smooth, hΦ_bare⟩ :=
    global_flow_jointContMDiffOn_on_closed_manifold Xt hXt_cont q₀.1
  set c : ℝ := max (max (a - δ) (q₀.1 - T')) 0 with hc_def
  set d : ℝ := min (min (b + δ) (q₀.1 + T')) T with hd_def
  have hc_lt : c < q₀.1 := by
    rw [hc_def]
    refine max_lt (max_lt ?_ (by linarith)) ht₀_lo
    have : a - δ < a := by linarith
    linarith [hat₀]
  have hlt_d : q₀.1 < d := by
    rw [hd_def]
    refine lt_min (lt_min ?_ (by linarith)) ht₀_hi
    have : b < b + δ := by linarith
    linarith [ht₀b]
  have ht₀_cd : q₀.1 ∈ Set.Ioo c d := ⟨hc_lt, hlt_d⟩
  have hc_ge0 : 0 ≤ c := le_max_right _ _
  have hcd_aδ : Set.Ioo c d ⊆ Set.Ioo (a - δ) (b + δ) :=
    Set.Ioo_subset_Ioo (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (min_le_left _ _) (min_le_left _ _))
  have hcd_T' : Set.Ioo c d ⊆ Set.Ioo (q₀.1 - T') (q₀.1 + T') :=
    Set.Ioo_subset_Ioo (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (min_le_left _ _) (min_le_right _ _))
  have hcd_0T : Set.Ioo c d ⊆ Set.Ioo (0 : ℝ) T :=
    Set.Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  have hcd_Ici : Set.Ioo c d ⊆ Set.Ici (0 : ℝ) := fun s hs => le_of_lt (lt_of_le_of_lt hc_ge0 hs.1)
  have hident : ∀ y : M, ∀ s ∈ Set.Ioo c d,
      (Phi s : M → M) y = Φ ((Phi q₀.1 : M → M) y) s := by
    intro y
    have hflow : ∀ s ∈ Set.Ioo c d,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => (Phi u : M → M) y) (Set.Ioo c d) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Xt s ((Phi s : M → M) y))) := by
      intro s hs
      have heq : Xt s ((Phi s : M → M) y) = X s ((Phi s : M → M) y) :=
        hXt_eq s (hcd_aδ hs) ((Phi s : M → M) y)
      rw [heq]
      exact (hPhi y s (hcd_0T hs)).hasMFDerivWithinAt.mono hcd_Ici
    have hflow' : ∀ s ∈ Set.Ioo c d,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ ((Phi q₀.1 : M → M) y) u)
          (Set.Ioo c d) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Xt s (Φ ((Phi q₀.1 : M → M) y) s))) := fun s hs =>
      (hΦ_bare ((Phi q₀.1 : M → M) y) s (hcd_T' hs)).hasMFDerivWithinAt.mono (subset_refl _)
    have hstart : (fun u : ℝ => (Phi u : M → M) y) q₀.1
        = (fun u : ℝ => Φ ((Phi q₀.1 : M → M) y) u) q₀.1 := by
      simp only [hΦ_initial]
    exact integral_curves_eqOn_of_jointC1 (a := c) (b := d) (t₀ := q₀.1)
      Xt hXt_auto (fun u : ℝ => (Phi u : M → M))
      (fun u : ℝ => fun p : M => Φ p u) y ((Phi q₀.1 : M → M) y) ht₀_cd hflow hflow' hstart
  set W : Set (ℝ × M) := Set.Ioo c d ×ˢ (Set.univ : Set M) with hW_def
  have hW_open : IsOpen W := isOpen_Ioo.prod isOpen_univ
  have hq₀_W : q₀ ∈ W := ⟨ht₀_cd, Set.mem_univ _⟩
  have hΦfam_t₀ : ContMDiff I I ∞ (Phi q₀.1 : M → M) := Diffeomorph.contMDiff (Phi q₀.1)
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (q.1, (Phi q₀.1 : M → M) q.2)) :=
    contMDiff_fst.prodMk (hΦfam_t₀.comp contMDiff_snd)
  have ht₀_T' : q₀.1 ∈ Set.Ioo (q₀.1 - T') (q₀.1 + T') := ⟨by linarith, by linarith⟩
  have hG_at : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.2 p.1)
      (Set.Ioo (q₀.1 - T') (q₀.1 + T') ×ˢ (Set.univ : Set M))
      ((fun q : ℝ × M => (q.1, (Phi q₀.1 : M → M) q.2)) q₀) :=
    hΦ_smooth _ ⟨ht₀_T', Set.mem_univ _⟩
  have hmaps : Set.MapsTo (fun q : ℝ × M => (q.1, (Phi q₀.1 : M → M) q.2))
      W (Set.Ioo (q₀.1 - T') (q₀.1 + T') ×ˢ (Set.univ : Set M)) := by
    rintro ⟨s, y⟩ ⟨hs, -⟩
    exact ⟨hcd_T' hs, Set.mem_univ _⟩
  have hcomp : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => Φ ((Phi q₀.1 : M → M) q.2) q.1) W q₀ :=
    (hG_at.comp q₀ (hF.contMDiffAt.contMDiffWithinAt) hmaps)
  have hcongr_W : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Phi q.1 : M → M) q.2) W q₀ := by
    refine hcomp.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact hident q.2 q.1 hq.1
    · exact hident q₀.2 q₀.1 ht₀_cd
  have hW_nhds : W ∈ 𝓝[Set.Ioo (0 : ℝ) T ×ˢ Set.univ] q₀ :=
    mem_nhdsWithin_of_mem_nhds (hW_open.mem_nhds hq₀_W)
  exact hcongr_W.mono_of_mem_nhdsWithin hW_nhds


theorem contMDiffOn_flow_of_contMDiffOn_vectorField
    {J : Set ℝ} (hJ : IsOpen J)
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))
      (J ×ˢ (Set.univ : Set M)))
    (Phi : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hPhi : ∀ x : M, ∀ t ∈ J,
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Phi s : M → M) x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t ((Phi t : M → M) x)))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Phi q.1 : M → M) q.2) (J ×ˢ (Set.univ : Set M)) := by
  intro q₀ hq₀
  obtain ⟨a, b, hqab, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset).1 (hJ.mem_nhds hq₀.1)
  have ha : a < q₀.1 := hqab.1
  have hb : q₀.1 < b := hqab.2
  let T : ℝ := b - a
  let Xs : ℝ → ∀ x : M, TangentSpace I x := fun s x => X (s + a) x
  let Phis : ℝ → M ≃ₘ⟮I, I⟯ M := fun s => Phi (s + a)
  have hT : 0 < T := by dsimp only [T]; linarith
  have hXs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Xs q.1 q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M)) := by
    intro q hq
    have hqT : q.1 ∈ Set.Ioo (0 : ℝ) (b - a) := by
      simpa only [T] using hq.1
    have hqJ : (q.1 + a, q.2) ∈ J ×ˢ (Set.univ : Set M) := by
      refine ⟨hsub ⟨?_, ?_⟩, Set.mem_univ _⟩
      · linarith [hqT.1]
      · linarith [hqT.2]
    have hXat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun r : ℝ × M => (TotalSpace.mk' E r.2 (X r.1 r.2) : TangentBundle I M))
        (q.1 + a, q.2) :=
      (hX (q.1 + a, q.2) hqJ).contMDiffAt
        ((hJ.prod isOpen_univ).mem_nhds hqJ)
    have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun r : ℝ × M => (r.1 + a, r.2)) q :=
      (contMDiffAt_fst.add contMDiffAt_const).prodMk contMDiffAt_snd
    exact (hXat.comp q hmap).contMDiffWithinAt
  have hPhis : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Phis s : M → M) x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Xs t ((Phis t : M → M) x))) := by
    intro x t ht
    have htJ : t + a ∈ J := hsub ⟨by dsimp only [T] at ht; linarith [ht.1],
      by dsimp only [T] at ht; linarith [ht.2]⟩
    have hshift : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + a) t
        (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).add_const a).hasMFDerivAt
    have hcomp := (hPhi x (t + a) htJ).comp t hshift
    change HasMFDerivAt 𝓘(ℝ, ℝ) I
      ((fun s : ℝ => (Phi s : M → M) x) ∘ fun s : ℝ => s + a) t
      (ContinuousLinearMap.smulRight 1 (X (t + a) ((Phi (t + a)) x)) ∘SL
        ContinuousLinearMap.id ℝ ℝ)
    exact hcomp
  have hsmooth := contMDiffOn_flow_of_contMDiffOn_vectorField_on_Ioo Xs T hXs Phis hPhis
  have hsource : (q₀.1 - a, q₀.2) ∈ Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) := by
    refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩ <;> dsimp only [T] <;> linarith
  have hsmoothAt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
      (fun r : ℝ × M => (Phis r.1 : M → M) r.2) (q₀.1 - a, q₀.2) :=
    (hsmooth _ hsource).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hsource)
  have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun r : ℝ × M => (r.1 - a, r.2)) q₀ :=
    (contMDiffAt_fst.sub contMDiffAt_const).prodMk contMDiffAt_snd
  have heq : (fun q : ℝ × M => (Phi q.1 : M → M) q.2) =ᶠ[𝓝 q₀]
      (fun q : ℝ × M => (Phis (q.1 - a) : M → M) q.2) := by
    filter_upwards with q
    dsimp only [Phis]
    congr 1
    ring_nf
  exact ((hsmoothAt.comp q₀ hmap).congr_of_eventuallyEq heq).contMDiffWithinAt

end DifferentialGeometry.Analysis.ODE.TimeDependentFlow

end
