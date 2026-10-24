import Mathlib.Geometry.Manifold.PartitionOfUnity
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BorelHalfLine.Parametric
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpaceExtension

open scoped ContDiff Manifold Topology

namespace ContDiffOn

open Set

theorem exists_contDiff_extension_Ici_prod
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ × E → F} {a : ℝ} (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ univ)) :
    ∃ G : ℝ × E → F, ContDiff ℝ ∞ G ∧ EqOn G f (Ici a ×ˢ univ) := by
  let C : ℝ × E → Set F := fun q => {v | a ≤ q.1 → v = f q}
  have hC (q : ℝ × E) : Convex ℝ (C q) := by
    rw [convex_iff_add_mem]
    intro u hu v hv s t _ _ hsum hq
    rw [hu hq, hv hq, ← add_smul, hsum, one_smul]
  have hlocal (q₀ : ℝ × E) : ∃ U ∈ 𝓝 q₀, ∃ G : ℝ × E → F,
      ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) ∞ G U ∧ ∀ q ∈ U, G q ∈ C q := by
    by_cases hq : q₀.1 = a
    · let h : E × ℝ → F := fun r => f (r.2 + a, r.1)
      have hshift : ContDiff ℝ ∞ (fun r : E × ℝ => (r.2 + a, r.1)) :=
        (contDiff_snd.add contDiff_const).prodMk contDiff_fst
      have hh : ContDiffOn ℝ ∞ h (univ ×ˢ Ici (0 : ℝ)) :=
        hf.comp hshift.contDiffOn (fun r hr =>
          ⟨mem_Ici.mpr (le_add_of_nonneg_left (mem_Ici.mp hr.2)), mem_univ _⟩)
      obtain ⟨V, hV, hpV, -, gext, hgext, hgeq⟩ :=
        DifferentialGeometry.Analysis.exists_contDiffOn_extension_across_halfSpace_boundary
          isOpen_univ (by simp) (by simpa only [univ_inter] using hh)
      let U : Set (ℝ × E) := {q | (q.2, q.1 - a) ∈ V}
      let G : ℝ × E → F := fun q => gext (q.2, q.1 - a)
      let T : ℝ × E → E × ℝ := fun q => (q.2, q.1 - a)
      have hT : ContDiff ℝ ∞ T :=
        contDiff_snd.prodMk (contDiff_fst.sub contDiff_const)
      have hU : IsOpen U := hV.preimage hT.continuous
      have hqU : q₀ ∈ U := by
        change (q₀.2, q₀.1 - a) ∈ V
        simpa [hq] using hpV
      have hUne : U ∈ 𝓝 q₀ := hU.mem_nhds hqU
      have hG : ContDiffOn ℝ ∞ G U :=
        hgext.comp hT.contDiffOn (fun q hq => hq)
      refine ⟨U, hUne, G, contMDiffOn_iff_contDiffOn.mpr hG, ?_⟩
      intro q hqU' ha
      have hqV : (q.2, q.1 - a) ∈ V := hqU'
      have hnonneg : 0 ≤ q.1 - a := sub_nonneg.mpr ha
      have heq := hgeq ⟨hqV, mem_univ _, hnonneg⟩
      simpa only [G, h, sub_add_cancel] using heq
    · rcases lt_or_gt_of_ne hq with hlt | hgt
      · have hU : IsOpen {q : ℝ × E | q.1 < a} :=
          isOpen_lt continuous_fst continuous_const
        refine ⟨_, hU.mem_nhds hlt, 0, contMDiffOn_const, ?_⟩
        intro q hq' ha
        exact False.elim (not_le_of_gt hq' ha)
      · have hU : IsOpen {q : ℝ × E | a < q.1} :=
          isOpen_lt continuous_const continuous_fst
        refine ⟨_, hU.mem_nhds hgt, f, contMDiffOn_iff_contDiffOn.mpr (hf.mono ?_), ?_⟩
        · intro q hq'
          exact ⟨mem_Ici.mpr (le_of_lt hq'), mem_univ _⟩
        · intro q _ ha
          rfl
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := 𝓘(ℝ, ℝ × E)) (n := (⊤ : ℕ∞)) hC hlocal
  exact ⟨G, G.contMDiff.contDiff, fun q hq => hG q (mem_Ici.mp hq.1)⟩

theorem exists_contDiff_extension_Ici_prod_nhdsWithin
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ × E → F} {a : ℝ} {U : Set (ℝ × E)}
    (hf : ContDiffOn ℝ ∞ f ((Ici a ×ˢ univ) ∩ U))
    (hU : IsOpen U) {x : ℝ × E} (hx : x ∈ U) :
    ∃ G : ℝ × E → F, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝[Ici a ×ˢ univ] x] f := by
  obtain ⟨g, hg, -, hgeq⟩ :=
    DifferentialGeometry.Analysis.exists_contDiffOn_cutoff_extension hU hf hx
  obtain ⟨G, hG, hGg⟩ := hg.exists_contDiff_extension_Ici_prod
  refine ⟨G, hG, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hgeq.filter_mono nhdsWithin_le_nhds] with y hy hyeq
  exact (hGg hy).trans hyeq

end ContDiffOn
