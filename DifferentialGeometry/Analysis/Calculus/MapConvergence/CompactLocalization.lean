module

public import DifferentialGeometry.Analysis.Calculus.MapConvergence.FiniteLocality
public import Mathlib.Topology.Separation.Regular

public section

set_option autoImplicit false

open Set Filter Topology

namespace DifferentialGeometry.Analysis.Calculus.MapConvergence

theorem of_open_cover_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : ℕ → Type*} {U V K : Set E} {p : ℕ}
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKUV : K ⊆ U ∪ V)
    (f : ∀ i, E → Y i) (d : ∀ i, Y i → F) (T : ∀ i, Set (Y i)) (fInf : E → F)
    (hleft : ∀ L : Set E, IsCompact L → L ⊆ U →
      (∀ᶠ i in atTop, MapsTo (f i) L (T i)) ∧
      DifferentialGeometry.Analysis.Calculus.MapConvergence.MapCPConvergenceOn L p
        (fun i x ↦ d i (f i x)) fInf)
    (hright : ∀ L : Set E, IsCompact L → L ⊆ V →
      (∀ᶠ i in atTop, MapsTo (f i) L (T i)) ∧
      DifferentialGeometry.Analysis.Calculus.MapConvergence.MapCPConvergenceOn L p
        (fun i x ↦ d i (f i x)) fInf) :
    (∀ᶠ i in atTop, MapsTo (f i) K (T i)) ∧
      DifferentialGeometry.Analysis.Calculus.MapConvergence.MapCPConvergenceOn K p
        (fun i x ↦ d i (f i x)) fInf := by
  have hlocal : ∀ x ∈ K, ∃ N ∈ 𝓝 x,
      (∀ᶠ i in atTop, MapsTo (f i) (K ∩ N) (T i)) ∧
      DifferentialGeometry.Analysis.Calculus.MapConvergence.MapCPConvergenceOn (K ∩ N) p
        (fun i x ↦ d i (f i x)) fInf := by
    intro x hx
    rcases hKUV hx with hxU | hxV
    · obtain ⟨N, hN, hclosed, hNU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
      exact ⟨N, hN, hleft (K ∩ N) (hK.inter_right hclosed)
        (inter_subset_right.trans hNU)⟩
    · obtain ⟨N, hN, hclosed, hNV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hxV)
      exact ⟨N, hN, hright (K ∩ N) (hK.inter_right hclosed)
        (inter_subset_right.trans hNV)⟩
  refine ⟨?_, DifferentialGeometry.Analysis.Calculus.MapConvergence.MapCPConvergenceOn.of_nhds hK ?_⟩
  · apply hK.induction_on (p := fun L ↦ ∀ᶠ i in atTop, MapsTo (f i) L (T i))
    · exact Eventually.of_forall fun _ _ hx ↦ hx.elim
    · intro s t hst ht
      exact ht.mono fun _ hi _ hx ↦ hi (hst hx)
    · intro s t hs ht
      filter_upwards [hs, ht] with i hiS hiT x hx
      exact hx.elim (fun hs ↦ hiS hs) (fun ht ↦ hiT ht)
    · intro x hx
      obtain ⟨N, hN, hmem, _⟩ := hlocal x hx
      exact ⟨K ∩ N, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hN), hmem⟩
  · intro x hx
    obtain ⟨N, hN, _, hconv⟩ := hlocal x hx
    exact ⟨N, hN, hconv⟩

end DifferentialGeometry.Analysis.Calculus.MapConvergence
