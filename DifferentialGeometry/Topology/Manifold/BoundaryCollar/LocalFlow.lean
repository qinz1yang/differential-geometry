module

public import DifferentialGeometry.Topology.Manifold.BoundaryCollar.EuclideanFlow
public import DifferentialGeometry.Topology.Manifold.BoundaryCollar.Extension
public import DifferentialGeometry.Analysis.ODE.Flow.HalfSpace

@[expose] public section

open Set Function Manifold Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Manifold.BoundaryCollar

theorem exists_inward_halfSpace_localFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} (hU : IsOpen U) {z : E} (hz : (0, z) ∈ U)
    {f : ℝ × E → ℝ × E}
    (hf : ContDiffOn ℝ ∞ f ((Ici (0 : ℝ) ×ˢ (univ : Set E)) ∩ U))
    (hpos : 0 < (f (0, z)).1) :
    ∃ Φ : (ℝ × E) × ℝ → ℝ × E, ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (x, 0) = x) ∧
      (∀ x s t, Φ (Φ (x, s), t) = Φ (x, s + t)) ∧
      (∀ t, Injective (fun x => Φ (x, t))) ∧
      ∃ W : Set (ℝ × E), IsOpen W ∧ (0, z) ∈ W ∧ W ⊆ U ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ x ∈ W, 0 ≤ x.1 → ∀ t ∈ Icc (0 : ℝ) ε,
            Φ (x, t) ∈ U ∧ 0 ≤ (Φ (x, t)).1 ∧
            HasDerivAt (fun s => Φ (x, s)) (f (Φ (x, t))) t ∧
            (0 < t → 0 < (Φ (x, t)).1) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨g, hg, hgK, hgf⟩ := exists_contDiff_halfSpace_extension hU hz hf
  obtain ⟨Φ, hΦ, hzero, hadd, hinj, hder⟩ := exists_complete_smooth_flow g hg hgK
  have hgpos : 0 < (g (0, z)).1 := by
    rw [hgf.eq_of_nhdsWithin (by simp)]
    exact hpos
  obtain ⟨A, hA, hAgf⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hgf
  obtain ⟨A₀, hA₀A, hA₀, hzA₀⟩ := mem_nhds_iff.mp hA
  let U' : Set (ℝ × E) := U ∩ A₀
  have hU' : IsOpen U' := hU.inter hA₀
  have hzU' : (0, z) ∈ U' := ⟨hz, hzA₀⟩
  obtain ⟨W, hW, hzW, hWU', ε, hε, hmain⟩ :=
    DifferentialGeometry.Analysis.ODE.exists_local_flow_half_space_pos hU' hzU' hΦ hzero
      hg.continuous hder hgpos
  refine ⟨Φ, hΦ, hzero, hadd, hinj, W, hW, hzW, ?_, ε, hε, ?_⟩
  · intro x hx
    exact (hWU' hx).1
  · intro x hx hxpos t ht
    obtain ⟨hUt, hhalf, hderg, hstrict⟩ := hmain x hx hxpos t ht
    refine ⟨hUt.1, hhalf, ?_, hstrict⟩
    rw [← hAgf ⟨hA₀A hUt.2, hhalf, mem_univ _⟩]
    exact hderg

end DifferentialGeometry.Manifold.BoundaryCollar
