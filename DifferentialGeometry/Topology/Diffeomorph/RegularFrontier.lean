module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Diffeomorph

private theorem fderiv_comp_symm_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₘ[ℝ] E) {G : E → ℝ} (hG : ContDiff ℝ ∞ G)
    {p : E} (hp : fderiv ℝ G p ≠ 0) : fderiv ℝ (G ∘ e.symm) (e p) ≠ 0 := by
  intro hz
  have hc := fderiv_comp p
    ((hG.comp e.symm.contDiff).differentiable (by simp)).differentiableAt
    (e.contDiff.differentiable (by simp)).differentiableAt
  have he : (G ∘ e.symm) ∘ e = G := by
    funext q
    simp only [Function.comp_apply, _root_.Diffeomorph.symm_apply_apply]
  rw [he, hz, ContinuousLinearMap.zero_comp] at hc
  exact hp hc

theorem exists_local_regular_definingFunction_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₘ[ℝ] E) {D : Set E}
    (hD : ∀ p ∈ frontier D, ∃ (N : Set E) (G : E → ℝ),
      IsOpen N ∧ p ∈ N ∧ ContDiff ℝ ∞ G ∧ fderiv ℝ G p ≠ 0 ∧
      ∀ q ∈ N, (q ∈ D ↔ 0 ≤ G q) ∧
        (q ∈ interior D ↔ 0 < G q) ∧ (q ∈ frontier D ↔ G q = 0)) :
    ∀ p ∈ frontier (e '' D), ∃ (N : Set E) (G : E → ℝ),
      IsOpen N ∧ p ∈ N ∧ ContDiff ℝ ∞ G ∧ fderiv ℝ G p ≠ 0 ∧
      ∀ q ∈ N, (q ∈ e '' D ↔ 0 ≤ G q) ∧
        (q ∈ interior (e '' D) ↔ 0 < G q) ∧
        (q ∈ frontier (e '' D) ↔ G q = 0) := by
  have hi : interior (e '' D) = e '' interior D :=
    (e.toHomeomorph.image_interior D).symm
  have hf : frontier (e '' D) = e '' frontier D :=
    (e.toHomeomorph.image_frontier D).symm
  have hm (A : Set E) (q : E) : q ∈ e '' A ↔ e.symm q ∈ A :=
    Set.mem_image_equiv
  intro p hp
  obtain ⟨N, G, hN, hpN, hG, hreg, hsides⟩ := hD (e.symm p) ((hm _ p).mp (hf ▸ hp))
  refine ⟨e.symm ⁻¹' N, G ∘ e.symm, hN.preimage e.symm.continuous,
    hpN, hG.comp e.symm.contDiff, ?_, ?_⟩
  · simpa only [_root_.Diffeomorph.apply_symm_apply] using
      fderiv_comp_symm_ne_zero e hG hreg
  · intro q hq
    rw [hi, hf, hm D q, hm (interior D) q, hm (frontier D) q]
    exact hsides (e.symm q) hq

end DifferentialGeometry.Topology.Diffeomorph
