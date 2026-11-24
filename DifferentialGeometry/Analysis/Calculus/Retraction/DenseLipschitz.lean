module

public import DifferentialGeometry.Analysis.Calculus.Retraction.Ball
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_lipschitzWith_denseExtension_ballRetraction
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [CompleteSpace Y]
    {D : Set X} (hD : Dense D) {R : ℝ} (hR : 0 ≤ R)
    (hD_ball : ∀ x ∈ D, ballRetraction R x ∈ D)
    {F : D → Y} {K : ℝ≥0} (hF : LipschitzWith K F) :
    ∃ G : X → Y,
      G = (fun x => Dense.extend hD F (ballRetraction R x)) ∧
      LipschitzWith K G ∧
      (∀ x : D, G x = F ⟨ballRetraction R x, hD_ball x x.2⟩) ∧
      (∀ x : D, ‖(x : X)‖ ≤ R → G x = F x) ∧
      ∀ H : X → Y, LipschitzWith K H →
        (∀ x : D, H x = F ⟨ballRetraction R x, hD_ball x x.2⟩) → H = G := by
  have hG : LipschitzWith K (Dense.extend hD F) := Dense.lipschitzWith_extend hD hF
  refine ⟨fun x => Dense.extend hD F (ballRetraction R x), rfl, ?_, ?_, ?_, ?_⟩
  · have h := hG.comp (lipschitzWith_one_ballRetraction hR)
    rw [mul_one] at h
    exact h
  · intro x
    exact hD.extend_eq hF.continuous
      ⟨ballRetraction R x, hD_ball x x.2⟩
  · intro x hx
    change Dense.extend hD F (ballRetraction R x) = F x
    rw [ballRetraction_eq_self_of_mem hx]
    exact hD.extend_eq hF.continuous x
  · intro H hH hagree
    refine Continuous.ext_on hD hH.continuous ?_ ?_
    · exact hG.continuous.comp (lipschitzWith_one_ballRetraction hR).continuous
    · intro x hx
      change H x = Dense.extend hD F (ballRetraction R x)
      rw [hagree ⟨x, hx⟩]
      exact (hD.extend_eq hF.continuous
        ⟨ballRetraction R x, hD_ball x hx⟩).symm

end DifferentialGeometry.Analysis.Calculus
