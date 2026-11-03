module

public import DifferentialGeometry.Analysis.Calculus.Retraction.Ball
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis.Calculus

theorem lipschitzWith_dense_extend
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [CompleteSpace Y]
    {D : Set X} (hD : Dense D) {F : D → Y} {K : ℝ≥0}
    (hF : LipschitzWith K F) :
    LipschitzWith K (Dense.extend hD F) := by
  have hG : Continuous (Dense.extend hD F) :=
    (hD.uniformContinuous_extend hF.uniformContinuous).continuous
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  have hclosed : IsClosed
      {p : X × X | dist (Dense.extend hD F p.1) (Dense.extend hD F p.2) ≤
        (K : ℝ) * dist p.1 p.2} := by
    refine isClosed_le ?_ ?_
    · exact (hG.comp continuous_fst).dist (hG.comp continuous_snd)
    · exact continuous_const.mul (continuous_fst.dist continuous_snd)
  have hsub : D ×ˢ D ⊆
      {p : X × X | dist (Dense.extend hD F p.1) (Dense.extend hD F p.2) ≤
        (K : ℝ) * dist p.1 p.2} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change dist (Dense.extend hD F x) (Dense.extend hD F y) ≤
      (K : ℝ) * dist x y
    rw [hD.extend_eq hF.continuous ⟨x, hx⟩,
      hD.extend_eq hF.continuous ⟨y, hy⟩]
    simpa [Subtype.dist_eq] using hF.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  have hdense : Dense (D ×ˢ D) := hD.prod hD
  have hmem : (x, y) ∈ closure (D ×ˢ D) := by
    rw [hdense.closure_eq]
    exact mem_univ _
  exact (closure_minimal hsub hclosed) hmem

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
  have hG : LipschitzWith K (Dense.extend hD F) := lipschitzWith_dense_extend hD hF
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
