module

public import DifferentialGeometry.Analysis.Calculus.Interpolation.RadialContraction

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Manifold Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

theorem exists_supported_vertical_compression
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [CompactSpace N]
    {r R ε : ℝ} (hr : 0 < r) (hrR : r < R) (hε : 0 < ε) :
    ∃ C : Diffeomorph (J.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) (N × ℝ) (N × ℝ) ∞,
      (∀ q : N × ℝ, |q.2| ≤ r → |(C q).2| < ε) ∧
      ∃ K : Set (N × ℝ), IsCompact K ∧ K ⊆ univ ×ˢ Ioo (-R) R ∧
        EqOn C id Kᶜ ∧ EqOn C.symm id Kᶜ := by
  let R' := (r + R) / 2
  have hrR' : r < R' := by dsimp only [R']; linarith
  have hR'R : R' < R := by dsimp only [R']; linarith
  obtain ⟨D, _, _, _, _, hshrink, hfix⟩ :=
    DifferentialGeometry.Analysis.exists_compact_flow_contracting_closedBall (E := ℝ) hr hrR'
  let T := max 0 (Real.log (r / ε)) + 1
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hsmall : Real.exp (-T) * r < ε := by
    have hlog : Real.log (r / ε) < T := by
      dsimp only [T]; linarith [le_max_right 0 (Real.log (r / ε))]
    have hexp : r / ε < Real.exp T := by rwa [← Real.log_lt_iff_lt_exp (div_pos hr hε)]
    rw [Real.exp_neg]
    apply (inv_mul_lt_iff₀ (Real.exp_pos T)).mpr
    nlinarith [(div_lt_iff₀ hε).mp hexp]
  let C : Diffeomorph (J.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) (N × ℝ) (N × ℝ) ∞ :=
    (Diffeomorph.refl J N ∞).prodCongr (D T)
  refine ⟨C, ?_, univ ×ˢ Icc (-R') R', isCompact_univ.prod isCompact_Icc,
    ?_, ?_, ?_⟩
  · intro q hq
    change |(D T) q.2| < ε
    rw [hshrink T q.2 hT (by simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs] using hq),
      smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le).trans_lt hsmall
  · rintro q ⟨_, hq⟩
    exact ⟨mem_univ _, by linarith [hq.1], by linarith [hq.2]⟩
  · intro q hq
    have hnot : q.2 ∉ closedBall (0 : ℝ) R' := by
      intro hx
      exact hq ⟨mem_univ _,
        (abs_le.mp (by simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs] using hx)).1,
        (abs_le.mp (by simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs] using hx)).2⟩
    change ((Diffeomorph.refl J N ∞).prodCongr (D T)) q = q
    rw [Diffeomorph.coe_prodCongr]
    exact Prod.ext rfl (hfix T q.2 hnot).1
  · intro q hq
    have hnot : q.2 ∉ closedBall (0 : ℝ) R' := by
      intro hx
      exact hq ⟨mem_univ _,
        (abs_le.mp (by simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs] using hx)).1,
        (abs_le.mp (by simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs] using hx)).2⟩
    change ((Diffeomorph.refl J N ∞).prodCongr (D T)).symm q = q
    rw [Diffeomorph.prodCongr_symm, Diffeomorph.coe_prodCongr]
    exact Prod.ext rfl (hfix T q.2 hnot).2

end DifferentialGeometry.Topology.Manifold
