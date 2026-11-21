module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.TerminalCubicBarrier

@[expose] public section


open DifferentialGeometry.Analysis.Parabolic

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem pos_at_right_of_nonneg_of_parabolicUpperSupport
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {T : ℝ} (hT : 0 < T)
    {u : ℝ → M → ℝ}
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ (univ : Set M)))
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ y, 0 ≤ u t y)
    (hsupport : ∀ B ∈ Ioo 0 T, ∀ t ∈ Ioc 0 B, ∀ y,
      Nonempty (ParabolicUpperSupportAt G B (fun _ _ => 0) u t y))
    (x : M) (h0 : 0 < u 0 x)
    (hcut : ∃ (K : Set M) (f : M → ℝ) (D ℓ ρ : ℝ),
      IsCompact K ∧ x ∈ K ∧ (∀ y, y ∈ K → y ≠ x → 0 < u 0 y) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ 0 < f x ∧
      (∀ y, y ∉ K → f y ≤ 0) ∧ 0 < ℓ ∧ 0 < ρ ∧
      (∀ t ∈ Ioo 0 T, ∀ y, 0 < f y →
        -D ≤ heatOperatorWithDrift G t (fun _ => 0) f y) ∧
      (∀ t ∈ Ioo 0 T, ∀ y, 0 < f y →
        4 * ℓ * (ρ ^ 2 - f y) ≤
          (G.metric t).inner y (gradientAt G t f y) (gradientAt G t f y))) :
    0 < u T x := by
  obtain ⟨K, f, D, ℓ, ρ, hK, hxK, hu0K, hf, hfx, hfout, hℓ, hρ, hL, he⟩ := hcut
  have hu0K' : ∀ y, y ∈ K → 0 < u 0 y := by
    intro y hy
    by_cases hyx : y = x
    · simpa only [hyx] using h0
    · exact hu0K y hy hyx
  have hu0 : Continuous (u 0) := by
    apply continuousOn_univ.mp
    exact hu.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨⟨le_rfl, hT.le⟩, mem_univ y⟩)
  obtain ⟨ε, hε, hinit⟩ := DifferentialGeometry.Analysis.exists_pos_mul_cube_le_of_compact hK ⟨x, hxK⟩
    hf.continuous.continuousOn hu0.continuousOn hu0K' 
    (fun y _ => hnonneg 0 ⟨le_rfl, hT.le⟩ y) hfout
  have hutime : ContinuousOn (fun s => u s x) (Icc 0 T) :=
    hu.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, mem_univ x⟩)
  have huend : ContinuousWithinAt (fun s => u s x) (Iio T) T := by
    have hend := hutime T ⟨hT.le, le_rfl⟩
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE hT] at hend
    exact hend.mono_left (nhdsWithin_mono T Iio_subset_Iic_self)
  have hterminal := local_cubic_barrier_positive_at_terminal G (fun _ _ => 0)
    hT hε hℓ hρ hf K hK hfout
    (hu.mono (prod_mono Ico_subset_Icc_self (subset_univ K)))
    (fun t ht => hnonneg t ⟨ht.1, ht.2.le⟩) hinit hsupport hL he hfx huend
  exact hterminal.2

end DifferentialGeometry.Analysis.Parabolic
