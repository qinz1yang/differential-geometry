module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Curvature.CurvatureRadius
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem curvatureRadius_eq_two_of_sectional_eq_neg_quarter
    (hfin : 2 ≤ Module.finrank ℝ E) (g : SmoothRiemannianMetric I M)
    (hsec : ∀ (x : M) (X Y : TangentSpace I x),
      metricRm04StandardAt g x X Y Y X =
        -(1 / 4 : ℝ) * (g.inner x X X * g.inner x Y Y - g.inner x X Y ^ 2)) :
    ∀ x, curvatureRadius g x = ENNReal.ofReal 2 := by
  intro x
  refine le_antisymm ?_ ?_
  · have h1 : 1 < Module.finrank ℝ E := by omega
    have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨v, hv⟩ : ∃ v : E, v ≠ 0 := @exists_ne E hnt 0
    obtain ⟨w, hvw⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) h1 hv
    have hden : 0 < sectionalCurvatureDenominator g x v w :=
      Riemann.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hvw
    have hle := curvatureRadius_le_of_metricRm04StandardAt_le (I := I) g
      (p := x) (q := x) (R := 2) (by norm_num)
      (by rw [riemannianEDistOf_self]; exact bot_le) v w hden ?_
    · simpa using hle
    · rw [hsec x v w]
      rw [show -((2 : ℝ) ^ 2)⁻¹ = -(1 / 4 : ℝ) by norm_num]
      unfold sectionalCurvatureDenominator
      rfl
  · unfold curvatureRadius
    refine le_iSup_of_le 2 (le_iSup_of_le (by norm_num) (le_iSup_of_le ?_ le_rfl))
    intro q hq v w
    rw [hsec q v w, show -((2 : ℝ) ^ 2)⁻¹ = -(1 / 4 : ℝ) by norm_num]

end DifferentialGeometry.Geometry
