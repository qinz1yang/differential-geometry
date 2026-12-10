module

public import DifferentialGeometry.Analysis.Calculus.Retraction.Ball
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Contracting

public section

noncomputable section

open Set Metric Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis.FunctionalAnalysis.FixedPoint

open DifferentialGeometry.Analysis.Calculus

theorem tendsto_of_projected_fixed_points
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} (P : ℕ → E →L[ℝ] E)
    (hP : ∀ x, Tendsto (fun N => P N x) atTop (𝓝 x))
    (hPnorm : ∀ N, ‖P N‖ ≤ 1)
    {u : E} (hu : F u = u) {uN : ℕ → E}
    (huN : ∀ N, P N (F (uN N)) = uN N)
    {L : ℝ≥0} (hsmall : L < 1)
    (hLip : ∀ N, ‖F (uN N) - F u‖ ≤ (L : ℝ) * ‖uN N - u‖) :
    Tendsto uN atTop (𝓝 u) := by
  have herr : Tendsto (fun N => ‖P N (F u) - F u‖) atTop (𝓝 0) := by
    have hsub : Tendsto (fun N => P N (F u) - F u) atTop (𝓝 (F u - F u)) :=
      (hP (F u)).sub tendsto_const_nhds
    have hsub0 : Tendsto (fun N => P N (F u) - F u) atTop (𝓝 0) := by
      simpa using hsub
    simpa only [norm_zero] using hsub0.norm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ N, ‖uN N - u‖ ≤
      (1 - (L : ℝ))⁻¹ * ‖P N (F u) - F u‖ := by
    intro N
    have htriangle : ‖uN N - u‖ ≤
        ‖P N (F (uN N)) - P N (F u)‖ + ‖P N (F u) - F u‖ := by
      calc ‖uN N - u‖ = ‖(P N (F (uN N)) - P N (F u)) +
            (P N (F u) - F u)‖ := by rw [huN N, hu]; abel_nf
        _ ≤ _ := norm_add_le _ _
    have hPN : ‖P N (F (uN N)) - P N (F u)‖ ≤ (L : ℝ) * ‖uN N - u‖ := by
      calc ‖P N (F (uN N)) - P N (F u)‖
          = ‖P N (F (uN N) - F u)‖ := by rw [map_sub]
        _ ≤ ‖P N‖ * ‖F (uN N) - F u‖ := (P N).le_opNorm _
        _ ≤ 1 * ‖F (uN N) - F u‖ :=
            mul_le_mul_of_nonneg_right (hPnorm N) (norm_nonneg _)
        _ ≤ 1 * ((L : ℝ) * ‖uN N - u‖) := by
            gcongr
            exact hLip N
        _ = (L : ℝ) * ‖uN N - u‖ := by ring
    have hpos : (0 : ℝ) < 1 - (L : ℝ) :=
      sub_pos.mpr (by exact_mod_cast hsmall)
    have hineq : (1 - (L : ℝ)) * ‖uN N - u‖ ≤ ‖P N (F u) - F u‖ := by
      nlinarith only [htriangle, hPN]
    calc ‖uN N - u‖ = (1 - (L : ℝ))⁻¹ * ((1 - (L : ℝ)) * ‖uN N - u‖) := by
          field_simp [hpos.ne']
      _ ≤ (1 - (L : ℝ))⁻¹ * ‖P N (F u) - F u‖ :=
          mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hpos.le)
  refine squeeze_zero (fun N => norm_nonneg _) hbound ?_
  simpa using herr.const_mul ((1 - (L : ℝ))⁻¹)

theorem exists_projected_fixed_point_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : ℕ → E →L[ℝ] E) (hP : ∀ x, Tendsto (fun N => P N x) atTop (𝓝 x))
    (hPnorm : ∀ N, ‖P N‖ ≤ 1)
    {F : E → E} {R : ℝ} {L : ℝ≥0}
    (hR : 0 ≤ R)
    (hL : LipschitzOnWith L F (Metric.closedBall 0 R))
    (hsmall : L < 1)
    (hmap : ∀ N, MapsTo (fun x => P N (F x))
      (Metric.closedBall 0 R) (Metric.closedBall 0 R)) :
    ∃ u ∈ Metric.closedBall 0 R, F u = u ∧ ∃ uN : ℕ → E,
      (∀ N, uN N ∈ Metric.closedBall 0 R) ∧
      (∀ N, P N (F (uN N)) = uN N) ∧ Tendsto uN atTop (𝓝 u) := by
  classical
  let ρ : E → E := fun x => ballRetraction R x
  have hρ : LipschitzWith 1 ρ := lipschitzWith_one_ballRetraction hR
  have hρmem : ∀ x, ρ x ∈ Metric.closedBall 0 R := by
    intro x
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ballRetraction_mem_closedBall hR x
  have hρid : ∀ x ∈ Metric.closedBall 0 R, ρ x = x := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact ballRetraction_eq_self_of_mem hx
  have hFρ : LipschitzWith L (fun x => F (ρ x)) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have hρdist : ‖ρ x - ρ y‖ ≤ ‖x - y‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hρ.dist_le_mul x y
    calc ‖F (ρ x) - F (ρ y)‖ ≤ (L : ℝ) * ‖ρ x - ρ y‖ := by
          simpa only [dist_eq_norm] using
            hL.dist_le_mul (ρ x) (hρmem x) (ρ y) (hρmem y)
      _ ≤ (L : ℝ) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left hρdist L.coe_nonneg
  let F' : E → E := fun x => ρ (F (ρ x))
  have hF' : LipschitzWith L F' := by
    have hcomp : LipschitzWith (1 * L) (fun x => ρ (F (ρ x))) := hρ.comp hFρ
    simpa only [one_mul] using hcomp
  have hcontr : ContractingWith L F' := ⟨hsmall, hF'⟩
  let u : E := ContractingWith.efixedPoint F' hcontr 0 (edist_ne_top _ _)
  have hufix : F' u = u :=
    ContractingWith.efixedPoint_isFixedPt hcontr (edist_ne_top _ _)
  have hu_mem : u ∈ Metric.closedBall 0 R := by
    rw [← hufix]
    exact hρmem (F (ρ u))
  have huρ : ρ u = u := hρid u hu_mem
  have hFu : F u ∈ Metric.closedBall 0 R := by
    refine Metric.isClosed_closedBall.mem_of_tendsto (hP (F u)) ?_
    exact Eventually.of_forall fun N => hmap N hu_mem
  have huval : F u = u := by
    have hρFu : ρ (F u) = F u := hρid (F u) hFu
    calc F u = ρ (F u) := hρFu.symm
      _ = ρ (F (ρ u)) := by rw [huρ]
      _ = u := hufix
  have hP_lip : ∀ N, LipschitzWith 1 (P N) := by
    intro N
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    calc ‖P N x - P N y‖ = ‖P N (x - y)‖ := by rw [map_sub]
      _ ≤ ‖P N‖ * ‖x - y‖ := (P N).le_opNorm _
      _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (hPnorm N) (norm_nonneg _)
      _ = ‖x - y‖ := one_mul _
  let G' : ℕ → E → E := fun N x => ρ (P N (F (ρ x)))
  have hG' : ∀ N, LipschitzWith L (G' N) := by
    intro N
    have hcomp : LipschitzWith (1 * (1 * L)) (G' N) :=
      hρ.comp ((hP_lip N).comp hFρ)
    simpa only [one_mul] using hcomp
  have hcontrN : ∀ N, ContractingWith L (G' N) := fun N => ⟨hsmall, hG' N⟩
  let uN : ℕ → E := fun N =>
    ContractingWith.efixedPoint (G' N) (hcontrN N) 0 (edist_ne_top _ _)
  have huN_mem : ∀ N, uN N ∈ Metric.closedBall 0 R := by
    intro N
    dsimp only [uN]
    rw [← ContractingWith.efixedPoint_isFixedPt (hcontrN N) (x := (0 : E)) (edist_ne_top (0 : E) _)]
    exact hρmem (P N (F (ρ (uN N))))
  have huNfix : ∀ N, P N (F (uN N)) = uN N := by
    intro N
    dsimp only [uN]
    have hfix := ContractingWith.efixedPoint_isFixedPt (hcontrN N) (x := (0 : E)) (edist_ne_top (0 : E) _)
    have hρu : ρ (uN N) = uN N := hρid (uN N) (huN_mem N)
    have hPF : P N (F (uN N)) ∈ Metric.closedBall 0 R := hmap N (huN_mem N)
    have hρPF : ρ (P N (F (uN N))) = P N (F (uN N)) := hρid _ hPF
    calc P N (F (uN N)) = ρ (P N (F (uN N))) := hρPF.symm
      _ = ρ (P N (F (ρ (uN N)))) := by rw [hρu]
      _ = uN N := hfix
  have hconv : Tendsto uN atTop (𝓝 u) := by
    refine tendsto_of_projected_fixed_points P hP hPnorm huval huNfix hsmall (fun N => ?_)
    simpa only [dist_eq_norm] using hL.dist_le_mul (uN N) (huN_mem N) u hu_mem
  exact ⟨u, hu_mem, huval, uN, huN_mem, huNfix, hconv⟩

end DifferentialGeometry.Analysis.FunctionalAnalysis.FixedPoint

end
