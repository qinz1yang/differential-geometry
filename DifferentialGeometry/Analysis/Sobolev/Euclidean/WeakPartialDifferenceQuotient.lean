module

public import DifferentialGeometry.Analysis.Sobolev.Tools.CutoffDiffQuotLp
public import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotientProductWeakLimitLocal
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "E" => EuclideanSpace ℝ (Fin m)

theorem exists_ae_hasWeakPartialDeriv_family_norm_le_of_diffQuot
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    {Ω : Set E} (hΩ : IsOpen Ω)
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    {Ω₀ : Set E} (hΩ₀ : IsOpen Ω₀) (hηone : ∀ z ∈ Ω₀, η z = 1)
    (As : Fin m → X →L[ℝ] Lp ℝ 2 (volume.restrict Ω)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (u : Lp X 2 μ) {δ C : ℝ}, 0 ≤ C → 0 < δ →
      Metric.cthickening δ (tsupport η) ⊆ Ω →
      (∀ (k : Fin m) (h : ℝ), |h| ≤ δ →
        (∫ t, (∑ i, ∫ z, (η z * diffQuot k h (As i (u t)) z) ^ 2) ∂μ) ≤ C) →
      ∀ i k : Fin m,
      ∃ v : Lp ℝ 2 (μ.prod (volume.restrict Ω₀)),
        ‖v‖ ≤ Real.sqrt C + L * ‖As i‖ * ‖u‖ ∧
        ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
          (fun z => v (t, z)) (As i (u t)) Ω₀ := by
  obtain ⟨L, hL, hinverse⟩ :=
    exists_ae_hasWeakPartialDeriv_of_integral_sq_diffQuot_cutoff_le
      (μ := μ) (hη.of_le (by simp)) hηc
  refine ⟨L, hL, ?_⟩
  intro u δ C hC hδ hroom hbound i k
  let w := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    ((As i).compLpL 2 μ u)
  have hw : MemLp w 2 (μ.prod (volume.restrict Ω)) := Lp.memLp w
  have hnorm : ∀ h : ℝ, 0 < |h| → |h| ≤ δ →
      (∫ t, (∫ z, (η z * diffQuot k h (fun y => w (t, y)) z) ^ 2) ∂μ) ≤ C := by
    intro h hhpos hh
    have hroomh : Metric.cthickening |h| (tsupport η) ⊆ Ω :=
      (Metric.cthickening_mono hh _).trans hroom
    have heq := integral_sq_cutoff_diffQuot_uncurry_compLpL
      hΩ.measurableSet (As i) u η k h hroomh
    have hI := fun j : Fin m =>
      integrable_integral_sq_cutoff_diffQuot_comp hΩ.measurableSet
        (hη.continuous.memLp_of_hasCompactSupport hηc) k h hroomh (As j) (Lp.memLp u)
    have hmono :
        (∫ t, (∫ z, (η z * diffQuot k h (fun y => w (t, y)) z) ^ 2) ∂μ) ≤
          ∫ t, (∑ j, ∫ z, (η z * diffQuot k h (As j (u t)) z) ^ 2) ∂μ := by
      rw [heq]
      apply integral_mono (hI i) (integrable_finsetSum _ fun j _ => hI j)
      intro t
      dsimp only
      let f := fun j => ∫ z, (η z * diffQuot k h (As j (u t)) z) ^ 2
      have hf : ∀ j ∈ Finset.univ, 0 ≤ f j := fun _ _ => integral_nonneg fun z => sq_nonneg _
      exact Finset.single_le_sum (s := Finset.univ) hf (Finset.mem_univ i)
    exact hmono.trans (hbound k h hh)
  have hwcoe : ∀ᵐ t ∂μ,
      (fun z => w (t, z)) =ᵐ[volume.restrict Ω] (As i (u t) : E → ℝ) :=
    Lp.uncurry_compLpL_coeFn (μ := μ) (ν := volume.restrict Ω)
      (by norm_num) (As i) u
  obtain ⟨v, hv, hvweak⟩ :=
    hinverse hΩ.measurableSet hΩ₀ hηone hw k hδ hroom hnorm
  have hwnorm : ‖w‖ ≤ ‖As i‖ * ‖u‖ := by
    calc
      ‖w‖ = ‖(As i).compLpL 2 μ u‖ :=
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).norm_map _
      _ ≤ ‖(As i).compLpL 2 μ‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖As i‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le (As i)) (norm_nonneg _)
  refine ⟨v, ?_, ?_⟩
  · calc
      ‖v‖ ≤ Real.sqrt C + L * (eLpNorm w 2 (μ.prod (volume.restrict Ω))).toReal := hv
      _ = Real.sqrt C + L * ‖w‖ := by rw [Lp.norm_def]
      _ ≤ Real.sqrt C + L * (‖As i‖ * ‖u‖) := by
        have h := mul_le_mul_of_nonneg_left hwnorm hL
        linarith
      _ = Real.sqrt C + L * ‖As i‖ * ‖u‖ := by ring
  · have hΩ₀Ω : Ω₀ ⊆ Ω := by
      intro z hz
      apply hroom
      exact Metric.self_subset_cthickening _
        (subset_tsupport η (by change η z ≠ 0; rw [hηone z hz]; norm_num))
    filter_upwards [hvweak, hwcoe] with t ht hwt
    intro ψ hψ hψc hψs
    have hsource := (hwt.filter_mono (ae_mono (Measure.restrict_mono hΩ₀Ω le_rfl)))
    have he := ht ψ hψ hψc hψs
    have heq : (∫ z in Ω₀, w (t, z) * fderiv ℝ ψ z (EuclideanSpace.single k 1)) =
        ∫ z in Ω₀, As i (u t) z * fderiv ℝ ψ z (EuclideanSpace.single k 1) := by
      exact integral_congr_ae (hsource.mono fun z hz =>
        congrArg (fun y : ℝ => y * fderiv ℝ ψ z (EuclideanSpace.single k 1)) hz)
    exact heq.symm.trans he

end DifferentialGeometry.Analysis.Sobolev.Euclidean
