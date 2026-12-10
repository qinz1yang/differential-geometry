module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.AffineMajorant
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.AddCircleTameComposition

public section

noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff ENNReal BigOperators NNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem exists_lp_h2_composition_bound_of_bounded_range
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (F : (ι → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (R : ℝ) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure Ω) [IsFiniteMeasure μ] {p : ℝ≥0∞}
      {u : Ω → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 2)},
      MemLp u p μ → ∀ (a : Ω → Tensor.SobolevScale.TensorHs g 0 0 1), AEStronglyMeasurable a μ →
      (∀ᵐ t ∂μ, ‖P (u t)‖ ≤ R) →
      (∀ᵐ t ∂μ, ∀ x, scalarH1ToContinuous g (a t) x =
        F (scalarH1PiToContinuous g (P (u t)) x)) →
      ∃ v : Lp (Tensor.SobolevScale.TensorHs g 0 0 2) p μ,
        (fun t => J (v t)) =ᵐ[μ] a ∧ ∀ᵐ t ∂μ, ‖v t‖ ≤ C * (1 + ‖u t‖) := by
  intro J P
  let A := scalarH1PiToContinuous (ι := ι) g
  let K : Set (ι → ℝ) := Metric.closedBall 0 (‖A‖ * R)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C, hC, hc⟩ := AddCircle.exists_lp_scalarH2_composition_bound_of_h1_bound
    (Ω := Ω) (ι := ι) g F hF.contDiffOn isOpen_univ hK (subset_univ K)
    ((Fintype.card ι : ℝ) * R)
  refine ⟨C * (1 + Fintype.card ι), mul_nonneg hC (by positivity), ?_⟩
  intro μ _ p u hu a ha hbound heval
  have hrange : ∀ᵐ t ∂μ, range (A (P (u t))) ⊆ K := by
    filter_upwards [hbound] with t ht
    rintro y ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((A (P (u t))).norm_coe_le_norm x).trans
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg A)))
  have hsum : ∀ᵐ t ∂μ, (∑ i, ‖J ((u t).ofLp i)‖) ≤ (Fintype.card ι : ℝ) * R := by
    filter_upwards [hbound] with t ht
    calc
      _ ≤ ∑ _i : ι, ‖P (u t)‖ := Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le _ i)
      _ = (Fintype.card ι : ℝ) * ‖P (u t)‖ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  obtain ⟨v, hv, hnorm⟩ := hc μ hu a ha hrange hsum heval
  refine ⟨v, hv, ?_⟩
  filter_upwards [hnorm] with t ht
  have hsum' : (∑ i, ‖u t i‖) ≤ (Fintype.card ι : ℝ) * ‖u t‖ := by
    calc
      _ ≤ ∑ _i : ι, ‖u t‖ := Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le _ i)
      _ = _ := by simp
  exact ht.trans (by nlinarith [mul_nonneg hC (norm_nonneg (u t))])

theorem exists_timeL2_h2_composition_bound_of_bounded_range
    {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (F : (ι → ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (R : ℝ) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ 2)
    let P := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ)
      (u : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 2)) T)
      (a : ℝ → Tensor.SobolevScale.TensorHs g 0 0 1),
      AEStronglyMeasurable a (timeMeasure T) →
      (∀ᵐ t ∂timeMeasure T, ‖P (u t)‖ ≤ R) →
      (∀ᵐ t ∂timeMeasure T, ∀ x, scalarH1ToContinuous g (a t) x =
        F (scalarH1PiToContinuous g (P (u t)) x)) →
      ∃ v : timeL2 (Tensor.SobolevScale.TensorHs g 0 0 2) T,
        (fun t => J (v t)) =ᵐ[timeMeasure T] a ∧
        ‖v‖ ≤ C * (Real.sqrt T + ‖u‖) := by
  intro J P
  obtain ⟨C, hC, hc⟩ := exists_lp_h2_composition_bound_of_bounded_range
    (Ω := ℝ) (ι := ι) g F hF R
  refine ⟨C, hC, ?_⟩
  intro T u a ha hbound heval
  obtain ⟨v, hv, hnorm⟩ := hc (timeMeasure T) (Lp.memLp u) a ha hbound heval
  refine ⟨v, hv, ?_⟩
  have hb : ∀ᵐ t ∂timeMeasure T, ‖v t‖ ≤ C * ‖u t‖ + C := by
    filter_upwards [hnorm] with t ht
    calc
      ‖v t‖ ≤ C * (1 + ‖u t‖) := ht
      _ = C * ‖u t‖ + C := by ring
  calc
    ‖v‖ ≤ C * ‖u‖ + Real.sqrt T * C :=
      timeL2_norm_le_of_ae_affine_bound v u hC hC hb
    _ = C * (Real.sqrt T + ‖u‖) := by ring

end DifferentialGeometry.Analysis.Sobolev
