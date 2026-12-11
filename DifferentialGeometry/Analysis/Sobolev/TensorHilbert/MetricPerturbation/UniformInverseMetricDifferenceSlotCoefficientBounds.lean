module

public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.UniformClass
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.MetricComparisonEndomorphismFieldJetBounds
public import DifferentialGeometry.Analysis.Spectral.CurvatureActionBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2PointwiseUniform

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le)
open DifferentialGeometry.Geometry.Metric.Volume
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def invJetGrid
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (i : ℕ) (x : M) : ℝ :=
  ∑ n ∈ Finset.range (i + 1),
    ∑ e ∈ Finset.Nat.antidiagonalTuple n i,
      ∏ m : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 (e m) T).toSection x)

theorem exists_uniform_inverseMetricDifferenceSlotCoefficient_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M),
          ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 2 2 x
                ((inverseMetricDifferenceSlotCoefficient (I := I) g g₁).toSection x) ≤
              (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2) ∧
            (∑ j ∈ Finset.range 3,
              ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
              (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2 := by
  classical
  obtain ⟨Kcurv, hKcurv⟩ :=
    exists_uniform_curvature_action_parameters (I := I) (M := M) gBase hΛ
  have hdim : Module.finrank ℝ E / 2 + 2 = 3 := by
    rw [hDim]
  obtain ⟨hCpt, hmorrey⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.morreyTwoC_spec (I := I) (M := M) gBase
      (le_trans zero_le_one hΛ) hdim
  obtain ⟨Cinv, hCinv, hinv⟩ :=
    invDiff_grid_uniform (I := I) (M := M)
      (show (1 / 2 : ℝ) < 1 by norm_num)
  let Cpt : ℝ := DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.morreyTwoC (I := I) (M := M) gBase Λ
  let Cop : ℝ := hs2OpActionC Cpt Kcurv.rankTwo
  let Ch : ℝ := h2CovsumC Kcurv.rankTwo
  let ρ : ℝ := min 1 (4 * Cop)⁻¹
  let vol : ℝ := volCompareC (E := E) Λ *
    ((riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ).toReal
  let n : ℝ := Module.finrank ℝ E
  let Kpt : ℝ := (2 * n * Cop) ^ 2
  let K₀ : ℝ := Kpt * vol
  let K₁ : ℝ := Cinv 1 *
    rankTwoGridC (E := E) (I := I) (M := M) gBase Λ 1 Ch * Ch ^ 2
  let K₂ : ℝ := Cinv 2 *
    rankTwoGridC (E := E) (I := I) (M := M) gBase Λ 2 Ch * Ch ^ 2
  let K : ℝ := Kpt + K₀ + K₁ + K₂
  have hCpt' : 0 ≤ Cpt := by simpa only [Cpt] using hCpt
  have hCop : 0 < Cop := by
    dsimp only [Cop]
    exact hs2OpActionC_pos hCpt' Kcurv.rankTwo
  have hCh : 0 ≤ Ch := by
    dsimp only [Ch]
    exact h2CovsumC_nonneg Kcurv.rankTwo
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    exact lt_min (by norm_num) (inv_pos.mpr (mul_pos (by norm_num) hCop))
  have hvol : 0 ≤ vol := by
    dsimp only [vol]
    exact mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  have hn : 0 ≤ n := by
    dsimp only [n]
    exact Nat.cast_nonneg _
  have hKpt : 0 ≤ Kpt := sq_nonneg _
  have hK₀ : 0 ≤ K₀ := mul_nonneg hKpt hvol
  have hK₁ : 0 ≤ K₁ := by
    dsimp only [K₁]
    exact mul_nonneg
      (mul_nonneg (hCinv 1)
        (rank_two_grid_nonneg (E := E) (I := I) (M := M)
          gBase Λ 1 Ch))
      (sq_nonneg Ch)
  have hK₂ : 0 ≤ K₂ := by
    dsimp only [K₂]
    exact mul_nonneg
      (mul_nonneg (hCinv 2)
        (rank_two_grid_nonneg (E := E) (I := I) (M := M)
          gBase Λ 2 Ch))
      (sq_nonneg Ch)
  have hK : 0 ≤ K :=
    add_nonneg (add_nonneg (add_nonneg hKpt hK₀) hK₁) hK₂
  have hKpt_le : Kpt ≤ K := by
    calc
      Kpt ≤ Kpt + K₀ := le_add_of_nonneg_right hK₀
      _ ≤ Kpt + K₀ + K₁ := le_add_of_nonneg_right hK₁
      _ ≤ K := le_add_of_nonneg_right hK₂
  have hKsum_le : K₀ + K₁ + K₂ ≤ K := by
    calc
      K₀ + K₁ + K₂ ≤ Kpt + (K₀ + K₁ + K₂) := le_add_of_nonneg_left hKpt
      _ = K := by simp only [K, add_assoc]
  refine ⟨ρ, Real.sqrt K, hρ, Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet T g₁ hT htie
  have hjet1 := hjet 1 (by norm_num)
  have hjet2 := hjet 2 (by norm_num)
  have hact : IsCurvAction0 (I := I) (M := M) g 2 Kcurv.rankTwo :=
    (hKcurv.bounds g hEq hjet).1
  have hmor : ∀ (S : SmoothCcTensor g 0 2) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x (S.toSection x) ≤
        Cpt ^ 2 * ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j S‖ ^ 2 := by
    simpa only [Cpt] using hmorrey g hEq hjet1 hjet2
  let N : ℝ := ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let δ : ℝ := Cop * N
  have hN : 0 ≤ N := norm_nonneg _
  have hNρ : N ≤ ρ := by simpa only [N] using hT
  have hN1 : N ≤ 1 := hNρ.trans (by dsimp only [ρ]; exact min_le_left _ _)
  have hδ : 0 ≤ δ := mul_nonneg hCop.le hN
  have hδfour : δ ≤ 1 / 4 := by
    calc
      δ = Cop * N := rfl
      _ ≤ Cop * ρ := mul_le_mul_of_nonneg_left hNρ hCop.le
      _ ≤ Cop * (4 * Cop)⁻¹ := by
        exact mul_le_mul_of_nonneg_left
          (by dsimp only [ρ]; exact min_le_right _ _) hCop.le
      _ = 1 / 4 := by field_simp [ne_of_gt hCop]
  have hδhalf : δ < 1 / 2 := by linarith only [hδfour]
  have hδone : δ < 1 := by linarith only [hδfour]
  have hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ := by
    simpa only [δ, Cop, N] using
      (hs2_op_bound_action (I := I) (M := M) hDim g hact hCpt' hmor T)
  have hratio : δ / (1 - δ) ≤ 2 * δ := by
    apply (div_le_iff₀ (sub_pos.mpr hδone)).2
    nlinarith only [mul_nonneg hδ
      (show 0 ≤ 1 - 2 * δ by linarith only [hδfour])]
  have hratio_nn : 0 ≤ δ / (1 - δ) :=
    div_nonneg hδ (sub_nonneg.mpr hδone.le)
  have hjetSum :
      ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ≤ Ch * N := by
    simpa only [Ch, N] using
      (covsum_hs_two (I := I) (M := M) g 2 hact T)
  have hjetSq :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤ (Ch * N) ^ 2 := by
    exact (Finset.sum_sq_le_sq_sum_of_nonneg
      (fun j _ => norm_nonneg _)).trans
        (pow_le_pow_left₀
          (Finset.sum_nonneg (fun j _ => norm_nonneg _)) hjetSum 2)
  have hCN : Ch * N ≤ Ch := by
    calc
      Ch * N ≤ Ch * 1 := mul_le_mul_of_nonneg_left hN1 hCh
      _ = Ch := by ring
  have hjetBall :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤ Ch ^ 2 :=
    hjetSq.trans (pow_le_pow_left₀ (mul_nonneg hCh hN) hCN 2)
  have hinv₀_pt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          ((inverseMetricDifferenceSlotCoefficient (I := I) g g₁).toSection x) ≤
        Kpt * N ^ 2 := by
    intro x
    have hb := riemannianFiberNormSq_gInvDiffSlotEndo_le
      (I := I) (M := M) g g₁
      (ccTensorBilinSymm (I := I) g T) htie hδone hδ hbound x
    have hmul : n * (δ / (1 - δ)) ≤ 2 * n * Cop * N := by
      calc
        n * (δ / (1 - δ)) ≤ n * (2 * δ) :=
          mul_le_mul_of_nonneg_left hratio hn
        _ = 2 * n * Cop * N := by dsimp only [δ]; ring
    calc
      riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          ((inverseMetricDifferenceSlotCoefficient (I := I) g g₁).toSection x) ≤
          (n * (δ / (1 - δ))) ^ 2 := by
        with_unfolding_all
          exact hb
      _ ≤ (2 * n * Cop * N) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hn hratio_nn) hmul 2
      _ = Kpt * N ^ 2 := by dsimp only [Kpt]; ring
  have hinv₀ : ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 0
        (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 ≤ K₀ * N ^ 2 := by
    rw [CovariantGradient.iteratedCovGrad_zero]
    refine (Integration.L2.Tensor.norm_le_of_pointwise_fiberNormSq_bound_rs
      (I := I) (M := M) g 2 2
      (inverseMetricDifferenceSlotCoefficient (I := I) g g₁) (Kpt * N ^ 2) hinv₀_pt).trans ?_
    have hvolg := (volumeReal_cross (I := I) (M := M) gBase g hEq).1
    have hvolg' :
        ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal ≤ vol := by
      simpa only [vol] using hvolg
    calc
      Kpt * N ^ 2 *
          ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal ≤
          Kpt * N ^ 2 * vol :=
        mul_le_mul_of_nonneg_left hvolg' (mul_nonneg hKpt (sq_nonneg N))
      _ = K₀ * N ^ 2 := by dsimp only [K₀]; ring
  have hinv_pos : ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
      ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 ≤
        (Cinv i *
          rankTwoGridC (E := E) (I := I) (M := M) gBase Λ i Ch * Ch ^ 2) *
          N ^ 2 := by
    intro i hi1 hi2
    have hi3 : i < 3 := by omega
    have htop : ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 i T‖ ≤ Ch * N :=
      (Finset.single_le_sum
        (s := Finset.range 3)
        (f := fun j : ℕ => ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖)
        (fun j _ => norm_nonneg _)
        (Finset.mem_range.mpr hi3)).trans hjetSum
    have hgrid := rank_two_grid_uniform (E := E) (I := I) (M := M)
      hDim gBase (le_trans zero_le_one hΛ) i hi1 g hEq hjet1 hjet2 T Ch (Ch * N)
      hCh (mul_nonneg hCh hN) hjetBall htop
    have hgrid_int : Integrable (invJetGrid (I := I) (M := M) g T i)
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
      with_unfolding_all
        exact hgrid.1
    have hinv_pt : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
              (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)).toSection x) ≤
          Cinv i * invJetGrid (I := I) (M := M) g T i x := by
      intro x
      simpa only [invJetGrid] using
        (hinv g g₁ T htie hδhalf.le
          hδ hbound i x)
    have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
      (I := I) (M := M) g 2 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (inverseMetricDifferenceSlotCoefficient (I := I) g g₁))
      (fun x => Cinv i * invJetGrid (I := I) (M := M) g T i x)
      (hgrid_int.const_mul (Cinv i)) hinv_pt
    refine hsq.trans ?_
    rw [MeasureTheory.integral_const_mul]
    calc
      Cinv i * (∫ x, invJetGrid (I := I) (M := M) g T i x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
          Cinv i *
            (rankTwoGridC (E := E) (I := I) (M := M) gBase Λ i Ch *
              (Ch * N) ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (by simpa only [invJetGrid] using hgrid.2) (hCinv i)
      _ = (Cinv i *
          rankTwoGridC (E := E) (I := I) (M := M) gBase Λ i Ch * Ch ^ 2) *
            N ^ 2 := by ring
  have hinv₁ : ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 1
        (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 ≤ K₁ * N ^ 2 := by
    simpa only [K₁] using hinv_pos 1 (by norm_num) (by norm_num)
  have hinv₂ : ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 2
        (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 ≤ K₂ * N ^ 2 := by
    simpa only [K₂] using hinv_pos 2 (by norm_num) (by norm_num)
  have hsum : (∑ j ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
        (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
        (K₀ + K₁ + K₂) * N ^ 2 := by
    let f : ℕ → ℝ := fun j => ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
      (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2
    change (∑ j ∈ Finset.range 3, f j) ≤ (K₀ + K₁ + K₂) * N ^ 2
    have hf₀ : f 0 ≤ K₀ * N ^ 2 := by simpa only [f] using hinv₀
    have hf₁ : f 1 ≤ K₁ * N ^ 2 := by simpa only [f] using hinv₁
    have hf₂ : f 2 ≤ K₂ * N ^ 2 := by simpa only [f] using hinv₂
    calc
      ∑ j ∈ Finset.range 3, f j = f 0 + f 1 + f 2 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      _ ≤ K₀ * N ^ 2 + K₁ * N ^ 2 + K₂ * N ^ 2 :=
        add_le_add (add_le_add hf₀ hf₁) hf₂
      _ = (K₀ + K₁ + K₂) * N ^ 2 := by ring
  have hpt_final : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          ((inverseMetricDifferenceSlotCoefficient (I := I) g g₁).toSection x) ≤
        (Real.sqrt K * N) ^ 2 := by
    intro x
    refine (hinv₀_pt x).trans ?_
    rw [mul_pow, Real.sq_sqrt hK]
    exact mul_le_mul_of_nonneg_right hKpt_le (sq_nonneg N)
  refine ⟨by simpa only [N] using hpt_final, ?_⟩
  refine hsum.trans ?_
  rw [mul_pow, Real.sq_sqrt hK]
  exact mul_le_mul_of_nonneg_right hKsum_le (sq_nonneg N)

private def invJetGrid3
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (x : M) : ℝ :=
  ∑ n ∈ Finset.range 4,
    ∑ e ∈ Finset.Nat.antidiagonalTuple n 3,
      ∏ m : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 (e m) T).toSection x)

theorem exists_uniform_inverseMetricDifferenceSlotCoefficient_thirdOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M),
          ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 2 2 x
                ((inverseMetricDifferenceSlotCoefficient (I := I) g g₁).toSection x) ≤
              (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) ^ 2) ∧
            (∑ j ∈ Finset.range 4,
              ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
              (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) ^ 2 := by
  classical
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, hinv₂⟩ :=
    exists_uniform_inverseMetricDifferenceSlotCoefficient_secondOrder_bound (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Kcurv, hKcurv⟩ :=
    exists_uniform_curvature_action_parameters (I := I) (M := M) gBase hΛ
  have hdim : Module.finrank ℝ E / 2 + 2 = 3 := by
    rw [hDim]
  obtain ⟨hCpt, hmorrey⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.morreyTwoC_spec (I := I) (M := M) gBase
      (le_trans zero_le_one hΛ) hdim
  obtain ⟨Cinv, hCinv, hinv⟩ :=
    invDiff_grid_uniform (I := I) (M := M)
      (show (1 / 2 : ℝ) < 1 by norm_num)
  let Cpt : ℝ := DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.morreyTwoC (I := I) (M := M) gBase Λ
  let Cop : ℝ := hs2OpActionC Cpt Kcurv.rankTwo
  let Ch₂ : ℝ := h2CovsumC Kcurv.rankTwo
  let Ch₃ : ℝ := h3CovsumC Kcurv.rankTwo Kcurv.rankThree
  let ρop : ℝ := min 1 (4 * Cop)⁻¹
  let ρ : ℝ := min ρ₂ ρop
  let K₃ : ℝ := Cinv 3 *
    rankTwoGridC (E := E) (I := I) (M := M) gBase Λ 3 Ch₂ * Ch₃ ^ 2
  let K : ℝ := C₂ ^ 2 + K₃
  have hCpt' : 0 ≤ Cpt := by simpa only [Cpt] using hCpt
  have hCop : 0 < Cop := by
    dsimp only [Cop]
    exact hs2OpActionC_pos hCpt' Kcurv.rankTwo
  have hCh₂ : 0 ≤ Ch₂ := by
    dsimp only [Ch₂]
    exact h2CovsumC_nonneg Kcurv.rankTwo
  have hCh₃ : 0 ≤ Ch₃ := by
    dsimp only [Ch₃]
    exact h3CovsumC_nonneg Kcurv.rankTwo Kcurv.rankThree
  have hρop : 0 < ρop := by
    dsimp only [ρop]
    exact lt_min (by norm_num) (inv_pos.mpr (mul_pos (by norm_num) hCop))
  have hρ : 0 < ρ := lt_min hρ₂ hρop
  have hK₃ : 0 ≤ K₃ := by
    dsimp only [K₃]
    exact mul_nonneg
      (mul_nonneg (hCinv 3)
        (rank_two_grid_nonneg (E := E) (I := I) (M := M)
          gBase Λ 3 Ch₂))
      (sq_nonneg Ch₃)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨ρ, Real.sqrt K, hρ, Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet T g₁ hT₂ htie
  have hT₂base :
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ₂ :=
    hT₂.trans (by dsimp only [ρ]; exact min_le_left _ _)
  obtain ⟨hpt₂, hjets₂⟩ := hinv₂ g hEq hjet T g₁ hT₂base htie
  have hjet1 := hjet 1 (by norm_num)
  have hjet2 := hjet 2 (by norm_num)
  obtain ⟨hact₂, hact₃⟩ := hKcurv.bounds g hEq hjet
  have hmor : ∀ (S : SmoothCcTensor g 0 2) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x (S.toSection x) ≤
        Cpt ^ 2 * ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j S‖ ^ 2 := by
    simpa only [Cpt] using hmorrey g hEq hjet1 hjet2
  let N₂ : ℝ := ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let N₃ : ℝ := ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let δ : ℝ := Cop * N₂
  have hN₂ : 0 ≤ N₂ := norm_nonneg _
  have hN₃ : 0 ≤ N₃ := norm_nonneg _
  have hN₂N₃ : N₂ ≤ N₃ := by
    dsimp only [N₂, N₃]
    exact CovariantJet.ccToHs_norm_mono (I := I) (M := M) g 2 (by norm_num) T
  have hN₂ρop : N₂ ≤ ρop := by
    simpa only [N₂] using
      hT₂.trans (by dsimp only [ρ]; exact min_le_right _ _)
  have hN₂one : N₂ ≤ 1 :=
    hN₂ρop.trans (by dsimp only [ρop]; exact min_le_left _ _)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hδfour : δ ≤ 1 / 4 := by
    calc
      δ = Cop * N₂ := rfl
      _ ≤ Cop * ρop := mul_le_mul_of_nonneg_left hN₂ρop hCop.le
      _ ≤ Cop * (4 * Cop)⁻¹ := by
        exact mul_le_mul_of_nonneg_left
          (by dsimp only [ρop]; exact min_le_right _ _) hCop.le
      _ = 1 / 4 := by field_simp [ne_of_gt hCop]
  have hδhalf : δ < 1 / 2 := by linarith
  have hδone : δ < 1 := by linarith
  have hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ := by
    simpa only [δ, Cop, N₂] using
      (hs2_op_bound_action (I := I) (M := M) hDim g hact₂ hCpt' hmor T)
  have hjetSum₂ :
      ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ≤ Ch₂ * N₂ := by
    simpa only [Ch₂, N₂] using
      (covsum_hs_two (I := I) (M := M) g 2 hact₂ T)
  have hjetSq₂ :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤ Ch₂ ^ 2 := by
    have hsumSq :
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤
            (∑ j ∈ Finset.range 3,
              ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)
    have hChN : Ch₂ * N₂ ≤ Ch₂ := by
      calc
        Ch₂ * N₂ ≤ Ch₂ * 1 := mul_le_mul_of_nonneg_left hN₂one hCh₂
        _ = Ch₂ := by ring
    exact hsumSq.trans ((pow_le_pow_left₀
      (Finset.sum_nonneg (fun j _ => norm_nonneg _)) hjetSum₂ 2).trans
        (pow_le_pow_left₀ (mul_nonneg hCh₂ hN₂) hChN 2))
  have hjetSum₃ :
      ∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ≤ Ch₃ * N₃ := by
    simpa only [Ch₃, N₃] using
      (covsum_hs_three (I := I) (M := M) g 2 hact₂ hact₃ T)
  have htop :
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 3 T‖ ≤ Ch₃ * N₃ :=
    (Finset.single_le_sum
      (s := Finset.range 4)
      (f := fun j : ℕ => ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖)
      (fun j _ => norm_nonneg _)
      (show 3 ∈ Finset.range 4 by norm_num)).trans hjetSum₃
  have hgrid := rank_two_grid_uniform (E := E) (I := I) (M := M)
    hDim gBase (le_trans zero_le_one hΛ) 3 (by norm_num) g hEq hjet1 hjet2
      T Ch₂ (Ch₃ * N₃) hCh₂ (mul_nonneg hCh₃ hN₃) hjetSq₂ htop
  have hgrid_int : Integrable (invJetGrid3 (I := I) (M := M) g T)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    with_unfolding_all
      exact hgrid.1
  have hinv_pt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 5 x
          ((CovariantGradient.iteratedCovGrad (I := I) g 2 2 3
            (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)).toSection x) ≤
        Cinv 3 * invJetGrid3 (I := I) (M := M) g T x := by
    intro x
    simpa only [invJetGrid3] using
      (hinv g g₁ T htie (show δ ≤ (1 / 2 : ℝ) by linarith)
        hδ hbound 3 x)
  have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g 2 5
    (CovariantGradient.iteratedCovGrad (I := I) g 2 2 3
      (inverseMetricDifferenceSlotCoefficient (I := I) g g₁))
    (fun x => Cinv 3 * invJetGrid3 (I := I) (M := M) g T x)
    (hgrid_int.const_mul (Cinv 3)) hinv_pt
  have hinv₃ :
      ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 3
          (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 ≤ K₃ * N₃ ^ 2 := by
    refine hsq.trans ?_
    rw [MeasureTheory.integral_const_mul]
    calc
      Cinv 3 * (∫ x, invJetGrid3 (I := I) (M := M) g T x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤
          Cinv 3 *
            (rankTwoGridC (E := E) (I := I) (M := M) gBase Λ 3 Ch₂ *
              (Ch₃ * N₃) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (by simpa only [invJetGrid3] using hgrid.2) (hCinv 3)
      _ = K₃ * N₃ ^ 2 := by dsimp only [K₃]; ring
  have hC₂N : C₂ * N₂ ≤ C₂ * N₃ :=
    mul_le_mul_of_nonneg_left hN₂N₃ hC₂
  have hpoint : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          ((inverseMetricDifferenceSlotCoefficient (I := I) g g₁).toSection x) ≤
        (Real.sqrt K * N₃) ^ 2 := by
    intro x
    calc
      _ ≤ (C₂ * N₂) ^ 2 := by simpa only [N₂] using hpt₂ x
      _ ≤ (C₂ * N₃) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hC₂ hN₂) hC₂N 2
      _ = C₂ ^ 2 * N₃ ^ 2 := by ring
      _ ≤ K * N₃ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg N₃)
        dsimp only [K]
        linarith
      _ = (Real.sqrt K * N₃) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hK]
  have hlow :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
          (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
        C₂ ^ 2 * N₃ ^ 2 := by
    calc
      _ ≤ (C₂ * N₂) ^ 2 := by simpa only [N₂] using hjets₂
      _ ≤ (C₂ * N₃) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hC₂ hN₂) hC₂N 2
      _ = C₂ ^ 2 * N₃ ^ 2 := by ring
  refine ⟨by simpa only [N₃] using hpoint, ?_⟩
  have hsum :
      (∑ j ∈ Finset.range 4,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
          (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤ K * N₃ ^ 2 := by
    calc
      _ = (∑ j ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
              (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) +
          ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 3
            (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 := by
        rw [Finset.sum_range_succ]
      _ ≤ C₂ ^ 2 * N₃ ^ 2 + K₃ * N₃ ^ 2 := add_le_add hlow hinv₃
      _ = K * N₃ ^ 2 := by dsimp only [K]; ring
  calc
    _ ≤ K * N₃ ^ 2 := hsum
    _ = (Real.sqrt K * N₃) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK]
    _ = (Real.sqrt K *
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) ^ 2 := rfl

omit [I.Boundaryless] in
private theorem idSlotJet
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    (∑ j ∈ Finset.range 4,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2) ≤
      27 * ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal := by
  have h0 : ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 0
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2 ≤
      27 * ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal := by
    rw [CovariantGradient.iteratedCovGrad_zero]
    exact Integration.L2.Tensor.norm_le_of_pointwise_fiberNormSq_bound_rs (I := I) (M := M) g 2 2
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g g)) 27
      (riemannianFiberNormSq_slotInsertEndoCc_metricComparisonEndomorphismField_le (I := I) (M := M) hDim g)
  have h1 := iteratedCovGrad_slotInsertEndoCc_metricComparisonEndomorphismField_succ_eq_zero (I := I) (M := M) hDim g 0
  have h2 := iteratedCovGrad_slotInsertEndoCc_metricComparisonEndomorphismField_succ_eq_zero (I := I) (M := M) hDim g 1
  have h3 := iteratedCovGrad_slotInsertEndoCc_metricComparisonEndomorphismField_succ_eq_zero (I := I) (M := M) hDim g 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [h1, h2, h3]
  norm_num
  simpa only [CovariantGradient.iteratedCovGrad_zero] using h0

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem iteratedCovGradNormSq_add_le (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (A B : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range 4,
        ‖CovariantGradient.iteratedCovGrad (I := I) g r s j (A + B)‖ ^ 2) ≤
      2 * ((∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2) +
        ∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) := by
  calc
    _ ≤ ∑ j ∈ Finset.range 4,
          2 * (‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2 +
            ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [iteratedCovGrad_add]
      have htri := norm_add_le
        (CovariantGradient.iteratedCovGrad (I := I) g r s j A)
        (CovariantGradient.iteratedCovGrad (I := I) g r s j B)
      calc
        _ ≤ (‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ +
              ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 2 * (‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2 +
            ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) := by
          nlinarith [sq_nonneg
            (‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ -
              ‖CovariantGradient.iteratedCovGrad (I := I) g r s j B‖)]
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]

private theorem affineSq (a b n : ℝ) (hb : 0 ≤ b) (hn : 0 ≤ n) :
    2 * ((a * n) ^ 2 + b) ≤ 2 * (a ^ 2 + b) * (1 + n) ^ 2 := by
  have hn_sq : n ^ 2 ≤ (1 + n) ^ 2 := by nlinarith
  have hone_sq : (1 : ℝ) ≤ (1 + n) ^ 2 := by nlinarith
  have ha := mul_le_mul_of_nonneg_left hn_sq (sq_nonneg a)
  have hb' := mul_le_mul_of_nonneg_left hone_sq hb
  nlinarith

theorem exists_uniform_slotInsertEndoCc_metricComparisonEndomorphismField_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T : SmoothCcTensor g 0 2) (gm : SmoothRiemannianMetric I M),
          ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
          (∀ (y : M) (v w : TangentSpace I y),
            gm.inner y v w = g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 2 2 x
                ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
                  (metricComparisonEndomorphismField (I := I) (M := M) g gm)).toSection x) ≤
              (C * (1 +
                ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖)) ^ 2) ∧
            (∑ j ∈ Finset.range 4,
              ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
                  (metricComparisonEndomorphismField (I := I) (M := M) g gm))‖ ^ 2) ≤
              (C * (1 +
                ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖)) ^ 2 := by
  classical
  obtain ⟨ρ, Cinv, hρ, hCinv, hinv⟩ :=
    exists_uniform_inverseMetricDifferenceSlotCoefficient_thirdOrder_bound (I := I) (M := M) hDim gBase hΛ
  let vol : ℝ := volCompareC (E := E) Λ *
    ((riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ).toReal
  let K : ℝ := 2 * (Cinv ^ 2 + 27 + 27 * vol)
  have hvol : 0 ≤ vol := by
    dsimp only [vol, volCompareC]
    positivity
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  refine ⟨ρ, Real.sqrt K, hρ, Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet T gm hT htie
  obtain ⟨hinvPt, hinvJet⟩ := hinv g hEq hjet T gm hT htie
  let N : ℝ := ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  have hN : 0 ≤ N := norm_nonneg _
  have hvolg :
      ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal ≤ vol := by
    simpa only [vol] using
      (volumeReal_cross (I := I) (M := M) gBase g hEq).1
  have hidJet : (∑ j ∈ Finset.range 4,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2) ≤ 27 * vol := by
    refine (idSlotJet (I := I) (M := M) hDim g).trans ?_
    exact mul_le_mul_of_nonneg_left hvolg (by norm_num)
  have hcoefPt : 2 * (Cinv ^ 2 + 27) ≤ K := by
    dsimp only [K]
    nlinarith
  have hcoefJet : 2 * (Cinv ^ 2 + 27 * vol) ≤ K := by
    dsimp only [K]
    nlinarith
  constructor
  · intro x
    rw [slotInsertEndoCc_metricComparisonEndomorphismField_eq_inverseMetricDifferenceSlotCoefficient_add_slotInsertEndoCc_self (I := I) (M := M) g gm,
      SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
    calc
      _ ≤ 2 * (riemannianFiberNormSq (I := I) (M := M) g 2 2 x
            ((inverseMetricDifferenceSlotCoefficient (I := I) g gm).toSection x) +
          riemannianFiberNormSq (I := I) (M := M) g 2 2 x
            ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g g)).toSection x)) :=
        by
          simpa only [mul_add] using
            (riemannianFiberNormSq_add_le (I := I) (M := M) g 2 2 x
              ((inverseMetricDifferenceSlotCoefficient (I := I) g gm).toSection x)
              ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
                (metricComparisonEndomorphismField (I := I) (M := M) g g)).toSection x))
      _ ≤ 2 * ((Cinv * N) ^ 2 + 27) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
        · simpa only [N] using hinvPt x
        · exact riemannianFiberNormSq_slotInsertEndoCc_metricComparisonEndomorphismField_le (I := I) (M := M) hDim g x
      _ ≤ 2 * (Cinv ^ 2 + 27) * (1 + N) ^ 2 :=
        affineSq Cinv 27 N (by norm_num) hN
      _ ≤ K * (1 + N) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoefPt (sq_nonneg _)
      _ = (Real.sqrt K * (1 + N)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hK]
  · rw [slotInsertEndoCc_metricComparisonEndomorphismField_eq_inverseMetricDifferenceSlotCoefficient_add_slotInsertEndoCc_self (I := I) (M := M) g gm]
    calc
      _ ≤ 2 * ((∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g gm)‖ ^ 2) +
          ∑ j ∈ Finset.range 4,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
                (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2) :=
        iteratedCovGradNormSq_add_le (I := I) (M := M) g _ _
      _ ≤ 2 * ((Cinv * N) ^ 2 + 27 * vol) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hidJet) (by norm_num)
        simpa only [N] using hinvJet
      _ ≤ 2 * (Cinv ^ 2 + 27 * vol) * (1 + N) ^ 2 :=
        affineSq Cinv (27 * vol) N (mul_nonneg (by norm_num) hvol) hN
      _ ≤ K * (1 + N) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoefJet (sq_nonneg _)
      _ = (Real.sqrt K * (1 + N)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hK]

end Sobolev
end Analysis
end DifferentialGeometry

end
