module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Carleson.Weighted

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {V Y G F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure HarmonicMapFlowStateQuadraticCoefficients (K L : ℝ)
    (Q : ℝ × V → Y → G →L[ℝ] G →L[ℝ] F) : Prop where
  K_nonneg : 0 ≤ K
  L_nonneg : 0 ≤ L
  base : ∀ z, ‖Q z 0‖ ≤ K
  state_lip : ∀ z y₁ y₂, ‖Q z y₁ - Q z y₂‖ ≤ L * ‖y₁ - y₂‖

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedSpace ℝ Y] in
theorem HarmonicMapFlowStateQuadraticCoefficients.norm_le {K L R : ℝ}
    {Q : ℝ × V → Y → G →L[ℝ] G →L[ℝ] F}
    (h : HarmonicMapFlowStateQuadraticCoefficients K L Q) {z : ℝ × V} {y : Y}
    (hy : ‖y‖ ≤ R) : ‖Q z y‖ ≤ K + L * R := by
  calc
    ‖Q z y‖ ≤ ‖Q z 0‖ + ‖Q z y - Q z 0‖ := by
      have hs : Q z y = Q z 0 + (Q z y - Q z 0) := by abel
      calc
        ‖Q z y‖ = ‖Q z 0 + (Q z y - Q z 0)‖ := congrArg norm hs
        _ ≤ ‖Q z 0‖ + ‖Q z y - Q z 0‖ :=
          norm_add_le (Q z 0) (Q z y - Q z 0)
    _ ≤ K + L * ‖y - 0‖ := add_le_add (h.base z) (h.state_lip z y 0)
    _ = K + L * ‖y‖ := by rw [sub_zero]
    _ ≤ K + L * R :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hy h.L_nonneg)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedSpace ℝ Y] in
theorem HarmonicMapFlowStateQuadraticCoefficients.dist_le {K L D : ℝ}
    {Q : ℝ × V → Y → G →L[ℝ] G →L[ℝ] F}
    (h : HarmonicMapFlowStateQuadraticCoefficients K L Q) {z : ℝ × V} {y₁ y₂ : Y}
    (hy : ‖y₁ - y₂‖ ≤ D) :
    ‖Q z y₁ - Q z y₂‖ ≤ L * D :=
  (h.state_lip z y₁ y₂).trans
    (mul_le_mul_of_nonneg_left hy h.L_nonneg)

def harmonicMapFlowStateQuadraticSource
    (Q : ℝ × V → Y → G →L[ℝ] G →L[ℝ] F)
    (p : ℝ × V → Y) (d : ℝ × V → G) (z : ℝ × V) : F :=
  Q z (p z) (d z) (d z)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] in
theorem harmonicMapFlowStateQuadraticSource_sub
    (Q : ℝ × V → Y → G →L[ℝ] G →L[ℝ] F)
    (p₁ p₂ : ℝ × V → Y) (d₁ d₂ : ℝ × V → G) (z : ℝ × V) :
    harmonicMapFlowStateQuadraticSource Q p₁ d₁ z - harmonicMapFlowStateQuadraticSource Q p₂ d₂ z =
      Q z (p₁ z) (d₁ z - d₂ z) (d₁ z) +
        Q z (p₁ z) (d₂ z) (d₁ z - d₂ z) +
        (Q z (p₁ z) - Q z (p₂ z)) (d₂ z) (d₂ z) := by
  simp only [harmonicMapFlowStateQuadraticSource, map_sub, sub_apply]
  abel

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
theorem bilinear_weighted_boundOn
    (B : ℝ × V → G →L[ℝ] G →L[ℝ] F)
    {T K A₁ A₂ : ℝ} {d₁ d₂ : ℝ × V → G}
    (hK : ∀ t x, 0 < t → t ≤ T → ‖B (t, x)‖ ≤ K)
    (hK0 : 0 ≤ K) (hA₁ : 0 ≤ A₁)
    (h₁ : GradientWeightedBound T A₁ d₁) (h₂ : GradientWeightedBound T A₂ d₂) :
    SourceWeightedBound T (K * A₁ * A₂) (fun z ↦ B z (d₁ z) (d₂ z)) := by
  exact bilinear_weighted_bound_on B hK hK0 hA₁ h₁ h₂

theorem bilinear_carleson_boundOn
    (B : ℝ × V → G →L[ℝ] G →L[ℝ] F)
    {T K : ℝ} {C₁ C₂ : ℝ≥0∞} {d₁ d₂ : ℝ × V → G}
    (hK : ∀ t x, 0 < t → t ≤ T → ‖B (t, x)‖ ≤ K)
    (hK0 : 0 ≤ K)
    (hae : AEStronglyMeasurable (fun z ↦ B z (d₁ z) (d₂ z))
      (Euclidean.kochLammVolume : Measure (ℝ × V)))
    (h₁ : GradientCarlesonBound T C₁ d₁) (h₂ : GradientCarlesonBound T C₂ d₂) :
    SourceCarlesonBound T (ENNReal.ofReal K * (C₁ + C₂))
      (fun z ↦ B z (d₁ z) (d₂ z)) := by
  exact bilinear_carleson_bound_on B hK hK0 hae h₁ h₂

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedSpace ℝ Y] in
theorem harmonicMapFlowStateQuadraticSourceWeightedBound
    {K L T R Dp Rg Dg : ℝ}
    {Q : ℝ × V → Y → G →L[ℝ] G →L[ℝ] F}
    (h : HarmonicMapFlowStateQuadraticCoefficients K L Q) (hR : 0 ≤ R) (hDp : 0 ≤ Dp)
    (hRg : 0 ≤ Rg) (hDg : 0 ≤ Dg)
    {p₁ p₂ : ℝ × V → Y} {d₁ d₂ : ℝ × V → G}
    (hp₁ : PathUniformBound T R p₁)
    (hpΔ : PathUniformBound T Dp (fun z ↦ p₁ z - p₂ z))
    (hd₁ : GradientWeightedBound T Rg d₁) (hd₂ : GradientWeightedBound T Rg d₂)
    (hdΔ : GradientWeightedBound T Dg (fun z ↦ d₁ z - d₂ z)) :
    SourceWeightedBound T
      ((K + L * R) * Dg * Rg + (K + L * R) * Rg * Dg +
        (L * Dp) * Rg * Rg)
      (fun z ↦ harmonicMapFlowStateQuadraticSource Q p₁ d₁ z -
        harmonicMapFlowStateQuadraticSource Q p₂ d₂ z) := by
  have hcoef : 0 ≤ K + L * R :=
    add_nonneg h.K_nonneg (mul_nonneg h.L_nonneg hR)
  have hcoefD : 0 ≤ L * Dp := mul_nonneg h.L_nonneg hDp
  have h₁ := bilinear_weighted_bound_on (fun z ↦ Q z (p₁ z))
    (fun t x ht hT ↦ HarmonicMapFlowStateQuadraticCoefficients.norm_le h (hp₁ t x ht hT))
    hcoef hDg hdΔ hd₁
  have h₂ := bilinear_weighted_bound_on (fun z ↦ Q z (p₁ z))
    (fun t x ht hT ↦ HarmonicMapFlowStateQuadraticCoefficients.norm_le h (hp₁ t x ht hT))
    hcoef hRg hd₂ hdΔ
  have h₃ := bilinear_weighted_bound_on (fun z ↦ Q z (p₁ z) - Q z (p₂ z))
    (fun t x ht hT ↦ HarmonicMapFlowStateQuadraticCoefficients.dist_le h (hpΔ t x ht hT))
    hcoefD hRg hd₂ hd₂
  rw [show (fun z ↦ harmonicMapFlowStateQuadraticSource Q p₁ d₁ z -
      harmonicMapFlowStateQuadraticSource Q p₂ d₂ z) =
      (fun z ↦ (Q z (p₁ z) (d₁ z - d₂ z) (d₁ z) +
        Q z (p₁ z) (d₂ z) (d₁ z - d₂ z)) +
        (Q z (p₁ z) - Q z (p₂ z)) (d₂ z) (d₂ z)) by
    funext z
    rw [harmonicMapFlowStateQuadraticSource_sub]]
  exact SourceWeightedBound.add (SourceWeightedBound.add h₁ h₂) h₃

omit [NormedSpace ℝ Y] in
theorem harmonicMapFlowStateQuadraticSourceCarlesonBound
    {K L T R Dp : ℝ} {C₁ C₂ CΔ : ℝ≥0∞}
    {Q : ℝ × V → Y → G →L[ℝ] G →L[ℝ] F}
    (h : HarmonicMapFlowStateQuadraticCoefficients K L Q) (hR : 0 ≤ R) (hDp : 0 ≤ Dp)
    {p₁ p₂ : ℝ × V → Y} {d₁ d₂ : ℝ × V → G}
    (hp₁ : PathUniformBound T R p₁)
    (hpΔ : PathUniformBound T Dp (fun z ↦ p₁ z - p₂ z))
    (hae₁ : AEStronglyMeasurable
      (fun z ↦ Q z (p₁ z) (d₁ z - d₂ z) (d₁ z)) Euclidean.kochLammVolume)
    (hae₂ : AEStronglyMeasurable
      (fun z ↦ Q z (p₁ z) (d₂ z) (d₁ z - d₂ z)) Euclidean.kochLammVolume)
    (hae₃ : AEStronglyMeasurable
      (fun z ↦ (Q z (p₁ z) - Q z (p₂ z)) (d₂ z) (d₂ z)) Euclidean.kochLammVolume)
    (hd₁ : GradientCarlesonBound T C₁ d₁) (hd₂ : GradientCarlesonBound T C₂ d₂)
    (hdΔ : GradientCarlesonBound T CΔ (fun z ↦ d₁ z - d₂ z)) :
    SourceCarlesonBound T
      (ENNReal.ofReal (K + L * R) * (CΔ + C₁) +
        ENNReal.ofReal (K + L * R) * (C₂ + CΔ) +
        ENNReal.ofReal (L * Dp) * (C₂ + C₂))
      (fun z ↦ harmonicMapFlowStateQuadraticSource Q p₁ d₁ z -
        harmonicMapFlowStateQuadraticSource Q p₂ d₂ z) := by
  have hcoef : 0 ≤ K + L * R :=
    add_nonneg h.K_nonneg (mul_nonneg h.L_nonneg hR)
  have hcoefD : 0 ≤ L * Dp := mul_nonneg h.L_nonneg hDp
  have h₁ := bilinear_carleson_bound_on (fun z ↦ Q z (p₁ z))
    (fun t x ht hT ↦ HarmonicMapFlowStateQuadraticCoefficients.norm_le h (hp₁ t x ht hT))
    hcoef hae₁ hdΔ hd₁
  have h₂ := bilinear_carleson_bound_on (fun z ↦ Q z (p₁ z))
    (fun t x ht hT ↦ HarmonicMapFlowStateQuadraticCoefficients.norm_le h (hp₁ t x ht hT))
    hcoef hae₂ hd₂ hdΔ
  have h₃ := bilinear_carleson_bound_on (fun z ↦ Q z (p₁ z) - Q z (p₂ z))
    (fun t x ht hT ↦ HarmonicMapFlowStateQuadraticCoefficients.dist_le h (hpΔ t x ht hT))
    hcoefD hae₃ hd₂ hd₂
  rw [show (fun z ↦ harmonicMapFlowStateQuadraticSource Q p₁ d₁ z -
      harmonicMapFlowStateQuadraticSource Q p₂ d₂ z) =
      (fun z ↦ (Q z (p₁ z) (d₁ z - d₂ z) (d₁ z) +
        Q z (p₁ z) (d₂ z) (d₁ z - d₂ z)) +
        (Q z (p₁ z) - Q z (p₂ z)) (d₂ z) (d₂ z)) by
    funext z
    rw [harmonicMapFlowStateQuadraticSource_sub]]
  exact SourceCarlesonBound.add (SourceCarlesonBound.add h₁ h₂) h₃

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
