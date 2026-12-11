module

public import DifferentialGeometry.Analysis.FunctionalAnalysis.Contraction.ClosedBall
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Carleson.Weighted
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HarmonicMapFlow.FixedPoint.Rough
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.KochLamm.Spaces

@[expose] public section

noncomputable section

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
end

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

variable {X E V Y G F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure HarmonicMapFlowQuadraticHeatBounds (T : ℝ) (tr : X →L[ℝ] E)
    (fluxPot sourcePot : (ℝ × V → F) → X) : Prop where
  flux_zero : fluxPot 0 = 0
  source_zero : sourcePot 0 = 0
  flux_sub : ∀ p q, fluxPot (fun z ↦ p z - q z) = fluxPot p - fluxPot q
  source_sub : ∀ p q, sourcePot (fun z ↦ p z - q z) = sourcePot p - sourcePot q
  flux_norm : ∀ {A : ℝ} {C : ℝ≥0∞} {p : ℝ × V → F},
    GradientWeightedBound T A p → GradientCarlesonBound T C p → ‖fluxPot p‖ ≤ 4 * A
  source_norm : ∀ {A : ℝ} {C : ℝ≥0∞} {s : ℝ × V → F},
    SourceWeightedBound T A s → SourceCarlesonBound T C s → ‖sourcePot s‖ ≤ A
  trace_flux : ∀ p, tr (fluxPot p) = 0
  trace_source : ∀ s, tr (sourcePot s) = 0

structure HarmonicMapFlowQuadraticModel (T R : ℝ) (C : ℝ≥0∞)
    (path : X → ℝ × V → Y) (grad : X → ℝ × V → G) : Prop where
  R_nonneg : 0 ≤ R
  grad_zero : grad 0 = 0
  path_ball : ∀ u, u ∈ Metric.closedBall (0 : X) R → PathUniformBound T R (path u)
  path_diff : ∀ u v,
    PathUniformBound T ‖u - v‖ (fun z ↦ path u z - path v z)
  grad_ball : ∀ u, u ∈ Metric.closedBall (0 : X) R → GradientWeightedBound T R (grad u)
  carleson_ball : ∀ u, u ∈ Metric.closedBall (0 : X) R → GradientCarlesonBound T C (grad u)
  grad_diff : ∀ u v,
    GradientWeightedBound T ‖u - v‖ (fun z ↦ grad u z - grad v z)
  carleson_diff : ∀ u v,
    GradientCarlesonBound T (ENNReal.ofReal (‖u - v‖ ^ 2))
      (fun z ↦ grad u z - grad v z)

structure HarmonicMapFlowQuadraticMeasurability
    (A : ℝ × V → G →L[ℝ] F)
    (Q : ℝ × V → Y → G →L[ℝ] G →L[ℝ] F)
    (path : X → ℝ × V → Y) (grad : X → ℝ × V → G) : Prop where
  principal : ∀ u v, AEStronglyMeasurable
    (fun z ↦ A z (grad u z - grad v z)) (kochLammVolume : Measure (ℝ × V))
  quad_left : ∀ u v, AEStronglyMeasurable
    (fun z ↦ Q z (path u z) (grad u z - grad v z) (grad u z))
      (kochLammVolume : Measure (ℝ × V))
  quad_right : ∀ u v, AEStronglyMeasurable
    (fun z ↦ Q z (path u z) (grad v z) (grad u z - grad v z))
      (kochLammVolume : Measure (ℝ × V))
  quad_state : ∀ u v, AEStronglyMeasurable
    (fun z ↦ (Q z (path u z) - Q z (path v z))
      (grad v z) (grad v z)) (kochLammVolume : Measure (ℝ × V))

def harmonicMapFlowQuadraticContractionRate (eps K L R : ℝ) : ℝ :=
  4 * eps + K * R + 3 * L * R ^ 2

omit [NormedSpace ℝ Y] in
theorem existsUnique_harmonicMapFlow_quadratic_fixedPoint
    {T eps K L R eta : ℝ} {C : ℝ≥0∞}
    {tr : X →L[ℝ] E}
    {fluxPot sourcePot : (ℝ × V → F) → X}
    {path : X → ℝ × V → Y} {grad : X → ℝ × V → G}
    {A : ℝ × V → G →L[ℝ] F}
    {Q : ℝ × V → Y → G →L[ℝ] G →L[ℝ] F}
    (H : HarmonicMapFlowQuadraticHeatBounds T tr fluxPot sourcePot)
    (M : HarmonicMapFlowQuadraticModel T R C path grad)
    (heps0 : 0 ≤ eps) (hA : ∀ z, ‖A z‖ ≤ eps)
    (hQ : HarmonicMapFlowStateQuadraticCoefficients (K / 2) L Q)
    (hmeas : HarmonicMapFlowQuadraticMeasurability A Q path grad)
    (seed : X) (hseed : ‖seed‖ ≤ eta)
    (htrace : tr seed = 0)
    (hrate : harmonicMapFlowQuadraticContractionRate eps K L R < 1)
    (hsmall : eta ≤ (1 - harmonicMapFlowQuadraticContractionRate eps K L R) * R) :
    ∃! u : X,
      u ∈ Metric.closedBall (0 : X) R ∧
      tr u = 0 ∧
      seed + fluxPot (harmonicMapFlowFlux A grad u) +
        sourcePot (fun z ↦ harmonicMapFlowStateQuadraticSource Q (path u) (grad u) z) = u ∧
      PathUniformBound T R (path u) ∧ GradientWeightedBound T R (grad u) ∧
        GradientCarlesonBound T C (grad u) := by
  have hK0 : 0 ≤ K := by linarith only [hQ.K_nonneg]
  have hrate0 : 0 ≤ harmonicMapFlowQuadraticContractionRate eps K L R := by
    unfold harmonicMapFlowQuadraticContractionRate
    exact add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) heps0) (mul_nonneg hK0 M.R_nonneg))
      (mul_nonneg (mul_nonneg (by norm_num) hQ.L_nonneg) (sq_nonneg R))
  let κ : ℝ≥0 := ⟨harmonicMapFlowQuadraticContractionRate eps K L R, hrate0⟩
  have hκ : κ < 1 := by
    rw [← NNReal.coe_lt_coe]
    exact hrate
  let Φ : X → X := fun u ↦
    seed + fluxPot (harmonicMapFlowFlux A grad u) +
      sourcePot (fun z ↦ harmonicMapFlowStateQuadraticSource Q (path u) (grad u) z)
  have hΦzero : Φ 0 = seed := by
    have hflux : harmonicMapFlowFlux A grad (0 : X) = 0 := by
      funext z
      simp only [harmonicMapFlowFlux, M.grad_zero, Pi.zero_apply]
      exact map_zero (A z)
    have hsource :
        (fun z ↦ harmonicMapFlowStateQuadraticSource Q (path (0 : X)) (grad 0) z) = 0 := by
      funext z
      simp only [harmonicMapFlowStateQuadraticSource, M.grad_zero, Pi.zero_apply]
      exact map_zero ((Q z (path (0 : X) z)) 0)
    simp only [Φ, hflux, hsource, H.flux_zero, H.source_zero, add_zero]
  have hΦ0 : ‖Φ 0‖ ≤ (1 - (κ : ℝ)) * R := by
    rw [hΦzero]
    exact hseed.trans hsmall
  have hΦ : LipschitzOnWith κ Φ (Metric.closedBall (0 : X) R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [dist_eq_norm]
    let D : ℝ := ‖u - v‖
    have hpWt := linear_weighted_bound A hA heps0 (M.grad_diff u v)
    have hpCarleson := linear_carleson_bound A hA heps0
      (hmeas.principal u v) (M.carleson_diff u v)
    have hpEq :
        (fun z ↦ harmonicMapFlowFlux A grad u z - harmonicMapFlowFlux A grad v z) =
          (fun z ↦ A z (grad u z - grad v z)) := by
      funext z
      exact (map_sub (A z) (grad u z) (grad v z)).symm
    have hflux :
        ‖fluxPot (harmonicMapFlowFlux A grad u) - fluxPot (harmonicMapFlowFlux A grad v)‖ ≤
          4 * eps * D := by
      rw [← H.flux_sub, hpEq]
      exact (H.flux_norm hpWt hpCarleson).trans_eq (by
        simp only [D]
        ring)
    have hsWt := harmonicMapFlowStateQuadraticSourceWeightedBound hQ M.R_nonneg (norm_nonneg (u - v))
      M.R_nonneg (norm_nonneg (u - v))
      (M.path_ball u hu) (M.path_diff u v)
      (M.grad_ball u hu) (M.grad_ball v hv) (M.grad_diff u v)
    have hsCarleson := harmonicMapFlowStateQuadraticSourceCarlesonBound hQ M.R_nonneg (norm_nonneg (u - v))
      (M.path_ball u hu) (M.path_diff u v)
      (hmeas.quad_left u v) (hmeas.quad_right u v) (hmeas.quad_state u v)
      (M.carleson_ball u hu) (M.carleson_ball v hv) (M.carleson_diff u v)
    have hsource :
        ‖sourcePot (fun z ↦ harmonicMapFlowStateQuadraticSource Q (path u) (grad u) z) -
          sourcePot (fun z ↦ harmonicMapFlowStateQuadraticSource Q (path v) (grad v) z)‖ ≤
            (K * R + 3 * L * R ^ 2) * D := by
      rw [← H.source_sub]
      exact (H.source_norm hsWt hsCarleson).trans_eq (by
        simp only [D]
        ring)
    have hsplit : Φ u - Φ v =
        (fluxPot (harmonicMapFlowFlux A grad u) - fluxPot (harmonicMapFlowFlux A grad v)) +
          (sourcePot (fun z ↦ harmonicMapFlowStateQuadraticSource Q (path u) (grad u) z) -
            sourcePot (fun z ↦ harmonicMapFlowStateQuadraticSource Q (path v) (grad v) z)) := by
      simp only [Φ]
      abel
    have harith :
        4 * eps * D + (K * R + 3 * L * R ^ 2) * D = (κ : ℝ) * dist u v := by
      rw [show (κ : ℝ) = harmonicMapFlowQuadraticContractionRate eps K L R from rfl, dist_eq_norm]
      simp only [harmonicMapFlowQuadraticContractionRate, D]
      ring
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add hflux hsource).trans_eq harith)
  obtain ⟨u, hu, huniq⟩ :=
    DifferentialGeometry.Analysis.exists_unique_fixedPoint_mem_closedBall
      M.R_nonneg hκ hΦ0 hΦ
  have huTrace : tr u = 0 := by
    rw [← hu.2]
    simp only [Φ, map_add, htrace, H.trace_flux, H.trace_source, add_zero]
  have huFixed : Φ u = u := hu.2
  have heq : seed + fluxPot (harmonicMapFlowFlux A grad u) +
      sourcePot (fun z ↦ harmonicMapFlowStateQuadraticSource Q (path u) (grad u) z) = u := by
    simpa only [Φ] using huFixed
  refine ⟨u, ⟨hu.1, huTrace, heq, M.path_ball u hu.1,
    M.grad_ball u hu.1, M.carleson_ball u hu.1⟩, ?_⟩
  intro v hv
  apply huniq v
  refine ⟨hv.1, ?_⟩
  change Φ v = v
  simpa only [Φ] using hv.2.2.1

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
