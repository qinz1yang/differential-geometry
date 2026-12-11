module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.StrongBackwardIdentification
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.MixedLipschitz

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [BoundarylessManifold I M] in
theorem mixForce_unique
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {L : ℝ≥0}
    {Nfun : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2) →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun) {C₁ C₂ : ℝ≥0}
    (hsingle : ∀ (u u' : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)),
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) * max
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) u‖
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) u'‖ * ‖u - u'‖ +
          (C₂ : ℝ) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u - u')‖)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsmall :
      (C₁ : ℝ) * Real.sqrt (1 + T) * ρ * (1 + T) +
          (C₂ : ℝ) * (2 * Real.sqrt T) < 1)
    {force₁ force₂ : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T}
    (hball₁ : ‖force₁‖ ≤ ρ) (hball₂ : ‖force₂‖ ≤ ρ)
    (hfix₁ : force₁ = nemytskii (I := I) (M := M) hLip
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
        (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) force₁))
    (hfix₂ : force₂ = nemytskii (I := I) (M := M) hLip
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
        (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) force₂)) :
    force₁ = force₂ := by
  classical
  set c : ℝ := (C₁ : ℝ) * Real.sqrt (1 + T) * ρ * (1 + T) +
    (C₂ : ℝ) * (2 * Real.sqrt T) with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    positivity
  let ρt : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T →
      timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T :=
    recenteredBallRetraction 0 ρ
  let Ψ' : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T →
      timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T :=
    fun F => nemytskiiMixedForcingMap (I := I) (M := M) g₀ a hLip hT (ρt F)
  have hρt_norm : ∀ F : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T,
      ‖ρt F‖ ≤ ρ := by
    intro F
    have := recenteredBallRetraction_mapsTo (X := timeL2
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T) hρ (0 : timeL2
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T) (Set.mem_univ F)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this
  have hρt_lip : LipschitzWith 1 ρt :=
    recenteredBallRetraction_lipschitzWith_one hρ 0
  have hcontr : ContractingWith ⟨c, hc0⟩ Ψ' := by
    refine ⟨?_, ?_⟩
    · exact hsmall
    · refine LipschitzWith.of_dist_le_mul fun F F' => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hbase := nemytskiiMixedForcingMap_dist_le (I := I) (M := M) g₀ a hLip hsingle
        hT hT1 hρ (ρt F) (ρt F') (hρt_norm F) (hρt_norm F')
      have hretr : ‖ρt F - ρt F'‖ ≤ ‖F - F'‖ := by
        have := hρt_lip.dist_le_mul F F'
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at this
        exact this
      exact hbase.trans (mul_le_mul_of_nonneg_left hretr hc0)
  have hfix₁' : Ψ' force₁ = force₁ := by
    have hmem : force₁ ∈ Metric.closedBall (0 : timeL2
        (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T) ρ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hball₁
    have hρt : ρt force₁ = force₁ := recenteredBallRetraction_eq_self_of_mem hmem
    change nemytskiiMixedForcingMap (I := I) (M := M) g₀ a hLip hT (ρt force₁) = force₁
    rw [hρt]
    exact hfix₁.symm
  have hfix₂' : Ψ' force₂ = force₂ := by
    have hmem : force₂ ∈ Metric.closedBall (0 : timeL2
        (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T) ρ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hball₂
    have hρt : ρt force₂ = force₂ := recenteredBallRetraction_eq_self_of_mem hmem
    change nemytskiiMixedForcingMap (I := I) (M := M) g₀ a hLip hT (ρt force₂) = force₂
    rw [hρt]
    exact hfix₂.symm
  exact ContractingWith.fixedPoint_unique' hcontr hfix₁' hfix₂'

omit [BoundarylessManifold I M] in
theorem deTurckStrong_unique
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {L : ℝ≥0}
    {Nfun : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2) →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun) {C₁ C₂ : ℝ≥0}
    (hsingle : ∀ (u u' : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)),
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) * max
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) u‖
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) u'‖ * ‖u - u'‖ +
          (C₂ : ℝ) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u - u')‖)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsmall :
      (C₁ : ℝ) * Real.sqrt (1 + T) * ρ * (1 + T) +
          (C₂ : ℝ) * (2 * Real.sqrt T) < 1)
    (force₁ force₂ : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (u₁ u₂ : timeH1 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (field₁ field₂ :
      timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) T)
    (htrace₁ : timeH1.trace0 _ T u₁ = 0)
    (htrace₂ : timeH1.trace0 _ T u₂ = 0)
    (hlink₁ :
      timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) field₁ =
        timeH1.toTimeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T u₁)
    (hlink₂ :
      timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) field₂ =
        timeH1.toTimeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T u₂)
    (heq₁ : timeH1.timeDeriv _ T u₁ =
      timeScaleLaplacian (I := I) (M := M) (a : ℝ) field₁ + force₁)
    (heq₂ : timeH1.timeDeriv _ T u₂ =
      timeScaleLaplacian (I := I) (M := M) (a : ℝ) field₂ + force₂)
    (hforce₁ : force₁ = nemytskii (I := I) (M := M) hLip field₁)
    (hforce₂ : force₂ = nemytskii (I := I) (M := M) hLip field₂)
    (hball₁ : ‖force₁‖ ≤ ρ) (hball₂ : ‖force₂‖ ≤ ρ) :
    force₁ = force₂ ∧ field₁ = field₂ ∧ u₁ = u₂ := by
  let u₀ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2) := 0
  have hcompact := tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2
  have htrace₁' : timeH1.trace0 _ T u₁ =
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) u₀ := by
    simpa only [u₀, map_zero] using htrace₁
  have htrace₂' : timeH1.trace0 _ T u₂ =
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) u₀ := by
    simpa only [u₀, map_zero] using htrace₂
  have hfix₁ := strongNemy_fixed (I := I) (M := M) hT hcompact
    u₀ force₁ u₁ field₁ hLip htrace₁' hlink₁ heq₁ hforce₁
  have hfix₂ := strongNemy_fixed (I := I) (M := M) hT hcompact
    u₀ force₂ u₂ field₂ hLip htrace₂' hlink₂ heq₂ hforce₂
  have hforces : force₁ = force₂ :=
    mixForce_unique (I := I) (M := M) g₀ a hLip hsingle hT hT1 hρ hsmall
      hball₁ hball₂ hfix₁ hfix₂
  rcases strongPair_eq_duhamel (I := I) (M := M) hT hcompact
      u₀ force₁ u₁ field₁ htrace₁' hlink₁ heq₁ with ⟨hfield₁, hu₁⟩
  rcases strongPair_eq_duhamel (I := I) (M := M) hT hcompact
      u₀ force₂ u₂ field₂ htrace₂' hlink₂ heq₂ with ⟨hfield₂, hu₂⟩
  refine ⟨hforces, ?_, ?_⟩
  · calc
      field₁ = maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (a : ℝ) hT u₀ force₁ := hfield₁
      _ = maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (a : ℝ) hT u₀ force₂ := by rw [hforces]
      _ = field₂ := hfield₂.symm
  · calc
      u₁ = maximalRegularityDuhamelMap (I := I) (M := M)
          (a : ℝ) hT u₀ force₁ := hu₁
      _ = maximalRegularityDuhamelMap (I := I) (M := M)
          (a : ℝ) hT u₀ force₂ := by rw [hforces]
      _ = u₂ := hu₂.symm

end DifferentialGeometry.Analysis.Spectral

end
