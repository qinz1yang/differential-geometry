module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.FiniteProduct
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.FiniteProduct
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.Stability
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.TimeDependentForcing
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.ShiftedTame
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.TimeInterval
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.AffineMajorant
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem exists_lipschitz_fixed_forcing_of_tame
    {X Y Z Ptype : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [PseudoMetricSpace Ptype]
    {T R ρ H P : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (hH : 0 ≤ H) (hP : 0 ≤ P)
    (J : X →L[ℝ] Z) (L : timeL2 Y T →L[ℝ] timeL2 X T)
    (hL : ∀ F, ‖L F‖ ≤ H * ‖F‖)
    (hpoint : ∀ F, ∀ᵐ t ∂(timeMeasure T), ‖J (L F t)‖ ≤ P * ‖F‖)
    (hPR : P * ρ ≤ R)
    (N : Ptype → ℝ → {x : X | ‖J x‖ ≤ R} → Y)
    (A B C : ℝ≥0) (D : ℝ) (hD : 0 ≤ D)
    (hzero : ∀ p, ∀ᵐ t ∂(timeMeasure T),
      ‖N p t ⟨0, by simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR⟩‖ ≤ D)
    (htame : ∀ p, ∀ᵐ t ∂(timeMeasure T), ∀ u v : {x : X | ‖J x‖ ≤ R},
      ‖N p t u - N p t v‖ ≤
        (A : ℝ) * R * ‖(u : X) - (v : X)‖ +
        (B : ℝ) * ‖J ((u : X) - (v : X))‖ +
        (C : ℝ) * (‖(u : X)‖ + ‖(v : X)‖) * ‖J ((u : X) - (v : X))‖)
    (hmeas : ∀ p (f : timeL2 X T)
      (_ : ∀ᵐ t ∂(timeMeasure T), f t ∈ {x : X | ‖J x‖ ≤ R}),
      AEStronglyMeasurable (fun t => N p t (aeSetLift
        (show (0 : X) ∈ {x : X | ‖J x‖ ≤ R} by
          simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR) f t)) (timeMeasure T))
    (hκ : (A : ℝ) * R * H + (B : ℝ) * Real.sqrt T * P + 2 * (C : ℝ) * ρ * P * H < 1)
    (hstay : Real.sqrt T * D ≤
      (1 - ((A : ℝ) * R * H + (B : ℝ) * Real.sqrt T * P + 2 * (C : ℝ) * ρ * P * H)) * ρ)
    (K₀ K₁ : ℝ≥0)
    (hparam : ∀ p q, ∀ᵐ t ∂(timeMeasure T), ∀ u : {x : X | ‖J x‖ ≤ R},
      ‖N p t u - N q t u‖ ≤ ((K₁ : ℝ) * ‖(u : X)‖ + (K₀ : ℝ)) * dist p q) :
    let κ := (A : ℝ) * R * H + (B : ℝ) * Real.sqrt T * P + 2 * (C : ℝ) * ρ * P * H
    ∃ F : Ptype → timeL2 Y T,
      LipschitzWith ((K₁ * H.toNNReal * ρ.toNNReal + (Real.sqrt T).toNNReal * K₀) /
        (1 - κ).toNNReal) F ∧
      ∀ p, ‖F p‖ ≤ ρ ∧
        (∀ᵐ t ∂(timeMeasure T), L (F p) t ∈ {x : X | ‖J x‖ ≤ R}) ∧
        F p =ᵐ[timeMeasure T] fun t => N p t (aeSetLift
          (show (0 : X) ∈ {x : X | ‖J x‖ ≤ R} by
            simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR) (L (F p)) t) := by
  classical
  let hz : (0 : X) ∈ {x : X | ‖J x‖ ≤ R} := by
    simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR
  let κ := (A : ℝ) * R * H + (B : ℝ) * Real.sqrt T * P + 2 * (C : ℝ) * ρ * P * H
  have hex (p : Ptype) := exists_fixed_forcing_of_tame hR hρ hH hP J L hL hpoint hPR
    (N p) A B C D hD (hzero p) (htame p) (hmeas p) hκ hstay
  choose F hF hstate hforce using hex
  refine ⟨F, ?_, fun p => ⟨hF p, hstate p, hforce p⟩⟩
  apply LipschitzWith.of_dist_le_mul
  intro p q
  let Gpq := timeNemyTame hz hR J (fun u => u.property) (N p) A B C D hD
    (hzero p) (htame p) (L (F q)) (hstate q) (hmeas p (L (F q)) (hstate q))
  have hcrosspoint : ∀ᵐ t ∂(timeMeasure T),
      ‖(Gpq - F q) t‖ ≤ ((K₁ : ℝ) * dist p q) * ‖L (F q) t‖ + (K₀ : ℝ) * dist p q := by
    filter_upwards [Lp.coeFn_sub Gpq (F q),
      timeNemyTame_ae hz hR J (fun u => u.property) (N p) A B C D hD
        (hzero p) (htame p) (L (F q)) (hstate q) (hmeas p (L (F q)) (hstate q)),
      hforce q, hparam p q, hstate q] with t hsub hpt hqt hpqt hst
    rw [hsub, Pi.sub_apply, hpt, hqt]
    have h := hpqt ⟨L (F q) t, hst⟩
    simpa only [aeSetLift, Set.mem_ofPred_eq, dite_eq_left hst, mul_add, mul_comm, mul_left_comm, mul_assoc] using h
  have hcross : ‖Gpq - F q‖ ≤
      ((K₁ : ℝ) * H * ρ + Real.sqrt T * K₀) * dist p q := by
    have hraw := timeL2_norm_le_of_ae_affine_bound (Gpq - F q) (L (F q))
      (mul_nonneg K₁.coe_nonneg dist_nonneg) (mul_nonneg K₀.coe_nonneg dist_nonneg) hcrosspoint
    have hLq : ‖L (F q)‖ ≤ H * ρ := (hL _).trans
      (mul_le_mul_of_nonneg_left (hF q) hH)
    calc
      ‖Gpq - F q‖ ≤ (K₁ : ℝ) * dist p q * ‖L (F q)‖ +
          Real.sqrt T * ((K₀ : ℝ) * dist p q) := hraw
      _ ≤ (K₁ : ℝ) * dist p q * (H * ρ) +
          Real.sqrt T * ((K₀ : ℝ) * dist p q) := by gcongr
      _ = _ := by ring
  have hbound := tame_fixed_forcing_sub_norm_le hz hR J (fun u => u.property)
    (N p) A B C D hD (hzero p) (htame p) L hL hH hP hpoint
      (F p) (F q) (hstate p) (hstate q) (hforce p)
      (hmeas p (L (F q)) (hstate q)) hcross (le_refl κ) (hF p) (hF q) hκ
  rw [dist_eq_norm]
  simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul,
    Real.coe_toNNReal _ hH, Real.coe_toNNReal _ hρ,
    Real.coe_toNNReal _ (Real.sqrt_nonneg T),
    Real.coe_toNNReal _ (sub_nonneg.mpr hκ.le), mul_div_assoc, div_mul_eq_mul_div] using hbound

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end

section

noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

variable {ι : Type*} [Fintype ι]
variable {Ptype : Type*} [PseudoMetricSpace Ptype]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

theorem exists_lipschitz_vector_fixed_forcing_of_tame
    (hT : 0 < T) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (N : Ptype → ℝ → {u : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) |
      ‖ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a + 1 ≤ a + 2 by linarith)) u‖ ≤ R} →
        PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a))
    (A B C : ℝ≥0) (D : ℝ) (hD : 0 ≤ D)
    (hPR : Real.sqrt (1 + T) * ρ ≤ R)
    (hzero : ∀ p, ∀ᵐ t ∂(timeMeasure T), ‖N p t ⟨0, by simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR⟩‖ ≤ D)
    (htame : ∀ p, ∀ᵐ t ∂(timeMeasure T), ∀ u v,
      ‖N p t u - N p t v‖ ≤ (A : ℝ) * R * ‖(u : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) - (v : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)))‖ +
        (B : ℝ) * ‖ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (I := I) (M := M) (g := g) (r := r) (s := s)
            (show a + 1 ≤ a + 2 by linarith)) ((u : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) - (v : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))))‖ +
        (C : ℝ) * (‖(u : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)))‖ + ‖(v : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)))‖) *
          ‖ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
            (I := I) (M := M) (g := g) (r := r) (s := s)
              (show a + 1 ≤ a + 2 by linarith)) ((u : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) - (v : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))))‖)
    (hmeas : ∀ p (f : timeL2 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) T)
      (_ : ∀ᵐ t ∂(timeMeasure T), ‖ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (I := I) (M := M) (g := g) (r := r) (s := s)
            (show a + 1 ≤ a + 2 by linarith)) (f t)‖ ≤ R),
      AEStronglyMeasurable (fun t => N p t (aeSetLift
        (show (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) ∈
          {u | ‖ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (I := I) (M := M) (g := g) (r := r) (s := s)
            (show a + 1 ≤ a + 2 by linarith)) u‖ ≤ R} by
            simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR) f t)) (timeMeasure T))
    (hκ : (A : ℝ) * R * (1 + T) + (B : ℝ) * Real.sqrt T * Real.sqrt (1 + T) +
      2 * (C : ℝ) * ρ * Real.sqrt (1 + T) * (1 + T) < 1)
    (hstay : Real.sqrt T * D ≤ (1 - ((A : ℝ) * R * (1 + T) +
      (B : ℝ) * Real.sqrt T * Real.sqrt (1 + T) +
      2 * (C : ℝ) * ρ * Real.sqrt (1 + T) * (1 + T))) * ρ)
    (K₀ K₁ : ℝ≥0)
    (hparam : ∀ p q, ∀ᵐ t ∂(timeMeasure T), ∀ u,
      ‖N p t u - N q t u‖ ≤
        ((K₁ : ℝ) * ‖(u : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)))‖ + (K₀ : ℝ)) * dist p q) :
    let κ := (A : ℝ) * R * (1 + T) + (B : ℝ) * Real.sqrt T * Real.sqrt (1 + T) +
      2 * (C : ℝ) * ρ * Real.sqrt (1 + T) * (1 + T)
    ∃ F : Ptype → timeL2 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)) T,
      LipschitzWith ((K₁ * (1 + T).toNNReal * ρ.toNNReal + (Real.sqrt T).toNNReal * K₀) /
        (1 - κ).toNNReal) F ∧
      ∀ p, ‖F p‖ ≤ ρ ∧
      (∀ᵐ t ∂(timeMeasure T),
        ‖ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (I := I) (M := M) (g := g) (r := r) (s := s)
            (show a + 1 ≤ a + 2 by linarith))
          (maximalRegularityDuhamelVectorField hT 0 (F p) t)‖ ≤ R) ∧
      F p =ᵐ[timeMeasure T] fun t => N p t (aeSetLift
        (show (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) ∈
          {u | ‖ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
            (I := I) (M := M) (g := g) (r := r) (s := s)
              (show a + 1 ≤ a + 2 by linarith)) u‖ ≤ R} by
          simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR)
        (maximalRegularityDuhamelVectorField hT 0 (F p)) t) := by
  let J := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
    (I := I) (M := M) (g := g) (r := r) (s := s)
      (show a + 1 ≤ a + 2 by linarith))
  let L := maximalRegularityVectorFieldL (I := I) (M := M) (g := g)
    (r := r) (s := s) (ι := ι) a hT.le
  have hL (F) : ‖L F‖ ≤ (1 + T) * ‖F‖ := by
    exact (L.le_opNorm F).trans (mul_le_mul_of_nonneg_right
      (maximalRegularityVectorFieldL_norm_le hT) (norm_nonneg F))
  have hp (F) : ∀ᵐ t ∂(timeMeasure T), ‖J (L F t)‖ ≤ Real.sqrt (1 + T) * ‖F‖ := by
    dsimp only [L]
    rw [maximalRegularityVectorFieldL_eq_duhamel hT F]
    exact maximalRegularityDuhamelVectorField_Ha1_ae_pointwise_le hT F
  obtain ⟨F, hLip, hF⟩ := exists_lipschitz_fixed_forcing_of_tame hR hρ
    (show 0 ≤ 1 + T by linarith) (Real.sqrt_nonneg _) J L hL hp hPR
      N A B C D hD hzero htame hmeas hκ hstay K₀ K₁ hparam
  refine ⟨F, hLip, ?_⟩
  intro p
  obtain ⟨hbound, hstate, hforce⟩ := hF p
  refine ⟨hbound, ?_, ?_⟩
  · dsimp only [L] at hstate
    rw [maximalRegularityVectorFieldL_eq_duhamel hT (F p)] at hstate
    exact hstate
  · dsimp only [L] at hforce
    rw [maximalRegularityVectorFieldL_eq_duhamel hT (F p)] at hforce
    exact hforce

theorem exists_lipschitz_time_partial_tame_vector
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ)
    (Nfun : Ptype → ℝ → {u : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a + 2)) |
      ‖ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (I := I) (M := M) (g := g₀) (r := r) (s := s)
          (show a + 1 ≤ a + 2 by linarith)) u‖ ≤ R} →
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s a))
    (hNmeas : ∀ p, TimeNemyMeas
      (show (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a + 2))) ∈
        {u | ‖ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (I := I) (M := M) (g := g₀) (r := r) (s := s)
            (show a + 1 ≤ a + 2 by linarith)) u‖ ≤ R} by
          simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le) (Nfun p) τ)
    (A B C : ℝ≥0) (D : ℝ) (hD : 0 ≤ D)
    (hzero : ∀ p, ∀ t ∈ Icc (0 : ℝ) τ,
      ‖Nfun p t ⟨0, by simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le⟩‖ ≤ D)
    (hsmallA : (A : ℝ) * R ≤ 1 / 16)
    (hsmallC : (C : ℝ) * R ≤ 1 / 16)
    (hsingle : ∀ p, ∀ t ∈ Icc (0 : ℝ) τ,
      ∀ u u',
      ‖Nfun p t u - Nfun p t u'‖ ≤
        (A : ℝ) * R * ‖(u : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a + 2))) - (u' : _)‖ +
        (B : ℝ) * ‖ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (I := I) (M := M) (g := g₀) (r := r) (s := s)
            (show a + 1 ≤ a + 2 by linarith)) ((u : _) - (u' : _))‖ +
        (C : ℝ) * (‖(u : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a + 2)))‖ + ‖(u' : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a + 2)))‖) *
          ‖ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
            (I := I) (M := M) (g := g₀) (r := r) (s := s)
              (show a + 1 ≤ a + 2 by linarith)) ((u : _) - (u' : _))‖)
    (K₀ K₁ : ℝ≥0)
    (hparam : ∀ p q, ∀ t ∈ Icc (0 : ℝ) τ, ∀ u,
      ‖Nfun p t u - Nfun q t u‖ ≤
        ((K₁ : ℝ) * ‖(u : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a + 2)))‖ + (K₀ : ℝ)) * dist p q) :
    ∃ T₀ : ℝ,
      T₀ = min τ (min 1 (min (1 / (64 * ((B : ℝ) + 1) ^ 2))
        ((((R / 4) / (2 * (D + 1))) ^ 2)))) ∧
      0 < T₀ ∧ ∀ {T : ℝ} (hT : 0 < T), T ≤ T₀ →
      let κ := (A : ℝ) * R * (1 + T) + (B : ℝ) * Real.sqrt T * Real.sqrt (1 + T) +
        2 * (C : ℝ) * (R / 4) * Real.sqrt (1 + T) * (1 + T)
      ∃ (u : Ptype → timeH1 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s a)) T)
        (gforce : Ptype → timeL2 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s a)) T),
        LipschitzWith
          ((K₁ * (1 + T).toNNReal * (R / 4).toNNReal + (Real.sqrt T).toNNReal * K₀) /
            (1 - κ).toNNReal) gforce ∧
        LipschitzWith
          (2 * ((K₁ * (1 + T).toNNReal * (R / 4).toNNReal + (Real.sqrt T).toNNReal * K₀) /
            (1 - κ).toNNReal)) u ∧
        ∀ p,
        let field := maximalRegularityDuhamelVectorField hT
          (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a + 2))) (gforce p)
        u p = maximalRegularityDuhamelVectorMap hT
            (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a + 2))) (gforce p) ∧
          (∀ᵐ t ∂(timeMeasure T),
            field t ∈ {v : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a + 2)) |
              ‖ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
                (I := I) (M := M) (g := g₀) (r := r) (s := s)
                (show a + 1 ≤ a + 2 by linarith)) v‖ ≤ R}) ∧
          gforce p =ᵐ[timeMeasure T]
            (fun t => Nfun p t (aeSetLift
              (show (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a + 2))) ∈
                {v | ‖ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
                  (I := I) (M := M) (g := g₀) (r := r) (s := s)
                    (show a + 1 ≤ a + 2 by linarith)) v‖ ≤ R} by
                  simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le) field t)) ∧
          (u p).toFunL2 =
            (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
              (I := I) (M := M) (g := g₀) (r := r) (s := s)
                (show a ≤ a + 2 by linarith))).compLpL 2 (timeMeasure T) field ∧
          timeH1.trace0 _ T (u p) = 0 ∧
          timeH1.timeDeriv _ T (u p) =
            (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
              tensorScaleLaplacian (I := I) (M := M) (g := g₀) (r := r) (s := s) a)).compLpL
                2 (timeMeasure T) field + gforce p ∧
          ‖gforce p‖ ≤ R / 4 := by
  set T₀ : ℝ := min τ (min 1 (min (1 / (64 * ((B : ℝ) + 1) ^ 2))
    (((R / 4) / (2 * (D + 1))) ^ 2))) with hT₀def
  have hD1 : 0 < D + 1 := add_pos_of_nonneg_of_pos hD zero_lt_one
  have hT₀ : 0 < T₀ := by
    rw [hT₀def]
    refine lt_min hτ (lt_min one_pos (lt_min (by positivity) ?_))
    positivity
  refine ⟨T₀, hT₀def, hT₀, ?_⟩
  intro T hT hTT₀
  have hTτ : T ≤ τ := le_trans hTT₀ (hT₀def ▸ min_le_left _ _)
  have hTbase : T ≤ min 1 (min (1 / (64 * ((B : ℝ) + 1) ^ 2))
      (((R / 4) / (2 * (D + 1))) ^ 2)) :=
    le_trans hTT₀ (hT₀def ▸ min_le_right _ _)
  have hT1 : T ≤ 1 := le_trans hTbase (min_le_left _ _)
  have hTlo : T ≤ 1 / (64 * ((B : ℝ) + 1) ^ 2) :=
    le_trans hTbase (le_trans (min_le_right _ _) (min_le_left _ _))
  have hTstay : T ≤ ((R / 4) / (2 * (D + 1))) ^ 2 :=
    le_trans hTbase (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨hPR, hκ, hstay⟩ := tame_forcing_contraction_bounds hR.le hT1
    A B C hD hTlo hTstay hsmallA hsmallC
  have htime : ∀ᵐ t ∂(timeMeasure T), t ∈ Icc (0 : ℝ) τ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ⟨ht.1, ht.2.trans hTτ⟩
  obtain ⟨F, hLip, hF⟩ := exists_lipschitz_vector_fixed_forcing_of_tame
    (I := I) (M := M) (g := g₀) (r := r) (s := s) (a := a) (ι := ι) hT hR.le
    (div_nonneg hR.le (by norm_num : (0 : ℝ) ≤ 4)) Nfun A B C D hD hPR
    (fun p => by filter_upwards [htime] with t ht; exact hzero p t ht)
    (fun p => by filter_upwards [htime] with t ht; exact hsingle p t ht)
    (fun p f hf => hNmeas p hTτ f hf) (by linarith only [hκ]) hstay K₀ K₁
    (fun p q => by filter_upwards [htime] with t ht; exact hparam p q t ht)
  have hcompact := DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator
    (I := I) (M := M) g₀ r s
  refine ⟨fun p => maximalRegularityDuhamelVectorMap hT
      (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a + 2))) (F p),
    F, hLip, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro p q
    have hmap := maximalRegularityDuhamelVectorMap_dist_le hT
      hcompact
      (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ r s (a + 2))) (F p) (F q)
    exact hmap.trans (by simpa only [NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc] using
      mul_le_mul_of_nonneg_left (hLip.dist_le_mul p q) (by norm_num : (0 : ℝ) ≤ 2))
  intro p
  obtain ⟨hbound, hstate, hforce⟩ := hF p
  refine ⟨rfl, hstate, hforce, ?_, ?_, ?_, hbound⟩
  · exact (maximalRegularityDuhamelVectorField_toFunL2 hT
      hcompact _ (F p)).symm
  · exact (maximalRegularityDuhamelVectorMap_trace0 hT 0 (F p)).trans (map_zero _)
  · exact maximalRegularityDuhamelVectorMap_timeDeriv_eq hT
      hcompact _ (F p)

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end
end

section

open scoped NNReal

namespace DifferentialGeometry.Analysis.Parabolic

variable {𝕜 T A X Y Z V : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

theorem shifted_remainder_parameter_sub_norm_le
    (m : A →L[𝕜] Y →L[𝕜] Y)
    (Q : X →L[𝕜] Y) (J : X →L[𝕜] Z) (D : Z →L[𝕜] Y)
    (d : Y →L[𝕜] Y) (q : A) (P : X →L[𝕜] V)
    (alpha alpha' : T → Z → A) (reaction reaction' : T → Z → Y)
    (f k v : X) (t : T) (A₀ Ka Kb : ℝ≥0) {W : ℝ}
    (hQk : ‖Q k‖ ≤ W)
    (hAf : ‖alpha t (J v)‖ ≤ A₀)
    (hAlpha : ‖alpha t (J v) - alpha' t (J v)‖ ≤ Ka * ‖P (f - k)‖)
    (hReaction : ‖reaction t (J v) - reaction' t (J v)‖ ≤ Kb * ‖P (f - k)‖) :
    ‖shiftedRemainder m Q J D d q alpha reaction f t v -
        shiftedRemainder m Q J D d q alpha' reaction' k t v‖ ≤
      (‖m‖ * Ka * ‖P‖ * ‖Q‖ * ‖v‖ +
        (‖m‖ * A₀ * ‖Q‖ + ‖m‖ * Ka * ‖P‖ * W + Kb * ‖P‖)) * ‖f - k‖ := by
  have hA : ‖alpha t (J v) - alpha' t (J v)‖ ≤
      (Ka : ℝ) * (‖P‖ * ‖f - k‖) :=
    hAlpha.trans (mul_le_mul_of_nonneg_left (P.le_opNorm _) Ka.coe_nonneg)
  have hB : ‖reaction t (J v) - reaction' t (J v)‖ ≤
      (Kb : ℝ) * (‖P‖ * ‖f - k‖) :=
    hReaction.trans (mul_le_mul_of_nonneg_left (P.le_opNorm _) Kb.coe_nonneg)
  have hterm := m.le_of_opNorm₂_le_of_le le_rfl hA (Q.le_opNorm v)
  have hprincipal := m.le_of_opNorm₂_le_of_le le_rfl hAf (Q.le_opNorm (f - k))
  have hshift := m.le_of_opNorm₂_le_of_le le_rfl hA hQk
  have heq : shiftedRemainder m Q J D d q alpha reaction f t v -
        shiftedRemainder m Q J D d q alpha' reaction' k t v =
      m (alpha t (J v) - alpha' t (J v)) (Q v) +
        m (alpha t (J v)) (Q (f - k)) +
        m (alpha t (J v) - alpha' t (J v)) (Q k) +
        (reaction t (J v) - reaction' t (J v)) := by
    simp only [shiftedRemainder, map_sub, sub_apply]
    module
  rw [heq]
  calc
    _ ≤ ‖m (alpha t (J v) - alpha' t (J v)) (Q v)‖ +
        ‖m (alpha t (J v)) (Q (f - k))‖ +
        ‖m (alpha t (J v) - alpha' t (J v)) (Q k)‖ +
        ‖reaction t (J v) - reaction' t (J v)‖ := norm_add₄_le
    _ ≤ ‖m‖ * ((Ka : ℝ) * (‖P‖ * ‖f - k‖)) * (‖Q‖ * ‖v‖) +
        ‖m‖ * (A₀ : ℝ) * (‖Q‖ * ‖f - k‖) +
        ‖m‖ * ((Ka : ℝ) * (‖P‖ * ‖f - k‖)) * W +
        (Kb : ℝ) * (‖P‖ * ‖f - k‖) :=
      add_le_add (add_le_add (add_le_add hterm hprincipal) hshift) hB
    _ = _ := by ring

theorem shifted_remainder_parameter_sub_norm_le_on_closedBall
    (m : A →L[𝕜] Y →L[𝕜] Y)
    (Q : X →L[𝕜] Y) (J : X →L[𝕜] Z) (D : Z →L[𝕜] Y)
    (d : Y →L[𝕜] Y) (q : A) (P : X →L[𝕜] V)
    (f₀ : X) {δ : ℝ}
    (alpha : Metric.closedBall f₀ δ → T → Z → A)
    (reaction : Metric.closedBall f₀ δ → T → Z → Y)
    (f k : Metric.closedBall f₀ δ) (v : X) (t : T) (A₀ Ka Kb : ℝ≥0)
    (hAf : ‖alpha f t (J v)‖ ≤ A₀)
    (hAlpha : ‖alpha f t (J v) - alpha k t (J v)‖ ≤ Ka * ‖P ((f : X) - (k : X))‖)
    (hReaction : ‖reaction f t (J v) - reaction k t (J v)‖ ≤ Kb * ‖P ((f : X) - (k : X))‖) :
    let W := ‖Q f₀‖ + ‖Q‖ * δ
    let K₁ := ‖m‖ * Ka * ‖P‖ * ‖Q‖
    let K₀ := ‖m‖ * A₀ * ‖Q‖ + ‖m‖ * Ka * ‖P‖ * W + Kb * ‖P‖
    ‖shiftedRemainder m Q J D d q (alpha f) (reaction f) (f : X) t v -
        shiftedRemainder m Q J D d q (alpha k) (reaction k) (k : X) t v‖ ≤
      (K₁ * ‖v‖ + K₀) * ‖(f : X) - (k : X)‖ := by
  have hk : ‖(k : X) - f₀‖ ≤ δ := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using k.property
  have hQk : ‖Q (k : X)‖ ≤ ‖Q f₀‖ + ‖Q‖ * δ := by
    calc
      ‖Q (k : X)‖ ≤ ‖Q f₀‖ + ‖Q (k : X) - Q f₀‖ := norm_le_norm_add_norm_sub' _ _
      _ = ‖Q f₀‖ + ‖Q ((k : X) - f₀)‖ := by rw [map_sub]
      _ ≤ ‖Q f₀‖ + ‖Q‖ * δ := add_le_add le_rfl
        ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg Q)))
  exact shifted_remainder_parameter_sub_norm_le m Q J D d q P
    (alpha f) (alpha k) (reaction f) (reaction k) f k v t A₀ Ka Kb hQk hAf hAlpha hReaction

end DifferentialGeometry.Analysis.Parabolic

open scoped NNReal

namespace DifferentialGeometry.Analysis.Parabolic

variable {A X Y Z V : Type*}
  [SeminormedAddCommGroup A] [NormedSpace ℝ A]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

theorem shifted_remainder_time_parameter_sub_norm_le
    (m : A →L[ℝ] Y →L[ℝ] Y)
    (Q : X →L[ℝ] Y) (J : X →L[ℝ] Z) (D : Z →L[ℝ] Y)
    (d : Y →L[ℝ] Y) (q : A) (P : X →L[ℝ] V)
    (f₀ : X) {δ : ℝ}
    (alpha : Metric.closedBall f₀ δ → ℝ → Z → A)
    (reaction : Metric.closedBall f₀ δ → ℝ → Z → Y)
    (f k : Metric.closedBall f₀ δ) (v : X) (s s' t : ℝ)
    (A₀ Ka Kb : ℝ≥0)
    (hAf : ‖alpha f (s + t) (J v)‖ ≤ A₀)
    (hAlpha : ‖alpha f (s + t) (J v) - alpha k (s' + t) (J v)‖ ≤
      Ka * max |s - s'| ‖P ((f : X) - (k : X))‖)
    (hReaction : ‖reaction f (s + t) (J v) - reaction k (s' + t) (J v)‖ ≤
      Kb * max |s - s'| ‖P ((f : X) - (k : X))‖) :
    let Cq := ‖Q f₀‖ + ‖Q‖ * δ
    let K₁ := ‖m‖ * Ka * max 1 ‖P‖ * ‖Q‖
    let K₀ := ‖m‖ * A₀ * ‖Q‖ + ‖m‖ * Ka * max 1 ‖P‖ * Cq + Kb * max 1 ‖P‖
    ‖shiftedRemainder m Q J D d q
        (fun t z => alpha f (s + t) z) (fun t z => reaction f (s + t) z) f t v -
      shiftedRemainder m Q J D d q
        (fun t z => alpha k (s' + t) z) (fun t z => reaction k (s' + t) z) k t v‖ ≤
      (K₁ * ‖v‖ + K₀) * dist (s, f) (s', k) := by
  intro Cq K₁ K₀
  have hδ : 0 ≤ δ := dist_nonneg.trans (Metric.mem_closedBall.mp k.property)
  let Qp := Q.comp (ContinuousLinearMap.snd ℝ ℝ X)
  let Jp := J.comp (ContinuousLinearMap.snd ℝ ℝ X)
  let Pp := (ContinuousLinearMap.fst ℝ ℝ X).prod
    (P.comp (ContinuousLinearMap.snd ℝ ℝ X))
  have hQp : ‖Qp‖ ≤ ‖Q‖ := by
    exact (Q.opNorm_comp_le _).trans
      (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_snd_le ℝ ℝ X) (norm_nonneg Q))
  have hPp : ‖Pp‖ ≤ max 1 ‖P‖ := by
    dsimp only [Pp]
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    apply max_le_max (ContinuousLinearMap.norm_fst_le ℝ ℝ X)
    exact (P.opNorm_comp_le _).trans
      (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_snd_le ℝ ℝ X) (norm_nonneg P))
  have hk : ‖(k : X) - f₀‖ ≤ δ := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using k.property
  have hQk : ‖Qp (s', (k : X))‖ ≤ Cq := by
    change ‖Q (k : X)‖ ≤ Cq
    calc
      _ ≤ ‖Q f₀‖ + ‖Q (k : X) - Q f₀‖ := norm_le_norm_add_norm_sub' _ _
      _ = ‖Q f₀‖ + ‖Q ((k : X) - f₀)‖ := by rw [map_sub]
      _ ≤ Cq := add_le_add le_rfl
        ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg Q)))
  have hJpv : Jp (0, v) = J v := rfl
  have hparam : ‖Pp ((s, (f : X)) - (s', (k : X)))‖ =
      max |s - s'| ‖P ((f : X) - (k : X))‖ := rfl
  have hraw := shifted_remainder_parameter_sub_norm_le m Qp Jp D d q Pp
    (fun t z => alpha f (s + t) z) (fun t z => alpha k (s' + t) z)
    (fun t z => reaction f (s + t) z) (fun t z => reaction k (s' + t) z)
    (s, (f : X)) (s', (k : X)) (0, v) t A₀ Ka Kb hQk hAf
    (by simpa only [hparam, hJpv] using hAlpha)
    (by simpa only [hparam, hJpv] using hReaction)
  have hv : ‖((0 : ℝ), v)‖ = ‖v‖ := by
    simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  have hdist : ‖(s, (f : X)) - (s', (k : X))‖ = dist (s, f) (s', k) := by
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.dist_eq,
      Subtype.dist_eq, dist_eq_norm]
  change ‖shiftedRemainder m Q J D d q
      (fun t z => alpha f (s + t) z) (fun t z => reaction f (s + t) z) f t v -
    shiftedRemainder m Q J D d q
      (fun t z => alpha k (s' + t) z) (fun t z => reaction k (s' + t) z) k t v‖ ≤ _ at hraw
  rw [hv, hdist] at hraw
  refine hraw.trans ?_
  have hCq : 0 ≤ Cq := by dsimp only [Cq]; positivity
  dsimp only [K₁, K₀]
  gcongr

end DifferentialGeometry.Analysis.Parabolic
end

section

noncomputable section
open MeasureTheory Set Filter
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {A X Y Z : Type*}
  [SeminormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem shiftedRemainder_timeNemyMeas
    (m : A →L[ℝ] Y →L[ℝ] Y)
    (Q : X →L[ℝ] Y) (J : X →L[ℝ] Z) (D : Z →L[ℝ] Y)
    (d : Y →L[ℝ] Y) (q : A)
    (alpha : ℝ → Z → A) (reaction : ℝ → Z → Y) (f : X)
    {R τ : ℝ} {S : Set X} (hzero : (0 : X) ∈ S)
    (hS : ∀ u : S, ‖J (u : X)‖ ≤ R)
    (ha : Continuous (fun p : Set.Icc (0 : ℝ) τ × Metric.closedBall (0 : Z) R =>
      alpha p.1 p.2))
    (hB : Continuous (fun p : Set.Icc (0 : ℝ) τ × Metric.closedBall (0 : Z) R =>
      reaction p.1 p.2)) :
    Continuous (fun p : Set.Icc (0 : ℝ) τ × S =>
      shiftedRemainder m Q J D d q alpha reaction f p.1 (p.2 : X)) ∧
      TimeNemyMeas hzero
        (fun t (u : S) => shiftedRemainder m Q J D d q alpha reaction f t (u : X)) τ := by
  let hj : S → Metric.closedBall (0 : Z) R := fun u =>
    ⟨J (u : X), by simpa only [Metric.mem_closedBall, dist_zero_right] using hS u⟩
  have hjc : Continuous hj :=
    (J.continuous.comp continuous_subtype_val).subtype_mk _
  have hJ : Continuous (fun p : Set.Icc (0 : ℝ) τ × S => J (p.2 : X)) :=
    J.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hQ : Continuous (fun p : Set.Icc (0 : ℝ) τ × S => Q (p.2 : X)) :=
    Q.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have ha' : Continuous (fun p : Set.Icc (0 : ℝ) τ × S => alpha p.1 (J (p.2 : X))) :=
    ha.comp (continuous_fst.prodMk (hjc.comp continuous_snd))
  have hB' : Continuous (fun p : Set.Icc (0 : ℝ) τ × S => reaction p.1 (J (p.2 : X))) :=
    hB.comp (continuous_fst.prodMk (hjc.comp continuous_snd))
  have hN : Continuous (fun p : Set.Icc (0 : ℝ) τ × S =>
      m (alpha p.1 (J (p.2 : X)) - q) (Q (p.2 : X)) +
      m (alpha p.1 (J (p.2 : X))) (Q f) +
      reaction p.1 (J (p.2 : X)) - d (D (J (p.2 : X)))) :=
    ((((m.continuous.comp (ha'.sub continuous_const)).clm_apply hQ).add
      ((m.continuous.comp ha').clm_apply continuous_const)).add hB').sub
        (d.continuous.comp (D.continuous.comp hJ))
  refine ⟨?_, ?_⟩
  · simpa only [shiftedRemainder] using hN
  · apply QuasiLinear.timeNemy_of_contOn_Icc hzero
    simpa only [shiftedRemainder] using hN

end DifferentialGeometry.Analysis.Parabolic
end
end


noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

local instance TensorMaximalRegularity.Existence.ShiftedCoefficients.vectorTensorHsNormedSpace
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ) :
    NormedSpace ℝ (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)) := inferInstance

theorem exists_uniform_time_shifted_vector
    {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    (m : A →L[ℝ] PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) →L[ℝ]
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a))
    (Q : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a))
    (D : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)) →L[ℝ]
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a))
    (d : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) →L[ℝ]
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a))
    (q : A) (b₀ : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a))
    (f₀ : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)))
    {δ R τ : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hτ : 0 < τ)
    (alpha : Metric.closedBall f₀ δ → ℝ →
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)) → A)
    (reaction : Metric.closedBall f₀ δ → ℝ →
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)) →
        PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a))
    (K L Cb M₀ : ℝ≥0)
    (halip : ∀ f t, t ∈ Icc (0 : ℝ) τ →
      LipschitzOnWith L (alpha f t) (Metric.closedBall 0 R))
    (haclose : ∀ f t, t ∈ Icc (0 : ℝ) τ → ∀ z, ‖z‖ ≤ R →
      ‖alpha f t z - q‖ ≤ (K : ℝ) * R)
    (hreaction : ∀ f t, t ∈ Icc (0 : ℝ) τ →
      LipschitzOnWith Cb (reaction f t) (Metric.closedBall 0 R))
    (hreaction_zero : ∀ f t, t ∈ Icc (0 : ℝ) τ →
      ‖reaction f t 0 - b₀‖ ≤ (M₀ : ℝ) * R)
    (hsmallA : (‖m‖ * K * ‖Q‖) * R ≤ 1 / 16)
    (hsmallC : (‖m‖ * L * ‖Q‖) * R ≤ 1 / 16) :
    let J := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (I := I) (M := M) (g := g) (r := r) (s := s) (show a + 1 ≤ a + 2 by linarith))
    let N := fun f t (v : {v : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) |
      ‖J v‖ ≤ R}) => shiftedRemainder m Q J D d q (alpha f) (reaction f) f t v
    let Bconst : ℝ≥0 := ‖m‖₊ * L * (‖Q f₀‖ + ‖Q‖ * δ).toNNReal + Cb + ‖d‖₊ * ‖D‖₊
    let D₀ := ‖m‖ * (‖q‖ + (K : ℝ) * R) * (‖Q f₀‖ + ‖Q‖ * δ) +
      ‖b₀‖ + (M₀ : ℝ) * R
    (∀ f, TimeNemyMeas
      (show (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) ∈
        {v | ‖J v‖ ≤ R} by simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le)
      (N f) τ) →
    ∃ T₀ : ℝ,
      T₀ = min τ (min 1 (min (1 / (64 * ((Bconst : ℝ) + 1) ^ 2))
        (((R / 4) / (2 * (D₀ + 1))) ^ 2))) ∧
      0 < T₀ ∧ ∀ (f : Metric.closedBall f₀ δ) {T : ℝ} (hT : 0 < T), T ≤ T₀ →
      ∃ (u : timeH1 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)) T)
        (gforce : timeL2 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)) T),
        let field := maximalRegularityDuhamelVectorField hT
          (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) gforce
        u = maximalRegularityDuhamelVectorMap hT
            (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) gforce ∧
          (∀ᵐ t ∂(timeMeasure T), field t ∈ {v | ‖J v‖ ≤ R}) ∧
          gforce =ᵐ[timeMeasure T] (fun t => N f t (aeSetLift
            (show (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) ∈
              {v | ‖J v‖ ≤ R} by
                simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le) field t)) ∧
          u.toFunL2 =
            (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
              (I := I) (M := M) (g := g) (r := r) (s := s) (show a ≤ a + 2 by linarith))).compLpL
                2 (timeMeasure T) field ∧
          timeH1.trace0 _ T u = 0 ∧
          timeH1.timeDeriv _ T u =
            (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
              tensorScaleLaplacian (I := I) (M := M) (g := g) (r := r) (s := s) a)).compLpL
                2 (timeMeasure T) field + gforce ∧
          ‖gforce‖ ≤ R / 4 := by
  intro J N Bconst D₀ hNmeas
  let Aconst : ℝ≥0 := ‖m‖₊ * K * ‖Q‖₊
  let Cconst : ℝ≥0 := ‖m‖₊ * L * ‖Q‖₊
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have huniform := shifted_remainder_uniform_tame_estimate m Q J D d q b₀ f₀ hδ hR.le
    alpha reaction (Icc (0 : ℝ) τ) K L Cb M₀ halip haclose hreaction hreaction_zero
  have hsmallA' : (Aconst : ℝ) * R ≤ 1 / 16 := by
    simpa only [Aconst, NNReal.coe_mul, coe_nnNorm] using hsmallA
  have hsmallC' : (Cconst : ℝ) * R ≤ 1 / 16 := by
    simpa only [Cconst, NNReal.coe_mul, coe_nnNorm] using hsmallC
  let T₀ := min τ (min 1 (min (1 / (64 * ((Bconst : ℝ) + 1) ^ 2))
    (((R / 4) / (2 * (D₀ + 1))) ^ 2)))
  have hT₀ : 0 < T₀ := by dsimp only [T₀]; positivity
  refine ⟨T₀, rfl, hT₀, ?_⟩
  intro f T hT hTT₀
  obtain ⟨Tf, hTf, _, hsol⟩ := time_partial_tame_vector g r s a hR hτ (N f) (hNmeas f)
    Aconst Bconst Cconst D₀ hD₀
    (fun t ht => (huniform f t ht).2) hsmallA' hsmallC'
    (fun t ht u v => (huniform f t ht).1 u v u.property v.property)
  apply hsol hT
  exact hTT₀.trans_eq hTf.symm

theorem exists_uniform_time_translated_vector_lipschitz
    {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    (m : A →L[ℝ] PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) →L[ℝ]
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a))
    (Q : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a))
    (D : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)) →L[ℝ]
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a))
    (d : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) →L[ℝ]
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a))
    (q : A) (b₀ : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a))
    (f₀ : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)))
    {δ R ρ : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hρ : 0 < ρ)
    (alpha : Metric.closedBall f₀ δ → ℝ →
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)) → A)
    (reaction : Metric.closedBall f₀ δ → ℝ →
      PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)) →
        PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a))
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (P : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) →L[ℝ] V)
    (K L Cb M₀ CaParam CbParam : ℝ≥0)
    (halip : ∀ f t, t ∈ Icc (-ρ) ρ →
      LipschitzOnWith L (alpha f t) (Metric.closedBall 0 R))
    (haclose : ∀ f t, t ∈ Icc (-ρ) ρ → ∀ z, ‖z‖ ≤ R →
      ‖alpha f t z - q‖ ≤ (K : ℝ) * R)
    (hreaction : ∀ f t, t ∈ Icc (-ρ) ρ →
      LipschitzOnWith Cb (reaction f t) (Metric.closedBall 0 R))
    (hreaction_zero : ∀ f t, t ∈ Icc (-ρ) ρ →
      ‖reaction f t 0 - b₀‖ ≤ (M₀ : ℝ) * R)
    (hsmallA : (‖m‖ * K * ‖Q‖) * R ≤ 1 / 16)
    (hsmallC : (‖m‖ * L * ‖Q‖) * R ≤ 1 / 16)
    (haJoint : ∀ f, Continuous (fun p : Icc (-ρ) ρ × Metric.closedBall
      (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1))) R =>
        alpha f p.1 p.2))
    (hbJoint : ∀ f, Continuous (fun p : Icc (-ρ) ρ × Metric.closedBall
      (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1))) R =>
        reaction f p.1 p.2))
    (haParam : ∀ f k t, t ∈ Icc (-ρ) ρ → ∀ t', t' ∈ Icc (-ρ) ρ →
      ∀ z, ‖z‖ ≤ R →
      ‖alpha f t z - alpha k t' z‖ ≤
        CaParam * max |t - t'| ‖P ((f : _) - (k : _))‖)
    (hbParam : ∀ f k t, t ∈ Icc (-ρ) ρ → ∀ t', t' ∈ Icc (-ρ) ρ →
      ∀ z, ‖z‖ ≤ R →
      ‖reaction f t z - reaction k t' z‖ ≤
        CbParam * max |t - t'| ‖P ((f : _) - (k : _))‖) :
    let J := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (I := I) (M := M) (g := g) (r := r) (s := s) (show a + 1 ≤ a + 2 by linarith))
    let Params := Icc (-ρ / 4) (ρ / 4) × Metric.closedBall f₀ δ
    let Cq := ‖Q f₀‖ + ‖Q‖ * δ
    let A₀ := (‖q‖ + (K : ℝ) * R).toNNReal
    let Hparam : ℝ≥0 := max 1 ‖P‖₊
    let K₁ := ‖m‖₊ * CaParam * Hparam * ‖Q‖₊
    let K₀ := ‖m‖₊ * A₀ * ‖Q‖₊ + ‖m‖₊ * CaParam * Hparam * Cq.toNNReal +
      CbParam * Hparam
    let N := fun (p : Params) t
      (v : {v : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) |
      ‖J v‖ ≤ R}) => shiftedRemainder m Q J D d q
        (fun t z => alpha p.2 ((p.1 : ℝ) + t) z)
        (fun t z => reaction p.2 ((p.1 : ℝ) + t) z) p.2 t v
    let Bconst : ℝ≥0 := ‖m‖₊ * L * (‖Q f₀‖ + ‖Q‖ * δ).toNNReal + Cb + ‖d‖₊ * ‖D‖₊
    let D₀ := ‖m‖ * (‖q‖ + (K : ℝ) * R) * (‖Q f₀‖ + ‖Q‖ * δ) +
      ‖b₀‖ + (M₀ : ℝ) * R
    ∃ T₀ : ℝ,
      T₀ = min (ρ / 4) (min 1 (min (1 / (64 * ((Bconst : ℝ) + 1) ^ 2))
        (((R / 4) / (2 * (D₀ + 1))) ^ 2))) ∧
      0 < T₀ ∧ ∀ {T : ℝ} (hT : 0 < T), T ≤ T₀ →
      let κ := (‖m‖ * K * ‖Q‖) * R * (1 + T) +
        (Bconst : ℝ) * Real.sqrt T * Real.sqrt (1 + T) +
        2 * (‖m‖ * L * ‖Q‖) * (R / 4) * Real.sqrt (1 + T) * (1 + T)
      ∃ (u : Params → timeH1 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)) T)
        (gforce : Params → timeL2 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)) T),
        LipschitzWith
          ((K₁ * (1 + T).toNNReal * (R / 4).toNNReal + (Real.sqrt T).toNNReal * K₀) /
            (1 - κ).toNNReal) gforce ∧
        LipschitzWith
          (2 * ((K₁ * (1 + T).toNNReal * (R / 4).toNNReal + (Real.sqrt T).toNNReal * K₀) /
            (1 - κ).toNNReal)) u ∧
        ∀ f,
        let field := maximalRegularityDuhamelVectorField hT
          (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) (gforce f)
        u f = maximalRegularityDuhamelVectorMap hT
            (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) (gforce f) ∧
          (∀ᵐ t ∂(timeMeasure T), field t ∈ {v | ‖J v‖ ≤ R}) ∧
          gforce f =ᵐ[timeMeasure T] (fun t => N f t (aeSetLift
            (show (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) ∈
              {v | ‖J v‖ ≤ R} by
                simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le) field t)) ∧
          (u f).toFunL2 =
            (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
              (I := I) (M := M) (g := g) (r := r) (s := s) (show a ≤ a + 2 by linarith))).compLpL
                2 (timeMeasure T) field ∧
          timeH1.trace0 _ T (u f) = 0 ∧
          timeH1.timeDeriv _ T (u f) =
            (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
              tensorScaleLaplacian (I := I) (M := M) (g := g) (r := r) (s := s) a)).compLpL
                2 (timeMeasure T) field + gforce f ∧
          ‖gforce f‖ ≤ R / 4 := by
  intro J Params Cq A₀ Hparam K₁ K₀ N Bconst D₀
  let Aconst : ℝ≥0 := ‖m‖₊ * K * ‖Q‖₊
  let Cconst : ℝ≥0 := ‖m‖₊ * L * ‖Q‖₊
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hCq : 0 ≤ Cq := by dsimp only [Cq]; positivity
  have hA₀ : 0 ≤ ‖q‖ + (K : ℝ) * R := by positivity
  have htime (p : Params) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (ρ / 4)) :
      (p.1 : ℝ) + t ∈ Icc (-ρ) ρ := by
    constructor <;> linarith [p.1.property.1, p.1.property.2, ht.1, ht.2]
  have huniform := shifted_remainder_uniform_tame_estimate m Q J D d q b₀ f₀ hδ hR.le
    alpha reaction (Icc (-ρ) ρ) K L Cb M₀ halip haclose hreaction hreaction_zero
  have hsmallA' : (Aconst : ℝ) * R ≤ 1 / 16 := by
    simpa only [Aconst, NNReal.coe_mul, coe_nnNorm] using hsmallA
  have hsmallC' : (Cconst : ℝ) * R ≤ 1 / 16 := by
    simpa only [Cconst, NNReal.coe_mul, coe_nnNorm] using hsmallC
  have hNmeas (p : Params) : TimeNemyMeas
      (show (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s (a + 2))) ∈
        {v | ‖J v‖ ≤ R} by simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le)
      (N p) (ρ / 4) := by
    let shiftTime : Icc (0 : ℝ) (ρ / 4) → Icc (-ρ) ρ :=
      fun t => ⟨(p.1 : ℝ) + t, htime p t t.property⟩
    have hshiftTime : Continuous shiftTime :=
      (continuous_const.add continuous_subtype_val).subtype_mk _
    intro T hT f hf
    exact (shiftedRemainder_timeNemyMeas m Q J D d q
      (fun t z => alpha p.2 ((p.1 : ℝ) + t) z)
      (fun t z => reaction p.2 ((p.1 : ℝ) + t) z) (p.2 : _)
      (show (0 : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s (a + 2))) ∈
        {v | ‖J v‖ ≤ R} by simpa only [Set.mem_ofPred_eq, map_zero, norm_zero] using hR.le)
      (R := R) (τ := ρ / 4) (fun u => u.property)
      ((haJoint p.2).comp ((hshiftTime.comp continuous_fst).prodMk continuous_snd))
      ((hbJoint p.2).comp ((hshiftTime.comp continuous_fst).prodMk continuous_snd))).2 hT f hf
  have hparam (p k : Params) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (ρ / 4))
      (v : {v : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s (a + 2)) | ‖J v‖ ≤ R}) :
      ‖N p t v - N k t v‖ ≤
        ((K₁ : ℝ) * ‖(v : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs g r s (a + 2)))‖ + K₀) *
          dist p k := by
    have hAf : ‖alpha p.2 ((p.1 : ℝ) + t) (J v)‖ ≤ A₀ := by
      dsimp only [A₀]
      rw [Real.coe_toNNReal _ hA₀]
      exact (norm_le_norm_add_norm_sub' _ q).trans
        (add_le_add le_rfl (haclose p.2 _ (htime p t ht) (J v) v.property))
    have ha := haParam p.2 k.2 ((p.1 : ℝ) + t) (htime p t ht)
      ((k.1 : ℝ) + t) (htime k t ht) (J v) v.property
    have hb := hbParam p.2 k.2 ((p.1 : ℝ) + t) (htime p t ht)
      ((k.1 : ℝ) + t) (htime k t ht) (J v) v.property
    rw [add_sub_add_right_eq_sub] at ha hb
    have h := shifted_remainder_time_parameter_sub_norm_le m Q J D d q P f₀
      alpha reaction p.2 k.2 (v : _) p.1 k.1 t A₀ CaParam CbParam hAf ha hb
    have hdist : dist ((p.1 : ℝ), p.2) ((k.1 : ℝ), k.2) = dist p k := rfl
    rw [hdist] at h
    simpa only [N, K₁, K₀, Hparam, NNReal.coe_add, NNReal.coe_mul, coe_nnNorm,
      NNReal.coe_max, NNReal.coe_one, Real.coe_toNNReal _ hCq, Cq] using h
  have hfamily := exists_lipschitz_time_partial_tame_vector g r s a hR
    (by positivity : 0 < ρ / 4) N hNmeas Aconst Bconst Cconst D₀ hD₀
    (fun p t ht => (huniform p.2 ((p.1 : ℝ) + t) (htime p t ht)).2)
    hsmallA' hsmallC'
    (fun p t ht u v =>
      (huniform p.2 ((p.1 : ℝ) + t) (htime p t ht)).1 u v u.property v.property)
    K₀ K₁ hparam
  exact hfamily

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
