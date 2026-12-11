module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.FiniteProduct
public import DifferentialGeometry.Analysis.Parabolic.TensorHeat.Duhamel.MildSolution
public import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.Duhamel

@[expose] public section

section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace InnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def heatMildSolution (S : BoundedC0Semigroup H) (u0 : H)
    (F : ℝ → H) (t : ℝ) : H :=
  duhamel S u0 F t

theorem heatMildSolution_coeff {ι : Type*} (S : BoundedC0Semigroup H)
    (e : HilbertBasis ι ℝ H) (lambda : ι → ℝ)
    (hlambda : ∀ i, 0 ≤ lambda i)
    (hS : ∀ (t : ℝ), 0 ≤ t → ∀ (i : ι),
      S.toFun t (e i) = Real.exp (-(lambda i) * t) • e i)
    (u0 : H) {F : ℝ → H} (hF : Continuous F) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    e.repr (heatMildSolution S u0 F t) i =
      Real.exp (-(lambda i) * t) * e.repr u0 i +
        ∫ τ in (0 : ℝ)..t,
          Real.exp (-(lambda i) * (t - τ)) * e.repr (F τ) i := by
  have hSop : ∀ {t : ℝ}, 0 ≤ t →
      S.toFun t = abstractSpectralSemigroup e hlambda t := by
    intro t ht
    apply ContinuousLinearMap.ext
    intro u
    have hrepr : HasSum (fun j : ι => e.repr u j • e j) u := e.hasSum_repr u
    have hmap := (S.toFun t).map_tsum hrepr.summable
    rw [hrepr.tsum_eq] at hmap
    rw [hmap, abstractSpectralSemigroup_apply_of_nonneg e hlambda ht u]
    apply tsum_congr
    intro j
    rw [map_smul, hS t ht j, smul_comm, heatCoeff_def, e.repr_apply_apply]
  have hdu : heatMildSolution S u0 F t = abstractSpectralDuhamel e hlambda u0 F t := by
    unfold heatMildSolution abstractSpectralDuhamel duhamel
    rw [hSop ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [Set.uIcc_of_le ht] at hτ
    exact congrArg (fun A : H →L[ℝ] H => A (F τ))
      (hSop (sub_nonneg.mpr hτ.2))
  rw [hdu]
  exact abstractSpectralDuhamel_repr_apply e hlambda u0 hF ht i

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel

end
end

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial TimeSobolev MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace QuasiLinear.TensorMaximalRegularity.Duhamel

private theorem tensorHeatMildSolutionHs_coeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a}
    (hF : Continuous F) {t : ℝ} (ht : 0 ≤ t)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (TensorHeat.Duhamel.tensorHeatMildSolutionHs (I := I) (M := M) g r s a u₀ F t).coeff i =
      Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * u₀.coeff i +
        perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
          (fun q => (F q).coeff i) t := by
  classical
  have hS : ∀ (t : ℝ), 0 ≤ t → ∀ i : TensorEigenIdx (I := I) (M := M) g r s,
      (TensorHeatEquation.tensorHsBoundedC0Semigroup (I := I) (M := M) g r s a).toFun t
          (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := r) (s := s) a i) =
        Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) •
          Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := r) (s := s) a i := by
    intro t ht i
    apply Spectral.Tensor.SobolevScale.TensorHs.ext
    funext j
    by_cases hji : j = i
    · subst j
      rw [Spectral.Tensor.SobolevScale.TensorHs.smul_coeff, TensorHeatEquation.tensorHsBoundedC0Semigroup_apply,
        TensorHeatEquation.tensorHeatSemigroupHsExt_coeff (I := I) (M := M) ht]
    · have hrepr : (((Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
          (g := g) (r := r) (s := s) a).repr
            (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := r) (s := s) a i)) : _ → ℝ) j = 0 := by
        rw [HilbertBasis.repr_self]
        simp [hji]
      rw [Spectral.Tensor.SobolevScale.Embedding.tensorHsHilbertBasis_repr_apply_apply] at hrepr
      have hw : Real.sqrt (Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) j a) ≠ 0 :=
        (Real.sqrt_pos.mpr (Spectral.Tensor.SobolevScale.tensorSobolevWeight_pos (I := I) (M := M) j a)).ne'
      have hcoeff : (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M)
          (g := g) (r := r) (s := s) a i).coeff j = 0 :=
        (mul_eq_zero.mp hrepr).resolve_left hw
      rw [Spectral.Tensor.SobolevScale.TensorHs.smul_coeff, TensorHeatEquation.tensorHsBoundedC0Semigroup_apply,
        TensorHeatEquation.tensorHeatSemigroupHsExt_coeff (I := I) (M := M) ht]
      simp only [hcoeff, mul_zero]
  have hmain := DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.heatMildSolution_coeff
    (TensorHeatEquation.tensorHsBoundedC0Semigroup (I := I) (M := M) g r s a)
    (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := r) (s := s) a)
    (fun i => TensorEigenIdx.lambda (I := I) (M := M) i)
    (TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M)) hS u₀ hF i ht
  have hmain' : Real.sqrt (Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i a) *
      (TensorHeat.Duhamel.tensorHeatMildSolutionHs (I := I) (M := M) g r s a u₀ F t).coeff i =
      Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
        (Real.sqrt (Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i a) * u₀.coeff i) +
        ∫ τ in (0 : ℝ)..t,
          Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * (t - τ)) *
            (Real.sqrt (Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i a) * (F τ).coeff i) := by
    simpa only [DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.heatMildSolution,
      TensorHeat.Duhamel.tensorHeatMildSolutionHs, Spectral.Tensor.SobolevScale.Embedding.tensorHsHilbertBasis_repr_apply_apply] using hmain
  rw [show (∫ τ in (0 : ℝ)..t,
        Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * (t - τ)) *
          (Real.sqrt (Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i a) * (F τ).coeff i)) =
      Real.sqrt (Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i a) *
        ∫ τ in (0 : ℝ)..t,
          Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * (t - τ)) *
            (F τ).coeff i by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro τ hτ
    ring] at hmain'
  have hwpos : 0 < Real.sqrt (Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i a) :=
    Real.sqrt_pos.mpr (Spectral.Tensor.SobolevScale.tensorSobolevWeight_pos (I := I) (M := M) i a)
  refine mul_left_cancel₀ hwpos.ne' ?_
  rw [mul_add, hmain']
  unfold perModeConvolution
  ring_nf

private theorem tensorHeatMildSolutionHs_coeff_of_continuousOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (a : ℝ)
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a}
    {T t : ℝ} (hF : ContinuousOn F (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (TensorHeat.Duhamel.tensorHeatMildSolutionHs (I := I) (M := M) g r s a u₀ F t).coeff i =
      Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * u₀.coeff i +
        perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
          (fun q => (F q).coeff i) t := by
  let hT : 0 ≤ T := ht.1.trans ht.2
  let Fext : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a :=
    Set.IccExtend hT (fun q : Icc (0 : ℝ) T => F q)
  have hFext : Continuous Fext := Continuous.Icc_extend' hF.domRestrict
  have hext : ∀ q ∈ Icc (0 : ℝ) T, Fext q = F q := fun q hq =>
    Set.IccExtend_of_mem hT _ hq
  have hmild : TensorHeat.Duhamel.tensorHeatMildSolutionHs (I := I) (M := M) g r s a u₀ F t =
      TensorHeat.Duhamel.tensorHeatMildSolutionHs (I := I) (M := M) g r s a u₀ Fext t := by
    rw [TensorHeat.Duhamel.tensorHeatMildSolutionHs_apply, TensorHeat.Duhamel.tensorHeatMildSolutionHs_apply]
    congr 1
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [Set.uIcc_of_le ht.1] at hq
    rw [hext q ⟨hq.1, hq.2.trans ht.2⟩]
  rw [hmild, tensorHeatMildSolutionHs_coeff g r s a u₀ hFext ht.1]
  congr 1
  unfold perModeConvolution
  refine intervalIntegral.integral_congr fun q hq => ?_
  rw [Set.uIcc_of_le ht.1] at hq
  dsimp only
  rw [hext q ⟨hq.1, hq.2.trans ht.2⟩]

end QuasiLinear.TensorMaximalRegularity.Duhamel

namespace QuasiLinear


variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T d : ℝ}

theorem maximalRegularityDuhamelMap_toFun_eq_tensorHeatMildSolutionHs
    (hT : 0 < T) (hdT : d ≤ T)
    (h_compact : IsCompactOperator (Spectral.Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g r s))
    (force : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    {F : ℝ → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a}
    (hF : ContinuousOn F (Icc 0 d))
    (hrep : ⇑force =ᵐ[volume.restrict (Icc (0 : ℝ) d)] F)
    {t : ℝ} (ht : t ∈ Icc 0 d) :
    (maximalRegularityDuhamelMap (I := I) (M := M) a hT 0 force).toFun t =
      TensorHeat.Duhamel.tensorHeatMildSolutionHs (I := I) (M := M) g r s a 0 F t := by
  have hd : 0 ≤ d := ht.1.trans ht.2
  rcases eq_or_lt_of_le hd with rfl | hd
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0, timeH1.toFun_zero, maximalRegularityDuhamelMap_initial,
      ContinuousLinearMap.map_zero, TensorHeat.Duhamel.tensorHeatMildSolutionHs_zero]
  apply Spectral.Tensor.SobolevScale.TensorHs.ext
  funext i
  have hcoord : ∀ j : TensorEigenIdx (I := I) (M := M) g r s,
      ContinuousOn (fun q => (F q).coeff j) (Icc (0 : ℝ) d) := fun j =>
    (coeffCLM (I := I) (M := M)
      (g := g) (r := r) (s := s) (σ := a) j).continuous.comp_continuousOn hF
  rw [carrier_toFun_coeff_eq_perModeConvolution_IccExtend_restrict hT hd hdT h_compact
    force hcoord hrep i ht,
    TensorMaximalRegularity.Duhamel.tensorHeatMildSolutionHs_coeff_of_continuousOn g r s a 0 hF ht i,
    Spectral.Tensor.SobolevScale.TensorHs.zero_coeff, mul_zero, zero_add]
  unfold perModeConvolution
  refine intervalIntegral.integral_congr fun q hq => ?_
  rw [Set.uIcc_of_le ht.1] at hq
  dsimp only
  rw [Set.IccExtend_of_mem hd.le _ ⟨hq.1, hq.2.trans ht.2⟩]

variable {ι : Type*} [Fintype ι]

theorem maximalRegularityDuhamelVectorMap_toFun_eq_tensorHeatMildSolutionHs
    (hT : 0 < T) (hdT : d ≤ T)
    (h_compact : IsCompactOperator (Spectral.Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g r s))
    (force : timeL2 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)) T)
    {F : ℝ → PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)}
    (hF : ContinuousOn F (Icc 0 d))
    (hrep : ⇑force =ᵐ[volume.restrict (Icc (0 : ℝ) d)] F)
    {t : ℝ} (ht : t ∈ Icc 0 d) :
    (maximalRegularityDuhamelVectorMap (I := I) (M := M) hT 0 force).toFun t =
      WithLp.toLp 2 (fun i : ι => TensorHeat.Duhamel.tensorHeatMildSolutionHs (I := I) (M := M)
        g r s a 0 (fun q => F q i) t) := by
  rw [maximalRegularityDuhamelVectorMap,
    timeH1.piLpEquiv_symm_toFun _ (show t ∈ Icc (0 : ℝ) T from ⟨ht.1, ht.2.trans hdT⟩)]
  apply PiLp.ext
  intro i
  change (maximalRegularityDuhamelMap (I := I) (M := M) a hT 0
    (Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) force i)).toFun t = _
  refine maximalRegularityDuhamelMap_toFun_eq_tensorHeatMildSolutionHs
    hT hdT h_compact _
    ((PiLp.proj (p := (2 : ℝ≥0∞)) (𝕜 := ℝ) _ i).continuous.comp_continuousOn hF) ?_ ht
  have hproj := Lp.piLpEquiv_apply (𝕜 := ℝ) (timeMeasure T) force i
  have hproj' := ae_restrict_of_ae_restrict_of_subset (μ := volume)
    (Icc_subset_Icc le_rfl hdT) hproj
  filter_upwards [hproj', hrep] with q hq hqF
  rw [hq, hqF]
  rfl

end QuasiLinear

end DifferentialGeometry.Analysis.Parabolic
