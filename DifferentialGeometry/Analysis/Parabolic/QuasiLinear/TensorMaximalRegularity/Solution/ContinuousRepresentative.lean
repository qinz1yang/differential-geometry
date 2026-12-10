module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.CrossScaleParabolicTraceContinuity
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.FiniteProduct
public import Mathlib.Topology.MetricSpace.Holder
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Compactness.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.Interpolation

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open TensorHeatEquation DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum TimeSobolev

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

theorem exists_continuousOn_intermediate_representative
    (hT : 0 < T)
    (u : timeH1 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)) T)
    (v : timeL2 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) T)
    (hlink : ∀ᵐ t ∂timeMeasure T,
      ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 2 by linarith)) (v t) = u.toFun t) :
    ∃ w : ℝ → PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)),
      ContinuousOn w (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 1 by linarith)) (w t) = u.toFun t) ∧
      w =ᵐ[timeMeasure T] fun t => ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a + 1 ≤ a + 2 by linarith)) (v t) := by
  let U : ι → CrossScaleField (I := I) (M := M) g r s a T := fun i =>
    { highRegularity := Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) v i
      lowRegularity := timeH1.piLpEquiv u i
      link := by
        filter_upwards [hlink, Lp.piLpEquiv_apply (𝕜 := ℝ) (timeMeasure T) v i,
          ae_restrict_mem (μ := volume) measurableSet_Icc] with t htu htv ht
        rw [htv, timeH1.piLpEquiv_toFun u i ht]
        exact congrArg (fun p => p i) htu }
  let w : ℝ → PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)) :=
    fun t => WithLp.toLp 2 (fun i => (U i).repr t)
  refine ⟨w, ?_, ?_, ?_⟩
  · exact (PiLp.continuous_toLp 2 _).comp_continuousOn
      (continuousOn_pi.mpr fun i => (U i).continuousOn_repr)
  · intro t ht
    apply PiLp.ext
    intro i
    change Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
      (show a ≤ a + 1 by linarith) ((U i).repr t) = u.toFun t i
    apply Spectral.Tensor.SobolevScale.TensorHs.ext
    funext j
    rw [Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, (U i).repr_coeff hT ht]
    change ((timeH1.piLpEquiv u i).toFun t).coeff j = (u.toFun t i).coeff j
    rw [timeH1.piLpEquiv_toFun u i ht]
  · have hcoeff : ∀ᵐ t ∂timeMeasure T, ∀ i : ι, ∀ j,
        (U i).coeffFun j t = ((U i).highRegularity t).coeff j :=
      ae_all_iff.mpr fun i => (U i).ae_coeffFun_eq_highRegularity_coeff
    have hproj : ∀ᵐ t ∂timeMeasure T, ∀ i : ι,
        (Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) v i) t = v t i :=
      ae_all_iff.mpr fun i => Lp.piLpEquiv_apply (𝕜 := ℝ) (timeMeasure T) v i
    filter_upwards [hcoeff, hproj, ae_restrict_mem (μ := volume) measurableSet_Icc]
      with t htc htp ht
    apply PiLp.ext
    intro i
    apply Spectral.Tensor.SobolevScale.TensorHs.ext
    funext j
    change ((U i).repr t).coeff j =
      (Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith) (v t i)).coeff j
    rw [(U i).repr_coeff hT ht, Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, htc i j]
    change ((Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) v i) t).coeff j = (v t i).coeff j
    rw [htp i]

theorem maximalRegularityDuhamelVectorMap_exists_continuousOn_representative
    (hT : 0 < T)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)))
    (F : timeL2 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)) T) :
    ∃ w : ℝ → PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)),
      ContinuousOn w (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 1 by linarith)) (w t) =
            (maximalRegularityDuhamelVectorMap hT u₀ F).toFun t) ∧
      w =ᵐ[timeMeasure T] fun t => ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a + 1 ≤ a + 2 by linarith))
          (maximalRegularityDuhamelVectorField hT u₀ F t) := by
  apply exists_continuousOn_intermediate_representative hT
    (maximalRegularityDuhamelVectorMap hT u₀ F)
    (maximalRegularityDuhamelVectorField hT u₀ F)
  let L := ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
    Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith))
  have hpin := maximalRegularityDuhamelVectorField_toFunL2 hT h_compact u₀ F
  have ha := L.coeFn_compLpL (p := 2) (μ := timeMeasure T)
    (maximalRegularityDuhamelVectorField hT u₀ F)
  have hb := coeFn_ofContinuousOn (maximalRegularityDuhamelVectorMap hT u₀ F).continuousOn_toFun
  filter_upwards [ha, hb] with t hta htb
  change (L.compLpL 2 (timeMeasure T) (maximalRegularityDuhamelVectorField hT u₀ F)) t = _ at hta
  change (maximalRegularityDuhamelVectorMap hT u₀ F).toFunL2 t = _ at htb
  rw [show L.compLpL 2 (timeMeasure T) (maximalRegularityDuhamelVectorField hT u₀ F) =
    (maximalRegularityDuhamelVectorMap hT u₀ F).toFunL2 from hpin] at hta
  exact hta.symm.trans htb

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end

section

noncomputable section

open Set MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open TensorHeatEquation DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum TimeSobolev

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a b T : ℝ}

theorem holderOnWith_inclusion_of_timeH1 (hab : a ≤ b)
    (u : timeH1 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)) T)
    (w : ℝ → PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s b))
    {K : Set ℝ} (hK : K ⊆ Icc 0 T)
    (hlow : ∀ t ∈ K, ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        hab) (w t) = u.toFun t)
    {R : ℝ≥0} (hhigh : ∀ t ∈ K, ‖w t‖ ≤ R)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    HolderOnWith (‖u.deriv‖₊ ^ (1 - θ) * (2 * R) ^ θ)
      (⟨(1 - θ) / 2, by linarith⟩ : ℝ≥0)
      (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show (1 - θ) * a + θ * b ≤ b by nlinarith)) (w t)) K := by
  intro t ht z hz
  rw [edist_nndist, edist_nndist]
  change (nndist _ _ : ℝ≥0∞) ≤
    ((‖u.deriv‖₊ ^ (1 - θ) * (2 * R) ^ θ : ℝ≥0) : ℝ≥0∞) *
      (nndist t z : ℝ≥0∞) ^ ((1 - θ) / 2)
  rw [← ENNReal.coe_rpow_of_nonneg _
      (show 0 ≤ (1 - θ) / 2 from div_nonneg (sub_nonneg.mpr hθ1) (by norm_num : (0 : ℝ) ≤ 2)),
    ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  rw [← NNReal.coe_le_coe]
  simp only [coe_nndist, NNReal.coe_mul, NNReal.coe_rpow,
    NNReal.coe_ofNat, coe_nnNorm, dist_eq_norm, Real.norm_eq_abs]
  have hinterp :=
    Spectral.Tensor.SobolevScale.TensorHs.norm_piLpMap_inclusion_interpolation hab hθ hθ1 (w t - w z)
  simp only [ContinuousLinearMap.map_sub, hlow t ht, hlow z hz] at hinterp
  have hlo := u.toFun_sub_le (hK hz) (hK ht)
  have hhi : ‖w t - w z‖ ≤ 2 * (R : ℝ) :=
    (norm_sub_le _ _).trans (by linarith [hhigh t ht, hhigh z hz])
  calc
    _ ≤ ‖u.toFun t - u.toFun z‖ ^ (1 - θ) * ‖w t - w z‖ ^ θ := hinterp
    _ ≤ (Real.sqrt |t - z| * ‖u.deriv‖) ^ (1 - θ) * (2 * (R : ℝ)) ^ θ :=
      mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hlo (by linarith))
        (Real.rpow_le_rpow (norm_nonneg _) hhi hθ)
        (Real.rpow_nonneg (norm_nonneg _) θ)
        (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (1 - θ))
    _ = _ := by
      rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (abs_nonneg _)]
      rw [show (1 / 2 : ℝ) * (1 - θ) = (1 - θ) / 2 by ring]
      ring

theorem exists_holderOnWith_intermediate_representative (hT : 0 < T)
    (u : timeH1 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)) T)
    (v : timeL2 (PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))) T)
    (hlink : ∀ᵐ t ∂timeMeasure T, ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith)) (v t) = u.toFun t) :
    ∃ w : ℝ → PiLp 2 (fun _ : ι => Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1)),
      ContinuousOn w (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a ≤ a + 1 by linarith)) (w t) = u.toFun t) ∧
      w =ᵐ[timeMeasure T] (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          (show a + 1 ≤ a + 2 by linarith)) (v t)) ∧
      ∃ R : ℝ≥0, ∀ θ : ℝ, 0 ≤ θ → ∀ hθ1 : θ ≤ 1,
        HolderOnWith (‖u.deriv‖₊ ^ (1 - θ) * (2 * R) ^ θ)
          (⟨(1 - θ) / 2, by linarith⟩ : ℝ≥0)
          (fun t => ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
            Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
              (show (1 - θ) * a + θ * (a + 1) ≤ a + 1 by nlinarith)) (w t))
          (Icc 0 T) := by
  obtain ⟨w, hw, hlo, hhi⟩ := exists_continuousOn_intermediate_representative hT u v hlink
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hR : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ Real.toNNReal C := by
    intro t ht
    exact (hC t ht).trans (Real.le_coe_toNNReal C)
  refine ⟨w, hw, hlo, hhi, Real.toNNReal C, ?_⟩
  intro θ hθ hθ1
  exact holderOnWith_inclusion_of_timeH1 (show a ≤ a + 1 by linarith)
    u w (fun _ h => h) hlo hR hθ hθ1

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end

end
