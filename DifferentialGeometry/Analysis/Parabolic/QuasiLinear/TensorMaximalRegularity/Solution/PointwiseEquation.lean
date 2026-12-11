module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleClassicalDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.ContinuousMultiplication
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic

public section

section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution

theorem ae_contDiff_two_of_timeH1_of_sobolev_lift
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : F →L[ℝ] E) (f₀ : E) (R : ℝ → E →L[ℝ] G) (S : ℝ → F →L[ℝ] G)
    (hRS : ∀ x, (R x).comp J = S x)
    {T : ℝ} (u : TimeSobolev.timeH1 E T) (v : ℝ → F)
    (hlink : ∀ᵐ t ∂TimeSobolev.timeMeasure T, J (v t) = f₀ + u.toFun t)
    (hreg : ∀ᵐ t ∂TimeSobolev.timeMeasure T, ContDiff ℝ 2 (fun x => S x (v t))) :
    ∀ᵐ t ∂TimeSobolev.timeMeasure T,
      ContDiff ℝ 2 (fun x => R x (f₀ + u.toFun t)) ∧
      ∀ x, HasDerivAt (fun s => R x (f₀ + u.toFun s)) (R x (u.deriv t)) t := by
  have hmem : ∀ᵐ t ∂TimeSobolev.timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    unfold TimeSobolev.timeMeasure
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hlink, hreg, u.ae_hasDerivWithinAt_toFun, hmem]
    with t ht hr hdt hmem
  have hxv (x : ℝ) : R x (f₀ + u.toFun t) = S x (v t) := by
    rw [← ht]
    simpa only [ContinuousLinearMap.comp_apply] using
      congrArg (fun L : F →L[ℝ] G => L (v t)) (hRS x)
  constructor
  · have heq : (fun x => R x (f₀ + u.toFun t)) = (fun x => S x (v t)) := by
      funext x
      exact hxv x
    rw [heq]
    exact hr
  · intro x
    have hbase : HasDerivAt (fun s => f₀ + u.toFun s) (u.deriv t) t :=
      (hdt.hasDerivAt (Icc_mem_nhds hmem.1 hmem.2)).const_add f₀
    exact (R x).hasFDerivAt.comp_hasDerivAt t hbase

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution

end

end

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open TimeSobolev
open DifferentialGeometry.Analysis.Spectral

variable {ι : Type*} [Fintype ι]

private theorem ae_spatial_time_derivative
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (u : timeH1 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (v : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (hlink : ∀ᵐ t ∂timeMeasure T,
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)) (v t) = f₀ + u.toFun t) :
    let C := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0) (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ)))
    let f := fun t (x : ℝ) => scalarH1PiToContinuous g (C (f₀ + u.toFun t))
      (x : AddCircle (1 : ℝ))
    ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 2 (f t) ∧ ∀ x : ℝ,
      HasDerivAt (fun s => f s x)
        (scalarH1PiToContinuous g (C (u.deriv t)) (x : AddCircle (1 : ℝ))) t ∧
      deriv (deriv (f t)) x = scalarH1PiToContinuous g
        (C (AddCircle.parameterSecondDerivativeHsPi g 1 (v t)))
        (x : AddCircle (1 : ℝ)) := by
  intro C f
  let J : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2))
  let R : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)) →L[ℝ] (ι → ℝ) :=
    fun x => (ContinuousMap.evalCLM ℝ (x : AddCircle (1 : ℝ))).comp
      ((scalarH1PiToContinuous g).comp C)
  let S : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) →L[ℝ] (ι → ℝ) :=
    fun x => (R x).comp J
  have hreg : ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 2 (fun x => S x (v t)) := by
    filter_upwards with t
    let V := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)) (v t)
    have hVres : C (J (v t)) = ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) + 1)) V := by
      apply PiLp.ext
      intro i
      apply Tensor.SobolevScale.TensorHs.ext
      rfl
    have h := AddCircle.contDiff_two_scalarH1PiToContinuous g V
    have hfun : (fun x => S x (v t)) = (fun x : ℝ => scalarH1PiToContinuous g
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) + 1)) V)
        (x : AddCircle (1 : ℝ))) := by
      funext x
      simp only [S, R, ContinuousLinearMap.comp_apply, hVres]
      rfl
    rw [hfun]
    exact h
  have hgen := TensorMaximalRegularity.Solution.ae_contDiff_two_of_timeH1_of_sobolev_lift
    (G := ι → ℝ) J f₀ R S (fun _ => rfl) u v hlink hreg
  filter_upwards [hgen, hlink] with t hgen ht
  have hlo : ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)) (v t) = C (f₀ + u.toFun t) := by
    rw [← ht]
    apply PiLp.ext
    intro i
    exact Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply (by norm_num) (by norm_num) (v t i)
  refine ⟨hgen.1, fun x => ⟨hgen.2 x, ?_⟩⟩
  have h := AddCircle.deriv_deriv_scalarH1PiToContinuous g (v t) x
  rw [hlo] at h
  exact h

private theorem scalarH1PiToContinuous_mul_add
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (a : Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (w b : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (x : AddCircle (1 : ℝ)) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let C := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    scalarH1PiToContinuous g
        (C (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          scalarHsMul g 1 (by norm_num) a) w + b)) x =
      scalarH1ToContinuous g (J a) x • scalarH1PiToContinuous g (C w) x +
        scalarH1PiToContinuous g (C b) x := by
  intro J C
  funext i
  change scalarH1ToContinuous g (J (_ + b i)) x = _
  rw [map_add, map_add]
  change scalarH1ToContinuous g (J (scalarHsMul g 1 (by norm_num) a (w i))) x +
    scalarH1ToContinuous g (J (b i)) x = _
  rw [scalarH1ToContinuous_scalarHsMul]
  rfl

theorem ae_hasDerivAt_of_circle_sobolev_equation
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (u : timeH1 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (v : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (a : ℝ → Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (b : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (hlink : ∀ᵐ t ∂timeMeasure T,
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)) (v t) = f₀ + u.toFun t)
    (hpde : ∀ᵐ t ∂timeMeasure T, u.deriv t =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => scalarHsMul g 1 (by norm_num) (a t))
        (AddCircle.parameterSecondDerivativeHsPi g 1 (v t)) + b t) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let C := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    let f := fun t (x : ℝ) => scalarH1PiToContinuous g (C (f₀ + u.toFun t))
      (x : AddCircle (1 : ℝ))
    ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 2 (f t) ∧ ∀ x : ℝ,
      HasDerivAt (fun s => f s x)
        (scalarH1ToContinuous g (J (a t)) (x : AddCircle (1 : ℝ)) •
          deriv (deriv (f t)) x + scalarH1PiToContinuous g (C (b t))
            (x : AddCircle (1 : ℝ))) t := by
  intro J C f
  have hrep := ae_spatial_time_derivative g u v f₀ hlink
  filter_upwards [hrep, hpde] with t ht hpde
  refine ⟨ht.1, fun x => ?_⟩
  have hder := (ht.2 x).1
  have hsecond := (ht.2 x).2
  have heq : scalarH1PiToContinuous g (C (u.deriv t)) (x : AddCircle (1 : ℝ)) =
      scalarH1ToContinuous g (J (a t)) (x : AddCircle (1 : ℝ)) •
        deriv (deriv (f t)) x + scalarH1PiToContinuous g (C (b t))
          (x : AddCircle (1 : ℝ)) := by
    rw [hpde, hsecond]
    exact scalarH1PiToContinuous_mul_add g (a t)
      (AddCircle.parameterSecondDerivativeHsPi g 1 (v t)) (b t) (x : AddCircle (1 : ℝ))
  exact heq ▸ hder

theorem ae_hasDerivAt_of_circle_sobolev_evolution
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {T : ℝ}
    (u : timeH1 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (field : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2))) T)
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (force : timeL2 (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))) T)
    (L : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (a : ℝ → Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (b : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (hlink : u.toFunL2 =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2))).compLpL
            2 (timeMeasure T) field)
    (hderiv : u.deriv = L.compLpL 2 (timeMeasure T) field + force)
    (hpde : ∀ᵐ t ∂timeMeasure T, L (field t) + force t =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => scalarHsMul g 1 (by norm_num) (a t))
        (AddCircle.parameterSecondDerivativeHsPi g 1 (f₀ + field t)) + b t) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let C := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    let K := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2))
    let f := fun t (x : ℝ) => scalarH1PiToContinuous g (C (K f₀ + u.toFun t))
      (x : AddCircle (1 : ℝ))
    ∀ᵐ t ∂timeMeasure T, ContDiff ℝ 2 (f t) ∧ ∀ x : ℝ,
      HasDerivAt (fun s => f s x)
        (scalarH1ToContinuous g (J (a t)) (x : AddCircle (1 : ℝ)) •
          deriv (deriv (f t)) x + scalarH1PiToContinuous g (C (b t))
            (x : AddCircle (1 : ℝ))) t := by
  intro J C K f
  apply ae_hasDerivAt_of_circle_sobolev_equation g u
    (fun t => f₀ + field t) (K f₀) a b
  · have hcoe := K.coeFn_compLpL (p := 2) (μ := timeMeasure T) field
    have hu := coeFn_ofContinuousOn u.continuousOn_toFun
    filter_upwards [hcoe, hu] with t ht hut
    change u.toFunL2 t = u.toFun t at hut
    rw [hlink] at hut
    change K (f₀ + field t) = K f₀ + u.toFun t
    rw [map_add, ← ht, hut]
  · have hcoe := L.coeFn_compLpL (p := 2) (μ := timeMeasure T) field
    have hadd := Lp.coeFn_add (L.compLpL 2 (timeMeasure T) field) force
    filter_upwards [hcoe, hadd, hpde] with t ht hsum hpdet
    rw [hderiv, hsum, Pi.add_apply, ht]
    exact hpdet

theorem hasDerivWithinAt_of_circle_sobolev_equation
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {s : Set ℝ}
    (u : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (v : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (((1 : ℕ) : ℝ) + 2)))
    (f₀ : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (a : ℝ → Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ))
    (b : ℝ → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((1 : ℕ) : ℝ)))
    (hlink : ∀ t ∈ s,
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)) (v t) = f₀ + u t)
    (hpde : ∀ t ∈ s, HasDerivWithinAt u
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => scalarHsMul g 1 (by norm_num) (a t))
        (AddCircle.parameterSecondDerivativeHsPi g 1 (v t)) + b t) s t) :
    let J := Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))
    let C := ContinuousLinearMap.piLpMap 2 (fun _ : ι => J)
    let f := fun t (x : ℝ) => scalarH1PiToContinuous g (C (f₀ + u t))
      (x : AddCircle (1 : ℝ))
    ∀ t ∈ s, ContDiff ℝ 2 (f t) ∧ ∀ x : ℝ,
      HasDerivWithinAt (fun τ => f τ x)
        (scalarH1ToContinuous g (J (a t)) (x : AddCircle (1 : ℝ)) •
          deriv (deriv (f t)) x + scalarH1PiToContinuous g (C (b t))
            (x : AddCircle (1 : ℝ))) s t := by
  intro J C f t ht
  have hlo : ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)) (v t) = C (f₀ + u t) := by
    have hcomp : ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)) (v t) =
        C (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by norm_num : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)) (v t)) := by
      apply PiLp.ext
      intro i
      exact Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply (by norm_num) (by norm_num) (v t i)
    exact hcomp.trans (congrArg C (hlink t ht))
  let V := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
    (g := g) (r := 0) (s := 0)
      (by norm_num : ((2 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2)) (v t)
  have hV : ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
      (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) + 1)) V = C (f₀ + u t) := by
    have hcomp : ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) + 1)) V =
        ContinuousLinearMap.piLpMap 2 (fun _ : ι => Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
          (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2)) (v t) := by
      apply PiLp.ext
      intro i
      exact (Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply (by norm_num) (by norm_num) (v t i)).symm
    exact hcomp.trans hlo
  refine ⟨?_, fun x => ?_⟩
  · have h := AddCircle.contDiff_two_scalarH1PiToContinuous g V
    exact Eq.mp (congrArg (fun w => ContDiff ℝ 2 (fun x : ℝ =>
      scalarH1PiToContinuous g w (x : AddCircle (1 : ℝ)))) hV) h
  · let L := (ContinuousMap.evalCLM ℝ (x : AddCircle (1 : ℝ))).comp
      ((scalarH1PiToContinuous (ι := ι) g).comp C)
    have hder : HasDerivWithinAt (fun τ => f τ x)
        (L (ContinuousLinearMap.piLpMap 2
          (fun _ : ι => scalarHsMul g 1 (by norm_num) (a t))
            (AddCircle.parameterSecondDerivativeHsPi g 1 (v t)) + b t)) s t :=
      L.hasFDerivAt.comp_hasDerivWithinAt t ((hpde t ht).const_add f₀)
    have hsecond : deriv (deriv (f t)) x = scalarH1PiToContinuous g
        (C (AddCircle.parameterSecondDerivativeHsPi g 1 (v t)))
          (x : AddCircle (1 : ℝ)) :=
      (congrArg (fun w => deriv (deriv (fun y : ℝ =>
        scalarH1PiToContinuous g w (y : AddCircle (1 : ℝ)))) x) hlo).symm.trans
          (AddCircle.deriv_deriv_scalarH1PiToContinuous g (v t) x)
    have heq : L
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => scalarHsMul g 1 (by norm_num) (a t))
          (AddCircle.parameterSecondDerivativeHsPi g 1 (v t)) + b t) =
        scalarH1ToContinuous g (J (a t)) (x : AddCircle (1 : ℝ)) •
          deriv (deriv (f t)) x + scalarH1PiToContinuous g (C (b t))
            (x : AddCircle (1 : ℝ)) := by
      exact (scalarH1PiToContinuous_mul_add g (a t)
        (AddCircle.parameterSecondDerivativeHsPi g 1 (v t)) (b t)
        (x : AddCircle (1 : ℝ))).trans
          (congrArg (fun z => scalarH1ToContinuous g (J (a t))
            (x : AddCircle (1 : ℝ)) • z + scalarH1PiToContinuous g (C (b t))
              (x : AddCircle (1 : ℝ))) hsecond.symm)
    exact Eq.mp (congrArg (fun d => HasDerivWithinAt (fun τ => f τ x) d s t) heq) hder

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
