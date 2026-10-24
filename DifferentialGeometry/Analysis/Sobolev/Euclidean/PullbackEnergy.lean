import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Metrizable.Urysohn
import DifferentialGeometry.Analysis.Integration.Integral.ComplexDerivative
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanPlane
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Integrability
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WitnessCongruence
import DifferentialGeometry.Geometry.Metric.Pullback.Continuity
import DifferentialGeometry.Geometry.Metric.Pullback.Retraction
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.Composition
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.MinimizingSequence

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem integral_dirichletEnergy_comp_eq_weak_pullback
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {r : F → M} {U K : Set F}
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r U)
    (hK : IsCompact K) (hKU : K ⊆ U) {R : ℝ} {v : V → F}
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 R))
    (hvcont : ContinuousOn v (Metric.ball 0 R))
    (hvdiff : ∀ᵐ x ∂volume.restrict (Metric.ball 0 R), DifferentiableAt ℝ v x)
    (hgrad : ∀ᵐ x ∂volume.restrict (Metric.ball 0 R), ∀ j,
      WithLp.toLp 2 (fun i => (hv i).weakGrad x j) =
        fderiv ℝ v x (EuclideanSpace.single j 1))
    (hvK : MapsTo v (Metric.ball 0 R) K) :
    IntegrableOn (diskMapEnergyDensity g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))))
        (Metric.ball (0 : ℂ) R) ∧
      (∫ z in Metric.ball (0 : ℂ) R,
        diskMapEnergyDensity g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) z) =
        (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) R, pullbackMetricCoefficients g r (v x)
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) / 2 := by
  let e := Complex.orthonormalBasisOneI.repr
  let A : F → (F →L[ℝ] F →L[ℝ] ℝ) := pullbackMetricCoefficients g r
  let G (j : Fin 2) (x : V) : F := WithLp.toLp 2 fun i => (hv i).weakGrad x j
  have hpre : e ⁻¹' Metric.ball (0 : V) R = Metric.ball (0 : ℂ) R := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, e.norm_map]
  have hmp : MeasurePreserving e (volume.restrict (Metric.ball (0 : ℂ) R))
      (volume.restrict (Metric.ball (0 : V) R)) := by
    have hh := e.measurePreserving.restrict_preimage (s := Metric.ball (0 : V) R)
      Metric.isOpen_ball.measurableSet
    rwa [hpre] at hh
  have hcols : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) R), ∀ j,
      G j x = fderiv ℝ v x (EuclideanSpace.single j 1) := by
    filter_upwards [hgrad] with x hx
    intro j
    exact hx j
  have hA : ContinuousOn A K :=
    (continuousOn_pullback_metric_coefficients_of_contMDiffOn_one g hU hr).mono hKU
  have hAv : ContinuousOn (fun x => A (v x)) (Metric.ball (0 : V) R) :=
    hA.comp hvcont hvK
  have hnorm : ContinuousOn (fun y => ‖A y‖) K :=
    (@continuous_norm (F →L[ℝ] F →L[ℝ] ℝ) inferInstance).comp_continuousOn hA
  obtain ⟨C, hC⟩ := hK.bddAbove_image hnorm
  have hbound : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) R), ‖A (v x)‖ ≤ C :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
      fun x hx => hC (mem_image_of_mem _ (hvK hx))
  have hG (j : Fin 2) : MemLp (G j) 2 (volume.restrict (Metric.ball (0 : V) R)) :=
    MemLp.of_eval_piLp fun i => (hv i).weakGrad_component_memLp j
  let B := F →L[ℝ] F →L[ℝ] ℝ
  have hPM : TopologicalSpace.PseudoMetrizableSpace B := by
    infer_instance
  have hAm : AEStronglyMeasurable (fun x => A (v x))
      (volume.restrict (Metric.ball (0 : V) R)) :=
    @ContinuousOn.aestronglyMeasurable V B _ _ inferInstance inferInstance inferInstance hPM
      (f := fun x : V => A (v x)) (s := Metric.ball (0 : V) R) (μ := volume)
      hAv Metric.isOpen_ball.measurableSet
  have hI (j : Fin 2) :
      IntegrableOn (fun x => A (v x) (G j x) (G j x)) (Metric.ball (0 : V) R) :=
    integrable_bilinear_of_apply_aestronglyMeasurable (fun x => A (v x))
      (fun a b => (hAm.apply_continuousLinearMap a).apply_continuousLinearMap b)
      hbound (hG j) (hG j)
  let Q (x : V) := (∑ j : Fin 2, A (v x) (G j x) (G j x)) / 2
  have hQI : Integrable Q (volume.restrict (Metric.ball (0 : V) R)) :=
    (integrable_finsetSum _ fun j _ => hI j).div_const 2
  have hQcomp : Integrable (fun z => Q (e z)) (volume.restrict (Metric.ball (0 : ℂ) R)) :=
    hmp.integrable_comp_of_integrable hQI
  have heq : diskMapEnergyDensity g (fun z => r (v (e z))) =ᵐ[
      volume.restrict (Metric.ball (0 : ℂ) R)] (fun z => Q (e z)) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hcols,
      hmp.quasiMeasurePreserving.ae hvdiff,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hdz hzB
    have hx : e z ∈ Metric.ball (0 : V) R := by
      simpa only [Metric.mem_ball, dist_zero_right, e.norm_map] using hzB
    have hdv : DifferentiableAt ℝ v (e z) := hdz
    have hdr : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) r (v (e z)) :=
      (hr.contMDiffAt (hU.mem_nhds (hKU (hvK hx)))).mdifferentiableAt (by simp)
    have hd (j : Fin 2) : diskMapPartial (fun z => r (v (e z))) z (Complex.orthonormalBasisOneI j) =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) r (v (e z)) (G j (e z)) := by
      have he : DifferentiableAt ℝ (v ∘ e) z := hdv.comp z e.differentiableAt
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (r ∘ (v ∘ e)) z (Complex.orthonormalBasisOneI j) = _
      have hchain := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, F)) (I'' := 𝓘(ℝ, E))
        z hdr he.mdifferentiableAt
      have hvd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (v ∘ e) z (Complex.orthonormalBasisOneI j) =
          G j (e z) := by
        rw [mfderiv_eq_fderiv, fderiv_comp z hdv e.differentiableAt]
        change fderiv ℝ v (e z) (fderiv ℝ e z (Complex.orthonormalBasisOneI j)) = _
        change fderiv ℝ v (e z)
          (fderiv ℝ e.toContinuousLinearEquiv z (Complex.orthonormalBasisOneI j)) = _
        rw [e.toContinuousLinearEquiv.fderiv]
        change fderiv ℝ v (e z) (e (Complex.orthonormalBasisOneI j)) = _
        rw [Complex.orthonormalBasisOneI.repr_self, hz j]
      exact (congrArg (fun L : ℂ →L[ℝ] E => L (Complex.orthonormalBasisOneI j)) hchain).trans
        (congrArg (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) r (v (e z))) hvd)
    have h0 := hd 0
    have h1 := hd 1
    simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [diskMapEnergyDensity, h0, h1, Q, Fin.sum_univ_two, A,
      pullbackMetricCoefficients_apply]
  refine ⟨hQcomp.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, hmp.integral_comp e.toMeasurableEquiv.measurableEmbedding Q]
  rw [show Q = fun x => (∑ j : Fin 2, A (v x) (G j x) (G j x)) / 2 from rfl,
    integral_div, integral_finsetSum _ (fun j _ => hI j)]


theorem integral_dirichletEnergy_comp_eq_weak_pullback_of_contDiffOn
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {r : F → M} {U K : Set F}
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r U)
    (hK : IsCompact K) (hKU : K ⊆ U) {R : ℝ} {v : V → F}
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (Metric.ball 0 R))
    (hvc : ContDiffOn ℝ 1 v (Metric.ball 0 R)) (hvK : MapsTo v (Metric.ball 0 R) K) :
    IntegrableOn (diskMapEnergyDensity g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))))
        (Metric.ball (0 : ℂ) R) ∧
      (∫ z in Metric.ball (0 : ℂ) R,
        diskMapEnergyDensity g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) z) =
        (∑ j : Fin 2, ∫ x in Metric.ball (0 : V) R, pullbackMetricCoefficients g r (v x)
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hv i).weakGrad x j))) / 2 := by
  have hgrad (i : ι) : (hv i).weakGrad =ᵐ[
      volume.restrict (Metric.ball (0 : V) R)]
      DeGiorgi.smoothGradField (fun x => v x i) :=
    (hv i).weakGrad_ae_eq_smoothGradField (by norm_num) Metric.isOpen_ball
      ((contDiff_piLp_apply (p := 2) (i := i)).comp_contDiffOn hvc)
  have hcols : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) R), ∀ j,
      WithLp.toLp 2 (fun i => (hv i).weakGrad x j) =
        fderiv ℝ v x (EuclideanSpace.single j 1) := by
    filter_upwards [ae_all_iff.mpr hgrad, ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with x hx hxB
    intro j
    ext i
    have hd : DifferentiableAt ℝ v x :=
      (hvc.contDiffAt (Metric.isOpen_ball.mem_nhds hxB)).differentiableAt one_ne_zero
    let L : F →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
    change (hv i).weakGrad x j = (fderiv ℝ v x (EuclideanSpace.single j 1)) i
    rw [hx i]
    change fderiv ℝ (L ∘ v) x (EuclideanSpace.single j 1) = _
    rw [fderiv_comp x L.differentiableAt hd, L.fderiv]
    rfl
  exact integral_dirichletEnergy_comp_eq_weak_pullback g hU hr hK hKU hv
    hvc.continuousOn
    (by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact (hvc.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero)
    hcols hvK

end DifferentialGeometry.Analysis

end
