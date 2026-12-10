module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Analysis.Integration.Measure.LipschitzDistortion
public import DifferentialGeometry.Analysis.Complex.BoundaryLens.Geometry
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.DirichletEnergy.LoopCone
public import DifferentialGeometry.Analysis.Sobolev.Interval.ArcEnergy

public section

noncomputable section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ] in
theorem LipschitzWith.integrableOn_norm_fderiv_sq
    {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) {s : Set E} (hs : μ s ≠ ∞) :
    IntegrableOn (fun x => ‖fderiv ℝ f x‖ ^ 2) s μ := by
  apply (integrableOn_const (C := (K : ℝ) ^ 2) hs).mono'
    ((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) K.coe_nonneg).mpr
      (norm_fderiv_le_of_lipschitz ℝ hf)

theorem Homeomorph.integral_norm_fderiv_comp_sq_le
    (e : E ≃ₜ E) {L K : ℝ≥0} (he : LipschitzWith L e) (hei : LipschitzWith K e.symm)
    {f : E → F} {D : ℝ≥0} (hf : LipschitzWith D f)
    {s : Set E} (hs : MeasurableSet s) (hsμ : μ s ≠ ∞) :
    (∫ x in e ⁻¹' s, ‖fderiv ℝ (f ∘ e) x‖ ^ 2 ∂μ) ≤
      (L : ℝ) ^ 2 * (K : ℝ) ^ Module.finrank ℝ E *
        ∫ x in s, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  have ha : AntilipschitzWith K e := by
    intro x y
    simpa only [e.symm_apply_apply] using hei (e x) (e y)
  have hq : MeasureTheory.QuasiMeasurePreserving e μ μ :=
    ⟨e.continuous.measurable.aemeasurable,
      Measure.absolutelyContinuous_of_le_smul (ha.map_addHaar_le μ e.continuous.measurable)⟩
  have hpre : μ (e ⁻¹' s) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) (ha.addHaar_preimage_le μ s)
  have hif := hf.integrableOn_norm_fderiv_sq hsμ
  have hic := (hf.comp he).integrableOn_norm_fderiv_sq hpre
  have hip : IntegrableOn (fun x => ‖fderiv ℝ f (e x)‖ ^ 2) (e ⁻¹' s) μ := by
    have hm : AEStronglyMeasurable (fun x => ‖fderiv ℝ f (e x)‖ ^ 2)
        (μ.restrict (e ⁻¹' s)) := by
      have hm' := (((measurable_fderiv ℝ f).comp e.continuous.measurable).norm.pow_const 2)
      exact hm'.aestronglyMeasurable
    apply (integrableOn_const (C := (D : ℝ) ^ 2) hpre).mono'
      hm
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) D.coe_nonneg).mpr
        (norm_fderiv_le_of_lipschitz ℝ hf)
  have hpoint : ∀ᵐ x ∂μ,
      ‖fderiv ℝ (f ∘ e) x‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖fderiv ℝ f (e x)‖ ^ 2 := by
    filter_upwards [he.ae_differentiableAt, hq.ae hf.ae_differentiableAt] with x hx hfx
    rw [fderiv_comp x hfx hx]
    have hnorm : ‖(fderiv ℝ f (e x)).comp (fderiv ℝ e x)‖ ≤
        ‖fderiv ℝ f (e x)‖ * L :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ he) (norm_nonneg _))
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) L.coe_nonneg)).mpr hnorm
    simpa only [mul_pow, mul_comm] using hsq
  have hfirst := integral_mono_ae hic (hip.const_mul ((L : ℝ) ^ 2))
    (ae_restrict_of_ae hpoint)
  rw [integral_const_mul] at hfirst
  have hsecond := e.setIntegral_comp_le_of_lipschitz_symm μ hei hs hif
    (Filter.Eventually.of_forall fun x => sq_nonneg (‖fderiv ℝ f x‖))
  exact hfirst.trans ((mul_le_mul_of_nonneg_left hsecond (sq_nonneg (L : ℝ))).trans_eq
    (mul_assoc _ _ _).symm)

section Complex

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem ContinuousLinearMap.norm_sq_le_norm_one_sq_add_norm_I_sq (A : ℂ →L[ℝ] G) :
    ‖A‖ ^ 2 ≤ ‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2 := by
  let S := ‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2
  have hS : 0 ≤ S := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnorm : ‖A‖ ≤ Real.sqrt S := by
    apply A.opNorm_le_bound (Real.sqrt_nonneg S)
    intro z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
    have hAz : ‖A z‖ ≤ |z.re| * ‖A 1‖ + |z.im| * ‖A Complex.I‖ := by
      have heq := congrArg A hz
      rw [map_add, map_smul, map_smul] at heq
      rw [heq]
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_add_le (z.re • A 1) (z.im • A Complex.I)
    have hzsq : |z.re| ^ 2 + |z.im| ^ 2 = ‖z‖ ^ 2 := by
      rw [sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hprod : (|z.re| * ‖A 1‖ + |z.im| * ‖A Complex.I‖) ^ 2 ≤
        (Real.sqrt S * ‖z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS, ← hzsq]
      dsimp only [S]
      nlinarith [sq_nonneg (|z.re| * ‖A Complex.I‖ - |z.im| * ‖A 1‖)]
    exact hAz.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp hprod)
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg S)).mpr hnorm |>.trans_eq
    (Real.sq_sqrt hS)

private theorem plane_energy_le_norm_sq (A : ℂ →L[ℝ] G) :
    (‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2) / 2 ≤ ‖A‖ ^ 2 := by
  have h1 : ‖A 1‖ ≤ ‖A‖ := by simpa using A.le_opNorm (1 : ℂ)
  have hI : ‖A Complex.I‖ ≤ ‖A‖ := by simpa using A.le_opNorm Complex.I
  have hs1 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
  have hsI := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hI
  linarith

variable [FiniteDimensional ℝ G]

private theorem integrable_plane_energy {f : ℂ → G} {D : ℝ≥0} (hf : LipschitzWith D f)
    {s : Set ℂ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun x => (‖fderiv ℝ f x 1‖ ^ 2 +
      ‖fderiv ℝ f x Complex.I‖ ^ 2) / 2) s := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  apply (hf.integrableOn_norm_fderiv_sq hs).mono'
  · have h1 : Measurable (fun x => fderiv ℝ f x 1) :=
      (ContinuousLinearMap.apply ℝ G (1 : ℂ)).continuous.measurable.comp (measurable_fderiv ℝ f)
    have hI : Measurable (fun x => fderiv ℝ f x Complex.I) :=
      (ContinuousLinearMap.apply ℝ G Complex.I).continuous.measurable.comp
        (measurable_fderiv ℝ f)
    exact ((h1.norm.pow_const 2).add (hI.norm.pow_const 2)).div_const
      2 |>.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact plane_energy_le_norm_sq _

theorem Homeomorph.integral_plane_dirichlet_energy_comp_le
    (e : ℂ ≃ₜ ℂ) {L K : ℝ≥0} (he : LipschitzWith L e) (hei : LipschitzWith K e.symm)
    {f : ℂ → G} {D : ℝ≥0} (hf : LipschitzWith D f)
    {s : Set ℂ} (hs : MeasurableSet s) (hsμ : volume s ≠ ∞) :
    (∫ x in e ⁻¹' s, (‖fderiv ℝ (f ∘ e) x 1‖ ^ 2 +
      ‖fderiv ℝ (f ∘ e) x Complex.I‖ ^ 2) / 2) ≤
      2 * (L : ℝ) ^ 2 * (K : ℝ) ^ 2 *
        ∫ x in s, (‖fderiv ℝ f x 1‖ ^ 2 + ‖fderiv ℝ f x Complex.I‖ ^ 2) / 2 := by
  have ha : AntilipschitzWith K e := by
    intro x y
    simpa only [e.symm_apply_apply] using hei (e x) (e y)
  have hpre : volume (e ⁻¹' s) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) (ha.addHaar_preimage_le volume s)
  have hfirst := integral_mono_ae (integrable_plane_energy (hf.comp he) hpre)
    ((hf.comp he).integrableOn_norm_fderiv_sq hpre)
    (Filter.Eventually.of_forall fun x => plane_energy_le_norm_sq (fderiv ℝ (f ∘ e) x))
  have hsecond := e.integral_norm_fderiv_comp_sq_le he hei hf hs hsμ
  rw [Complex.finrank_real_complex] at hsecond
  have hthird : (∫ x in s, ‖fderiv ℝ f x‖ ^ 2) ≤
      2 * ∫ x in s, (‖fderiv ℝ f x 1‖ ^ 2 + ‖fderiv ℝ f x Complex.I‖ ^ 2) / 2 := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hf.integrableOn_norm_fderiv_sq hsμ)
      ((integrable_plane_energy hf hsμ).const_mul 2)
    exact Filter.Eventually.of_forall fun x => by
      have h := (fderiv ℝ f x).norm_sq_le_norm_one_sq_add_norm_I_sq
      linarith
  have h := hfirst.trans (hsecond.trans
    (mul_le_mul_of_nonneg_left hthird (by positivity)))
  nlinarith only [h]

end Complex

end

noncomputable section

open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology

section Postcomposition

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

private theorem integrable_plane_energy_of_lipschitz
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {u : ℂ → Y} {K : ℝ≥0} (hu : LipschitzWith K u)
    {s : Set ℂ} (hs : volume s ≠ (∞ : ℝ≥0∞)) :
    IntegrableOn (fun x => (‖fderiv ℝ u x 1‖ ^ 2 +
      ‖fderiv ℝ u x Complex.I‖ ^ 2) / 2) s := by
  borelize Y
  have h1 : IntegrableOn (fun x => ‖fderiv ℝ u x 1‖ ^ 2) s := by
    apply (hu.integrableOn_norm_fderiv_sq hs).mono'
      ((measurable_fderiv_apply_const ℝ u 1).norm.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using (fderiv ℝ u x).le_opNorm 1) 2
  have hI : IntegrableOn (fun x => ‖fderiv ℝ u x Complex.I‖ ^ 2) s := by
    apply (hu.integrableOn_norm_fderiv_sq hs).mono'
      ((measurable_fderiv_apply_const ℝ u Complex.I).norm.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by simpa using (fderiv ℝ u x).le_opNorm Complex.I) 2
  exact (h1.add hI).div_const 2

theorem Differentiable.integral_plane_dirichlet_energy_comp_le
    {T : F → G} (hT : Differentiable ℝ T) {L : ℝ≥0}
    (hL : ∀ y, ‖fderiv ℝ T y‖ ≤ L) {f : ℂ → F} {D : ℝ≥0}
    (hf : LipschitzWith D f) {s : Set ℂ} (hs : volume s ≠ (∞ : ℝ≥0∞)) :
    (∫ x in s, (‖fderiv ℝ (T ∘ f) x 1‖ ^ 2 +
      ‖fderiv ℝ (T ∘ f) x Complex.I‖ ^ 2) / 2) ≤
      (L : ℝ) ^ 2 * ∫ x in s,
        (‖fderiv ℝ f x 1‖ ^ 2 + ‖fderiv ℝ f x Complex.I‖ ^ 2) / 2 := by
  have hLip : LipschitzWith L T :=
    lipschitzWith_of_nnNorm_fderiv_le hT hL
  rw [← integral_const_mul]
  apply integral_mono_ae (integrable_plane_energy_of_lipschitz (hLip.comp hf) hs)
    ((integrable_plane_energy_of_lipschitz hf hs).const_mul ((L : ℝ) ^ 2))
  filter_upwards [ae_restrict_of_ae (s := s) hf.ae_differentiableAt] with x hx
  rw [fderiv_comp x (hT (f x)) hx]
  have hdir (v : ℂ) :
      ‖fderiv ℝ T (f x) (fderiv ℝ f x v)‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖fderiv ℝ f x v‖ ^ 2 := by
    have h := ((fderiv ℝ T (f x)).le_opNorm (fderiv ℝ f x v)).trans
      (mul_le_mul_of_nonneg_right (hL (f x)) (norm_nonneg _))
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.coe_nonneg (norm_nonneg _))).mpr h
  have h1 := hdir 1
  have hI := hdir Complex.I
  simp only [ContinuousLinearMap.comp_apply]
  nlinarith

end Postcomposition

end

end

noncomputable section

open Set MeasureTheory Metric
open scoped NNReal

namespace DifferentialGeometry.Analysis

theorem exists_boundaryLens_homeomorph_energy_bound {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ e : ℂ ≃ₜ ℂ,
      (∀ z, e z = boundaryLensCenter ρ +
        ρ • gaugeRescale (ball (0 : ℂ) 1) (normalizedBoundaryLens ρ) z) ∧
      LipschitzWith (Real.toNNReal (12 * ρ)) e ∧
      LipschitzWith (Real.toNNReal (12 / ρ)) e.symm ∧
      e '' closedBall (0 : ℂ) 1 = boundaryLens ρ ∧
      e '' sphere (0 : ℂ) 1 = frontier (boundaryLens ρ) ∧
      ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        (f : ℂ → F) (D : ℝ≥0), LipschitzWith D f →
        ((∫ z in boundaryLens ρ, ‖fderiv ℝ (f ∘ e.symm) z‖ ^ 2) ≤
          (12 : ℝ) ^ 4 * ∫ z in closedBall (0 : ℂ) 1, ‖fderiv ℝ f z‖ ^ 2) ∧
        ((∫ z in boundaryLens ρ, (‖fderiv ℝ (f ∘ e.symm) z 1‖ ^ 2 +
          ‖fderiv ℝ (f ∘ e.symm) z Complex.I‖ ^ 2) / 2) ≤
          2 * (12 : ℝ) ^ 4 * ∫ z in closedBall (0 : ℂ) 1,
            (‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z Complex.I‖ ^ 2) / 2) := by
  obtain ⟨e, heq, he, hei, hset, hboundary⟩ :=
    exists_boundaryLens_bilipschitz_homeomorph hρ hρ1
  refine ⟨e, heq, he, hei, hset, hboundary, ?_⟩
  intro F _ _ _ f D hf
  have hs : e.symm ⁻¹' closedBall (0 : ℂ) 1 = boundaryLens ρ := by
    rw [← hset]
    ext z
    constructor
    · intro hz
      exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
    · rintro ⟨x, hx, rfl⟩
      simpa only [mem_preimage, e.symm_apply_apply] using hx
  have hconst : ((Real.toNNReal (12 / ρ) : ℝ≥0) : ℝ) ^ 2 *
      ((Real.toNNReal (12 * ρ) : ℝ≥0) : ℝ) ^ 2 = (12 : ℝ) ^ 4 := by
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    field_simp
  constructor
  · have h := e.symm.integral_norm_fderiv_comp_sq_le (μ := volume) hei he hf
      measurableSet_closedBall (isCompact_closedBall (0 : ℂ) 1).measure_ne_top
    simpa only [hs, Complex.finrank_real_complex, hconst] using h
  · have h := e.symm.integral_plane_dirichlet_energy_comp_le hei he hf
      measurableSet_closedBall (isCompact_closedBall (0 : ℂ) 1).measure_ne_top
    rw [hs] at h
    have hc : 2 * ((Real.toNNReal (12 / ρ) : ℝ≥0) : ℝ) ^ 2 *
        ((Real.toNNReal (12 * ρ) : ℝ≥0) : ℝ) ^ 2 = 2 * (12 : ℝ) ^ 4 := by
      rw [mul_assoc, hconst]
    simpa only [hc] using h

end DifferentialGeometry.Analysis

end

noncomputable section

open Set MeasureTheory Filter Metric
open DifferentialGeometry.Topology
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem retracted_periodicLoopCone_homeomorph_filling
    (e : ℂ ≃ₜ ℂ) {A B : ℝ≥0} (he : LipschitzWith A e) (hei : LipschitzWith B e.symm)
    {K U : Set F} (p : F) (hp : p ∈ K) {ε : ℝ}
    (hεU : closedBall p ε ⊆ U) {a : ℝ → F} {La : ℝ≥0}
    (ha : Function.Periodic a 1) (hLip : LipschitzWith La a)
    (haK : ∀ t, a t ∈ K) (haε : ∀ t, ‖a t - p‖ ≤ ε)
    (T : F → F) (hT : Differentiable ℝ T) {LT : ℝ≥0}
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U K)
    (hfix : ∀ y ∈ K, T y = y) :
    let q : ℂ → F := T ∘ Calculus.Interpolation.periodicLoopCone p ha ∘ e.symm
    LipschitzWith (LT * (2 * La + Real.toNNReal ε) * B) q ∧
      MapsTo q (e '' closedBall (0 : ℂ) 1) K ∧ q (e 0) = p ∧
      (∀ t, q (e (circleMap 0 1 (2 * Real.pi * t - Real.pi))) = a t) ∧
      (∫ z in e '' closedBall (0 : ℂ) 1,
        (‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) ≤
        2 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (LT : ℝ) ^ 2 *
          ((Real.pi / 2) * (∫ t in Icc (0 : ℝ) 1, ‖a t - p‖ ^ 2) +
            (1 / (8 * Real.pi)) * (∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2)) := by
  have hε : 0 ≤ ε := (norm_nonneg (a 0 - p)).trans (haε 0)
  have hcircle (z : Circle) : ‖Calculus.Interpolation.periodicCircleMap ha z - p‖ ≤ ε := by
    let ξ : loopCircle := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z +
      ((1 / 2 : ℝ) : loopCircle)
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective ξ
    change ‖ha.lift ξ - p‖ ≤ ε
    rw [← ht, Function.Periodic.lift_coe]
    exact haε t
  have hcone : LipschitzWith (2 * La + Real.toNNReal ε) (Calculus.Interpolation.periodicLoopCone p ha) :=
    Calculus.Interpolation.radialCone_lipschitz (Calculus.Interpolation.periodicCircleMap_lipschitz ha hLip)
      (fun z => (hcircle z).trans (Real.le_coe_toNNReal ε))
  have hconeU : MapsTo (Calculus.Interpolation.periodicLoopCone p ha) (closedBall (0 : ℂ) 1) U := by
    intro z hz
    apply hεU
    rw [mem_closedBall, dist_eq_norm]
    change ‖(p + ‖z‖ • (Calculus.Interpolation.periodicCircleMap ha (radialDirection z) - p)) - p‖ ≤ ε
    rw [add_sub_cancel_left, norm_smul, norm_norm]
    have hz1 : ‖z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hz
    exact (mul_le_mul_of_nonneg_left (hcircle _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hz1 hε)
  have hTLip : LipschitzWith LT T := lipschitzWith_of_nnNorm_fderiv_le hT hLT
  let q : ℂ → F := T ∘ Calculus.Interpolation.periodicLoopCone p ha ∘ e.symm
  refine ⟨(hTLip.comp hcone).comp hei, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨y, hy, rfl⟩
    exact hmap (by simpa only [Function.comp_apply, e.symm_apply_apply] using hconeU hy)
  · change T (Calculus.Interpolation.periodicLoopCone p ha (e.symm (e 0))) = p
    rw [e.symm_apply_apply]
    exact (congrArg T (Calculus.Interpolation.radialCone_zero p (Calculus.Interpolation.periodicCircleMap ha))).trans (hfix p hp)
  · intro t
    change T (Calculus.Interpolation.periodicLoopCone p ha (e.symm (e _))) = a t
    rw [e.symm_apply_apply, Calculus.Interpolation.periodicLoopCone_boundary]
    exact hfix _ (haK t)
  · have hpre : e.symm ⁻¹' closedBall (0 : ℂ) 1 = e '' closedBall (0 : ℂ) 1 := by
      ext z
      constructor
      · intro hz
        exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
      · rintro ⟨x, hx, rfl⟩
        simpa only [mem_preimage, e.symm_apply_apply] using hx
    have htrans := e.symm.integral_plane_dirichlet_energy_comp_le hei he (hTLip.comp hcone)
      measurableSet_closedBall (isCompact_closedBall (0 : ℂ) 1).measure_ne_top
    rw [hpre] at htrans
    have hpost := hT.integral_plane_dirichlet_energy_comp_le hLT hcone
      (isCompact_closedBall (0 : ℂ) 1).measure_ne_top
    have hbase := integral_energy_periodicLoopCone_le p ha hLip
    have h := htrans.trans (mul_le_mul_of_nonneg_left
      (hpost.trans (mul_le_mul_of_nonneg_left hbase (sq_nonneg (LT : ℝ)))) (by positivity))
    change (∫ z in e '' closedBall (0 : ℂ) 1,
      (‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) ≤ _
    simpa only [q, Function.comp_assoc, mul_assoc, mul_left_comm, mul_comm] using h

end DifferentialGeometry.Analysis

end

noncomputable section

open Set MeasureTheory Filter Metric
open DifferentialGeometry.Topology
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_retracted_periodicLoopCone_boundaryLens_filling
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {K U : Set F} (p : F) (hp : p ∈ K) {ε : ℝ}
    (hεU : closedBall p ε ⊆ U) {a : ℝ → F} {La : ℝ≥0}
    (ha : Function.Periodic a 1) (hLip : LipschitzWith La a)
    (haK : ∀ t, a t ∈ K) (haε : ∀ t, ‖a t - p‖ ≤ ε)
    (T : F → F) (hT : Differentiable ℝ T) {LT : ℝ≥0}
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U K)
    (hfix : ∀ y ∈ K, T y = y) :
    ∃ e : ℂ ≃ₜ ℂ,
      (∀ z, e z = boundaryLensCenter ρ +
        ρ • gaugeRescale (ball (0 : ℂ) 1) (normalizedBoundaryLens ρ) z) ∧
      LipschitzWith (Real.toNNReal (12 * ρ)) e ∧
      LipschitzWith (Real.toNNReal (12 / ρ)) e.symm ∧
      e '' closedBall (0 : ℂ) 1 = boundaryLens ρ ∧
      e '' sphere (0 : ℂ) 1 = frontier (boundaryLens ρ) ∧
      let q : ℂ → F := T ∘ Calculus.Interpolation.periodicLoopCone p ha ∘ e.symm
      LipschitzWith (LT * (2 * La + Real.toNNReal ε) * Real.toNNReal (12 / ρ)) q ∧
      MapsTo q (boundaryLens ρ) K ∧ q (e 0) = p ∧
      (∀ t, q (e (circleMap 0 1 (2 * Real.pi * t - Real.pi))) = a t) ∧
      (∫ z in boundaryLens ρ, (‖fderiv ℝ q z 1‖ ^ 2 +
        ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) ≤
        2 * (12 : ℝ) ^ 4 * (LT : ℝ) ^ 2 *
          ((Real.pi / 2) * (∫ t in Icc (0 : ℝ) 1, ‖a t - p‖ ^ 2) +
            (1 / (8 * Real.pi)) * (∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2)) := by
  obtain ⟨e, heq, he, hei, himage, hboundary⟩ :=
    exists_boundaryLens_bilipschitz_homeomorph hρ hρ1
  obtain ⟨hqLip, hqK, hq0, hqtrace, hqEnergy⟩ :=
    retracted_periodicLoopCone_homeomorph_filling e he hei p hp hεU ha hLip haK haε
      T hT hLT hmap hfix
  refine ⟨e, heq, he, hei, himage, hboundary, ?_⟩
  dsimp only
  refine ⟨hqLip, ?_, hq0, hqtrace, ?_⟩
  · simpa only [himage] using hqK
  · have henergy := hqEnergy
    rw [himage] at henergy
    have hcoef : 2 * (Real.toNNReal (12 * ρ) : ℝ) ^ 2 *
        (Real.toNNReal (12 / ρ) : ℝ) ^ 2 = 2 * (12 : ℝ) ^ 4 := by
      rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
      field_simp
    rw [hcoef] at henergy
    exact henergy

end DifferentialGeometry.Analysis

end

noncomputable section

open Set MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped NNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem retracted_joinedLoop_affine_arc_homeomorph_filling
    (e : ℂ ≃ₜ ℂ) {A B : ℝ≥0} (he : LipschitzWith A e) (hei : LipschitzWith B e.symm)
    {K U : Set F} (a Γ : ℝ → F) {Ka KΓ J : ℝ≥0}
    (ha : LipschitzWith Ka a) (hΓ : LipschitzWith KΓ Γ) (hperiod : Function.Periodic Γ 1)
    (hInv : AntilipschitzWith J (hperiod.lift : loopCircle → F))
    {p₀ p₁ : ℝ} (hp : p₀ ≤ p₁) (hshort : p₁ - p₀ ≤ 2 / 3)
    (ha₀ : a 0 = Γ p₁) (ha₁ : a 1 = Γ p₀)
    (haK : MapsTo a (Icc (0 : ℝ) 1) K) (hΓK : range Γ ⊆ K)
    {η : ℝ} (hηU : closedBall (a 0) η ⊆ U)
    (hsmall : (1 + 2 * (KΓ : ℝ) * (J : ℝ)) *
      Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2) ≤ η)
    (T : F → F) (hT : Differentiable ℝ T) {LT : ℝ≥0}
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U K)
    (hfix : ∀ y ∈ K, T y = y) :
    let b : ℝ → F := fun t => Γ ((1 - t) * p₀ + t * p₁)
    let q : ℂ → F := T ∘ Calculus.Interpolation.periodicLoopCone (a 0) (joinedLoop_periodic a b) ∘ e.symm
    LipschitzWith
      (LT * (2 * max (2 * Ka) (2 * (KΓ * Real.nnabs (p₁ - p₀))) + Real.toNNReal η) * B) q ∧
      MapsTo q (e '' closedBall (0 : ℂ) 1) K ∧ q (e 0) = a 0 ∧
      (∀ t, q (e (circleMap 0 1 (2 * Real.pi * t - Real.pi))) = joinedLoop a b t) ∧
      (∫ z in e '' closedBall (0 : ℂ) 1,
        (‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) ≤
        2 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (LT : ℝ) ^ 2 *
          ((Real.pi / 2) * (1 + 2 * (KΓ : ℝ) * (J : ℝ)) ^ 2 +
            (2 + 8 * (KΓ : ℝ) ^ 2 * (J : ℝ) ^ 2) / (8 * Real.pi)) *
          (∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2) := by
  let b : ℝ → F := fun t => Γ ((1 - t) * p₀ + t * p₁)
  let Ea : ℝ := ∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2
  obtain ⟨hb₀, hb₁, hb, _, _, hder, hnorm, hgap⟩ :=
    joinedLoop_affine_arc_energy_and_norm_bound a Γ ha hΓ hperiod hInv hp hshort ha₀ ha₁
  have hjlip : LipschitzWith (max (2 * Ka) (2 * (KΓ * Real.nnabs (p₁ - p₀))))
      (joinedLoop a b) := joinedLoop_lipschitz ha hb hb₀.symm hb₁
  have hjK : ∀ t, joinedLoop a b t ∈ K :=
    fun t => mapsTo_joinedLoop_affine_arc haK hΓK (mem_univ t)
  have hjη : ∀ t, ‖joinedLoop a b t - a 0‖ ≤ η :=
    fun t => (hnorm t).trans hsmall
  obtain ⟨hLipq, hKq, hcenter, hboundary, henergy⟩ :=
    retracted_periodicLoopCone_homeomorph_filling e he hei (a 0) (haK (by norm_num)) hηU
      (joinedLoop_periodic a b) hjlip hjK hjη T hT hLT hmap hfix
  refine ⟨hLipq, hKq, hcenter, hboundary, ?_⟩
  have hbracket :
      (Real.pi / 2) * (∫ t in Icc (0 : ℝ) 1, ‖joinedLoop a b t - a 0‖ ^ 2) +
        (1 / (8 * Real.pi)) * (∫ t in Icc (0 : ℝ) 1, ‖deriv (joinedLoop a b) t‖ ^ 2) ≤
      ((Real.pi / 2) * (1 + 2 * (KΓ : ℝ) * (J : ℝ)) ^ 2 +
        (2 + 8 * (KΓ : ℝ) ^ 2 * (J : ℝ) ^ 2) / (8 * Real.pi)) * Ea := by
    have h1 := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ Real.pi / 2)
    have h2 := mul_le_mul_of_nonneg_left hder (by positivity : 0 ≤ 1 / (8 * Real.pi))
    calc
      _ ≤ (Real.pi / 2) * ((1 + 2 * (KΓ : ℝ) * (J : ℝ)) ^ 2 * Ea) +
          (1 / (8 * Real.pi)) * ((2 + 8 * (KΓ : ℝ) ^ 2 * (J : ℝ) ^ 2) * Ea) :=
        add_le_add h1 h2
      _ = _ := by ring
  exact henergy.trans ((mul_le_mul_of_nonneg_left hbracket (by positivity)).trans_eq
    (mul_assoc _ _ _).symm)

end DifferentialGeometry.Analysis

end
