module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.DirichletEnergy.Locality
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Variation
public import DifferentialGeometry.Analysis.Calculus.ParametricIntegral.Quadratic

@[expose] public section

section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

section Integral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

end Integral

section SobolevCoordinates

variable {d n : ℕ}

local instance energyFormNormedAdd :
    NormedAddCommGroup ((EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance energyFormNormedSpace :
    NormedSpace ℝ ((EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {u : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin n))}

def metricDirichletEnergy
    (A : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω) : ℝ :=
  ∫ x in Ω, ∑ j : Fin d,
    A (u x) (DeGiorgi.weakGradientColumn hu x j) (DeGiorgi.weakGradientColumn hu x j)

theorem metricDirichletEnergy_affine_variation_zero
    (hΩ : IsOpen Ω) (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω)
    (A : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)
    {φ : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin n))}
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ) :
    metricDirichletEnergy A (DeGiorgi.componentAffineVariationWitness hΩ hu hφ hφs 0) =
      metricDirichletEnergy A hu := by
  unfold metricDirichletEnergy
  simp only [DeGiorgi.weakGradientColumn_componentAffineVariationWitness, zero_smul, add_zero]

theorem hasDerivAt_metricDirichletEnergy_affine_variation
    (hΩ : IsOpen Ω) (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω)
    {A : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ} {V K : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) (hA : ContDiffOn ℝ 1 A V) (hK : IsCompact K) (hKV : K ⊆ V)
    (huK : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K)
    (hsym : ∀ y ∈ K, ∀ v w : (EuclideanSpace ℝ (Fin n)), A y v w = A y w v)
    {φ : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin n))}
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ) :
    IntegrableOn (fun x => ∑ j : Fin d,
      ((fderiv ℝ A (u x) (φ x)) (DeGiorgi.weakGradientColumn hu x j)
          (DeGiorgi.weakGradientColumn hu x j) +
        2 * A (u x) (DeGiorgi.weakGradientColumn hu x j)
          (fderiv ℝ φ x (EuclideanSpace.single j 1)))) Ω ∧
    HasDerivAt (fun t : ℝ => metricDirichletEnergy A
      (DeGiorgi.componentAffineVariationWitness hΩ hu hφ hφs t))
      (∫ x in Ω, (∑ j : Fin d,
        ((fderiv ℝ A (u x) (φ x)) (DeGiorgi.weakGradientColumn hu x j)
            (DeGiorgi.weakGradientColumn hu x j) +
          2 * A (u x) (DeGiorgi.weakGradientColumn hu x j)
            (fderiv ℝ φ x (EuclideanSpace.single j 1))))) 0 := by
  classical
  have hum : AEStronglyMeasurable u (volume.restrict Ω) :=
    (MemLp.of_eval_piLp fun i => (hu i).memLp).aestronglyMeasurable
  have hφm : AEStronglyMeasurable φ (volume.restrict Ω) := hφ.continuous.aestronglyMeasurable
  have hv (j : Fin d) : MemLp (fun x => DeGiorgi.weakGradientColumn hu x j) 2
      (volume.restrict Ω) := DeGiorgi.weakGrad_column_memLp hu j
  have hw (j : Fin d) : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) 2
      (volume.restrict Ω) := by
    have hc : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport (μ := volume) (p := 2)
      (hφs.fderiv_apply (𝕜 := ℝ) _)).restrict Ω
  obtain ⟨P₀, hP₀⟩ := hφ.continuous.bounded_above_of_compact_support hφs
  let P := max P₀ 0
  have hP : 0 ≤ P := le_max_right _ _
  have hPφ : ∀ x, ‖φ x‖ ≤ P := fun x => (hP₀ x).trans (le_max_left _ _)
  obtain ⟨hint, hderiv⟩ := DifferentialGeometry.Analysis.hasDerivAt_integral_quadratic_form
    hum hφm hV hA hK hKV huK hP hPφ hv hw
  have heq : (fun x => ∑ j : Fin d,
        ((fderiv ℝ A (u x) (φ x)) (DeGiorgi.weakGradientColumn hu x j)
            (DeGiorgi.weakGradientColumn hu x j) +
          A (u x) (fderiv ℝ φ x (EuclideanSpace.single j 1)) (DeGiorgi.weakGradientColumn hu x j) +
          A (u x) (DeGiorgi.weakGradientColumn hu x j)
            (fderiv ℝ φ x (EuclideanSpace.single j 1)))) =ᵐ[volume.restrict Ω]
      (fun x => ∑ j : Fin d,
        ((fderiv ℝ A (u x) (φ x)) (DeGiorgi.weakGradientColumn hu x j)
            (DeGiorgi.weakGradientColumn hu x j) +
          2 * A (u x) (DeGiorgi.weakGradientColumn hu x j)
            (fderiv ℝ φ x (EuclideanSpace.single j 1)))) := by
    filter_upwards [huK] with x hx
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym (u x) hx (fderiv ℝ φ x (EuclideanSpace.single j 1))
      (DeGiorgi.weakGradientColumn hu x j)]
    ring
  refine ⟨hint.congr heq, ?_⟩
  have hfunc : (fun t : ℝ => metricDirichletEnergy A
      (DeGiorgi.componentAffineVariationWitness hΩ hu hφ hφs t)) =
      (fun t : ℝ => ∫ x in Ω, ∑ j : Fin d,
        A (u x + t • φ x)
          (DeGiorgi.weakGradientColumn hu x j + t • fderiv ℝ φ x (EuclideanSpace.single j 1))
          (DeGiorgi.weakGradientColumn hu x j + t • fderiv ℝ φ x (EuclideanSpace.single j 1))) := by
    funext t
    unfold metricDirichletEnergy
    simp only [DeGiorgi.weakGradientColumn_componentAffineVariationWitness]
  rw [hfunc]
  exact hderiv.congr_deriv (integral_congr_ae heq)

theorem integral_metric_energy_variation_eq_zero_of_isLocalMin
    (hΩ : IsOpen Ω) (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω)
    {A : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ} {V K : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) (hA : ContDiffOn ℝ 1 A V) (hK : IsCompact K) (hKV : K ⊆ V)
    (huK : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K)
    (hsym : ∀ y ∈ K, ∀ v w : (EuclideanSpace ℝ (Fin n)), A y v w = A y w v)
    {φ : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin n))}
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hmin : IsLocalMin (fun t : ℝ => metricDirichletEnergy A
      (DeGiorgi.componentAffineVariationWitness hΩ hu hφ hφs t)) 0) :
    (∫ x in Ω, (∑ j : Fin d,
      ((fderiv ℝ A (u x) (φ x)) (DeGiorgi.weakGradientColumn hu x j)
          (DeGiorgi.weakGradientColumn hu x j) +
        2 * A (u x) (DeGiorgi.weakGradientColumn hu x j)
          (fderiv ℝ φ x (EuclideanSpace.single j 1))))) = 0 :=
  hmin.hasDerivAt_eq_zero
    (hasDerivAt_metricDirichletEnergy_affine_variation hΩ hu hV hA hK hKV huK hsym hφ hφs).2

theorem integral_metric_energy_variation_eq_zero_of_eventually_energy_le
    (hΩ : IsOpen Ω) (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω)
    {A : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ} {V K : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) (hA : ContDiffOn ℝ 1 A V) (hK : IsCompact K) (hKV : K ⊆ V)
    (huK : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K)
    (hsym : ∀ y ∈ K, ∀ v w : (EuclideanSpace ℝ (Fin n)), A y v w = A y w v)
    {φ : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin n))}
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hmin : ∀ᶠ t in 𝓝 (0 : ℝ), metricDirichletEnergy A hu ≤ metricDirichletEnergy A
      (DeGiorgi.componentAffineVariationWitness hΩ hu hφ hφs t)) :
    (∫ x in Ω, (∑ j : Fin d,
      ((fderiv ℝ A (u x) (φ x)) (DeGiorgi.weakGradientColumn hu x j)
          (DeGiorgi.weakGradientColumn hu x j) +
        2 * A (u x) (DeGiorgi.weakGradientColumn hu x j)
          (fderiv ℝ φ x (EuclideanSpace.single j 1))))) = 0 := by
  apply integral_metric_energy_variation_eq_zero_of_isLocalMin hΩ hu hV hA hK hKV huK hsym hφ hφs
  change ∀ᶠ t in 𝓝 (0 : ℝ),
    metricDirichletEnergy A (DeGiorgi.componentAffineVariationWitness hΩ hu hφ hφs 0) ≤
      metricDirichletEnergy A (DeGiorgi.componentAffineVariationWitness hΩ hu hφ hφs t)
  rwa [metricDirichletEnergy_affine_variation_zero hΩ hu A hφ hφs]

end SobolevCoordinates

end DifferentialGeometry.Analysis.Sobolev

end

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

variable {d n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)

theorem integrable_quadratic_weakGradientColumn
    {Ω : Set V} {f : V → F}
    (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω)
    (A : V → F →L[ℝ] F →L[ℝ] ℝ)
    (hA : AEStronglyMeasurable A (volume.restrict Ω))
    {C : ℝ} (hC : ∀ᵐ x ∂volume.restrict Ω, ‖A x‖ ≤ C) (j : Fin d) :
    IntegrableOn (fun x => A x (DeGiorgi.weakGradientColumn hf x j)
      (DeGiorgi.weakGradientColumn hf x j)) Ω := by
  have hG : MemLp (fun x => DeGiorgi.weakGradientColumn hf x j) 2 (volume.restrict Ω) :=
    MemLp.of_eval_piLp fun i => (hf i).weakGrad_component_memLp j
  exact integrable_bilinear_of_apply_aestronglyMeasurable A
    (fun v w => (hA.apply_continuousLinearMap v).apply_continuousLinearMap w) hC hG hG

theorem integrable_metric_weakGradientColumn_of_compact_range
    {Ω : Set V} {f : V → F}
    (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω)
    {K : Set F} (hK : IsCompact K) (hfK : ∀ᵐ x ∂volume.restrict Ω, f x ∈ K)
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (hA : ContinuousOn A K) (j : Fin d) :
    IntegrableOn (fun x => A (f x) (DeGiorgi.weakGradientColumn hf x j)
      (DeGiorgi.weakGradientColumn hf x j)) Ω := by
  classical
  have hfm : MemLp f 2 (volume.restrict Ω) := MemLp.of_eval_piLp fun i => (hf i).memLp
  have hAm : Measurable (K.piecewise A 0) :=
    hA.measurable_piecewise continuous_zero.continuousOn hK.measurableSet
  have hB : ∀ v w, AEStronglyMeasurable (fun x => A (f x) v w)
      (volume.restrict Ω) := by
    intro v w
    have hAmf : AEMeasurable (fun x => A (f x)) (volume.restrict Ω) := by
      refine hAm.comp_aemeasurable hfm.aemeasurable |>.congr ?_
      filter_upwards [hfK] with x hx
      exact Set.piecewise_eq_of_mem K A 0 hx
    have hAv : AEMeasurable (fun x => A (f x) v) (volume.restrict Ω) :=
      (ContinuousLinearMap.apply ℝ (F →L[ℝ] ℝ) v).continuous.measurable.comp_aemeasurable hAmf
    exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.measurable.comp_aemeasurable hAv).aestronglyMeasurable
  have hn : ContinuousOn (fun y => ‖A y‖) K :=
    (@continuous_norm (F →L[ℝ] F →L[ℝ] ℝ) inferInstance).comp_continuousOn hA
  obtain ⟨C, hC⟩ := hK.bddAbove_image hn
  exact integrable_bilinear_of_apply_aestronglyMeasurable (fun x => A (f x)) hB
    (hfK.mono fun x hx => hC (mem_image_of_mem _ hx))
    (MemLp.of_eval_piLp fun i => (hf i).weakGrad_component_memLp j)
    (MemLp.of_eval_piLp fun i => (hf i).weakGrad_component_memLp j)

end DifferentialGeometry.Analysis.Sobolev

end

end

section

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {d m : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin m)

theorem integral_metric_energy_variation_eq_zero_of_ball_minimality
    {z : E → F} {R a : ℝ}
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : E) R))
    (hzc : ContinuousOn z (ball (0 : E) R)) (hzrange : MapsTo z (ball (0 : E) R) (ball 0 a))
    {U : Set F} (hU : IsOpen U) (hKU : closedBall (0 : F) a ⊆ U)
    (B : F → F →L[ℝ] F →L[ℝ] ℝ) (hB : ContDiffOn ℝ 1 B U)
    (hsym : ∀ y ∈ closedBall (0 : F) a, ∀ v w, B y v w = B y w v)
    (hmin : ∀ s : ℝ, 0 < s → s < R → ∀ q : E → F,
      ∀ hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (ball (0 : E) s),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - z x i) (ball (0 : E) s)) →
      (∀ᵐ x ∂volume.restrict (ball (0 : E) s), q x ∈ closedBall (0 : F) a) →
      (1 / 2 : ℝ) * (∑ j : Fin d, ∫ x in ball (0 : E) s,
        B (z x) (DeGiorgi.weakGradientColumn hz x j) (DeGiorgi.weakGradientColumn hz x j)) ≤
        (1 / 2 : ℝ) * (∑ j : Fin d, ∫ x in ball (0 : E) s,
          B (q x) (DeGiorgi.weakGradientColumn hq x j) (DeGiorgi.weakGradientColumn hq x j)))
    {s : ℝ} (hs : 0 < s) (hsR : s < R) {φ : E → F}
    (hφ : ContDiff ℝ ∞ φ) (hφsupp : tsupport φ ⊆ ball (0 : E) s) :
    (∫ x in ball (0 : E) s, ∑ j : Fin d,
      ((fderiv ℝ B (z x) (φ x))
          (DeGiorgi.weakGradientColumn hz x j) (DeGiorgi.weakGradientColumn hz x j) +
        2 * B (z x) (DeGiorgi.weakGradientColumn hz x j)
          (fderiv ℝ φ x (EuclideanSpace.single j 1)))) = 0 := by
  classical
  have hsub : ball (0 : E) s ⊆ ball (0 : E) R := ball_subset_ball hsR.le
  have hclosed : closedBall (0 : E) s ⊆ ball (0 : E) R := closedBall_subset_ball hsR
  let hzs (i : Fin m) := (hz i).restrict isOpen_ball hsub
  have hφcompact : HasCompactSupport φ :=
    (isCompact_closedBall (0 : E) s).of_isClosed_subset (isClosed_tsupport φ)
      (hφsupp.trans ball_subset_closedBall)
  let Kz := z '' closedBall (0 : E) s
  have hKz : IsCompact Kz := (isCompact_closedBall (0 : E) s).image_of_continuousOn
    (hzc.mono hclosed)
  have hKzball : Kz ⊆ ball (0 : F) a := by
    rintro y ⟨x, hx, rfl⟩
    exact hzrange (hclosed hx)
  obtain ⟨δ, hδ, hδK⟩ := hKz.exists_thickening_subset_open isOpen_ball hKzball
  obtain ⟨C₀, hC₀⟩ := hφ.continuous.bounded_above_of_compact_support hφcompact
  let C : ℝ := max C₀ 0 + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hφbound (x : E) : ‖φ x‖ ≤ C := (hC₀ x).trans (by dsimp only [C]; linarith [le_max_left C₀ 0])
  have hqrange : ∀ᶠ t in 𝓝 (0 : ℝ),
      MapsTo (fun x => z x + t • φ x) (ball (0 : E) s) (closedBall (0 : F) a) := by
    filter_upwards [ball_mem_nhds (0 : ℝ) (div_pos hδ hC)] with t ht x hx
    apply ball_subset_closedBall
    apply hδK
    apply mem_thickening_iff.mpr
    refine ⟨z x, mem_image_of_mem z (ball_subset_closedBall hx), ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have ht' : |t| < δ / C := by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    exact (mul_le_mul_of_nonneg_left (hφbound x) (abs_nonneg t)).trans_lt
      ((lt_div_iff₀ hC).mp ht')
  have hzK : ∀ᵐ x ∂volume.restrict (ball (0 : E) s), z x ∈ closedBall (0 : F) a := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact ball_subset_closedBall (hzrange (hsub hx))
  have hbaseInt (j : Fin d) : IntegrableOn (fun x => B (z x)
      (DeGiorgi.weakGradientColumn hzs x j) (DeGiorgi.weakGradientColumn hzs x j))
        (ball (0 : E) s) :=
    Euclidean.integrable_quadratic_weakGrad_column_of_compact_range hzs
      (isCompact_closedBall (0 : F) a) hzK B (hB.continuousOn.mono hKU) j
  have hminvar : ∀ᶠ t in 𝓝 (0 : ℝ), metricDirichletEnergy B hzs ≤
      metricDirichletEnergy B (DeGiorgi.componentAffineVariationWitness
        isOpen_ball hzs hφ hφcompact t) := by
    filter_upwards [hqrange] with t htrange
    let ht := DeGiorgi.componentAffineVariationWitness isOpen_ball hzs hφ hφcompact t
    have htrace (i : Fin m) : DeGiorgi.MemW01p 2
        (fun x => (z x + t • φ x) i - z x i) (ball (0 : E) s) := by
      have hh := (DeGiorgi.memW01p_of_contDiffComponentHasCompactSupport_subset
        (p := 2) isOpen_ball hφ hφcompact hφsupp i).smul t
      convert hh using 1
      funext x
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
    have hqK : ∀ᵐ x ∂volume.restrict (ball (0 : E) s), z x + t • φ x ∈ closedBall (0 : F) a := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact htrange hx
    have hvarInt (j : Fin d) : IntegrableOn (fun x => B (z x + t • φ x)
        (DeGiorgi.weakGradientColumn ht x j) (DeGiorgi.weakGradientColumn ht x j))
          (ball (0 : E) s) :=
      Euclidean.integrable_quadratic_weakGrad_column_of_compact_range ht
        (isCompact_closedBall (0 : F) a) hqK B (hB.continuousOn.mono hKU) j
    have hle := hmin s hs hsR (fun x => z x + t • φ x) ht htrace hqK
    unfold metricDirichletEnergy
    rw [integral_finsetSum _ (fun j _ => hbaseInt j),
      integral_finsetSum _ (fun j _ => hvarInt j)]
    have hgrad : DeGiorgi.weakGradientColumn hzs = DeGiorgi.weakGradientColumn hz := rfl
    rw [hgrad]
    linarith [hle]
  exact integral_metric_energy_variation_eq_zero_of_eventually_energy_le isOpen_ball hzs
    hU hB (isCompact_closedBall (0 : F) a) hKU hzK hsym hφ hφcompact hminvar

end DifferentialGeometry.Analysis.Sobolev

end

end
