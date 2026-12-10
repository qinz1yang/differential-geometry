module

public import DifferentialGeometry.Geometry.Comparison.Variation.EndpointParallel
public import DifferentialGeometry.Geometry.Comparison.Variation.ExponentialEndpoint
public import DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation

@[expose] public section
section

noncomputable section

open Set Function Filter Manifold Bundle MeasureTheory intervalIntegral
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Variation




open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma indexFormIntegrand_radial_parallel_eq
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t : ℝ, TangentSpace I (γ t)) (L t : ℝ)
    (hVdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t)
    (hVparallel : covDerivAlong (I := I) g γ V t = 0)
    (hVunit : g.inner (γ t) (V t) (V t) = 1) :
    SecondVariation.indexFormIntegrand (I := I) g γ
        (fun u : ℝ => (u / L) • V u)
        (fun u : ℝ => (u / L) • V u) t =
      (1 / L) ^ 2 - (t / L) ^ 2 *
        g.inner (γ t)
          ((riemannOp (leviCivitaConnection (I := I) g) (γ t))
            (V t) (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)))
          (V t) := by
  have hscalar : DifferentiableAt ℝ (fun u : ℝ => u / L) t := by
    fun_prop
  have hscalarDeriv : deriv (fun u : ℝ => u / L) t = 1 / L := by
    simpa only [id_eq] using ((hasDerivAt_id t).div_const L).deriv
  have hcov := ParallelTransport.Derivative.covDerivAlong_smulFun (I := I) g γ
    (fun u : ℝ => u / L) V t hscalar hVdiff
  rw [hscalarDeriv, hVparallel, smul_zero, add_zero] at hcov
  unfold SecondVariation.indexFormIntegrand
  rw [hcov]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hVunit]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma indexFormIntegrand_eq_of_radial_data
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (W V : ∀ t : ℝ, TangentSpace I (γ t)) (L t : ℝ)
    (hW : W t = (t / L) • V t)
    (hWcov : covDerivAlong (I := I) g γ W t = (1 / L) • V t)
    (hVunit : g.inner (γ t) (V t) (V t) = 1) :
    SecondVariation.indexFormIntegrand (I := I) g γ W W t =
      (1 / L) ^ 2 - (t / L) ^ 2 *
        g.inner (γ t)
          ((riemannOp (leviCivitaConnection (I := I) g) (γ t))
            (V t) (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)))
          (V t) := by
  unfold SecondVariation.indexFormIntegrand
  rw [hWcov, hW]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hVunit]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem indexForm_radial_parallel_le_inv
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ∀ t : ℝ, TangentSpace I (γ t)) (L : ℝ)
    (hL : 0 < L)
    (hVdiff : ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t)
    (hVparallel : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g γ V t = 0)
    (hVunit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t) (V t) (V t) = 1)
    (hcurv : ∀ t ∈ Set.Icc (0 : ℝ) L,
      0 ≤ g.inner (γ t)
        ((riemannOp (leviCivitaConnection (I := I) g) (γ t))
          (V t) (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)))
        (V t))
    (hInt : IntervalIntegrable
      (fun t : ℝ => SecondVariation.indexFormIntegrand (I := I) g γ
        (fun u : ℝ => (u / L) • V u)
        (fun u : ℝ => (u / L) • V u) t)
      MeasureTheory.volume 0 L) :
    SecondVariation.indexForm (I := I) g γ 0 L
        (fun u : ℝ => (u / L) • V u)
        (fun u : ℝ => (u / L) • V u) ≤ 1 / L := by
  rw [SecondVariation.indexForm_eq_intervalIntegral]
  calc
    (∫ t in (0 : ℝ)..L, SecondVariation.indexFormIntegrand (I := I) g γ
        (fun u : ℝ => (u / L) • V u)
        (fun u : ℝ => (u / L) • V u) t) ≤
        ∫ _t in (0 : ℝ)..L, (1 / L) ^ 2 := by
      apply intervalIntegral.integral_mono_on (le_of_lt hL) hInt
        intervalIntegrable_const
      intro t ht
      rw [indexFormIntegrand_radial_parallel_eq (I := I) g γ V L t
        (hVdiff t ht) (hVparallel t ht) (hVunit t ht)]
      have hnonneg : 0 ≤ (t / L) ^ 2 *
          g.inner (γ t)
            ((riemannOp (leviCivitaConnection (I := I) g) (γ t))
              (V t) (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)))
            (V t) := mul_nonneg (sq_nonneg _) (hcurv t ht)
      linarith
    _ = 1 / L := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      field_simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem indexForm_le_inv_of_radial_data
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (W V : ∀ t : ℝ, TangentSpace I (γ t)) (L : ℝ)
    (hL : 0 < L)
    (hW : ∀ t ∈ Set.Icc (0 : ℝ) L, W t = (t / L) • V t)
    (hWcov : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g γ W t = (1 / L) • V t)
    (hVunit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t) (V t) (V t) = 1)
    (hcurv : ∀ t ∈ Set.Icc (0 : ℝ) L,
      0 ≤ g.inner (γ t)
        ((riemannOp (leviCivitaConnection (I := I) g) (γ t))
          (V t) (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)))
        (V t))
    (hInt : IntervalIntegrable
      (fun t : ℝ => SecondVariation.indexFormIntegrand (I := I) g γ W W t)
      MeasureTheory.volume 0 L) :
    SecondVariation.indexForm (I := I) g γ 0 L W W ≤ 1 / L := by
  rw [SecondVariation.indexForm_eq_intervalIntegral]
  calc
    (∫ t in (0 : ℝ)..L, SecondVariation.indexFormIntegrand (I := I) g γ W W t) ≤
        ∫ _t in (0 : ℝ)..L, (1 / L) ^ 2 := by
      apply intervalIntegral.integral_mono_on (le_of_lt hL) hInt
        intervalIntegrable_const
      intro t ht
      rw [indexFormIntegrand_eq_of_radial_data (I := I) g γ W V L t
        (hW t ht) (hWcov t ht) (hVunit t ht)]
      have hnonneg : 0 ≤ (t / L) ^ 2 *
          g.inner (γ t)
            ((riemannOp (leviCivitaConnection (I := I) g) (γ t))
              (V t) (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
              (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)))
            (V t) := mul_nonneg (sq_nonneg _) (hcurv t ht)
      linarith
    _ = 1 / L := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      field_simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem centralVariation_indexForm_le_inv_of_radial_parallel
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (V : ∀ t : ℝ, TangentSpace I (f 0 t)) (L : ℝ)
    (hf : Coordinates.IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hfield : ∀ t : ℝ,
      centralVariationField (I := I) f t = (t / L) • V t)
    (hVdiff : ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (fun u : ℝ => f 0 u) V t) t)
    (hVparallel : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g (fun u : ℝ => f 0 u) V t = 0)
    (hVunit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (f 0 t) (V t) (V t) = 1)
    (hcurv : ∀ t ∈ Set.Icc (0 : ℝ) L,
      0 ≤ g.inner (f 0 t)
        ((riemannOp (leviCivitaConnection (I := I) g) (f 0 t))
          (V t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ)))
        (V t)) :
    SecondVariation.indexForm (I := I) g (fun u : ℝ => f 0 u) 0 L
        (fun u : ℝ => centralVariationField (I := I) f u)
        (fun u : ℝ => centralVariationField (I := I) f u) ≤ 1 / L := by
  have hfieldFun : (fun u : ℝ => centralVariationField (I := I) f u) =
      (fun u : ℝ => (u / L) • V u) := funext hfield
  have hInt : IntervalIntegrable
      (fun t : ℝ => SecondVariation.indexFormIntegrand (I := I) g (fun u : ℝ => f 0 u)
        (fun u : ℝ => centralVariationField (I := I) f u)
        (fun u : ℝ => centralVariationField (I := I) f u) t)
      MeasureTheory.volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (le_of_lt hL)]
    exact centralVariation_indexFormIntegrand_continuousOn
      (I := I) (M := M) g f hf L
  rw [hfieldFun] at hInt ⊢
  exact indexForm_radial_parallel_le_inv (I := I) g
    (fun u : ℝ => f 0 u) V L hL hVdiff hVparallel hVunit hcurv hInt

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem centralVariation_indexForm_le_inv_of_radial_data
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (V : ∀ t : ℝ, TangentSpace I (f 0 t)) (L : ℝ)
    (hf : Coordinates.IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hfield : ∀ t ∈ Set.Icc (0 : ℝ) L,
      centralVariationField (I := I) f t = (t / L) • V t)
    (hfieldCov : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
        (fun u : ℝ => centralVariationField (I := I) f u) t =
          (1 / L) • V t)
    (hVunit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (f 0 t) (V t) (V t) = 1)
    (hcurv : ∀ t ∈ Set.Icc (0 : ℝ) L,
      0 ≤ g.inner (f 0 t)
        ((riemannOp (leviCivitaConnection (I := I) g) (f 0 t))
          (V t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ)))
        (V t)) :
    SecondVariation.indexForm (I := I) g (fun u : ℝ => f 0 u) 0 L
        (fun u : ℝ => centralVariationField (I := I) f u)
        (fun u : ℝ => centralVariationField (I := I) f u) ≤ 1 / L := by
  have hInt : IntervalIntegrable
      (fun t : ℝ => SecondVariation.indexFormIntegrand (I := I) g (fun u : ℝ => f 0 u)
        (fun u : ℝ => centralVariationField (I := I) f u)
        (fun u : ℝ => centralVariationField (I := I) f u) t)
      MeasureTheory.volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (le_of_lt hL)]
    exact centralVariation_indexFormIntegrand_continuousOn
      (I := I) (M := M) g f hf L
  exact indexForm_le_inv_of_radial_data (I := I) g
    (fun u : ℝ => f 0 u)
    (fun u : ℝ => centralVariationField (I := I) f u) V L hL
    hfield hfieldCov hVunit hcurv hInt

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem secondVariation_half_curveEnergy_deriv_le_inv_of_radial_parallel
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (V : ∀ t : ℝ, TangentSpace I (f 0 t)) (L : ℝ)
    (hf : Coordinates.IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hcentral : IsGeodesicOn (I := I) g
      (fun u : ℝ => f 0 u) (Set.Icc 0 L))
    (hfix0 : ∀ s : ℝ, f s 0 = f 0 0)
    (hterminal : HasGeodesicEquationAt (I := I) g
      (fun s : ℝ => f s L) 0)
    (hfield : ∀ t : ℝ,
      centralVariationField (I := I) f t = (t / L) • V t)
    (hVdiff : ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ
        (chartRepAt (I := I) (fun u : ℝ => f 0 u) V t) t)
    (hVparallel : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g (fun u : ℝ => f 0 u) V t = 0)
    (hVunit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (f 0 t) (V t) (V t) = 1)
    (hcurv : ∀ t ∈ Set.Icc (0 : ℝ) L,
      0 ≤ g.inner (f 0 t)
        ((riemannOp (leviCivitaConnection (I := I) g) (f 0 t))
          (V t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ)))
        (V t)) :
    deriv
      (fun s : ℝ => deriv
        (fun r : ℝ => (1 / 2 : ℝ) *
          DifferentialGeometry.Geometry.Metric.Comparison.curveEnergy (I := I) g (fun t : ℝ => f r t) 0 L) s) 0 ≤
      1 / L := by
  have hsecond :=
    secondVariation_half_curveEnergy_geodesic_fixedInitial_geodesicTerminal
      (I := I) (M := M) g f L hf hL hcentral hfix0 hterminal
  rw [hsecond.deriv]
  exact centralVariation_indexForm_le_inv_of_radial_parallel
    (I := I) (M := M) g f V L hf hL hfield hVdiff hVparallel hVunit hcurv

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem secondVariation_half_curveEnergy_deriv_le_inv_of_radial_data
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (V : ∀ t : ℝ, TangentSpace I (f 0 t)) (L : ℝ)
    (hf : Coordinates.IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hcentral : IsGeodesicOn (I := I) g
      (fun u : ℝ => f 0 u) (Set.Icc 0 L))
    (hfix0 : ∀ s : ℝ, f s 0 = f 0 0)
    (hterminal : HasGeodesicEquationAt (I := I) g
      (fun s : ℝ => f s L) 0)
    (hfield : ∀ t ∈ Set.Icc (0 : ℝ) L,
      centralVariationField (I := I) f t = (t / L) • V t)
    (hfieldCov : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
        (fun u : ℝ => centralVariationField (I := I) f u) t =
          (1 / L) • V t)
    (hVunit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (f 0 t) (V t) (V t) = 1)
    (hcurv : ∀ t ∈ Set.Icc (0 : ℝ) L,
      0 ≤ g.inner (f 0 t)
        ((riemannOp (leviCivitaConnection (I := I) g) (f 0 t))
          (V t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ)))
        (V t)) :
    deriv
      (fun s : ℝ => deriv
        (fun r : ℝ => (1 / 2 : ℝ) *
          DifferentialGeometry.Geometry.Metric.Comparison.curveEnergy (I := I) g (fun t : ℝ => f r t) 0 L) s) 0 ≤
      1 / L := by
  have hsecond :=
    secondVariation_half_curveEnergy_geodesic_fixedInitial_geodesicTerminal
      (I := I) (M := M) g f L hf hL hcentral hfix0 hterminal
  rw [hsecond.deriv]
  exact centralVariation_indexForm_le_inv_of_radial_data
    (I := I) (M := M) g f V L hf hL hfield hfieldCov hVunit hcurv




end DifferentialGeometry.Geometry.Comparison.Variation

end
end

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Variation




open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

structure RadialVariationData
    (g : SmoothRiemannianMetric I M) (gamma beta : ℝ → M) (L : ℝ) where
  variation : ℝ → ℝ → M
  baseCurve : ℝ → M
  smooth : Coordinates.IsSmoothVariation (I := I) variation
  central : ∀ t : ℝ, variation 0 t = baseCurve t
  agrees : ∀ t ∈ Set.Icc (0 : ℝ) L, baseCurve t = gamma t
  agreesGerm : ∀ t ∈ Set.Icc (0 : ℝ) L, baseCurve =ᶠ[𝓝 t] gamma
  fixedInitial : ∀ s : ℝ, variation s 0 = variation 0 0
  terminalGerm : (fun s : ℝ ↦ variation s L) =ᶠ[𝓝 (0 : ℝ)] beta
  terminalGeodesic : HasGeodesicEquationAt (I := I) g
    (fun s : ℝ ↦ variation s L) 0
  centralGeodesic : IsGeodesicOn (I := I) g
    (fun t : ℝ ↦ variation 0 t) (Set.Icc 0 L)
  centralUnitSpeed : ∀ t ∈ Set.Icc (0 : ℝ) L,
    g.inner (variation 0 t)
      (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ variation 0 u) t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ variation 0 u) t (1 : ℝ)) = 1

structure RadialFieldData
    (g : SmoothRiemannianMetric I M) (gamma beta : ℝ → M) (L : ℝ)
    extends RadialVariationData (I := I) g gamma beta L where
  parallelField : ∀ t, TangentSpace I (baseCurve t)
  radialField : ∀ t, TangentSpace I (baseCurve t)
  parallelDifferentiable : ∀ t ∈ Set.Icc (0 : ℝ) L,
    DifferentiableAt ℝ (chartRepAt (I := I) baseCurve parallelField t) t
  parallelCovDeriv : ∀ t ∈ Set.Icc (0 : ℝ) L,
    covDerivAlong (I := I) g baseCurve parallelField t = 0
  parallelTerminalVelocity :
    (parallelField L : E) =
      mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)
  centralField : ∀ t : ℝ,
    centralVariationField (I := I) variation t = radialField t
  radialValue : ∀ t ∈ Set.Icc (0 : ℝ) L,
    radialField t = (t / L) • parallelField t
  radialCovDeriv : ∀ t ∈ Set.Icc (0 : ℝ) L,
    covDerivAlong (I := I) g baseCurve radialField t =
      (1 / L) • parallelField t
  parallelUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
    g.inner (baseCurve t) (parallelField t) (parallelField t) = 1

structure RadialEndpointVariation
    (g : SmoothRiemannianMetric I M) (gamma beta : ℝ → M) (L : ℝ)
    extends RadialFieldData (I := I) g gamma beta L where

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_radialEndpointVariation
    (g : SmoothRiemannianMetric I M)
    (gamma beta : ℝ → M) (L : ℝ) (hL : 0 < L)
    (hgammaSmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma)
    (hgammaGeo : IsGeodesicOn (I := I) g gamma (Set.Icc 0 L))
    (hgammaUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (gamma t)
        (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)) = 1)
    (vL : TangentSpace I (gamma L))
    (hvLunit : g.inner (gamma L) vL vL = 1)
    (hbetaGeo : IsGeodesicAt (I := I) g beta 0)
    (hbeta0 : beta 0 = gamma L)
    (hbetaVel : (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ) : E) = vL) :
    Nonempty (RadialEndpointVariation (I := I) g gamma beta L) := by
  classical
  obtain ⟨Gamma, V, hVtotal, hGamma, hGammaGerm, hterminalV,
      hVdiff, hVpar, hVunit, W, hWtotal, hWradial, hWcov,
      K, hKcompact, hWmem⟩ :=
    exists_smooth_parallel_unit_field_with_terminal
      (I := I) g gamma hgammaSmooth L hL vL hvLunit
  obtain ⟨_eta, f, _hetaSmooth, _hetaId, _hetaBound, hf, hfcentral,
      hfField, hfFix, hfTerminal⟩ :=
    exists_clamped_geodesic_variation_on_compactCarrier
      (I := I) g Gamma (fun t : ℝ ↦ (W t : E)) L Set.univ K
      hWtotal hKcompact (fun t _ht ↦ hWmem t) (Set.mem_univ L)
  have hW0 : W 0 = 0 := by
    rw [hWradial 0 ⟨le_rfl, hL.le⟩]
    simp
  have hfixedGamma : ∀ s : ℝ, f s 0 = Gamma 0 := hfFix hW0
  have hfixed : ∀ s : ℝ, f s 0 = f 0 0 := by
    intro s
    rw [hfixedGamma s, hfcentral 0]
  have hVL : (V L : E) = vL := by
    exact congrArg (fun q : TangentBundle I M ↦ q.snd) hterminalV
  have hWL : (W L : E) = vL := by
    rw [hWradial L ⟨hL.le, le_rfl⟩]
    simpa [hL.ne'] using hVL
  have hbeta0Gamma : beta 0 = Gamma L :=
    hbeta0.trans (hGamma L ⟨hL.le, le_rfl⟩).symm
  have hbetaVelW :
      (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ) : E) = W L :=
    hbetaVel.trans hWL.symm
  obtain ⟨B, hBproj, hBint, hB0⟩ :=
    exists_centered_lift_of_isGeodesicAt (I := I) g beta (Gamma L) (W L)
      hbetaGeo hbeta0Gamma hbetaVelW
  have hterminalGerm : (fun s : ℝ ↦ f s L) =ᶠ[𝓝 (0 : ℝ)] beta :=
    hfTerminal beta B hBproj hBint hB0
  have hterminalGeo : HasGeodesicEquationAt (I := I) g
      (fun s : ℝ ↦ f s L) 0 := by
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at
      hterminalGerm.self_of_nhds hterminalGerm
      hbetaGeo.hasGeodesicEquationAt
  have hGammaGeo : IsGeodesicOn (I := I) g Gamma (Set.Icc 0 L) := by
    intro t ht
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at
      (hGamma t ht) (hGammaGerm t ht) (hgammaGeo t ht)
  have hcentralEq : (fun t : ℝ ↦ f 0 t) = Gamma := funext hfcentral
  have hfGeo : IsGeodesicOn (I := I) g
      (fun t : ℝ ↦ f 0 t) (Set.Icc 0 L) := by
    rw [hcentralEq]
    exact hGammaGeo
  have hGammaUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (Gamma t)
        (mfderiv 𝓘(ℝ, ℝ) I Gamma t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I Gamma t (1 : ℝ)) = 1 := by
    intro t ht
    rw [hGamma t ht, (hGammaGerm t ht).mfderiv_eq]
    exact hgammaUnit t ht
  have hfUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (f 0 t)
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ f 0 u) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ f 0 u) t (1 : ℝ)) = 1 := by
    intro t ht
    rw [hcentralEq, hfcentral t]
    exact hGammaUnit t ht
  have hcentralField : ∀ t : ℝ,
      centralVariationField (I := I) f t = W t := by
    intro t
    exact hfField t (Set.mem_univ t)
  exact ⟨{
    baseCurve := Gamma
    parallelField := V
    radialField := W
    variation := f
    smooth := hf
    central := hfcentral
    agrees := hGamma
    agreesGerm := hGammaGerm
    parallelDifferentiable := hVdiff
    parallelCovDeriv := hVpar
    parallelTerminalVelocity := hVL.trans hbetaVel.symm
    centralGeodesic := hfGeo
    centralUnitSpeed := hfUnit
    fixedInitial := hfixed
    terminalGerm := hterminalGerm
    terminalGeodesic := hterminalGeo
    centralField := hcentralField
    radialValue := hWradial
    radialCovDeriv := hWcov
    parallelUnit := hVunit
  }⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem RadialEndpointVariation.secondVariation_half_energy_le_inv
    {g : SmoothRiemannianMetric I M} {gamma beta : ℝ → M}
    {L : ℝ} (D : RadialEndpointVariation (I := I) g gamma beta L)
    (hL : 0 < L)
    (hcurv : ∀ t ∈ Set.Icc (0 : ℝ) L,
      0 ≤ g.inner (D.variation 0 t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection
              (I := I) g) (D.variation 0 t))
          (D.parallelField t)
          (mfderiv 𝓘(ℝ, ℝ) I
            (fun u : ℝ ↦ D.variation 0 u) t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I
            (fun u : ℝ ↦ D.variation 0 u) t (1 : ℝ)))
        (D.parallelField t)) :
    deriv
      (fun s : ℝ => deriv
        (fun r : ℝ => (1 / 2 : ℝ) *
          DifferentialGeometry.Geometry.Metric.Comparison.curveEnergy (I := I) g
            (fun t : ℝ => D.variation r t) 0 L) s) 0 ≤
      1 / L := by
  have hbaseEq : (fun t : ℝ ↦ D.variation 0 t) = D.baseCurve :=
    funext D.central
  apply secondVariation_half_curveEnergy_deriv_le_inv_of_radial_data
    (I := I) (M := M) g D.variation D.parallelField L D.smooth hL
      D.centralGeodesic D.fixedInitial D.terminalGeodesic
  · intro t ht
    exact (D.centralField t).trans (D.radialValue t ht)
  · intro t ht
    have hfieldEq :
        (fun u : ℝ ↦ centralVariationField (I := I) D.variation u) =
          (fun u : ℝ ↦ D.radialField u) :=
      funext D.centralField
    rw [hfieldEq, hbaseEq]
    exact D.radialCovDeriv t ht
  · intro t ht
    rw [D.central t]
    exact D.parallelUnit t ht
  · exact hcurv




end DifferentialGeometry.Geometry.Comparison.Variation
