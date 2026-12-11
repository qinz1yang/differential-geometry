module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import DifferentialGeometry.Geometry.Comparison.Variation.GeodesicEndpoints
public import DifferentialGeometry.Geometry.Comparison.Variation.LocalEnergyDerivatives
public import DifferentialGeometry.Geometry.Geodesic.Equation.FromIntegralCurve
public import DifferentialGeometry.Geometry.Comparison.Variation.TwistedExponential
public import DifferentialGeometry.Geometry.Curvature.PositiveSectional

public section

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Comparison.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
lemma centralVariationField_eventuallyEq {d f : ℝ × ℝ → M} {t : ℝ}
    (h : d =ᶠ[𝓝 (0, t)] f) :
    ∀ᶠ u in 𝓝 t,
      (centralVariationField (I := I) (Function.curry d) u : E) =
        (centralVariationField (I := I) (Function.curry f) u : E) := by
  have hh : ∀ᶠ u in 𝓝 t, d =ᶠ[𝓝 (0, u)] f :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually h.eventuallyEq_nhds
  filter_upwards [hh] with u hu
  have hs := hu.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  exact congrArg (fun A => A (1 : ℝ)) (hs.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I))

lemma centralCurvatureDensity_eq_of_eventuallyEq (g : SmoothRiemannianMetric I M)
    {d f : ℝ × ℝ → M} {t : ℝ} (h : d =ᶠ[𝓝 (0, t)] f) :
    centralCurvatureDensity (I := I) g (Function.curry d) t =
      centralCurvatureDensity (I := I) g (Function.curry f) t := by
  have hvel : centralVelocity (I := I) (Function.curry d) t =
      centralVelocity (I := I) (Function.curry f) t := by
    unfold centralVelocity
    have hpath : (fun u : ℝ => Function.curry d 0 u) =ᶠ[𝓝 t]
        (fun u : ℝ => Function.curry f 0 u) := by
      filter_upwards
        [h.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt]
        with u hu using hu
    exact congrArg (fun A => A (1 : ℝ))
      (hpath.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I))
  have hv : centralVariationField (I := I) (Function.curry d) t =
      centralVariationField (I := I) (Function.curry f) t :=
    (centralVariationField_eventuallyEq (I := I) h).self_of_nhds
  have hbase : Function.curry d 0 t = Function.curry f 0 t := h.self_of_nhds
  unfold centralCurvatureDensity
  rw [hbase, hv, hvel]

theorem secondVariation_curveEnergy_neg_of_parallel_geodesicEndpoints_local
    (g : SmoothRiemannianMetric I M) (f : ℝ × ℝ → M) {L : ℝ} (hL : 0 < L)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : ({0} ×ˢ Icc 0 L) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f U)
    (hcentral : IsGeodesicOn (I := I) g (fun t => f (0, t)) (Icc 0 L))
    (hinitial : HasGeodesicEquationAt (I := I) g (fun s => f (s, 0)) 0)
    (hterminal : HasGeodesicEquationAt (I := I) g (fun s => f (s, L)) 0)
    (hparallel : ∀ t ∈ Icc (0 : ℝ) L,
      covDerivAlong (I := I) g (fun u => f (0, u))
        (centralVariationField (I := I) (Function.curry f)) t = 0)
    (hpositive : ∀ t ∈ Icc (0 : ℝ) L,
      0 < centralCurvatureDensity (I := I) g (Function.curry f) t) :
    deriv (deriv (fun s => curveEnergy (I := I) g (fun t => f (s, t)) 0 L)) 0 < 0 := by
  obtain ⟨d, hd, heq⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_global_smooth_variation_eq_jointly_near_slice hL.le hU hsub hf
  have hjoint : ∀ t ∈ Icc (0 : ℝ) L, d =ᶠ[𝓝 (0, t)] f := heq.self_of_nhds
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      (fun u => d (0, u)) =ᶠ[𝓝 t] (fun u => f (0, u)) :=
    (hjoint t ht).comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hd8 : IsSmoothVariation (I := I) (Function.curry d) := by
    unfold IsSmoothVariation
    have hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) d := hd.of_le (by decide)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hh
    exact hh
  have hg : IsGeodesicOn (I := I) g (fun t => d (0, t)) (Icc 0 L) := by
    intro t ht
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at
      (hpath t ht).eq_of_nhds (hpath t ht) (hcentral t ht)
  have hend (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L)
      (hgt : HasGeodesicEquationAt (I := I) g (fun s => f (s, t)) 0) :
      HasGeodesicEquationAt (I := I) g (fun s => d (s, t)) 0 := by
    have hs := (hjoint t ht).comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at hs.eq_of_nhds hs hgt
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      covDerivAlong (I := I) g (fun u => d (0, u))
        (centralVariationField (I := I) (Function.curry d)) t = 0 := by
    have hc := Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve g
      (centralVariationField (I := I) (Function.curry d))
      (centralVariationField (I := I) (Function.curry f))
      (hpath t ht) (centralVariationField_eventuallyEq (hjoint t ht))
    exact hc.trans (hparallel t ht)
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      0 < centralCurvatureDensity (I := I) g (Function.curry d) t := by
    rw [centralCurvatureDensity_eq_of_eventuallyEq g (hjoint t ht)]
    exact hpositive t ht
  have hE : (fun s => curveEnergy (I := I) g (fun t => d (s, t)) 0 L) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => curveEnergy (I := I) g (fun t => f (s, t)) 0 L) := by
    filter_upwards [heq] with s hs
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hL.le] at ht
    exact (speedSq_eventuallyEq g (hs t ht)).eq_of_nhds
  rw [← hE.deriv.deriv_eq]
  exact secondVariation_curveEnergy_neg_of_parallel_geodesicEndpoints g (Function.curry d) L hd8 hL
    hg (hend 0 ⟨le_rfl, hL.le⟩ hinitial) (hend L ⟨hL.le, le_rfl⟩ hterminal) hp hpos

theorem secondVariation_curveEnergy_parallel_geodesicEndpoints_local
    (g : SmoothRiemannianMetric I M) (f : ℝ × ℝ → M) {L : ℝ} (hL : 0 < L)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : ({0} ×ˢ Icc 0 L) ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f U)
    (hcentral : IsGeodesicOn (I := I) g (fun t => f (0, t)) (Icc 0 L))
    (hinitial : HasGeodesicEquationAt (I := I) g (fun s => f (s, 0)) 0)
    (hterminal : HasGeodesicEquationAt (I := I) g (fun s => f (s, L)) 0)
    (hparallel : ∀ t ∈ Icc (0 : ℝ) L,
      covDerivAlong (I := I) g (fun u => f (0, u))
        (centralVariationField (I := I) (Function.curry f)) t = 0) :
    HasDerivAt (deriv (fun s => curveEnergy (I := I) g (fun t => f (s, t)) 0 L))
      (-2 * ∫ t in (0 : ℝ)..L, centralCurvatureDensity (I := I) g (Function.curry f) t) 0 := by
  obtain ⟨d, hd, heq⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_global_smooth_variation_eq_jointly_near_slice hL.le hU hsub hf
  have hjoint : ∀ t ∈ Icc (0 : ℝ) L, d =ᶠ[𝓝 (0, t)] f := heq.self_of_nhds
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      (fun u => d (0, u)) =ᶠ[𝓝 t] (fun u => f (0, u)) :=
    (hjoint t ht).comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hd8 : IsSmoothVariation (I := I) (Function.curry d) := by
    unfold IsSmoothVariation
    have hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) d := hd.of_le (by decide)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hh
    exact hh
  have hg : IsGeodesicOn (I := I) g (fun t => d (0, t)) (Icc 0 L) := by
    intro t ht
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at
      (hpath t ht).eq_of_nhds (hpath t ht) (hcentral t ht)
  have hend (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L)
      (hgt : HasGeodesicEquationAt (I := I) g (fun s => f (s, t)) 0) :
      HasGeodesicEquationAt (I := I) g (fun s => d (s, t)) 0 := by
    have hs := (hjoint t ht).comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at hs.eq_of_nhds hs hgt
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      covDerivAlong (I := I) g (fun u => d (0, u))
        (centralVariationField (I := I) (Function.curry d)) t = 0 := by
    have hc := Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve g
      (centralVariationField (I := I) (Function.curry d))
      (centralVariationField (I := I) (Function.curry f))
      (hpath t ht) (centralVariationField_eventuallyEq (hjoint t ht))
    exact hc.trans (hparallel t ht)
  have hE : (fun s => curveEnergy (I := I) g (fun t => d (s, t)) 0 L) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => curveEnergy (I := I) g (fun t => f (s, t)) 0 L) := by
    filter_upwards [heq] with s hs
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hL.le] at ht
    exact (speedSq_eventuallyEq g (hs t ht)).eq_of_nhds
  have hsecond := secondVariation_curveEnergy_parallel_geodesicEndpoints
    g (Function.curry d) L hd8 hL hg
    (hend 0 ⟨le_rfl, hL.le⟩ hinitial) (hend L ⟨hL.le, le_rfl⟩ hterminal) hp
  have hi : (∫ t in (0 : ℝ)..L, centralCurvatureDensity (I := I) g (Function.curry d) t) =
      ∫ t in (0 : ℝ)..L, centralCurvatureDensity (I := I) g (Function.curry f) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hL.le] at ht
    exact centralCurvatureDensity_eq_of_eventuallyEq g (hjoint t ht)
  rw [hi] at hsecond
  exact hsecond.congr_of_eventuallyEq hE.deriv.symm

end DifferentialGeometry.Geometry.Comparison.Variation
section

noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Comparison.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

theorem exists_negative_twisted_variation_of_parallel_normal_field
    (g : SmoothRiemannianMetric I M) (hsec : HasPositiveSectionalCurvature g)
    (F : M ≃ₘ⟮I, I⟯ M)
    (hF : ∀ p (v w : TangentSpace I p),
      g.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) = g.inner p v w)
    (γ : ℝ → M) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hg : IsGeodesicOn (I := I) g γ (Icc 0 L)) (htw : γ L = F (γ 0))
    (W : ∀ t, TangentSpace I (γ t))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨γ t, W t⟩ : TangentBundle I M)) (Ioo (-δ) (L + δ)))
    (hpar : ∀ t ∈ Icc (0 : ℝ) L, covDerivAlong (I := I) g γ W t = 0)
    (hunit : ∀ t ∈ Icc (0 : ℝ) L, g.inner (γ t) (W t) (W t) = 1)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) L,
      g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) = 1)
    (horth : ∀ t ∈ Icc (0 : ℝ) L, g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (W t) = 0)
    (hWL : (W L : E) = (mfderiv I I F (γ 0) (W 0) : E)) :
    ∃ f : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f (univ ×ˢ Ioo (-δ) (L + δ)) ∧
      (fun t => f (0, t)) = γ ∧ (∀ s, f (s, L) = F (f (s, 0))) ∧
      deriv (deriv (fun s => curveEnergy (I := I) g (fun t => f (s, t)) 0 L)) 0 < 0 := by
  obtain ⟨f, hf, hc, ht, hv, hrad⟩ :=
    exists_twisted_variation_of_field g F hF γ W isOpen_Ioo hW L htw hWL
  have hc' : (fun t => f (0, t)) = γ := funext hc
  refine ⟨f, hf, hc', ht, ?_⟩
  have hparf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      covDerivAlong (I := I) g (fun u => f (0, u))
        (centralVariationField (I := I) (Function.curry f)) t = 0 := by
    have hh := Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve g (t := t)
      (centralVariationField (I := I) (Function.curry f)) W
      (Filter.Eventually.of_forall hc) (Filter.Eventually.of_forall hv)
    exact hh.trans (hpar t ht)
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      0 < centralCurvatureDensity (I := I) g (Function.curry f) t := by
    have ho : g.inner (γ t) (W t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) = 0 :=
      (g.symm _ _ _).trans (horth t ht)
    have hh := riemann_contraction_pos_of_orthonormal g hsec (γ t) (W t)
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (hunit t ht) (hspeed t ht) ho
    unfold centralCurvatureDensity centralVariationField centralVelocity
    dsimp only [Function.curry]
    erw [hc', hc, hv]
    exact hh
  apply secondVariation_curveEnergy_neg_of_parallel_geodesicEndpoints_local g f hL
    (isOpen_univ.prod isOpen_Ioo) (fun p hp => ⟨mem_univ _, ?_⟩) hf
    (by rw [hc']; exact hg) ((hrad 0).isGeodesicOn univ 0 (mem_univ _))
    ((hrad L).isGeodesicOn univ 0 (mem_univ _)) hparf hpos
  constructor <;> linarith [hp.2.1, hp.2.2]

end DifferentialGeometry.Geometry.Comparison.Variation
end
end
