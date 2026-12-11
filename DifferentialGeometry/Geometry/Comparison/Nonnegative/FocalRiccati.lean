module

public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Velocity
public import DifferentialGeometry.Geometry.Comparison.Nonnegative.RauchParallel
public import DifferentialGeometry.Geometry.Comparison.Variation.GeodesicVariationJacobi
public import DifferentialGeometry.Geometry.Comparison.Variation.Field.Smoothness

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Comparison.Nonnegative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [ConnectedSpace M] [FiniteDimensional ℝ E] in
theorem arcLength_le_of_speed_le (g : SmoothRiemannianMetric I M) {η : ℝ → M}
    {a b : ℝ} (hab : a ≤ b)
    (hspeed : ∀ t ∈ Icc a b,
      g.inner (η t) (mfderiv 𝓘(ℝ, ℝ) I η t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I η t (1 : ℝ)) ≤ 1) :
    Variation.Curve.arcLength (I := I) g η a b ≤ b - a := by
  classical
  set F : ℝ → ℝ := fun t =>
    Real.sqrt (g.inner (η t) (mfderiv 𝓘(ℝ, ℝ) I η t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I η t (1 : ℝ))) with hF
  have hle : ∀ t ∈ Icc a b, F t ≤ 1 := by
    intro t ht
    calc F t ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hspeed t ht)
      _ = 1 := Real.sqrt_one
  have harc : Variation.Curve.arcLength (I := I) g η a b = ∫ t in a..b, F t := rfl
  rw [harc]
  by_cases hint : IntervalIntegrable F MeasureTheory.volume a b
  · calc (∫ t in a..b, F t) ≤ ∫ _t in a..b, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hab hint intervalIntegrable_const hle
      _ = b - a := by simp
  · rw [intervalIntegral.integral_undef hint]
    linarith

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [ConnectedSpace M] in
theorem parallelShift_eq_intrinsicGeodesic (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (y : M) (u : TangentSpace I y)
    (ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t))
    (t : ℝ) :
    (fun h : ℝ => parallelShift (I := I) g hEnorm y u ξ h t)
      = intrinsicGeodesic (I := I) g hEnorm
          (intrinsicGeodesic (I := I) g hEnorm y u t) (ξ t) := by
  funext h
  rw [parallelShift, expMapIntrinsic_def]
  exact intrinsicGeodesic_smul (I := I) g hEnorm _ (ξ t) h

omit [ConnectedSpace M] in
theorem parallelShift_isGeodesic (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (y : M) (u : TangentSpace I y)
    (ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t))
    (t : ℝ) :
    Geodesic.Equation.IsGeodesic (I := I) g
      (fun h : ℝ => parallelShift (I := I) g hEnorm y u ξ h t) := by
  rw [parallelShift_eq_intrinsicGeodesic (I := I) g hEnorm y u ξ t]
  exact intrinsicGeodesic_isGeodesic (I := I) g hEnorm _ (ξ t)

omit [ConnectedSpace M] in
theorem parallelShift_transverse_velocity_zero (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (y : M) (u : TangentSpace I y)
    (ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t))
    (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) I (fun h : ℝ => parallelShift (I := I) g hEnorm y u ξ h t)
      0 (1 : ℝ) : E) = (ξ t : E) := by
  rw [parallelShift_eq_intrinsicGeodesic (I := I) g hEnorm y u ξ t]
  exact intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm _ (ξ t)

omit [ConnectedSpace M] in
theorem exists_smooth_eq_of_isParallelPerpUnitField
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (y : M) (u : TangentSpace I y)
    (ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t))
    {L : ℝ} (hL : 0 < L)
    (hξ : IsParallelPerpUnitField (I := I) g hEnorm y u ξ L) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ V : ∀ t : ℝ,
        TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t),
      (∀ t ∈ Icc (0 : ℝ) L, V t = ξ t) ∧
      (∀ t ∈ Ioo (-δ) (L + δ), covDerivAlong (I := I) g
        (intrinsicGeodesic (I := I) g hEnorm y u) V t = 0) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (intrinsicGeodesic (I := I) g hEnorm y u t) (V t))
        (Ioo (-δ) (L + δ)) := by
  classical
  have hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (intrinsicGeodesic (I := I) g hEnorm y u) :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm y u
  have hsm2 : ContMDiff 𝓘(ℝ, ℝ) I ((2 : ℕ) : ℕ∞)
      (intrinsicGeodesic (I := I) g hEnorm y u) :=
    hsm.of_le (by exact_mod_cast le_top)
  obtain ⟨δ, hδ, V, hV0, hVdiff, hVpar, hVsmooth⟩ :=
    Connection.ParallelTransport.Construction.parallelTransport_section_contMDiffOn_Ioo (I := I) g
      (intrinsicGeodesic (I := I) g hEnorm y u) hsm hL (ξ 0)
  have hsub : Icc (0 : ℝ) L ⊆ Ioo (-δ) (L + δ) := fun t ht =>
    ⟨by linarith [ht.1, hδ], by linarith [ht.2, hδ]⟩
  refine ⟨δ, hδ, V, ?_, hVpar, hVsmooth⟩
  exact Connection.ParallelTransport.Construction.parallel_transport_unique_of_eq_at_point (I := I) g
    (intrinsicGeodesic (I := I) g hEnorm y u) (N := 2) le_rfl hsm2
    V ξ (fun t ht => hVdiff t (hsub ht)) hξ.differentiableAt
    (fun t ht => hVpar t (hsub ht)) hξ.parallel ⟨le_rfl, hL.le⟩ hV0

omit [ConnectedSpace M] in
theorem isJacobiAlong_parallelShift_velocity (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (y : M) (u : TangentSpace I y)
    (ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t))
    (hsm : IsSmoothVariation (I := I)
      (fun t h : ℝ => parallelShift (I := I) g hEnorm y u ξ h t))
    (t₀ : ℝ) :
    Variation.Jacobi.IsJacobiAlong (I := I) g
      (fun h : ℝ => parallelShift (I := I) g hEnorm y u ξ h t₀)
      (fun h : ℝ => mfderiv 𝓘(ℝ, ℝ) I
        (fun r : ℝ => parallelShift (I := I) g hEnorm y u ξ h r) t₀ (1 : ℝ)) :=
  Variation.isJacobiAlong_varFst_of_isGeodesic_at (I := I) g
    (fun t h : ℝ => parallelShift (I := I) g hEnorm y u ξ h t) hsm
    (fun a => parallelShift_isGeodesic (I := I) g hEnorm y u ξ a) t₀

omit [ConnectedSpace M] in
theorem inner_velocity_intrinsicGeodesic (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (y : M) (u : TangentSpace I y)
    (hu : g.inner y u u = 1) (t : ℝ) :
    g.inner (intrinsicGeodesic (I := I) g hEnorm y u t)
        (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic (I := I) g hEnorm y u) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic (I := I) g hEnorm y u) t (1 : ℝ))
      = 1 := by
  have hC1 : ContMDiff 𝓘(ℝ, ℝ) I 1 (intrinsicGeodesic (I := I) g hEnorm y u) :=
    (intrinsicGeodesic_contMDiff (I := I) g hEnorm y u).of_le
      (by exact_mod_cast le_top)
  have hzero : intrinsicGeodesic (I := I) g hEnorm y u 0 = y :=
    intrinsicGeodesic_zero (I := I) g hEnorm y u
  have hvel : (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic (I := I) g hEnorm y u) 0
      (1 : ℝ) : E) = (u : E) :=
    intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm y u
  have key : g.inner (intrinsicGeodesic (I := I) g hEnorm y u 0)
      (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic (I := I) g hEnorm y u) 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic (I := I) g hEnorm y u) 0 (1 : ℝ))
      = 1 := by
    rw [hvel]
    have hpt : g.inner (intrinsicGeodesic (I := I) g hEnorm y u 0)
        (show TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u 0) from u)
        (show TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u 0) from u)
        = g.inner y u u := by rw [hzero]
    rw [hpt, hu]
  exact (DifferentialGeometry.Geometry.Comparison.HopfRinow.geodesic_speed_constant
    (I := I) g (intrinsicGeodesic_isGeodesic (I := I) g hEnorm y u) hC1 t 0).trans key

omit [ConnectedSpace M] in
theorem parallelShift_velocity_zero (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (y : M) (u : TangentSpace I y)
    (ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t))
    (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) I
        (fun r : ℝ => parallelShift (I := I) g hEnorm y u ξ 0 r) t (1 : ℝ) : E)
      = (mfderiv 𝓘(ℝ, ℝ) I
        (intrinsicGeodesic (I := I) g hEnorm y u) t (1 : ℝ) : E) :=
  congrArg (fun c : ℝ → M => (mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ) : E))
    (funext (parallelShift_zero (I := I) g hEnorm y u ξ))

omit [ConnectedSpace M] in
theorem inner_parallelShift_velocity_zero (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (y : M) (u : TangentSpace I y)
    (hu : g.inner y u u = 1)
    (ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t))
    (t : ℝ) :
    g.inner (parallelShift (I := I) g hEnorm y u ξ 0 t)
        (mfderiv 𝓘(ℝ, ℝ) I
          (fun r : ℝ => parallelShift (I := I) g hEnorm y u ξ 0 r) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I
          (fun r : ℝ => parallelShift (I := I) g hEnorm y u ξ 0 r) t (1 : ℝ))
      = 1 := by
  have hcongr := congrArg
    (fun c : ℝ → M => g.inner (c t) (mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)))
    (funext (parallelShift_zero (I := I) g hEnorm y u ξ))
  refine hcongr.trans ?_
  exact inner_velocity_intrinsicGeodesic (I := I) g hEnorm y u hu t

omit [ConnectedSpace M] in
theorem covDerivAlong_parallelShift_velocity_zero (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (y : M) (u : TangentSpace I y)
    (ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t))
    (hsm : IsSmoothVariation (I := I)
      (fun t h : ℝ => parallelShift (I := I) g hEnorm y u ξ h t))
    {L : ℝ} (hξ : IsParallelPerpUnitField (I := I) g hEnorm y u ξ L)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) L) :
    covDerivAlong (I := I) g
        (fun h : ℝ => parallelShift (I := I) g hEnorm y u ξ h t₀)
        (fun h : ℝ => mfderiv 𝓘(ℝ, ℝ) I
          (fun r : ℝ => parallelShift (I := I) g hEnorm y u ξ h r) t₀ (1 : ℝ)) 0
      = 0 := by
  classical
  have hsymm := Variation.covDerivAlong_varFst_eq_covDerivAlong_varSnd (I := I) g
    (fun t h : ℝ => parallelShift (I := I) g hEnorm y u ξ h t) hsm t₀ 0
  simp only [Variation.Covariant.TwoParameterFields.covSnd, Variation.Covariant.TwoParameterFields.covFst, Variation.Covariant.TwoParameterFields.varFst, Variation.Covariant.TwoParameterFields.varSnd] at hsymm
  rw [hsymm]
  have hcong := Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g
    (γ := fun r : ℝ => parallelShift (I := I) g hEnorm y u ξ 0 r)
    (γ' := intrinsicGeodesic (I := I) g hEnorm y u)
    (fun r : ℝ => mfderiv 𝓘(ℝ, ℝ) I
      (fun v : ℝ => parallelShift (I := I) g hEnorm y u ξ v r) 0 (1 : ℝ)) ξ
    (t := t₀)
    (Filter.Eventually.of_forall (parallelShift_zero (I := I) g hEnorm y u ξ))
    (Filter.Eventually.of_forall
      (parallelShift_transverse_velocity_zero (I := I) g hEnorm y u ξ))
  have hzero : (covDerivAlong (I := I) g
      (intrinsicGeodesic (I := I) g hEnorm y u) ξ t₀ : E) = (0 : E) := by
    rw [hξ.parallel t₀ ht₀]
    rfl
  exact hcong.trans hzero

def HasParallelVariationSpeedBound (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) : Prop :=
  ∀ (x : M) (L : ℝ), 0 < L → ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : M, dist x y < ρ →
    ∀ u : TangentSpace I y, g.inner y u u = 1 →
      ∀ ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t),
        IsParallelPerpUnitField (I := I) g hEnorm y u ξ L →
        ∀ h : ℝ, 0 ≤ h → h < ρ →
          ContMDiffOn 𝓘(ℝ, ℝ) I 1
              (parallelShift (I := I) g hEnorm y u ξ h) (Icc 0 L) ∧
            ∀ t ∈ Icc (0 : ℝ) L,
              g.inner (parallelShift (I := I) g hEnorm y u ξ h t)
                  (mfderiv 𝓘(ℝ, ℝ) I
                    (parallelShift (I := I) g hEnorm y u ξ h) t (1 : ℝ))
                  (mfderiv 𝓘(ℝ, ℝ) I
                    (parallelShift (I := I) g hEnorm y u ξ h) t (1 : ℝ)) ≤ 1

def HasParallelVariationC1 (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) : Prop :=
  ∀ (x : M) (L : ℝ), 0 < L → ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : M, dist x y < ρ →
    ∀ u : TangentSpace I y, g.inner y u u = 1 →
      ∀ ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t),
        IsParallelPerpUnitField (I := I) g hEnorm y u ξ L →
        ∀ h : ℝ, 0 ≤ h → h < ρ →
          ContMDiffOn 𝓘(ℝ, ℝ) I 1
            (parallelShift (I := I) g hEnorm y u ξ h) (Icc 0 L)

def HasParallelVariationFocalBound (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) : Prop :=
  ∀ (x : M) (L : ℝ), 0 < L → ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : M, dist x y < ρ →
    ∀ u : TangentSpace I y, g.inner y u u = 1 →
      ∀ ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t),
        IsParallelPerpUnitField (I := I) g hEnorm y u ξ L →
        ∀ h : ℝ, 0 ≤ h → h < ρ → ∀ t ∈ Icc (0 : ℝ) L,
          g.inner (parallelShift (I := I) g hEnorm y u ξ h t)
              (mfderiv 𝓘(ℝ, ℝ) I
                (parallelShift (I := I) g hEnorm y u ξ h) t (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I
                (parallelShift (I := I) g hEnorm y u ξ h) t (1 : ℝ))
            ≤ g.inner (parallelShift (I := I) g hEnorm y u ξ 0 t)
              (mfderiv 𝓘(ℝ, ℝ) I
                (fun r : ℝ => parallelShift (I := I) g hEnorm y u ξ 0 r) t (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I
                (fun r : ℝ => parallelShift (I := I) g hEnorm y u ξ 0 r) t (1 : ℝ))

omit [ConnectedSpace M] in
theorem hasParallelVariationSpeedBound_of_focalBound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hC1 : HasParallelVariationC1 (I := I) g hEnorm)
    (hfocal : HasParallelVariationFocalBound (I := I) g hEnorm) :
    HasParallelVariationSpeedBound (I := I) g hEnorm := by
  intro x L hL
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := hC1 x L hL
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := hfocal x L hL
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun y hy u hu ξ hξ h hh0 hhρ => ?_⟩
  have hy₁ : dist x y < ρ₁ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy₂ : dist x y < ρ₂ := lt_of_lt_of_le hy (min_le_right _ _)
  have hh₁ : h < ρ₁ := lt_of_lt_of_le hhρ (min_le_left _ _)
  have hh₂ : h < ρ₂ := lt_of_lt_of_le hhρ (min_le_right _ _)
  refine ⟨hb₁ y hy₁ u hu ξ hξ h hh0 hh₁, fun t ht => ?_⟩
  exact le_of_le_of_eq (hb₂ y hy₂ u hu ξ hξ h hh0 hh₂ t ht)
    (inner_parallelShift_velocity_zero (I := I) g hEnorm y u hu ξ t)

omit [ConnectedSpace M] in
theorem hasParallelVariationLengthBound_of_speedBound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hspeed : HasParallelVariationSpeedBound (I := I) g hEnorm) :
    HasParallelVariationLengthBound (I := I) g hEnorm := by
  intro x L hL
  obtain ⟨ρ, hρ, hbound⟩ := hspeed x L hL
  refine ⟨ρ, hρ, fun y hy u hu ξ hξ h hh0 hhρ => ?_⟩
  obtain ⟨hsmooth, hpt⟩ := hbound y hy u hu ξ hξ h hh0 hhρ
  refine ⟨hsmooth, fun t₁ ht₁ t₂ ht₂ hle => ?_⟩
  refine arcLength_le_of_speed_le (I := I) g hle (fun t ht => ?_)
  exact hpt t ⟨le_trans ht₁.1 ht.1, le_trans ht.2 ht₂.2⟩

omit [ConnectedSpace M] in
theorem hasParallelShiftBound_of_speedBound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hspeed : HasParallelVariationSpeedBound (I := I) g hEnorm) :
    HasParallelShiftBound (I := I) g hEnorm :=
  hasParallelShiftBound_of_lengthBound (I := I) g hEnorm
    (hasParallelVariationLengthBound_of_speedBound (I := I) g hEnorm hspeed)

omit [ConnectedSpace M] in
theorem hasParallelVariationLengthBound_of_focalBound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hC1 : HasParallelVariationC1 (I := I) g hEnorm)
    (hfocal : HasParallelVariationFocalBound (I := I) g hEnorm) :
    HasParallelVariationLengthBound (I := I) g hEnorm :=
  hasParallelVariationLengthBound_of_speedBound (I := I) g hEnorm
    (hasParallelVariationSpeedBound_of_focalBound (I := I) g hEnorm hC1 hfocal)

omit [ConnectedSpace M] in
theorem hasParallelShiftBound_of_focalBound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hC1 : HasParallelVariationC1 (I := I) g hEnorm)
    (hfocal : HasParallelVariationFocalBound (I := I) g hEnorm) :
    HasParallelShiftBound (I := I) g hEnorm :=
  hasParallelShiftBound_of_lengthBound (I := I) g hEnorm
    (hasParallelVariationLengthBound_of_focalBound (I := I) g hEnorm hC1 hfocal)

end DifferentialGeometry.Geometry.Comparison.Nonnegative

end
end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Comparison.Nonnegative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem contMDiffWithinAt_smul_section
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {b : P → M} (v : ∀ p : P, TangentSpace I (b p)) (f : P → ℝ)
    {s : Set P} {p₀ : P} {n : WithTop ℕ∞}
    (hf : ContMDiffWithinAt IP 𝓘(ℝ, ℝ) n f s p₀)
    (hv : ContMDiffWithinAt IP I.tangent n
      (fun p : P => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (b p) (v p)) s p₀) :
    ContMDiffWithinAt IP I.tangent n
      (fun p : P => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (b p) (f p • v p)) s p₀ := by
  classical
  rw [contMDiffWithinAt_totalSpace_iff] at hv ⊢
  refine ⟨hv.1, ?_⟩
  have hmem₀ : b p₀ ∈ (trivializationAt E (TangentSpace I) (b p₀)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' (b p₀)
  have hbase : ∀ᶠ p in 𝓝[s] p₀,
      b p ∈ (trivializationAt E (TangentSpace I) (b p₀)).baseSet :=
    hv.1.continuousWithinAt.preimage_mem_nhdsWithin
      ((trivializationAt E (TangentSpace I) (b p₀)).open_baseSet.mem_nhds hmem₀)
  refine (hf.smul hv.2).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hbase] with p hp
    exact ((trivializationAt E (TangentSpace I) (b p₀)).linear ℝ hp).map_smul
      (f p) (v p)
  · exact ((trivializationAt E (TangentSpace I) (b p₀)).linear ℝ hmem₀).map_smul
      (f p₀) (v p₀)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem contMDiffOn_smul_section
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {b : P → M} (v : ∀ p : P, TangentSpace I (b p)) (f : P → ℝ)
    {s : Set P} {n : WithTop ℕ∞}
    (hf : ContMDiffOn IP 𝓘(ℝ, ℝ) n f s)
    (hv : ContMDiffOn IP I.tangent n
      (fun p : P => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (b p) (v p)) s) :
    ContMDiffOn IP I.tangent n
      (fun p : P => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (b p) (f p • v p)) s :=
  fun p₀ hp₀ =>
    contMDiffWithinAt_smul_section (I := I) v f (hf p₀ hp₀) (hv p₀ hp₀)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem contMDiff_smul_section
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {b : P → M} (v : ∀ p : P, TangentSpace I (b p)) (f : P → ℝ)
    {n : WithTop ℕ∞}
    (hf : ContMDiff IP 𝓘(ℝ, ℝ) n f)
    (hv : ContMDiff IP I.tangent n
      (fun p : P => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (b p) (v p))) :
    ContMDiff IP I.tangent n
      (fun p : P => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (b p) (f p • v p)) := by
  rw [← contMDiffOn_univ] at hf hv ⊢
  exact contMDiffOn_smul_section (I := I) v f hf hv

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem differentiableAt_chartRepAt_of_contMDiff (γ : ℝ → M)
    (V : ∀ t : ℝ, TangentSpace I (γ t))
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (γ t) (V t))) (t : ℝ) :
    DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t := by
  have hsplit := Bundle.contMDiffAt_totalSpace_iff.mp (hV t)
  have hnbd : ∀ᶠ s in 𝓝 t,
      γ s ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet :=
    hsplit.1.continuousAt.preimage_mem_nhds
      ((Trivialization.open_baseSet _).mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
  have heq : chartRepAt (I := I) γ V t =ᶠ[𝓝 t]
      (fun s : ℝ => (trivializationAt E (TangentSpace I) (γ t)
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ s) (V s))).2) := by
    filter_upwards [hnbd] with s hs
    change (trivializationAt E (TangentSpace I) (γ t)).linearMapAt ℝ (γ s) (V s) = _
    rw [Trivialization.coe_linearMapAt_of_mem _ hs]
  exact ((contMDiffAt_iff_contDiffAt.mp hsplit.2).differentiableAt
    (by simp)).congr_of_eventuallyEq heq

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [ConnectedSpace M] in
theorem contMDiffOn_parallelShift (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (y : M) (u : TangentSpace I y)
    (ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t))
    {L : ℝ} (hL : 0 < L)
    (hξ : IsParallelPerpUnitField (I := I) g hEnorm y u ξ L) (h : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞
      (parallelShift (I := I) g hEnorm y u ξ h) (Icc 0 L) := by
  classical
  obtain ⟨δ, hδ, V, hVeq, -, hVsmooth⟩ :=
    exists_smooth_eq_of_isParallelPerpUnitField (I := I) g hEnorm y u ξ hL hξ
  have hsub : Icc (0 : ℝ) L ⊆ Ioo (-δ) (L + δ) := fun t ht =>
    ⟨by linarith [ht.1, hδ], by linarith [ht.2, hδ]⟩
  have hscaled : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (intrinsicGeodesic (I := I) g hEnorm y u t) (h • V t)) (Icc 0 L) :=
    (contMDiffOn_smul_section (I := I) V (fun _ : ℝ => h) contMDiffOn_const
      hVsmooth).mono hsub
  have hexp : ContMDiffOn 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => expMapIntrinsic (I := I) g hEnorm
        (intrinsicGeodesic (I := I) g hEnorm y u t) (h • V t)) (Icc 0 L) :=
    (Exponential.Intrinsic.intrinsicExp_smooth (I := I) g hEnorm).comp_contMDiffOn hscaled
  refine hexp.congr (fun t ht => ?_)
  rw [parallelShift, hVeq t ht]

omit [ConnectedSpace M] in
theorem hasParallelVariationC1 (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) :
    HasParallelVariationC1 (I := I) g hEnorm := by
  intro _ L hL
  refine ⟨1, one_pos, fun y _ u _ ξ hξ h _ _ => ?_⟩
  exact (contMDiffOn_parallelShift (I := I) g hEnorm y u ξ hL hξ h).of_le
    (by exact_mod_cast le_top)

omit [ConnectedSpace M] in
theorem exists_smooth_isParallelPerpUnitField (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (y : M) (u : TangentSpace I y)
    (ξ : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t))
    {L : ℝ} (hL : 0 < L)
    (hξ : IsParallelPerpUnitField (I := I) g hEnorm y u ξ L) :
    ∃ W : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t),
      (∀ t ∈ Icc (0 : ℝ) L, W t = ξ t) ∧
      IsParallelPerpUnitField (I := I) g hEnorm y u W L ∧
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (intrinsicGeodesic (I := I) g hEnorm y u t) (W t)) := by
  classical
  obtain ⟨δ, hδ, V, hVeq, hVpar, hVsmooth⟩ :=
    exists_smooth_eq_of_isParallelPerpUnitField (I := I) g hEnorm y u ξ hL hξ
  set bump : ContDiffBump (L / 2 : ℝ) :=
    { rIn := L / 2 + δ / 4
      rOut := L / 2 + δ / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith } with hbump
  set χ : ℝ → ℝ := fun t => bump t with hχdef
  set W : ∀ t : ℝ,
      TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t) :=
    fun t => χ t • V t with hWdef
  have hχsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ χ :=
    contMDiff_iff_contDiff.mpr bump.contDiff
  have hrIn : bump.rIn = L / 2 + δ / 4 := rfl
  have hrOut : bump.rOut = L / 2 + δ / 2 := rfl
  have hone : ∀ t ∈ Ioo (-(δ / 4)) (L + δ / 4), χ t = 1 := by
    intro t ht
    refine bump.one_of_mem_closedBall ?_
    rw [mem_closedBall, Real.dist_eq, abs_le, hrIn]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIccsub : Icc (0 : ℝ) L ⊆ Ioo (-(δ / 4)) (L + δ / 4) := fun t ht =>
    ⟨by linarith [ht.1, hδ], by linarith [ht.2, hδ]⟩
  have hWV : ∀ t ∈ Ioo (-(δ / 4)) (L + δ / 4), W t = V t := by
    intro t ht
    simp only [hWdef, hone t ht, one_smul]
  have hWnhds : ∀ t ∈ Icc (0 : ℝ) L, ∀ᶠ s in 𝓝 t, W s = V s := by
    intro t ht
    filter_upwards [isOpen_Ioo.mem_nhds (hIccsub ht)] with s hs
    exact hWV s hs
  have hWξ : ∀ t ∈ Icc (0 : ℝ) L, W t = ξ t := by
    intro t ht
    rw [hWV t (hIccsub ht), hVeq t ht]
  have hτsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (intrinsicGeodesic (I := I) g hEnorm y u) :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm y u
  have hWsm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (intrinsicGeodesic (I := I) g hEnorm y u t) (W t)) := by
    intro t₀
    by_cases ht₀ : t₀ ∈ Ioo (-δ) (L + δ)
    · exact (contMDiffOn_smul_section (I := I) V χ hχsm.contMDiffOn
        hVsmooth).contMDiffAt (isOpen_Ioo.mem_nhds ht₀)
    · have hzero : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (intrinsicGeodesic (I := I) g hEnorm y u t)
            (0 : TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t))) t₀ :=
        ((Bundle.contMDiff_zeroSection ℝ
          (TangentSpace I (M := M))).comp hτsm).contMDiffAt
      refine hzero.congr_of_eventuallyEq ?_
      have hfar : ∀ᶠ t in 𝓝 t₀, bump.rOut ≤ dist t (L / 2) := by
        rcases not_and_or.1 ht₀ with hlt | hlt
        · have hle : t₀ ≤ -δ := le_of_not_gt hlt
          filter_upwards [Iio_mem_nhds (show t₀ < -(δ / 2) from by linarith)] with t ht
          have hlt' : t < -(δ / 2) := ht
          rw [Real.dist_eq, abs_of_nonpos (by linarith), hrOut]
          linarith
        · have hle : L + δ ≤ t₀ := le_of_not_gt hlt
          filter_upwards [Ioi_mem_nhds (show L + δ / 2 < t₀ from by linarith)] with t ht
          have hlt' : L + δ / 2 < t := ht
          rw [Real.dist_eq, abs_of_nonneg (by linarith), hrOut]
          linarith
      filter_upwards [hfar] with t ht
      have : χ t = 0 := bump.zero_of_le_dist ht
      rw [hWdef]
      simp only [this, zero_smul]
  refine ⟨W, hWξ, ⟨fun t _ => differentiableAt_chartRepAt_of_contMDiff (I := I) _
    W hWsm t, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩, hWsm⟩
  · rw [Connection.ParallelTransport.Construction.covDerivAlong_congr_of_eventuallyEq (I := I) g _ (hWnhds t ht)]
    exact hVpar t ⟨by linarith [ht.1, hδ], by linarith [ht.2, hδ]⟩
  · rw [hWξ t ht]; exact hξ.unit t ht
  · rw [hWξ t ht]; exact hξ.perp t ht

omit [ConnectedSpace M] in
theorem contMDiff_parallelShift (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (y : M) (u : TangentSpace I y)
    (W : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (intrinsicGeodesic (I := I) g hEnorm y u t) (W t))) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : ℝ × ℝ => parallelShift (I := I) g hEnorm y u W p.2 p.1) := by
  have hpair : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I.tangent ∞
      (fun p : ℝ × ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (intrinsicGeodesic (I := I) g hEnorm y u p.1) (p.2 • W p.1)) :=
    contMDiff_smul_section (I := I) (fun p : ℝ × ℝ => W p.1)
      (fun p : ℝ × ℝ => p.2) contMDiff_snd (hW.comp contMDiff_fst)
  exact (Exponential.Intrinsic.intrinsicExp_smooth (I := I) g hEnorm).comp hpair

omit [ConnectedSpace M] in
theorem isSmoothVariation_parallelShift (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (y : M) (u : TangentSpace I y)
    (W : ∀ t : ℝ, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm y u t))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (intrinsicGeodesic (I := I) g hEnorm y u t) (W t))) :
    IsSmoothVariation (I := I)
      (fun t h : ℝ => parallelShift (I := I) g hEnorm y u W h t) :=
  (contMDiff_parallelShift (I := I) g hEnorm y u W hW).of_le ENat.LEInfty.out

end DifferentialGeometry.Geometry.Comparison.Nonnegative

end
end


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace DifferentialGeometry.Geometry.Comparison.Nonnegative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

def HasFocalJacobiBound (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) : Prop :=
  ∀ (x : M) (r : ℝ), ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (z : M) (w : TangentSpace I z), dist x z ≤ r → g.inner z w w = 1 →
      ∀ σ : ℝ → M, σ = intrinsicGeodesic (I := I) g hEnorm z w →
        ∀ J : ∀ h : ℝ, TangentSpace I (σ h),
          ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
            (fun s : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
              (σ s) (J s)) →
          Variation.Jacobi.IsJacobiAlong (I := I) g σ J →
          covDerivAlong (I := I) g σ J 0 = 0 →
          g.inner (σ 0) (J 0) (mfderiv 𝓘(ℝ, ℝ) I σ 0 (1 : ℝ)) = 0 →
          ∀ h : ℝ, 0 ≤ h → h < ρ →
            g.inner (σ h) (J h) (J h) ≤ g.inner (σ 0) (J 0) (J 0)

omit [ConnectedSpace M] in
theorem dist_intrinsicGeodesic_le (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (y : M) (u : TangentSpace I y)
    (hu : g.inner y u u = 1) {t : ℝ} (ht : 0 ≤ t) :
    dist y (intrinsicGeodesic (I := I) g hEnorm y u t) ≤ t := by
  have hC1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1
      (intrinsicGeodesic (I := I) g hEnorm y u) (Icc 0 t) :=
    ((intrinsicGeodesic_contMDiff (I := I) g hEnorm y u).of_le
      (by exact_mod_cast le_top)).contMDiffOn
  have h1 := dist_le_arcLength (I := I) g hEnorm ht hC1
  have h2 := arcLength_le_of_speed_le (I := I) g ht
    (fun s _ => le_of_eq (inner_velocity_intrinsicGeodesic (I := I) g hEnorm y u hu s))
  rw [intrinsicGeodesic_zero (I := I) g hEnorm y u] at h1
  linarith

omit [ConnectedSpace M] in
theorem hasParallelVariationFocalBound_of_focalJacobiBound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hfocal : HasFocalJacobiBound (I := I) g hEnorm) :
    HasParallelVariationFocalBound (I := I) g hEnorm := by
  classical
  intro x L hL
  obtain ⟨ρ₀, hρ₀, hb⟩ := hfocal x (L + 1)
  refine ⟨min ρ₀ 1, lt_min hρ₀ one_pos, fun y hy u hu ξ hξ h hh0 hhρ t ht => ?_⟩
  obtain ⟨W, hWξ, hWpar, hWsm⟩ :=
    exists_smooth_isParallelPerpUnitField (I := I) g hEnorm y u ξ hL hξ
  have hsm : IsSmoothVariation (I := I)
      (fun s r : ℝ => parallelShift (I := I) g hEnorm y u W r s) :=
    isSmoothVariation_parallelShift (I := I) g hEnorm y u W hWsm
  have hσeq : (fun r : ℝ => parallelShift (I := I) g hEnorm y u W r t)
      = intrinsicGeodesic (I := I) g hEnorm
          (intrinsicGeodesic (I := I) g hEnorm y u t) (W t) :=
    parallelShift_eq_intrinsicGeodesic (I := I) g hEnorm y u W t
  have hbase0 : parallelShift (I := I) g hEnorm y u W 0 t
      = intrinsicGeodesic (I := I) g hEnorm y u t :=
    parallelShift_zero (I := I) g hEnorm y u W t
  have hdist : dist x (intrinsicGeodesic (I := I) g hEnorm y u t) ≤ L + 1 := by
    have h1 := dist_intrinsicGeodesic_le (I := I) g hEnorm y u hu ht.1
    have h2 : dist x y < 1 := lt_of_lt_of_le hy (min_le_right _ _)
    have h3 := dist_triangle x y (intrinsicGeodesic (I := I) g hEnorm y u t)
    linarith [ht.2]
  have hvel0 : (mfderiv 𝓘(ℝ, ℝ) I
      (fun r : ℝ => parallelShift (I := I) g hEnorm y u W 0 r) t (1 : ℝ) : E)
      = (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic (I := I) g hEnorm y u) t (1 : ℝ) : E) :=
    parallelShift_velocity_zero (I := I) g hEnorm y u W t
  have htrans : (mfderiv 𝓘(ℝ, ℝ) I
      (fun r : ℝ => parallelShift (I := I) g hEnorm y u W r t) 0 (1 : ℝ) : E)
      = (W t : E) :=
    parallelShift_transverse_velocity_zero (I := I) g hEnorm y u W t
  have hperp : g.inner (parallelShift (I := I) g hEnorm y u W 0 t)
      (mfderiv 𝓘(ℝ, ℝ) I
        (fun r : ℝ => parallelShift (I := I) g hEnorm y u W 0 r) t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I
        (fun r : ℝ => parallelShift (I := I) g hEnorm y u W r t) 0 (1 : ℝ)) = 0 := by
    rw [hvel0, htrans, hbase0]
    rw [g.symm (intrinsicGeodesic (I := I) g hEnorm y u t)]
    exact hWpar.perp t ht
  have hshift : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : ℝ × ℝ =>
        parallelShift (I := I) g hEnorm y u W p.2 (t + p.1)) :=
    (contMDiff_parallelShift (I := I) g hEnorm y u W hWsm).comp
      ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)
  have hfield : ∀ v : ℝ,
      mfderiv 𝓘(ℝ, ℝ) I
          (fun s : ℝ => parallelShift (I := I) g hEnorm y u W v (t + s)) 0 (1 : ℝ)
        = mfderiv 𝓘(ℝ, ℝ) I
          (fun r : ℝ => parallelShift (I := I) g hEnorm y u W v r) t (1 : ℝ) :=
    fun v => Variation.Covariant.varFst_shift (I := I)
      (fun s r : ℝ => parallelShift (I := I) g hEnorm y u W r s) hsm t v
  have hJsm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r : ℝ => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (parallelShift (I := I) g hEnorm y u W r t)
        (mfderiv 𝓘(ℝ, ℝ) I
          (fun s : ℝ => parallelShift (I := I) g hEnorm y u W r s) t (1 : ℝ))) := by
    intro v
    have hvar := Variation.Field.varField_smoothAt (I := I)
      (fun a b : ℝ => parallelShift (I := I) g hEnorm y u W b (t + a))
      (hshift.contMDiffAt (x := ((0 : ℝ), v)))
    refine hvar.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun b => ?_))
    refine TotalSpace.ext ?_ ?_
    · exact congrArg (parallelShift (I := I) g hEnorm y u W b) (add_zero t).symm
    · exact heq_of_eq (hfield b).symm
  have hcmp := hb (intrinsicGeodesic (I := I) g hEnorm y u t) (W t) hdist
    (hWpar.unit t ht) (fun r : ℝ => parallelShift (I := I) g hEnorm y u W r t) hσeq
    (fun r : ℝ => mfderiv 𝓘(ℝ, ℝ) I
      (fun s : ℝ => parallelShift (I := I) g hEnorm y u W r s) t (1 : ℝ))
    hJsm
    (isJacobiAlong_parallelShift_velocity (I := I) g hEnorm y u W hsm t)
    (covDerivAlong_parallelShift_velocity_zero (I := I) g hEnorm y u W hsm hWpar ht)
    hperp h hh0 (lt_of_lt_of_le hhρ (min_le_left _ _))
  rw [inner_parallelShift_velocity_zero (I := I) g hEnorm y u hu W t] at hcmp
  rw [inner_parallelShift_velocity_zero (I := I) g hEnorm y u hu ξ t]
  have hagree : ∀ r ∈ Icc (0 : ℝ) L,
      parallelShift (I := I) g hEnorm y u ξ h r
        = parallelShift (I := I) g hEnorm y u W h r := by
    intro r hr
    rw [parallelShift, parallelShift, hWξ r hr]
  by_cases hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I
      (parallelShift (I := I) g hEnorm y u ξ h) t
  · have hslice : ContMDiff 𝓘(ℝ, ℝ) I ((8 : ℕ) : ℕ∞)
        (fun s : ℝ => parallelShift (I := I) g hEnorm y u W h s) :=
      (hsm : ContMDiff _ _ _ _).comp (contMDiff_id.prodMk contMDiff_const)
    have hWdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I
        (fun s : ℝ => parallelShift (I := I) g hEnorm y u W h s) t :=
      hslice.mdifferentiableAt (by norm_num)
    have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) L) t :=
      (uniqueDiffOn_Icc hL t ht).uniqueMDiffWithinAt
    have hA := hdiff.hasMFDerivAt.hasMFDerivWithinAt (s := Icc (0 : ℝ) L)
    have hB := HasMFDerivWithinAt.congr_mono
      (hWdiff.hasMFDerivAt.hasMFDerivWithinAt (s := univ)) hagree (hagree t ht)
      (subset_univ _)
    have hEq := huniq.eq hA hB
    have hEq1 : (mfderiv 𝓘(ℝ, ℝ) I (parallelShift (I := I) g hEnorm y u ξ h) t
        (1 : ℝ) : E)
        = (mfderiv 𝓘(ℝ, ℝ) I
            (fun s : ℝ => parallelShift (I := I) g hEnorm y u W h s) t (1 : ℝ) : E) :=
      congrArg (fun F : ℝ →L[ℝ] E => F (1 : ℝ)) hEq
    rw [hEq1, hagree t ht]
    exact hcmp
  · have hz : mfderiv 𝓘(ℝ, ℝ) I (parallelShift (I := I) g hEnorm y u ξ h) t (1 : ℝ)
        = (0 : TangentSpace I (parallelShift (I := I) g hEnorm y u ξ h t)) := by
      rw [mfderiv_zero_of_not_mdifferentiableAt hdiff]
      rfl
    have hzero : g.inner (parallelShift (I := I) g hEnorm y u ξ h t)
        (0 : TangentSpace I (parallelShift (I := I) g hEnorm y u ξ h t))
        (0 : TangentSpace I (parallelShift (I := I) g hEnorm y u ξ h t)) = 0 := by
      simp
    rw [hz, hzero]
    norm_num

omit [ConnectedSpace M] in
theorem hasParallelShiftBound_of_focalJacobiBound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hfocal : HasFocalJacobiBound (I := I) g hEnorm) :
    HasParallelShiftBound (I := I) g hEnorm :=
  hasParallelShiftBound_of_focalBound (I := I) g hEnorm
    (hasParallelVariationC1 (I := I) g hEnorm)
    (hasParallelVariationFocalBound_of_focalJacobiBound (I := I) g hEnorm hfocal)

end DifferentialGeometry.Geometry.Comparison.Nonnegative

end
