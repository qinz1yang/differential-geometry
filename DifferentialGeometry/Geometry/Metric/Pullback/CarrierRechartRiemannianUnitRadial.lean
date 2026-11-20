module

public import DifferentialGeometry.Geometry.Metric.Pullback.CarrierRechartRiemannian
public import DifferentialGeometry.Geometry.Metric.Pullback.CarrierComparison
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
public import DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
public import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
public import DifferentialGeometry.Topology.Manifold.TransportedCarrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric Function
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Topology (TransportedCarrier)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section UnitRadialField

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.Topology.TransportedCarrier

variable {X : ℕ → Type} [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
  [∀ i, IsManifold I3 ∞ (X i)] [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]

theorem exists_carrierRechart_with_unitRadialField
    {N : Type} [MetricSpace N] [ProperSpace N] [ChartedSpace E3 N] [IsManifold I3 ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace I3 x)] [IsRiemannianManifold I3 N]
    {r : ℕ∞} (hr : 6 ≤ r)
    (G : ContMDiffRiemannianMetric I3 ((r : ℕ∞ω) + 1) E3 (TangentSpace I3 : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace I3 x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (g : ∀ i, SmoothRiemannianMetric I3 (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (q : N) (jN : ∀ i, PartialDiffeomorph I3 I3 N (X i) ∞)
    (hexh : ∀ K : Set N, IsCompact K → ∀ᶠ i in atTop, K ⊆ (jN i).source)
    (hconv : ∀ (x : N) (L : Set E3), IsCompact L → L ⊆ (extChartAt I3 x).target →
      MapCPConvergenceOn L 1
        (fun i => pullbackMetricCoefficients (g i) ((jN i : N → X i) ∘ (extChartAt I3 x).symm))
        (chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (jN i x) (jN i y) - dist x y| < ε)
    {EB F : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    {B : Type} [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {V : B → Type} [TopologicalSpace (TotalSpace F V)] [∀ s, NormedAddCommGroup (V s)]
    [∀ s, InnerProductSpace ℝ (V s)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EB)]
    (hdimP : Module.finrank ℝ EB + Module.finrank ℝ F = 3)
    (e : TotalSpace F V ≃ₘ^((r - 2 : ℕ∞) : ℕ∞ω)⟮𝓘(ℝ, EB).prod 𝓘(ℝ, F), I3⟯ N)
    (W : (y : TransportedCarrier e.toHomeomorph) → TangentSpace (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) y)
    (hW : ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) (𝓘(ℝ, EB).prod 𝓘(ℝ, F)).tangent ∞
      (fun y => (⟨y, W y⟩ :
        TangentBundle (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) (TransportedCarrier e.toHomeomorph))))
    {ℓ : ℝ}
    (hdu : ∀ y, ℓ < ‖((TransportedCarrier.diffeomorph (IX := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
        e.toHomeomorph).symm y).2‖ →
      mvfderiv (I := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
        (fun y' => ‖((TransportedCarrier.diffeomorph (IX := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
          e.toHomeomorph).symm y').2‖) y (W y) = 1) :
    ∃ (N' : Type) (mN' : MetricSpace N') (cN' : ChartedSpace E3 N'),
      letI := mN'
      letI := cN'
      ∃ (_ : IsManifold I3 ∞ N') (_ : RiemannianBundle (fun y : N' => TangentSpace I3 y))
        (_ : IsRiemannianManifold I3 N') (r' : ℕ∞) (_ : 2 ≤ r')
        (G' : ContMDiffRiemannianMetric I3 ((r' : ℕ∞ω) + 1) E3 (TangentSpace I3 : N' → Type _))
        (κ : N' ≃ᵢ N) (D' : Diffeomorph (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) N' ∞)
        (W' : (y : N') → TangentSpace I3 y) (jt : ∀ i, PartialDiffeomorph I3 I3 N' (X i) ∞),
        ProperSpace N' ∧
        (∀ (y : N') (w : TangentSpace I3 y),
          ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G'.inner y w w))) ∧
        ContMDiff I3 I3 1 (κ : N' → N) ∧
        (∀ (y : N') (v w : TangentSpace I3 y), G'.inner y v w =
          G.inner (κ y) (mfderiv I3 I3 (κ : N' → N) y v) (mfderiv I3 I3 (κ : N' → N) y w)) ∧
        (∀ z, κ (D' z) = e z) ∧
        ContMDiff I3 (ModelWithCorners.tangent I3) ∞ (fun y => (⟨y, W' y⟩ : TangentBundle I3 N')) ∧
        (∀ y : N', mfderiv I3 I3 (κ : N' → N) y (W' y) =
          mfderiv (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) I3 (TransportedCarrier.identity e) ⟨κ y⟩
            (W ⟨κ y⟩)) ∧
        (∀ y : N', ℓ < ‖(D'.symm y).2‖ →
          mvfderiv (I := I3) (fun y' => ‖(D'.symm y').2‖) y (W' y) = 1) ∧
        (∀ i, κ.symm q ∈ (jt i).source ∧ jt i (κ.symm q) = jN i q) ∧
        (∀ K : Set N', IsCompact K → ∀ᶠ i in atTop, K ⊆ (jt i).source) ∧
        (∀ (x : N') (L : Set E3), IsCompact L → L ⊆ (extChartAt I3 x).target →
          MapCPConvergenceOn L 1
            (fun i => pullbackMetricCoefficients (g i) ((jt i : N' → X i) ∘ (extChartAt I3 x).symm))
            (chartCoeff G' x)) ∧
        (∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball (κ.symm q) R, ∀ y ∈ ball (κ.symm q) R,
          |dist (jt i x) (jt i y) - dist x y| < ε) ∧
        (∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
          ball (jt i (κ.symm q)) a ⊆ (jt i : N' → X i) '' ball (κ.symm q) b) := by
  have hfin : Module.finrank ℝ (EB × F) = Module.finrank ℝ E3 := by
    rw [Module.finrank_prod, hdimP, finrank_euclideanSpace_fin]
  obtain ⟨Λ⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hfin
  have instNZ_LFR49FIN : NeZero (Module.finrank ℝ E3) :=
    ⟨by rw [finrank_euclideanSpace_fin]; norm_num⟩
  have hmn := Metric.carrierRechart_order_le r
  have hms := Metric.carrierRechart_order_add_one_le (le_trans (by norm_num) hr : (4 : ℕ∞) ≤ r)
  let G' := Metric.CarrierRechart.metric Λ e G hmn hms
  let rb : RiemannianBundle
      (fun y : Metric.CarrierRechart e.toHomeomorph Λ => TangentSpace I3 y) := ⟨G'.toRiemannianMetric⟩
  have hRM : IsRiemannianManifold I3 (Metric.CarrierRechart e.toHomeomorph Λ) :=
    Metric.CarrierRechart.isRiemannianManifold Λ e G hmn hms hGnorm
  have h1 : (1 : ℕ∞ω) ≤ ((r - 2 : ℕ∞) : ℕ∞ω) := le_trans le_add_self hms
  have hκ1 : ContMDiff I3 I3 1 (Metric.CarrierRechart.identity Λ e) :=
    (Metric.CarrierRechart.identity Λ e).contMDiff.of_le h1
  obtain ⟨jt, hjtpt, hjtexh, hjtconv, hjtdist, hjtcov⟩ :=
    Metric.CarrierRechart.exists_smooth_comparison_maps Λ e G hmn hms le_add_self g hmetric
      (WithTop.coe_le_coe.mpr le_top) jN q hexh hconv hdist
  let Ψ := Metric.CarrierRechart.ofTransported e.toHomeomorph Λ
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨Metric.CarrierRechart e.toHomeomorph Λ, inferInstance, inferInstance, inferInstance, rb, hRM,
    r - 4, Metric.carrierRechart_two_le_order hr, G', Metric.CarrierRechart.isometryEquiv e.toHomeomorph Λ,
    Metric.CarrierRechart.diffeomorph e.toHomeomorph Λ, Metric.pushField Ψ W, jt, inferInstance,
    Metric.CarrierRechart.enorm_eq Λ e G hmn hms, hκ1, fun y v w => rfl, fun z => rfl,
    Metric.contMDiff_pushField Ψ hW, fun y => ?_, fun y hy => ?_, hjtpt, hjtexh, hjtconv, hjtdist,
    hjtcov⟩
  · have hd : MDifferentiableAt I3 I3 (Metric.CarrierRechart.identity Λ e) (Ψ ⟨y.point⟩) :=
      (hκ1 _).mdifferentiableAt one_ne_zero
    exact Metric.mfderiv_pushField hinf Ψ W (Metric.CarrierRechart.identity Λ e) ⟨y.point⟩ hd
  · let uT : TransportedCarrier e.toHomeomorph → ℝ := fun y' =>
      ‖((TransportedCarrier.diffeomorph (IX := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
        e.toHomeomorph).symm y').2‖
    have h1' := hdu ⟨y.point⟩ hy
    have hdiff : MDifferentiableAt (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) uT ⟨y.point⟩ := by
      by_contra hnd
      have h0 := mfderiv_zero_of_not_mdifferentiableAt hnd
      rw [mvfderiv, ContinuousLinearMap.comp_apply, h0, zero_apply, map_zero] at h1'
      exact zero_ne_one h1'
    have hu : MDifferentiableAt I3 𝓘(ℝ, ℝ)
        (fun y' : Metric.CarrierRechart e.toHomeomorph Λ =>
          ‖((Metric.CarrierRechart.diffeomorph e.toHomeomorph Λ).symm y').2‖) (Ψ ⟨y.point⟩) := by
      have hs : MDifferentiableAt I3 (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) Ψ.symm (Ψ ⟨y.point⟩) :=
        Ψ.symm.mdifferentiable hinf _
      have hdiff' : MDifferentiableAt (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) uT
          (Ψ.symm (Ψ ⟨y.point⟩)) := by
        rw [Ψ.symm_apply_apply]
        exact hdiff
      exact hdiff'.comp (Ψ ⟨y.point⟩) hs
    have h := Metric.mvfderiv_pushField hinf Ψ W _ ⟨y.point⟩ hu
    exact h.trans h1'

end UnitRadialField

end DifferentialGeometry.Geometry.Metric
