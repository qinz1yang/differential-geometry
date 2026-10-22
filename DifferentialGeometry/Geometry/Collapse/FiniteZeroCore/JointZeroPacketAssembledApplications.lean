import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.JointZeroPacketAssembled
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric Function
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Manifold
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.MetricGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

theorem lfr49_eventually_balls_diffeomorphic
    (K : ℕ) (hK : 10 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (A : ℝ → ℝ)
    {X : ℕ → Type} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
    [∀ i, IsManifold I3 ∞ (X i)] [∀ i, SigmaCompactSpace (X i)] [hXc : ∀ i, CompleteSpace (X i)]
    [∀ i, ConnectedSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric I3 (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i)
    (hvol : ∀ᶠ i in atTop, ENNReal.ofReal v ≤
      riemannianVolumeMeasure I3 (X i) (g i) (riemannianBallOf (g i) (p i) r))
    (hcurv : ∀ R > 0, ∀ᶠ i in atTop, ∀ k ≤ K, ∀ y ∈ riemannianBallOf (g i) (p i) R,
      curvDerivNorm k (g i) y ≤ A R)
    {η L : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (hsec : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) (L i),
      SectionalBoundedBelowAt (g i) y (-η i)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ᶠ j in atTop,
      ∀ ρ₁ ∈ Icc (1 / 5 : ℝ) 2, ∀ ρ₂ ∈ Icc (1 / 5 : ℝ) 2,
        ∃ Φ : PartialDiffeomorph I3 I3 (X (k j)) (X (k j)) ∞,
          Φ.source = Metric.ball (p (k j)) (ρ₁ * R) ∧
            Φ.target = Metric.ball (p (k j)) (ρ₂ * R) := by
  obtain ⟨φ, hφ, N, mN, cN, hMN, G, q, h1, h2, h3, h4, h5, C, mC, o, h6, h7, Ns, tNs, cNs, hNs, h8,
      R₃, hball⟩ := lfr49_finite_model_ball_type_all_scales K hK hr hv A g hmetric p hvol hcurv hη hL
      hsec
  refine ⟨φ, hφ, R₃, fun R hR => ?_⟩
  filter_upwards [hball R hR] with j hj ρ₁ hρ₁ ρ₂ hρ₂
  obtain ⟨Ψ₁, hΨ₁s, hΨ₁t⟩ := hj ρ₁ hρ₁
  obtain ⟨Ψ₂, hΨ₂s, hΨ₂t⟩ := hj ρ₂ hρ₂
  refine ⟨Ψ₁.trans Ψ₂.symm, ?_, ?_⟩
  · rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.symm_source, hΨ₂t, preimage_univ,
      inter_univ, hΨ₁s]
  · change (Ψ₁.toPartialEquiv.trans Ψ₂.symm.toPartialEquiv).target = _
    rw [PartialEquiv.trans_target]
    change Ψ₂.source ∩ Ψ₂ ⁻¹' Ψ₁.target = _
    rw [hΨ₁t, preimage_univ, inter_univ, hΨ₂s]

end DifferentialGeometry.Geometry.Collapse
