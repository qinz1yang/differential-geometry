module

public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.UniformZeroWitnesses

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

theorem exists_scale_eventually_model_balls
    {X : ℕ → Type} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
    [∀ i, IsManifold I3 ∞ (X i)] [∀ i, CompactSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric I3 (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {α : ℕ → ℝ} (hα : Tendsto α atTop atTop)
    (hstand : ∀ i (p : X i), ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
      CurvatureRadius.curvatureRadius (g i) p) (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v)
    (hder : ∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
      ∀ C, 0 < C → C < α i → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (g i) p (C * Volume.firstVolumeScale (g i) p v),
        curvatureDerivativeNorm (g i) k y ≤
          A C v * (Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹)
    {Λ w : ℝ} (hΛ : 0 < Λ) (hw : 0 < w) (hwc : w < 4 * Real.pi / 3) (T : ℝ)
    (ρ : ∀ i, X i → ℝ) (hρ : ∀ i x, 0 < ρ i x)
    (hρw : ∀ᶠ i in atTop, ∀ x : X i,
      ρ i x ≤ 2 * Volume.firstVolumeScale (g i) x (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) :
    ∃ V : ℝ, T ≤ V ∧ ∀ᶠ i in atTop, ∀ p : X i, ∃ s ∈ Icc T V,
      (∀ y ∈ Metric.ball p (400 * (s * ρ i p)),
        SectionalBoundedBelowAt (g i) y (-((1 / 60) ^ 2 * (s * ρ i p)⁻¹ ^ 2))) ∧
      ∃ (N : Type) (mN : MetricSpace N), letI := mN
        ProperSpace N ∧ ConnectedSpace N ∧
        ∃ (Ns : Type) (_ : TopologicalSpace Ns) (_ : ChartedSpace E3 Ns)
          (_ : IsManifold I3 ∞ Ns) (_ : Ns ≃ₜ N),
          ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2, ∃ Ψ : PartialDiffeomorph I3 I3 (X i) Ns ∞,
            Ψ.source = Metric.ball p (ρ' * (s * ρ i p)) ∧ Ψ.target = univ := by
  have hroot := uniform_joint_zero_witnesses g hmetric hα hstand K hK
    A hA hder hΛ hw hwc (ε := 1 / 2) (δ' := 1) (e := 1 / 80) (T := T) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨V, hTV, _, -, -, hall⟩ := hroot
  refine ⟨V, hTV, ?_⟩
  filter_upwards [hall, hρw] with i hi hiρ p
  have hspec := hi p (ρ i p) (hρ i p) (hiρ p)
  obtain ⟨s, hsI, _, N, mN, _, _, _, _, hprop, hconn, hmid⟩ := hspec
  obtain ⟨-, -, -, -, hcone⟩ := hmid
  obtain ⟨C, mC, o, hconeRest⟩ := hcone
  obtain ⟨-, -, -, hNsPack⟩ := hconeRest
  obtain ⟨Ns, tNs, cNs, hNs, hhom, hbuf, -, -, hball⟩ := hNsPack
  exact ⟨s, hsI, hbuf, N, mN, hprop, hconn, Ns, tNs, cNs, hNs, hhom, hball⟩

end DifferentialGeometry.Geometry.Collapse
