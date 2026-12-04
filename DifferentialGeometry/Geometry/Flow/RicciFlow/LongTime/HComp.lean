module

public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricImmersion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Comparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalFlowPkg
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery

public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open TopologicalSpace Filter
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem hComp {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (H : FiniteVolumeHyperbolicModel.{u}) :
    ∀ (ξ : ℝ) (n' : ℕ), 0 < ξ → ∃ (ε R : ℝ) (k : ℕ), 0 < ε ∧ 0 < R ∧
      ∃ (δ r : ℝ) (m' : ℕ), 0 < δ ∧ 0 < r ∧
      ∀ (H' : FiniteVolumeHyperbolicModel.{u}) (t : ℝ)
        (q : H.Carrier → (postStage F.observation t).Carrier)
        (ψ : H'.Carrier → (postStage F.observation t).Carrier) (R'' : ℝ)
        (U' : TopologicalSpace.Opens H'.Carrier), R ≤ R'' →
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
        Set.InjOn q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
        (∀ k'' : ℕ, k'' ≤ k → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ q k'' p < ε) →
        riemannianBallOf H'.metric H'.basepoint r ⊆ U' →
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ U' →
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U' => ψ x) →
        (∀ k'' : ℕ, k'' ≤ m' → ∀ p ∈ riemannianBallOf H'.metric H'.basepoint r,
          Geometry.Hyperbolic.ckErr H' (postMetric F.observation t) t⁻¹ ψ k'' p < δ) →
        ψ H'.basepoint = q H.basepoint →
        ∃ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
          riemannianClosedBallOf H.metric H.basepoint ξ⁻¹ ⊆ U ∧
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U ∧
          IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) ∧
          ∀ k : ℕ, k ≤ n' + 1 → ∀ p ∈ riemannianClosedBallOf H.metric H.basepoint ξ⁻¹,
            Geometry.Hyperbolic.ckErr H H'.metric 1 f k p < ξ / 3 := by
  intro ξ n' hξ
  have : 0 < ξ⁻¹ := inv_pos.mpr hξ
  have hR₁ : (0 : ℝ) < ξ⁻¹ + 1 := by linarith
  have hε₁ : (0 : ℝ) < min (ξ / 3) 1 := lt_min (by positivity) one_pos
  obtain ⟨δ, hδ, m, hS⟩ :=
    inverse_comparison H (ξ⁻¹ + 1) (min (ξ / 3) 1) (n' + 1) hR₁ hε₁
  refine ⟨min δ 1, ξ⁻¹ + 1, m, lt_min hδ one_pos, hR₁, δ, 8 * (ξ⁻¹ + 1) + 8, m, hδ,
    by linarith, ?_⟩
  intro H' t q ψ R'' U' hRR hqsm hqinj hqck hball hψsm hψemb hψck hbase
  have hbp : H.basepoint ∈ riemannianBallOf H.metric H.basepoint (4 * R'') := by
    change riemannianEDistOf H.metric H.basepoint H.basepoint < ENNReal.ofReal (4 * R'')
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hc : 0 < t⁻¹ := (ckErr0_immersion H _ _ q H.basepoint
    ((hqck 0 (Nat.zero_le _) _ hbp).trans_le (min_le_right _ _))).1
  have : Nonempty H'.Carrier := ⟨H'.basepoint⟩
  let gN := scaleMetric t⁻¹ hc (postMetric F.observation t)
  let UQ : TopologicalSpace.Opens H.Carrier :=
    ⟨riemannianBallOf H.metric H.basepoint (4 * R''), Geometry.Metric.isOpen_riemannianBallOf _ _ _⟩
  have hqemb : IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : UQ => q x) :=
    isSmoothEmbedding_phi H q UQ hqsm (fun y hy => (ckErr0_immersion H _ _ q y
      ((hqck 0 (Nat.zero_le _) y hy).trans_le (min_le_right _ _))).2) hqinj
  have hsubQ : riemannianBallOf H.metric H.basepoint (2 * (ξ⁻¹ + 1) + 2) ⊆
      riemannianBallOf H.metric H.basepoint (4 * R'') :=
    riemannianBallOf_mono _ _ (by linarith)
  obtain ⟨hmem, hsm', hck'⟩ := hS H' gN UQ U' q ψ hsubQ hball hqsm hqemb hψsm hψemb hbase.symm
    (fun j hj p hp => by
      rw [← ckErr_eq_scale H _ t⁻¹ hc]
      exact (hqck j hj p (hsubQ hp)).trans_le (min_le_left _ _))
    (fun j hj p hp => by
      rw [← ckErr_eq_scale H' _ t⁻¹ hc]
      exact hψck j hj p hp)
  let V : TopologicalSpace.Opens H.Carrier :=
    ⟨riemannianBallOf H.metric H.basepoint (ξ⁻¹ + 1), Geometry.Metric.isOpen_riemannianBallOf _ _ _⟩
  have hVU : V ≤ UQ := riemannianBallOf_mono _ _ (by linarith)
  have hcb : riemannianClosedBallOf H.metric H.basepoint ξ⁻¹ ⊆ V :=
    riemannianClosedBallOf_subset_riemannianBallOf_of_lt H.metric H.basepoint (by linarith) hR₁
  refine ⟨V, fun p => Function.invFunOn ψ U' (q p), hcb, hsm',
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_comp_invFunOn
      q ψ UQ V U' hVU hqemb hψemb hmem hsm', ?_⟩
  intro k hk p hp
  exact (hck' k hk p (hcb hp)).trans_le (min_le_left _ _)

end DifferentialGeometry.RicciFlow.LongTime
