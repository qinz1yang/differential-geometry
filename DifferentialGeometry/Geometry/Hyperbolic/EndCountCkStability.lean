module

public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError
public import DifferentialGeometry.Geometry.Hyperbolic.Stability
import all DifferentialGeometry.Geometry.Hyperbolic.TopologicalStability

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u v

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem pointwise_of_sSup
    (H : FiniteVolumeHyperbolicModel.{u}) (H' : FiniteVolumeHyperbolicModel.{v})
    (o : H.Carrier) {η : ℝ} (hη : 0 < η)
    (U : Opens H.Carrier) (f : H.Carrier → H'.Carrier)
    (hUη : riemannianClosedBallOf H.metric o η⁻¹ ⊆ U)
    (hcm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U) :
    letI : TopologicalSpace.MetrizableSpace H.Carrier := Manifold.metrizableSpace (𝓡 3) H.Carrier
    letI : PseudoMetricSpace H.Carrier := H.metric.toPseudoMetricSpace
    letI : MetricSpace H.Carrier := MetricSpace.ofT0PseudoMetricSpace H.Carrier
    letI : TopologicalSpace.MetrizableSpace H'.Carrier :=
      Manifold.metrizableSpace (𝓡 3) H'.Carrier
    letI : PseudoMetricSpace H'.Carrier := H'.metric.toPseudoMetricSpace
    letI : MetricSpace H'.Carrier := MetricSpace.ofT0PseudoMetricSpace H'.Carrier
    (∃ a : H.Carrier ≃ᵢ H'.Carrier,
        sSup ((fun p : (U : Set H.Carrier) => dist (a p) (f p)) ''
          (Subtype.val ⁻¹' Metric.closedBall o η⁻¹)) < η) →
      ∃ e : H.Carrier ≃ H'.Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
        (∀ p, localPullInner H'.metric e p = H.metric.inner p) ∧
        ∀ p ∈ riemannianClosedBallOf H.metric o η⁻¹,
          riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal η := by
  let _ : TopologicalSpace.MetrizableSpace H.Carrier := Manifold.metrizableSpace (𝓡 3) H.Carrier
  let _ : PseudoMetricSpace H.Carrier := H.metric.toPseudoMetricSpace
  let _ : MetricSpace H.Carrier := MetricSpace.ofT0PseudoMetricSpace H.Carrier
  let _ : TopologicalSpace.MetrizableSpace H'.Carrier := Manifold.metrizableSpace (𝓡 3) H'.Carrier
  let _ : PseudoMetricSpace H'.Carrier := H'.metric.toPseudoMetricSpace
  let _ : MetricSpace H'.Carrier := MetricSpace.ofT0PseudoMetricSpace H'.Carrier
  rintro ⟨a, ha⟩
  obtain ⟨e, hea, hinner⟩ := riemannian_isometry_of_dist_isometry H H' a
  have hr : 0 < η⁻¹ := inv_pos.mpr hη
  have hclosed : riemannianClosedBallOf H.metric o η⁻¹ = Metric.closedBall o η⁻¹ := by
    ext y
    change edist o y ≤ ENNReal.ofReal η⁻¹ ↔ dist y o ≤ η⁻¹
    rw [edist_dist, dist_comm, ENNReal.ofReal_le_ofReal_iff hr.le]
  have hK : IsCompact (riemannianClosedBallOf H.metric o η⁻¹) :=
    DifferentialGeometry.RiemannianMetricComplete.closedEBall_isCompact H.complete o η⁻¹
  have hcont : ContinuousOn (fun p : H.Carrier => dist (a p) (f p))
      (riemannianClosedBallOf H.metric o η⁻¹) :=
    continuous_dist.comp_continuousOn
      (a.continuous.continuousOn.prodMk (hcm.continuousOn.mono hUη))
  have hbdd : BddAbove ((fun p : (U : Set H.Carrier) => dist (a p) (f p)) ''
      (Subtype.val ⁻¹' Metric.closedBall o η⁻¹)) := by
    refine (hK.bddAbove_image hcont).mono ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hclosed ▸ hp, rfl⟩
  refine ⟨e.toEquiv, e.contMDiff, e.symm.contMDiff, hinner, ?_⟩
  intro p hp
  have hle : dist (a p) (f p) ≤ sSup ((fun p : (U : Set H.Carrier) => dist (a p) (f p)) ''
      (Subtype.val ⁻¹' Metric.closedBall o η⁻¹)) :=
    le_csSup hbdd ⟨⟨p, hUη hp⟩, hclosed ▸ hp, rfl⟩
  have hep : e p = a p := hea p
  have hlt : dist (a p) (f p) < η := hle.trans_lt ha
  change riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal η
  rw [hep]
  change edist (a p) (f p) < ENNReal.ofReal η
  rw [edist_dist]
  exact (ENNReal.ofReal_lt_ofReal_iff hη).2 hlt

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem S0_endCount :
    ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) (η : ℝ), 0 < η →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ n : ℕ, ξ = 1 / ((n : ℝ) + 1) ∧ η⁻¹ < ξ⁻¹ ∧
        ∀ (H' : FiniteVolumeHyperbolicModel.{v}),
          Geometry.Topology.endCount H.Carrier ≤ Geometry.Topology.endCount H'.Carrier →
          ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
            riemannianClosedBallOf H.metric o ξ⁻¹ ⊆ U →
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
            _root_.Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
            (∀ k : ℕ, k ≤ n + 1 → ∀ p ∈ riemannianClosedBallOf H.metric o ξ⁻¹,
              ckErr H H'.metric 1 f k p < ξ / 3) →
            ∃ e : H.Carrier ≃ H'.Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
              ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
              (∀ p, localPullInner H'.metric e p = H.metric.inner p) ∧
              ∀ p ∈ riemannianClosedBallOf H.metric o η⁻¹,
                riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal η := by
  intro H o η hη
  let _ : TopologicalSpace.MetrizableSpace H.Carrier := Manifold.metrizableSpace (𝓡 3) H.Carrier
  let _ : PseudoMetricSpace H.Carrier := H.metric.toPseudoMetricSpace
  let _ : MetricSpace H.Carrier := MetricSpace.ofT0PseudoMetricSpace H.Carrier
  obtain ⟨ξ, hξ, n, hn, hr, hclose⟩ :=
    hyperbolic_stability_of_cusp_count_le.{u, v} H.metric H.complete H.finite_volume
      (curvature_identity H) o hη
  refine ⟨ξ, hξ, n, hn, hr, ?_⟩
  intro H' hends U f hball hcm hemb herr
  let _ : TopologicalSpace.MetrizableSpace H'.Carrier := Manifold.metrizableSpace (𝓡 3) H'.Carrier
  let _ : PseudoMetricSpace H'.Carrier := H'.metric.toPseudoMetricSpace
  let _ : MetricSpace H'.Carrier := MetricSpace.ofT0PseudoMetricSpace H'.Carrier
  have hc : (∑ a ∈ Finset.range (n + 1 + 1), ((a.factorial : ℝ))⁻¹) * (ξ / 3) < ξ := by
    have h3 := sum_inv_factorial_lt_three (n + 1)
    calc (∑ a ∈ Finset.range (n + 1 + 1), ((a.factorial : ℝ))⁻¹) * (ξ / 3)
        < 3 * (ξ / 3) := mul_lt_mul_of_pos_right h3 (by positivity)
      _ = ξ := by ring
  have hf := isMetricApproximationOnBall_of_ckErr H H' o hξ (by positivity) (n + 1) hc U f
    hball hcm hemb (fun a ha p hp => (herr a ha p hp).le)
  obtain ⟨a, ha⟩ := hclose H'.Carrier H'.metric H'.complete H'.finite_volume
    (curvature_identity H') hends (U : Set H.Carrier) (fun x : U => f x) hf
  have hηξ : riemannianClosedBallOf H.metric o η⁻¹ ⊆ riemannianClosedBallOf H.metric o ξ⁻¹ :=
    riemannianClosedBallOf_mono H.metric o hr.le
  exact pointwise_of_sSup H H' o hη U f (hηξ.trans hball) hcm ⟨a, ha⟩

theorem exists_isometry_close_of_ckErr_and_truncation_count_le :
    ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) (η : ℝ), 0 < η →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ n : ℕ, ξ = 1 / ((n : ℝ) + 1) ∧ η⁻¹ < ξ⁻¹ ∧
        ∀ (H' : FiniteVolumeHyperbolicModel.{v}) (Tr : HyperbolicTruncation H)
          (Tr' : HyperbolicTruncation H'), Tr.count ≤ Tr'.count →
          ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
            riemannianClosedBallOf H.metric o ξ⁻¹ ⊆ U →
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
            _root_.Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
            (∀ k : ℕ, k ≤ n + 1 → ∀ p ∈ riemannianClosedBallOf H.metric o ξ⁻¹,
              ckErr H H'.metric 1 f k p < ξ / 3) →
            ∃ e : H.Carrier ≃ H'.Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
              ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
              (∀ p, localPullInner H'.metric e p = H.metric.inner p) ∧
              ∀ p ∈ riemannianClosedBallOf H.metric o η⁻¹,
                riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal η := by
  intro H o η hη
  obtain ⟨ξ, hξ, n, hn, hr, h⟩ := S0_endCount.{u, v} H o η hη
  exact ⟨ξ, hξ, n, hn, hr, fun H' Tr Tr' hcount =>
    h H' ((truncation_count_le_iff_endCount_le Tr Tr').1 hcount)⟩

theorem two_le_sum_inv_factorial (n : ℕ) :
    2 ≤ ∑ a ∈ Finset.range (n + 1 + 1), ((a.factorial : ℝ))⁻¹ := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : 0 ≤ ∑ i ∈ Finset.range n, ((Nat.factorial (i + 1 + 1) : ℝ))⁻¹ :=
    Finset.sum_nonneg (fun i _ => by positivity)
  have e0 : ((Nat.factorial 0 : ℕ) : ℝ)⁻¹ = 1 := by norm_num [Nat.factorial]
  have e1 : ((Nat.factorial (0 + 1) : ℕ) : ℝ)⁻¹ = 1 := by norm_num [Nat.factorial]
  linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem allSmallDelta_endCount :
    ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) (η : ℝ), 0 < η →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ n : ℕ, ξ = 1 / ((n : ℝ) + 1) ∧ η⁻¹ < ξ⁻¹ ∧
        ∀ (H' : FiniteVolumeHyperbolicModel.{v}),
          Geometry.Topology.endCount H.Carrier ≤ Geometry.Topology.endCount H'.Carrier →
          ∀ (δ : ℝ) (k : ℕ), 0 < δ →
            δ ≤ min (ξ / 2) (min (1 / (2 * ((n : ℝ) + 1)))
              (ξ / (2 * max 1 (∑ a ∈ Finset.range (n + 1 + 1), ((a.factorial : ℝ))⁻¹)))) →
            ⌈δ⁻¹⌉₊ ≤ k →
            ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
              riemannianClosedBallOf H.metric o δ⁻¹ ⊆ U →
              ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
              _root_.Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
              (∀ j : ℕ, j ≤ k → ∀ p ∈ riemannianClosedBallOf H.metric o δ⁻¹,
                ckErr H H'.metric 1 f j p < δ) →
              ∃ e : H.Carrier ≃ H'.Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
                ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
                (∀ p, localPullInner H'.metric e p = H.metric.inner p) ∧
                ∀ p ∈ riemannianClosedBallOf H.metric o η⁻¹,
                  riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal η := by
  intro H o η hη
  obtain ⟨ξ, hξ, n, hn, hr, h⟩ := S0_endCount.{u, v} H o η hη
  refine ⟨ξ, hξ, n, hn, hr, ?_⟩
  intro H' hends δ k hδ hδ₀ hk U f hball hcm hemb herr
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hS2 := two_le_sum_inv_factorial n
  have hm : 2 ≤ max 1 (∑ a ∈ Finset.range (n + 1 + 1), ((a.factorial : ℝ))⁻¹) :=
    hS2.trans (le_max_right _ _)
  have hδ1 : δ ≤ ξ / 2 := hδ₀.trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 / (2 * ((n : ℝ) + 1)) := hδ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ ≤ ξ / (2 * max 1 (∑ a ∈ Finset.range (n + 1 + 1), ((a.factorial : ℝ))⁻¹)) :=
    hδ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδξ3 : δ < ξ / 3 := by
    refine lt_of_le_of_lt hδ3 ?_
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hnk : n + 1 ≤ k := by
    have h1 : 2 * ((n : ℝ) + 1) ≤ δ⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hδ]
      simpa [one_div] using hδ2
    have h2 : (n : ℝ) + 1 ≤ (k : ℝ) :=
      (by linarith : (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1)).trans
        (h1.trans ((Nat.le_ceil _).trans (by exact_mod_cast hk)))
    exact_mod_cast h2
  have hrad : riemannianClosedBallOf H.metric o ξ⁻¹ ⊆ riemannianClosedBallOf H.metric o δ⁻¹ :=
    riemannianClosedBallOf_mono H.metric o (inv_anti₀ hδ (hδ1.trans (by linarith)))
  refine h H' hends U f (hrad.trans hball) hcm hemb ?_
  intro j hj p hp
  exact (herr j (hj.trans hnk) p (hrad hp)).trans hδξ3

theorem adapter_endCount :
    ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) (η : ℝ), 0 < η →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (H' : FiniteVolumeHyperbolicModel.{v}),
        Geometry.Topology.endCount H.Carrier ≤ Geometry.Topology.endCount H'.Carrier →
        ∀ (δ : ℝ) (k : ℕ), 0 < δ → δ ≤ δ₀ → ⌈δ⁻¹⌉₊ ≤ k →
        ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
          riemannianClosedBallOf H.metric o δ⁻¹ ⊆ U →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
          _root_.Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
          (∀ j : ℕ, j ≤ k → ∀ p ∈ riemannianClosedBallOf H.metric o δ⁻¹,
            ckErr H H'.metric 1 f j p < δ) →
          ∃ e : H.Carrier ≃ H'.Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
            ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
            (∀ p, localPullInner H'.metric e p = H.metric.inner p) ∧
            ∀ p ∈ riemannianClosedBallOf H.metric o η⁻¹,
              riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal η := by
  intro H o η hη
  obtain ⟨ξ, hξ, n, hn, hr, h⟩ := allSmallDelta_endCount.{u, v} H o η hη
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hm : 0 < max 1 (∑ a ∈ Finset.range (n + 1 + 1), ((a.factorial : ℝ))⁻¹) :=
    lt_max_of_lt_left one_pos
  refine ⟨min (ξ / 2) (min (1 / (2 * ((n : ℝ) + 1)))
    (ξ / (2 * max 1 (∑ a ∈ Finset.range (n + 1 + 1), ((a.factorial : ℝ))⁻¹)))),
    lt_min (by positivity) (lt_min (by positivity) (by positivity)), ?_⟩
  intro H' hends δ k hδ hδδ₀ hk
  exact h H' hends δ k hδ hδδ₀ hk

theorem adapter :
    ∀ (H : FiniteVolumeHyperbolicModel.{u}) (o : H.Carrier) (η : ℝ), 0 < η →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (H' : FiniteVolumeHyperbolicModel.{v}) (Tr : HyperbolicTruncation H)
        (Tr' : HyperbolicTruncation H'), Tr.count ≤ Tr'.count →
        ∀ (δ : ℝ) (k : ℕ), 0 < δ → δ ≤ δ₀ → ⌈δ⁻¹⌉₊ ≤ k →
        ∀ (U : TopologicalSpace.Opens H.Carrier) (f : H.Carrier → H'.Carrier),
          riemannianClosedBallOf H.metric o δ⁻¹ ⊆ U →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U →
          _root_.Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) →
          (∀ j : ℕ, j ≤ k → ∀ p ∈ riemannianClosedBallOf H.metric o δ⁻¹,
            ckErr H H'.metric 1 f j p < δ) →
          ∃ e : H.Carrier ≃ H'.Carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
            ContMDiff (𝓡 3) (𝓡 3) ∞ e.symm ∧
            (∀ p, localPullInner H'.metric e p = H.metric.inner p) ∧
            ∀ p ∈ riemannianClosedBallOf H.metric o η⁻¹,
              riemannianEDistOf H'.metric (e p) (f p) < ENNReal.ofReal η := by
  intro H o η hη
  obtain ⟨δ₀, hδ₀, h⟩ := adapter_endCount.{u, v} H o η hη
  exact ⟨δ₀, hδ₀, fun H' Tr Tr' hcount =>
    h H' ((truncation_count_le_iff_endCount_le Tr Tr').1 hcount)⟩

end DifferentialGeometry.Geometry.Hyperbolic
