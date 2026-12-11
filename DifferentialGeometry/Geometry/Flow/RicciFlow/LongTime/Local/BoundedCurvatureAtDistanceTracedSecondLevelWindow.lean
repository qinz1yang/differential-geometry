module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceChainBuffers
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceTracedBuffer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceChainBuffers
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceTracedSecondLevel
public import DifferentialGeometry.Topology.Compactness.Interval
public import DifferentialGeometry.Topology.MetricSpace.IntervalGrid


public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology NNReal ENNReal





open Set Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime.Local
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.scalar_le_six_mul_on_ball_of_gradient_bound_window
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a T : ℝ} (A : P.ClosedSlab a T)
    (C : ℝ≥0) {q Mb : ℝ} (hMb : 0 < Mb) (hqMb : q ≤ Mb) (U : Set P.Carrier)
    (c : ℝ) (hc : c < T)
    (hgradient : ∀ y ∈ U, ∀ t ∈ Ioo a T, c ≤ t → q < A.flow.scalar t y →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |Evolution.Curvature.scalarDifferential (A.restrictIncoming le_rfl A.lt le_rfl).flow t y v| ≤
          C * A.flow.scalar t y * Real.sqrt (A.flow.scalar t y) *
            Real.sqrt ((A.flow.metric t).inner y v v))
    (p : P.Carrier)
    (hUt : ∀ᶠ t in 𝓝[<] T, riemannianBallOf (A.flow.metric t) p
      (2 * (localPropagationRadius C / Real.sqrt (2 * Mb))) ⊆ U)
    (hp : A.flow.scalar T p ≤ Mb) :
    ∀ z ∈ riemannianBallOf (A.flow.metric T) p
      (localPropagationRadius C / (2 * Real.sqrt (2 * Mb))), A.flow.scalar T z ≤ 6 * Mb := by
  intro z hz
  have hU : ∀ w : P.Carrier, w ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen := by
    intro w
    change w ∈ (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularRegion
    rw [A.terminalRegularRegion_eq_univ P]
    trivial
  have hL (w : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) :
      metricScalarAt (A.endpointTerminalLimitMetric P).metric w = A.flow.scalar T w.val :=
    RicciRestriction.metricScalarAt_restrictOpen _ _ _
  have h := (A.endpointTerminalLimitMetric P)
    |>.scalar_le_on_small_ball_of_gradient_bound_on_time_window_local
    C hMb hqMb hc U hgradient ⟨p, hU p⟩ hUt (by rw [hL]; exact hp) ⟨z, hU z⟩ (by
      change riemannianEDistOf _ _ _ ≤ _
      rw [A.riemannianEDistOf_endpointTerminalLimitMetric]
      exact hz.le)
  rwa [hL] at h

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.scalar_le_six_mul_on_ball_of_gradient_bound_static_window
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a T : ℝ} (A : P.ClosedSlab a T)
    (C : ℝ≥0) {q Mb : ℝ} (hMb : 0 < Mb) (hqMb : q ≤ Mb) (U : Set P.Carrier)
    (c : ℝ) (hc : c < T)
    (hgradient : ∀ y ∈ U, ∀ t ∈ Ioo a T, c ≤ t → q < A.flow.scalar t y →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |Evolution.Curvature.scalarDifferential (A.restrictIncoming le_rfl A.lt le_rfl).flow t y v| ≤
          C * A.flow.scalar t y * Real.sqrt (A.flow.scalar t y) *
            Real.sqrt ((A.flow.metric t).inner y v v))
    (p : P.Carrier)
    (hUT : riemannianBallOf (A.flow.metric T) p
      (2 * (2 * (localPropagationRadius C / Real.sqrt (2 * Mb)))) ⊆ U)
    (hp : A.flow.scalar T p ≤ Mb) :
    ∀ z ∈ riemannianBallOf (A.flow.metric T) p
      (localPropagationRadius C / (2 * Real.sqrt (2 * Mb))), A.flow.scalar T z ≤ 6 * Mb :=
  A.scalar_le_six_mul_on_ball_of_gradient_bound_window C hMb hqMb U c hc hgradient p
    (A.eventually_moving_ball_subset_of_terminal_ball U p
      (by have := localPropagationRadius_pos C.coe_nonneg; positivity) hUT) hp

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.exists_trace_first_of_chain_trace_on_witness_ball_window
    (H : Surgery.Topology.RetainedCoreHistory.{u}) {T : ℝ}
    (A : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (x : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen)
    {Kc lam θ D : ℝ} {Ctime Cgrad : ℝ≥0} {Phi : ℝ → ℝ}
    (U : Set (H.stage (Fin.last H.eventCount)).Carrier) (a : ℝ) (ha : a < T)
    (htrace : ∀ (N : ℕ) (p : ℕ → (H.stage (Fin.last H.eventCount)).Carrier) (δ : ℕ → ℝ)
      (M τ : ℝ), p 0 = x.val → (∀ k ≤ N, 0 < δ k) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf (A.flow.metric T) (p k) (δ k), z ∈ U) →
      (∀ k < N, p (k + 1) ∈ riemannianBallOf (A.flow.metric T) (p k) (δ k)) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf (A.flow.metric T) (p k) (δ k),
        A.flow.scalar T z ≤ M) →
      Kc * A.flow.scalar T x.val ≤ M → 1 ≤ M → 0 ≤ τ → τ ≤ T →
      (Ctime : ℝ) * M * τ ≤ 1 / 2 → 4 * M * τ ≤ θ →
      2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) * M) * τ) *
          (lam / Real.sqrt (A.flow.scalar T x.val) + ∑ k ∈ Finset.range (N + 1), δ k) < D →
      ∀ k ≤ N, ∀ z ∈ riemannianBallOf (A.flow.metric T) (p k) (δ k),
        ∃ first : Fin (H.eventCount + 1), H.time first ≤ T - τ ∧
          Nonempty (Surgery.Topology.BackwardPointTrace H.toHistory first (Fin.last H.eventCount)
            (Fin.le_last first) z))
    {q : ℝ}
    (hgradient : ∀ y ∈ U, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) T, a ≤ t →
      q < A.flow.scalar t y →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |Evolution.Curvature.scalarDifferential (A.restrictIncoming le_rfl A.lt le_rfl).flow t y v| ≤
          Cgrad * A.flow.scalar t y * Real.sqrt (A.flow.scalar t y) *
            Real.sqrt ((A.flow.metric t).inner y v v))
    {N : ℕ} (p : ℕ → (H.stage (Fin.last H.eventCount)).Carrier) (hp0 : p 0 = x.val)
    {Mb C2 M θ₂ : ℝ} (hMb : 0 < Mb) (hqMb : q ≤ Mb)
    (hpR : ∀ k < N, A.flow.scalar T (p k) ≤ Mb)
    (hchainU : ∀ k < N, riemannianBallOf (A.flow.metric T) (p k)
      (2 * (2 * (localPropagationRadius Cgrad / Real.sqrt (2 * Mb)))) ⊆ U)
    (hchain : ∀ k < N, p (k + 1) ∈ riemannianBallOf (A.flow.metric T) (p k)
      (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * Mb))))
    (hRN : 0 < A.flow.scalar T (p N))
    (hlast : ∀ z ∈ riemannianBallOf (A.flow.metric T) (p N)
      (Real.sqrt (A.flow.scalar T (p N)))⁻¹, A.flow.scalar T z ≤ C2 * A.flow.scalar T (p N))
    (hlastU : riemannianBallOf (A.flow.metric T) (p N)
      (Real.sqrt (A.flow.scalar T (p N)))⁻¹ ⊆ U)
    (hM6 : 6 * Mb ≤ M) (hMC : C2 * A.flow.scalar T (p N) ≤ M)
    (hMK : Kc * A.flow.scalar T x.val ≤ M) (hM1 : 1 ≤ M) (hθ₂ : 0 ≤ θ₂)
    (hτT : θ₂ / A.flow.scalar T (p N) ≤ T)
    (hCτ : (Ctime : ℝ) * M * (θ₂ / A.flow.scalar T (p N)) ≤ 1 / 2)
    (h4 : 4 * M * (θ₂ / A.flow.scalar T (p N)) ≤ θ)
    (hD : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) * M) *
        (θ₂ / A.flow.scalar T (p N))) *
        (lam / Real.sqrt (A.flow.scalar T x.val) +
          (N * (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * Mb))) +
            (Real.sqrt (A.flow.scalar T (p N)))⁻¹)) < D) :
    ∃ first : Fin (H.eventCount + 1), H.time first ≤ T - θ₂ / A.flow.scalar T (p N) ∧
      ∀ z ∈ riemannianBallOf (A.flow.metric T) (p N) (Real.sqrt (A.flow.scalar T (p N)))⁻¹,
        Nonempty (Surgery.Topology.BackwardPointTrace H.toHistory first (Fin.last H.eventCount)
          (Fin.le_last first) z) := by
  classical
  set r₀ := localPropagationRadius Cgrad / (2 * Real.sqrt (2 * Mb)) with hr₀def
  have hr₀ : 0 < r₀ := div_pos (localPropagationRadius_pos Cgrad.coe_nonneg) (by positivity)
  have hsN : 0 < (Real.sqrt (A.flow.scalar T (p N)))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hRN)
  let δ : ℕ → ℝ := fun k => if k < N then r₀ else (Real.sqrt (A.flow.scalar T (p N)))⁻¹
  have hδ : ∀ k ≤ N, 0 < δ k := fun k _ => by
    dsimp only [δ]
    split_ifs
    · exact hr₀
    · exact hsN
  have hδlt : ∀ k < N, δ k = r₀ := fun k hk => ite_eq_left hk
  have hδN : δ N = (Real.sqrt (A.flow.scalar T (p N)))⁻¹ := ite_eq_right (lt_irrefl N)
  have hsum : ∑ k ∈ Finset.range (N + 1), δ k = N * r₀ + (Real.sqrt (A.flow.scalar T (p N)))⁻¹ := by
    rw [Finset.sum_range_succ, hδN, Finset.sum_congr rfl (fun k hk => hδlt k
      (Finset.mem_range.mp hk)), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hτ0 : 0 ≤ θ₂ / A.flow.scalar T (p N) := div_nonneg hθ₂ hRN.le
  have hr4 : r₀ ≤ 2 * (2 * (localPropagationRadius Cgrad / Real.sqrt (2 * Mb))) := by
    have ha : 0 < localPropagationRadius Cgrad / Real.sqrt (2 * Mb) :=
      div_pos (localPropagationRadius_pos Cgrad.coe_nonneg) (Real.sqrt_pos.mpr (by positivity))
    have hr : r₀ = localPropagationRadius Cgrad / Real.sqrt (2 * Mb) / 2 := by
      rw [hr₀def]
      ring
    rw [hr]
    linarith
  have htr := htrace N p δ M (θ₂ / A.flow.scalar T (p N)) hp0 hδ
    (fun k hk z hz => by
      rcases lt_or_eq_of_le hk with hlt | heq
      · rw [hδlt k hlt] at hz
        exact hchainU k hlt (DifferentialGeometry.riemannianBallOf_mono _ _ hr4 hz)
      · subst heq
        rw [hδN] at hz
        exact hlastU hz)
    (fun k hk => by rw [hδlt k hk]; exact hchain k hk)
    (fun k hk z hz => by
      rcases lt_or_eq_of_le hk with hlt | heq
      · rw [hδlt k hlt] at hz
        exact (A.scalar_le_six_mul_on_ball_of_gradient_bound_static_window Cgrad hMb hqMb U
          a ha hgradient (p k) (hchainU k hlt) (hpR k hlt) z hz).trans hM6
      · subst heq
        rw [hδN] at hz
        exact (hlast z hz).trans hMC)
    hMK hM1 hτ0 hτT hCτ h4 (by rw [hsum]; exact hD)
  obtain ⟨first, hfirst, hS⟩ := EventData.ObservedHistory.exists_uniform_backwardPointTrace_of_forall
    H.toHistory {z | z ∈ riemannianBallOf (A.flow.metric T) (p N)
      (Real.sqrt (A.flow.scalar T (p N)))⁻¹}
    (c := T - θ₂ / A.flow.scalar T (p N)) (by linarith) (fun z hz => by
      refine htr N le_rfl z ?_
      rw [hδN]
      exact hz)
  exact ⟨first, hfirst, fun z hz => hS z hz⟩

private theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.exists_trace_first_on_witness_ball_of_ray_chain_window
    (H : Surgery.Topology.RetainedCoreHistory.{u}) {T : ℝ}
    (A : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (x : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen)
    (hQ : 1 ≤ A.flow.scalar T x.val) {Kc lam θ D : ℝ} {Ctime Cgrad : ℝ≥0} {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) (hlam : 0 ≤ lam) (hθ : 0 < θ)
    (U : Set (H.stage (Fin.last H.eventCount)).Carrier) (a : ℝ) (ha : a < T)
    (htrace : ∀ (N : ℕ) (p : ℕ → (H.stage (Fin.last H.eventCount)).Carrier) (δ : ℕ → ℝ)
      (M τ : ℝ), p 0 = x.val → (∀ k ≤ N, 0 < δ k) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf (A.flow.metric T) (p k) (δ k), z ∈ U) →
      (∀ k < N, p (k + 1) ∈ riemannianBallOf (A.flow.metric T) (p k) (δ k)) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf (A.flow.metric T) (p k) (δ k),
        A.flow.scalar T z ≤ M) →
      Kc * A.flow.scalar T x.val ≤ M → 1 ≤ M → 0 ≤ τ → τ ≤ T →
      (Ctime : ℝ) * M * τ ≤ 1 / 2 → 4 * M * τ ≤ θ →
      2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) * M) * τ) *
          (lam / Real.sqrt (A.flow.scalar T x.val) + ∑ k ∈ Finset.range (N + 1), δ k) < D →
      ∀ k ≤ N, ∀ z ∈ riemannianBallOf (A.flow.metric T) (p k) (δ k),
        ∃ first : Fin (H.eventCount + 1), H.time first ≤ T - τ ∧
          Nonempty (Surgery.Topology.BackwardPointTrace H.toHistory first (Fin.last H.eventCount)
            (Fin.le_last first) z))
    {q : ℝ} (hqQ : q ≤ A.flow.scalar T x.val)
    (hgradient : ∀ y ∈ U, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) T, a ≤ t →
      q < A.flow.scalar t y →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |Evolution.Curvature.scalarDifferential (A.restrictIncoming le_rfl A.lt le_rfl).flow t y v| ≤
          Cgrad * A.flow.scalar t y * Real.sqrt (A.flow.scalar t y) *
            Real.sqrt ((A.flow.metric t).inner y v v))
    {eps C1 C2 : ℝ}
    (hW : ∀ y ∈ U, q < A.flow.scalar T y →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (A.flow.metric T) eps C1 C2 y, W.capTubeHasNeckChart eps)
    {K L : ℝ} (hK : 1 ≤ K) (hL : 3 ≤ L) {N : ℕ}
    (p : ℕ → (H.stage (Fin.last H.eventCount)).Carrier) (hp0 : p 0 = x.val)
    (hpR : ∀ k < N, A.flow.scalar T (p k) ≤ (K + 1) * L * A.flow.scalar T x.val)
    (hchainU : ∀ k < N, riemannianBallOf (A.flow.metric T) (p k)
      (2 * (2 * (localPropagationRadius Cgrad /
        Real.sqrt (2 * ((K + 1) * L * A.flow.scalar T x.val))))) ⊆ U)
    (hendU : p N ∈ U)
    (hlastU : riemannianBallOf (A.flow.metric T) (p N)
      (Real.sqrt (A.flow.scalar T (p N)))⁻¹ ⊆ U)
    (hdist : ∀ k < N, riemannianEDistOf (A.flow.metric T) (p k) (p (k + 1)) <
      ENNReal.ofReal (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * ((K + 1) * L))) /
        Real.sqrt (A.flow.scalar T x.val)))
    (hyl : A.flow.scalar T x.val * (L - 1) < A.flow.scalar T (p N))
    (hyu : A.flow.scalar T (p N) < A.flow.scalar T x.val * (L + 1))
    (hT : Surgery.Topology.secondLevelTraceDepth K C2 Kc θ Ctime ≤ A.flow.scalar T x.val * T)
    (hD : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd +
      Real.sqrt (8 * (Surgery.Topology.secondLevelTraceConstant K C2 Kc * L)) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0)) *
        (3 / 2 * Surgery.Topology.secondLevelTraceConstant K C2 Kc * Surgery.Topology.secondLevelTraceDepth K C2 Kc θ Ctime)) *
      (lam + (N * (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * ((K + 1) * L)))) + 1)) <
        D) :
    ∃ first : Fin (H.eventCount + 1),
      H.time first ≤ T - Surgery.Topology.secondLevelTraceDepth K C2 Kc θ Ctime / A.flow.scalar T (p N) ∧
      ∀ z ∈ riemannianBallOf (A.flow.metric T) (p N) (Real.sqrt (A.flow.scalar T (p N)))⁻¹,
        Nonempty (Surgery.Topology.BackwardPointTrace H.toHistory first (Fin.last H.eventCount)
          (Fin.le_last first) z) := by
  set Q := A.flow.scalar T x.val with hQdef
  set Rn := A.flow.scalar T (p N) with hRndef
  set K₃ := Surgery.Topology.secondLevelTraceConstant K C2 Kc with hK₃def
  set θ₂ := Surgery.Topology.secondLevelTraceDepth K C2 Kc θ Ctime with hθ₂def
  have hK₃1 : 1 ≤ K₃ := Surgery.Topology.one_le_secondLevelTraceConstant K C2 Kc
  have hK₃6 : 6 * (K + 1) ≤ K₃ := (le_max_left _ _).trans (le_max_left _ _)
  have hK₃C : 2 * C2 ≤ K₃ := (le_max_right _ _).trans (le_max_left _ _)
  have hK₃K : Kc ≤ K₃ := (le_max_left _ _).trans (le_max_right _ _)
  have hθ₂0 : 0 < θ₂ := Surgery.Topology.secondLevelTraceDepth_pos Ctime hθ
  have hθ₂a : θ₂ ≤ θ / (6 * K₃) := min_le_left _ _
  have hθ₂b : θ₂ ≤ 1 / (3 * ((Ctime : ℝ) + 1) * K₃) := min_le_right _ _
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQpos
  have hRnQ : 2 * Q < Rn := by
    have h : 2 * Q ≤ Q * (L - 1) := by nlinarith
    linarith
  have hRnpos : 0 < Rn := by linarith
  have hqRn : q < Rn := by linarith
  obtain ⟨Wy, -⟩ := hW (p N) hendU hqRn
  have hC2 : 1 ≤ C2 := Wy.one_le_comparison_constant
  have hlast : ∀ z ∈ riemannianBallOf (A.flow.metric T) (p N) (Real.sqrt Rn)⁻¹,
      A.flow.scalar T z ≤ C2 * Rn := fun z hz =>
    (Wy.scalar_bounds z (Wy.ball_inside (DifferentialGeometry.riemannianBallOf_mono _ _ Wy.radius_lower hz))).2
  set Mb := (K + 1) * L * Q with hMbdef
  have hMb : 0 < Mb := by positivity
  set M := max (max (6 * Mb) (C2 * Rn)) (max (Kc * Q) 1) with hMdef
  have hM6 : 6 * Mb ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMC : C2 * Rn ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hMK : Kc * Q ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM1 : 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hMup : M ≤ K₃ * L * Q :=
    Surgery.Topology.max_le_secondLevel_mul hK₃6 hK₃C hK₃K hK₃1 hK hQ hL hyu hC2
  have hτ : M * (θ₂ / Rn) ≤ 3 / 2 * K₃ * θ₂ :=
    Surgery.Topology.mul_div_le_three_halves hMup hθ₂0.le hyl hL hQpos (by linarith)
  have hKφ : 0 ≤ 8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) := by
    have := hPhi.pos 0
    have := hPhi.pos 1
    positivity
  have hr₀ : localPropagationRadius Cgrad / (2 * Real.sqrt (2 * Mb)) =
      localPropagationRadius Cgrad / (2 * Real.sqrt (2 * ((K + 1) * L))) / Real.sqrt Q := by
    rw [hMbdef, show 2 * ((K + 1) * L * Q) = 2 * ((K + 1) * L) * Q by ring,
      Real.sqrt_mul (by positivity)]
    field_simp
  refine Surgery.Topology.RetainedCoreHistory.exists_trace_first_of_chain_trace_on_witness_ball_window H A x U
    a ha htrace hgradient p hp0 hMb (hqQ.trans ?_) hpR hchainU (fun k hk => ?_) hRnpos hlast hlastU
    hM6 hMC hMK hM1 hθ₂0.le ?_ (Surgery.Topology.ctime_mul_le_half Ctime.coe_nonneg hτ hθ₂b hK₃1 hθ₂0.le)
    (by
    have hpos : 0 < 6 * K₃ := by linarith
    rw [le_div_iff₀ hpos] at hθ₂a
    have h4eq : 4 * M * (θ₂ / Rn) = 4 * (M * (θ₂ / Rn)) := by ring
    rw [h4eq]
    linarith) ?_
  · calc Q = 1 * 1 * Q := by ring
      _ ≤ (K + 1) * L * Q := by
        apply mul_le_mul_of_nonneg_right _ hQpos.le
        exact mul_le_mul (by linarith) (by linarith) zero_le_one (by linarith)
  · change riemannianEDistOf _ _ _ < _
    rw [hr₀]
    exact hdist k hk
  · have hT0 : 0 ≤ T := (H.toHistory.time_nonneg _).trans A.lt.le
    rw [div_le_iff₀ hRnpos]
    have : Q * T ≤ Rn * T := mul_le_mul_of_nonneg_right (by linarith) hT0
    linarith
  · refine lt_of_le_of_lt ?_ hD
    have hsqM : Real.sqrt (8 * M) ≤ Real.sqrt (8 * (K₃ * L)) * Real.sqrt Q := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      calc 8 * M ≤ 8 * (K₃ * L * Q) := by linarith
        _ = 8 * (K₃ * L) * Q := by ring
    have hexp : Real.exp (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) * M) * (θ₂ / Rn)) ≤
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0)) * (3 / 2 * K₃ * θ₂)) := by
      apply Real.exp_le_exp.mpr
      have h9 : 9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) * M) * (θ₂ / Rn) =
          9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0)) * (M * (θ₂ / Rn)) := by ring
      rw [h9]
      exact mul_le_mul_of_nonneg_left hτ (by positivity)
    have hinvRn : (Real.sqrt Rn)⁻¹ ≤ 1 / Real.sqrt Q := by
      rw [one_div]
      exact inv_anti₀ hsQ (Real.sqrt_le_sqrt (by linarith))
    have hlp := localPropagationRadius_pos Cgrad.coe_nonneg
    have hsum : lam / Real.sqrt Q + (N * (localPropagationRadius Cgrad /
        (2 * Real.sqrt (2 * ((K + 1) * L))) / Real.sqrt Q) + (Real.sqrt Rn)⁻¹) ≤
        (lam + (N * (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * ((K + 1) * L)))) + 1)) /
          Real.sqrt Q := by
      rw [add_div, add_div, mul_div_assoc]
      linarith
    rw [hr₀]
    have hpos1 : 0 ≤ lam / Real.sqrt Q + (N * (localPropagationRadius Cgrad /
        (2 * Real.sqrt (2 * ((K + 1) * L))) / Real.sqrt Q) + (Real.sqrt Rn)⁻¹) :=
      add_nonneg (div_nonneg hlam hsQ.le) (add_nonneg (mul_nonneg (Nat.cast_nonneg N)
        (div_nonneg (div_nonneg hlp.le (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))
          hsQ.le)) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    have hexp0 := Real.exp_pos (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) * M) * (θ₂ / Rn))
    have hprod := mul_le_mul (mul_le_mul hsqM hexp hexp0.le
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hsum hpos1
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
    have heq : Real.sqrt (8 * (K₃ * L)) * Real.sqrt Q *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0)) * (3 / 2 * K₃ * θ₂)) *
        ((lam + (N * (localPropagationRadius Cgrad /
          (2 * Real.sqrt (2 * ((K + 1) * L)))) + 1)) / Real.sqrt Q) =
        Real.sqrt (8 * (K₃ * L)) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0)) * (3 / 2 * K₃ * θ₂)) *
        (lam + (N * (localPropagationRadius Cgrad /
          (2 * Real.sqrt (2 * ((K + 1) * L)))) + 1)) := by
      field_simp
    linarith

end DifferentialGeometry.RicciFlow.LongTime.Local

namespace DifferentialGeometry.RicciFlow.LongTime.Local
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem sqrt_mul_chain_radius_le_P6WB {Q K L c : ℝ} (hQ : 0 < Q) (hK : 1 ≤ K)
    (hL : 3 ≤ L) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 20) :
    Real.sqrt Q * (2 * (2 * (c / Real.sqrt (2 * ((K + 1) * L * Q))))) ≤ 2 := by
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have h1 : 1 ≤ 2 * ((K + 1) * L) := by nlinarith
  have hle : Real.sqrt Q ≤ Real.sqrt (2 * ((K + 1) * L * Q)) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_right h1 hQ.le])
  have hpos : 0 < Real.sqrt (2 * ((K + 1) * L * Q)) := hsQ.trans_le hle
  have h2 : Real.sqrt Q * (c / Real.sqrt (2 * ((K + 1) * L * Q))) ≤ c := by
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith
  nlinarith

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.exists_trace_first_on_witness_ball_of_scaled_ray_chain_window
    (H : Surgery.Topology.RetainedCoreHistory.{u}) {T : ℝ}
    (A : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (x : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen)
    (hQ : 1 ≤ A.flow.scalar T x.val) {Kc lam θ D : ℝ} {Ctime Cgrad : ℝ≥0} {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) (hlam : 0 ≤ lam) (hθ : 0 < θ)
    (U : Set (H.stage (Fin.last H.eventCount)).Carrier) (a : ℝ) (ha : a < T)
    (htrace : ∀ (N : ℕ) (p : ℕ → (H.stage (Fin.last H.eventCount)).Carrier) (δ : ℕ → ℝ)
      (M τ : ℝ), p 0 = x.val → (∀ k ≤ N, 0 < δ k) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf (A.flow.metric T) (p k) (δ k), z ∈ U) →
      (∀ k < N, p (k + 1) ∈ riemannianBallOf (A.flow.metric T) (p k) (δ k)) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf (A.flow.metric T) (p k) (δ k),
        A.flow.scalar T z ≤ M) →
      Kc * A.flow.scalar T x.val ≤ M → 1 ≤ M → 0 ≤ τ → τ ≤ T →
      (Ctime : ℝ) * M * τ ≤ 1 / 2 → 4 * M * τ ≤ θ →
      2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) * M) * τ) *
          (lam / Real.sqrt (A.flow.scalar T x.val) + ∑ k ∈ Finset.range (N + 1), δ k) < D →
      ∀ k ≤ N, ∀ z ∈ riemannianBallOf (A.flow.metric T) (p k) (δ k),
        ∃ first : Fin (H.eventCount + 1), H.time first ≤ T - τ ∧
          Nonempty (Surgery.Topology.BackwardPointTrace H.toHistory first (Fin.last H.eventCount)
            (Fin.le_last first) z))
    {q : ℝ} (hqQ : q ≤ A.flow.scalar T x.val)
    (hgradient : ∀ y ∈ U, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) T, a ≤ t →
      q < A.flow.scalar t y →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |Evolution.Curvature.scalarDifferential (A.restrictIncoming le_rfl A.lt le_rfl).flow t y v| ≤
          Cgrad * A.flow.scalar t y * Real.sqrt (A.flow.scalar t y) *
            Real.sqrt ((A.flow.metric t).inner y v v))
    {eps C1 C2 : ℝ}
    (hW : ∀ y ∈ U, q < A.flow.scalar T y →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (A.flow.metric T) eps C1 C2 y, W.capTubeHasNeckChart eps)
    {K L : ℝ} (hK : 1 ≤ K) (hL : 3 ≤ L) {N : ℕ}
    (pt : ℕ → (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) (hpt0 : pt 0 = x)
    (hptR : ∀ k < N, metricScalarAt (scaleMetric (A.flow.scalar T x.val) (zero_lt_one.trans_le hQ)
      (A.endpointTerminalLimitMetric (H.stage (Fin.last H.eventCount))).metric) (pt k) ≤
        K * L + 1)
    (hptd : ∀ k < N, riemannianEDistOf (scaleMetric (A.flow.scalar T x.val)
      (zero_lt_one.trans_le hQ)
      (A.endpointTerminalLimitMetric (H.stage (Fin.last H.eventCount))).metric) (pt k)
        (pt (k + 1)) <
      ENNReal.ofReal (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * ((K + 1) * L)))))
    (hyX : |metricScalarAt (scaleMetric (A.flow.scalar T x.val) (zero_lt_one.trans_le hQ)
      (A.endpointTerminalLimitMetric (H.stage (Fin.last H.eventCount))).metric) (pt N) - L| < 1)
    (hchainU : ∀ k < N, riemannianBallOf (A.flow.metric T) (pt k).val
      (2 * (2 * (localPropagationRadius Cgrad /
        Real.sqrt (2 * ((K + 1) * L * A.flow.scalar T x.val))))) ⊆ U)
    (hendU : (pt N).val ∈ U)
    (hlastU : riemannianBallOf (A.flow.metric T) (pt N).val
      (Real.sqrt (A.flow.scalar T (pt N).val))⁻¹ ⊆ U)
    (hT : Surgery.Topology.secondLevelTraceDepth K C2 Kc θ Ctime ≤ A.flow.scalar T x.val * T)
    (hD : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd +
      Real.sqrt (8 * (Surgery.Topology.secondLevelTraceConstant K C2 Kc * L)) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0)) *
        (3 / 2 * Surgery.Topology.secondLevelTraceConstant K C2 Kc * Surgery.Topology.secondLevelTraceDepth K C2 Kc θ Ctime)) *
      (lam + (N * (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * ((K + 1) * L)))) + 1)) <
        D) :
    ∃ first : Fin (H.eventCount + 1),
      H.time first ≤ T - Surgery.Topology.secondLevelTraceDepth K C2 Kc θ Ctime / A.flow.scalar T (pt N).val ∧
      ∀ z ∈ riemannianBallOf (A.flow.metric T) (pt N).val
        (Real.sqrt (A.flow.scalar T (pt N).val))⁻¹,
        Nonempty (Surgery.Topology.BackwardPointTrace H.toHistory first (Fin.last H.eventCount)
          (Fin.le_last first) z) := by
  have hQpos : 0 < A.flow.scalar T x.val := zero_lt_one.trans_le hQ
  have hsQ : 0 < Real.sqrt (A.flow.scalar T x.val) := Real.sqrt_pos.mpr hQpos
  have hflow (k : ℕ) : A.flow.scalar T (pt k).val = A.flow.scalar T x.val *
      metricScalarAt (scaleMetric (A.flow.scalar T x.val) (zero_lt_one.trans_le hQ)
        (A.endpointTerminalLimitMetric (H.stage (Fin.last H.eventCount))).metric) (pt k) := by
    rw [A.scaled_endpoint_scalar_eq, ← mul_assoc, mul_inv_cancel₀ hQpos.ne', one_mul]
  refine Surgery.Topology.RetainedCoreHistory.exists_trace_first_on_witness_ball_of_ray_chain_window H A x hQ
    hPhi hlam hθ U a ha htrace hqQ hgradient hW hK hL (fun k => (pt k).val) (by rw [hpt0])
    (fun k hk => ?_) hchainU hendU hlastU (fun k hk => ?_) ?_ ?_ hT hD
  · rw [hflow k]
    have h1 := mul_le_mul_of_nonneg_left (hptR k hk) hQpos.le
    have h2 : A.flow.scalar T x.val * (K * L + 1) ≤ (K + 1) * L * A.flow.scalar T x.val := by
      have : 0 ≤ A.flow.scalar T x.val * (L - 1) :=
        mul_nonneg hQpos.le (by linarith only [hL])
      linarith only [this]
    exact h1.trans h2
  · have h := hptd k hk
    rw [A.scaled_endpoint_edist_eq] at h
    have hne : ENNReal.ofReal (Real.sqrt (A.flow.scalar T x.val)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hsQ).ne'
    rw [ENNReal.ofReal_div_of_pos hsQ, ENNReal.lt_div_iff_mul_lt (Or.inl hne)
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h
  · rw [hflow N]
    have := (abs_lt.mp hyX).1
    nlinarith only [hQpos, hL, this]
  · rw [hflow N]
    have := (abs_lt.mp hyX).2
    nlinarith only [hQpos, hL, this]

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.eventually_second_level_traces_of_chain_traces_window
    (H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) (time : ℕ → ℝ)
    (A : ∀ i, ((H i).stage (Fin.last (H i).eventCount)).ClosedSlab
      ((H i).time (Fin.last (H i).eventCount)) (time i))
    (Cgrad : ℝ≥0) (q : ℕ → ℝ)
    (U : ∀ i, Set ((H i).stage (Fin.last (H i).eventCount)).Carrier)
    (a : ℕ → ℝ) (ha : ∀ i, a i < time i)
    (hgradient : ∀ i, ∀ y ∈ U i, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (time i),
      a i ≤ t → q i < (A i).flow.scalar t y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |Evolution.Curvature.scalarDifferential ((A i).restrictIncoming le_rfl (A i).lt le_rfl).flow t y v| ≤
          Cgrad * (A i).flow.scalar t y * Real.sqrt ((A i).flow.scalar t y) *
            Real.sqrt (((A i).flow.metric t).inner y v v))
    (x : ∀ i, ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (A i).flow.scalar (time i) (x i).val)
    (hqQ : ∀ i, q i ≤ (A i).flow.scalar (time i) (x i).val)
    (Rad : ℝ) (hU : ∀ i, ∀ y ∈ riemannianBallOf
      (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i))
        ((A i).endpointTerminalLimitMetric ((H i).stage (Fin.last (H i).eventCount))).metric)
      (x i) Rad, y.val ∈ U i)
    {eps C1 C2 : ℝ}
    (hW : ∀ i, ∀ y ∈ U i, q i < (A i).flow.scalar (time i) y →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((A i).flow.metric (time i)) eps C1 C2 y,
        W.capTubeHasNeckChart eps)
    {Kc lam θ : ℝ} (hlam : 0 ≤ lam) (hθ : 0 < θ) {Ctime : ℝ≥0} {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    (htime : Tendsto (fun i => (A i).flow.scalar (time i) (x i).val * time i) atTop atTop)
    (htrace : ∀ i (N : ℕ) (p : ℕ → ((H i).stage (Fin.last (H i).eventCount)).Carrier)
      (δ : ℕ → ℝ) (M τ : ℝ), p 0 = (x i).val → (∀ k ≤ N, 0 < δ k) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf ((A i).flow.metric (time i)) (p k) (δ k),
        z ∈ U i) →
      (∀ k < N, p (k + 1) ∈ riemannianBallOf ((A i).flow.metric (time i)) (p k) (δ k)) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf ((A i).flow.metric (time i)) (p k) (δ k),
        (A i).flow.scalar (time i) z ≤ M) →
      Kc * (A i).flow.scalar (time i) (x i).val ≤ M → 1 ≤ M → 0 ≤ τ → τ ≤ time i →
      (Ctime : ℝ) * M * τ ≤ 1 / 2 → 4 * M * τ ≤ θ →
      2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) * M) * τ) *
          (lam / Real.sqrt ((A i).flow.scalar (time i) (x i).val) +
            ∑ k ∈ Finset.range (N + 1), δ k) < D i →
      ∀ k ≤ N, ∀ z ∈ riemannianBallOf ((A i).flow.metric (time i)) (p k) (δ k),
        ∃ first : Fin ((H i).eventCount + 1), (H i).time first ≤ time i - τ ∧
          Nonempty (Surgery.Topology.BackwardPointTrace (H i).toHistory first (Fin.last (H i).eventCount)
            (Fin.le_last first) z))
    {f : ℕ → ℕ} (hf : StrictMono f) (Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (F : Convergence.PointedRiemannianConvergenceMaps
      ({ obj := fun i =>
          { M := ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen
            basepoint := x i
            metric := scaleMetric ((A i).flow.scalar (time i) (x i).val)
              (zero_lt_one.trans_le (hQ i))
              ((A i).endpointTerminalLimitMetric
                ((H i).stage (Fin.last (H i).eventCount))).metric } } :
        PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
    (M : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    {rho : ℝ} (g : C(Ico 0 rho, Pl.M))
    (hg : ∀ s t : Ico 0 rho, riemannianEDistOf Pl.metric (g s) (g t) = edist s t)
    (hRad : rho + 2 ≤ Rad)
    (s0 : Ico 0 rho) (hs0 : (s0 : ℝ) = 0) (hg0 : g s0 = Pl.basepoint)
    (times : ℕ → Ico 0 rho) (xs : ℕ → Pl.M) (hxs : ∀ m, xs m = g (times m)) {K : ℝ}
    (hK1 : 1 ≤ K)
    (hK : ∀ m, ∀ s : Ico 0 rho, (s : ℝ) ≤ times m →
      metricScalarAt Pl.metric (g s) ≤ K * metricScalarAt Pl.metric (g (times m)))
    (h3 : ∀ m, 3 ≤ metricScalarAt Pl.metric (g (times m))) :
    ∃ θ₂ : ℝ, 0 < θ₂ ∧ ∀ m, ∀ᶠ n in atTop, ∃ first : Fin ((H (f n)).eventCount + 1),
      (H (f n)).time first ≤ time (f n) - θ₂ /
        (A (f n)).flow.scalar (time (f n)) (F.map n (xs m)).val ∧
      ∀ z ∈ riemannianBallOf ((A (f n)).flow.metric (time (f n)))
        (F.map n (xs m)).val
        (Real.sqrt ((A (f n)).flow.scalar (time (f n)) (F.map n (xs m)).val))⁻¹,
        Nonempty (Surgery.Topology.BackwardPointTrace (H (f n)).toHistory first
          (Fin.last (H (f n)).eventCount) (Fin.le_last first) z) := by
  refine ⟨Surgery.Topology.secondLevelTraceDepth K C2 Kc θ Ctime, Surgery.Topology.secondLevelTraceDepth_pos Ctime hθ, fun m => ?_⟩
  have hL3 := h3 m
  have hρ : 0 < localPropagationRadius Cgrad /
      (2 * Real.sqrt (2 * ((K + 1) * metricScalarAt Pl.metric (g (times m))))) :=
    div_pos (localPropagationRadius_pos Cgrad.coe_nonneg) (by positivity)
  have hT0 : (0 : ℝ) ≤ times m := (times m).2.1
  obtain ⟨N, hN0, hNT⟩ := DifferentialGeometry.Analysis.Calculus.exists_nat_pos_div_lt (T := (times m : ℝ)) hρ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  obtain ⟨sk, hsk⟩ : ∃ sk : ℕ → Ico 0 rho,
      ∀ k, (sk k : ℝ) = min (k * (times m : ℝ) / N) (times m) :=
    ⟨fun k => ⟨min (k * (times m : ℝ) / N) (times m),
      le_min (by positivity) hT0, (min_le_right _ _).trans_lt (times m).2.2⟩, fun _ => rfl⟩
  have hsk0 : sk 0 = s0 := Subtype.ext (by
    rw [hsk, hs0, Nat.cast_zero, zero_mul, zero_div, min_eq_left hT0])
  have hskN : sk N = times m := Subtype.ext (by
    rw [hsk, mul_div_cancel_left₀ _ hNr.ne', min_self])
  have hskle (k : ℕ) : (sk k : ℝ) ≤ times m := by rw [hsk]; exact min_le_right _ _
  have hKset := DifferentialGeometry.Topology.isCompact_image_Iic_of_continuous g (times m)
  have href : ∀ k, (M.domain k).referenceMetric = (M.domain k).limitMetric := fun k => by
    rw [hcanonical k]
    rfl
  obtain ⟨k0, hk0⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_uniform_on_compact_of_canonical_domains
    M hcanonical _ hKset 1 one_pos
  have hE2 : ∀ᶠ n in atTop, ∀ k ∈ Finset.range N,
      riemannianEDistOf (scaleMetric ((A (f n)).flow.scalar (time (f n)) (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n)))
        ((A (f n)).endpointTerminalLimitMetric
          ((H (f n)).stage (Fin.last (H (f n)).eventCount))).metric)
        (F.map n (g (sk k))) (F.map n (g (sk (k + 1)))) <
      ENNReal.ofReal (localPropagationRadius Cgrad /
        (2 * Real.sqrt (2 * ((K + 1) * metricScalarAt Pl.metric (g (times m)))))) := by
    refine (Filter.eventually_all_finset _).mpr fun k hk => ?_
    refine Convergence.eventually_riemannianEDistOf_map_lt_of_metric_convergence M href _ _ ?_
    rw [hg]
    exact DifferentialGeometry.Topology.ray_chain_edist_lt hN0 hT0 hNT sk hsk k (Finset.mem_range.mp hk)
  have hrho0 : 0 < rho := by
    have h := s0.2.2
    rw [hs0] at h
    exact h
  have hE3 : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (N + 1),
      riemannianEDistOf (scaleMetric ((A (f n)).flow.scalar (time (f n)) (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n)))
        ((A (f n)).endpointTerminalLimitMetric
          ((H (f n)).stage (Fin.last (H (f n)).eventCount))).metric)
        (F.map n (g s0)) (F.map n (g (sk k))) < ENNReal.ofReal rho := by
    refine (Filter.eventually_all_finset _).mpr fun k _ => ?_
    refine Convergence.eventually_riemannianEDistOf_map_lt_of_metric_convergence M href _ _ ?_
    rw [hg, edist_dist, Subtype.dist_eq, Real.dist_eq, hs0, zero_sub, abs_neg,
      abs_of_nonneg (sk k).2.1]
    exact (ENNReal.ofReal_lt_ofReal_iff hrho0).mpr (sk k).2.2
  filter_upwards [eventually_ge_atTop k0, hE2, hE3,
    (hD.comp hf.tendsto_atTop).eventually_gt_atTop
      (2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * (Surgery.Topology.secondLevelTraceConstant K C2 Kc *
        metricScalarAt Pl.metric (g (times m)))) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0)) *
          (3 / 2 * Surgery.Topology.secondLevelTraceConstant K C2 Kc * Surgery.Topology.secondLevelTraceDepth K C2 Kc θ Ctime)) *
        (lam + (N * (localPropagationRadius Cgrad /
          (2 * Real.sqrt (2 * ((K + 1) * metricScalarAt Pl.metric (g (times m)))))) + 1))),
    (htime.comp hf.tendsto_atTop).eventually_ge_atTop (Surgery.Topology.secondLevelTraceDepth K C2 Kc θ Ctime)]
    with n hn hE hE3n hDn hTn
  obtain ⟨-, hscal⟩ := hk0 n hn
  have hx0 : F.map n (g s0) = x (f n) := by
    rw [hg0]
    simpa only [Convergence.PointedRiemannianConvergenceMaps.map] using F.basepoint_map n
  have hd (k : ℕ) (hk : k ≤ N) :
      riemannianEDistOf (scaleMetric ((A (f n)).flow.scalar (time (f n)) (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n)))
        ((A (f n)).endpointTerminalLimitMetric
          ((H (f n)).stage (Fin.last (H (f n)).eventCount))).metric)
        (x (f n)) (F.map n (g (sk k))) < ENNReal.ofReal rho := by
    have h := hE3n k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    rwa [hx0] at h
  have hQn : 0 < (A (f n)).flow.scalar (time (f n)) (x (f n)).val :=
    zero_lt_one.trans_le (hQ (f n))
  have hrad := sqrt_mul_chain_radius_le_P6WB (c := localPropagationRadius Cgrad) hQn hK1 hL3
    (localPropagationRadius_pos Cgrad.coe_nonneg).le
    (localPropagationRadius_le Cgrad.coe_nonneg)
  have hr0 : 0 ≤ 2 * (2 * (localPropagationRadius Cgrad /
      Real.sqrt (2 * ((K + 1) * metricScalarAt Pl.metric (g (times m)) *
        (A (f n)).flow.scalar (time (f n)) (x (f n)).val)))) :=
    mul_nonneg zero_le_two (mul_nonneg zero_le_two
      (div_nonneg (localPropagationRadius_pos Cgrad.coe_nonneg).le (Real.sqrt_nonneg _)))
  have hmem (k : ℕ) : g (sk k) ∈ g '' {s : Ico 0 rho | (s : ℝ) ≤ times m} :=
    ⟨sk k, hskle k, rfl⟩
  have hyXn : |metricScalarAt (scaleMetric ((A (f n)).flow.scalar (time (f n)) (x (f n)).val)
      (zero_lt_one.trans_le (hQ (f n))) ((A (f n)).endpointTerminalLimitMetric
        ((H (f n)).stage (Fin.last (H (f n)).eventCount))).metric) (F.map n (g (sk N))) -
      metricScalarAt Pl.metric (g (times m))| < 1 := by
    have h1 := hscal _ (hmem N)
    have hL : metricScalarAt Pl.metric (g (sk N)) = metricScalarAt Pl.metric (g (times m)) := by
      rw [hskN]
    rw [hL] at h1
    exact h1
  have hRQ : (A (f n)).flow.scalar (time (f n)) (x (f n)).val ≤
      (A (f n)).flow.scalar (time (f n)) (F.map n (g (sk N))).val := by
    have h := (abs_lt.mp hyXn).1
    rw [(A (f n)).scaled_endpoint_scalar_eq hQn] at h
    have h2 : 2 < ((A (f n)).flow.scalar (time (f n)) (x (f n)).val)⁻¹ *
        (A (f n)).flow.scalar (time (f n)) (F.map n (g (sk N))).val := by
      linarith only [h, hL3]
    have h3 := mul_lt_mul_of_pos_left h2 hQn
    rw [← mul_assoc, mul_inv_cancel₀ hQn.ne', one_mul] at h3
    linarith only [h3, hQn]
  have hlastU : riemannianBallOf ((A (f n)).flow.metric (time (f n)))
      (F.map n (g (sk N))).val
      (Real.sqrt ((A (f n)).flow.scalar (time (f n)) (F.map n (g (sk N))).val))⁻¹ ⊆ U (f n) := by
    have hsR : 0 < Real.sqrt ((A (f n)).flow.scalar (time (f n)) (F.map n (g (sk N))).val) :=
      Real.sqrt_pos.mpr (hQn.trans_le hRQ)
    have hle : Real.sqrt ((A (f n)).flow.scalar (time (f n)) (x (f n)).val) *
        (Real.sqrt ((A (f n)).flow.scalar (time (f n)) (F.map n (g (sk N))).val))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hsR]
      exact Real.sqrt_le_sqrt hRQ
    exact DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.ball_subset_of_scaled_dist_lt (A (f n)) hQn (x (f n))
      (F.map n (g (sk N))) (U (f n)) hrho0.le (inv_nonneg.mpr hsR.le) (hd N le_rfl)
      (by linarith only [hRad, hle]) (hU (f n))
  have key := Surgery.Topology.RetainedCoreHistory.exists_trace_first_on_witness_ball_of_scaled_ray_chain_window
    (H (f n)) (A (f n)) (x (f n)) (hQ (f n)) hPhi hlam hθ (U (f n)) (a (f n)) (ha (f n))
    (htrace (f n)) (hqQ (f n)) (hgradient (f n)) (hW (f n)) hK1 hL3 (N := N)
    (fun k => F.map n (g (sk k)))
    (by simpa only [hsk0] using hx0)
    (fun k _ => by
      have h1 := hscal _ (hmem k)
      have h2 := hK m (sk k) (hskle k)
      have h3 := (abs_lt.mp h1).2
      change metricScalarAt (scaleMetric ((A (f n)).flow.scalar (time (f n)) (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((A (f n)).endpointTerminalLimitMetric
          ((H (f n)).stage (Fin.last (H (f n)).eventCount))).metric) (F.map n (g (sk k))) ≤ _
      change metricScalarAt (scaleMetric ((A (f n)).flow.scalar (time (f n)) (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((A (f n)).endpointTerminalLimitMetric
          ((H (f n)).stage (Fin.last (H (f n)).eventCount))).metric) (F.map n (g (sk k))) -
          metricScalarAt Pl.metric (g (sk k)) < 1 at h3
      linarith only [h2, h3])
    (fun k hk => hE k (Finset.mem_range.mpr hk))
    hyXn
    (fun k hk => DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.ball_subset_of_scaled_dist_lt (A (f n)) hQn (x (f n))
      (F.map n (g (sk k))) (U (f n)) hrho0.le hr0 (hd k hk.le)
      (by linarith only [hRad, hrad])
      (hU (f n)))
    (hU (f n) _ ((hd N le_rfl).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith only [hRad]))))
    hlastU hTn hDn
  have hpN : F.map n (g (sk N)) = F.map n (xs m) := by rw [hskN, hxs m]
  obtain ⟨first, hfirst, hball⟩ := key
  refine ⟨first, ?_, fun z hz => hball z ?_⟩
  · change (H (f n)).time first ≤ time (f n) - Surgery.Topology.secondLevelTraceDepth K C2 Kc θ Ctime /
      (A (f n)).flow.scalar (time (f n)) (F.map n (g (sk N))).val at hfirst
    rw [hpN] at hfirst
    exact hfirst
  · rw [hpN]
    exact hz

end DifferentialGeometry.RicciFlow.LongTime.Local
