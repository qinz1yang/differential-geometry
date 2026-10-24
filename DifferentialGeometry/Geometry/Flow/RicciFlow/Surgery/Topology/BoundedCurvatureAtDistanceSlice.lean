import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceChainCapture
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceChainBuffers
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
import DifferentialGeometry.Geometry.Neck.PinchingDatum
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Metric.LevelSetChain

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

private theorem nonempty_backwardPointTrace_of_chain_of_not_capWindowPoint_aux
    (H : RetainedCoreHistory.{u}) {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2)
    {Ctime : ℝ≥0} {qcan M Dcap Dstar θcap : ℝ} {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    (h : H.time (Fin.last H.eventCount) < H.horizon)
    (hlastA : H.toHistory.activeStage t = Fin.last H.eventCount)
    (hfinalPinch : Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
      (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    (k : Fin (H.eventCount + 1)) (hk : H.toHistory.activeStage t = k)
    {N : ℕ} (pc : ℕ → (H.toHistory.stage k).Carrier) (δ : ℕ → ℝ)
    (hδ : ∀ j ≤ N, 0 < δ j)
    (hchain : ∀ j < N, pc (j + 1) ∈ riemannianBallOf (H.toHistory.stageMetric k t) (pc j) (δ j))
    (hslabs : H.EventSlabsDerivative Ctime qcan k)
    (hfinal : ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime
      qcan t)
    (hM : 1 ≤ M) (hqcan : qcan ≤ M)
    (hspace : ∀ j ≤ N, ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric k t) (pc j) (δ j),
      metricScalarAt (H.toHistory.stageMetric k t) x ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2)
    (hDstar : Dcap ≤ Dstar) (hDmodel : Dstar ≤ p.modelRadius)
    (hθ : 4 * M * ((t : ℝ) - u) ≤ θcap)
    (hwin : 2 * StandardCap.transitionEnd + Real.sqrt (8 * M) *
      Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * ((t : ℝ) - u)) *
        ∑ i ∈ Finset.range (N + 1), δ i < Dcap)
    (hnot : ¬ H.CapWindowPoint records k (pc 0) t Dcap θcap) :
    ∀ j ≤ N, ∀ z ∈ riemannianBallOf (H.toHistory.stageMetric k t) (pc j) (δ j),
      Nonempty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u) k
        (hk ▸ H.toHistory.activeStage_mono hut) z) := by
  subst hk
  intro j hj z hz
  by_contra hne
  exact hnot (H.capWindowPoint_of_chain_point_without_trace_of_activeStage_eq_last records hcan
    hscale hacc hphi hpinch hut h hlastA hfinalPinch pc δ hδ hchain z ⟨j, hj, hz⟩
    (not_nonempty_iff.mp hne) hslabs hfinal hM hqcan hspace htime hDstar hDmodel hθ hwin)

private theorem sum_range_ite_add {Nc N : ℕ} (a b : ℕ → ℝ) :
    ∑ j ∈ Finset.range (Nc + N + 1), (if j < Nc then a j else b (j - Nc)) =
      ∑ j ∈ Finset.range Nc, a j + ∑ j ∈ Finset.range (N + 1), b j := by
  rw [show Nc + N + 1 = Nc + (N + 1) by ring, Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem append_chain_properties {α : Type u}
    (B : α → ℝ → Set α) (f : α → ℝ) {Nc N : ℕ}
    (pc pp : ℕ → α) (δc δ : ℕ → ℝ) (h0 : pp 0 = pc Nc)
    (hδc : ∀ j < Nc, 0 < δc j) (hδ : ∀ j ≤ N, 0 < δ j)
    (hchainc : ∀ j < Nc, pc (j + 1) ∈ B (pc j) (δc j))
    (hchain : ∀ j < N, pp (j + 1) ∈ B (pp j) (δ j))
    {Mc M : ℝ} (hMc : ∀ j < Nc, ∀ z ∈ B (pc j) (δc j), f z ≤ Mc)
    (hM : ∀ j ≤ N, ∀ z ∈ B (pp j) (δ j), f z ≤ M) (hMcM : Mc ≤ M) :
    let P : ℕ → α := fun j => if j < Nc then pc j else pp (j - Nc)
    let Δ : ℕ → ℝ := fun j => if j < Nc then δc j else δ (j - Nc)
    (∀ j ≤ Nc + N, 0 < Δ j) ∧
      (∀ j < Nc + N, P (j + 1) ∈ B (P j) (Δ j)) ∧
      (∀ j ≤ Nc + N, ∀ z ∈ B (P j) (Δ j), f z ≤ M) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    by_cases hjc : j < Nc
    · rw [ite_eq_left hjc]
      exact hδc j hjc
    · rw [ite_eq_right hjc]
      exact hδ _ (by omega)
  · intro j hj
    by_cases hjc : j < Nc
    · rw [ite_eq_left hjc, ite_eq_left hjc]
      by_cases hjc' : j + 1 < Nc
      · rw [ite_eq_left hjc']
        exact hchainc j hjc
      · rw [ite_eq_right hjc', show j + 1 - Nc = 0 by omega, h0,
          show Nc = j + 1 by omega]
        exact hchainc j (by omega)
    · rw [ite_eq_right hjc, ite_eq_right hjc,
        ite_eq_right (show ¬ (j + 1 < Nc) by omega),
        show j + 1 - Nc = j - Nc + 1 by omega]
      exact hchain (j - Nc) (by omega)
  · intro j hj z hz
    by_cases hjc : j < Nc
    · rw [ite_eq_left hjc, ite_eq_left hjc] at hz
      exact (hMc j hjc z hz).trans hMcM
    · rw [ite_eq_right hjc, ite_eq_right hjc] at hz
      exact hM _ (by omega) z hz

theorem chain_traces_of_not_capWindowPoint_of_incomingSlab
    (H : RetainedCoreHistory.{u}) (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {t : ℝ} (ht : H.time (Fin.last H.eventCount) < t) (hts : t < s)
    {p : CutoffParameters} (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2)
    {Ctime : ℝ≥0} {qcan Dcap Dstar θ : ℝ} {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    (hpinchG : Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi)
    (hslabs : H.EventSlabsDerivative Ctime qcan (Fin.last H.eventCount))
    (hderG : G.DerivativeBoundBefore Ctime qcan t)
    (hDstar : Dcap ≤ Dstar) (hDmodel : Dstar ≤ p.modelRadius)
    (y : (H.stage (Fin.last H.eventCount)).Carrier)
    (hnot : ¬ H.CapWindowPoint records (Fin.last H.eventCount) y t Dcap θ)
    {Nc : ℕ} (pc : ℕ → (H.stage (Fin.last H.eventCount)).Carrier) (δc : ℕ → ℝ) (hpc0 : pc 0 = y)
    (hδc : ∀ k < Nc, 0 < δc k)
    (hchainc : ∀ k < Nc, pc (k + 1) ∈
      riemannianBallOf ((G.closedPrefix t ht hts).flow.base.metric t) (pc k) (δc k))
    {Mc lamc : ℝ}
    (hMc : ∀ k < Nc, ∀ z ∈ riemannianBallOf ((G.closedPrefix t ht hts).flow.base.metric t)
      (pc k) (δc k), (G.closedPrefix t ht hts).flow.scalar t z ≤ Mc)
    (hlamc : ∑ k ∈ Finset.range Nc, δc k ≤ lamc) :
    ∀ (N : ℕ) (pp : ℕ → (H.stage (Fin.last H.eventCount)).Carrier) (δ : ℕ → ℝ) (M τ : ℝ),
      pp 0 = pc Nc → (∀ k ≤ N, 0 < δ k) →
      (∀ k < N, pp (k + 1) ∈
        riemannianBallOf ((G.closedPrefix t ht hts).flow.base.metric t) (pp k) (δ k)) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf ((G.closedPrefix t ht hts).flow.base.metric t)
        (pp k) (δ k), (G.closedPrefix t ht hts).flow.scalar t z ≤ M) →
      Mc ≤ M → qcan ≤ M → 1 ≤ M → 0 ≤ τ → τ ≤ t →
      (Ctime : ℝ) * M * τ ≤ 1 / 2 → 4 * M * τ ≤ θ →
      2 * StandardCap.transitionEnd + Real.sqrt (8 * M) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * τ) *
          (lamc + ∑ k ∈ Finset.range (N + 1), δ k) < Dcap →
      ∀ k ≤ N, ∀ z ∈ riemannianBallOf ((G.closedPrefix t ht hts).flow.base.metric t)
        (pp k) (δ k),
        ∃ first : Fin (H.eventCount + 1), H.time first ≤ t - τ ∧
          Nonempty (BackwardPointTrace H.toHistory first (Fin.last H.eventCount)
            (Fin.le_last first) z) := by
  intro N pp δ M τ h0 hδ hch hb hMcM hq hM1 hτ0 hτt hC h4 hD k hk z hz
  have hHt : H.horizon ≤ t := hend ▸ ht.le
  set S := G.closedPrefix t ht hts with hSdef
  set H' := H.extendHorizon t hHt S hG with hH'def
  have hh : H'.time (Fin.last H'.eventCount) < H'.horizon := ht
  let t' : Icc (0 : ℝ) H'.toHistory.horizon := ⟨t, H'.horizon_nonneg, le_rfl⟩
  have hu0 : 0 ≤ t - τ := sub_nonneg.mpr hτt
  let u' : Icc (0 : ℝ) H'.toHistory.horizon := ⟨t - τ, hu0, by
    change t - τ ≤ t
    exact sub_le_self t hτ0⟩
  have hut : u' ≤ t' := by
    change t - τ ≤ t
    exact sub_le_self t hτ0
  have hlastA : H'.toHistory.activeStage t' = Fin.last H.eventCount :=
    H.activeStage_extendHorizon_eq_last hHt S hG t' ht.le
  obtain ⟨h, hfp⟩ := RetainedCoreHistory.extendHorizon_finalSlab_phiAlmostNonnegative
    (H := H) (G := G) (hG := hG) (T := t) (hHT := hHt) (hT := ht) (hTs := hts) hpinchG
  have hmet : H'.toHistory.stageMetric (Fin.last H.eventCount) t = S.flow.base.metric t :=
    H.stageMetric_extendHorizon_last hHt S hG ht t
  let records' : ∀ i : Fin H'.eventCount, GeometricCutoffRecord H'.toHistory i p :=
    fun i => (records i).extendHorizon t hHt S hG
  let P : ℕ → (H.stage (Fin.last H.eventCount)).Carrier := fun j =>
    if j < Nc then pc j else pp (j - Nc)
  let Δ : ℕ → ℝ := fun j => if j < Nc then δc j else δ (j - Nc)
  have hP0 : P 0 = y := by
    by_cases hN : 0 < Nc
    · exact (ite_eq_left hN).trans hpc0
    · have : Nc = 0 := by omega
      change (if 0 < Nc then pc 0 else pp (0 - Nc)) = y
      rw [ite_eq_right hN, Nat.zero_sub, h0, this, hpc0]
  obtain ⟨hΔ, hchainP', hspaceP'⟩ := append_chain_properties
    (Nc := Nc) (N := N) (Mc := Mc) (M := M)
    (fun x r => riemannianBallOf (S.flow.base.metric t) x r) (S.flow.scalar t)
    pc pp δc δ h0 hδc hδ hchainc hch hMc hb hMcM
  have hchainP : ∀ j < Nc + N, P (j + 1) ∈
      riemannianBallOf (H'.toHistory.stageMetric (Fin.last H.eventCount) t) (P j) (Δ j) := by
    as_aux_lemma =>
      intro j hj
      rw [hmet]
      exact hchainP' j hj
  have hspaceP : ∀ j ≤ Nc + N, ∀ w ∈ riemannianBallOf
      (H'.toHistory.stageMetric (Fin.last H.eventCount) t) (P j) (Δ j),
      metricScalarAt (H'.toHistory.stageMetric (Fin.last H.eventCount) t) w ≤ M := by
    as_aux_lemma =>
      intro j hj w hw
      rw [hmet] at hw ⊢
      exact hspaceP' j hj w hw
  have hsum : ∑ j ∈ Finset.range (Nc + N + 1), Δ j ≤ lamc + ∑ j ∈ Finset.range (N + 1), δ j := by
    have := sum_range_ite_add (Nc := Nc) (N := N) δc δ
    change ∑ j ∈ Finset.range (Nc + N + 1), (if j < Nc then δc j else δ (j - Nc)) ≤ _
    rw [this]
    exact _root_.add_le_add hlamc le_rfl
  have htu : (t' : ℝ) - u' = τ := by
    change t - (t - τ) = τ
    exact sub_sub_cancel t τ
  have hnot' : ¬ H'.CapWindowPoint records' (Fin.last H.eventCount) (P 0) t Dcap θ := by
    as_aux_lemma =>
      rw [hP0]
      rintro ⟨j, hl, A, b, xw, h1, h2, h3⟩
      exact hnot ⟨j, hl, ⟨A.point, A.endpoint_eq, A.crossing⟩, b, xw, h1, h2, h3⟩
  have hres : Nonempty (BackwardPointTrace H'.toHistory (H'.toHistory.activeStage u')
      (Fin.last H.eventCount) (hlastA ▸ H'.toHistory.activeStage_mono hut) z) := by
    as_aux_lemma =>
      exact nonempty_backwardPointTrace_of_chain_of_not_capWindowPoint_aux H' records'
        (fun i b => hcan i b) (fun i b w => hscale i b w) hacc hphi hpinch hut hh hlastA hfp
        (Fin.last H.eventCount) hlastA P Δ hΔ hchainP hslabs
        (RetainedCoreHistory.extendHorizon_finalSlab_derivativeBoundBefore (H := H) (G := G)
          (hG := hG) (T := t) (hHT := hHt) (hT := ht) (hTs := hts) hderG le_rfl hh)
        hM1 hq hspaceP (by rw [htu]; exact hC) hDstar hDmodel (by rw [htu]; exact h4)
        (by
          rw [htu]
          refine lt_of_le_of_lt ?_ hD
          have hs0 : 0 ≤ Real.sqrt (8 * M) *
              Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * τ) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
          exact _root_.add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hs0))
        hnot' (Nc + k) (by omega) z (by
          rw [hmet]
          change z ∈ riemannianBallOf (S.flow.base.metric t)
            (if Nc + k < Nc then pc (Nc + k) else pp (Nc + k - Nc))
            (if Nc + k < Nc then δc (Nc + k) else δ (Nc + k - Nc))
          rw [ite_eq_right (show ¬ (Nc + k < Nc) by omega),
            ite_eq_right (show ¬ (Nc + k < Nc) by omega), Nat.add_sub_cancel_left]
          exact hz)
  obtain ⟨A⟩ := hres
  refine ⟨H'.toHistory.activeStage u', ?_, ⟨⟨A.point, A.endpoint_eq, A.crossing⟩⟩⟩
  exact H'.toHistory.activeStage_time_le u'

end RetainedCoreHistory

private theorem ceil_mul_le {ℓ r₀ : ℝ} (hℓ : 0 ≤ ℓ) (hr₀ : 0 < r₀) :
    ((⌈ℓ / (r₀ / 2)⌉₊ + 1 : ℕ) : ℝ) * r₀ ≤ 2 * ℓ + 2 * r₀ := by
  have h1 : ((⌈ℓ / (r₀ / 2)⌉₊ : ℕ) : ℝ) < ℓ / (r₀ / 2) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hℓ (by positivity))
  have h2 : ℓ / (r₀ / 2) * r₀ = 2 * ℓ := by field_simp
  push_cast
  nlinarith

private theorem div_ceil_lt {ℓ r₀ : ℝ} (hr₀ : 0 < r₀) :
    ℓ / ((⌈ℓ / (r₀ / 2)⌉₊ + 1 : ℕ) : ℝ) < r₀ := by
  have hN : (0 : ℝ) < ((⌈ℓ / (r₀ / 2)⌉₊ + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hN]
  have h1 : ℓ / (r₀ / 2) ≤ ((⌈ℓ / (r₀ / 2)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h2 : ℓ = ℓ / (r₀ / 2) * (r₀ / 2) := by field_simp
  push_cast
  nlinarith

theorem OrientedThreeStage.ClosedSlab.exists_rebase_chain {P : OrientedThreeStage.{u}}
    {a T : ℝ} (A : P.ClosedSlab a T) (Cgrad : ℝ≥0) {q : ℝ} (hq : 0 < q)
    (hgradient : ∀ y, ∀ t ∈ Ioo a T, q < A.flow.scalar t y →
      ∀ v : TangentSpace ThreeModel y,
        |scalarDifferential (A.restrictIncoming le_rfl A.lt le_rfl).flow t y v| ≤
          Cgrad * A.flow.scalar t y * Real.sqrt (A.flow.scalar t y) *
            Real.sqrt ((A.flow.base.metric t).inner y v v))
    (y z : P.Carrier) {r : ℝ}
    (hyz : riemannianEDistOf (A.flow.base.metric T) y z < ENNReal.ofReal r)
    (hz : max q (A.flow.scalar T y) ≤ A.flow.scalar T z) :
    ∃ (x : P.Carrier) (Nc : ℕ) (pc : ℕ → P.Carrier),
      A.flow.scalar T x = max q (A.flow.scalar T y) ∧
      riemannianEDistOf (A.flow.base.metric T) y x < ENNReal.ofReal r ∧
      pc 0 = y ∧ pc Nc = x ∧
      (∀ k < Nc, pc (k + 1) ∈ riemannianBallOf (A.flow.base.metric T) (pc k)
        (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * max q (A.flow.scalar T y))))) ∧
      (∀ k < Nc, ∀ w ∈ riemannianBallOf (A.flow.base.metric T) (pc k)
        (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * max q (A.flow.scalar T y)))),
        A.flow.scalar T w ≤ 6 * max q (A.flow.scalar T y)) ∧
      (Nc : ℝ) * (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * max q (A.flow.scalar T y))))
        ≤ 2 * r + 2 * (localPropagationRadius Cgrad /
          (2 * Real.sqrt (2 * max q (A.flow.scalar T y)))) := by
  let f : P.Carrier → ℝ := fun x => A.flow.scalar T x
  have hf : ContMDiff ThreeModel 𝓘(ℝ, ℝ) 1 f :=
    (scalarSmoothOfSolution A.flow T).of_le (by decide)
  have hcont : Continuous f := hf.continuous
  have hsub : IsCompact {x : P.Carrier | f x ≤ q} :=
    (isClosed_le hcont continuous_const).isCompact
  have hg : RiemannianMetricComplete (A.flow.base.metric T) := by
    refine ⟨?_⟩
    infer_instance
  have hball : ∀ (z : P.Carrier) (Q : ℝ), 0 < Q → q ≤ Q → f z ≤ Q →
      ∀ y : P.Carrier, riemannianEDistOf (A.flow.base.metric T) z y <
        ENNReal.ofReal
          (DifferentialGeometry.Geometry.Metric.propagationRadius (Cgrad : ℝ) /
            (2 * Real.sqrt (2 * Q))) → f y ≤ 6 * Q := by
    intro z Q hQ hqQ hzQ y hy
    have hy' : y ∈ riemannianBallOf (A.flow.base.metric T) z
        (DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius
            (Cgrad : ℝ) / (2 * Real.sqrt (2 * Q))) := by
      change riemannianEDistOf (A.flow.base.metric T) z y <
        ENNReal.ofReal
          (DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius
            (Cgrad : ℝ) / (2 * Real.sqrt (2 * Q)))
      simpa [DifferentialGeometry.Geometry.Metric.propagationRadius,
        DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius]
        using hy
    exact A.scalar_le_six_mul_on_ball_of_gradient_bound Cgrad hQ hqQ hgradient z hzQ y hy'
  obtain ⟨x, N, pc, hx, hxz, hpc0, hpcN, hchain, hstep, hbudget⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_chain_to_level_set_of_scalar_bound
      (A.flow.base.metric T) hg f hf hq Cgrad.coe_nonneg hsub hball hyz hz
  refine ⟨x, N, pc, hx, hxz, hpc0, hpcN, ?_, ?_, ?_⟩
  · exact hchain
  · exact hstep
  · exact hbudget

end DifferentialGeometry.RicciFlow.Surgery.Topology
