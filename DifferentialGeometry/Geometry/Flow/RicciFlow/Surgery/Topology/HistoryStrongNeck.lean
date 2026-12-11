module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessProjection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TruncatedNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryStrongNeck.Defs

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.mem_backwardSurvivorDomain_self (H : EventData.ObservedHistory.{u}) (k : Fin (H.eventCount + 1))
    (y : (H.stage k).Carrier) : y ∈ H.backwardSurvivorDomain k k le_rfl :=
  ⟨BackwardPointTrace.singleton H k y⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.historyStrongNeck_of_strongNeck (H : EventData.ObservedHistory.{u}) (k : Fin (H.eventCount + 1))
    {s : ℝ} (G : (H.stage k).IncomingSlab (H.time k) s) {eps : ℝ} {y : (H.stage k).Carrier}
    {t : ℝ} (nk : StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps y t) : H.HistoryStrongNeck k G eps y t := by
  let U := H.backwardSurvivorDomain k k le_rfl
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)
  have hR : 0 ≤ (G.flow.scalar t y)⁻¹ := inv_nonneg.mpr nk.Q_pos.le
  have hstart : H.time k ≤ t - (G.flow.scalar t y)⁻¹ :=
    (nk.time_domain ⟨le_rfl, sub_le_self _ hR⟩).1
  have hend : t < s := (nk.time_domain ⟨sub_le_self _ hR, le_rfl⟩).2
  have hreg : Ioo (t - (G.flow.scalar t y)⁻¹) t ⊆
      (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time k) s G.lt).regular :=
    fun r hr => ⟨hstart.trans_lt hr.1, hr.2.trans hend⟩
  let tk : TruncatedNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps (1 / 5) y t := TruncatedNeck.ofStrongNeck nk (by norm_num)
    (by norm_num) fun b r hr z hz v =>
      nk.comparison_jet_differentiableWithinAt_of_lt_one G.equation (by norm_num) hreg b hr z hz v
  refine ⟨k, le_rfl, G.lt, fun τ => (G.flow.metric τ).restrictOpen U,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (tk.time_domain ⟨le_rfl, sub_le_self _ (mul_nonneg (by norm_num) hR)⟩).1
  · intro j hf hl
    exact absurd (hl.trans hf) (not_le.mpr j.castSucc_lt_succ)
  · exact fun _ _ => rfl
  · exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen
      G.flow G.equation U
  · refine ⟨⟨y, H.mem_backwardSurvivorDomain_self k y⟩, rfl, ?_⟩
    exact ⟨tk.restrictOpen (x := ⟨y, H.mem_backwardSurvivorDomain_self k y⟩) (fun _ => rfl)
      (fun p _ => H.mem_backwardSurvivorDomain_self k p)⟩

end ObservedHistory

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

variable {H} {k : Fin (H.eventCount + 1)} {s : ℝ} {G : (H.stage k).IncomingSlab (H.time k) s}
  {ε ε₁ C1 C2 qcan t₀ : ℝ}

theorem StronglyCanonicalBefore.spatiallyCanonicalBefore
    (h : H.StronglyCanonicalBefore k G ε ε₁ C1 C2 qcan t₀) :
    G.SpatiallyCanonicalBefore ε C1 C2 qcan t₀ :=
  fun y t ht hR => (h y t ht hR).imp fun _ hW => hW.1

theorem StronglyCanonicalBefore.of_threshold_le {q q' : ℝ} (hq : q ≤ q')
    (h : H.StronglyCanonicalBefore k G ε ε₁ C1 C2 q t₀) :
    H.StronglyCanonicalBefore k G ε ε₁ C1 C2 q' t₀ :=
  fun y t ht hR => h y t ht (hq.trans_lt hR)

theorem stronglyCanonicalBefore_of_where_cover {S₁ S₂ S₃ : (H.stage k).Carrier → ℝ → Prop}
    (h₁ : H.StronglyCanonicalWhere k G ε ε₁ C1 C2 qcan S₁)
    (h₂ : H.StronglyCanonicalWhere k G ε ε₁ C1 C2 qcan S₂)
    (h₃ : H.StronglyCanonicalWhere k G ε ε₁ C1 C2 qcan S₃)
    (hcover : ∀ y t, S₁ y t ∨ S₂ y t ∨ S₃ y t) :
    H.StronglyCanonicalBefore k G ε ε₁ C1 C2 qcan s :=
  fun y t ht hR => (hcover y t).elim (h₁ y t ht hR) fun h => h.elim (h₂ y t ht hR) (h₃ y t ht hR)

theorem stronglyCanonicalWhere_of_canonicalBefore (k : Fin (H.eventCount + 1)) {s : ℝ}
    (G : (H.stage k).IncomingSlab (H.time k) s) {τmin : ℝ} (hε : ε ≤ ε₁) (hε₁ : ε₁ < 1 / 11)
    (hG : G.CanonicalBefore ε C1 C2 qcan τmin s) :
    H.StronglyCanonicalWhere k G ε ε₁ C1 C2 qcan
      fun y t => τmin ≤ G.flow.scalar t y * (t - H.time k) := by
  intro y t ht hR hτ
  obtain ⟨W, hW⟩ := hG y t ht hR hτ
  refine ⟨W.toSpatial, W.capTubeHasNeckChart_toSpatial hW, fun ⟨n, hn⟩ => ?_⟩
  change W.alternative.toSpatial = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n at hn
  cases halt : W.alternative with
  | neck data =>
    exact H.toHistory.historyStrongNeck_of_strongNeck k G (data.strong.mono hε hε₁)
  | cap data deep =>
    rw [halt] at hn
    cases hn
  | positive whole data sec =>
    rw [halt] at hn
    cases hn
  | round whole data =>
    rw [halt] at hn
    cases hn

theorem StronglyCanonicalWhere.mono_constants {S : (H.stage k).Carrier → ℝ → Prop}
    {C1' C2' : ℝ} (hC1 : C1 ≤ C1') (hC2 : C2 ≤ C2')
    (h : H.StronglyCanonicalWhere k G ε ε₁ C1 C2 qcan S) :
    H.StronglyCanonicalWhere k G ε ε₁ C1' C2' qcan S := by
  intro y t ht hR hS
  obtain ⟨W, hW, hn⟩ := h y t ht hR hS
  refine ⟨W.enlargeConstants hC1 hC2, hW.enlarge_constants hC1 hC2, fun ⟨n, hn'⟩ => hn ?_⟩
  change W.alternative.monoConstant (zero_lt_one.trans_le W.one_le_comparison_constant) hC2
    W.Q_pos.le = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck n at hn'
  cases halt : W.alternative with
  | neck data => exact ⟨data, rfl⟩
  | cap data deep =>
    rw [halt] at hn'
    cases hn'
  | positive whole data sec =>
    rw [halt] at hn'
    cases hn'
  | round whole data =>
    rw [halt] at hn'
    cases hn'

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
