module

public import Mathlib.Topology.Order.IsLUB
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricJetBounds
public import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.Diagonal
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.VaryingPullback
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Order.OrderClosed

public section

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem IncomingSlab.terminal_metric_sequence_bounds
    (G : P.IncomingSlab a s) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s)) :
    (∀ q : ℕ, ∀ K : Set G.terminalRegularOpen, IsCompact K →
      ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q ((G.flow.metric (τ n)).restrictOpen G.terminalRegularOpen)
          ((G.flow.metric a).restrictOpen G.terminalRegularOpen) x ≤ C) ∧
    (∀ x : G.terminalRegularOpen, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        c * ((G.flow.metric a).restrictOpen G.terminalRegularOpen).inner x v v ≤
          ((G.flow.metric (τ n)).restrictOpen G.terminalRegularOpen).inner x v v) := by
  let gRef := (G.flow.metric a).restrictOpen G.terminalRegularOpen
  let gSeq := fun n => (G.flow.metric (τ n)).restrictOpen G.terminalRegularOpen
  have hbdd : ∀ q : ℕ, ∀ K : Set G.terminalRegularOpen, IsCompact K →
      ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ K, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q (gSeq n) gRef x ≤ C := by
    intro q K hK
    have hcompact : IsCompact ((Subtype.val : G.terminalRegularOpen → P.Carrier) '' K) :=
      hK.image continuous_subtype_val
    have hsub : (Subtype.val : G.terminalRegularOpen → P.Carrier) '' K ⊆
        G.terminalRegularRegion := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    obtain ⟨C, _, hC⟩ := G.eventually_metric_jets_on_compact_regularRegion hcompact hsub q
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hτ.eventually hC)
    apply DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.cov_bdd_of_eventual hK q gSeq gRef
    refine ⟨n₀, C, fun n hn x hx => ?_⟩
    rw [DerivativeNorm.Restriction.covNorm_restrictOpen]
    exact hn₀ n hn q le_rfl x ⟨x, hx, rfl⟩
  have hlow : ∀ x : G.terminalRegularOpen, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        c * gRef.inner x v v ≤ (gSeq n).inner x v v := by
    intro x
    obtain ⟨V, c, B, _, _, _, hxV, _, _, hc, hB, _, _, heq, _, _⟩ :=
      G.exists_terminalRegular_fixed_reference_metric_jets x.property
    refine ⟨B⁻¹, inv_pos.mpr (zero_lt_one.trans_le hB), ?_⟩
    filter_upwards [hτ.eventually (Ico_mem_nhdsLT hc.2)] with n hn
    intro v
    exact (heq (τ n) hn).2 x (subset_closure hxV) v |>.1
  exact ⟨hbdd, hlow⟩

theorem IncomingSlab.exists_smooth_positive_metric_prelimit
    (G : P.IncomingSlab a s) (hne : Nonempty G.terminalRegularOpen)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ gInf : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen,
        ∀ x : G.terminalRegularOpen,
          Tendsto (fun n => ((G.flow.metric (τ (φ n))).restrictOpen
            G.terminalRegularOpen).inner x) atTop (𝓝 (gInf.inner x)) := by
  obtain ⟨hbdd, hlow⟩ := G.terminal_metric_sequence_bounds hτ
  exact Compactness.metricPreconv_gInf_of_eventual_pointwise_lower hne
    ((G.flow.metric a).restrictOpen G.terminalRegularOpen)
    (fun n => (G.flow.metric (τ n)).restrictOpen G.terminalRegularOpen) hbdd hlow

namespace IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Metric

variable {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.eventually_metricDerivNorm_source_on_compact
    (L : G.TerminalLimitMetric) {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] s, ∀ j ≤ p, ∀ x ∈ K,
      metricDerivNorm j ((G.flow.metric t).restrictOpen G.terminalRegularOpen)
        L.metric ((G.flow.metric t).restrictOpen G.terminalRegularOpen) x < ε := by
  refine Naturality.eventually_metricDerivNorm_self_of_tendsto
    (g := fun t => (G.flow.metric t).restrictOpen G.terminalRegularOpen)
    (gInf := L.metric) (s := s) p ?_ hK ε hε
  intro K hK δ hδ
  have hpoint (j : Fin (p + 1)) : ∀ᶠ t in 𝓝[<] s, ∀ x ∈ K,
      metricDerivNorm j.val ((G.flow.metric t).restrictOpen G.terminalRegularOpen)
        L.metric L.metric x < δ := by
    obtain ⟨d, hd, hb⟩ := L.converges K hK j.val δ hδ
    filter_upwards [Ioo_mem_nhdsLT hd.2] with t ht x hx
    exact hb t ht x hx
  have hall := eventually_all.mpr hpoint
  filter_upwards [hall] with t ht j hj x hx
  exact ht ⟨j, Nat.lt_succ_of_le hj⟩ x hx

theorem TerminalLimitMetric.eventually_metricDerivNormSupOn_varying_pullbacks
    (L : G.TerminalLimitMetric) {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    (V : ℕ → TopologicalSpace.Opens G.terminalRegularOpen)
    (Φ : ∀ n, X ≃ₘ⟮I, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ V n)
    (T : Set X) (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n))
    (hTU : ∀ n, T ⊆ U n)
    (himage : ∀ᶠ n in atTop, ∀ x ∈ T, (Φ n x).1 ∈ K)
    (gRef : SmoothRiemannianMetric I X) (p : ℕ)
    {C B : ℝ} (hC : 1 ≤ C) (hB : 0 ≤ B)
    {Q : ℕ → ℝ} (hQ : ∀ n, 0 < Q n) {Qmax : ℝ}
    (hQmax : ∀ᶠ n in atTop, Q n ≤ Qmax) :
    let gSource := fun n => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (((G.flow.metric (τ n)).restrictOpen G.terminalRegularOpen).restrictOpen (V n))
      (Φ n)
    (∀ᶠ n in atTop, ∀ x ∈ U n, ∀ v : TangentSpace I x,
      C⁻¹ * (gSource n).inner x v v ≤ gRef.inner x v v ∧
        gRef.inner x v v ≤ C * (gSource n).inner x v v) →
    (∀ᶠ n in atTop, ∀ x ∈ U n, ∀ j : ℕ, 1 ≤ j → j ≤ p →
      Real.sqrt (normSq0S gRef x (2 + j)
        (Convergence.CovariantDerivative.iterCov (gSource n) 2 (DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField gRef) j x)) ≤ B) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      metricDerivNormSupOn T p (scaleMetric (Q n) (hQ n) (gSource n))
        (scaleMetric (Q n) (hQ n)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (L.metric.restrictOpen (V n)) (Φ n))) gRef < ε := by
  intro gSource hequiv hjets ε hε
  let : SecondCountableTopology G.terminalRegularOpen :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  let : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  let : SigmaCompactSpace X := (Φ 0).toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold I 2 X := IsManifold.of_le (n := ∞) (by decide)
  let gSeq : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen :=
    fun n => (G.flow.metric (τ n)).restrictOpen G.terminalRegularOpen
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  have hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ j ≤ p, ∀ y ∈ K',
      metricDerivNorm j (gSeq n) L.metric L.metric y < δ := by
    intro δ hδ
    have hpoint (j : Fin (p + 1)) : ∀ᶠ n in atTop, ∀ y ∈ K',
        metricDerivNorm j.val (gSeq n) L.metric L.metric y < δ := by
      obtain ⟨d, hd, hb⟩ := L.converges K' hK' j.val δ hδ
      filter_upwards [hτ.eventually (Ioo_mem_nhdsLT hd.2)] with n hn
      intro y hy
      exact hb (τ n) hn y hy
    filter_upwards [eventually_all.mpr hpoint] with n hn
    intro j hj y hy
    exact hn ⟨j, Nat.lt_succ_of_le hj⟩ y hy
  have himage' : ∀ᶠ n in atTop, ∀ x ∈ T, (Φ n x).1 ∈ interior K' := by
    filter_upwards [himage] with n hn x hx
    exact hKK' (hn x hx)
  exact Naturality.eventually_metricDerivNormSupOn_pullbackCross_of_uniform_jets
    (I := I) p gSeq L.metric hconv V Φ T U hU hTU himage'
    gSource (fun n => rfl) gRef hC hB hQ hQmax hequiv hjets ε hε

end IncomingSlab

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
