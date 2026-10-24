import Mathlib
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
import DifferentialGeometry.Geometry.Metric.DerivativeScaleENorm
import DifferentialGeometry.Topology.SigmaCompactOpen
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.VaryingPullback

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

private local instance terminalSigmaCompact : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

private local instance terminalOpenSigmaCompact
    (V : TopologicalSpace.Opens G.terminalRegularOpen) : SigmaCompactSpace V :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel V.isOpen)

private local instance pullbackCompleteSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

private local instance terminalC1 : IsManifold ThreeModel 1 G.terminalRegularOpen :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance terminalC2 : IsManifold ThreeModel 2 G.terminalRegularOpen :=
  IsManifold.of_le (n := ∞) (by decide)

theorem TerminalLimitMetric.eventually_metricDerivNorm_source_on_compact
    (L : G.TerminalLimitMetric) {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] s, ∀ j ≤ p, ∀ x ∈ K,
      metricDerivNorm j ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen)
        L.metric ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) x < ε := by
  refine eventually_metricDerivNorm_self_of_tendsto
    (g := fun t => (G.flow.base.metric t).restrictOpen G.terminalRegularOpen)
    (gInf := L.metric) (s := s) p ?_ hK ε hε
  intro K hK δ hδ
  have hpoint (j : Fin (p + 1)) : ∀ᶠ t in 𝓝[<] s, ∀ x ∈ K,
      metricDerivNorm j.val ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen)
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
    (Φ : ∀ n, X ≃ₘ⟮I, ThreeModel⟯ V n)
    (T : Set X) (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n))
    (hTU : ∀ n, T ⊆ U n)
    (himage : ∀ᶠ n in atTop, ∀ x ∈ T, (Φ n x).1 ∈ K)
    (gRef : SmoothRiemannianMetric I X) (p : ℕ)
    {C B : ℝ} (hC : 1 ≤ C) (hB : 0 ≤ B)
    {Q : ℕ → ℝ} (hQ : ∀ n, 0 < Q n) {Qmax : ℝ}
    (hQmax : ∀ᶠ n in atTop, Q n ≤ Qmax) :
    let gSource := fun n => Diffeomorph.pullbackMetricCross
      (((G.flow.base.metric (τ n)).restrictOpen G.terminalRegularOpen).restrictOpen (V n))
      (Φ n)
    (∀ᶠ n in atTop, ∀ x ∈ U n, ∀ v : TangentSpace I x,
      C⁻¹ * (gSource n).inner x v v ≤ gRef.inner x v v ∧
        gRef.inner x v v ≤ C * (gSource n).inner x v v) →
    (∀ᶠ n in atTop, ∀ x ∈ U n, ∀ j : ℕ, 1 ≤ j → j ≤ p →
      Real.sqrt (normSq0S gRef x (2 + j)
        (iterCov (gSource n) 2 (metricTensorField gRef) j x)) ≤ B) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      metricDerivNormSupOn T p (scaleMetric (Q n) (hQ n) (gSource n))
        (scaleMetric (Q n) (hQ n)
          (Diffeomorph.pullbackMetricCross (L.metric.restrictOpen (V n)) (Φ n))) gRef < ε := by
  intro gSource hequiv hjets ε hε
  let : SigmaCompactSpace X := (Φ 0).toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold I 2 X := IsManifold.of_le (n := ∞) (by decide)
  let gSeq : ℕ → SmoothRiemannianMetric ThreeModel G.terminalRegularOpen :=
    fun n => (G.flow.base.metric (τ n)).restrictOpen G.terminalRegularOpen
  let : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace ThreeSpace G.terminalRegularOpen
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
  exact eventually_metricDerivNormSupOn_pullbackCross_of_uniform_jets
    (I := I) hK' p gSeq L.metric hconv V Φ T U hU hTU himage'
    gSource (fun n => rfl) gRef hC hB hQ hQmax hequiv hjets ε hε

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
