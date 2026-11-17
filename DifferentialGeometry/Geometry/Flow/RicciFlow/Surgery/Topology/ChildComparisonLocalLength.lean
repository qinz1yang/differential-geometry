module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildComparisonMetric
public import DifferentialGeometry.Geometry.Metric.DistancePullback
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace G N] [IsManifold I ∞ M] [IsManifold J ∞ N]

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

theorem inclusion_edist_le (c : ConnectedComponents (H.stage i.succ).Carrier)
    (b : G.ChildBoundary c) (u v : (G.static b.1).witness.Output) :
    riemannianEDistOf (H.event i).outputMetric
        ((G.static b.1).inclusion u) ((G.static b.1).inclusion v) ≤
      riemannianEDistOf (G.static b.1).witness.metric u v := by
  have hld : IsLocalDiffeomorph ThreeModel ThreeModel ∞
      ((G.static b.1).inclusion : (G.static b.1).witness.Output →
        (H.stage i.succ).Carrier) := by
    obtain ⟨Q, hQng, hQns, hQimm⟩ := (G.static b.1).inclusion_smooth.isImmersion
    refine DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
      (G.static b.1).inclusion_smooth.contMDiff (fun x => ?_) (by simp)
    exact DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
      ThreeModel ThreeModel _ x ⟨Q, hQng, hQns, hQimm x⟩
  have h := DifferentialGeometry.Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph
    (G.static b.1).witness.metric
    (H.event i).outputMetric
    ((G.static b.1).inclusion : (G.static b.1).witness.Output →
      (H.stage i.succ).Carrier) hld
    (c := 1) one_pos (fun x v => by
      simpa only [one_mul] using ((G.static b.1).inclusion_metric x v v).ge) u v
  simpa using h

def LocalEDistComparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (s₀ : ℝ) (ell : ℝ → ℝ) : Prop :=
  ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x ∈ (Kc c).support.region,
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
        ((Kc c).canonicalWholeParentMap y) ((Kc c).canonicalWholeParentMap z) ≤
      ENNReal.ofReal (ell s) * riemannianEDistOf
        ((H.stage i.castSucc).componentMetric
          ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) y z

def LocalTerminalEDistComparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) : Prop :=
  ∀ c, ∀ x ∈ (Kc c).support.region, ∃ U ∈ 𝓝 x,
    (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
    ∀ y ∈ U, ∀ z ∈ U,
      ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
      ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
      riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
        ((Kc c).canonicalWholeParentMap y) ((Kc c).canonicalWholeParentMap z) ≤
      riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩

def LocalTerminalParentEDistComparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (s₀ : ℝ) (ell : ℝ → ℝ) : Prop :=
  ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x ∈ (Kc c).support.region, ∃ U ∈ 𝓝 x,
    (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
    ∀ y ∈ U, ∀ z ∈ U,
      ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
      ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
      riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩ ≤
      ENNReal.ofReal (ell s) * riemannianEDistOf
        ((H.stage i.castSucc).componentMetric
          ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) y z

theorem localEDistComparison_of_terminal_comparisons
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    {s₀ : ℝ} {ell : ℝ → ℝ}
    (hcollapse : G.LocalTerminalEDistComparison Kc)
    (hconvergence : G.LocalTerminalParentEDistComparison Kc s₀ ell) :
    G.LocalEDistComparison Kc s₀ ell := by
  intro c s hs x hx
  obtain ⟨U, hU, hterm, hU'⟩ := hcollapse c x hx
  obtain ⟨V, hV, hterm', hV'⟩ := hconvergence c s hs x hx
  exact ⟨U ∩ V, Filter.inter_mem hU hV, fun y hy z hz =>
    (hU' y hy.1 z hz.1 (hterm y hy.1) (hterm z hz.1)).trans
      (hV' y hy.2 z hz.2 (hterm' y hy.2) (hterm' z hz.2))⟩

theorem localLengthComparison_of_localEDistComparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ)) {ell : ℝ → ℝ}
    (hlocal : G.LocalEDistComparison Kc s₀ ell)
    (hell : ∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s)
    (htend : Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1)) :
    G.LocalLengthComparison Kc := by
  refine ⟨s₀, hs₀, ell, hell, htend, ?_⟩
  intro c s hs x hx
  obtain ⟨U, hU, hU'⟩ := hlocal c s hs x hx
  exact ⟨U, hU, fun a b γ _ _ hmap _ =>
    DifferentialGeometry.Geometry.riemannianCurveVariation_comp_le_of_mapsTo _ _ _ U hU' γ a b hmap⟩

theorem localLengthComparison_of_terminal_comparisons
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ)) {ell : ℝ → ℝ}
    (hcollapse : G.LocalTerminalEDistComparison Kc)
    (hconvergence : G.LocalTerminalParentEDistComparison Kc s₀ ell)
    (hell : ∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s)
    (htend : Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1)) :
    G.LocalLengthComparison Kc :=
  G.localLengthComparison_of_localEDistComparison Kc hs₀
    (G.localEDistComparison_of_terminal_comparisons Kc hcollapse hconvergence) hell htend

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology
