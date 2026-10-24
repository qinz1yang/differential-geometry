import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import DifferentialGeometry.Geometry.Metric.BilinearPerturbation
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Metric.Distance.Convergence
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Topology.SigmaCompactOpen
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalRegionConvexity

set_option autoImplicit false

noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private local instance terminalSigmaCompact {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

private local instance terminalC1 {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) : IsManifold ThreeModel 1 G.terminalRegularOpen :=
  IsManifold.of_le (n := ∞) (by decide)

private local instance terminalC2 {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) : IsManifold ThreeModel 2 G.terminalRegularOpen :=
  IsManifold.of_le (n := ∞) (by decide)

theorem OrientedThreeStage.IncomingSlab.TerminalLimitMetric.eventually_ambient_edist_le
    {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) (L : G.TerminalLimitMetric)
    (x y : G.terminalRegularOpen)
    (hfin : riemannianEDistOf L.metric x y ≠ ⊤)
    (η : ℝ) (hη : 0 < η) :
    ∃ d ∈ Ico a s, ∀ t ∈ Ioo d s,
      riemannianEDistOf (G.flow.base.metric t) x.val y.val ≤
        riemannianEDistOf L.metric x y + ENNReal.ofReal η := by
  let g' : ℝ → SmoothRiemannianMetric ThreeModel G.terminalRegularOpen :=
    fun t => (G.flow.base.metric t).restrictOpen G.terminalRegularOpen
  have hconv : ∀ K : Set G.terminalRegularOpen, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝[<] s, ∀ x ∈ K, ∀ v : TangentSpace ThreeModel x,
        |(g' t).inner x v v - L.metric.inner x v v| ≤ ε * L.metric.inner x v v := by
    intro K hK ε hε
    obtain ⟨d, hd, hb⟩ := L.converges K hK 0 ε hε
    filter_upwards [Ioo_mem_nhdsLT hd.2] with t ht
    intro x hx v
    have hlt := hb t ht x hx
    have h := metricDifference_abs_le (I := ThreeModel) (g' t) L.metric L.metric x v v
    have hsq : Real.sqrt (L.metric.inner x v v) * Real.sqrt (L.metric.inner x v v) =
        L.metric.inner x v v := Real.mul_self_sqrt (metric_inner_self_nonneg L.metric x v)
    refine h.trans ?_
    calc
      metricDerivNorm 0 (g' t) L.metric L.metric x *
          Real.sqrt (L.metric.inner x v v) * Real.sqrt (L.metric.inner x v v) =
          metricDerivNorm 0 (g' t) L.metric L.metric x * L.metric.inner x v v := by
        rw [mul_assoc, hsq]
      _ ≤ ε * L.metric.inner x v v :=
        mul_le_mul_of_nonneg_right hlt.le (metric_inner_self_nonneg L.metric x v)
  have hgen := eventually_edist_le_of_tendsto_inner (I := ThreeModel) hconv hfin hη
  have hex : ∀ᶠ t in 𝓝[<] s,
      riemannianEDistOf (G.flow.base.metric t) x.val y.val ≤
        riemannianEDistOf L.metric x y + ENNReal.ofReal η := by
    filter_upwards [hgen] with t ht
    have hle : riemannianEDistOf (G.flow.base.metric t) x.val y.val ≤
        riemannianEDistOf (g' t) x y := by
      have htop : riemannianEDistOf ((G.flow.base.metric t).restrictOpen
          (⊤ : TopologicalSpace.Opens P.Carrier)) ⟨x.val, mem_univ _⟩ ⟨y.val, mem_univ _⟩ =
          riemannianEDistOf (G.flow.base.metric t) x.val y.val :=
        riemannianEDistOf_restrictOpen_of_isClosed (G.flow.base.metric t) ⊤ isClosed_univ _ _
      rw [← htop]
      exact riemannianEDistOf_restrictOpen_le_of_subset (G.flow.base.metric t) le_top x y
    exact hle.trans ht
  exact (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset G.lt).mp hex

end DifferentialGeometry.RicciFlow.Surgery.Topology
