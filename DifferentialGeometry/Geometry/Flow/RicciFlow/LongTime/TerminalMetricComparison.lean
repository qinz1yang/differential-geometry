module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BufferedTransfer.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StaticMetricApproximation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarDerivativeBounds
public import DifferentialGeometry.Topology.Manifold.CurveTransversality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingScalar
public import DifferentialGeometry.Topology.Filter.AtTop
public import DifferentialGeometry.Geometry.Metric.Convergence.TerminalComparison
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : OrientedThreeStage.{u}} {a s : ℝ}

theorem scalar_differential_restrictOpen (G : P.IncomingSlab a s) (g : P.Metric)
    (x : G.terminalRegularOpen) (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ)
      (metricScalarAt (g.restrictOpen G.terminalRegularOpen)) x v) =
      (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt g) x.val v) := by
  have : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 G.terminalRegularOpen := IsManifold.of_le (n := ∞) (by decide)
  have heq : metricScalarAt (g.restrictOpen G.terminalRegularOpen) =
      (metricScalarAt g) ∘ (Subtype.val : G.terminalRegularOpen → P.Carrier) := by
    funext y
    exact RicciRestriction.metricScalarAt_restrictOpen g G.terminalRegularOpen y
  rw [heq, mfderiv_comp x ((metricScalar_smooth g).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val : ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (Subtype.val : G.terminalRegularOpen → P.Carrier)).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, DifferentialGeometry.mfderiv_subtype_val_apply]

end Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

namespace RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem eventually_comparison_of_terminal (E : MetricCutCapEvent P Q a s)
    (J : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier Q.Carrier ∞)
    (U : Opens P.Carrier) {K : Set P.Carrier} (hK : IsCompact K)
    (hUK : (U : Set P.Carrier) ⊆ K) (hKJ : K ⊆ J.source)
    (hKΩ : K ⊆ E.incoming.terminalRegularOpen)
    (hiso : ∀ (x : P.Carrier) (hx : x ∈ E.incoming.terminalRegularOpen), x ∈ K →
      ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        E.outputMetric.inner (J x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x w) = E.terminal.metric.inner ⟨x, hx⟩ v w)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] s, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => E.incoming.flow.metric t)
      (fun _ => E.outputMetric) J U {0} k δ) := by
  classical
  let Ω := E.incoming.terminalRegularOpen
  have : SigmaCompactSpace Ω :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel Ω.isOpen)
  have : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 P.Carrier := IsManifold.of_le (n := ∞) (by decide)
  let K' : Set Ω := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := by
    rw [Subtype.isCompact_iff]
    change IsCompact (Subtype.val '' (Subtype.val ⁻¹' K))
    rw [image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hKΩ hx⟩, rfl⟩)]
    exact hK
  have hconv : ∀ j : ℕ, j ≤ k → ∀ ε : ℝ, 0 < ε → ∃ d < s, ∀ t ∈ Ioo d s,
      ∀ y : Ω, y ∈ Subtype.val ⁻¹' K →
        metricDerivNorm j ((E.incoming.flow.metric t).restrictOpen Ω)
          E.terminal.metric E.terminal.metric y < ε := by
    intro j _hj ε hε
    obtain ⟨d, hd, hb⟩ := E.terminal.converges K' hK' j ε hε
    exact ⟨d, hd.2, fun t ht y hy => hb t ht y hy⟩
  filter_upwards [
    eventually_metricComparisonOn_of_tendsto_metricDerivNorm_of_isometryOn_compact
      (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) (N := Q.Carrier) (Ω := Ω)
      (h := fun t => E.incoming.flow.metric t) (gbar := E.terminal.metric)
      (gplus := E.outputMetric) (J := J) (U := U) (K := K) (s := s) (k := k)
      hK hUK hKΩ hKJ hiso hconv hδ] with t ht
  obtain ⟨D⟩ := ht
  exact ⟨(DifferentialGeometry.Geometry.Neck.MetricComparisonOn.ofMapMetricApproximation D {0}).mono
    subset_rfl le_rfl (min_le_left _ _)⟩

theorem comparison_seq_of_terminal (E : MetricCutCapEvent P Q a s)
    (J : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier Q.Carrier ∞)
    (U : Opens P.Carrier) {K : Set P.Carrier} (hK : IsCompact K)
    (hUK : (U : Set P.Carrier) ⊆ K) (hKJ : K ⊆ J.source)
    (hKΩ : K ⊆ E.incoming.terminalRegularOpen)
    (hiso : ∀ (x : P.Carrier) (hx : x ∈ E.incoming.terminalRegularOpen), x ∈ K →
      ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        E.outputMetric.inner (J x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x w) = E.terminal.metric.inner ⟨x, hx⟩ v w)
    (k : ℕ) {v : ℕ → ℝ} (hv : ∀ n, v n ∈ Ioo a s) (hvt : Tendsto v atTop (𝓝 s)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => E.incoming.flow.metric (v n))
        (fun _ => E.outputMetric) J U {0} k δ) := fun _ hδ =>
  (tendsto_nhdsLT_of_mem_Ioo hv hvt).eventually
    (E.eventually_comparison_of_terminal J U hK hUK hKJ hKΩ hiso k hδ)

theorem scalar_tendsto_of_regularCrossing (E : MetricCutCapEvent P Q a s)
    {p : P.Carrier} {q : Q.Carrier} (hcross : E.RegularCrossing p q) {v : ℕ → ℝ}
    (hv : ∀ n, v n ∈ Ioo a s) (hvt : Tendsto v atTop (𝓝 s)) :
    Tendsto (fun n => metricScalarAt (E.incoming.flow.metric (v n)) p) atTop
      (𝓝 (metricScalarAt E.outputMetric q)) := by
  have hp : p ∈ E.incoming.terminalRegularOpen := hcross.mem_terminalRegularRegion E
  have h := E.terminal.tendsto_metricScalarAt ⟨p, hp⟩
  rw [RegularCrossing.scalar_eq E (p := ⟨p, hp⟩) hcross] at h
  exact h.comp (tendsto_nhdsLT_of_mem_Ioo hv hvt)

theorem gradient_tendsto_of_regularCrossing (E : MetricCutCapEvent P Q a s)
    {p : P.Carrier} {q : Q.Carrier} (hcross : E.RegularCrossing p q) {v : ℕ → ℝ}
    (hv : ∀ n, v n ∈ Ioo a s) (hvt : Tendsto v atTop (𝓝 s)) :
    ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel q, ∃ u : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
      Tendsto (fun n => (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ)
          (metricScalarAt (E.incoming.flow.metric (v n))) p u)) atTop
        (𝓝 (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt E.outputMetric) q w)) ∧
      Tendsto (fun n => (E.incoming.flow.metric (v n)).inner p u u) atTop
        (𝓝 (E.outputMetric.inner q w w)) := by
  intro w
  have hp : p ∈ E.incoming.terminalRegularOpen := hcross.mem_terminalRegularRegion E
  let p' : E.incoming.terminalRegularOpen := ⟨p, hp⟩
  obtain ⟨F, -, hpF, hFp, hqT, hcrossF, hmetric⟩ :=
    RegularCrossing.exists_survivor_partialDiffeomorph E (p := p') hcross
  let u : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p' := mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F.symm q w
  have hsymm : F.symm q = p' := by
    rw [← hFp]
    exact F.left_inv hpF
  have hFu : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F p' u = w := by
    have h := congrArg (fun L => L w)
      (PartialDiffeomorph.mfderiv_comp_mfderiv_symm F (by simp) hqT)
    change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F (F.symm q) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F.symm q w) =
      w at h
    rw [hsymm] at h
    exact h
  have hscal : metricScalarAt E.terminal.metric =ᶠ[𝓝 p']
      (metricScalarAt E.outputMetric) ∘ (F : E.incoming.terminalRegularOpen → Q.Carrier) := by
    filter_upwards [F.open_source.mem_nhds hpF] with y hy
    exact RegularCrossing.scalar_eq E (hcrossF y hy)
  have hFd : MDifferentiableAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (F : E.incoming.terminalRegularOpen → Q.Carrier) p' :=
    (F.contMDiffOn_toFun.contMDiffAt (F.open_source.mem_nhds hpF)).mdifferentiableAt (by simp)
  have hdiff : (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt E.terminal.metric) p' u) =
      (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt E.outputMetric) q w) := by
    rw [hscal.mfderiv_eq]
    change (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ((metricScalarAt E.outputMetric) ∘
      (F : E.incoming.terminalRegularOpen → Q.Carrier)) p' u) = _
    rw [mfderiv_comp p' ((metricScalar_smooth E.outputMetric).mdifferentiableAt (by simp)) hFd,
      ContinuousLinearMap.comp_apply, hFu, hFp]
  have hinner : E.terminal.metric.inner p' u u = E.outputMetric.inner q w w := by
    rw [← hmetric p' hpF u u, hFu, hFp]
  refine ⟨u, ?_, ?_⟩
  · have h1 := E.terminal.tendsto_scalar_differential p' u
    rw [hdiff] at h1
    refine (h1.comp (tendsto_nhdsLT_of_mem_Ioo hv hvt)).congr fun n => ?_
    exact DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.scalar_differential_restrictOpen E.incoming _ p' u
  · have h2 := E.terminal.tendsto_inner p' u u
    rw [hinner] at h2
    exact h2.comp (tendsto_nhdsLT_of_mem_Ioo hv hvt)

def BufferedFootprintData.ofTerminal {E : MetricCutCapEvent P Q a s} {p : P.Carrier}
    {q : Q.Carrier} {ηout C1 C2 m : ℝ} {k : ℕ} (hη : ηout < 1 / 11) (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2)
    (hm0 : 0 < m) (hm1 : m ≤ 1 / 2) (hk : max 2 ⌈ηout⁻¹⌉₊ ≤ k) (hcross : E.RegularCrossing p q)
    (J : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier Q.Carrier ∞) (hJ : J p = q)
    (U : Opens P.Carrier) {K : Set P.Carrier} (hK : IsCompact K)
    (hUK : (U : Set P.Carrier) ⊆ K) (hKJ : K ⊆ J.source)
    (hKΩ : K ⊆ E.incoming.terminalRegularOpen)
    (hiso : ∀ (x : P.Carrier) (hx : x ∈ E.incoming.terminalRegularOpen), x ∈ K →
      ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        E.outputMetric.inner (J x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x w) = E.terminal.metric.inner ⟨x, hx⟩ v w)
    (v : ℕ → ℝ) (hv : ∀ n, v n ∈ Ioo a s) (hvt : Tendsto v atTop (𝓝 s))
    (hQ : 0 < metricScalarAt E.outputMetric q)
    (hfoot : ∀ᶠ n in atTop,
      riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (E.incoming.flow.metric (v n)) p
        ((8 * C1 + 3 * ((ηout / 2)⁻¹ + 7) * Real.sqrt C2) /
          Real.sqrt (metricScalarAt (E.incoming.flow.metric (v n)) p)) ⊆ U) :
    E.BufferedFootprintData p q ηout C1 C2 m k where
  ηout_lt := hη
  one_le_C1 := hC1
  one_le_C2 := hC2
  m_pos := hm0
  m_le := hm1
  order_le := hk
  J := J
  J_apply := hJ
  U := U
  U_sub := hUK.trans hKJ
  v := v
  v_mem := hv
  v_tendsto := hvt
  Q_pos := hQ
  scalar_tendsto := E.scalar_tendsto_of_regularCrossing hcross hv hvt
  footprint := hfoot
  comparison := E.comparison_seq_of_terminal J U hK hUK hKJ hKΩ hiso k hv hvt
  gradient_tendsto := E.gradient_tendsto_of_regularCrossing hcross hv hvt

end RicciFlow.EventData.MetricCutCapEvent

end DifferentialGeometry
