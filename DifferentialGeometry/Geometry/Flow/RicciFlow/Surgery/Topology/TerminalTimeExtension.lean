module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowTimeJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
public import DifferentialGeometry.Analysis.Calculus.TimeJet.Basic
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.UniformSpace.Pi
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

noncomputable section

open Filter Set Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Metric.Coordinates
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def TerminalLimitMetric.extendedMetric (L : G.TerminalLimitMetric) (t : ℝ) :
    SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen :=
  if t < s then (G.flow.metric t).restrictOpen G.terminalRegularOpen else L.metric

@[simp] theorem TerminalLimitMetric.extendedMetric_terminal (L : G.TerminalLimitMetric) :
    L.extendedMetric s = L.metric := by simp [extendedMetric]

theorem TerminalLimitMetric.extendedMetric_before (L : G.TerminalLimitMetric)
    {t : ℝ} (ht : t < s) :
    L.extendedMetric t = (G.flow.metric t).restrictOpen G.terminalRegularOpen :=
  ite_eq_left ht

private theorem terminal_chartJet_error_lt {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (r : ℕ) :
    C * (((r : ℝ) + 1) * (ε / (2 * (C + 1) * ((r : ℝ) + 1)))) < ε := by
  have hr : 0 < (r : ℝ) + 1 := by positivity
  have hden : 0 < 2 * (C + 1) * ((r : ℝ) + 1) := by positivity
  have hprod : C * (((r : ℝ) + 1) * (ε / (2 * (C + 1) * ((r : ℝ) + 1)))) ≤
      ε / 2 := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    calc
      _ ≤ ((C + 1) * ((r : ℝ) + 1)) * ε := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le) hε.le
      _ = ε / 2 * (2 * (C + 1) * ((r : ℝ) + 1)) := by ring
  exact hprod.trans_lt (half_lt_self hε)

private theorem chartGramPi_jets_continuousOn
    (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen)
    (p : G.terminalRegularOpen) {J : Set ℝ} {V : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hVt : V ⊆ (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).target) (r : ℕ)
    (hjets : ∀ i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), ContinuousOn
      (fun q : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => iteratedFDeriv ℝ r
        (chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g q.1) p i j) q.2)
      (J ×ˢ V)) :
    ContinuousOn (fun q : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => iteratedFDeriv ℝ r
      (chartGramPi (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g q.1) p) q.2) (J ×ˢ V) := by
  let L₁ : (∀ _ : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace [×r]→L[ℝ] ℝ) ≃ₗᵢ[ℝ]
      DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace [×r]→L[ℝ] (Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) → ℝ) :=
    ContinuousMultilinearMap.piₗᵢ _ _
  let L₂ : (∀ _ : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace),
      DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace [×r]→L[ℝ] (Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) → ℝ)) ≃ₗᵢ[ℝ]
      DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace [×r]→L[ℝ] (Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) → Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) → ℝ) :=
    ContinuousMultilinearMap.piₗᵢ _ _
  have hrows : ContinuousOn (fun q i => L₁ (fun j => iteratedFDeriv ℝ r
      (chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g q.1) p i j) q.2)) (J ×ˢ V) := by
    exact continuousOn_pi.mpr fun i => L₁.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun j => hjets i j)
  have hmatrix := L₂.continuous.comp_continuousOn hrows
  refine hmatrix.congr fun q hq => ?_
  have hentryCD (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) : ContDiffAt ℝ (r : WithTop ℕ∞)
      (chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g q.1) p i j) q.2 :=
    ((chartGramOnE_contDiffOn (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g q.1) p i j).contDiffAt
      ((isOpen_extChartAt_target (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).mem_nhds (hVt hq.2))).of_le
        (by exact_mod_cast le_top)
  have hrowCD (i : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) : ContDiffAt ℝ (r : WithTop ℕ∞)
      (fun z j => chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g q.1) p i j z) q.2 :=
    contDiffAt_pi' fun j => hentryCD i j
  rw [show chartGramPi (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g q.1) p =
      (fun z i j => chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g q.1) p i j z) from rfl,
    iteratedFDeriv_pi hrowCD le_rfl]
  simp only [L₁, L₂, ContinuousMultilinearMap.piₗᵢ_apply]
  apply congrArg ContinuousMultilinearMap.pi
  funext i
  exact iteratedFDeriv_pi (fun j => hentryCD i j) le_rfl

private theorem chartGramPi_contDiffOn_of_spatialJets
    (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen)
    (p : G.terminalRegularOpen) {a b : ℝ} {V : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hab : a < b) (hV : IsOpen V) (hVt : V ⊆ (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).target)
    (hjets : ∀ r : ℕ, ∀ i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace), ContinuousOn
      (fun q : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => iteratedFDeriv ℝ r
        (chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g q.1) p i j) q.2) (Icc a b ×ˢ V))
    (hpde : ∀ t ∈ Ioo a b, ∀ x : G.terminalRegularOpen, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g t) x v w) t) :
    ContDiffOn ℝ ∞ (fun q : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => chartGramPi (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g q.1) p q.2)
      (Icc a b ×ˢ V) := by
  let Gm : ℝ → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → (Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) → Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) → ℝ) :=
    fun t => chartGramPi (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g t) p
  let Ω : Set (Coordinates.MetricJet.MatJet DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :=
    {z | (Matrix.of z.1).det ≠ 0}
  have hstatic (t : ℝ) : ContDiffOn ℝ ∞ (Gm t) V :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      (chartGramOnE_contDiffOn (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g t) p i j).mono hVt
  have hdet : Continuous (fun z : Coordinates.MetricJet.MatJet DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =>
      (Matrix.of z.1).det) :=
    (contDiff_det_of_entries (fun z : Coordinates.MetricJet.MatJet DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =>
        Matrix.of z.1) (fun i j => Coordinates.MetricJet.contDiff_jetVal i j)).continuous
  have hΩ : IsOpen Ω := by
    simpa only [Ω, Set.mem_ofPred_eq] using
      (isOpen_ne_fun hdet (continuous_const : Continuous
        (fun _ : Coordinates.MetricJet.MatJet DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) => (0 : ℝ))))
  have hΦ : ContDiffOn ℝ ∞ (Coordinates.MetricJet.jetRicciFlow (Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) Ω :=
    fun z hz => (Coordinates.MetricJet.contDiffAt_jetRicciFlow (Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) hz).contDiffWithinAt
  have hmap : MapsTo (fun q : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => jet2 (Gm q.1) q.2) (Icc a b ×ˢ V) Ω := by
    rintro ⟨t, y⟩ ⟨_, hy⟩
    have hbase : (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm y ∈
        (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      have hs := (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).map_target (hVt hy)
      rwa [extChartAt_source_eq_chartAt_source (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)] at hs
    have heq : Matrix.of (jet2 (Gm t) y).1 =
        chartGramMatrix (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g t) p ((extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm y) := by
      ext i j
      rfl
    change (Matrix.of (jet2 (Gm t) y).1).det ≠ 0
    rw [heq]
    exact (chartGramMatrix_det_pos (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g t) p hbase).ne'
  have htime : ∀ t ∈ Ioo a b, ∀ y ∈ V,
      HasDerivAt (fun s => Gm s y) (Coordinates.MetricJet.jetRicciFlow (Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (jet2 (Gm t) y)) t := by
    intro t ht y hy
    have hyt := hVt hy
    have hyint : y ∈ interior (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).target :=
      (isOpen_extChartAt_target (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).interior_eq.symm ▸ hyt
    have hsrc := (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).map_target hyt
    have hxy := (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).right_inv hyt
    have hbase : (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm y ∈
        (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source, ← extChartAt_source_eq_chartAt_source (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)]
      exact hsrc
    have hgood : (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm y ∈ chartLeviCivitaGoodSet (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p :=
      mem_chartLeviCivitaGoodSet_iff.mpr ⟨hsrc, hbase, by simpa only [hxy] using hyint⟩
    have hAt := (hstatic t).contDiffAt (hV.mem_nhds hy)
    have hG1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (Gm t) z := by
      filter_upwards [hV.mem_nhds hy] with z hz
      exact ((hstatic t).contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
    have hG2 : DifferentiableAt ℝ (fun z => fderiv ℝ (Gm t) z) y :=
      (hAt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    have hmetric := hpde t ht ((extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm y)
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p i ((extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm y))
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p j ((extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm y))
    have hentry := chartGramEntryPDE_of_metricPDE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) g p hgood hxy i j
      (sL := Ioo a b) hmetric.hasDerivWithinAt
    have hflow := jetRicciFlow_chartGram (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (g t) p hyint
      (hAt.differentiableAt (by simp)) hG1 hG2 i j
    exact (hentry.hasDerivAt (isOpen_Ioo.mem_nhds ht)).congr_deriv hflow.symm
  exact (DifferentialGeometry.Analysis.contDiffOn_and_equation_Icc_of_spatial_jets
    Gm a b hab V hV (Coordinates.MetricJet.jetRicciFlow (Multilinear.Coordinates.chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) Ω hΩ hΦ hmap
      (fun t _ => hstatic t)
    (fun r => chartGramPi_jets_continuousOn g p hVt r (hjets r)) htime).1

theorem TerminalLimitMetric.chartGram_jets_tendsto_terminal
    (L : G.TerminalLimitMetric) (p x : G.terminalRegularOpen)
    (hxchart : x ∈ (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace p).source) :
    ∃ W : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, IsOpen W ∧ extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p x ∈ W ∧
      W ⊆ (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).target ∧
      ∀ r : ℕ, ∀ i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace),
        TendstoUniformlyOn (fun t => iteratedFDeriv ℝ r
          (chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L.extendedMetric t) p i j))
          (iteratedFDeriv ℝ r (chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) L.metric p i j))
          (𝓝[<] s) W := by
  let _ : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  obtain ⟨K, hK, hxK, hKchart⟩ := exists_compact_between isCompact_singleton
    (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace p).open_source (singleton_subset_iff.mpr hxchart)
  let W : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).target ∩
    (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm ⁻¹' interior K
  have hW : IsOpen W := (continuousOn_extChartAt_symm (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p) isOpen_interior
  have hxs : x ∈ (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).source := by
    simpa only [extChartAt_source] using hxchart
  have hxW : extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p x ∈ W := by
    refine ⟨(extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).map_source hxs, ?_⟩
    change (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p x) ∈ interior K
    rw [(extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).left_inv hxs]
    exact hxK (mem_singleton x)
  refine ⟨W, hW, hxW, inter_subset_left, ?_⟩
  intro r i j
  obtain ⟨C, hC, hbound⟩ := Compactness.chartJet_sub_le (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) L.metric p hK hKchart r
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / (2 * (C + 1) * ((r : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpoint (q : Fin (r + 1)) : ∀ᶠ t in 𝓝[<] s, ∀ y ∈ K,
      metricDerivNorm q ((G.flow.metric t).restrictOpen G.terminalRegularOpen)
        L.metric L.metric y < δ := by
    obtain ⟨d, hd, hb⟩ := L.converges K hK q δ hδ
    have ht : ∀ᶠ t in 𝓝[<] s, t ∈ Ioo d s := Ioo_mem_nhdsLT hd.2
    exact ht.mono fun t ht => hb t ht
  have hall := eventually_all.mpr hpoint
  have htime : ∀ᶠ t in 𝓝[<] s, t < s := self_mem_nhdsWithin
  filter_upwards [hall, htime] with t ht hts
  intro y hy
  let z := (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm y
  have hzK : z ∈ K := interior_subset hy.2
  have hzy : extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p z = y := (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).right_inv hy.1
  have hsum : (∑ q ∈ Finset.range (r + 1), metricDerivNorm q
      ((G.flow.metric t).restrictOpen G.terminalRegularOpen) L.metric L.metric z) ≤
      ((r : ℝ) + 1) * δ := by
    calc
      _ ≤ ∑ _q ∈ Finset.range (r + 1), δ := Finset.sum_le_sum fun q hq =>
        (ht ⟨q, Finset.mem_range.mp hq⟩ z hzK).le
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
  have hsmall : C * (((r : ℝ) + 1) * δ) < ε := terminal_chartJet_error_lt hC hε r
  rw [L.extendedMetric_before hts, dist_comm, dist_eq_norm]
  have h := (hbound ((G.flow.metric t).restrictOpen G.terminalRegularOpen)
    L.metric z hzK i j).trans (mul_le_mul_of_nonneg_left hsum hC)
  simpa only [hzy] using h.trans_lt hsmall

theorem TerminalLimitMetric.chartGram_jets_continuousOn_closed
    (L : G.TerminalLimitMetric) {b : ℝ} (hab : a ≤ b)
    (p : G.terminalRegularOpen) (r : ℕ)
    (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :
    ContinuousOn (fun q : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => iteratedFDeriv ℝ r
      (chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L.extendedMetric q.1) p i j) q.2)
      (Icc b s ×ˢ (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).target) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  by_cases hts : t = s
  · subst t
    have hxchart : (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm y ∈ (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace p).source := by
      simpa only [extChartAt_source] using (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).map_target hy
    obtain ⟨W, hW, hyW, _, hlim⟩ := L.chartGram_jets_tendsto_terminal
      p ((extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm y) hxchart
    rw [(extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).right_inv hy] at hyW
    have hspatial : ContinuousAt
        (iteratedFDeriv ℝ r (chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) L.metric p i j)) y :=
      ((chartGramOnE_contDiffOn (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) L.metric p i j).contDiffAt
        ((isOpen_extChartAt_target (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).mem_nhds hy)).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_top)
    have hlim' : TendstoUniformlyOn (fun t => iteratedFDeriv ℝ r
        (chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L.extendedMetric t) p i j))
        (iteratedFDeriv ℝ r (chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L.extendedMetric s) p i j))
        (𝓝[<] s) W := by simpa only [L.extendedMetric_terminal] using hlim r i j
    have hlocal := continuousWithinAt_prod_of_tendstoUniformlyOn hlim'
      (by simpa only [L.extendedMetric_terminal] using hspatial.continuousWithinAt)
    have hfull : ContinuousWithinAt (fun q : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => iteratedFDeriv ℝ r
        (chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L.extendedMetric q.1) p i j) q.2)
        (Iic s ×ˢ (univ : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) (s, y) := by
      simpa only [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ,
        nhdsWithin_eq_nhds.mpr (hW.mem_nhds hyW)] using hlocal
    exact hfull.mono (fun q hq => ⟨hq.1.2, mem_univ _⟩)
  · have htreg : t ∈ Ico a s := ⟨hab.trans ht.1, lt_of_le_of_ne ht.2 hts⟩
    have hsmooth := DifferentialGeometry.Geometry.Metric.Family.chartGramOnE_joint_contDiffOn
      (fun t => (G.flow.metric t).restrictOpen G.terminalRegularOpen) (Ico a s)
      (G.smoothUpTo.restrictOpen_jointContMDiffOn G.terminalRegularOpen) p i j
    have hjet := DifferentialGeometry.Analysis.spatial_iteratedFDeriv_contDiffOn
      (G := fun t y => chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        ((G.flow.metric t).restrictOpen G.terminalRegularOpen) p i j y)
      (isOpen_extChartAt_target p) hsmooth r
    have hlocal := hjet.continuousOn (t, y) ⟨htreg, hy⟩
    have hregion : (Ico a s ×ˢ (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).target) ∈
        𝓝[Icc b s ×ˢ (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).target] (t, y) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (continuous_fst.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds htreg.2))] with q hq htq
      exact ⟨⟨hab.trans hq.1.1, htq⟩, hq.2⟩
    apply (hlocal.mono_of_mem_nhdsWithin hregion).congr_of_eventuallyEq_of_mem _ ⟨ht, hy⟩
    filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds htreg.2))] with q hq
    rw [L.extendedMetric_before hq]

theorem TerminalLimitMetric.extendedMetric_hasDerivAt
    (L : G.TerminalLimitMetric) {t : ℝ} (ht : t ∈ Ioo a s)
    (x : G.terminalRegularOpen) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    HasDerivAt (fun u => (L.extendedMetric u).inner x v w)
      (-2 * ricciTensor (L.extendedMetric t) x v w) t := by
  have hd := RicciFlow.metricDerivAt G.flow G.equation ⟨t, ht⟩ x.1 v w
  have hric := metricRicciAt_apply_eq_ricciTensor (G.flow.metric t) x.1 v w
  dsimp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] at hd
  erw [hric] at hd
  have hderiv : HasDerivAt
      (fun u => ((G.flow.metric u).restrictOpen G.terminalRegularOpen).inner x v w)
      (-2 * ricciTensor ((G.flow.metric t).restrictOpen G.terminalRegularOpen) x v w) t := by
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, SmoothRiemannianMetric.restrictOpen_inner,
      DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen,
      DifferentialGeometry.mfderiv_subtype_val_apply] using hd
  rw [L.extendedMetric_before ht.2]
  apply hderiv.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ht.2] with u hu
  rw [L.extendedMetric_before hu]

theorem TerminalLimitMetric.chartGram_contDiffOn_closed
    (L : G.TerminalLimitMetric) {b : ℝ} (hab : a ≤ b) (hbs : b < s)
    (p : G.terminalRegularOpen) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace =>
      chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L.extendedMetric q.1) p i j q.2)
      (Icc b s ×ˢ (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).target) := by
  have hpde := fun t (ht : t ∈ Ioo b s) x v w =>
    L.extendedMetric_hasDerivAt ⟨hab.trans_lt ht.1, ht.2⟩ x v w
  have hfull := chartGramPi_contDiffOn_of_spatialJets L.extendedMetric p hbs
    (isOpen_extChartAt_target p) Subset.rfl
    (fun r i j => L.chartGram_jets_continuousOn_closed hab p r i j) hpde
  exact contDiffOn_pi.mp (contDiffOn_pi.mp hfull i) j

theorem TerminalLimitMetric.extendedMetric_jointContMDiffOn
    (L : G.TerminalLimitMetric) {b : ℝ} (hab : a ≤ b) (hbs : b < s) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × G.terminalRegularOpen =>
        (⟨q.2, (L.extendedMetric q.1).inner q.2⟩ :
          TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
            (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ]
              TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (Icc b s ×ˢ (univ : Set G.terminalRegularOpen)) := by
  apply DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on L.extendedMetric (Icc b s)
  intro p i j
  have hgram := L.chartGram_contDiffOn_closed hab hbs p i j
  have hsource {y : G.terminalRegularOpen}
      (hy : y ∈ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet) :
      y ∈ (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).source := by
    rwa [extChartAt_source_eq_chartAt_source,
      ← trivializationAt_baseSet_eq_chartAt_source (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)]
  have harg : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (𝓘(ℝ, ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) ∞
      (fun q : ℝ × G.terminalRegularOpen => (q.1, extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p q.2))
      (Icc b s ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_fst.prodMk
      ((contMDiffOn_extChartAt (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (x := p)).comp contMDiffOn_snd
        (fun q hq => by
          simpa only [Set.mem_preimage, trivializationAt_baseSet_eq_chartAt_source] using hq.2))
  have hh := hgram.contMDiffOn.comp harg (fun q hq =>
    ⟨hq.1, (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).map_source (hsource hq.2)⟩)
  apply hh.congr
  intro q hq
  change chartGramMatrix (L.extendedMetric q.1) p q.2 i j =
    chartGramMatrix (L.extendedMetric q.1) p
      ((extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).symm (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p q.2)) i j
  rw [(extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).left_inv (hsource hq.2)]

theorem TerminalLimitMetric.chartGram_timeJets_contDiffOn_closed
    (L : G.TerminalLimitMetric) {b : ℝ} (hab : a ≤ b) (hbs : b < s)
    (p : G.terminalRegularOpen) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => iteratedDerivWithin m
      (fun t => chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L.extendedMetric t) p i j q.2)
      (Icc b s) q.1) (Icc b s ×ˢ (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).target) :=
  DifferentialGeometry.Analysis.Calculus.contDiffOn_iteratedDerivWithin_time
    (uniqueDiffOn_Icc hbs) (isOpen_extChartAt_target p)
    (L.chartGram_contDiffOn_closed hab hbs p i j) m

theorem TerminalLimitMetric.hasDerivWithinAt_chartGram_timeJet
    (L : G.TerminalLimitMetric) {b : ℝ} (hab : a ≤ b) (hbs : b < s)
    (p : G.terminalRegularOpen) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) (m : ℕ)
    {t : ℝ} (ht : t ∈ Icc b s) {y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace}
    (hy : y ∈ (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).target) :
    HasDerivWithinAt (iteratedDerivWithin m
      (fun u => chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L.extendedMetric u) p i j y) (Icc b s))
      (iteratedDerivWithin (m + 1)
        (fun u => chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L.extendedMetric u) p i j y) (Icc b s) t)
      (Icc b s) t :=
  DifferentialGeometry.Analysis.hasDerivWithinAt_iteratedDerivWithin_time
    (uniqueDiffOn_Icc hbs) (isOpen_extChartAt_target p)
    (L.chartGram_contDiffOn_closed hab hbs p i j) m ht hy

theorem TerminalLimitMetric.chartGram_mixedJets_contDiffOn_closed
    (L : G.TerminalLimitMetric) {b : ℝ} (hab : a ≤ b) (hbs : b < s)
    (p : G.terminalRegularOpen) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) (r m : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => iteratedFDeriv ℝ r
      (fun y => iteratedDerivWithin m
        (fun t => chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L.extendedMetric t) p i j y)
          (Icc b s) q.1) q.2) (Icc b s ×ˢ (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel p).target) :=
  DifferentialGeometry.Analysis.spatial_iteratedFDeriv_contDiffOn
    (G := fun t y => iteratedDerivWithin m
      (fun u => chartGramOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L.extendedMetric u) p i j y) (Icc b s) t)
    (isOpen_extChartAt_target p) (L.chartGram_timeJets_contDiffOn_closed hab hbs p i j m) r

theorem TerminalLimitMetric.metricTensor_contDiffOn_time
    (L : G.TerminalLimitMetric) {c : ℝ} (hac : a ≤ c) (hcb : c < s) (x : G.terminalRegularOpen) :
    ContDiffOn ℝ ∞ (fun t => metricTensorField (L.extendedMetric t) x) (Icc c s) := by
  classical
  let V := (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel x).target
  have hxV : extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel x x ∈ V :=
    (extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel x).map_source (mem_extChartAt_source x)
  have hgram := L.chartGram_contDiffOn_closed hac hcb x
  have hx : x ∈ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x).baseSet :=
    mem_baseSet_trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x
  let basis := DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x hx
  have hc (slots : Fin 2 → Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :
      ContDiffOn ℝ ∞
        (fun t => DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) basis
          (metricTensorField (L.extendedMetric t) x) slots)
        (Icc c s) := by
    have hm := (hgram (slots 0) (slots 1)).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht, hxV⟩)
    apply hm.congr
    intro t _ht
    simp only [Function.comp_def, id_eq, DifferentialGeometry.Geometry.TensorField.Coordinates.component0S_apply, metricTensorField_apply,
      basis, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply, chartGramOnE, chartGramMatrix_apply]
    erw [(extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel x).left_inv (mem_extChartAt_source x)]
  have hsum : ContDiffOn ℝ ∞
      (fun t => ∑ slots, DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) basis
        (metricTensorField (L.extendedMetric t) x) slots •
        DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SBasis (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) basis 2 slots) (Icc c s) :=
    ContDiffOn.sum fun slots _ => (hc slots).smul_const _
  simpa only [← DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SBasis_repr, Module.Basis.sum_repr] using hsum

private theorem exists_metric_timeJet_field
    (L : G.TerminalLimitMetric) {c : ℝ} (hac : a ≤ c) (hcb : c < s)
    (q : ℕ) {t : ℝ} (ht : t ∈ Icc c s) :
    ∃ B : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) (n := ∞) 2,
      ∀ x, B x = iteratedDerivWithin q
        (fun s => metricTensorField (L.extendedMetric s) x) (Icc c s) t := by
  obtain ⟨B, -, hB⟩ := DifferentialGeometry.Geometry.Metric.exists_time_derivative_fields
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) (g := L.extendedMetric)
    (c := c) (b := s) (L.extendedMetric_jointContMDiffOn (b := c) hac hcb) hcb
  exact ⟨B q t, fun x => (hB q t ht x).1⟩

theorem TerminalLimitMetric.exists_time_derivative_fields
    (L : G.TerminalLimitMetric) {c : ℝ} (hac : a ≤ c) (hcb : c < s) :
    ∃ B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) (n := ∞) 2,
      (∀ t, B 0 t = metricTensorField (L.extendedMetric t)) ∧
      ∀ q t, t ∈ Icc c s → ∀ x,
        B q t x = iteratedDerivWithin q
          (fun s => metricTensorField (L.extendedMetric s) x) (Icc c s) t ∧
        HasDerivWithinAt (fun s => B q s x) (B (q + 1) t x) (Icc c s) t :=
  DifferentialGeometry.Geometry.Metric.exists_time_derivative_fields
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) (g := L.extendedMetric)
    (c := c) (b := s) (L.extendedMetric_jointContMDiffOn (b := c) hac hcb) hcb

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
