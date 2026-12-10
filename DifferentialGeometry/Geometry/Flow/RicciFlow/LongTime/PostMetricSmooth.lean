module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WindowMetricExtension

public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem symmL_eq_sum_chartVector (Q : ThreeManifold.EventData.OrientedThreeStage.{u}) (p x : Q.Carrier)
    (c : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).symmL ℝ x c =
      ∑ i : Fin 3, c i • Q.chartVector p x i := by
  have hc : c = ∑ i : Fin 3, c i • EuclideanSpace.single i (1 : ℝ) := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr c
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using this.symm
  conv_lhs => rw [hc]
  simp only [map_sum, map_smul]
  rfl

theorem inner_eq_sum_chartVector (Q : ThreeManifold.EventData.OrientedThreeStage.{u}) (p x : Q.Carrier)
    (hx : x ∈ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet)
    (m : Q.Metric) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    m.inner x v w = ∑ i : Fin 3, ∑ j : Fin 3,
      ((trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).continuousLinearMapAt ℝ x v i) *
      ((trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).continuousLinearMapAt ℝ x w j) *
        m.inner x (Q.chartVector p x i) (Q.chartVector p x j) := by
  have hv : v = ∑ i : Fin 3,
      ((trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).continuousLinearMapAt ℝ x v i) •
        Q.chartVector p x i := by
    rw [← symmL_eq_sum_chartVector, Trivialization.symmL_continuousLinearMapAt _ hx]
  have hw : w = ∑ j : Fin 3,
      ((trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).continuousLinearMapAt ℝ x w j) •
        Q.chartVector p x j := by
    rw [← symmL_eq_sum_chartVector, Trivialization.symmL_continuousLinearMapAt _ hx]
  conv_lhs => rw [hv, hw]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem contDiffAt_inner_of_metricSmoothUpTo (Q : ThreeManifold.EventData.OrientedThreeStage.{u})
    (m : ℝ → Q.Metric) (J : Set ℝ) (hsm : Q.MetricSmoothUpTo m J) {t₁ : ℝ} (hJ : J ∈ 𝓝 t₁)
    (x : Q.Carrier) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    ContDiffAt ℝ ∞ (fun s : ℝ => (m s).inner x v w) t₁ := by
  obtain ⟨U, hU, hxU, hbase, V, hV, ht₁V, A, hA, heq⟩ := hsm x t₁ (mem_of_mem_nhds hJ)
  have hA' : ∀ i j : Fin 3, ContDiffAt ℝ ∞ (fun s : ℝ => A (s, x) i j) t₁ := by
    intro i j
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞ (fun z => A z i j) (t₁, x) :=
      (hA i j).contMDiffAt ((hV.prod hU).mem_nhds ⟨ht₁V, hxU⟩)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) ∞ (fun s : ℝ => (s, x)) t₁ :=
      contMDiffAt_id.prodMk contMDiffAt_const
    exact contMDiffAt_iff_contDiffAt.mp (h1.comp t₁ h2)
  have hev : (fun s : ℝ => (m s).inner x v w) =ᶠ[𝓝 t₁] fun s : ℝ => ∑ i : Fin 3, ∑ j : Fin 3,
      ((trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x).continuousLinearMapAt ℝ x v i) *
      ((trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x).continuousLinearMapAt ℝ x w j) *
        A (s, x) i j := by
    filter_upwards [inter_mem (hV.mem_nhds ht₁V) hJ] with s hs
    rw [inner_eq_sum_chartVector Q x x (hbase hxU) (m s) v w]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [heq s hs x hxU i j]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => contDiffAt_const.mul (hA' i j)

theorem postMetric_contDiffAt (O : ObservationTower P g) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (ht₁ : t₁ ∈ Ioo a b) (x : (postStage O t₀).Carrier) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    ContDiffAt ℝ ∞ (fun s : ℝ => (postMetricAt O t₀ s).inner x v w) t₁ := by
  obtain ⟨D, S, _, hsm, hreg, hmeq⟩ := exists_stageFlow_of_no_event O ha hno ht₀
  have hat := contDiffAt_inner_of_metricSmoothUpTo (postStage O t₀) S.metric D.carrier
    hsm (D.regular_mem_nhds (hreg ht₁)) x v w
  refine hat.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht₁] with s hs
  rw [hmeq s hs]

theorem postMetric_hasDerivAt_ricci (O : ObservationTower P g) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) :
    ∃ (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (postStage O t₀).Carrier)),
      IsSolutionOn S D ∧ (∀ s ∈ Ioo a b, S.metric s = postMetricAt O t₀ s) ∧
      ∀ s ∈ Ioo a b, ∀ (x : (postStage O t₀).Carrier) (X Y : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
        HasDerivAt (fun r : ℝ => (postMetricAt O t₀ r).inner x X Y)
          ((-2 : ℝ) * S.ricciAt s x (vec2 X Y)) s := by
  obtain ⟨D, S, hS, _, hreg, hmeq⟩ := exists_stageFlow_of_no_event O ha hno ht₀
  refine ⟨D, S, hS, hmeq, fun s hs x X Y => ?_⟩
  have hd := hS.equation ⟨s, hreg hs⟩ x X Y
  have hd' : HasDerivAt (fun r : ℝ => (S.metric r).inner x X Y)
      ((-2 : ℝ) * S.ricciAt s x (vec2 X Y)) s :=
    hd.hasDerivAt (D.regular_mem_nhds (hreg hs))
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
  rw [hmeq r hr]

theorem postMetric_pointwise_comparison (O : ObservationTower P g) {a b : ℝ} (ha : 0 ≤ a)
    (hno : ∀ s ∈ O.eventTimes, s ∉ Ioo a b) {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (ht₁ : t₁ ∈ Ioo a b) (x : (postStage O t₀).Carrier) (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t₁, (postMetricAt O t₀ s).inner x v v ≤
      Real.exp ε * (postMetricAt O t₀ t₁).inner x v v := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hpos : 0 < (postMetricAt O t₀ t₁).inner x v v := (postMetricAt O t₀ t₁).pos x v hv
    have hcont := (postMetric_contDiffAt O ha hno ht₀ ht₁ x v v).continuousAt
    have hlt : (postMetricAt O t₀ t₁).inner x v v <
        Real.exp ε * (postMetricAt O t₀ t₁).inner x v v := by
      have h1 : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
      nlinarith
    filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with s hs
    exact hs.le

end DifferentialGeometry.RicciFlow.LongTime
