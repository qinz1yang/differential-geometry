module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessComparisonConstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessLocalTimeRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessOpennessPreparation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessOriginalError
public import DifferentialGeometry.Geometry.Metric.Convergence.StrictJetBounds

public section

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

theorem WindowedModelWitness.exists_recentered_strict_of_time_towers
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S D x t)
    (z : W.model.M) (t' : ℝ)
    (hc : 0 < W.model.S.scalar 0 z) (hQ : 0 < S.scalar t' (W.embedding z))
    (ht' : t' ∈ D.carrier)
    (hwindow : Icc (t' - (eps * S.scalar t' (W.embedding z))⁻¹) t' ⊆ D.carrier)
    (U : Set W.model.M) (hU : U ⊆ W.embedding.source)
    (hbuffer : riemannianClosedBallOf
      (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.metric 0)) z
      (modelRadius eps + 1) ⊆ W.embedding.source)
    (hcompare : riemannianClosedBallOf
      (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.metric 0)) z
      (modelRadius eps) ⊆ U)
    (A B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := W.model.M) (n := ∞) 2)
    (hA₀ : ∀ s, ∀ y ∈ U, ∀ v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
      A 0 s y v = (S.metric s).inner (W.embedding y)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 0)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 1)))
    (hB₀ : ∀ s, B 0 s = metricTensorField (W.model.S.metric s))
    (J L : Set ℝ)
    (hA : ∀ q s, s ∈ J → ∀ y,
      HasDerivWithinAt (fun r => A q r y) (A (q + 1) s y) J s)
    (hB : ∀ q s, s ∈ L → ∀ y,
      HasDerivWithinAt (fun r => B q r y) (B (q + 1) s y) L s)
    (hsourceMap : MapsTo (parabolicTime t' (S.scalar t' (W.embedding z))) (Icc (-modelDepth eps) 0) J)
    (hmodelMap : MapsTo (parabolicTime 0 (W.model.S.scalar 0 z)) (Icc (-modelDepth eps) 0) L)
    (hstrict : ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf
        (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.metric 0)) z (modelRadius eps),
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a
          (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower A t' (S.scalar t' (W.embedding z)) b s -
            DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower B 0 (W.model.S.scalar 0 z) b s)
          (rescaledMetric W.model.S 0 (W.model.S.scalar 0 z) hc s)
          (rescaledMetric W.model.S 0 (W.model.S.scalar 0 z) hc s) y < eps) :
    ∃ W' : WindowedModelWitness eps kappa S D (W.embedding z) t',
      ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (W'.model.S.metric 0) W'.model.basepoint (modelRadius eps),
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a (W'.comparison.jet b s)
            (W'.model.S.metric s) (W'.model.S.metric s) y < eps := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let P := curvatureNormalizedFlow W.model W.model_ancient.carrier_eq
    W.model_ancient.regular_eq 0 (W.model.S.scalar 0 z) hc
    (by change (0 : ℝ) ≤ 0; exact le_rfl) z
  have hP : IsAncientKappaSolution kappa P :=
    isAncientKappaSolution_curvatureNormalizedFlow W.model W.model_ancient
      0 _ hc (by change (0 : ℝ) ≤ 0; exact le_rfl) z rfl
  have hPbase : PointedFlowScalarAtBase P 1 :=
    curvatureNormalizedFlow_scalar_base W.model W.model_ancient.carrier_eq
      W.model_ancient.regular_eq 0 _ hc (by change (0 : ℝ) ≤ 0; exact le_rfl) z rfl
  let h := rescaledMetric W.model.S 0 (W.model.S.scalar 0 z) hc
  let g := rescaledMetric S t' (S.scalar t' (W.embedding z)) hQ
  let A' := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower A t' (S.scalar t' (W.embedding z))
  let B' := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower B 0 (W.model.S.scalar 0 z)
  let V := riemannianClosedBallOf (h 0) z (modelRadius eps)
  have hVU : V ⊆ U := by
    simpa only [V, h, rescaledMetric, parabolicTime_zero] using hcompare
  have hbuff : riemannianClosedBallOf (h 0) z (modelRadius eps + 1) ⊆ W.embedding.source := by
    simpa only [h, rescaledMetric, parabolicTime_zero] using hbuffer
  have hA'₀ (s : ℝ) (y : W.model.M) (hy : y ∈ V) (v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
      A' 0 s y v = (g s).inner (W.embedding y)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 0)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y (v 1)) := by
    simp only [A', DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower, pow_zero, mul_one, ContMDiffSection.coe_smul,
      Pi.smul_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, smul_eq_mul, hA₀ _ y (hVU hy) v,
      g, rescaledMetric, scaleMetric_inner]
  have hB'₀ (s : ℝ) (y : W.model.M) (v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
      B' 0 s y v = (h s).inner y (v 0) (v 1) := by
    simp only [B', DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower, pow_zero, mul_one, ContMDiffSection.coe_smul,
      Pi.smul_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, smul_eq_mul, hB₀, metricTensorField_apply,
      h, rescaledMetric, scaleMetric_inner]
  have hA' (q : ℕ) (s : ℝ) (hs : s ∈ Icc (-modelDepth eps) 0) (y : W.model.M) :
      HasDerivWithinAt (fun r => A' q r y) (A' (q + 1) s y) (Icc (-modelDepth eps) 0) s :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hasDerivWithinAt_rescaledTensorTimeTower A t' _ hsourceMap hA q s hs y
  have hB' (q : ℕ) (s : ℝ) (hs : s ∈ Icc (-modelDepth eps) 0) (y : W.model.M) :
      HasDerivWithinAt (fun r => B' q r y) (B' (q + 1) s y) (Icc (-modelDepth eps) 0) s :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hasDerivWithinAt_rescaledTensorTimeTower B 0 _ hmodelMap hB q s hs y
  have hbound (a b : ℕ) (hab : a + 2 * b ≤ modelOrder eps)
      (s : ℝ) (hs : s ∈ Icc (-modelDepth eps) 0) (y : W.model.M) (hy : y ∈ V) :
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (A' b s - B' b s) (h s) (h s) y ≤ eps := by
    have hy' : y ∈ riemannianClosedBallOf
        (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.metric 0)) z (modelRadius eps) := by
      simpa only [V, h, rescaledMetric, parabolicTime_zero] using hy
    exact (hstrict a b hab s hs y hy').le
  let C := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.metricComparisonOnOfGenuineTimeTowers h g W.embedding V (Icc (-modelDepth eps) 0)
    (uniqueDiffOn_Icc (neg_lt_zero.mpr (inv_pos.mpr W.eps_pos))) (modelOrder eps) eps
    A' B' hA'₀ hB'₀ (fun q s hs y _hy => hA' q s hs y)
    (fun q s hs y _hy => hB' q s hs y) hbound
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (h 0) := by
    refine ⟨?_⟩
    exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (P.atTime 0) (hP.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  have htime : (0 : ℝ) ∈ Icc (-modelDepth eps) 0 :=
    ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩
  obtain ⟨eta, heta, hcapture⟩ := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.exists_source_capture_reserve h g W.embedding z
    htime W.eps_pos W.eps_lt_one C
    (RiemannianMetricComplete.closedEBall_isCompact hcomplete z (modelRadius eps)) (hVU.trans hU)
  let W' : WindowedModelWitness eps kappa S D (W.embedding z) t' := {
    eps_pos := W.eps_pos
    eps_lt_one := W.eps_lt_one
    time_mem := ht'
    scalar_pos := hQ
    window_mem := hwindow
    model := P
    model_ancient := hP
    model_scalar_base := hPbase
    embedding := W.embedding
    buffered_ball := hbuff
    base_map := rfl
    comparison := C
    source_capture := by
      intro q hq
      have hq' : q ∈ riemannianClosedBallOf (g 0) (W.embedding z) (modelRadius eps - 1 + eta) := by
        change riemannianEDistOf (g 0) (W.embedding z) q ≤ ENNReal.ofReal (modelRadius eps - 1 + eta)
        exact (le_of_lt hq).trans (ENNReal.ofReal_le_ofReal (by linarith))
      obtain ⟨y, hy, hyq⟩ := hcapture hq'
      exact ⟨y, hU (hVU hy), hyq⟩ }
  refine ⟨W', ?_⟩
  intro a b hab s hs y hy
  change y ∈ V at hy
  have hy' : y ∈ riemannianClosedBallOf
      (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.metric 0)) z (modelRadius eps) := by
    simpa only [V, h, rescaledMetric, parabolicTime_zero] using hy
  exact hstrict a b hab s hs y hy'

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end

set_option autoImplicit false
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

theorem WindowedModelWitness.eventually_strict_of_regular_window
    (hS : IsSolutionOn S D) {eps kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness eps kappa S D x t)
    (hwindow : Icc (t - (eps * S.scalar t x)⁻¹) t ⊆ D.regular)
    (hstrict : ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint (modelRadius eps),
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (W.comparison.jet b s)
          (W.model.S.metric s) (W.model.S.metric s) y < eps) :
    ∀ᶠ q : M × ℝ in 𝓝 (x, t),
      Icc (q.2 - (eps * S.scalar q.2 q.1)⁻¹) q.2 ⊆ D.regular ∧
      ∃ W' : WindowedModelWitness eps kappa S D q.1 q.2,
        ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
          ∀ y ∈ riemannianClosedBallOf (W'.model.S.metric 0) W'.model.basepoint (modelRadius eps),
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (W'.comparison.jet b s)
              (W'.model.S.metric s) (W'.model.S.metric s) y < eps := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let Good (q : M × ℝ) : Prop :=
    Icc (q.2 - (eps * S.scalar q.2 q.1)⁻¹) q.2 ⊆ D.regular ∧
    ∃ W' : WindowedModelWitness eps kappa S D q.1 q.2,
      ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (W'.model.S.metric 0) W'.model.basepoint (modelRadius eps),
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (W'.comparison.jet b s)
            (W'.model.S.metric s) (W'.model.S.metric s) y < eps
  change ∀ᶠ q in 𝓝 (x, t), Good q
  obtain ⟨a, c, b, hac, hclo, htb, hslab, hreg⟩ := W.exists_common_source_slab hwindow
  have hback : t - (eps * S.scalar t x)⁻¹ < t :=
    sub_lt_self _ (inv_pos.mpr (mul_pos W.eps_pos W.scalar_pos))
  have hcb : c < b := (hclo.trans hback).trans htb
  let J := Icc c b
  let L := Icc (-2 * modelDepth eps - 1) 0
  let K := riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint (modelRadius eps + 1)
  obtain ⟨U, A, B, hKU, hU, hA₀, hB₀, hA, hB⟩ :=
    W.exists_common_raw_time_towers hS hac hcb hslab hreg
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
  have hvalid := W.eventually_admissible_recentering hS hac hclo htb hslab hreg
  obtain ⟨hx, hc₀, _hQ₀, _hbuff₀, _hcmp₀, _ht₀, _hwin₀, hSource₀, hModel₀⟩ := hvalid.self_of_nhds
  have hp : W.model.basepoint ∈ W.embedding.source := by
    apply W.buffered_ball
    change riemannianEDistOf (W.model.S.metric 0) W.model.basepoint W.model.basepoint ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hinv : W.embedding.symm x = W.model.basepoint :=
    (congrArg (W.embedding.symm : M → W.model.M) W.base_map.symm).trans (W.embedding.left_inv' hp)
  have hcone : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hmodelSub : Icc (-modelDepth eps) 0 ⊆ L := by
    intro s hs
    simpa only [hinv, hcone, parabolicTime, zero_add, div_one] using hModel₀ hs
  have hsmallU : riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint (modelRadius eps) ⊆ U :=
    (riemannianClosedBallOf_mono _ _ (le_add_of_nonneg_right zero_le_one)).trans hKU
  have hOld := W.strict_original_error_of_time_towers A B U hsmallU hA₀ hB₀ J L
    hA hB hSource₀ hmodelSub hstrict
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0) := by
    refine ⟨?_⟩
    exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (W.model.atTime 0)
      (W.model_ancient.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  have hK : IsCompact K := RiemannianMetricComplete.closedEBall_isCompact hcomplete _ _
  have hdepth : 0 < modelDepth eps := inv_pos.mpr W.eps_pos
  have hmodelSlab : Icc (-2 * modelDepth eps - 2) 0 ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := fun _ hr => hr.2
  have hmodelReg : Ioo (-2 * modelDepth eps - 2) 0 ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := fun _ hr => hr.2
  let F := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) W.model.M
  have hBzero (s : ℝ) (y : W.model.M) (_hy : y ∈ U) (v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
      B 0 s y v = (W.model.S.metric s).inner (F y)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y (v 0)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y (v 1)) := by
    change B 0 s y v = (W.model.S.metric s).inner y
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (id : W.model.M → W.model.M) y (v 0))
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (id : W.model.M → W.model.M) y (v 1))
    simp only [hB₀, metricTensorField_apply, mfderiv_id, ContinuousLinearMap.id_apply]
  have hAreg := partial_pullback_time_tower_contDiffOn_closed S hS hac hcb hslab hreg
    W.embedding U hU A hA₀ (fun q s hs y _hy => hA q s hs y)
  have hBreg := partial_pullback_time_tower_contDiffOn_closed W.model.S W.model.isSolution
    (a := -2 * modelDepth eps - 2) (c := -2 * modelDepth eps - 1) (b := 0)
    (by linarith) (by linarith) hmodelSlab hmodelReg F U (Set.subset_univ _) B hBzero
    (fun q s hs y _hy => hB q s hs y)
  have hscaleOne (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.model.M) : scaleMetric 1 zero_lt_one g = g :=
    SmoothRiemannianMetric.ext_inner (fun y v w => by simp only [scaleMetric_inner, one_mul])
  by_contra hnot
  have hfreq : ∃ᶠ q in 𝓝 (x, t), ¬ Good q := by
    simpa only [Filter.Frequently, not_not] using hnot
  obtain ⟨q, hq, hbad⟩ := Filter.exists_seq_forall_of_frequently (hfreq.and_eventually hvalid)
  choose hc hQ hbuff hcmp htime hwindow' hsourceMap hmodelMap using fun n => (hbad n).2.2
  let center (n : ℕ) := W.embedding.symm (q n).1
  let time (n : ℕ) := (q n).2
  let Q (n : ℕ) := S.scalar (q n).2 (q n).1
  let C (n : ℕ) := W.model.S.scalar 0 (center n)
  have htimeLim : Tendsto time atTop (𝓝 t) := (continuous_snd.tendsto (x, t)).comp hq
  have hcenterLim : Tendsto center atTop (𝓝 W.model.basepoint) := by
    have hh := (W.embedding.symm.contMDiffOn_toFun.continuousOn.continuousAt
      (W.embedding.open_target.mem_nhds hx)).tendsto.comp ((continuous_fst.tendsto (x, t)).comp hq)
    rw [hinv] at hh
    exact hh
  have hswap : Continuous (fun z : M × ℝ => (z.2, z.1)) :=
    continuous_snd.prodMk continuous_fst
  have hwithin : Tendsto (fun n => ((q n).2, (q n).1)) atTop
      (𝓝[D.carrier ×ˢ (Set.univ : Set M)] (t, x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hswap.tendsto (x, t)).comp hq,
      Filter.Eventually.of_forall (fun n => ⟨htime n, mem_univ _⟩)⟩
  have hQlim : Tendsto Q atTop (𝓝 (S.scalar t x)) :=
    Filter.Tendsto.comp (g := fun z : ℝ × M => S.scalar z.1 z.2)
      (f := fun n => ((q n).2, (q n).1))
      (hS.scalarCont (t, x) ⟨W.time_mem, mem_univ x⟩) hwithin
  have hClim : Tendsto C atTop (𝓝 (1 : ℝ)) := by
    have hscalar : ContinuousAt (fun z => W.model.S.scalar 0 z) W.model.basepoint :=
      (metricScalar_smooth (W.model.S.metric 0)).continuous.continuousAt
    have hh := hscalar.tendsto.comp hcenterLim
    rw [hcone] at hh
    exact hh
  have hpair (i j : ℕ) (hij : i + 2 * j ≤ modelOrder eps) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (scaleMetric (C n) (hc n) (W.model.S.metric 0)) (center n) (modelRadius eps),
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith i
            (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower A (time n) (Q n) j s - DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower B 0 (C n) j s)
            (rescaledMetric W.model.S 0 (C n) (hc n) s)
            (rescaledMetric W.model.S 0 (C n) (hc n) s) y < eps := by
    have hAlpha : Tendsto (fun n => Q n * (Q n)⁻¹ ^ j) atTop
        (𝓝 (S.scalar t x * (S.scalar t x)⁻¹ ^ j)) := hQlim.mul ((hQlim.inv₀ W.scalar_pos.ne').pow j)
    have hBeta : Tendsto (fun n => C n * (C n)⁻¹ ^ j) atTop (𝓝 (1 : ℝ)) := by
      simpa only [inv_one, one_pow, one_mul] using hClim.mul ((hClim.inv₀ one_ne_zero).pow j)
    have hh := Geometry.Metric.eventually_strict_weighted_error_norm_on_scaled_ball
      (fun s => W.model.S.metric s) (A j) (B j) W.model.basepoint (modelRadius eps) hK
      (fun y hy => by
        obtain ⟨V₁, hV₁, hp₁, ht₁, hAc⟩ := hAreg (⟨y, hKU hy⟩ : U)
        obtain ⟨V₂, hV₂, hp₂, _ht₂, hBc⟩ := hBreg (⟨y, hKU hy⟩ : U)
        obtain ⟨V₃, hV₃, hp₃, _ht₃, hgc⟩ := solution_chartGram_contDiffOn_closed
          W.model.S W.model.isSolution (a := -2 * modelDepth eps - 2)
          (c := -2 * modelDepth eps - 1) (b := 0) (by linarith) (by linarith) hmodelSlab hmodelReg y
        refine ⟨V₁ ∩ (V₂ ∩ V₃), hV₁.inter (hV₂.inter hV₃), ⟨hp₁, hp₂, hp₃⟩,
          (fun z hz => ht₁ hz.1), ?_, ?_, ?_⟩
        · intro r s
          exact (hgc r s).mono (Set.prod_mono Subset.rfl (fun z hz => hz.2.2))
        · intro slots
          exact (hAc j slots).mono (Set.prod_mono Subset.rfl (fun z hz => hz.1))
        · intro slots
          exact (hBc j slots).mono (Set.prod_mono Subset.rfl (fun z hz => hz.2.1)))
      center hcenterLim time Q C (fun n => Q n * (Q n)⁻¹ ^ j) (fun n => C n * (C n)⁻¹ ^ j)
      W.scalar_pos hc zero_lt_one htimeLim hQlim hClim hAlpha hBeta i hcmp
      (fun n s hs => hsourceMap n hs)
      (fun n s hs => by simpa only [parabolicTime, zero_add] using hmodelMap n hs)
      (fun s hs => hSource₀ hs)
      (fun s hs => by simpa only [div_one] using hmodelSub hs)
      (fun s hs y hy => by
        have hy' : y ∈ riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint (modelRadius eps) := by
          simpa only [hscaleOne] using hy
        simpa only [div_one, one_smul, hscaleOne] using hOld i j hij s hs y hy')
    simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower, rescaledMetric, parabolicTime, zero_add] using hh
  have hfinite : {ij : ℕ × ℕ | ij.1 + 2 * ij.2 ≤ modelOrder eps}.Finite := by
    apply ((Finset.range (modelOrder eps + 1)).product (Finset.range (modelOrder eps + 1))).finite_toSet.subset
    intro ij hij
    change ij.1 + 2 * ij.2 ≤ modelOrder eps at hij
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hall := (Filter.eventually_all_finite hfinite).mpr (fun ij hij => hpair ij.1 ij.2 hij)
  obtain ⟨n, hn⟩ := hall.exists
  have hright : W.embedding (center n) = (q n).1 := W.embedding.right_inv' (hbad n).2.1
  have hnew := W.exists_recentered_strict_of_time_towers (center n) (time n) (hc n)
    (by simpa only [hright] using hQ n) (htime n)
    (by simpa only [hright] using (hwindow' n).trans D.regular_subset)
    U hU (hbuff n) ((hcmp n).trans hKU) A B hA₀ hB₀ J L hA hB
    (by simpa only [hright] using hsourceMap n) (hmodelMap n)
    (fun i j hij s hs y hy => by
      have hh := hn (i, j) hij s hs y hy
      simpa only [hright] using hh)
  apply (hbad n).1
  refine ⟨hwindow' n, ?_⟩
  rw [hright] at hnew
  exact hnew

theorem isOpen_setOf_regular_strict_model_witness (hS : IsSolutionOn S D) (eps kappa : ℝ) :
    IsOpen {q : M × ℝ |
      Icc (q.2 - (eps * S.scalar q.2 q.1)⁻¹) q.2 ⊆ D.regular ∧
      ∃ W : WindowedModelWitness eps kappa S D q.1 q.2,
        ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
          ∀ y ∈ riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint (modelRadius eps),
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (W.comparison.jet b s)
              (W.model.S.metric s) (W.model.S.metric s) y < eps} := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  obtain ⟨hwindow, W, hstrict⟩ := hq
  exact W.eventually_strict_of_regular_window hS hwindow hstrict

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
