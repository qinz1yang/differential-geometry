module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.LocalPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Metric.Isometry.Local

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Set Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators Interval

universe u v z uSmoothJoin uPositiveStages uStageSmooth

theorem exists_partialDiffeomorph_isometry_of_pullback_metric_and_germ
    {X : Type v} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    {Y : Type z} [TopologicalSpace Y] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Y]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Y] [T2Space Y]
    (A : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X))
    (B : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := Y))
    (f : X → Y) (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f)
    (T r : ℝ) (alpha : ℝ → X) (beta : ℝ → Y)
    (halpha : MDifferentiableAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel alpha r)
    (hcurve : f ∘ alpha =ᶠ[𝓝 r] beta)
    (hmetric : A.metric (T - r ^ 2) =
      localPullMetric (B.metric (T - r ^ 2)) f hf) :
    ∃ F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel X Y ∞,
      EqOn f F F.source ∧ alpha r ∈ F.source ∧ beta r ∈ F.symm.source ∧
      F (alpha r) = beta r ∧ F.symm (beta r) = alpha r ∧
      F ∘ alpha =ᶠ[𝓝 r] beta ∧ F.symm ∘ beta =ᶠ[𝓝 r] alpha ∧
      (∀ x ∈ F.source, ∀ V W : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        (A.metric (T - r ^ 2)).inner x V W =
          (B.metric (T - r ^ 2)).inner (F x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : X → Y) x V)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : X → Y) x W)) ∧
      (∀ y ∈ F.symm.source, ∀ V W : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        (B.metric (T - r ^ 2)).inner y V W =
          (A.metric (T - r ^ 2)).inner (F.symm y)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.symm : Y → X) y V)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.symm : Y → X) y W)) ∧
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : X → Y) (alpha r)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alpha r) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) beta r ∧
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.symm : Y → X) (beta r)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) beta r) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alpha r ∧
      A.scalar (T - r ^ 2) (alpha r) = B.scalar (T - r ^ 2) (beta r) ∧
      lRegularizedLagrangian A T alpha r = lRegularizedLagrangian B T beta r := by
  obtain ⟨F, hEq, hsource, hforward, hscalarPoint⟩ :=
    DifferentialGeometry.Geometry.Metric.Isometry.IsLocalDiffeomorph.exists_partialDiffeomorph_isometry
      (g := A.metric (T - r ^ 2)) (h := B.metric (T - r ^ 2)) hf
      (Eventually.of_forall fun x v w => by
        rw [hmetric, localPullMetric_inner])
  have hstay : ∀ᶠ t in 𝓝 r, alpha t ∈ F.source :=
    halpha.continuousAt.preimage_mem_nhds (F.open_source.mem_nhds hsource)
  have hcenter : F ∘ alpha =ᶠ[𝓝 r] beta := by
    filter_upwards [hstay, hcurve] with t ht hct
    exact (hEq ht).symm.trans hct
  have hpoint : F (alpha r) = beta r := hcenter.self_of_nhds
  have htarget : beta r ∈ F.symm.source := hpoint ▸ F.map_source hsource
  have hpointInv : F.symm (beta r) = alpha r := by
    rw [← hpoint]
    exact F.left_inv hsource
  have hcenterInv : F.symm ∘ beta =ᶠ[𝓝 r] alpha := by
    filter_upwards [hstay, hcenter] with t ht hct
    change F.symm (beta t) = alpha t
    rw [← hct]
    exact F.left_inv ht
  have hinverse (y : Y) (hy : y ∈ F.symm.source) (V W : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
      (B.metric (T - r ^ 2)).inner y V W =
        (A.metric (T - r ^ 2)).inner (F.symm y)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.symm : Y → X) y V)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.symm : Y → X) y W) := by
    have hright : (F : X → Y) ∘ (F.symm : Y → X) =ᶠ[𝓝 y] id := by
      filter_upwards [F.symm.open_source.mem_nhds hy] with z hz
      exact F.right_inv hz
    have hcomp (Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
        mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : X → Y) (F.symm y)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.symm : Y → X) y Z) = Z := by
      have hh := mfderiv_comp_apply y
        (F.mdifferentiableAt (by simp) (F.symm.map_source hy))
        (F.symm.mdifferentiableAt (by simp) hy) Z
      rw [hright.mfderiv_eq, mfderiv_id] at hh
      exact hh.symm
    have hm := hforward (F.symm y) (F.symm.map_source hy)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.symm : Y → X) y V)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.symm : Y → X) y W)
    rw [hcomp, hcomp] at hm
    exact (congrArg (fun z : Y => (B.metric (T - r ^ 2)).inner z V W)
      (F.right_inv hy)).symm.trans hm.symm
  have hvel : (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : X → Y) (alpha r)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alpha r) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) beta r := by
    let one : TangentSpace 𝓘(ℝ, ℝ) r :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) r).symm (1 : ℝ)
    have hcomp := mfderiv_comp_apply r (F.mdifferentiableAt (by simp) hsource) halpha one
    have hmf := hcenter.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    have hm := congrArg
      (fun D : TangentSpace 𝓘(ℝ, ℝ) r →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((F ∘ alpha) r) =>
        DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
          (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) ((F ∘ alpha) r) (D one)) hmf
    dsimp only [Function.comp_apply] at hm
    rw [hpoint] at hm
    have hvelEq : (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (F ∘ alpha) r : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) beta r := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        tangentSpaceCast] using! hm
    exact (show (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F : X → Y) (alpha r)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alpha r) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (F ∘ alpha) r from by
      simpa only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity] using! hcomp.symm).trans hvelEq
  have hbeta : MDifferentiableAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel beta r :=
    ((F.mdifferentiableAt (by simp) hsource).comp r halpha).congr_of_eventuallyEq hcenter.symm
  have hvelInv : (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.symm : Y → X) (beta r)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) beta r) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alpha r := by
    let one : TangentSpace 𝓘(ℝ, ℝ) r :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) r).symm (1 : ℝ)
    have hcomp := mfderiv_comp_apply r (F.symm.mdifferentiableAt (by simp) htarget) hbeta one
    have hmf := hcenterInv.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    have hm := congrArg
      (fun D : TangentSpace 𝓘(ℝ, ℝ) r →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((F.symm ∘ beta) r) =>
        DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
          (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) ((F.symm ∘ beta) r) (D one)) hmf
    dsimp only [Function.comp_apply] at hm
    rw [hpointInv] at hm
    have hvelEq : (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (F.symm ∘ beta) r : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alpha r := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        tangentSpaceCast] using! hm
    exact (show (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.symm : Y → X) (beta r)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) beta r) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (F.symm ∘ beta) r from by
      simpa only [DifferentialGeometry.Geometry.Metric.Defs.lVelocity] using! hcomp.symm).trans hvelEq
  have hscalar : A.scalar (T - r ^ 2) (alpha r) = B.scalar (T - r ^ 2) (beta r) := by
    change metricScalarAt (A.metric (T - r ^ 2)) (alpha r) =
      metricScalarAt (B.metric (T - r ^ 2)) (beta r)
    simpa only [hpoint] using hscalarPoint
  have hLag : lRegularizedLagrangian A T alpha r = lRegularizedLagrangian B T beta r := by
    calc
      lRegularizedLagrangian A T alpha r =
          lRegularizedLagrangian (B.localPullback f hf) T alpha r := by
        simp only [lRegularizedLagrangian, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar,
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.localPullback_metric, hmetric]
      _ = lRegularizedLagrangian B T (f ∘ alpha) r :=
        lRegularizedLagrangian_localPullback B f hf T halpha
      _ = lRegularizedLagrangian B T beta r := by
        simp only [lRegularizedLagrangian, DifferentialGeometry.Geometry.Metric.Defs.lVelocity, hcurve.mfderiv_eq, hcurve.self_of_nhds]
        exact congrArg (fun y : Y =>
          (1 / 2 : ℝ) * (B.metric (T - r ^ 2)).inner y
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) beta r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) beta r) +
          2 * r ^ 2 * B.scalar (T - r ^ 2) (beta r)) hcurve.self_of_nhds
  exact ⟨F, hEq, hsource, htarget, hpoint, hpointInv, hcenter, hcenterInv,
    hforward, hinverse, hvel, hvelInv, hscalar, hLag⟩

theorem metric_eq_at_clocks_around_surgery_time
    (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    {X : Type v} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X))
    (oldMap : X → (H.stage i.castSucc).Carrier)
    (newMap : X → (H.stage i.succ).Carrier)
    (hold : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ oldMap)
    (hnew : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ newMap)
    (C D T c w d : ℝ) (hc : 0 ≤ c) (hcw : c < w) (hwd : w < d)
    (hwclock : T - w ^ 2 = H.time i.succ)
    (hcclock : T - c ^ 2 ∈ Ioo C D) (hdclock : T - d ^ 2 ∈ Ioo C D)
    (hOld : ∀ t ∈ Ico C (H.time i.succ), S.metric t =
      localPullMetric (H.stageMetric i.castSucc t) oldMap hold)
    (hNew : ∀ t ∈ Icc (H.time i.succ) D, S.metric t =
      localPullMetric (H.stageMetric i.succ t) newMap hnew) :
    T - c ^ 2 ∈ Ioo (H.time i.succ) D ∧
      T - d ^ 2 ∈ Ioo C (H.time i.succ) ∧
      S.metric (T - c ^ 2) =
        localPullMetric (H.stageMetric i.succ (T - c ^ 2)) newMap hnew ∧
      S.metric (T - d ^ 2) =
        localPullMetric (H.stageMetric i.castSucc (T - d ^ 2)) oldMap hold := by
  have hw : 0 ≤ w := hc.trans hcw.le
  have hdc : H.time i.succ < T - c ^ 2 := by
    have hs := (sq_lt_sq₀ hc hw).mpr hcw
    linarith only [hs, hwclock]
  have hdd : T - d ^ 2 < H.time i.succ := by
    have hs := (sq_lt_sq₀ hw (hw.trans hwd.le)).mpr hwd
    linarith only [hs, hwclock]
  exact ⟨⟨hdc, hcclock.2⟩, ⟨hdclock.1, hdd⟩,
    hNew _ ⟨hdc.le, hcclock.2.le⟩, hOld _ ⟨hdclock.1.le, hdd⟩⟩

theorem exists_smooth_survivor_directed_joins
    (H : ObservedHistory.{uSmoothJoin}) (i : Fin H.eventCount)
    {C D T c d : ℝ} (hiT : H.time i.succ ≤ T) (hc : 0 ≤ c)
    (hcw : c < Real.sqrt (T - H.time i.succ))
    (hwd : Real.sqrt (T - H.time i.succ) < d)
    (W : TopologicalSpace.Opens (H.event i).incoming.terminalRegularOpen)
    (FC : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.event i).incoming.terminalRegularOpen (H.stage i.succ).Carrier ∞)
    (SS : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W))
    (SN : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage i.succ).Carrier))
    (SO : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (H.stage i.castSucc).Carrier))
    (hold : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : W => z.val.val))
    (hnew : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : W => FC z.val))
    (hMN : ∀ t, SN.metric t = H.stageMetric i.succ t)
    (hMO : ∀ t, SO.metric t = H.stageMetric i.castSucc t)
    (hOld : ∀ t ∈ Ico C (H.time i.succ), SS.metric t =
      localPullMetric (H.stageMetric i.castSucc t) (fun z : W => z.val.val) hold)
    (hNew : ∀ t ∈ Icc (H.time i.succ) D, SS.metric t =
      localPullMetric (H.stageMetric i.succ t) (fun z : W => FC z.val) hnew)
    (hclockc : T - c ^ 2 ∈ Ioo C D) (hclockd : T - d ^ 2 ∈ Ioo C D)
    (eta : ℝ → W) (alphaN gammaN : ℝ → (H.stage i.succ).Carrier)
    (alphaO gammaO : ℝ → (H.stage i.castSucc).Carrier)
    (hmdc : MDifferentiableAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel eta c)
    (hmdd : MDifferentiableAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel eta d)
    (hGermN : ((fun z : W => FC z.val) ∘ eta) =ᶠ[𝓝 c] gammaN)
    (hGermO : ((fun z : W => z.val.val) ∘ eta) =ᶠ[𝓝 d] gammaO)
    (hOrdN : alphaN =ᶠ[𝓝 c] gammaN) (hOrdO : alphaO =ᶠ[𝓝 d] gammaO) :
    ∃ (Fn : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel W (H.stage i.succ).Carrier ∞)
      (Fo : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel W (H.stage i.castSucc).Carrier ∞),
      EqOn (fun z : W => FC z.val) Fn Fn.source ∧
      EqOn (fun z : W => z.val.val) Fo Fo.source ∧
      (alphaN c ∈ Fn.symm.source ∧
        (Fn.symm : _ → _) ∘ alphaN =ᶠ[𝓝 c] eta ∧
        (∀ y ∈ Fn.symm.source, ∀ V W : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          (SN.metric (T - c ^ 2)).inner y V W =
            (SS.metric (T - c ^ 2)).inner (Fn.symm y)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Fn.symm : _ → _) y V)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Fn.symm : _ → _) y W)) ∧
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Fn.symm : _ → _) (alphaN c)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alphaN c) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
            DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) eta c ∧
        SN.scalar (T - c ^ 2) (alphaN c) = SS.scalar (T - c ^ 2) (eta c) ∧
        lRegularizedLagrangian SN T alphaN c = lRegularizedLagrangian SS T eta c) ∧
      (eta d ∈ Fo.source ∧
        (Fo : _ → _) ∘ eta =ᶠ[𝓝 d] alphaO ∧
        (∀ y ∈ Fo.source, ∀ V W : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          (SS.metric (T - d ^ 2)).inner y V W =
            (SO.metric (T - d ^ 2)).inner (Fo y)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Fo : _ → _) y V)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Fo : _ → _) y W)) ∧
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Fo : _ → _) (eta d)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) eta d) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
            DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) alphaO d ∧
        SS.scalar (T - d ^ 2) (eta d) = SO.scalar (T - d ^ 2) (alphaO d) ∧
        lRegularizedLagrangian SS T eta d = lRegularizedLagrangian SO T alphaO d) := by
  have hwclock : T - (Real.sqrt (T - H.time i.succ)) ^ 2 = H.time i.succ := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hiT)]
    ring
  have hclocks := H.metric_eq_at_clocks_around_surgery_time i SS
    (fun z : W => z.val.val) (fun z : W => FC z.val) hold hnew
    C D T c (Real.sqrt (T - H.time i.succ)) d hc hcw hwd hwclock hclockc hclockd hOld hNew
  have hmN : SS.metric (T - c ^ 2) =
      localPullMetric (SN.metric (T - c ^ 2)) (fun z : W => FC z.val) hnew := by
    rw [hMN]
    exact hclocks.2.2.1
  have hmO : SS.metric (T - d ^ 2) =
      localPullMetric (SO.metric (T - d ^ 2)) (fun z : W => z.val.val) hold := by
    rw [hMO]
    exact hclocks.2.2.2
  obtain ⟨Fn, hEqN, _, hTarget, _, _, _, hInv, _, hInvMetric, _, hInvVel, hScalarN, hLagN⟩ :=
    exists_partialDiffeomorph_isometry_of_pullback_metric_and_germ SS SN (fun z : W => FC z.val) hnew T c
      eta alphaN hmdc (hGermN.trans hOrdN.symm) hmN
  obtain ⟨Fo, hEqO, hSource, _, _, _, hForward, _, hMetric, _, hVel, _, hScalarO, hLagO⟩ :=
    exists_partialDiffeomorph_isometry_of_pullback_metric_and_germ SS SO (fun z : W => z.val.val) hold T d
      eta alphaO hmdd (hGermO.trans hOrdO.symm) hmO
  exact ⟨Fn, Fo, hEqN, hEqO,
    ⟨hTarget, hInv, hInvMetric, hInvVel, hScalarN.symm, hLagN.symm⟩,
    ⟨hSource, hForward, hMetric, hVel, hScalarO, hLagO⟩⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
