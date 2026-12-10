module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.BallVolumeComparison
public import DifferentialGeometry.Geometry.Measure.RiemannianVolume.RestrictOpen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace Manifold
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

theorem volume_ball_ge_along_trace_of_isTracedRegion
    (H : ObservedHistory.{u}) (t v : Icc (0 : ℝ) H.horizon) (hvt : v ≤ t)
    (p : (H.stageAt t).Carrier) {ρ τ K κ R r : ℝ} (hK : 0 ≤ K)
    (h : H.isTracedRegion t p ρ τ K) (hv : (t : ℝ) - τ ≤ v)
    (A : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage t)
      (H.activeStage_mono hvt) p)
    (hRρ : R ≤ ρ)
    (hvolume : ∀ s : ℝ, 0 < s → s ≤ R →
      ENNReal.ofReal κ * ENNReal.ofReal s ^ 3 ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt t).Carrier
          (H.stageMetric (H.activeStage t) t)
          (riemannianBallOf (H.stageMetric (H.activeStage t) t) p s))
    (hr : 0 < r) (hrR : r ≤ R) :
    ENNReal.ofReal (Real.exp (-54 * K * τ) * κ) * ENNReal.ofReal r ^ 3 ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt v).Carrier
        (H.stageMetric (H.activeStage v) v)
        (riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (A.point (H.activeStage v) le_rfl (H.activeStage_mono hvt)) r) := by
  obtain ⟨a, hat, ha, U, hU, f, hf, hinj, hcross, hlast, S, hS, hmetric, hRm⟩ :=
    DifferentialGeometry.RicciFlow.Surgery.History.exists_common_flow_of_backwardTraces H t p h
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)
  have hav : a ≤ v := by change a.val ≤ v.val; rwa [ha]
  have hpU : p ∈ U := by
    rw [← SetLike.mem_coe, hU]
    change riemannianEDistOf (H.stageMetric (H.activeStage t) t) p p < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (And.left h)
  let x : U := ⟨p, hpU⟩
  let jt : H.StageInterval (H.activeStage a) (H.activeStage t) :=
    ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩
  let jv : H.StageInterval (H.activeStage a) (H.activeStage t) :=
    ⟨H.activeStage v, H.activeStage_mono hav, H.activeStage_mono hvt⟩
  have hflast : f jt = (Subtype.val : U → (H.stageAt t).Carrier) := funext hlast
  have hterminal : S.metric t =
      (H.stageMetric (H.activeStage t) t).restrictOpen U := by
    rw [hmetric jt t ⟨hat, le_rfl⟩ (H.activeStage_mem t)]
    apply SmoothRiemannianMetric.ext_inner
    intro y z w
    rw [localPullMetric_inner, hflast]
    simp only [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply]
    rfl
  have hearlier : S.metric v =
      localPullMetric (H.stageMetric (H.activeStage v) v) (f jv) (hf jv) :=
    hmetric jv v ⟨hav, hvt⟩ (H.activeStage_mem v)
  let B : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage t)
      (H.activeStage_mono hat) p :=
    { point := fun j hj hl => f ⟨j, hj, hl⟩ x
      endpoint_eq := hlast x
      crossing := fun i hi hl => hcross i hi hl x }
  have hcenter : f jv x = A.point (H.activeStage v) le_rfl (H.activeStage_mono hvt) :=
    (B.restrictFirst (H.activeStage_mono hav) (H.activeStage_mono hvt)).point_unique
      A (H.activeStage v) le_rfl (H.activeStage_mono hvt)
  let α : ℝ := Real.exp (-9 * K * τ)
  have hα : 0 < α := Real.exp_pos _
  have hα1 : α ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hK h.depth_pos.le]
  have hαr : 0 < α * r := mul_pos hα hr
  have hαrR : α * r ≤ R :=
    (mul_le_mul_of_nonneg_right hα1 hr.le).trans (by simpa only [one_mul] using hrR)
  have hsubset : riemannianBallOf (H.stageMetric (H.activeStage t) t) p (α * r) ⊆ U := by
    rw [hU]
    exact DifferentialGeometry.riemannianBallOf_mono _ _ (hαrR.trans hRρ)
  have hterminalVolume : ENNReal.ofReal κ * ENNReal.ofReal (α * r) ^ 3 ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel U (S.metric t)
        (riemannianBallOf (S.metric t) x (α * r)) := by
    rw [hterminal, DifferentialGeometry.Geometry.riemannianVolumeMeasure_ball_restrictOpen_eq_of_subset
      (H.stageMetric (H.activeStage t) t) U x (α * r) hsubset]
    exact hvolume (α * r) hαr hαrR
  have hcomparison := riemannianVolumeMeasure_ball_le_exp_mul_of_curvature_bound S hS
    (a := a.val) (b := t.val) (C := K ^ 2) Subset.rfl Subset.rfl hRm
    (show t.val ∈ Icc a.val t.val from ⟨hat, le_rfl⟩)
    (show v.val ∈ Icc a.val t.val from ⟨hav, hvt⟩) x (α * r)
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  norm_num only [hdim, Nat.cast_ofNat, Real.sqrt_sq hK] at hcomparison
  have htime : |(t : ℝ) - v| ≤ τ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (show (v : ℝ) ≤ t from hvt))]
    linarith
  have hradius : Real.exp (9 * K * |(t : ℝ) - v|) * (α * r) ≤ r := by
    dsimp only [α]
    rw [← mul_assoc, ← Real.exp_add]
    have he : Real.exp (9 * K * |(t : ℝ) - v| + -9 * K * τ) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hh := mul_le_mul_of_nonneg_left htime (by positivity : 0 ≤ 9 * K)
      linarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he hr.le
  have hfactor : Real.exp (27 * K * |(t : ℝ) - v|) ≤ Real.exp (27 * K * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime (by positivity))
  have hmap := Geometry.Measure.riemannianVolumeMeasure_ball_le_of_injective_local_isometry
    (S.metric v) (H.stageMetric (H.activeStage v) v) (f jv) (hf jv) (hinj jv)
    (fun y z w => by rw [hearlier, localPullMetric_inner]) x r
  rw [hcenter] at hmap
  have hupper : ENNReal.ofReal κ * ENNReal.ofReal (α * r) ^ 3 ≤
      ENNReal.ofReal (Real.exp (27 * K * τ)) *
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt v).Carrier
          (H.stageMetric (H.activeStage v) v)
          (riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) le_rfl (H.activeStage_mono hvt)) r) := by
    refine hterminalVolume.trans (hcomparison.trans ?_)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hfactor)
      ((MeasureTheory.measure_mono (DifferentialGeometry.riemannianBallOf_mono _ _ hradius)).trans hmap)
  have hcancel : ENNReal.ofReal (Real.exp (-27 * K * τ)) *
      ENNReal.ofReal (Real.exp (27 * K * τ)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    rw [show -27 * K * τ + 27 * K * τ = 0 by ring,
      Real.exp_zero, _root_.ENNReal.ofReal_one]
  have hlower := mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp (-27 * K * τ)))) hupper
  have hcancelVolume : ENNReal.ofReal (Real.exp (-27 * K * τ)) *
      (ENNReal.ofReal (Real.exp (27 * K * τ)) *
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt v).Carrier
          (H.stageMetric (H.activeStage v) v)
          (riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (A.point (H.activeStage v) le_rfl (H.activeStage_mono hvt)) r)) =
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt v).Carrier
        (H.stageMetric (H.activeStage v) v)
        (riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (A.point (H.activeStage v) le_rfl (H.activeStage_mono hvt)) r) := by
    rw [← mul_assoc, hcancel, one_mul]
  rw [hcancelVolume] at hlower
  have hexp : Real.exp (-27 * K * τ) * α ^ 3 = Real.exp (-54 * K * τ) := by
    dsimp only [α]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hcoef : ENNReal.ofReal (Real.exp (-27 * K * τ)) *
      (ENNReal.ofReal κ * ENNReal.ofReal (α * r) ^ 3) =
      ENNReal.ofReal (Real.exp (-54 * K * τ) * κ) * ENNReal.ofReal r ^ 3 := by
    rw [ENNReal.ofReal_mul hα.le, mul_pow]
    calc
      _ = (ENNReal.ofReal (Real.exp (-27 * K * τ)) * ENNReal.ofReal α ^ 3) *
          ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 := by ring
      _ = _ := by
        rw [← ENNReal.ofReal_pow hα.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          hexp, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rwa [hcoef] at hlower

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
