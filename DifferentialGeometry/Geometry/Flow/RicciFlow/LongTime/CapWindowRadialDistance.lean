module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventCapNoShortcut
public import DifferentialGeometry.Geometry.Metric.ConvexSourceLipschitz
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventCapNoShortcut

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology (actual_window_quad_bounds)

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {fixed : Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem window_tip_dist_le (S : E.PresentedStaticCap fixed D m ε b)
    (hcan : S.hasCanonicalWindow) (hε : ε ≤ 1 / 2) (x : Neck.StaticCap.standardCapWindow D) (hx : ‖x.val‖ < D)
    (hx0 : (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Neck.StaticCap.standardCapWindow D) :
    riemannianEDistOf E.outputMetric (S.window x) (S.window ⟨0, hx0⟩) ≤
      ENNReal.ofReal (Real.sqrt (3 / 2) / Real.sqrt S.neck.scale * ‖x.val‖) := by
  classical
  have hq : 0 < S.neck.scale := S.neck.scale_pos
  let f : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → Q.Carrier := fun p =>
    if h : p ∈ Neck.StaticCap.standardCapWindow D then S.window ⟨p, h⟩ else S.window x
  have hfval : ∀ y : Neck.StaticCap.standardCapWindow D, f y.val = S.window y := by
    intro y
    simp only [f, y.2, ↓reduceDIte]
  have hcomp : (fun y : Neck.StaticCap.standardCapWindow D => f y.val) = S.window := funext hfval
  have hfat : ∀ y : Neck.StaticCap.standardCapWindow D, ContMDiffAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f y.val := by
    intro y
    have h : ContMDiffAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : Neck.StaticCap.standardCapWindow D => f z.val) y := by
      rw [hcomp]
      exact S.window_smooth.contMDiff.contMDiffAt
    exact contMDiffAt_subtype_iff.mp h
  have hU : IsOpen (Neck.StaticCap.standardCapWindow D : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := (Neck.StaticCap.standardCapWindow D).isOpen
  have hf : ContMDiffOn 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 f (Neck.StaticCap.standardCapWindow D : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
    fun p hp => ((hfat ⟨p, hp⟩).of_le (by simp)).contMDiffWithinAt
  have hSU : Metric.ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) D ⊆ (Neck.StaticCap.standardCapWindow D : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := by
    intro p hp
    change ‖p‖ < D + 1
    rw [Metric.mem_ball, dist_zero_right] at hp
    linarith
  let C : ℝ≥0 := ⟨Real.sqrt (3 / 2) / Real.sqrt S.neck.scale, by positivity⟩
  have hC : ∀ p ∈ Metric.ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) D, ∀ v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace,
      Real.sqrt (E.outputMetric.inner (f p) (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel f p v)
        (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel f p v)) ≤ C * ‖v‖ := by
    intro p hp v
    have hpU := hSU hp
    let y : Neck.StaticCap.standardCapWindow D := ⟨p, hpU⟩
    have hyn : ‖y.val‖ < D := by
      change ‖p‖ < D
      rwa [Metric.mem_ball, dist_zero_right] at hp
    have hD : mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window y =
        mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel f p := by
      rw [← hcomp]
      change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (f ∘ Subtype.val) y = _
      rw [mfderiv_comp y ((hfat y).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (U := Neck.StaticCap.standardCapWindow D) (n := ∞)).contMDiffAt
          |>.mdifferentiableAt (by simp)),
        DifferentialGeometry.mfderiv_subtype_val]
      rfl
    have hquad := (actual_window_quad_bounds S hcan hε y hyn v).2
    have hstd := DifferentialGeometry.Geometry.Neck.metric_inner_le y.val v
    have hfp : f p = S.window y := hfval y
    rw [← hD, hfp]
    set X := E.outputMetric.inner (S.window y) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window y v)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window y v) with hXdef
    have hX : 0 ≤ X := metric_inner_self_nonneg E.outputMetric _ _
    have hXle : X ≤ (3 / 2) / S.neck.scale * ‖v‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq]
      nlinarith
    calc Real.sqrt X ≤ Real.sqrt ((3 / 2) / S.neck.scale * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hXle
      _ = C * ‖v‖ := by
        change _ = Real.sqrt (3 / 2) / Real.sqrt S.neck.scale * ‖v‖
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div' _ hq.le, Real.sqrt_sq (norm_nonneg v)]
  have hxS : x.val ∈ Metric.ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) D := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hx
  have h0S : (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Metric.ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) D := by
    rw [Metric.mem_ball, dist_self]
    exact (norm_nonneg x.val).trans_lt hx
  have hmain := riemannian_edist_le_on_convex_source E.outputMetric hU hf hSU
    (convex_ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) D) hC hxS h0S
  rw [hfval x, show f 0 = S.window ⟨0, hx0⟩ from hfval ⟨0, hx0⟩] at hmain
  refine hmain.trans_eq ?_
  rw [edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
  rfl



end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap
