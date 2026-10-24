import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CanonicalStaticWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

universe u

def FineCapRealization {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
    {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m ε b) (D' : ℝ) (m' : ℕ) (ε' : ℝ) : Prop :=
  ∃ (x₀ : E.incoming.terminalRegularOpen) (δ : ℝ) (k : ℕ)
    (d : normalizedDatum E.terminal.metric x₀ δ k)
    (w : DifferentialGeometry.RicciFlow.StandardCap.CanonicalStaticInsertionWitness d
      fixed.collarLength fixed.collar_pos D' m' ε')
    (J : standardCapWindow D' → Q.Carrier),
    IsSmoothEmbedding ThreeModel ThreeModel ∞ J ∧
    metricScalarAt E.terminal.metric x₀ = S.neck.scale ∧
    (∀ x (v z : TangentSpace ThreeModel x), w.windowMetric.inner x v z =
      S.neck.scale * E.outputMetric.inner (J x)
        (mfderiv ThreeModel ThreeModel J x v) (mfderiv ThreeModel ThreeModel J x z)) ∧
    ∀ z : ThreeBall, ∃ x : standardCapWindow D',
      ‖x.val‖ ≤ DifferentialGeometry.RicciFlow.StandardCap.transitionEnd ∧
      J x = S.inclusion (S.witness.cap z)

namespace FineCapRealization

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}

theorem mono {S : E.PresentedStaticCap fixed D m ε b}
    {D' D'' ε' ε'' : ℝ} {m' m'' : ℕ} (h : FineCapRealization S D' m' ε')
    (hD'' : 0 < D'') (hDD : D'' ≤ D')
    (hcap : DifferentialGeometry.RicciFlow.StandardCap.transitionEnd < D'' + 1)
    (hm : m'' ≤ m') (hε : ε' ≤ ε'') : FineCapRealization S D'' m'' ε'' := by
  obtain ⟨x₀, δ, k, d, w, J, hJ, hscale, hmetric, hcover⟩ := h
  let hsub : standardCapWindow D'' ≤ standardCapWindow D' :=
    fun _ hx => hx.trans_le (add_le_add hDD (le_refl 1))
  refine ⟨x₀, δ, k, d, (w.weakenOrderAccuracy hm hε).restrictWindow hD'' hDD,
    J ∘ TopologicalSpace.Opens.inclusion hsub,
    hJ.comp (isSmoothEmbedding_opens_inclusion hsub) (by simp), hscale, ?_, ?_⟩
  · intro x v z
    rw [DifferentialGeometry.RicciFlow.StandardCap.CanonicalStaticInsertionWitness.restrictWindow_windowMetric,
      DifferentialGeometry.RicciFlow.StandardCap.CanonicalStaticInsertionWitness.weakenOrderAccuracy_windowMetric]
    refine (hmetric (TopologicalSpace.Opens.inclusion hsub x) v z).trans ?_
    have hmd : MDifferentiableAt ThreeModel ThreeModel J
        (TopologicalSpace.Opens.inclusion hsub x) :=
      hJ.contMDiff.mdifferentiableAt (by simp)
    have hmd' : MDifferentiableAt ThreeModel ThreeModel
        (TopologicalSpace.Opens.inclusion hsub) x :=
      (contMDiff_inclusion (I := ThreeModel) (n := ∞) hsub).contMDiffAt.mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    rw [mfderiv_comp_apply x (f := TopologicalSpace.Opens.inclusion hsub) (g := J) hmd hmd' v,
      mfderiv_comp_apply x (f := TopologicalSpace.Opens.inclusion hsub) (g := J) hmd hmd' z,
      mfderiv_opens_incl (I := ThreeModel) hsub x]
    rfl
  · intro z
    obtain ⟨x, hx, hpoint⟩ := hcover z
    refine ⟨⟨x.val, hx.trans_lt hcap⟩, hx, ?_⟩
    change J ⟨x.val, (hx.trans_lt hcap).trans_le (add_le_add hDD (le_refl 1))⟩ = _
    exact hpoint

end FineCapRealization

theorem fineCapRealization_of_sameCap {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    {E : MetricCutCapEvent P Q a s} {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    {b : E.RetainedBoundaryIndex} (S : E.PresentedStaticCap fixed D m ε b)
    {D' ε' : ℝ} {m' : ℕ} (S' : E.PresentedStaticCap fixed D' m' ε' b)
    (hS' : S'.hasCanonicalWindow) (hscale : S'.neck.scale = S.neck.scale)
    (hcap : ∀ z, S'.inclusion (S'.witness.cap z) = S.inclusion (S.witness.cap z)) :
    FineCapRealization S D' m' ε' := by
  obtain ⟨x₀, δ, k, d, w, hsc, hmetric, hcover⟩ := hS'
  refine ⟨x₀, δ, k, d, w, S'.window, S'.window_smooth, hsc.trans hscale, ?_, ?_⟩
  · intro x v z
    rw [← hscale]
    exact hmetric x v z
  · intro z
    obtain ⟨x, hx, hpoint⟩ := hcover z
    exact ⟨x, hx, hpoint.trans (hcap z)⟩

end DifferentialGeometry.PDE.RicciFlow.StandardCap
