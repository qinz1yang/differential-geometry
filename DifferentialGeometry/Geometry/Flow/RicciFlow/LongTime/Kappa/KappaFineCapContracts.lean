module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness

@[expose] public section

noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal EuclideanSpace

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

local instance quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (Surgery.StandardCap.InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace DifferentialGeometry.Geometry.Neck.transitionEnd_pos hB

local instance quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Surgery.StandardCap.InsertionQuotient hB) :=
  radialCapAttachment_isManifold DifferentialGeometry.Geometry.Neck.transitionEnd_pos hB

section Contracts

variable {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}

def FineCapRealization (S : E.PresentedStaticCap fixed D m ε b) (D' : ℝ) (m' : ℕ)
    (ε' : ℝ) : Prop :=
  ∃ (x₀ : E.incoming.terminalRegularOpen) (δ : ℝ) (k : ℕ)
    (d : normalizedDatum E.terminal.metric x₀ δ k)
    (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d fixed.collarLength fixed.collar_pos D' m' ε')
    (J : StaticCap.standardCapWindow D' → Q.Carrier),
    IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J ∧
    metricScalarAt E.terminal.metric x₀ = S.neck.scale ∧
    (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
      S.neck.scale * E.outputMetric.inner (J x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x z)) ∧
    ∀ z : Manifold.ThreeBall, ∃ x : StaticCap.standardCapWindow D', ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      J x = S.inclusion (S.witness.cap z)

def CanonicalInsertion (S : E.PresentedStaticCap fixed D m ε b) : Prop :=
  ∃ (x₀ : E.incoming.terminalRegularOpen) (δ : ℝ) (k : ℕ)
    (d : normalizedDatum E.terminal.metric x₀ δ k) (hAB : 2 * fixed.collarLength < δ⁻¹)
    (J : Surgery.StandardCap.InsertionQuotient (inv_pos.mpr d.precision_pos) → Q.Carrier),
    IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J ∧
    metricScalarAt E.terminal.metric x₀ = S.neck.scale ∧
    δ ≤ S.delta ∧ 2 * ⌊δ⁻¹⌋₊ + 4 ≤ k ∧
    (∀ y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y),
      (d.oriented.positiveSideInsertionMetric fixed.collar_pos hAB).inner y v z =
        E.outputMetric.inner (J y) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J y v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J y z)) ∧
    ∀ z : Manifold.ThreeBall, ∃ y : {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace // ‖x‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd},
      J (adjunctionCell (radialCapBoundary DifferentialGeometry.Geometry.Neck.transitionEnd_pos)
        (retainedBoundary (inv_pos.mpr d.precision_pos)) y) = S.inclusion (S.witness.cap z)

theorem fineCapRealization_of_hasCanonicalWindow (S : E.PresentedStaticCap fixed D m ε b)
    (hS : S.hasCanonicalWindow) : FineCapRealization S D m ε := by
  obtain ⟨x₀, δ, k, d, w, hscale, hmetric, hcap⟩ := hS
  exact ⟨x₀, δ, k, d, w, S.window, S.window_smooth, hscale, hmetric, hcap⟩

end Contracts

theorem exists_fineCapRealization_of_canonicalInsertion (fixed : StaticCap.StaticCapScaffold) (D' : ℝ)
    (hD' : DifferentialGeometry.Geometry.Neck.transitionEnd ≤ D') (m' : ℕ) (ε' : ℝ) (hε' : 0 < ε') :
    ∃ δs : ℝ, 0 < δs ∧
      ∀ {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s} {D ε : ℝ}
        {m : ℕ} {b : E.RetainedBoundaryIndex} (S : E.PresentedStaticCap fixed D m ε b),
        CanonicalInsertion S → S.delta ≤ δs → FineCapRealization S D' m' ε' := by
  have hD'pos : 0 < D' := DifferentialGeometry.Geometry.Neck.transitionEnd_pos.trans_le hD'
  obtain ⟨δw, hδw, -, hwin⟩ := Surgery.StandardCap.exists_normalizedDatum_modelWindow_error_lt
    fixed.collarLength fixed.collar_pos D' hD'pos m' ε' hε'
  have hM : 0 < 2 * fixed.collarLength + 5 * DifferentialGeometry.Geometry.Neck.transitionEnd / 2 + 3 := by
    linarith [DifferentialGeometry.Geometry.Neck.transitionEnd_pos, fixed.collar_pos]
  have hm1 : (0 : ℝ) < (m' : ℝ) + 1 := by positivity
  refine ⟨min δw (min (2 * fixed.collarLength + 5 * DifferentialGeometry.Geometry.Neck.transitionEnd / 2 + 3)⁻¹
    ((m' : ℝ) + 1)⁻¹), lt_min hδw (lt_min (inv_pos.mpr hM) (inv_pos.mpr hm1)), ?_⟩
  intro P Q a s E D ε m b S hact hS
  obtain ⟨x₀, δ, k, d, hAB, J, hJ, hscale, hδS, hk, hmetric, hcap⟩ := hact
  have hδ0 : 0 < δ := d.precision_pos
  have hδ := hδS.trans hS
  have hδw' : δ ≤ δw := hδ.trans (min_le_left _ _)
  have hδt : δ ≤ (2 * fixed.collarLength + 5 * DifferentialGeometry.Geometry.Neck.transitionEnd / 2 + 3)⁻¹ :=
    hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδm : δ ≤ ((m' : ℝ) + 1)⁻¹ := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmk : m' ≤ k := by
    have hm : ((m' : ℝ) + 1) ≤ δ⁻¹ := by
      have h := (inv_le_inv₀ (inv_pos.mpr (by positivity)) hδ0).mpr hδm
      rwa [inv_inv] at h
    have hfl : m' ≤ ⌊δ⁻¹⌋₊ := Nat.le_floor (by linarith)
    omega
  obtain ⟨hAB', hfit, hclose⟩ := hwin δ hδ0 hδw'
  have htip := DifferentialGeometry.Geometry.Neck.StandardCap.collapseTip_mem_buffer fixed.collar_pos hδ0 hδt
  have hc := hclose k hmk E.terminal.metric x₀ d.oriented
  let w := Surgery.StandardCap.canonicalStaticInsertionWitness d fixed.collarLength fixed.collar_pos D'
    hD'pos m' ε' hAB' hfit htip hc
  refine ⟨x₀, δ, k, d, w, J ∘ w.window, hJ.comp w.window_smooth (by simp), hscale, ?_, ?_⟩
  · intro x v z
    have hmd : MDifferentiableAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J (w.window x) :=
      hJ.contMDiff.mdifferentiableAt (by simp)
    have hmd' : MDifferentiableAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel w.window x :=
      w.window_smooth.contMDiff.mdifferentiableAt (by simp)
    rw [mfderiv_comp_apply x (f := w.window) (g := J) hmd hmd' v,
      mfderiv_comp_apply x (f := w.window) (g := J) hmd hmd' z, ← hscale]
    refine (w.window_inner x v z).trans ?_
    congr 1
    exact hmetric (w.window x) _ _
  · intro z
    obtain ⟨y, hy⟩ := hcap z
    have hyD : ‖y.val‖ < D' + 1 := lt_of_le_of_lt y.2 (by linarith)
    refine ⟨⟨y.val, hyD⟩, y.2, ?_⟩
    change J (Surgery.StandardCap.modelWindowMap (inv_pos.mpr d.precision_pos) hfit ⟨y.val, hyD⟩) = _
    rw [Surgery.StandardCap.modelWindowMap_agrees_cap (inv_pos.mpr d.precision_pos) hfit y hyD]
    exact hy

theorem staticCap_delta_le {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {params : CutoffParameters} (R : GeometricCutoffRecord H i params)
    (b : (H.event i).RetainedBoundaryIndex) :
    (R.static b).delta ≤ params.recenterConstant * params.delta (H.time i.succ) := by
  rw [R.recenter_delta b]
  exact mul_le_mul_of_nonneg_left (R.delta_le b.1.1) (by linarith [params.recenterConstant_ge_four])

theorem fineCapRealization_of_record (fixed : StaticCap.StaticCapScaffold) (D' : ℝ)
    (hD' : DifferentialGeometry.Geometry.Neck.transitionEnd ≤ D') (m' : ℕ) (ε' : ℝ) (hε' : 0 < ε') :
    ∃ δs : ℝ, 0 < δs ∧
      ∀ {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {params : CutoffParameters},
        params.fixed = fixed → ∀ (R : GeometricCutoffRecord H i params),
        params.recenterConstant * params.delta (H.time i.succ) ≤ δs →
        ∀ b, CanonicalInsertion (R.static b) →
          FineCapRealization (R.static b) D' m' ε' := by
  obtain ⟨δs, hδs, h⟩ := exists_fineCapRealization_of_canonicalInsertion.{u} fixed D' hD' m' ε' hε'
  refine ⟨δs, hδs, ?_⟩
  intro H i params hfixed R hR b hact
  subst hfixed
  exact h (R.static b) hact ((staticCap_delta_le R b).trans hR)

end DifferentialGeometry.RicciFlow.LongTime
