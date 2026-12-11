module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWindowRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Neck.GeometricCutoffRemainingFields
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
  {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A}
  {D ε ε' : ℝ} {m m' : ℕ}

def weakenOrderAccuracy (w : CanonicalStaticInsertionWitness d A hA D m ε)
    (hm : m' ≤ m) (hε : ε ≤ ε') :
    CanonicalStaticInsertionWitness d A hA D m' ε' where
  data := w.data
  properties := { w.properties with
    window_close :=
      ((metricDerivENormSupOn_mono (Subset.rfl) hm _ _ _).trans_lt
        w.properties.window_close).trans_le (ENNReal.ofReal_le_ofReal hε) }

@[simp] theorem weakenOrderAccuracy_data
    (w : CanonicalStaticInsertionWitness d A hA D m ε)
    (hm : m' ≤ m) (hε : ε ≤ ε') :
    (w.weakenOrderAccuracy hm hε).data = w.data := rfl

@[simp] theorem weakenOrderAccuracy_windowMetric
    (w : CanonicalStaticInsertionWitness d A hA D m ε)
    (hm : m' ≤ m) (hε : ε ≤ ε') :
    (w.weakenOrderAccuracy hm hε).windowMetric = w.windowMetric := rfl

end DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {fixed : StaticCap.StaticCapScaffold} {D D' ε ε' : ℝ} {m m' : ℕ}
  {b : E.RetainedBoundaryIndex}

theorem restricted_window_closeness
    (S : E.PresentedStaticCap fixed D m ε b) (hS : S.hasCanonicalWindow)
    (hD' : 0 < D') (hD'D : D' ≤ D) (hm : m' ≤ m) (hε : ε ≤ ε') :
    metricDerivNormSupOn {x : StaticCap.standardCapWindow D' | ‖x.val‖ < D'} m'
      (S.witness.windowMetric.restrictOpenOfSubset
        (fun _ hx => hx.trans_le (add_le_add hD'D (le_refl 1)) :
          StaticCap.standardCapWindow D' ≤ StaticCap.standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.standardCapMetric.restrictOpen (StaticCap.standardCapWindow D'))
      (DifferentialGeometry.Geometry.Neck.standardCapMetric.restrictOpen (StaticCap.standardCapWindow D')) < ε' := by
  obtain ⟨x₀, δ, k, d, w, _, hmetric, _⟩ := hS
  have heq : w.windowMetric = S.witness.windowMetric :=
    SmoothRiemannianMetric.ext_inner fun x v z =>
      (hmetric x v z).trans (S.window_inner x v z).symm
  have hclose := ((w.weakenOrderAccuracy hm hε).restrictWindow hD' hD'D).window_closeness
  rw [Surgery.StandardCap.CanonicalStaticInsertionWitness.restrictWindow_windowMetric,
    Surgery.StandardCap.CanonicalStaticInsertionWitness.weakenOrderAccuracy_windowMetric, heq] at hclose
  exact hclose

def restrictCanonicalWindow
    (S : E.PresentedStaticCap fixed D m ε b) (hS : S.hasCanonicalWindow)
    (hD' : 0 < D') (hD'D : D' ≤ D) (hm : m' ≤ m) (hε : ε ≤ ε') :
    E.PresentedStaticCap fixed D' m' ε' b := by
  let hsub : StaticCap.standardCapWindow D' ≤ StaticCap.standardCapWindow D :=
    fun _ hx => hx.trans_le (add_le_add hD'D (le_refl 1))
  let incl : C(StaticCap.standardCapWindow D', StaticCap.standardCapWindow D) :=
    ⟨TopologicalSpace.Opens.inclusion hsub,
      (contMDiff_inclusion (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (n := ∞) hsub).continuous⟩
  letI := S.witness.ballCharts
  letI := S.witness.ballSmooth
  letI := S.witness.retainedCharts
  letI := S.witness.retainedSmooth
  letI := S.witness.modelCoreCharts
  letI := S.witness.modelCoreSmooth
  letI := S.witness.quotientCharts
  letI := S.witness.quotientSmooth
  let witness : StaticCap.StaticCapWitness S.neck fixed D' m' ε' := {
    S.witness with
    radius_pos := hD'
    accuracy_pos := S.witness.accuracy_pos.trans_le hε
    window := S.witness.window.comp incl
    window_smooth := S.witness.window_smooth.comp
      (isSmoothEmbedding_opens_inclusion hsub) (by simp)
    window_tip := fun hx => S.witness.window_tip (hsub hx)
    windowMetric := S.witness.windowMetric.restrictOpenOfSubset hsub
    window_inner := by
      intro x V W
      change (S.witness.windowMetric.restrictOpenOfSubset hsub).inner x V W =
        S.neck.scale * S.witness.metric.inner
          (S.witness.window (TopologicalSpace.Opens.inclusion hsub x))
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            ((S.witness.window : StaticCap.standardCapWindow D → S.witness.Output) ∘
              TopologicalSpace.Opens.inclusion hsub) x V)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            ((S.witness.window : StaticCap.standardCapWindow D → S.witness.Output) ∘
              TopologicalSpace.Opens.inclusion hsub) x W)
      rw [SmoothRiemannianMetric.restrictSubset_inner]
      refine (S.witness.window_inner (TopologicalSpace.Opens.inclusion hsub x) V W).trans ?_
      have hmd : MDifferentiableAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (S.witness.window : StaticCap.standardCapWindow D → S.witness.Output)
          (TopologicalSpace.Opens.inclusion hsub x) :=
        S.witness.window_smooth.contMDiff.mdifferentiableAt (by simp)
      have hmd' : MDifferentiableAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (TopologicalSpace.Opens.inclusion hsub) x :=
        (contMDiff_inclusion (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (n := ∞) hsub).contMDiffAt.mdifferentiableAt
          (by decide : (∞ : WithTop ℕ∞) ≠ 0)
      rw [mfderiv_comp_apply x (f := TopologicalSpace.Opens.inclusion hsub)
          (g := (S.witness.window : StaticCap.standardCapWindow D → S.witness.Output)) hmd hmd' V,
        mfderiv_comp_apply x (f := TopologicalSpace.Opens.inclusion hsub)
          (g := (S.witness.window : StaticCap.standardCapWindow D → S.witness.Output)) hmd hmd' W,
        mfderiv_opens_incl (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) hsub x]
      rfl
    window_closeness := S.restricted_window_closeness hS hD' hD'D hm hε
    window_deep := fun x hx hx' hc => S.witness.window_deep x hx (hsub hx') hc }
  exact { S with witness := witness }

variable (S : E.PresentedStaticCap fixed D m ε b) (hS : S.hasCanonicalWindow)
  (hD' : 0 < D') (hD'D : D' ≤ D) (hm : m' ≤ m) (hε : ε ≤ ε')

@[simp] theorem restrictCanonicalWindow_delta :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).delta = S.delta := rfl

@[simp] theorem restrictCanonicalWindow_order :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).order = S.order := rfl

@[simp] theorem restrictCanonicalWindow_neck :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).neck = S.neck := rfl

@[simp] theorem restrictCanonicalWindow_Output :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).witness.Output = S.witness.Output := rfl

@[simp] theorem restrictCanonicalWindow_metric :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).witness.metric = S.witness.metric := rfl

@[simp] theorem restrictCanonicalWindow_inclusion :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).inclusion = S.inclusion := rfl

@[simp] theorem restrictCanonicalWindow_cap :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).witness.cap = S.witness.cap := rfl

@[simp] theorem restrictCanonicalWindow_retained :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).witness.retained = S.witness.retained := rfl

@[simp] theorem restrictCanonicalWindow_collapse :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).witness.collapse = S.witness.collapse := rfl

@[simp] theorem restrictCanonicalWindow_tip :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).witness.tip = S.witness.tip := rfl

@[simp] theorem restrictCanonicalWindow_capChart :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).witness.capChart = S.witness.capChart := rfl

@[simp] theorem restrictCanonicalWindow_retainedPoint :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).retainedPoint = S.retainedPoint := rfl

@[simp] theorem restrictCanonicalWindow_window (x : StaticCap.standardCapWindow D') :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).window x =
      S.window ⟨x.val, x.property.trans_le (add_le_add hD'D (le_refl 1))⟩ := rfl

@[simp] theorem restrictCanonicalWindow_windowMetric :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).witness.windowMetric =
      S.witness.windowMetric.restrictOpenOfSubset
        (fun _ hx => hx.trans_le (add_le_add hD'D (le_refl 1)) :
          StaticCap.standardCapWindow D' ≤ StaticCap.standardCapWindow D) := rfl

theorem hasCanonicalWindow_restrictCanonicalWindow
    (hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < D' + 1) :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).hasCanonicalWindow := by
  have hSdata := hS
  obtain ⟨x₀, δ, k, d, w, hscale, hmetric, hcover⟩ := hSdata
  let w' := (w.weakenOrderAccuracy hm hε).restrictWindow hD' hD'D
  have heq : w.windowMetric = S.witness.windowMetric :=
    SmoothRiemannianMetric.ext_inner fun x v z =>
      (hmetric x v z).trans (S.window_inner x v z).symm
  have heq' : w'.windowMetric =
      (S.restrictCanonicalWindow hS hD' hD'D hm hε).witness.windowMetric := by
    rw [restrictCanonicalWindow_windowMetric]
    dsimp only [w']
    rw [Surgery.StandardCap.CanonicalStaticInsertionWitness.restrictWindow_windowMetric,
      Surgery.StandardCap.CanonicalStaticInsertionWitness.weakenOrderAccuracy_windowMetric, heq]
  refine ⟨x₀, δ, k, d, w', hscale, ?_, ?_⟩
  · intro x v z
    rw [heq']
    exact (S.restrictCanonicalWindow hS hD' hD'D hm hε).window_inner x v z
  · intro z
    obtain ⟨x, hx, hpoint⟩ := hcover z
    let y : StaticCap.standardCapWindow D' := ⟨x.val, hx.trans_lt hcap⟩
    refine ⟨y, hx, ?_⟩
    change S.window
      ⟨x.val, (hx.trans_lt hcap).trans_le (add_le_add hD'D (le_refl 1))⟩ =
        S.inclusion (S.witness.cap z)
    exact hpoint


end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap
