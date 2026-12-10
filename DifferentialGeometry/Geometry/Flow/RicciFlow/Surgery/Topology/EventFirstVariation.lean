module

public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Defs
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.VariationPairing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurvivorChartMetric
public import DifferentialGeometry.Geometry.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphImmersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Metric.Defs
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u v
variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)
variable {A : Type v} [NormedAddCommGroup A] [NormedSpace ℝ A]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem lVelocity_pair_eq_of_eventually_regularCrossing
    (φ : ℝ → ℝ → E.incoming.terminalRegularOpen) (ψ : ℝ → ℝ → Q.Carrier)
    (t r : ℝ)
    (hφ : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (fun z : ℝ × ℝ => φ z.1 z.2) (t, r))
    (hcross : ∀ᶠ z : ℝ × ℝ in 𝓝 (t, r), E.RegularCrossing (φ z.1 z.2).val (ψ z.1 z.2)) :
    E.outputMetric.inner (ψ t r)
      (lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun y => ψ y r) t)
      (lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (ψ t) r) =
    E.terminal.metric.inner (φ t r)
      (lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (fun y => φ y r) t)
      (lVelocity (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (φ t) r) := by
  obtain ⟨F, _, hx, _, _, hFcross, hmetric⟩ :=
    (hcross.self_of_nhds).exists_survivor_partialDiffeomorph E
  have hstay : ∀ᶠ y : ℝ × ℝ in 𝓝 (t, r), φ y.1 y.2 ∈ F.source :=
    hφ.continuousAt.preimage_mem_nhds (F.open_source.mem_nhds hx)
  have heq : (fun z : ℝ × ℝ => ψ z.1 z.2) =ᶠ[𝓝 (t, r)]
      (F : E.incoming.terminalRegularOpen → Q.Carrier) ∘ (fun z => φ z.1 z.2) := by
    filter_upwards [hcross, hstay] with y hy hys
    exact E.regularCrossing_right_unique hy (hFcross _ hys)
  have hψ : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (fun z : ℝ × ℝ => ψ z.1 z.2) (t, r) :=
    ((F.mdifferentiableAt (by simp) hx).comp (t, r) hφ).congr_of_eventuallyEq heq
  have hh := DifferentialGeometry.mfderiv_inner_eq_of_eventually_isometry
    E.terminal.metric E.outputMetric F hmetric hφ hx heq (1, 0) (0, 1)
  have hψ₁ := mfderiv_prod_eq_add_apply (v := (1, 0)) hψ
  have hψ₂ := mfderiv_prod_eq_add_apply (v := (0, 1)) hψ
  have hφ₁ := mfderiv_prod_eq_add_apply (v := (1, 0)) hφ
  have hφ₂ := mfderiv_prod_eq_add_apply (v := (0, 1)) hφ
  rw [hψ₁, hψ₂, hφ₁, hφ₂] at hh
  change E.outputMetric.inner (ψ t r)
      ((mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun z => ψ z r) t) 1 +
        (mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (ψ t) r) 0)
      ((mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun z => ψ z r) t) 0 +
        (mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (ψ t) r) 1) =
    E.terminal.metric.inner (φ t r)
      ((mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun z => φ z r) t) 1 +
        (mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (φ t) r) 0)
      ((mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun z => φ z r) t) 0 +
        (mfderiv 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (φ t) r) 1) at hh
  simp only [map_zero, add_zero, zero_add] at hh
  convert hh using 1 <;> rfl

theorem paramGramMatrix_eq_of_regularCrossing
    {φ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → E.incoming.terminalRegularOpen} {ψ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → Q.Carrier}
    {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hφ : MDifferentiableAt 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ x)
    (hcross : ∀ᶠ y in 𝓝 x, E.RegularCrossing (φ y).val (ψ y)) :
    paramGramMatrix E.outputMetric ψ x = paramGramMatrix E.terminal.metric φ x := by
  obtain ⟨F, _, hx, _, _, hFcross, hmetric⟩ :=
    (hcross.self_of_nhds).exists_survivor_partialDiffeomorph E
  have hstay : ∀ᶠ y in 𝓝 x, φ y ∈ F.source :=
    hφ.continuousAt.preimage_mem_nhds (F.open_source.mem_nhds hx)
  have heq : ψ =ᶠ[𝓝 x]
      (F : E.incoming.terminalRegularOpen → Q.Carrier) ∘ φ := by
    filter_upwards [hcross, hstay] with y hy hys
    exact E.regularCrossing_right_unique hy (hFcross _ hys)
  ext i j
  exact DifferentialGeometry.mfderiv_inner_eq_of_eventually_isometry
    E.terminal.metric E.outputMetric F hmetric hφ hx heq _ _

theorem paramDensity_eq_of_regularCrossing
    {φ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → E.incoming.terminalRegularOpen} {ψ : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → Q.Carrier}
    {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace} (hφ : MDifferentiableAt 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ x)
    (hcross : ∀ᶠ y in 𝓝 x, E.RegularCrossing (φ y).val (ψ y)) :
    paramDensity E.outputMetric ψ x = paramDensity E.terminal.metric φ x := by
  rw [paramDensity_apply, paramDensity_apply, E.paramGramMatrix_eq_of_regularCrossing hφ hcross]

theorem covDerivAlong_parameter_derivative_inner_of_regularCrossing
    (W : TopologicalSpace.Opens E.incoming.terminalRegularOpen)
    (F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      E.incoming.terminalRegularOpen Q.Carrier ∞)
    (hsource : F.source = W)
    (hcross : ∀ x : W, E.RegularCrossing x.val.val (F x.val))
    {η : A × ℝ → W} {z : A} {t : ℝ}
    (hη : ContMDiffAt (𝓘(ℝ, A).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ η (z, t))
    (v w : A) :
    E.outputMetric.inner (F (η (z, t)).val)
      (covDerivAlong E.outputMetric (fun r => F (η (z, r)).val)
        (fun r => mfderiv 𝓘(ℝ, A) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun q => F (η (q, r)).val) z v) t)
      (mfderiv 𝓘(ℝ, A) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun q => F (η (q, t)).val) z w) =
      E.terminal.metric.inner (η (z, t)).val
        (covDerivAlong E.terminal.metric (fun r => (η (z, r)).val)
          (fun r => mfderiv 𝓘(ℝ, A) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun q => (η (q, r)).val) z v) t)
        (mfderiv 𝓘(ℝ, A) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun q => (η (q, t)).val) z w) := by
  let f : W → Q.Carrier := fun x => F x.val
  have hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f := by
    intro x
    have hFx : IsLocalDiffeomorphAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ F x.val :=
      ⟨F, (hsource ▸ x.property), fun _ _ => rfl⟩
    exact (isLocalDiffeomorph_subtype_val W x).comp DifferentialGeometry.Topology.Manifold.Background.ThreeModel _ hFx
  have hinc : IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (Subtype.val : W → E.incoming.terminalRegularOpen) :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
      (isLocalDiffeomorph_subtype_val W) Subtype.val_injective
  have hmetric (x : W) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
      (E.terminal.metric.restrictOpen W).inner x v w =
        E.outputMetric.inner (f x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x w) := by
    have h := E.regularCrossing_chart_metric_inner
      (Subtype.val : W → E.incoming.terminalRegularOpen) f hinc rfl hcross x v w
    rw [mfderiv_subtype_val] at h
    exact h.symm
  have hnew := DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.inner_covDerivAlong_parameter_derivative_map_of_local_isometry_on
    (E.terminal.metric.restrictOpen W) E.outputMetric isOpen_univ
    (fun x => hf x.val) (fun x _ v w => hmetric x v w) hη (mem_univ _) v w
  have hold := DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.inner_covDerivAlong_parameter_derivative_map_of_local_isometry_on
    (E.terminal.metric.restrictOpen W) E.terminal.metric isOpen_univ
    (fun x => isLocalDiffeomorph_subtype_val W x.val)
    (fun x _ v w => by rw [mfderiv_subtype_val]; rfl) hη (mem_univ _) v w
  exact hnew.trans hold.symm

end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent

end
