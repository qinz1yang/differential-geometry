module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedReferenceBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardSolution
public import DifferentialGeometry.Geometry.Neck.StandardCap.GrowingInitialCylinderCharts
public import DifferentialGeometry.Geometry.Neck.CylinderExhaustion
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Set Filter Function TopologicalSpace Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.StandardInitialCylinderCharts.E3 := EuclideanSpace ℝ (Fin 3)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.StandardInitialCylinderCharts.S2 := Metric.sphere (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.StandardInitialCylinderCharts.E3) 1

theorem standard_uniform_initial_cylinder_charts (A : ℝ) (hA : 0 < A) :
    ∃ D : ℝ, 0 < D ∧ ∀ S : DifferentialGeometry.RicciFlow.StandardSolution, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.StandardInitialCylinderCharts.E3,
      D ≤ (riemannianEDistOf (S.val.metric 0) 0 x).toReal →
      ∃ hfit : transitionEnd + (A + 1) ≤ ‖x‖,
        (StandardCap.initialCylinderChart (StandardCap.pointedInitialRotation x) ‖x‖ (A + 1) hfit
          ⟨(spherePoint, 0), by constructor <;> linarith⟩ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.StandardInitialCylinderCharts.E3) = x ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          ((S.val.metric 0).restrictOpen
            (StandardCap.initialCylinderImage (StandardCap.pointedInitialRotation x) ‖x‖ (A + 1) hfit))
          (StandardCap.initialCylinderChart (StandardCap.pointedInitialRotation x) ‖x‖ (A + 1) hfit) =
          (roundCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.StandardInitialCylinderCharts.E3) (n := 2)).restrictOpen (openCylinder (A + 1)) := by
  refine ⟨transitionEnd + A + 2, by linarith [transitionEnd_pos], ?_⟩
  intro S x hx
  rw [S.val.initial, StandardCap.distance_zero] at hx
  have hfit : transitionEnd + (A + 1) ≤ ‖x‖ := by linarith
  refine ⟨hfit, StandardCap.initialCylinderChart_center x (A + 1) (by linarith) hfit, ?_⟩
  rw [S.val.initial]
  exact StandardCap.initialCylinderChart_pullback _ _ _ _

theorem escaping_initial_centers_exhaust
    (S : ℕ → DifferentialGeometry.RicciFlow.StandardSolution) (x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.StandardInitialCylinderCharts.E3)
    (hescape : Tendsto (fun i => (riemannianEDistOf ((S i).val.metric 0) 0 (x i)).toReal)
      atTop atTop) {K : Set (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.StandardInitialCylinderCharts.S2 × ℝ)} (hK : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧ K ⊆ (openCylinder L : Set (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.StandardInitialCylinderCharts.S2 × ℝ)) ∧
      ∀ᶠ i in atTop, ∃ hfit : transitionEnd + L ≤ ‖x i‖,
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (((S i).val.metric 0).restrictOpen
            (StandardCap.initialCylinderImage (StandardCap.pointedInitialRotation (x i)) ‖x i‖ L hfit))
          (StandardCap.initialCylinderChart (StandardCap.pointedInitialRotation (x i)) ‖x i‖ L hfit) =
          (roundCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.StandardInitialCylinderCharts.E3) (n := 2)).restrictOpen (openCylinder L) := by
  obtain ⟨L, hL, hKL⟩ := compact_subset_openCylinder hK
  refine ⟨L, hL, hKL, ?_⟩
  filter_upwards [hescape.eventually_ge_atTop (transitionEnd + L)] with i hi
  rw [(S i).val.initial, StandardCap.distance_zero] at hi
  refine ⟨hi, ?_⟩
  rw [(S i).val.initial]
  exact StandardCap.initialCylinderChart_pullback _ _ _ _

theorem escaping_initial_centers_growing_subsequence
    (S : ℕ → DifferentialGeometry.RicciFlow.StandardSolution) (x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.StandardInitialCylinderCharts.E3)
    (hescape : Tendsto (fun i => (riemannianEDistOf ((S i).val.metric 0) 0 (x i)).toReal)
      atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ,
      ∃ hfit : transitionEnd + ((k : ℝ) + 1) ≤ ‖x (φ k)‖,
        (StandardCap.initialCylinderChart (StandardCap.pointedInitialRotation (x (φ k))) ‖x (φ k)‖
          ((k : ℝ) + 1) hfit
          ⟨(spherePoint, 0), by
            change -((k : ℝ) + 1) < 0 ∧ (0 : ℝ) < (k : ℝ) + 1
            have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            exact ⟨neg_neg_of_pos hk, hk⟩⟩ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.StandardInitialCylinderCharts.E3) = x (φ k) ∧
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (((S (φ k)).val.metric 0).restrictOpen
            (StandardCap.initialCylinderImage (StandardCap.pointedInitialRotation (x (φ k))) ‖x (φ k)‖
              ((k : ℝ) + 1) hfit))
          (StandardCap.initialCylinderChart (StandardCap.pointedInitialRotation (x (φ k))) ‖x (φ k)‖
            ((k : ℝ) + 1) hfit) =
          (roundCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.StandardInitialCylinderCharts.E3) (n := 2)).restrictOpen
            (openCylinder ((k : ℝ) + 1)) := by
  classical
  have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ i ≥ N,
      transitionEnd + ((k : ℝ) + 1) ≤ ‖x i‖ := by
    intro k
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hescape.eventually_ge_atTop (transitionEnd + ((k : ℝ) + 1)))
    refine ⟨N, fun i hi => ?_⟩
    have h := hN i hi
    rwa [(S i).val.initial, StandardCap.distance_zero] at h
  choose N hN using hN
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun k prev => max (prev + 1) (N (k + 1)))
  have hstep (k : ℕ) : φ k < φ (k + 1) := by
    change φ k < max (φ k + 1) (N (k + 1))
    exact (Nat.lt_succ_self (φ k)).trans_le (le_max_left _ _)
  have hNφ (k : ℕ) : N k ≤ φ k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  refine ⟨φ, strictMono_nat_of_lt_succ hstep, ?_⟩
  intro k
  have hfit := hN k (φ k) (hNφ k)
  refine ⟨hfit, StandardCap.initialCylinderChart_center _ _ (by positivity) hfit, ?_⟩
  rw [(S (φ k)).val.initial]
  exact StandardCap.initialCylinderChart_pullback _ _ _ _

end DifferentialGeometry.RicciFlow

end
end

set_option autoImplicit false
noncomputable section
open Set Filter Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.E3 := EuclideanSpace ℝ (Fin 3)
private theorem copied_chart_subtype_deriv
    (Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.E3 ∞)
    (U : TopologicalSpace.Opens DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q) (q : U) (hq : q.val ∈ Ψ.source) (u : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.E3) :
    mfderiv (𝓡 3) (𝓡 3) (fun y : U => Ψ y.val) q u =
      mfderiv (𝓡 3) (𝓡 3) Ψ q.val u := by
  have hh := mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3)
    (f := (Subtype.val : U → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q)) (g := Ψ) q
    (Ψ.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0) hq)
    ((hasMFDerivAt_subtype_val (I := 𝓡 3) U q).mdifferentiableAt) u
  exact hh.trans (congrArg (mfderiv (𝓡 3) (𝓡 3) Ψ q.val)
    (mfderiv_subtype_val_apply (I := 𝓡 3) U q u))

private local instance : TopologicalSpace cylinderPointedReference.M := cylinderPointedReference.topology
private local instance : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.E3 cylinderPointedReference.M := cylinderPointedReference.charted
private local instance : T2Space cylinderPointedReference.M := cylinderPointedReference.t2
private local instance : IsManifold (𝓡 3) ∞ cylinderPointedReference.M := cylinderPointedReference.smooth
private local instance : SigmaCompactSpace cylinderPointedReference.M := cylinderPointedReference.sigmaCompact

def standardCylinderPointedMaps (τ : ℝ) (hτ : 0 < τ)
    (hlt : ENNReal.ofReal τ < uniformStandardLifetime)
    (S : ℕ → StandardSolution) (x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.E3) (φ : ℕ → ℕ)
    (hfit : ∀ k : ℕ, transitionEnd + ((k : ℝ) + 1) ≤ ‖x (φ k)‖) :
    PointedCGHMaps (standardClosedPointedFlowSequence τ hτ hlt S x)
      cylinderPointedReference φ where
  partialDiffeomorph k := cylinderReferenceInitialMap
    (StandardCap.pointedInitialRotation (x (φ k))) ‖x (φ k)‖ ((k : ℝ) + 1) (hfit k)
  source_exhausts := by
    change @DifferentialGeometry.Topology.ExhaustsByOpen DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q cylinderReferenceCopy.topos
      (fun k : ℕ => (cylinderReferenceInitialMap
        (StandardCap.pointedInitialRotation (x (φ k))) ‖x (φ k)‖ ((k : ℝ) + 1) (hfit k)).source)
    simpa only [cylinderReferenceInitialMap_source] using
      cylinderReferenceOpenCylinder_exhausts
  base_mem := by
    intro k
    rw [cylinderReferenceInitialMap_source]
    exact cylinderReferenceOpenCylinder_basepoint_mem (by positivity)
  basepoint_map := by
    intro k
    change cylinderReferenceInitialMap (StandardCap.pointedInitialRotation (x (φ k)))
      ‖x (φ k)‖ ((k : ℝ) + 1) (hfit k) (cylinderReferenceCopy.equiv (spherePoint, 0)) = x (φ k)
    rw [cylinderReferenceInitialMap_apply]
    rw [cylinderReferenceCopy.equiv.symm_apply_apply]
    exact StandardCap.pointedInitialRotation_center (x (φ k))

section Maps

variable (τ : ℝ) (hτ : 0 < τ)
  (hlt : ENNReal.ofReal τ < uniformStandardLifetime)
  (S : ℕ → StandardSolution) (x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.E3) (φ : ℕ → ℕ)
  (hfit : ∀ k : ℕ, transitionEnd + ((k : ℝ) + 1) ≤ ‖x (φ k)‖)

theorem standardCylinderPointedMaps_source (k : ℕ) :
    (standardCylinderPointedMaps τ hτ hlt S x φ hfit).source k =
      (cylinderReferenceOpenCylinder ((k : ℝ) + 1) : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q) :=
  cylinderReferenceInitialMap_source _ _ _ _

theorem standardCylinderPointedMaps_target (k : ℕ) :
    (standardCylinderPointedMaps τ hτ hlt S x φ hfit).target k =
      {y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.E3 | ‖x (φ k)‖ - ((k : ℝ) + 1) < ‖y‖ ∧
        ‖y‖ < ‖x (φ k)‖ + ((k : ℝ) + 1)} :=
  cylinderReferenceInitialMap_target_shell _ _ _ _

private local instance (k : ℕ) :
    TopologicalSpace (SourceDomain (standardCylinderPointedMaps τ hτ hlt S x φ hfit) k) :=
  sourceDomTop (standardCylinderPointedMaps τ hτ hlt S x φ hfit) k
private local instance (k : ℕ) :
    ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.E3 (SourceDomain (standardCylinderPointedMaps τ hτ hlt S x φ hfit) k) :=
  sourceDomCharted (standardCylinderPointedMaps τ hτ hlt S x φ hfit) k
private local instance (k : ℕ) :
    T2Space (SourceDomain (standardCylinderPointedMaps τ hτ hlt S x φ hfit) k) :=
  sourceDomT2 (standardCylinderPointedMaps τ hτ hlt S x φ hfit) k
private local instance (k : ℕ) :
    IsManifold (𝓡 3) ∞ (SourceDomain (standardCylinderPointedMaps τ hτ hlt S x φ hfit) k) :=
  sourceDomSmooth (standardCylinderPointedMaps τ hτ hlt S x φ hfit) k

variable
  (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact (standardCylinderPointedMaps τ hτ hlt S x φ hfit))
  (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact (standardCylinderPointedMaps τ hτ hlt S x φ hfit))

private local instance (k : ℕ) :
    SigmaCompactSpace (SourceDomain (standardCylinderPointedMaps τ hτ hlt S x φ hfit) k) :=
  sourceDomSigmaOf (standardCylinderPointedMaps τ hτ hlt S x φ hfit) k
    (standardClosedPointedMaps_sourceSigma
      (standardCylinderPointedMaps τ hτ hlt S x φ hfit) k)

include hsrc in
theorem standardCylinderPointedMaps_initial (k : ℕ) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric (standardCylinderPointedMaps τ hτ hlt S x φ hfit) k 0 =
      DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction (standardCylinderPointedMaps τ hτ hlt S x φ hfit) cylinderReferenceMetric k := by
  apply SmoothRiemannianMetric.ext_inner
  intro q v w
  let Φ := standardCylinderPointedMaps τ hτ hlt S x φ hfit
  let Ψ := cylinderReferenceInitialMap (StandardCap.pointedInitialRotation (x (φ k)))
    ‖x (φ k)‖ ((k : ℝ) + 1) (hfit k)
  let data := SourceDomainMetricData.ofRestrictPullback
    (Φ := Φ) (k := k) (hsrc k)
    (fun _ => cylinderReferenceMetric.restrictOpen (sourceOpen Φ k))
    (fun _ => cylinderReferenceMetric)
  let : TopologicalSpace (SourceDomain Φ k) := data.topology
  let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.E3 (SourceDomain Φ k) := data.charted
  let : T2Space (SourceDomain Φ k) := data.t2
  let : IsManifold (𝓡 3) ∞ (SourceDomain Φ k) := data.smooth
  let : SigmaCompactSpace (SourceDomain Φ k) := data.sigmaCompact
  change (data.pullbackMetric 0).inner q v w = cylinderReferenceMetric.inner q.val v w
  dsimp only [TangentSpace] at v w ⊢
  erw [data.pullback_inner]
  have hqsrc : q.val ∈ Ψ.source := q.property
  have hd (u : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.E3) :
      mfderiv (𝓡 3) (𝓡 3) (fun y : SourceDomain Φ k => Φ.map k y.val) q u =
        mfderiv (𝓡 3) (𝓡 3) Ψ q.val u :=
    copied_chart_subtype_deriv Ψ (sourceOpen Φ k) q hqsrc u
  simp only [hd]
  change ((S (φ k)).val.metric 0).inner (Ψ q.val)
    (mfderiv (𝓡 3) (𝓡 3) Ψ q.val v) (mfderiv (𝓡 3) (𝓡 3) Ψ q.val w) = _
  rw [(S (φ k)).val.initial]
  have hq : q.val ∈ cylinderReferenceOpenCylinder ((k : ℝ) + 1) := by
    change q.val ∈ (cylinderReferenceInitialMap (StandardCap.pointedInitialRotation (x (φ k)))
      ‖x (φ k)‖ ((k : ℝ) + 1) (hfit k)).source at hqsrc
    rwa [cylinderReferenceInitialMap_source] at hqsrc
  exact cylinderReferenceInitialMap_metric_inner _ _ _ _ q.val hq v w

end Maps

theorem exists_standard_cylinder_pointed_maps (τ : ℝ) (hτ : 0 < τ)
    (hlt : ENNReal.ofReal τ < uniformStandardLifetime)
    (S : ℕ → StandardSolution) (x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderPointedMaps.E3)
    (hescape : Tendsto
      (fun i => (riemannianEDistOf ((S i).val.metric 0) 0 (x i)).toReal) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ Φ : PointedCGHMaps (standardClosedPointedFlowSequence τ hτ hlt S x)
          cylinderPointedReference φ,
        (∀ k : ℕ, ∃ hfit : transitionEnd + ((k : ℝ) + 1) ≤ ‖x (φ k)‖,
          Φ.partialDiffeomorph k = cylinderReferenceInitialMap
            (StandardCap.pointedInitialRotation (x (φ k))) ‖x (φ k)‖ ((k : ℝ) + 1) hfit) ∧
        (∀ k : ℕ, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Φ
          k 0 =
            DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Φ cylinderReferenceMetric k) := by
  classical
  obtain ⟨φ, hφ, hcharts⟩ := escaping_initial_centers_growing_subsequence S x hescape
  have hfit : ∀ k : ℕ, transitionEnd + ((k : ℝ) + 1) ≤ ‖x (φ k)‖ :=
    fun k => (hcharts k).choose
  let Φ := standardCylinderPointedMaps τ hτ hlt S x φ hfit
  refine ⟨φ, hφ, Φ, ?_, ?_⟩
  · intro k
    exact ⟨hfit k, rfl⟩
  · intro k
    exact standardCylinderPointedMaps_initial τ hτ hlt S x φ hfit
      (standardClosedPointedMaps_sourceSigma Φ) k

end DifferentialGeometry.RicciFlow

end
