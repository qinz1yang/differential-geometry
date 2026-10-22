import DifferentialGeometry.Analysis.ODE.AreaUpperBarrier
import DifferentialGeometry.Compat.Ch567.Geometry.Thurston.NonnegativeClassificationImport
import DifferentialGeometry.Geometry.Curvature.MorreyOpenTarget_GB
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedProfileFullC11F
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.MeridianTop
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.MeridianTopBasic
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.P2AdapterImportedDefs
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.ShortGeodesicPrimitiveBasic
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskComparisons
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Parameters
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckIsometryGlobal
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckProductAction
import DifferentialGeometry.Geometry.Thurston.NonnegativeClassification
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalPrimeProved
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FillingEquivalenceSign
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeCutCapPresentationDefs
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeTerminalBlocksKept
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSplitting

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem AnalyticSurgeryProfile.integral_bound_of_confined_morrey_HC_GB
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ' : ℝ → ℝ}
    (H : AnalyticSurgeryProfile F δ') {t : ℝ} (ht0 : 0 ≤ t)
    (Gfam : ℝ → SmoothRiemannianMetric ThreeModel (postStage F.observation t).Carrier)
    (hGt : Gfam t = postMetric F.observation t)
    (a : ℝ) (ha : 0 < a)
    (ρ : (postStage F.observation t).Carrier → ℝ) (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens (postStage F.observation t).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage F.observation t).Carrier → ℝ := fun x => cutoff_P2A a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (cutoff_smooth_P2A a).contMDiff.comp hρ
    let hU : ∀ x : (postStage F.observation t).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
    let G := canonicalPositiveDomainMetric_P2A (postMetric F.observation t) hδ U hU
    ∀ (γU : freeLoop U) (q : C(closedDisk, U)),
      IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
      IsMorreyDisk G γU q →
      (∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
        G.inner y = ((postMetric F.observation t).restrictOpen U).inner y ∧
          barrier_P2A a (ρ (y : (postStage F.observation t).Carrier)) =
            ρ (y : (postStage F.observation t).Carrier)) →
      (∀ w : closedDisk, ∀ X Y : EuclideanSpace ℝ (Fin 3),
        HasDerivAt
          (fun r : ℝ => (Gfam r).inner ((q w : U) : (postStage F.observation t).Carrier) X Y)
          (-2 * ricciTensor (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (Gfam t)
            ((q w : U) : (postStage F.observation t).Carrier) X Y) t) →
      ∃ (v : C(closedDisk, U)) (Q : ℂ → U) (φ : ℝ → ℝ),
        (v = q ∨ v = q.comp ⟨diskReflection, diskReflection.continuous⟩) ∧
        riemannianDiskArea G v = riemannianDiskArea G q ∧
        SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) v Q ∧ ContDiff ℝ ∞ φ ∧ Monotone φ ∧
        (Subtype.val ∘ Q) ∘ circleMap 0 1 =
          (fun s : ℝ => ((γU (s : loopCircle) : U) : (postStage F.observation t).Carrier)) ∘ φ ∧
        riemannianDiskArea (postMetric F.observation t)
            (fun w => ((v w : U) : (postStage F.observation t).Carrier)) =
          riemannianDiskArea G q ∧
        (∫ z in Metric.closedBall (0 : ℂ) 1,
            diskMapMetricVariationDensity Gfam t (Subtype.val ∘ Q) z) ≤
          3 * riemannianDiskArea G q / (4 * (t + H.scalarShift)) - 2 * Real.pi +
            ∫ θ in -Real.pi..Real.pi,
              diskMapTraceBoundaryDensity (postMetric F.observation t) (Subtype.val ∘ Q)
                (fun s : ℝ => ((γU (s : loopCircle) : U) : (postStage F.observation t).Carrier))
                φ θ := by
  intro U δ hδ hU G γU q hsm hMor hloc hderiv
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hloc' : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
      G.inner y = ((Gfam t).restrictOpen U).inner y := by
    intro z
    rw [hGt]
    exact (hloc z).mono fun y hy => hy.1
  have hR : ∀ w : closedDisk, -3 / (2 * (t + H.scalarShift)) ≤
      metricScalarAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (Gfam t)
        ((q w : U) : (postStage F.observation t).Carrier) := by
    intro w
    rw [hGt]
    exact H.scalar_lower t ht0 _
  obtain ⟨v, Q, φ, hv, harea, hext, hφ, hm, htr, hA, hbound⟩ :=
    IsMorreyDisk.exists_ambient_integral_bound_GB (E := EuclideanSpace ℝ (Fin 3)) hdim U G Gfam
      (c := H.scalarShift) hsm hMor hloc' hderiv hR
  refine ⟨v, Q, φ, hv, harea, hext, hφ, hm, htr, ?_, hbound.trans_eq ?_⟩
  · rw [← hGt]
    exact hA
  · rw [hGt]

end DifferentialGeometry.RicciFlow.LongTime
