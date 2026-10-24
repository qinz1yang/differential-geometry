import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryExteriorBoundary
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryExteriorLeftMain
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryExteriorMono
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem hmono {L : LateCutFamily F K slices}
    (E : PersistentCuspExterior L.cores) (i : Fin L.cores.count)
    (q : Fin (E.truncation i).count) (x : Torus) {s t : ℝ} (hs : E.start ≤ s) (hst : s ≤ t) :
    (FundamentalGroup.map (portLoopRegionMap E i q s hs) x).ker ≤
      (FundamentalGroup.map (portLoopRegionMap E i q t (hs.trans hst)) x).ker :=
  hmono_of_residual (fun E i q x τ hτ hne => hresLeft E i q x τ hτ hne)
    (fun E i q x hb => hresBoundary E i q x hb) E i q x hs hst

theorem hpersist {L : LateCutFamily F K slices}
    (E' : PersistentCuspExterior L.cores) (i' : Fin L.cores.count)
    (q' : Fin (E'.truncation i').count) (loop : freeLoop Torus) :
    Topology.IsEmbedding loop →
    ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (loopLift loop) →
    DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic
      ((E'.truncation i').cusp q').torusMetric (loopLift loop) →
    (∃ e : FundamentalGroup Torus (loop 0) ≃* Multiplicative ℤ × Multiplicative ℤ,
      e (loopDegreeClass loop 1) = (Multiplicative.ofAdd 1, 1)) →
    (∃ φ' : C(Torus, ↥(E'.region E'.start)),
      (∀ z, (φ' z : (postStage F.observation E'.start).Carrier) =
        portLoopMap E' i' q' E'.start le_rfl z) ∧
      loopDegreeClass loop 1 ∈ (FundamentalGroup.map φ' (loop 0)).ker) →
    ∀ (t : ℝ) (ht : E'.start ≤ t),
      ∃ φt : C(Torus, ↥(E'.region t)),
        (∀ z, (φt z : (postStage F.observation t).Carrier) =
          portLoopMap E' i' q' t ht z) ∧
        loopDegreeClass loop 1 ∈ (FundamentalGroup.map φt (loop 0)).ker := by
  intro _ _ _ _ ⟨φ', hφ', hk⟩ t ht
  have hφeq : φ' = portLoopRegionMap E' i' q' E'.start le_rfl :=
    ContinuousMap.ext fun z => Subtype.ext (hφ' z)
  subst hφeq
  exact ⟨portLoopRegionMap E' i' q' t ht, fun z => rfl,
    hmono E' i' q' (loop 0) le_rfl ht hk⟩

end DifferentialGeometry.RicciFlow.LongTime
