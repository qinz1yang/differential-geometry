module

public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.LoopTheoremCore
public import DifferentialGeometry.Topology.FundamentalGroup.MeridianTopBasic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PortAdapterPersistent
public import DifferentialGeometry.Topology.FundamentalGroup.ShortMeridianDeep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ShortMeridianKernel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryExteriorMain

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem hshort {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {K : ℕ} {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices)
    (j : ℕ) (hj : L.first ≤ j) :
    ∀ (E : PersistentCuspExterior L.cores), E = persistentExterior L j hj →
      ∀ (i : Fin L.cores.count) (q : Fin (E.truncation i).count)
        (φ : C(Torus, ↥(E.region E.start))),
        (∀ z, (φ z : (postStage F.observation E.start).Carrier) =
          portLoopMap E i q E.start le_rfl z) →
        ∀ γ : freeLoop Torus, Topology.IsEmbedding γ →
          (∃ e : FundamentalGroup Torus (γ 0) ≃* Multiplicative ℤ × Multiplicative ℤ,
            e (loopDegreeClass γ 1) = (Multiplicative.ofAdd 1, 1)) →
          loopDegreeClass γ 1 ∈ (FundamentalGroup.map φ (γ 0)).ker →
        ∃ (E' : PersistentCuspExterior L.cores) (i' : Fin L.cores.count)
          (q' : Fin (E'.truncation i').count) (loop : freeLoop Torus),
          Topology.IsEmbedding loop ∧
          ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (loopLift loop) ∧
          DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic
            ((E'.truncation i').cusp q').torusMetric (loopLift loop) ∧
          (∃ e : FundamentalGroup Torus (loop 0) ≃* Multiplicative ℤ × Multiplicative ℤ,
            e (loopDegreeClass loop 1) = (Multiplicative.ofAdd 1, 1)) ∧
          (∃ L' : ℝ, 0 < L' ∧ L' < 1 ∧ ∀ s : ℝ,
            let v := mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift loop) s 1;
            ((E'.truncation i').cusp q').torusMetric.inner (loopLift loop s) v v ≤ L' ^ 2) ∧
          (∃ φ' : C(Torus, ↥(E'.region E'.start)),
            (∀ z, (φ' z : (postStage F.observation E'.start).Carrier) =
              portLoopMap E' i' q' E'.start le_rfl z) ∧
            loopDegreeClass loop 1 ∈ (FundamentalGroup.map φ' (loop 0)).ker) := by
  intro E _ i q φ hφ γ _ hprim hk
  obtain ⟨loop, hemb, hsm, hprim', ⟨β, hβ⟩, b₀, hgeo⟩ :=
    exists_meridian_deepCusp_of_class ((E.truncation i).cusp q) γ hprim
  have hb : 2 ≤ max 2 b₀ := le_max_left _ _
  obtain ⟨hgeo', hshort⟩ := hgeo (max 2 b₀) (le_max_right _ _)
  let E' := deepExteriorOf E hb
  have hEt : E.start ≤ E'.start :=
    deepExterior_start E (fun i q => isClosed_range_cuspMap (E.truncation i) q) hb
  have hφeq : φ = portLoopRegionMap E i q E.start le_rfl :=
    ContinuousMap.ext fun z => Subtype.ext (hφ z)
  subst hφeq
  have hk' := hmono E i q (γ 0) le_rfl hEt hk
  have hnull : ((portLoopRegionMap E i q E'.start hEt).comp γ).Nullhomotopic := by
    apply nullhomotopic_of_loopDegreeClass_eq_one
    have h : loopDegreeClass ((portLoopRegionMap E i q E'.start hEt).comp γ) 1 =
        FundamentalGroup.map (portLoopRegionMap E i q E'.start hEt) (γ 0)
          (loopDegreeClass γ 1) := by
      unfold loopDegreeClass
      change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
      congr 1
    rw [h]
    exact hk'
  have hnull' := nullhomotopic_transfer E hb (le_refl E'.start) i q
    (portLoopRegionMap E i q E'.start hEt) (fun z => rfl)
    (portLoopRegionMap E' i q E'.start le_rfl) (fun z => rfl) γ hnull
  have hker := loopDegreeClass_one_mem_ker _ γ hnull'
  have hker' := mem_ker_of_changeBasepoint (portLoopRegionMap E' i q E'.start le_rfl)
    γ loop β hβ hker
  exact ⟨E', i, q, loop, hemb, hsm, hgeo', hprim', hshort,
    portLoopRegionMap E' i q E'.start le_rfl, fun z => rfl, hker'⟩

end DifferentialGeometry.RicciFlow.LongTime
