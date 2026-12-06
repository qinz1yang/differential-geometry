module

public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.LoopTheoremCore
public import DifferentialGeometry.Topology.FundamentalGroup.MeridianTopBasic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PortAdapterPersistent
public import DifferentialGeometry.Topology.FundamentalGroup.ShortMeridianDeep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ShortMeridianRetractP
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryExteriorMain

public section

section

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.RicciFlow.LongTime

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem slide_mem (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) {t : ℝ}
    (ht : (deepExteriorOf E hb).start ≤ t) (i : Fin cores.count)
    (q : Fin (E.truncation i).count) (x : Torus) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (E.truncation i).cuspMap q (x, halfSpaceOneLift (τ * b)) ∈
      (cores.domain i t : Set (cores.model i).Carrier) ∧
    cores.map i t (hc_of_deep E hb ht) ((E.truncation i).cuspMap q (x, halfSpaceOneLift (τ * b)))
      ∈ E.region t := by
  have hb0 : (0 : ℝ) ≤ b := by linarith
  have hcol : (E.truncation i).cuspMap q (x, halfSpaceOneLift (τ * b)) ∈
      ⋃ q', cuspCollar (E.truncation i) q' b := by
    refine mem_iUnion.mpr ⟨q, (x, halfSpaceOneLift (τ * b)), ⟨trivial, ?_⟩, rfl⟩
    change (halfSpaceOneLift (τ * b)).val 0 ≤ b
    rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg (by positivity)]
    nlinarith
  have hD := collar_subset_domain E hb ht i hcol
  refine ⟨hD, ?_⟩
  refine (mem_region_image_iff E (start_le_of_deep E hb ht) i hD).mpr ?_
  exact (not_mem_interior_core_iff_mem_cuspExterior (E.truncation i) _).mpr (mem_iUnion.mpr ⟨q, _, rfl⟩)

theorem nullhomotopic_transfer (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b)
    {t : ℝ} (ht : (deepExteriorOf E hb).start ≤ t) (i : Fin cores.count)
    (q : Fin (E.truncation i).count)
    (φ : C(Torus, ↥(E.region t)))
    (hφ : ∀ z, (φ z : (postStage F.observation t).Carrier) =
      cores.map i t (hc_of_deep E hb ht) ((E.truncation i).cuspMap q (z, halfZero)))
    (φ' : C(Torus, ↥((deepExteriorOf E hb).region t)))
    (hφ' : ∀ z, (φ' z : (postStage F.observation t).Carrier) =
      cores.map i t (hc_of_deep E hb ht)
        (((deepExteriorOf E hb).truncation i).cuspMap q (z, halfZero)))
    (u : freeLoop Torus) (hu : (φ.comp u).Nullhomotopic) : (φ'.comp u).Nullhomotopic := by
  have hc := hc_of_deep E hb ht
  have hmc : ContinuousOn (cores.map i t hc) (cores.domain i t : Set (cores.model i).Carrier) :=
    continuousOn_map i t hc
  let S : unitInterval × Torus → (cores.model i).Carrier := fun y =>
    (E.truncation i).cuspMap q (y.2, halfSpaceOneLift ((y.1 : ℝ) * b))
  have hSc : Continuous S := by
    refine ((E.truncation i).cuspEmbedding q).contMDiff.continuous.comp
      (continuous_snd.prodMk (Manifold.continuous_lift.comp ?_))
    exact (continuous_subtype_val.comp continuous_fst).mul continuous_const
  have hSm : ∀ y, S y ∈ (cores.domain i t : Set (cores.model i).Carrier) ∧
      cores.map i t hc (S y) ∈ E.region t := fun y =>
    slide_mem E hb ht i q y.2 y.1.2.1 y.1.2.2
  have hHc : Continuous (fun y : unitInterval × Torus => cores.map i t hc (S y)) :=
    hmc.comp_continuous hSc (fun y => (hSm y).1)
  let H : ContinuousMap.Homotopy φ ((inclMap E hb ht).comp φ') :=
    { toContinuousMap := ⟨fun y => ⟨cores.map i t hc (S y), (hSm y).2⟩, hHc.subtype_mk _⟩
      map_zero_left := fun z => by
        refine Subtype.ext ?_
        rw [hφ z]
        change cores.map i t hc (S (0, z)) = _
        have : S (0, z) = (E.truncation i).cuspMap q (z, halfZero) := by
          change (E.truncation i).cuspMap q (z, halfSpaceOneLift (((0 : unitInterval) : ℝ) * b)) = _
          rw [show (((0 : unitInterval) : ℝ) * b) = 0 by simp]
          congr 2
          apply Subtype.ext; ext j; rw [Subsingleton.elim j 0]
          change max (0 : ℝ) 0 = 0
          exact max_self 0
        rw [this]
      map_one_left := fun z => by
        refine Subtype.ext ?_
        change cores.map i t hc (S (1, z)) = ((φ' z : (postStage F.observation t).Carrier))
        rw [hφ' z]
        have : S (1, z) = ((deepExteriorOf E hb).truncation i).cuspMap q (z, halfZero) := by
          change (E.truncation i).cuspMap q (z, halfSpaceOneLift (((1 : unitInterval) : ℝ) * b)) =
            (E.truncation i).cuspMap q (shift b (z, halfZero))
          congr 1
          refine Prod.ext rfl ?_
          change _ = halfSpaceOneLift (halfZero.val 0 + b)
          have : (halfZero : EuclideanHalfSpace 1).val 0 = 0 := rfl
          rw [this]; simp
        rw [this] }
  have hhom : (φ.comp u).Homotopic (((inclMap E hb ht).comp φ').comp u) :=
    ContinuousMap.Homotopic.comp ⟨H⟩ (ContinuousMap.Homotopic.refl u)
  have hn1 : (((inclMap E hb ht).comp φ').comp u).Nullhomotopic := by
    obtain ⟨y, hy⟩ := hu
    exact ⟨y, hhom.symm.trans hy⟩
  have := hn1.comp_right (retrMap E hb ht)
  have hid : (retrMap E hb ht).comp (((inclMap E hb ht).comp φ').comp u) = φ'.comp u := by
    rw [ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc (retrMap E hb ht),
      retrMap_comp_inclMap, ContinuousMap.id_comp]
  rwa [hid] at this

end DifferentialGeometry.RicciFlow.LongTime

end

end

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
      apply CategoryTheory.End.ext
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
