module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.MeridianTop
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SpanningDiskCompetitorExistence
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.MorreyDiskConfinement
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.CuspMeridianLoop

@[expose] public section

section CuspMeridianCompetitors

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem PrescribedCuspMeridianTop.competitors_nonempty
    (M : PrescribedCuspMeridianTop cores) :
    ∀ (t : ℝ) (ht : M.exterior.start ≤ t)
      (U : Opens (postStage F.observation t).Carrier)
      (G : SmoothRiemannianMetric (𝓡 3) U) (γU : freeLoop U),
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(U, (postStage F.observation t).Carrier)).comp γU = M.transported t ht →
      IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
      M.exterior.region t ⊆ U → (spanningDiskCompetitors G γU).Nonempty := by
  intro t ht U G γU hγeq hγ hWU
  obtain ⟨u, hu, hrange⟩ := M.fills t ht
  have hmem (z : closedDisk) : u z ∈ U := hWU (hrange (mem_range_self z))
  let u' : C(closedDisk, U) := ⟨fun z => ⟨u z, hmem z⟩, u.continuous.subtype_mk hmem⟩
  have hu' : diskTrace u' = γU := by
    ext θ
    have h1 := congrArg (fun η : freeLoop (postStage F.observation t).Carrier => η θ) hγeq
    have h2 := congrArg (fun η : freeLoop (postStage F.observation t).Carrier => η θ) hu
    exact h2.trans h1.symm
  exact MinimalSurface.Plateau.spanningDiskCompetitors_nonempty_of_filling G hγ.smooth ⟨u', hu'⟩

end DifferentialGeometry.RicciFlow.LongTime

end

end CuspMeridianCompetitors

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem PrescribedCuspMeridianTop.exists_eventual_confined_morrey_disk
    (M : PrescribedCuspMeridianTop cores) (tmin : ℝ) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ T₀ : ℝ, ∃ h₀ : M.exterior.start ≤ T₀,
      tmin ≤ T₀ ∧ 1 ≤ T₀ ∧ ∀ (T : ℝ) (h : T₀ ≤ T) (t : ℝ) (ht : T ≤ t),
        ∃ ρ : (postStage F.observation t).Carrier → ℝ,
        ∃ hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ,
          M.exterior.region t = {x | ρ x ≤ 0} ∧
          IsCompact (closure {x | ρ x < a}) ∧
          (∀ x, 0 ≤ ρ x → ρ x < a →
            mfderiv (𝓡 3) 𝓘(ℝ) ρ x ≠ 0 ∧
            ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 →
              0 < hessFun (postMetric F.observation t) ρ x v v) ∧
          let U : Opens (postStage F.observation t).Carrier :=
            ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
          let δ : (postStage F.observation t).Carrier → ℝ := fun x => smoothCutoff a (ρ x)
          let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
            (cutoff_smooth a).contMDiff.comp hρ
          let hU : ∀ x : (postStage F.observation t).Carrier, x ∈ U ↔ 0 < δ x :=
            fun x => (smoothCutoff_pos_iff ha (ρ x)).symm
          let G := canonicalPositiveDomainMetric (postMetric F.observation t) hδ U hU
          let ι : C(U, (postStage F.observation t).Carrier) :=
            ⟨Subtype.val, continuous_subtype_val⟩
          ∃ (γU : freeLoop U) (q : C(closedDisk, U)),
            ι.comp γU = M.transported t ((h₀.trans h).trans ht) ∧
            IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU ∧
            IsMorreyDisk G γU q ∧
            range (ι.comp q) ⊆ M.exterior.region t ∧
            (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
              (ι.comp q) z ∈ interior (M.exterior.region t)) ∧
            (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ρ ((ι.comp q) z) < 0) ∧
            (∀ θ : loopCircle, ρ ((ι.comp q) (diskBoundary θ)) = 0) ∧
            DiskWeakJordanTrace (M.transported t ((h₀.trans h).trans ht)) (ι.comp q) ∧
            ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
              G.inner y = ((postMetric F.observation t).restrictOpen U).inner y ∧
                barrier a (ρ (y : (postStage F.observation t).Carrier)) =
                  ρ (y : (postStage F.observation t).Carrier) := by
  exact M.exists_eventual_confined_morrey_disk_of_spanningDiskCompetitors tmin
    (fun t ht => M.transported_isSmoothEmbeddedLoop t ht) M.competitors_nonempty

theorem PrescribedCuspMeridianTop.exists_eventual_disk_in_region
    (M : PrescribedCuspMeridianTop cores) (tmin : ℝ) :
    ∃ T₀ : ℝ, ∃ _ : M.exterior.start ≤ T₀, tmin ≤ T₀ ∧ ∀ (t : ℝ) (_ : T₀ ≤ t),
      ∃ u : C(closedDisk, (postStage F.observation t).Carrier),
        range u ⊆ M.exterior.region t := by
  obtain ⟨_, _, T₀, h₀, h1, _, h⟩ := M.exists_eventual_confined_morrey_disk tmin
  refine ⟨T₀, h₀, h1, fun t ht => ?_⟩
  obtain ⟨_, _, _, _, _, γU, q, _, _, _, hrange, _⟩ := h T₀ le_rfl t ht
  exact ⟨_, hrange⟩

end DifferentialGeometry.RicciFlow.LongTime
