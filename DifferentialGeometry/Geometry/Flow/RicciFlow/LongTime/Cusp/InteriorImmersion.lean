module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ConfinedMorreyDiskExistence
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.ProfileInteriorRank
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.BoundaryRegularity

@[expose] public section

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

theorem smoothCutoff_eq_barrierProfile_cutoff (a r : ℝ) :
    smoothCutoff a r = DifferentialGeometry.Geometry.Metric.BarrierProfile.cutoff a r :=
  rfl

theorem canonicalPositiveDomainMetric_eq
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : ℝ) (ha : 0 < a) (ρ : M → ℝ)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens M := ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    canonicalPositiveDomainMetric g
        ((cutoff_smooth a).contMDiff.comp hρ) U
        (fun x => (smoothCutoff_pos_iff ha (ρ x)).symm) =
      Metric.canonicalPositiveDomainMetric g
        ((DifferentialGeometry.Geometry.Metric.BarrierProfile.cutoff_smooth a).contMDiff.comp hρ)
        U (fun x => (DifferentialGeometry.Geometry.Metric.BarrierProfile.cutoff_pos_iff ha
          (ρ x)).symm) :=
  rfl

theorem hessian_clauses_of_hcvx
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (t : ℝ)
    (a : ℝ) (ha : 0 < a) (ρ : (postStage F.observation t).Carrier → ℝ)
    (hcvx : ∀ x, 0 ≤ ρ x → ρ x < a →
      mfderiv (𝓡 3) 𝓘(ℝ) ρ x ≠ 0 ∧
        ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 →
          0 < hessFun (postMetric F.observation t) ρ x v v) :
    (∀ x : (postStage F.observation t).Carrier, 0 < ρ x → ρ x < a →
      ∀ v : TangentSpace (𝓡 3) x, 0 ≤ hessFun (postMetric F.observation t) ρ x v v) ∧
    (∀ x : (postStage F.observation t).Carrier, ρ x = 0 →
      ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 →
        0 < hessFun (postMetric F.observation t) ρ x v v) := by
  refine ⟨fun x h0 h1 v => ?_, fun x hx v hv => (hcvx x hx.ge (hx ▸ ha)).2 v hv⟩
  by_cases hv : v = 0
  · subst hv
    simp
  · exact ((hcvx x h0.le h1).2 v hv).le

theorem boundary_zero_of_weak_trace {M : Type*} [TopologicalSpace M] (ρ : M → ℝ)
    {γ : freeLoop M} {q : C(closedDisk, M)} (htr : DiskWeakJordanTrace γ q)
    (hbd : ∀ θ : loopCircle, ρ (q (diskBoundary θ)) = 0) (θ : loopCircle) : ρ (γ θ) = 0 := by
  obtain ⟨σ, hσ, hσtr⟩ := htr
  obtain ⟨θ₀, rfl⟩ := hσ.surjective θ
  have h := congrArg (fun γ' : freeLoop M => ρ (γ' θ₀)) hσtr
  exact h ▸ hbd θ₀

theorem interior_immersion_of_strictly_convex_barrier
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (t : ℝ)
    (a : ℝ) (ha : 0 < a)
    (ρ : (postStage F.observation t).Carrier → ℝ) (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ)
    (hcvx : ∀ x, 0 ≤ ρ x → ρ x < a →
      mfderiv (𝓡 3) 𝓘(ℝ) ρ x ≠ 0 ∧
        ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 →
          0 < hessFun (postMetric F.observation t) ρ x v v) :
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
    ∀ (γU : freeLoop U) (q : C(closedDisk, U)),
      IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
      IsMorreyDisk G γU q →
      (∀ θ : loopCircle, ρ ((ι.comp q) (diskBoundary θ)) = 0) →
      (∃ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q) ∧
        ∀ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q →
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z) := by
  intro U δ hδ hU G ι γU q hsm hMor hbd
  have hd3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨hbase, hcontact⟩ := hessian_clauses_of_hcvx t a ha ρ hcvx
  have hγzero : ∀ θ : loopCircle, ρ (γU θ : (postStage F.observation t).Carrier) = 0 :=
    fun θ => boundary_zero_of_weak_trace
      (fun x : U => ρ (x : (postStage F.observation t).Carrier)) hMor.trace hbd θ
  have key := interior_immersion_of_completed_profile hd3 (postMetric F.observation t) a ha ρ hρ
    hbase hcontact
  refine ⟨?_, fun Q hQ z hz => ?_⟩
  · obtain ⟨Q, hQ⟩ := IsMorreyDisk.exists_smooth_extension G hd3 hsm hMor
    exact ⟨Q, hQ⟩
  · exact key γU q hsm hMor hγzero Q hQ z hz

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem PrescribedCuspMeridianTop.exists_eventual_confined_morrey_disk_interior_immersion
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
            (∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
              G.inner y = ((postMetric F.observation t).restrictOpen U).inner y ∧
                barrier a (ρ (y : (postStage F.observation t).Carrier)) =
                  ρ (y : (postStage F.observation t).Carrier)) ∧
            (∃ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q) ∧
              ∀ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q →
                ∀ z ∈ Metric.ball (0 : ℂ) 1,
                  Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z) := by
  obtain ⟨a, ha, T₀, h₀, h1, h2, hHC⟩ := M.exists_eventual_confined_morrey_disk tmin
  refine ⟨a, ha, T₀, h₀, h1, h2, fun T h t ht => ?_⟩
  obtain ⟨ρ, hρ, hreg, hcpt, hcvx, hrest⟩ := hHC T h t ht
  refine ⟨ρ, hρ, hreg, hcpt, hcvx, ?_⟩
  intro U δ hδ hU G ι
  obtain ⟨γU, q, hγι, hsm, hMor, hrange, hint, hneg, hbd, hweak, hloc⟩ := hrest
  exact ⟨γU, q, hγι, hsm, hMor, hrange, hint, hneg, hbd, hweak, hloc,
    interior_immersion_of_strictly_convex_barrier t a ha ρ hρ hcvx γU q hsm hMor hbd⟩

end DifferentialGeometry.RicciFlow.LongTime
