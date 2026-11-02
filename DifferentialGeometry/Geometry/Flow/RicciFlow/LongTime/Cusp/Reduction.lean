import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ExteriorDiskOpenSubset
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.CanonicalMetricAgreement
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ConfinedMorreyDiskExistence
import DifferentialGeometry.Geometry.MinimalSurface.FixedBoundary.SpanningDiskRegularity
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.MorreyAreaComparison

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

theorem exists_attained_leastExteriorDiskArea_of_profile_disk_regularity
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
    {cores : PersistentHyperbolicCores F (K + 4)} (M : PrescribedCuspMeridian cores)
    (hMY : ∀ (t : ℝ) (ht : M.exterior.start ≤ t) (a : ℝ) (ha : 0 < a)
      (ρ : (postStage F.observation t).Carrier → ℝ) (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ),
      M.exterior.region t = {x | ρ x ≤ 0} →
      IsCompact (closure {x | ρ x < a}) →
      (∀ x, 0 ≤ ρ x → ρ x < a →
        mfderiv (𝓡 3) 𝓘(ℝ) ρ x ≠ 0 ∧
        ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 →
          0 < hessFun (postMetric F.observation t) ρ x v v) →
      let U : Opens (postStage F.observation t).Carrier :=
        ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
      let δ : (postStage F.observation t).Carrier → ℝ := fun x => cutoff_P2A a (ρ x)
      let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
        (cutoff_smooth a).contMDiff.comp hρ
      let hU : ∀ x : (postStage F.observation t).Carrier, x ∈ U ↔ 0 < δ x :=
        fun x => (cutoff_pos_iff_P2A ha (ρ x)).symm
      let G := canonicalPositiveDomainMetric (postMetric F.observation t) hδ U hU
      let ι : C(U, (postStage F.observation t).Carrier) :=
        ⟨Subtype.val, continuous_subtype_val⟩
      ∀ (γU : freeLoop U) (q : C(closedDisk, U)),
        ι.comp γU = M.transported t ht →
        IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
        IsMorreyDisk G γU q →
        range (ι.comp q) ⊆ M.exterior.region t →
        (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
          (ι.comp q) z ∈ interior (M.exterior.region t)) →
        (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ρ ((ι.comp q) z) < 0) →
        (∀ θ : loopCircle, ρ ((ι.comp q) (diskBoundary θ)) = 0) →
        DiskWeakJordanTrace (M.transported t ht) (ι.comp q) →
        (∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
          G.inner y = ((postMetric F.observation t).restrictOpen U).inner y ∧
            barrier a (ρ (y : (postStage F.observation t).Carrier)) =
              ρ (y : (postStage F.observation t).Carrier)) →
        Function.Injective q ∧
          ∃ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q ∧
            ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
              Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z)) :
    ∃ T₀ : ℝ, ∃ h₀ : M.exterior.start ≤ T₀, ∀ T : ℝ, ∀ h : T₀ ≤ T,
      hasExteriorDiskMinimizersAfter F.observation M.exterior.region T
        (M.loopAfter T (h₀.trans h)) ∧
      ∀ t ∈ Ici T, 0 < exteriorDiskArea F.observation M.exterior.region T
        (M.loopAfter T (h₀.trans h)) t := by
  obtain ⟨a, ha, T₀, h₀, -, -, hHC⟩ :=
    (prescribedCuspMeridian_toTop M).exists_eventual_confined_morrey_disk 0
  refine ⟨T₀, h₀, fun T h => ?_⟩
  have key : ∀ (t : ℝ) (ht : T ≤ t), ∃ e : C(closedDisk, (postStage F.observation t).Carrier),
      isExteriorSpanningDisk (M.exterior.region t) (M.loopAfter T (h₀.trans h) t ht) e ∧
      riemannianDiskArea (postMetric F.observation t) e =
        leastExteriorDiskArea (postMetric F.observation t) (M.exterior.region t)
          (M.loopAfter T (h₀.trans h) t ht) ∧
      0 < leastExteriorDiskArea (postMetric F.observation t) (M.exterior.region t)
          (M.loopAfter T (h₀.trans h) t ht) := by
    intro t ht
    obtain ⟨ρ, hρ, hreg, hcpt, hcvx, γU, q, hγ, hsm, hMor, hrange, hint, hneg, hbd, hweak,
      hloc⟩ := hHC T h t ht
    obtain ⟨hinj, Q, hQ, hrank⟩ := hMY t ((h₀.trans h).trans ht) a ha ρ hρ hreg hcpt hcvx γU q
      hγ hsm hMor hrange hint hneg hbd hweak hloc
    obtain ⟨u₀, hu₀⟩ := M.spans t ((h₀.trans h).trans ht)
    have hreg' : M.exterior.region t = {x | ρ x ≤ 0} := hreg
    have hWU : M.exterior.region t ⊆ {x | ρ x < a} := by
      intro x hx
      rw [hreg'] at hx
      change ρ x < a
      change ρ x ≤ 0 at hx
      linarith
    have hmetric := canonicalPositiveDomainMetric_inner_eq_of_nonpos
      (postMetric F.observation t) ha hρ
    exact exists_attaining_exteriorDisk_of_open_target (postMetric F.observation t) _ _ hWU
      (fun x hx => hmetric x (by rw [hreg'] at hx; exact hx)) hγ hsm
      hu₀.isSmoothEmbeddedLoop hu₀.2.1 hMor hrange hint hweak hinj hQ hrank
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨e, he, harea, -⟩ := key t ht
    exact ⟨e, he, harea.trans (exteriorDiskArea_eq F.observation M.exterior.region T
      (M.loopAfter T (h₀.trans h)) t ht).symm⟩
  · obtain ⟨e, -, -, hpos⟩ := key t ht
    rw [exteriorDiskArea_eq F.observation M.exterior.region T (M.loopAfter T (h₀.trans h)) t ht]
    exact hpos

end DifferentialGeometry.RicciFlow.LongTime
