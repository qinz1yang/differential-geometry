import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.CanonicalMetricAgreement
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ConvexContainer
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenSubmanifoldTransport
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

theorem compactSublevel_carrier_of_strictly_convex_barrier
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (t : ℝ)
    (a : ℝ) (ha : 0 < a)
    (ρ : (postStage F.observation t).Carrier → ℝ) (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ)
    (hcpt : IsCompact (closure {x | ρ x < a}))
    (hcvx : ∀ x, 0 ≤ ρ x → ρ x < a →
      mfderiv (𝓡 3) 𝓘(ℝ) ρ x ≠ 0 ∧
        ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 →
          0 < hessFun (postMetric F.observation t) ρ x v v) :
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
      IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
      IsMorreyDisk G γU q →
      (∀ θ : loopCircle, ρ ((ι.comp q) (diskBoundary θ)) = 0) →
      (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ρ ((ι.comp q) z) < 0) →
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ r : ℝ, ρ₀ < r → r < 1 →
        ∃ (b δ' : ℝ) (Kc : Set U) (O : Opens U), 0 < b ∧ 0 < δ' ∧ IsCompact Kc ∧
          (O : Set U) = interior Kc ∧ Set.range (affineSubdisk q 0 r) ⊆ O ∧
          Kc ⊆ {x : U | ρ (x : (postStage F.observation t).Carrier) ≤ -b} ∧
          frontier Kc ⊆ {x : U | ρ (x : (postStage F.observation t).Carrier) = -b} ∧
          (∀ x ∈ Kc, G.inner x = ((postMetric F.observation t).restrictOpen U).inner x) ∧
          (∀ x : U, -b - δ' ≤ ρ (x : (postStage F.observation t).Carrier) →
            ρ (x : (postStage F.observation t).Carrier) ≤ -b →
            mfderiv (𝓡 3) 𝓘(ℝ)
              (fun y : U => ρ (y : (postStage F.observation t).Carrier)) x ≠ 0 ∧
              ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 →
                0 < hessFun G (fun y : U => ρ (y : (postStage F.observation t).Carrier)) x v v) ∧
          ∃ hO : Set.range (affineSubdisk q 0 r) ⊆ O,
            ∃ V : ℂ → O, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3))
              (liftToOpen (affineSubdisk q 0 r) hO) V := by
  intro U δ hδ hU G ι γU q hsm hMor hbd hneg
  obtain ⟨⟨ρ₀, hρ₀, hρ₀1, -, htrim, -⟩, -⟩ :=
    exists_trim_collar_of_convex_profile t a ha ρ hρ hcvx γU q hsm hMor hbd hneg
  refine ⟨ρ₀, hρ₀, hρ₀1, fun r hr hr1 => ?_⟩
  have hr0 : 0 ≤ r := (hρ₀.trans hr).le
  obtain ⟨hS, hSconn, hSneg⟩ := range_affineSubdisk (ρ := ρ) (q := ι.comp q) hneg hr0 hr1
  rw [affineSubdisk_comp ι q hr0 hr1.le] at hS hSconn hSneg
  obtain ⟨b, δ', hb, hδ', -, hlayer, hcomp⟩ :=
    convex_container_carrier_U (postMetric F.observation t) hρ ha hcpt hcvx (U := U) rfl G
      (canonicalPositiveDomainMetric_inner_eq_of_nonpos (postMetric F.observation t) ha hρ)
      hS hSconn hSneg
  obtain ⟨hKc, hSK, hfr, hKb, hKG⟩ := hcomp _ ⟨0, rfl⟩
  have hO : Set.range (affineSubdisk q 0 r) ⊆
      (⟨interior (Subtype.val ⁻¹' connectedComponentIn {x | ρ x ≤ -b}
        (ι.comp (affineSubdisk q 0 r) 0) : Set U), isOpen_interior⟩ : Opens U) := by
    rintro _ ⟨z, rfl⟩
    exact hSK ⟨z, rfl⟩
  obtain ⟨V, hV⟩ := smoothDiskExtension_trimmed_liftToOpen hMor hr0 hr1 hO
  exact ⟨b, δ', _, _, hb, hδ', hKc, rfl, hO, hKb, hfr, hKG, hlayer, hO, V, hV⟩

end DifferentialGeometry.RicciFlow.LongTime
