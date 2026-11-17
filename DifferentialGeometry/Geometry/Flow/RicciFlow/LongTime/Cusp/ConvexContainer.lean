module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.TrimCollar
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ConvexContainer
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Restriction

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

theorem convex_container_of_strictly_convex_barrier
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
      (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → ρ ((ι.comp q) z) < 0) →
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ r : ℝ, ρ₀ < r → r < 1 →
        (IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) (diskTrace (affineSubdisk q 0 r)) ∧
          IsMorreyDisk G (diskTrace (affineSubdisk q 0 r)) (affineSubdisk q 0 r)) ∧
        ∃ b δ' : ℝ, 0 < b ∧ 0 < δ' ∧
          (∀ z : closedDisk, ρ ((ι.comp (affineSubdisk q 0 r)) z) < -b - δ') ∧
          (∀ x, -b - δ' ≤ ρ x → ρ x ≤ -b →
            mfderiv (𝓡 3) 𝓘(ℝ) ρ x ≠ 0 ∧
              ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 →
                0 < hessFun (postMetric F.observation t) ρ x v v) ∧
          ∀ x₀ ∈ range (ι.comp (affineSubdisk q 0 r)),
            IsCompact (connectedComponentIn {x | ρ x ≤ -b} x₀) ∧
            range (ι.comp (affineSubdisk q 0 r)) ⊆
              interior (connectedComponentIn {x | ρ x ≤ -b} x₀) ∧
            frontier (connectedComponentIn {x | ρ x ≤ -b} x₀) ⊆ {x | ρ x = -b} := by
  intro U δ hδ hU G ι γU q hsm hMor hbd hneg
  obtain ⟨⟨ρ₀, hρ₀, hρ₀1, -, htrim, -⟩, -⟩ :=
    exists_trim_collar_of_convex_profile t a ha ρ hρ hcvx γU q hsm hMor hbd hneg
  refine ⟨ρ₀, hρ₀, hρ₀1, fun r hr hr1 => ?_⟩
  obtain ⟨hloop, hmor, -⟩ := htrim r hr hr1
  have hr0 : 0 ≤ r := (hρ₀.trans hr).le
  refine ⟨⟨hloop, hmor⟩, ?_⟩
  obtain ⟨hS, hSconn, hSneg⟩ := range_affineSubdisk (ρ := ρ) (q := ι.comp q) hneg hr0 hr1
  rw [affineSubdisk_comp ι q hr0 hr1.le] at hS hSconn hSneg
  obtain ⟨b, δ', hb, hδ', hSb, hlayer, hcomp⟩ :=
    strictly_convex_container (postMetric F.observation t) hρ ha hcpt hcvx hS hSconn hSneg
  exact ⟨b, δ', hb, hδ', fun z => hSb _ ⟨z, rfl⟩, hlayer, hcomp⟩

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

end DifferentialGeometry.RicciFlow.LongTime
