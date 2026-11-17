module

public import DifferentialGeometry.Geometry.Metric.Conformal.CutoffProfileMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MorreyAreaFlow
public import DifferentialGeometry.Geometry.Metric.Conformal.PositiveDomain

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

end Metric

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem morreyAreaS_eq_area (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier) (t : ℝ) (ht : T ≤ t)
    (a : ℝ) (ha : 0 < a) (ρ : (postStage O t).Carrier → ℝ)
    (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ) (hW : W t = {x | ρ x ≤ 0}) :
    let U : Opens (postStage O t).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage O t).Carrier → ℝ := fun x => smoothCutoff a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : (postStage O t).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (smoothCutoff_pos_iff ha (ρ x)).symm
    let G := canonicalPositiveDomainMetric (postMetric O t) hδ U hU
    let ι : C(U, (postStage O t).Carrier) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    ∀ (γU : freeLoop U) (q : C(closedDisk, U)),
      ι.comp γU = γ t ht →
      IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
      IsMorreyDisk G γU q →
      range (ι.comp q) ⊆ W t →
      morreyAreaS O W T γ t = riemannianDiskArea (postMetric O t) (ι.comp q) := by
  intro U δ hδ hU G ι γU q hγγ hγ hq hqW
  have hWU : W t ⊆ U := by
    intro x hx
    rw [hW] at hx
    exact lt_of_le_of_lt hx ha
  refine morreyAreaS_eq_area_open O W T γ t ht U G hWU ?_
    (fun θ => congrArg (fun f : freeLoop (postStage O t).Carrier => f θ) hγγ) hγ hq hqW
  intro x hx
  rw [hW] at hx
  exact canonicalPositiveDomainMetric_inner_eq_of_nonpos (postMetric O t) ha hρ x hx

theorem riemannianDiskArea_le_competitor_of_isMorreyDisk (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier) (t : ℝ) (ht : T ≤ t)
    (a : ℝ) (ha : 0 < a) (ρ : (postStage O t).Carrier → ℝ)
    (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ) (hW : W t = {x | ρ x ≤ 0}) :
    let U : Opens (postStage O t).Carrier :=
      ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : (postStage O t).Carrier → ℝ := fun x => smoothCutoff a (ρ x)
    let hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δ :=
      (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : (postStage O t).Carrier, x ∈ U ↔ 0 < δ x :=
      fun x => (smoothCutoff_pos_iff ha (ρ x)).symm
    let G := canonicalPositiveDomainMetric (postMetric O t) hδ U hU
    let ι : C(U, (postStage O t).Carrier) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    ∀ (γU : freeLoop U) (q : C(closedDisk, U)),
      ι.comp γU = γ t ht →
      IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
      IsMorreyDisk G γU q →
      range (ι.comp q) ⊆ W t →
      ∀ v : C(closedDisk, (postStage O t).Carrier),
        DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v →
        DiskWeakJordanTrace (γ t ht) v → range v ⊆ W t →
        riemannianDiskArea (postMetric O t) (ι.comp q) ≤ riemannianDiskArea (postMetric O t) v := by
  intro U δ hδ hU G ι γU q hγγ hγ hq hqW v hv hw hWv
  rw [← morreyAreaS_eq_area O W T γ t ht a ha ρ hρ hW γU q hγγ hγ hq hqW]
  exact morreyAreaS_le O W T γ t ht hv hw hWv

end DifferentialGeometry.RicciFlow.LongTime
