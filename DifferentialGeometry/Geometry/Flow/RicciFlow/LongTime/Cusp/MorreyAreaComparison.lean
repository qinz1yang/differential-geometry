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

theorem cutoff_eq_one_of_nonpos {a r : ℝ} (ha : 0 < a) (hr : r ≤ 0) :
    smoothCutoff a r = 1 := by
  have h : 2 * r / a - 1 ≤ 0 := by
    have : 2 * r / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
    linarith
  simp only [smoothCutoff, Real.smoothTransition.zero_of_nonpos h, sub_zero]

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

theorem canonicalPositiveDomainMetric_inner_eq_of_nonpos
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {a : ℝ} (ha : 0 < a)
    {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) :
    let U : Opens M := ⟨{x | ρ x < a}, isOpen_lt hρ.continuous continuous_const⟩
    let δ : M → ℝ := fun x => smoothCutoff a (ρ x)
    let hδ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ δ := (cutoff_smooth a).contMDiff.comp hρ
    let hU : ∀ x : M, x ∈ U ↔ 0 < δ x := fun x => (smoothCutoff_pos_iff ha (ρ x)).symm
    ∀ x : U, ρ (x : M) ≤ 0 →
      (canonicalPositiveDomainMetric g hδ U hU).inner x = (g.restrictOpen U).inner x := by
  intro U δ hδ hU x hx
  have h1 : δ (x : M) = 1 := cutoff_eq_one_of_nonpos ha hx
  ext v w
  change Real.exp (2 * -Real.log (δ (x : M))) * (g.restrictOpen U).inner x v w = _
  rw [h1, Real.log_one, neg_zero, mul_zero, Real.exp_zero, one_mul]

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
