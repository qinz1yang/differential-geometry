import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskFlow
import DifferentialGeometry.Geometry.MinimalSurface.MorreyLeastAreaSmoothAT
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def morreyAreaSOn
    (M : ℝ → Type*) [∀ t, TopologicalSpace (M t)]
    [∀ t, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M t)]
    [∀ t, IsManifold (𝓡 3) ∞ (M t)]
    (g : ∀ t, SmoothRiemannianMetric (𝓡 3) (M t))
    (W : ∀ t, Set (M t)) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (M t)) (t : ℝ) : ℝ :=
  if ht : T ≤ t then morreyLeastAreaS (g t) (W t) (γ t ht) else 0

theorem morreyAreaSOn_nonneg
    (M : ℝ → Type*) [∀ t, TopologicalSpace (M t)]
    [∀ t, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M t)]
    [∀ t, IsManifold (𝓡 3) ∞ (M t)]
    (g : ∀ t, SmoothRiemannianMetric (𝓡 3) (M t))
    (W : ∀ t, Set (M t)) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (M t)) (t : ℝ) :
    0 ≤ morreyAreaSOn M g W T γ t := by
  unfold morreyAreaSOn
  split
  · exact morreyLeastAreaS_nonneg _ _ _
  · exact le_rfl

theorem morreyAreaSOn_eq
    (M : ℝ → Type*) [∀ t, TopologicalSpace (M t)]
    [∀ t, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M t)]
    [∀ t, IsManifold (𝓡 3) ∞ (M t)]
    (g : ∀ t, SmoothRiemannianMetric (𝓡 3) (M t))
    (W : ∀ t, Set (M t)) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (M t)) (t : ℝ) (ht : T ≤ t) :
    morreyAreaSOn M g W T γ t = morreyLeastAreaS (g t) (W t) (γ t ht) := by
  simp [morreyAreaSOn, ht]

theorem morreyAreaSOn_le
    (M : ℝ → Type*) [∀ t, TopologicalSpace (M t)]
    [∀ t, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M t)]
    [∀ t, IsManifold (𝓡 3) ∞ (M t)]
    (g : ∀ t, SmoothRiemannianMetric (𝓡 3) (M t))
    (W : ∀ t, Set (M t)) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (M t)) (t : ℝ) (ht : T ≤ t)
    {v : C(closedDisk, M t)} (hv : DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v)
    (hw : DiskWeakJordanTrace (γ t ht) v) (hW : Set.range v ⊆ W t) :
    morreyAreaSOn M g W T γ t ≤ riemannianDiskArea (g t) v := by
  rw [morreyAreaSOn_eq M g W T γ t ht]
  exact morreyLeastAreaS_le (g t) hv hw hW

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

def morreyAreaS (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier) : ℝ → ℝ :=
  morreyAreaSOn (fun t => (postStage O t).Carrier) (postMetric O) W T γ

theorem morreyAreaS_nonneg (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier) (t : ℝ) :
    0 ≤ morreyAreaS O W T γ t :=
  morreyAreaSOn_nonneg (fun t => (postStage O t).Carrier) (postMetric O) W T γ t

theorem morreyAreaS_eq (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier)
    (t : ℝ) (ht : T ≤ t) :
    morreyAreaS O W T γ t = morreyLeastAreaS (postMetric O t) (W t) (γ t ht) :=
  morreyAreaSOn_eq (fun t => (postStage O t).Carrier) (postMetric O) W T γ t ht

theorem morreyAreaS_le (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier) (t : ℝ) (ht : T ≤ t)
    {v : C(closedDisk, (postStage O t).Carrier)}
    (hv : DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v)
    (hw : DiskWeakJordanTrace (γ t ht) v) (hW : Set.range v ⊆ W t) :
    morreyAreaS O W T γ t ≤ riemannianDiskArea (postMetric O t) v :=
  morreyAreaSOn_le (fun t => (postStage O t).Carrier) (postMetric O) W T γ t ht hv hw hW

theorem morreyAreaS_eq_area_open (O : ObservationTower P g)
    (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier) (t : ℝ) (ht : T ≤ t)
    (U : TopologicalSpace.Opens (postStage O t).Carrier)
    (G : SmoothRiemannianMetric (𝓡 3) U) (hWU : W t ⊆ U)
    (hG : ∀ x : U, (x : (postStage O t).Carrier) ∈ W t →
      G.inner x = ((postMetric O t).restrictOpen U).inner x)
    {γU : freeLoop U} (hγγ : ∀ θ, (γU θ : (postStage O t).Carrier) = γ t ht θ)
    (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    {q : C(closedDisk, U)} (hq : IsMorreyDisk G γU q)
    (hqW : Set.range ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(U, (postStage O t).Carrier)).comp q) ⊆ W t) :
    morreyAreaS O W T γ t = riemannianDiskArea (postMetric O t)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, (postStage O t).Carrier)).comp q) := by
  rw [morreyAreaS_eq O W T γ t ht]
  exact (morreyLeastAreaS_eq_area_open (postMetric O t) U G hWU hG (by simp) hγγ hγ hq
    hqW).symm

end DifferentialGeometry.RicciFlow.LongTime
