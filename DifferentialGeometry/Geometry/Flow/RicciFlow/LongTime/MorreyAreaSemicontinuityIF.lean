import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskFlow
import DifferentialGeometry.Geometry.MinimalSurface.MorreyLeastAreaSmoothAT
import DifferentialGeometry.Geometry.MinimalSurface.WeakDiskTransportK8
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Transport

variable {P : OrientedThreeStage.{u}} {g : P.Metric} (O : ObservationTower P g)
  (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
  (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier) (A : ℝ → ℝ)

theorem le_mul_of_smoothTransport {s t : ℝ} (hs : T ≤ s) (ht : T ≤ t)
    (hA_le : ∀ v : C(closedDisk, (postStage O t).Carrier),
      DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v →
      DiskWeakJordanTrace (γ t ht) v → range v ⊆ W t →
      A t ≤ riemannianDiskArea (postMetric O t) v)
    {c : ℝ} (hc : 0 < c) (v : C(closedDisk, (postStage O s).Carrier))
    (hvs : DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v)
    (hv : DiskWeakJordanTrace (γ s hs) v) (hvW : range v ⊆ W s)
    (hvA : riemannianDiskArea (postMetric O s) v ≤ A s)
    {K : Set (postStage O s).Carrier} (φ : (postStage O s).Carrier → (postStage O t).Carrier)
    (hK : IsOpen K) (hvK : range v ⊆ K) (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ K)
    (hW : MapsTo φ (K ∩ W s) (W t)) (hγ : ∀ θ, φ (γ s hs θ) = γ t ht θ)
    (hmetric : ∀ p ∈ K, ∀ w : TangentSpace (𝓡 3) p,
      (postMetric O t).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w) (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
        c * (postMetric O s).inner p w w) :
    A t ≤ c * A s := by
  obtain ⟨w, _, ⟨hws, hwt, hwW⟩, harea⟩ := smoothCompetitor_transport
    (postMetric O s) (postMetric O t) hc hK hφ hW hγ hmetric hvs hv hvW hvK
  calc A t ≤ riemannianDiskArea (postMetric O t) w := hA_le w hws hwt hwW
    _ ≤ c * riemannianDiskArea (postMetric O s) v := harea
    _ ≤ c * A s := mul_le_mul_of_nonneg_left hvA hc.le

theorem left_comparison_of_transport
    (hA_le : ∀ (t : ℝ) (ht : T ≤ t) (v : C(closedDisk, (postStage O t).Carrier)),
      DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v →
      DiskWeakJordanTrace (γ t ht) v → range v ⊆ W t →
      A t ≤ riemannianDiskArea (postMetric O t) v)
    (hL : ∀ (t₀ : ℝ) (ht₀ : T ≤ t₀), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (s : ℝ) (hs : T ≤ s), t₀ - δ < s → s < t₀ →
        ∃ (v : C(closedDisk, (postStage O s).Carrier)) (K : Set (postStage O s).Carrier)
          (φ : (postStage O s).Carrier → (postStage O t₀).Carrier),
          DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧
          DiskWeakJordanTrace (γ s hs) v ∧ range v ⊆ W s ∧
          riemannianDiskArea (postMetric O s) v ≤ A s ∧ range v ⊆ K ∧
          IsOpen K ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ K ∧ MapsTo φ (K ∩ W s) (W t₀) ∧
          (∀ θ, φ (γ s hs θ) = γ t₀ ht₀ θ) ∧
          ∀ p ∈ K, ∀ w : TangentSpace (𝓡 3) p,
            (postMetric O t₀).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w)
                (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
              Real.exp ε * (postMetric O s).inner p w w) :
    ∀ t₀ ∈ Ici T, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ s ∈ Ici T, t₀ - δ < s → s < t₀ → A t₀ ≤ Real.exp ε * A s := by
  intro t₀ ht₀ ε hε
  obtain ⟨δ, hδ, hd⟩ := hL t₀ ht₀ ε hε
  refine ⟨δ, hδ, fun s hs hlo hhi => ?_⟩
  obtain ⟨v, K, φ, hvs, hv, hvW, hvA, hvK, hK, hφ, hW, hγ, hmetric⟩ := hd s hs hlo hhi
  exact le_mul_of_smoothTransport O W T γ A hs ht₀ (hA_le t₀ ht₀) (Real.exp_pos ε)
    v hvs hv hvW hvA φ hK hvK hφ hW hγ hmetric

theorem right_comparison_of_transport
    (hA_le : ∀ (t : ℝ) (ht : T ≤ t) (v : C(closedDisk, (postStage O t).Carrier)),
      DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v →
      DiskWeakJordanTrace (γ t ht) v → range v ⊆ W t →
      A t ≤ riemannianDiskArea (postMetric O t) v)
    (hR : ∀ (t₀ : ℝ) (ht₀ : T ≤ t₀), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (s : ℝ) (hs : T ≤ s), t₀ < s → s < t₀ + δ →
        ∃ (v : C(closedDisk, (postStage O t₀).Carrier)) (K : Set (postStage O t₀).Carrier)
          (φ : (postStage O t₀).Carrier → (postStage O s).Carrier),
          DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧
          DiskWeakJordanTrace (γ t₀ ht₀) v ∧ range v ⊆ W t₀ ∧
          riemannianDiskArea (postMetric O t₀) v ≤ A t₀ ∧ range v ⊆ K ∧
          IsOpen K ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ K ∧ MapsTo φ (K ∩ W t₀) (W s) ∧
          (∀ θ, φ (γ t₀ ht₀ θ) = γ s hs θ) ∧
          ∀ p ∈ K, ∀ w : TangentSpace (𝓡 3) p,
            (postMetric O s).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w)
                (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
              Real.exp ε * (postMetric O t₀).inner p w w) :
    ∀ t₀ ∈ Ici T, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ s, t₀ < s → s < t₀ + δ → A s ≤ Real.exp ε * A t₀ := by
  intro t₀ ht₀ ε hε
  obtain ⟨δ, hδ, hd⟩ := hR t₀ ht₀ ε hε
  refine ⟨δ, hδ, fun s hlo hhi => ?_⟩
  have hs : T ≤ s := le_trans ht₀ hlo.le
  obtain ⟨v, K, φ, hvs, hv, hvW, hvA, hvK, hK, hφ, hW, hγ, hmetric⟩ := hd s hs hlo hhi
  exact le_mul_of_smoothTransport O W T γ A ht₀ hs (hA_le s hs) (Real.exp_pos ε)
    v hvs hv hvW hvA φ hK hvK hφ hW hγ hmetric

end Transport

section Consumer

variable {P : OrientedThreeStage.{u}} {g : P.Metric} (O : ObservationTower P g)
  (W : (t : ℝ) → Set (postStage O t).Carrier) (T : ℝ)
  (γ : (t : ℝ) → T ≤ t → freeLoop (postStage O t).Carrier)

theorem morreyAreaS_left_comparison
    (hL : ∀ (t₀ : ℝ) (ht₀ : T ≤ t₀), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (s : ℝ) (hs : T ≤ s), t₀ - δ < s → s < t₀ →
        ∃ (v : C(closedDisk, (postStage O s).Carrier)) (K : Set (postStage O s).Carrier)
          (φ : (postStage O s).Carrier → (postStage O t₀).Carrier),
          DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧
          DiskWeakJordanTrace (γ s hs) v ∧ range v ⊆ W s ∧
          riemannianDiskArea (postMetric O s) v ≤
            morreyLeastAreaS (postMetric O s) (W s) (γ s hs) ∧ range v ⊆ K ∧
          IsOpen K ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ K ∧ MapsTo φ (K ∩ W s) (W t₀) ∧
          (∀ θ, φ (γ s hs θ) = γ t₀ ht₀ θ) ∧
          ∀ p ∈ K, ∀ w : TangentSpace (𝓡 3) p,
            (postMetric O t₀).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w)
                (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
              Real.exp ε * (postMetric O s).inner p w w) :
    ∀ t₀ (ht₀ : T ≤ t₀), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (s : ℝ) (hs : T ≤ s), t₀ - δ < s → s < t₀ →
        morreyLeastAreaS (postMetric O t₀) (W t₀) (γ t₀ ht₀) ≤
          Real.exp ε * morreyLeastAreaS (postMetric O s) (W s) (γ s hs) := by
  let A : ℝ → ℝ := fun t =>
    if ht : T ≤ t then morreyLeastAreaS (postMetric O t) (W t) (γ t ht) else 0
  have hA (t : ℝ) (ht : T ≤ t) : A t = morreyLeastAreaS (postMetric O t) (W t) (γ t ht) :=
    dite_eq_left ht
  have hA_le : ∀ (t : ℝ) (ht : T ≤ t) (v : C(closedDisk, (postStage O t).Carrier)),
      DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v →
      DiskWeakJordanTrace (γ t ht) v → range v ⊆ W t →
      A t ≤ riemannianDiskArea (postMetric O t) v := fun t ht v hvs hv hW => by
    rw [hA t ht]
    exact morreyLeastAreaS_le (postMetric O t) hvs hv hW
  intro t₀ ht₀ ε hε
  obtain ⟨δ, hδ, hd⟩ := left_comparison_of_transport O W T γ A hA_le
    (fun t₁ ht₁ ε₁ hε₁ => by
      obtain ⟨δ₁, hδ₁, hd₁⟩ := hL t₁ ht₁ ε₁ hε₁
      refine ⟨δ₁, hδ₁, fun s hs hlo hhi => ?_⟩
      obtain ⟨v, K, φ, hvs, hv, hvW, hvA, hrest⟩ := hd₁ s hs hlo hhi
      exact ⟨v, K, φ, hvs, hv, hvW, (hA s hs).symm ▸ hvA, hrest⟩)
    t₀ ht₀ ε hε
  refine ⟨δ, hδ, fun s hs hlo hhi => ?_⟩
  have h := hd s hs hlo hhi
  rwa [hA t₀ ht₀, hA s hs] at h

end Consumer

end DifferentialGeometry.RicciFlow.LongTime
