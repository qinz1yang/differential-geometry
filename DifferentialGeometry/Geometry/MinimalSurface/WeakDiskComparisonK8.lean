import DifferentialGeometry.Geometry.MinimalSurface.WeakDiskTransportK8

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology Set Filter
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

theorem continuousOn_of_local_exp_comparison_K8 (A : ℝ → ℝ) (T : ℝ)
    (hcomp : ∀ t₀, T ≤ t₀ → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t, T ≤ t → |t - t₀| < δ →
      A t ≤ Real.exp ε * A t₀ ∧ A t₀ ≤ Real.exp ε * A t) :
    ContinuousOn A (Ici T) := by
  have key : ∀ (t₀ : ℝ), T ≤ t₀ → ∀ (ε : ℝ), 0 < ε →
      ∀ᶠ t in 𝓝[Ici T] t₀, A t ≤ Real.exp ε * A t₀ ∧ A t₀ ≤ Real.exp ε * A t := by
    intro t₀ ht₀ ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hcomp t₀ ht₀ ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun t hdist ht => ?_⟩
    rw [Real.dist_eq] at hdist
    exact hδ' t ht (hdist)
  intro t₀ ht₀
  have ht₀' : T ≤ t₀ := ht₀
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a ha
    have hlim : Tendsto (fun ε : ℝ => Real.exp (-ε) * A t₀) (𝓝 0) (𝓝 (A t₀)) := by
      have h1 : Tendsto (fun ε : ℝ => Real.exp (-ε)) (𝓝 0) (𝓝 1) := by
        have := (Real.continuous_exp.comp continuous_neg).tendsto 0
        simpa [Function.comp_def] using this
      simpa using h1.mul_const (A t₀)
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), a < Real.exp (-ε) * A t₀ :=
      hlim.eventually (lt_mem_nhds ha)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
    have hε : 0 < δ / 2 := half_pos hδ
    have hεa : a < Real.exp (-(δ / 2)) * A t₀ := by
      apply hδ'
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact half_lt_self hδ
    refine (key t₀ ht₀' (δ / 2) hε).mono fun t ht => lt_of_lt_of_le hεa ?_
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact ht.2
  · intro b hb
    have hlim : Tendsto (fun ε : ℝ => Real.exp ε * A t₀) (𝓝 0) (𝓝 (A t₀)) := by
      have h1 : Tendsto (fun ε : ℝ => Real.exp ε) (𝓝 0) (𝓝 1) := by
        have := Real.continuous_exp.tendsto 0
        simpa using this
      simpa using h1.mul_const (A t₀)
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), Real.exp ε * A t₀ < b :=
      hlim.eventually (gt_mem_nhds hb)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
    have hε : 0 < δ / 2 := half_pos hδ
    have hεb : Real.exp (δ / 2) * A t₀ < b := by
      apply hδ'
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact half_lt_self hδ
    exact (key t₀ ht₀' (δ / 2) hε).mono fun t ht => lt_of_le_of_lt ht.1 hεb

section Family

variable (M : ℝ → Type*) [∀ t, TopologicalSpace (M t)]
  [∀ t, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M t)] [∀ t, IsManifold (𝓡 3) ∞ (M t)]

theorem weakDiskArea_comparison_of_transport_K8
    (g : ∀ t, SmoothRiemannianMetric (𝓡 3) (M t)) (W : ∀ t, Set (M t)) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (M t)) (A : ℝ → ℝ)
    (hmin : ∀ (t : ℝ) (ht : T ≤ t),
      IsLeast ((fun v : C(closedDisk, M t) => riemannianDiskArea (g t) v) ''
        {v | DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧
          DiskWeakJordanTrace (γ t ht) v ∧ range v ⊆ W t}) (A t))
    (t₀ : ℝ) (ht₀ : T ≤ t₀) (ε δ : ℝ)
    (hforward : ∀ (t : ℝ) (ht : T ≤ t), |t - t₀| < δ → ∀ q : C(closedDisk, M t₀),
      DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) q →
      DiskWeakJordanTrace (γ t₀ ht₀) q → range q ⊆ W t₀ →
      riemannianDiskArea (g t₀) q = A t₀ →
      ∃ (φ : M t₀ → M t) (V : Set (M t₀)), IsOpen V ∧ range q ⊆ V ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V ∧ (∀ θ, φ (γ t₀ ht₀ θ) = γ t ht θ) ∧
        MapsTo φ (range q) (W t) ∧
        ∀ p ∈ range q, ∀ w : TangentSpace (𝓡 3) p,
          (g t).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w) (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
            Real.exp ε * (g t₀).inner p w w)
    (hbackward : ∀ (t : ℝ) (ht : T ≤ t), |t - t₀| < δ → ∀ q : C(closedDisk, M t),
      DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) q →
      DiskWeakJordanTrace (γ t ht) q → range q ⊆ W t →
      riemannianDiskArea (g t) q = A t →
      ∃ (ψ : M t → M t₀) (V : Set (M t)), IsOpen V ∧ range q ⊆ V ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ V ∧ (∀ θ, ψ (γ t ht θ) = γ t₀ ht₀ θ) ∧
        MapsTo ψ (range q) (W t₀) ∧
        ∀ p ∈ range q, ∀ w : TangentSpace (𝓡 3) p,
          (g t₀).inner (ψ p) (mfderiv (𝓡 3) (𝓡 3) ψ p w) (mfderiv (𝓡 3) (𝓡 3) ψ p w) ≤
            Real.exp ε * (g t).inner p w w) :
    ∀ (t : ℝ) (_ : T ≤ t), |t - t₀| < δ →
      A t ≤ Real.exp ε * A t₀ ∧ A t₀ ≤ Real.exp ε * A t := by
  intro t ht hd
  obtain ⟨⟨q₀, ⟨hq₀s, hq₀t, hq₀W⟩, hq₀A⟩, hlb₀⟩ := hmin t₀ ht₀
  obtain ⟨⟨q, ⟨hqs, hqt, hqW⟩, hqA⟩, hlb⟩ := hmin t ht
  have hq₀A' : riemannianDiskArea (g t₀) q₀ = A t₀ := hq₀A
  have hqA' : riemannianDiskArea (g t) q = A t := hqA
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, V, hV, hrange, hφ, hγ, hmap, hmet⟩ := hforward t ht hd q₀ hq₀s hq₀t hq₀W hq₀A'
    obtain ⟨w, _, hcls, harea⟩ := exists_smoothCompetitor_map_K8 (g t₀) (g t) hγ hq₀s hq₀t hV
      hrange hφ (S := range q₀) subset_rfl hmap (Real.exp_pos ε) hmet
    calc A t ≤ riemannianDiskArea (g t) w := hlb ⟨w, hcls, rfl⟩
      _ ≤ Real.exp ε * riemannianDiskArea (g t₀) q₀ := harea
      _ = Real.exp ε * A t₀ := by rw [hq₀A']
  · obtain ⟨ψ, V, hV, hrange, hψ, hγ, hmap, hmet⟩ := hbackward t ht hd q hqs hqt hqW hqA'
    obtain ⟨w, _, hcls, harea⟩ := exists_smoothCompetitor_map_K8 (g t) (g t₀) hγ hqs hqt hV
      hrange hψ (S := range q) subset_rfl hmap (Real.exp_pos ε) hmet
    calc A t₀ ≤ riemannianDiskArea (g t₀) w := hlb₀ ⟨w, hcls, rfl⟩
      _ ≤ Real.exp ε * riemannianDiskArea (g t) q := harea
      _ = Real.exp ε * A t := by rw [hqA']

theorem continuousOn_weakDiskArea_of_transport_K8
    (g : ∀ t, SmoothRiemannianMetric (𝓡 3) (M t)) (W : ∀ t, Set (M t)) (T : ℝ)
    (γ : (t : ℝ) → T ≤ t → freeLoop (M t)) (A : ℝ → ℝ)
    (hmin : ∀ (t : ℝ) (ht : T ≤ t),
      IsLeast ((fun v : C(closedDisk, M t) => riemannianDiskArea (g t) v) ''
        {v | DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧
          DiskWeakJordanTrace (γ t ht) v ∧ range v ⊆ W t}) (A t))
    (htransport : ∀ (t₀ : ℝ) (ht₀ : T ≤ t₀), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      (∀ (t : ℝ) (ht : T ≤ t), |t - t₀| < δ → ∀ q : C(closedDisk, M t₀),
        DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) q →
        DiskWeakJordanTrace (γ t₀ ht₀) q → range q ⊆ W t₀ →
        riemannianDiskArea (g t₀) q = A t₀ →
        ∃ (φ : M t₀ → M t) (V : Set (M t₀)), IsOpen V ∧ range q ⊆ V ∧
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V ∧ (∀ θ, φ (γ t₀ ht₀ θ) = γ t ht θ) ∧
          MapsTo φ (range q) (W t) ∧
          ∀ p ∈ range q, ∀ w : TangentSpace (𝓡 3) p,
            (g t).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p w) (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
              Real.exp ε * (g t₀).inner p w w) ∧
      (∀ (t : ℝ) (ht : T ≤ t), |t - t₀| < δ → ∀ q : C(closedDisk, M t),
        DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) q →
        DiskWeakJordanTrace (γ t ht) q → range q ⊆ W t →
        riemannianDiskArea (g t) q = A t →
        ∃ (ψ : M t → M t₀) (V : Set (M t)), IsOpen V ∧ range q ⊆ V ∧
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ V ∧ (∀ θ, ψ (γ t ht θ) = γ t₀ ht₀ θ) ∧
          MapsTo ψ (range q) (W t₀) ∧
          ∀ p ∈ range q, ∀ w : TangentSpace (𝓡 3) p,
            (g t₀).inner (ψ p) (mfderiv (𝓡 3) (𝓡 3) ψ p w) (mfderiv (𝓡 3) (𝓡 3) ψ p w) ≤
              Real.exp ε * (g t).inner p w w)) :
    ContinuousOn A (Ici T) := by
  apply continuousOn_of_local_exp_comparison_K8
  intro t₀ ht₀ ε hε
  obtain ⟨δ, hδ, hfwd, hbwd⟩ := htransport t₀ ht₀ ε hε
  exact ⟨δ, hδ, fun t ht hd =>
    weakDiskArea_comparison_of_transport_K8 M g W T γ A hmin t₀ ht₀ ε δ hfwd hbwd t ht hd⟩

end Family

end DifferentialGeometry.Geometry

end
