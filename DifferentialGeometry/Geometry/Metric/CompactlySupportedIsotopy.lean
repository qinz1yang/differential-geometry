import DifferentialGeometry.Geometry.Exponential.QuasiIsometry
import DifferentialGeometry.Geometry.Exponential.IsotopySpeed
import DifferentialGeometry.Geometry.Metric.Isotopy.NearIdentity

set_option autoImplicit false

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Set Function Bundle Filter Metric

namespace DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Hyperbolic

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

section Generic1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [LocallyCompactSpace M]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)

theorem exists_transfer_section_sub {K U : Set M} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ O : Set M, IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ Φ : M → M, ContMDiffOn I I ∞ Φ O →
        (∀ p ∈ O, Manifold.riemannianEDist I p (Φ p) < ENNReal.ofReal ρ) →
        ∃ v : M → TangentBundle I M, ContMDiffOn I I.tangent ∞ v O ∧
          ∀ p ∈ O, (v p).proj = p ∧ expMapIntrinsic g hEnorm p (v p).snd = Φ p ∧
            tanLen g (v p) = (Manifold.riemannianEDist I p (Φ p)).toReal := by
  exact DifferentialGeometry.Geometry.Riemannian.Isotopy.exists_transfer_section_sub g hEnorm hK hU hKU


theorem exists_CkSmall_transfer_field_sub (A : CkAtlas I M)
    {D1 D2 U : Set M} (hD1 : IsCompact D1) (hD2 : IsCompact D2)
    (hD12 : D1 ⊆ interior D2) (hU : IsOpen U) (hD2U : D2 ⊆ U) (k : ℕ) :
    ∃ O : Set M, IsOpen O ∧ D2 ⊆ O ∧ O ⊆ U ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ χ : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ p ∈ D1, χ p = 1) ∧
      (∀ p, χ p ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ⊆ interior D2 ∧
      ∀ ε : ℝ, 0 < ε → ∃ ε' : ℝ, 0 < ε' ∧
        ∀ Φ : M → M, ContMDiffOn I I ∞ Φ O →
          (∀ p ∈ O, riemannianEDistOf g p (Φ p) < ENNReal.ofReal ρ) →
          CkCloseInAtlas A D2 k ε' Φ →
          ∃ v : M → TangentBundle I M,
            ContMDiff I I.tangent ∞ (secBundle (fun p => χ p • secOf v p)) ∧
            (∀ p ∈ D1, expMapIntrinsic g hEnorm p (χ p • secOf v p) = Φ p) ∧
            (∀ p, p ∉ D2 → χ p • secOf v p = 0) ∧
            CkSmall g A (fun p => χ p • secOf v p) k ε := by
  exact DifferentialGeometry.Geometry.Riemannian.Isotopy.exists_CkSmall_transfer_field_sub
    g hEnorm A hD1 hD2 hD12 hU hD2U k


theorem exists_compactly_supported_generator_of_ck_close_in_open [ConnectedSpace M] (A : CkAtlas I M)
    {D1 D2 V : Set M} (hD1 : IsCompact D1) (hD2 : IsCompact D2) (hD12 : D1 ⊆ interior D2)
    (hD2A : D2 ⊆ A.cover) (hV : IsOpen V) (hD2V : D2 ⊆ V) (k : ℕ) (hk : 1 ≤ k)
    (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    ∃ O : Set M, IsOpen O ∧ D2 ⊆ O ∧ O ⊆ V ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε : ℝ, 0 < ε → ∃ ε' : ℝ, 0 < ε' ∧
        ∀ Φ : M → M, ContMDiffOn I I ∞ Φ O →
          (∀ p ∈ O, riemannianEDistOf g p (Φ p) < ENNReal.ofReal ρ) →
          CkCloseInAtlas A D2 k ε' Φ →
          ∃ (X : ∀ p : M, TangentSpace I p) (G : ℝ → M → M),
            ContMDiff I I.tangent ∞ (secBundle X) ∧ CkSmall g A X k ε ∧
            CkSmall g A X 1 ε₁ ∧
            (∀ p, p ∉ D2 → X p = 0) ∧ (∀ p ∈ D1, expMapIntrinsic g hEnorm p (X p) = Φ p) ∧
            ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => G q.1 q.2) ∧
            (∀ μ x, G μ (scaledExp g hEnorm X (clamp μ) x) = x) ∧
            (∀ μ y, scaledExp g hEnorm X (clamp μ) (G μ y) = y) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, CkCloseInAtlas A D2 k ε (scaledExp g hEnorm X t)) := by
  exact DifferentialGeometry.Geometry.Riemannian.Isotopy.exists_compactly_supported_generator_of_ck_close_in_open
    g hEnorm A hD1 hD2 hD12 hD2A hV hD2V k hk ε₁ hε₁


end Generic1

section Generic2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [LocallyCompactSpace M]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)

theorem exists_compactly_supported_isotopy_of_ck_close_in_open [ConnectedSpace M] (A : CkAtlas 𝓘(ℝ, E) M)
    {D D1 D2 V : Set M} (_hD : IsCompact D) (hD1 : IsCompact D1) (hD2 : IsCompact D2)
    (hDD1 : D ⊆ D1) (hD12 : D1 ⊆ interior D2) (hD2A : D2 ⊆ A.cover) (hV : IsOpen V)
    (hD2V : D2 ⊆ V) (k : ℕ) (hk : 1 ≤ k) :
    ∃ O : Set M, IsOpen O ∧ D2 ⊆ O ∧ O ⊆ V ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε : ℝ, 0 < ε → ∃ ε' : ℝ, 0 < ε' ∧
        ∀ Φ : M → M, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ O →
          (∀ p ∈ O, riemannianEDistOf g p (Φ p) < ENNReal.ofReal ρ) →
          CkCloseInAtlas A D2 k ε' Φ →
          ∃ (X : ∀ p : M, TangentSpace 𝓘(ℝ, E) p) (Ψ : ℝ → ℝ → M → M) (C : Set M),
            ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (secBundle X) ∧ CkSmall g A X k ε ∧
            (∀ p, p ∉ D2 → X p = 0) ∧ (∀ p ∈ D1, expMapIntrinsic g hEnorm p (X p) = Φ p) ∧
            IsCompact C ∧ ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
              (fun q : (ℝ × ℝ) × M => Ψ q.1.1 q.1.2 q.2) ∧
            (∀ s y, Ψ s s y = y) ∧ (∀ s t u y, Ψ t u (Ψ s t y) = Ψ s u y) ∧
            (∀ s t y, y ∉ C → Ψ s t y = y) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, Ψ 0 t x = scaledExp g hEnorm X t x) ∧
            (∀ x ∈ D, Ψ 0 1 x = Φ x) ∧
            C ⊆ V ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : M, Ψ 0 t x = scaledExp g hEnorm X t x) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, CkCloseInAtlas A D2 k ε (scaledExp g hEnorm X t)) ∧
            (∀ μ ∈ Icc (0 : ℝ) 1, ∀ p : M,
              let v := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Ψ r 0 p) μ
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm (1 : ℝ));
              g.inner (Ψ μ 0 p) v v ≤ ε ^ 2) ∧
            (∀ μ ∈ Icc (0 : ℝ) 1, ∀ p : M,
              riemannianEDistOf g p (Ψ μ 0 p) ≤ ENNReal.ofReal ε) := by
  exact DifferentialGeometry.Geometry.Riemannian.Isotopy.exists_compactly_supported_isotopy_of_ck_close_in_open
    g hEnorm A hD1 hD2 hDD1 hD12 hD2A hV hD2V k hk


end Generic2

universe u

theorem exists_compactly_supported_isotopy_of_ck_close_in_open_hyperbolic (Hm : FiniteVolumeHyperbolicModel.{u})
    (A : CkAtlas (𝓡 3) Hm.Carrier) {D D1 D2 V : Set Hm.Carrier}
    (hD : IsCompact D) (hD1 : IsCompact D1) (hD2 : IsCompact D2)
    (hDD1 : D ⊆ D1) (hD12 : D1 ⊆ interior D2) (hD2A : D2 ⊆ A.cover) (hV : IsOpen V)
    (hD2V : D2 ⊆ V) (k : ℕ) (hk : 1 ≤ k) :
    withS99% Hm as hE,
    ∃ O : Set Hm.Carrier, IsOpen O ∧ D2 ⊆ O ∧ O ⊆ V ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε : ℝ, 0 < ε → ∃ ε' : ℝ, 0 < ε' ∧
        ∀ Φ : Hm.Carrier → Hm.Carrier, ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ O →
          (∀ p ∈ O, riemannianEDistOf Hm.metric p (Φ p) < ENNReal.ofReal ρ) →
          CkCloseInAtlas A D2 k ε' Φ →
          ∃ (X : ∀ p : Hm.Carrier, TangentSpace (𝓡 3) p) (Ψ : ℝ → ℝ → Hm.Carrier → Hm.Carrier)
            (C : Set Hm.Carrier),
            ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (secBundle X) ∧ CkSmall Hm.metric A X k ε ∧
            (∀ p, p ∉ D2 → X p = 0) ∧ (∀ p ∈ D1, expMapIntrinsic Hm.metric hE p (X p) = Φ p) ∧
            IsCompact C ∧ ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
              (fun q : (ℝ × ℝ) × Hm.Carrier => Ψ q.1.1 q.1.2 q.2) ∧
            (∀ s y, Ψ s s y = y) ∧ (∀ s t u y, Ψ t u (Ψ s t y) = Ψ s u y) ∧
            (∀ s t y, y ∉ C → Ψ s t y = y) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D, Ψ 0 t x = scaledExp Hm.metric hE X t x) ∧
            (∀ x ∈ D, Ψ 0 1 x = Φ x) ∧
            C ⊆ V ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Hm.Carrier, Ψ 0 t x = scaledExp Hm.metric hE X t x) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, CkCloseInAtlas A D2 k ε (scaledExp Hm.metric hE X t)) ∧
            (∀ μ ∈ Icc (0 : ℝ) 1, ∀ p : Hm.Carrier,
              let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => Ψ r 0 p) μ
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) μ).symm (1 : ℝ));
              Hm.metric.inner (Ψ μ 0 p) v v ≤ ε ^ 2) ∧
            (∀ μ ∈ Icc (0 : ℝ) 1, ∀ p : Hm.Carrier,
              riemannianEDistOf Hm.metric p (Ψ μ 0 p) ≤ ENNReal.ofReal ε) :=
  have _ := hD
  withS99% Hm as hE,
    DifferentialGeometry.Geometry.Riemannian.Isotopy.exists_compactly_supported_isotopy_of_ck_close_in_open
      Hm.metric hE A hD1 hD2 hDD1 hD12 hD2A hV hD2V k hk


end DifferentialGeometry.RicciFlow.LongTime
