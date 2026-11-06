module

public import DifferentialGeometry.Geometry.Collapse.BoundaryReplacementStrictApplications
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementStrictEdgeComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem isClosed_of_finite_cover {X ι : Type*} [TopologicalSpace X] {I : Set ι}
    (hI : I.Finite) {M V P : Set X} {A : ι → Set X} (hM : IsClosed M) (hV : IsClosed V)
    (hA : ∀ i ∈ I, IsClosed (A i)) (hbase : ∀ x ∈ P, x ∈ M ∧ x ∈ V ∧ ∃ i ∈ I, x ∈ A i)
    (hre : ∀ x ∈ M, x ∈ V → ∀ i ∈ I, x ∈ A i → x ∈ P) :
    P = ⋃ i ∈ I, M ∩ V ∩ A i ∧ IsClosed P := by
  have heq : P = ⋃ i ∈ I, M ∩ V ∩ A i := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, exists_prop]
    constructor
    · intro hx
      obtain ⟨hxM, hxV, i, hi, hxA⟩ := hbase x hx
      exact ⟨i, hi, ⟨hxM, hxV⟩, hxA⟩
    · rintro ⟨i, hi, ⟨hxM, hxV⟩, hxA⟩
      exact hre x hxM hxV i hi hxA
  refine ⟨heq, ?_⟩
  rw [heq]
  exact hI.isClosed_biUnion fun i hi => (hM.inter hV).inter (hA i hi)

section Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem LocalChartFamilyWithEdgeFamilyOn.isClosed_edgeOriginalDomain
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) {i : X} (hi : i ∈ F.edgeB.centres) (a c : ℝ) :
    IsClosed {p : X | dist p i ≤ c * ρ i ∧ |F.edgeB.coord i p| ≤ a ∧
      F.edgeB.smoothing p / ρ p ≤ a} := by
  have hc0 : 0 ≤ max (1 + σc) 0 / ρ i := div_nonneg (le_max_right _ _) (hρ i).le
  have hL : LipschitzWith (Real.toNNReal (max (1 + σc) 0 / ρ i)) (F.edgeB.coord i) :=
    LipschitzWith.of_dist_le_mul fun y z => by
      rw [Real.coe_toNNReal _ hc0, Real.dist_eq]
      exact F.edgeB.coord_lipschitz hi y z
  have hη : Continuous (F.edgeB.coord i) := hL.continuous
  have ht : Continuous fun p => F.edgeB.smoothing p / ρ p :=
    F.edgeB.lipschitz_smoothing.continuous.div F.lipschitz_scale.continuous fun p => (hρ p).ne'
  refine (isClosed_le (continuous_id.dist continuous_const) continuous_const).inter
    ((isClosed_le (continuous_abs.comp hη) continuous_const).inter
      (isClosed_le ht continuous_const))

end Generic

section Carrier

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.original_replacement {Δ : ℝ} (hΔ : 2 ≤ Δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier)
      (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤)),
      (∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
        (pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v) →
    ∀ (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ},
      (∀ p, 0 < distanceToBoundary W g p →
        n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
          (distanceToBoundary W g p).toReal / ρ p) →
    ∀ {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ},
      0 ≤ Λ → μ ≤ 1 / 10 ^ 8 → τ ≤ 1 / 10 ^ 8 → σc ≤ 1 / 1000 → 1140 * Δ ≤ 35 * n →
      1000 * Δ ≤ T → 0 ≤ σs → σs ≤ 1 / 100 → b < 1 / 1000000 → s < 1 / 1000000 →
      β 2 < 1 / 1000000 →
      σ⁻¹ ≤ Lmax → b ≤ η → 3 * b ≤ σ → b * (2 * (20 * Δ + 1)) ≤ 1 →
      1000000 * Δ * Λ < 1 / 100000 → μ * Δ < 1 / 10000 →
    ∀ (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3),
    letI := inducedMetricSpace ĝ
    ∀ [CompleteSpace (W.pieceInterior ⊤)]
      (F : BoundaryLocalChartFamilyWithZeroSublevelTypes (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
        (fun x => ρ x) (fun x => hρ x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} oM),
      ∀ i : W.pieceInterior ⊤, i ∈ F.edgeB.centres →
      ∀ q : W.pieceInterior ⊤, dist q i < 100 * Δ * ρ i →
        |F.edgeB.coord i q| ≤ 401 / 100 * Δ →
        F.edgeB.smoothing q / ρ q ≤ 401 / 100 * Δ →
        ENNReal.ofReal 35 ≤ distanceToBoundary W g q →
        (letI := F.instMetricN; letI := F.instChartedN; letI := F.instMetricC
          ∀ z (hz : z ∈ F.zero.centres), 38 / 100 * (F.zero.zero z hz).radius ≤ dist q z) →
        (∀ k (hk : k ∈ F.slim.centres), dist q k < 9 * Δ * ρ k →
          10 * Δ ≤ |(F.slim.centre k hk).coord q|) →
        ∃ j ∈ F.edgeB.centres, q ∈ ball j (100 * Δ * ρ j) ∧
          |F.edgeB.coord j q| < 2 * Δ ∧ F.edgeB.cutoff j q = 1 := by
  obtain ⟨σ, hσ, hσ1, η, hη, hR⟩ := Collapse.BoundaryLocalChartFamilyWithZeroSublevelTypes.strict_replacement hΔ
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro W _ g ĝ hle ρ hρ n hbcp Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2 hσL hbη h3b hbH hLΛ hμΔ oM
  let _ : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro _ F i hi q hq hηq htq hq35 hZ hS
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  obtain ⟨hERR, hFM⟩ := F.toLocalChartFamilyWithEdgeFamilyOn.trivialChain_err_fm hΔ0
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨j, hj, hηj, hζj, -, -⟩ := hR W g ĝ hle ρ hρ hbcp (c₃ := 1) hΛ hμ hτ hσc hn hT hσs
    hσs1 hb hs hβ2 (by linarith only [hΔ]) hσL hbη h3b hbH hLΛ hμΔ oM F
    (fun (x j : W.pieceInterior ⊤) => (ρ j * (F.edgeB.coord j x * F.edgeB.cutoff j x),
      ρ j * F.edgeB.cutoff j x)) id
    (fun (j : W.pieceInterior ⊤) (y : W.pieceInterior ⊤ → ℝ × ℝ) => (y j).1)
    (fun (j : W.pieceInterior ⊤) (y : W.pieceInterior ⊤ → ℝ × ℝ) => (y j).2) hERR hFM i hi q hq
    hηq htq hq35 hZ hS
  have hne : F.edgeB.cutoff j q ≠ 0 := by rw [hζj]; norm_num
  obtain ⟨-, hball, -, -⟩ := F.edgeB.mem_of_cutoff_ne_zero hΔ0 hne
  have hrj := hρ j
  refine ⟨j, hj, ?_, hηj, hζj⟩
  have h := (inv_mul_lt_iff₀ hrj).mp hball
  rw [mem_ball]
  linarith only [h, mul_pos hΔ0 hrj]

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.isCompact_edgePiece_localized {Δ : ℝ} (hΔ : 2 ≤ Δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier)
      (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤)),
      (∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
        (pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v) →
    ∀ (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ},
      (∀ p, 0 < distanceToBoundary W g p →
        n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
          (distanceToBoundary W g p).toReal / ρ p) →
    ∀ {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ},
      0 ≤ Λ → μ ≤ 1 / 10 ^ 8 → τ ≤ 1 / 10 ^ 8 → σc ≤ 1 / 1000 → 1140 * Δ ≤ 35 * n →
      1000 * Δ ≤ T → 0 ≤ σs → σs ≤ 1 / 100 → b < 1 / 1000000 → s < 1 / 1000000 →
      β 2 < 1 / 1000000 →
      σ⁻¹ ≤ Lmax → b ≤ η → 3 * b ≤ σ → b * (2 * (20 * Δ + 1)) ≤ 1 →
      1000000 * Δ * Λ < 1 / 100000 → μ * Δ < 1 / 10000 →
    ∀ (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3),
    letI := inducedMetricSpace ĝ
    ∀ [CompleteSpace (W.pieceInterior ⊤)]
      (F : BoundaryLocalChartFamilyWithZeroSublevelTypes (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
        (fun x => ρ x) (fun x => hρ x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} oM)
      (M₂ Vt P : Set (W.pieceInterior ⊤)), IsClosed M₂ → IsClosed Vt →
      (∀ q ∈ M₂, ENNReal.ofReal 35 ≤ distanceToBoundary W g q ∧
        (letI := F.instMetricN; letI := F.instChartedN; letI := F.instMetricC
          ∀ z (hz : z ∈ F.zero.centres), 38 / 100 * (F.zero.zero z hz).radius ≤ dist q z) ∧
        (∀ k (hk : k ∈ F.slim.centres), dist q k < 9 * Δ * ρ k →
          10 * Δ ≤ |(F.slim.centre k hk).coord q|)) →
      (∀ x ∈ P, x ∈ M₂ ∧ x ∈ Vt ∧ ∃ i ∈ F.edgeB.centres, dist x i < 100 * Δ * ρ i ∧
        |F.edgeB.coord i x| < 401 / 100 * Δ ∧ F.edgeB.smoothing x / ρ x < 401 / 100 * Δ) →
      (∀ x ∈ M₂, x ∈ Vt → ∀ j ∈ F.edgeB.centres, dist x j < 100 * Δ * ρ j →
        |F.edgeB.coord j x| ≤ 7 / 2 * Δ → F.edgeB.smoothing x / ρ x < 5 * Δ → x ∈ P) →
      P = ⋃ i ∈ F.edgeB.centres, M₂ ∩ Vt ∩ {p | dist p i ≤ 6 * Δ * ρ i ∧
          |F.edgeB.coord i p| ≤ 401 / 100 * Δ ∧
            F.edgeB.smoothing p / ρ p ≤ 401 / 100 * Δ} ∧
        IsClosed P ∧ IsCompact P := by
  obtain ⟨σ, hσ, hσ1, η, hη, hR⟩ := Collapse.BoundaryLocalChartFamilyWithZeroSublevelTypes.original_replacement hΔ
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro W _ g ĝ hle ρ hρ n hbcp Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2 hσL hbη h3b hbH hLΛ hμΔ oM
  let _ : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro _ F M₂ Vt P hM hV hM₂ hloc hentry
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8 := by linarith only [hLΛ]
  have hbase : ∀ x ∈ P, x ∈ M₂ ∧ x ∈ Vt ∧ ∃ i ∈ F.edgeB.centres,
      x ∈ {p | dist p i ≤ 6 * Δ * ρ i ∧ |F.edgeB.coord i p| ≤ 401 / 100 * Δ ∧
        F.edgeB.smoothing p / ρ p ≤ 401 / 100 * Δ} := by
    intro x hx
    obtain ⟨hxM, hxV, i, hi, hxi, hηi, hti⟩ := hloc x hx
    have henc := (F.toLocalChartFamilyWithEdgeFamilyOn.edgeB_enclosure hΔ0 hμ hτ hlam hi (a := 401 / 100)
      (by norm_num) (by norm_num) (mem_ball.mpr hxi) hηi.le hti.le).2 (by norm_num)
    exact ⟨hxM, hxV, i, hi, henc.le, hηi.le, hti.le⟩
  have hre : ∀ x ∈ M₂, x ∈ Vt → ∀ i ∈ F.edgeB.centres,
      x ∈ {p | dist p i ≤ 6 * Δ * ρ i ∧ |F.edgeB.coord i p| ≤ 401 / 100 * Δ ∧
        F.edgeB.smoothing p / ρ p ≤ 401 / 100 * Δ} → x ∈ P := by
    rintro x hxM hxV i hi ⟨hxi, hηi, hti⟩
    have hri := hρ i
    have hxi' : dist x i < 100 * Δ * ρ i := by linarith only [hxi, mul_pos hΔ0 hri]
    obtain ⟨h35, hZ, hS⟩ := hM₂ x hxM
    obtain ⟨j, hj, hxj, hηj, -⟩ := hR W g ĝ hle ρ hρ hbcp hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2
      hσL hbη h3b hbH hLΛ hμΔ oM F i hi x hxi' hηi hti h35 hZ hS
    exact hentry x hxM hxV j hj hxj (by linarith only [hηj, hΔ0]) (by linarith only [hti, hΔ0])
  obtain ⟨heq, hcl⟩ := isClosed_of_finite_cover F.edgeB.finite_centres hM hV
    (fun i hi => F.toLocalChartFamilyWithEdgeFamilyOn.isClosed_edgeOriginalDomain hi _ _) hbase hre
  refine ⟨heq, hcl, ?_⟩
  have hK := DifferentialGeometry.Geometry.Boundary.isCompact_le_distanceToBoundary W g (by norm_num : (0 : ℝ) < 35)
  exact hK.of_isClosed_subset hcl fun x hx => (hM₂ x (hloc x hx).1).1

end Carrier

end DifferentialGeometry.Geometry.Collapse
