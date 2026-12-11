module

public import DifferentialGeometry.Analysis.Order.MonotoneBound
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottIsometryTransport
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeComparisonList
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimRaw
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeRawAlignmentApplications

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Actual

universe u

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ}
  {U₁ U₂ : Set X}

def edgeGraphChartCoordinate (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) {j : X}
    (hj : j ∈ F.centres) (x : X) : ℝ :=
  let C := F.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  letI : CompleteSpace X :=
    (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  letI := C.instY
  (C.split.toFun x).fst

open Classical in
def edgeGraphCoordinate (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) (j x : X) : ℝ :=
  if hj : j ∈ F.centres then edgeGraphChartCoordinate F hj x else 0

theorem edgeGraphCoordinate_eq_edgeGraphChartCoordinate (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) {j : X}
    (hj : j ∈ F.centres) (x : X) : edgeGraphCoordinate F j x = edgeGraphChartCoordinate F hj x := by
  unfold edgeGraphCoordinate
  rw [dite_eq_left hj]

theorem exists_kleinerLottApprox_edgeGraphCoordinate (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂)
    {j : X} (hj : j ∈ F.centres) :
    ∃ (Y : Type) (mY : MetricSpace Y), letI := mY
      ∃ q : Y, ∃ f : @KleinerLottApprox X (WithLp 2 (ℝ × Y))
          (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ j (WithLp.toLp 2 ((0 : ℝ), q)) b,
        ∀ x, (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ _ _ _
          f x).fst = edgeGraphCoordinate F j x := by
  have hcen := F.chart_center j hj
  have hraw : ∀ x, edgeGraphCoordinate F j x = edgeGraphChartCoordinate F hj x := edgeGraphCoordinate_eq_edgeGraphChartCoordinate F hj
  let C := F.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X :=
    (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hcen' : C.center = j := hcen
  let _ := C.instY
  obtain ⟨f, hf⟩ := KleinerLottApprox.exists_of_basepoint_eq hcen' C.split
  refine ⟨C.Y, C.instY, C.q, f, fun x => ?_⟩
  rw [hraw, hf]
  rfl

theorem edgeGraphCoordinate_self (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) (j : X) :
    edgeGraphCoordinate F j j = 0 := by
  by_cases hj : j ∈ F.centres
  · obtain ⟨Y, mY, q, f, hf⟩ := exists_kleinerLottApprox_edgeGraphCoordinate F hj
    rw [← hf j, @KleinerLottApprox.basepoint X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ j
      _ b f]
    rfl
  · unfold edgeGraphCoordinate
    rw [dite_eq_right hj]

theorem self (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) (i x : X) :
    ρ i / ρ i * edgeGraphCoordinate F i x - 1 * edgeGraphCoordinate F i x - ρ i / ρ i * edgeGraphCoordinate F i i = 0 := by
  rw [div_self (hρ i).ne', edgeGraphCoordinate_self]
  ring

theorem exists_kleinerLottApprox_reference_tests (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂)
    {δ : ℝ} (hΔ : 1 ≤ Δ) (hb : b ≤ min (1 / (1000 * (1000000 * Δ))) (δ / 100)) {i : X}
    (hi : i ∈ F.centres) :
    ∃ (Y : Type) (mY : MetricSpace Y), letI := mY
      ∃ q : Y, ∃ f : @KleinerLottApprox X (WithLp 2 (ℝ × Y))
          (mX.rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))) _ i (WithLp.toLp 2 ((0 : ℝ), q)) b,
        let u := @KleinerLottApprox.toFun X _ (mX.rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))) _ _ _ _ f
        (∀ x, (u x).fst = edgeGraphCoordinate F i x) ∧ 100 * (1000000 * Δ) ≤ b⁻¹ ∧
          (∀ x ∈ ball i (100 * (1000000 * Δ) * ρ i), ∀ x' ∈ ball i (100 * (1000000 * Δ) * ρ i),
            |dist (u x) (u x') - (ρ i)⁻¹ * dist x x'| ≤ δ) ∧
          ∀ y, dist y (u i) < 20 * (1000000 * Δ) →
            ∃ x ∈ ball i (21 * (1000000 * Δ) * ρ i), dist y (u x) < δ := by
  obtain ⟨Y, mY, q, f, hf⟩ := exists_kleinerLottApprox_edgeGraphCoordinate F hi
  have hri := hρ i
  obtain ⟨h1, h2, h3⟩ := @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.distortion_and_coverage_on_ball X Y
    (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) _ i q b δ (1000000 * Δ) (by linarith) f hb
  have hball : ∀ r : ℝ, ∀ x, x ∈ ball i (r * ρ i) ↔
      x ∈ @ball X (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)).toPseudoMetricSpace i r := by
    intro r x
    change dist x i < r * ρ i ↔ (ρ i)⁻¹ * dist x i < r
    rw [inv_mul_lt_iff₀ hri, mul_comm]
  refine ⟨Y, mY, q, f, hf, h1, fun x hx x' hx' => h2 x ((hball _ x).mp hx) x'
    ((hball _ x').mp hx'), fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := h3 y hy
  exact ⟨x, (hball _ x).mpr hx, hxy⟩

end Actual

section Row

theorem raw_alignment_edge {Δ β₂ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 → ∀ i ∈ L.edgeB.centres,
          (∀ j ∈ edgeComparisonList L i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (600 * Δ * ρ i),
              |ρ j / ρ i * edgeGraphCoordinate L.edgeB j x - a * edgeGraphCoordinate L.edgeB i x -
                ρ j / ρ i * edgeGraphCoordinate L.edgeB j i| < E) ∧
          (∀ j ∈ slimComparisonList L i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (600 * Δ * ρ i),
              |ρ j / ρ i * slimRaw L.slim j x - a * edgeGraphCoordinate L.edgeB i x -
                ρ j / ρ i * slimRaw L.slim j i| < E) := by
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  set H : ℝ := 600 * Δ with hH
  set t : ℝ := min (E / 100) (1 / (2 * (H + 1))) with ht
  obtain ⟨ht0, ht1, ha, ha2, htE⟩ := rawAlignment_parameters hΔ hE hH ht
  obtain ⟨σ, hσ, hσ1, hprop⟩ :=
    exists_sign_raw_alignment_real_complete ht0 ht1 hβ₂ (by linarith only [hβ₂1]) ha ha2
  obtain ⟨η, hη, hal⟩ := hprop (1000000 * Δ) (by positivity)
  have hH1 : 0 < 1 / (2 * (H + 1)) := by positivity
  refine ⟨σ⁻¹, min η (min (σ / 3) (min (1 / (2 * (H + 1))) (1 / 10000000))), inv_pos.mpr hσ,
    lt_min hη (lt_min (by positivity) (lt_min hH1 (by norm_num))), ?_⟩
  intro X mX _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂ L hb hs hβ1 hLc hΛ hLΛ
    hμ hτ i hi
  have hri := hρ i
  have hbη : b ≤ η := hb.trans (min_le_left _ _)
  have hbσ : 3 * b ≤ σ := by
    have := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [this]
  have hbH0 : b ≤ 1 / (2 * (H + 1)) :=
    hb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbH : b * (2 * (H + 1)) ≤ 1 := by
    rw [le_div_iff₀ (by linarith only [hΔ0, hH])] at hbH0
    exact hbH0
  have hb6 : b < 1 / 1000000 := by
    have := hb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [this]
  have hβη : β 1 ≤ η := hβ1.trans (min_le_left _ _)
  have hsec := L.sectional_buffer σ⁻¹ (inv_pos.mpr hσ) hLc i
    (L.edgeB_centre_mem_U₁ hΔ0 hi)
  have hno : ¬ @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting.{0, 0} X (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) i 2 β₂ :=
    @DifferentialGeometry.Geometry.Metric.Approximation.not_hasEuclideanSplitting_two_of_isEdgePoint.{0, 0, 0} X
      (mX.rescale (ρ i)⁻¹ (inv_pos.mpr hri)) i Δ b s β₂ (L.edgeB.strong i hi) hb6 hs hβ₂1
  have hρL : LipschitzWith (Real.toNNReal Λ) ρ := L.lipschitz_scale
  have hc : ((Real.toNNReal Λ : NNReal) : ℝ) = Λ := Real.coe_toNNReal _ hΛ
  have hΔΛ0 : 0 ≤ Δ * Λ := mul_nonneg hΔ0.le hΛ
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith only [hLΛ]
  have hLΛ' : 1000000 * Δ * ((Real.toNNReal Λ : NNReal) : ℝ) < 1 / 100000 := by rwa [hc]
  obtain ⟨Bi, mBi, qi, ψ, hψx⟩ := exists_kleinerLottApprox_edgeGraphCoordinate L.edgeB hi
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨hjc, y, hy1, hy2⟩ := hj
    have h14 := (L.tsupport_edgeB_cutoff_subset hΛ hΔ0 hμ hτ hΔΛ hjc).1 hy1
    have hm : (closedBall j (15 * Δ * ρ j) ∩ ball i (20 * Δ * ρ i)).Nonempty := by
      refine ⟨y, _root_.Metric.closedBall_subset_closedBall ?_ h14, hy2⟩
      nlinarith only [hΔ0, hρ j]
    obtain ⟨h1, h2, h3, -⟩ := DifferentialGeometry.Geometry.Metric.edge_comparison_list_edge_bounds hρL hri (hρ j) hΔ hLΛ' hm
    have hd : dist i j ≤ 1000000 * Δ * ρ i := by
      nlinarith only [h1, h2, h3, hΔ0, hri, hρ j]
    obtain ⟨Aj, mAj, qj, φ, hφx⟩ := exists_kleinerLottApprox_edgeGraphCoordinate L.edgeB hjc
    obtain ⟨a, ha1, hlin⟩ := hal X g hmetric ρ hρ i j hsec hno (by linarith only [h1]) (by linarith only [h2]) hd
      Aj Bi qj qi hbη hbσ hbH φ ψ
    refine ⟨a, ha1, fun x hx => ?_⟩
    have hmain := hlin x hx
    rw [hψx, hφx, hφx] at hmain
    linarith only [hmain, htE]
  · obtain ⟨hjc, y, hy1, hy2⟩ := hj
    have hsl1 : tsupport (L.slim.cutoff j) ⊆ closedBall j ((910000 * Δ) * ρ j) := by
      rw [show (910000 * Δ) * ρ j = 91 / 100 * (10 ^ 6 * Δ) * ρ j by ring]
      exact L.slim.tsupport_cutoff_subset j
    have hm : (closedBall j ((910000 * Δ) * ρ j) ∩ ball i ((20 * Δ) * ρ i)).Nonempty :=
      ⟨y, hsl1 hy1, hy2⟩
    obtain ⟨h1, h2, h3, -⟩ := DifferentialGeometry.Geometry.Metric.support_meeting_sharp_bounds hρL hri (hρ j) (a := 20 * Δ)
      (c := 910000 * Δ) (by positivity) (by positivity) (by rw [hc]; nlinarith only [hLΛ])
      (by rw [hc]; nlinarith only [hLΛ]) hm
    have hd : dist i j ≤ 1000000 * Δ * ρ i := by
      nlinarith only [h1, h2, h3, hΔ0, hri, hρ j]
    let Sj := L.slim.centre j hjc
    let _ := Sj.instZ
    obtain ⟨a, ha1, hlin⟩ := hal X g hmetric ρ hρ i j hsec hno (by linarith only [h1]) (by linarith only [h2]) hd
      Sj.Z Bi Sj.z qi hβη hbσ hbH Sj.split ψ
    refine ⟨a, ha1, fun x hx => ?_⟩
    have hmain := hlin x hx
    rw [hψx] at hmain
    rw [slim_raw_of_mem L.slim hjc, slim_raw_of_mem L.slim hjc]
    exact lt_of_le_of_lt hmain (by linarith only [htE])

end Row

theorem increment {Δ β₂ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (hE : 0 < E) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ) (U₁ U₂ Ue₁ Ue₂ : Set X)
        (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 → ∀ i ∈ L.edgeB.centres,
          (∀ j ∈ edgeComparisonList L i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (600 * Δ * ρ i), ∀ y ∈ ball i (600 * Δ * ρ i),
              |ρ j / ρ i * (edgeGraphCoordinate L.edgeB j x - edgeGraphCoordinate L.edgeB j y) -
                a * (edgeGraphCoordinate L.edgeB i x - edgeGraphCoordinate L.edgeB i y)| < 2 * E) ∧
          (∀ j ∈ slimComparisonList L i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (600 * Δ * ρ i), ∀ y ∈ ball i (600 * Δ * ρ i),
              |ρ j / ρ i * (slimRaw L.slim j x - slimRaw L.slim j y) -
                a * (edgeGraphCoordinate L.edgeB i x - edgeGraphCoordinate L.edgeB i y)| < 2 * E) := by
  obtain ⟨Lc, η₀, hLc, hη₀, h⟩ := raw_alignment_edge hΔ hβ₂ hβ₂1 hE
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂ L hb hs hβ1 hLmax hΛ hLΛ
    hμ hτ i hi
  obtain ⟨he, hsl⟩ := h X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂ L hb hs hβ1 hLmax
    hΛ hLΛ hμ hτ i hi
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha, hER⟩ := he j hj
    exact ⟨a, ha, fun x hx y hy =>
      DifferentialGeometry.Analysis.Order.abs_increment_lt_of_affine (hER x hx) (hER y hy)⟩
  · obtain ⟨a, ha, hER⟩ := hsl j hj
    exact ⟨a, ha, fun x hx y hy =>
      DifferentialGeometry.Analysis.Order.abs_increment_lt_of_affine (hER x hx) (hER y hy)⟩

theorem edgeGraphCoordinate_self_increment {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ}
    {U₁ U₂ : Set X} (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) (i x y : X) :
    |ρ i / ρ i * (edgeGraphCoordinate F i x - edgeGraphCoordinate F i y) - 1 * (edgeGraphCoordinate F i x - edgeGraphCoordinate F i y)| = 0 := by
  have hx := self F i x
  have hy := self F i y
  have hsplit : ρ i / ρ i * (edgeGraphCoordinate F i x - edgeGraphCoordinate F i y) - 1 * (edgeGraphCoordinate F i x - edgeGraphCoordinate F i y) =
      (ρ i / ρ i * edgeGraphCoordinate F i x - 1 * edgeGraphCoordinate F i x - ρ i / ρ i * edgeGraphCoordinate F i i) -
        (ρ i / ρ i * edgeGraphCoordinate F i y - 1 * edgeGraphCoordinate F i y - ρ i / ρ i * edgeGraphCoordinate F i i) := by ring
  rw [hsplit, hx, hy, sub_zero, abs_zero]

end DifferentialGeometry.Geometry.Collapse
