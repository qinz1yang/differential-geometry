module

public import DifferentialGeometry.Analysis.InnerProductSpace.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.Basic
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottIsometryTransport
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightEdge
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanOne
public import DifferentialGeometry.Analysis.InnerProductSpace.Coisometry
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.AffineHeightDual
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeight
public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSupport
public import DifferentialGeometry.Geometry.Geodesic.MinimizingArm
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryHeightBudget
public import DifferentialGeometry.Geometry.Metric.Comparison.RiemannianLipschitzDerivative

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Normalized

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem differential_normalized_sign (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {Y : Type*} [MetricSpace Y] {p : M} {a₀ : Y} {β : ℝ}
    (ψ : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), a₀)) β) {a : ℝ} (ha : a = 1 ∨ a = -1)
    (φc : M → ℝ) (U : M → ℝ)
    {θ L r rx rfar sep γ E δN R : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hβ : β ≤ 1 / 10000)
    (hL : 2 ≤ L) (hLr : L + r + 1 ≤ β⁻¹ / 2) (hrx : r ≤ rx) (hfar : L + r + 1 ≤ rfar)
    (hsep : sep + 1 ≤ L) (hγ : 0 ≤ γ) (hE : 0 ≤ E) (hδN : 0 ≤ δN) (hR : 0 ≤ R)
    (hbud : δN + γ + R * (L + 1) + γ + 2 * E + 5 * β ≤ θ ^ 2 / 100000)
    (hraw : ∀ y, dist y p < L + r + 1 → |U y - a * (ψ.toFun y).fst| < E)
    (hdiff : ∀ x ∈ ball p rx, MDifferentiableAt I 𝓘(ℝ, ℝ) φc x)
    (htest : ∀ x ∈ ball p rx, ∀ z ∈ ball p rfar, sep < dist x z →
      ∀ w : TangentSpace I x, g.inner x w w = 1 →
      intrinsicGeodesic g hEnorm x w (dist x z) = z →
      |mvfderiv I φc x w - ((ψ.toFun z).fst - (ψ.toFun x).fst) / dist x z| < γ)
    (hnc : ∀ x ∈ ball p r, ∀ u : TangentSpace I x,
      |mvfderiv I φc x u| ≤ (1 + γ) * Real.sqrt (g.inner x u u))
    (hnU : ∀ x ∈ ball p r, ∀ u : TangentSpace I x,
      |mvfderiv I U x u| ≤ (1 + δN) * Real.sqrt (g.inner x u u))
    (htay : ∀ x ∈ ball p r, ∀ w : TangentSpace I x, g.inner x w w = 1 →
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ L + 1 →
      |mvfderiv I U x w - (U (intrinsicGeodesic g hEnorm x w ℓ) - U x) / ℓ| ≤ R * ℓ)
    (x : M) (hx : x ∈ ball p r) :
    ∃ θ' < θ, ∀ u : TangentSpace I x,
      |mvfderiv I U x u - a * mvfderiv I φc x u| ≤ θ' * Real.sqrt (g.inner x u u) := by
  obtain ⟨ψ', hψ'⟩ := DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.exists_finOne_split ψ
  set A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) with hAdef
  have hA := DifferentialGeometry.Analysis.sign_row_comp_adjoint ha
  let S : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)
  have hS : ∀ t : ℝ, S t = EuclideanSpace.single 0 t := fun t => by
    ext i
    simp [S]
  have hAS : ∀ t : ℝ, A (EuclideanSpace.single 0 t) 0 = a * t := fun t => by
    simp [hAdef]
  have hDφ : ∀ y ∈ ball p rx, ∀ u : TangentSpace I y,
      mvfderiv I (fun z => S (φc z)) y u = S (mvfderiv I φc y u) := fun y hy u =>
    DifferentialGeometry.Analysis.mvfderiv_clm_comp S (hdiff y hy) u
  have hrr : ∀ y ∈ ball p r, y ∈ ball p rx := fun y hy =>
    mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hrx)
  obtain ⟨θ', hθ', hle⟩ := differential_normalized g hEnorm ψ' A hA
    (fun z => S (φc z)) U hθ hθ1 hβ hL hLr hrx hfar hsep hγ hE hδN hR hbud
    (fun y hy => by rw [hψ' y, hAS]; exact hraw y hy)
    (fun x' hx' z hz hsep' w hw hgeo => by
      rw [hDφ x' hx' w, hS, hψ' z, hψ' x', DifferentialGeometry.Analysis.single_sub_smul,
        PiLp.norm_single, Real.norm_eq_abs]
      exact htest x' hx' z hz hsep' w hw hgeo)
    (fun y hy u => by
      rw [hDφ y (hrr y hy) u, hS, PiLp.norm_single, Real.norm_eq_abs]
      exact hnc y hy u)
    hnU htay x hx
  refine ⟨θ', hθ', fun u => ?_⟩
  have h := hle u
  rw [hDφ x (hrr x hx) u, hS, hAS] at h
  exact h

end Normalized

section EdgeTest

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ} {U₁ U₂ : Set X}

theorem EdgeFamilyOn.exists_split_test
    (E : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) {j : X}
    (hj : j ∈ E.centres) (hσc : 0 ≤ σc) :
    ∃ (Y : Type) (mY : MetricSpace Y), letI _y := mY
      ∃ q : Y, ∃ f : @KleinerLottApprox X (WithLp 2 (ℝ × Y))
          (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ j (WithLp.toLp 2 (0, q)) b,
        E.coordOfMem j hj j = 0 ∧
        (∀ x, dist x j < 100 * Δ * ρ j →
          |E.coordOfMem j hj x - (@KleinerLottApprox.toFun X _
            (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ _ _ _ f x).fst| < μ * Δ) ∧
        (∀ x y, |E.coordOfMem j hj x - E.coordOfMem j hj y| ≤
          (1 + σc) * ((ρ j)⁻¹ * dist x y)) ∧
        (∀ x, dist x j < 100 * Δ * ρ j →
          MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (E.coordOfMem j hj) x) ∧
        (let cE : X → ℝ := E.coordOfMem j hj;
          let hMc : CompleteSpace X := ‹CompleteSpace X›;
          letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j));
          letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j));
          letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
            Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric);
          letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
            radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j));
          letI : CompleteSpace X :=
            (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc;
          let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
            scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g;
          have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR :=
            isMetricNorm_of_riemannianBundle gR;
          ∀ x ∈ ball j (100 * Δ), ∀ x' ∈ ball j (1000 * Δ), 100 * Δ < dist x x' →
            ∀ w : TangentSpace 𝓘(ℝ, E3) x, gR.inner x w w = 1 →
            intrinsicGeodesic gR hnR x w (dist x x') = x' →
            |mvfderiv 𝓘(ℝ, E3) cE x w -
              ((@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ _ _ _
                  f x').fst -
                (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ _ _ _
                  f x).fst) / dist x x'| < σc) := by
  have hcen := E.chart_center j hj
  have hρj := hρ j
  let C := E.chart j hj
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
  refine ⟨C.Y, C.instY, C.q, f, ?_, fun x hx => ?_, fun x y => ?_, fun x hx => ?_, ?_⟩
  · change C.coord j = 0
    have h0 := C.coord_center
    rw [hcen'] at h0
    exact h0
  · rw [hf]
    change |C.coord x - (C.split.toFun x).fst| < μ * Δ
    refine C.value x ?_
    rw [hcen']
    change @dist X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toDist x j < 100 * Δ
    rw [MetricSpace.rescale_dist, inv_mul_lt_iff₀ hρj]
    linarith
  · have h := C.lipschitz.dist_le_mul x y
    rw [Real.coe_toNNReal _ (by linarith)] at h
    exact h
  · have hxd : x ∈ C.domain := by
      apply C.closedBall_subset_domain
      rw [hcen']
      change @dist X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toDist x j ≤ 100 * Δ
      rw [MetricSpace.rescale_dist, inv_mul_le_iff₀ hρj]
      linarith
    exact (C.contMDiffOn_coord.contMDiffAt (C.isOpen_domain.mem_nhds hxd)).mdifferentiableAt
      (by simp)
  · dsimp only
    intro x hx x' hx' hsep w hw hgeo
    have h := C.test x (by rw [hcen']; exact hx) x' (by rw [hcen']; exact hx') hsep w hw hgeo
    rw [hf]
    exact h

end EdgeTest

theorem edge_differential_of_split {θ ν Δ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hν : 0 < ν) (hν1 : ν < 1 / 1000000) (hΔ : 1 ≤ Δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X},
      LocalChartFamilyWithZeroModelsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V U₁ U₂ →
      ∀ (E : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc Ue₁ Ue₂),
      E.centres ⊆ U₁ → σ⁻¹ ≤ Lmax → 3 * b ≤ σ → b * (2 * (421 * Δ + 1)) ≤ 1 →
      b < 1 / 1000000 → s < 1 / 1000000 → μ * Δ ≤ θ / 4 → 0 ≤ σc → σc ≤ θ ^ 2 / 10000000 →
      b ≤ θ ^ 2 / 10000000 →
      ∀ (j : X) (hj : j ∈ E.centres) (Tm : Type) [MetricSpace Tm] (t₀ : Tm) {ε₁ : ℝ},
      ε₁ ≤ η →
      ∀ φ : @KleinerLottApprox X (WithLp 2 (ℝ × Tm)) (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ j
          (WithLp.toLp 2 (0, t₀)) ε₁,
      ∀ U : X → ℝ, (∀ y, (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)))
          _ _ _ _ φ y).fst = U y) →
      ∀ {δN : ℝ}, 0 ≤ δN → δN ≤ θ ^ 2 / 10000000 → ρ j * (400 * Δ + 1) ≤ θ ^ 2 / 10000000 →
      (∀ x, dist x j < 20 * Δ * ρ j → ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3) U x u| ≤ (1 + δN) * Real.sqrt
          ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).inner x u u)) →
      (let hMc : CompleteSpace X := ‹CompleteSpace X›;
        letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j));
        letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j));
        letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
          Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric);
        letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
          radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j));
        letI : CompleteSpace X :=
          (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc;
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
          scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g;
        have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR;
        ∀ x ∈ ball j (20 * Δ), ∀ w : TangentSpace 𝓘(ℝ, E3) x, gR.inner x w w = 1 →
          ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 400 * Δ + 1 → |mvfderiv 𝓘(ℝ, E3) U x w -
            (U (intrinsicGeodesic gR hnR x w ℓ) - U x) / ℓ| ≤ ρ j * ℓ) →
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
        (∀ y, dist y j < 20 * Δ * ρ j →
          |U y - a * (E.coordOfMem j hj y - E.coordOfMem j hj j)| < θ) ∧
        ∀ x, dist x j < 20 * Δ * ρ j → ∃ θ' < θ, ∀ u : TangentSpace 𝓘(ℝ, E3) x,
          |mvfderiv 𝓘(ℝ, E3) U x u - a * mvfderiv 𝓘(ℝ, E3) (E.coordOfMem j hj) x u| ≤
            θ' * Real.sqrt
              ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).inner x u u) := by
  set H : ℝ := 421 * Δ with hH
  have hH0 : 0 < H := by rw [hH]; linarith
  set τ' : ℝ := min (θ ^ 2 / 10000000000) (1 / (2 * (H + 1))) with hτdef
  have hτ : 0 < τ' := lt_min (by positivity) (by positivity)
  have hτθ : τ' ≤ θ ^ 2 / 10000000000 := min_le_left _ _
  have hτH : τ' ≤ 1 / (2 * (H + 1)) := min_le_right _ _
  have hτ1 : τ' < 1 := by
    have : 1 / (2 * (H + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have ha : 20 * τ' ≤ H + 1 := by linarith
  have ha2 : 2 * (H + 1) ≤ τ'⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hτ]
    rwa [one_div] at hτH
  have hθ2 : θ ^ 2 < θ := by nlinarith only [hθ, hθ1]
  have h20_100 : 20 * Δ ≤ 100 * Δ := by linarith only [hΔ]
  have h20_H : 20 * Δ ≤ H := by rw [hH]; linarith only [hΔ]
  have h420_H : 400 * Δ + 20 * Δ + 1 ≤ H := by rw [hH]; linarith only [hΔ]
  have h2L : 2 ≤ 400 * Δ := by linarith only [hΔ]
  have hfar : 400 * Δ + 20 * Δ + 1 ≤ 1000 * Δ := by linarith only [hΔ]
  have hsep : 100 * Δ + 1 ≤ 400 * Δ := by linarith only [hΔ]
  have h421pos : 0 < 2 * (421 * Δ + 1) := by linarith only [hΔ]
  have h50_100 : 50 * τ' < 100 * τ' := by linarith only [hτ]
  have hvalue : ∀ μ : ℝ, μ * Δ ≤ θ / 4 → 50 * τ' + μ * Δ ≤ θ := by
    intro μ hμ
    linarith only [hτθ, hμ, hθ2, hθ]
  have hquality : ∀ b : ℝ, b < 1 / 1000000 → b ≤ 1 / 10000 := by
    intro b hb
    linarith only [hb]
  have hlength : ∀ b : ℝ, 2 * (421 * Δ + 1) ≤ b⁻¹ →
      400 * Δ + 20 * Δ + 1 ≤ b⁻¹ / 2 := by
    intro b hb
    linarith only [hb, hΔ]
  have hbudget : ∀ σc δN R b : ℝ,
      δN ≤ θ ^ 2 / 10000000 → σc ≤ θ ^ 2 / 10000000 →
      R * (400 * Δ + 1) ≤ θ ^ 2 / 10000000 → b ≤ θ ^ 2 / 10000000 →
      δN + σc + R * (400 * Δ + 1) + σc + 2 * (100 * τ') + 5 * b ≤
        θ ^ 2 / 100000 := by
    intro σc δN R b hδN hσc hR hb
    linarith only [hδN, hσc, hR, hτθ, hb, sq_nonneg θ]
  obtain ⟨σ, hσ, hσ1, hk⟩ := exists_sign_raw_alignment_real_complete hτ hτ1 hν
    (by linarith) ha ha2
  obtain ⟨η, hη, hk⟩ := hk 0 le_rfl
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro X mX instC instM hXc instS g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V U₁ U₂ Ue₁ Ue₂ F E hEU hσL h3b hbH hb6 hs6 hμ hσc0 hσcθ hbθ j hj Tm _ t₀ ε₁ hε₁ φ U hU δN
    hδN0 hδN hρθ hnorm htay
  have hρj := hρ j
  have hjU : j ∈ U₁ := hEU hj
  obtain ⟨Y, mY, q, f, hc0, hval, hlipc, hdiffc, htestc⟩ := E.exists_split_test hj hσc0
  have hsec := F.sectional_buffer σ⁻¹ (inv_pos.mpr hσ) hσL j hjU
  have hno : ¬ @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting.{0, 0} X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) j 2 ν :=
    @DifferentialGeometry.Geometry.Metric.Approximation.not_hasEuclideanSplitting_two_of_isEdgePoint.{0, 0, 0} X
      (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) j Δ b s ν (E.strong j hj) hb6 hs6 hν1
  have hr1 : ρ j / ρ j = 1 := div_self hρj.ne'
  obtain ⟨a, ha, hlin⟩ := hk X g hmetric ρ hρ j j hsec hno (by rw [hr1]; norm_num)
    (by rw [hr1]; norm_num) (by rw [dist_self, zero_mul]) Tm Y t₀ q hε₁ h3b hbH φ f
  have hφj : (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) _ _ _ _
      φ j).fst = 0 := by
    rw [@KleinerLottApprox.basepoint X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) _ _ _ _ φ]
    rfl
  have hraw : ∀ y, dist y j < H * ρ j →
      |U y - a * (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) _ _ _ _
        f y).fst| ≤ 50 * τ' := by
    intro y hy
    have hmain := hlin y (by rw [mem_ball]; exact hy)
    rw [hr1, hφj, one_mul, mul_zero, sub_zero, hU y] at hmain
    exact hmain
  have ha1 : |a| = 1 := by rcases ha with rfl | rfl <;> norm_num
  refine ⟨a, ha, fun y hy => ?_, fun x hx => ?_⟩
  · have hv := hval y (lt_of_lt_of_le hy
      (mul_le_mul_of_nonneg_right h20_100 hρj.le))
    rw [hc0, sub_zero]
    set fy := (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) _ _ _ _
      f y).fst
    set cy := E.coordOfMem j hj y
    have hr := hraw y (lt_of_lt_of_le hy
      (mul_le_mul_of_nonneg_right h20_H hρj.le))
    have h2 : |a * (fy - cy)| < μ * Δ := by
      rw [abs_mul, ha1, one_mul, abs_sub_comm]
      exact hv
    have hsplit : U y - a * cy = (U y - a * fy) + a * (fy - cy) := by
      rw [mul_sub, sub_add_sub_cancel]
    calc |U y - a * cy| = |(U y - a * fy) + a * (fy - cy)| := by rw [hsplit]
      _ ≤ |U y - a * fy| + |a * (fy - cy)| := abs_add_le _ _
      _ < 50 * τ' + μ * Δ := add_lt_add_of_le_of_lt hr h2
      _ ≤ θ := hvalue μ hμ
  · have hbpos : 0 < b :=
      @KleinerLottApprox.error_pos X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) _ _ _ _ f
    have hxR : x ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace j
        (20 * Δ) := by
      change (ρ j)⁻¹ * dist x j < 20 * Δ
      rw [inv_mul_lt_iff₀ hρj, mul_comm]
      exact hx
    have hraw' : ∀ y, @dist X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toDist y j <
        400 * Δ + 20 * Δ + 1 →
        |U y - a * (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) _ _ _ _
          f y).fst| < 100 * τ' := by
      intro y hy
      change (ρ j)⁻¹ * dist y j < 400 * Δ + 20 * Δ + 1 at hy
      rw [inv_mul_lt_iff₀ hρj, mul_comm] at hy
      have h1 := hraw y (lt_of_lt_of_le hy
        (mul_le_mul_of_nonneg_right h420_H hρj.le))
      exact lt_of_le_of_lt h1 h50_100
    have hdiff' : ∀ y ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace j
        (100 * Δ), MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (E.coordOfMem j hj) y := by
      intro y hy
      change (ρ j)⁻¹ * dist y j < 100 * Δ at hy
      rw [inv_mul_lt_iff₀ hρj, mul_comm] at hy
      exact hdiffc y hy
    have hnc' : ∀ y ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace j
        (20 * Δ), ∀ u : TangentSpace 𝓘(ℝ, E3) y, |mvfderiv 𝓘(ℝ, E3) (E.coordOfMem j hj) y u| ≤
          (1 + σc) * Real.sqrt
            ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρj) 2) g).inner y u u) := by
      intro y hy u
      change (ρ j)⁻¹ * dist y j < 20 * Δ at hy
      rw [inv_mul_lt_iff₀ hρj, mul_comm] at hy
      have hyb : y ∈ ball j (100 * Δ * ρ j) := mem_ball.mpr
        (lt_of_lt_of_le hy (mul_le_mul_of_nonneg_right h20_100 hρj.le))
      have h := DifferentialGeometry.norm_mvfderiv_le_of_lipschitz_rescale g hmetric isOpen_ball hyb
        (hdiffc y (mem_ball.mp hyb)) (L := 1 + σc)
        (add_nonneg (by norm_num) hσc0) hρj
        (fun y' _ z' _ => by rw [Real.norm_eq_abs]; exact hlipc y' z') u
      rwa [Real.norm_eq_abs] at h
    have hnU' : ∀ y ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)).toPseudoMetricSpace j
        (20 * Δ), ∀ u : TangentSpace 𝓘(ℝ, E3) y, |mvfderiv 𝓘(ℝ, E3) U y u| ≤ (1 + δN) * Real.sqrt
          ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρj) 2) g).inner y u u) := by
      intro y hy u
      change (ρ j)⁻¹ * dist y j < 20 * Δ at hy
      rw [inv_mul_lt_iff₀ hρj, mul_comm] at hy
      exact hnorm y hy u
    have hbinv : 2 * (421 * Δ + 1) ≤ b⁻¹ := by
      rw [le_inv_comm₀ h421pos hbpos, ← one_div, le_div_iff₀ h421pos]
      exact hbH
    let _ := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr hρj)
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
      scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρj) 2) g
    have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
    exact @differential_normalized_sign E3 _ _ _ _ E3 _ 𝓘(ℝ, E3) _ X
      (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hρj)) instC instM instS
      (radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr hρj))
      (radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr hρj))
      ((mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr hρj)).mpr hXc)
      (Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hρj) 2) g).toContinuousRiemannianMetric))
      gR hnR Y mY j q b f a ha (E.coordOfMem j hj) U θ (400 * Δ) (20 * Δ) (100 * Δ) (1000 * Δ)
      (100 * Δ) σc (100 * τ') δN (ρ j) hθ hθ1 (hquality b hb6)
      h2L (hlength b hbinv) h20_100 hfar hsep hσc0
      (mul_nonneg (by norm_num) hτ.le) hδN0 hρj.le
      (hbudget σc δN (ρ j) b hδN hσcθ hρθ hbθ) hraw' hdiff' htestc hnc' hnU'
      htay x hxR

theorem edge_differential_inherited {θ ν Δ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hν : 0 < ν) (hν1 : ν < 1 / 1000000) (hΔ : 1 ≤ Δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ} {U₁ U₂ : Set X}
      (F : LocalChartFamilyWithZeroModelsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V
        U₁ U₂),
      σ⁻¹ ≤ Lmax → 3 * b ≤ σ → b * (2 * (421 * Δ + 1)) ≤ 1 →
      b < 1 / 1000000 → s < 1 / 1000000 → μ * Δ ≤ θ / 4 → 0 ≤ σc → σc ≤ θ ^ 2 / 10000000 →
      b ≤ θ ^ 2 / 10000000 →
      ∀ (j : X) (hj : j ∈ F.edge.centres) (Tm : Type) [MetricSpace Tm] (t₀ : Tm) {ε₁ : ℝ},
      ε₁ ≤ η →
      ∀ φ : @KleinerLottApprox X (WithLp 2 (ℝ × Tm)) (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ j
          (WithLp.toLp 2 (0, t₀)) ε₁,
      ∀ U : X → ℝ, (∀ y, (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j)))
          _ _ _ _ φ y).fst = U y) →
      ∀ {δN : ℝ}, 0 ≤ δN → δN ≤ θ ^ 2 / 10000000 → ρ j * (400 * Δ + 1) ≤ θ ^ 2 / 10000000 →
      (∀ x, dist x j < 20 * Δ * ρ j → ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3) U x u| ≤ (1 + δN) * Real.sqrt
          ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).inner x u u)) →
      (let hMc : CompleteSpace X := ‹CompleteSpace X›;
        letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j));
        letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j));
        letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
          Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric);
        letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
          radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j));
        letI : CompleteSpace X :=
          (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc;
        let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
          scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g;
        have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR;
        ∀ x ∈ ball j (20 * Δ), ∀ w : TangentSpace 𝓘(ℝ, E3) x, gR.inner x w w = 1 →
          ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 400 * Δ + 1 → |mvfderiv 𝓘(ℝ, E3) U x w -
            (U (intrinsicGeodesic gR hnR x w ℓ) - U x) / ℓ| ≤ ρ j * ℓ) →
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
        (∀ y, dist y j < 20 * Δ * ρ j →
          |U y - a * (F.edge.coordOfMem j hj y - F.edge.coordOfMem j hj j)| < θ) ∧
        ∀ x, dist x j < 20 * Δ * ρ j → ∃ θ' < θ, ∀ u : TangentSpace 𝓘(ℝ, E3) x,
          |mvfderiv 𝓘(ℝ, E3) U x u - a * mvfderiv 𝓘(ℝ, E3) (F.edge.coordOfMem j hj) x u| ≤
            θ' * Real.sqrt
              ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).inner x u u) := by
  obtain ⟨σ, hσ, hσ1, η, hη, h⟩ := edge_differential_of_split hθ hθ1 hν hν1 hΔ
  exact ⟨σ, hσ, hσ1, η, hη, fun F => h F F.edge F.edge.centres_subset⟩

end DifferentialGeometry.Geometry.Collapse
