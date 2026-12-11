module

public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CarrierMetricSelectedZeroFamilies
public import DifferentialGeometry.Topology.Manifold.Orientation.PartialDiffeomorphism
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ZeroModel.FiniteZeroModelClassification
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactnessData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusRefibration
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SublevelTypesCore
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric Function Manifold
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteZeroCore

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.Manifold

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem exists_compactNonnegativeType_of_diffeomorph
    {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M] [ConnectedSpace M]
    (oM : ManifoldOrientation I3 M 3)
    {Nc : Type} [TopologicalSpace Nc] [T2Space Nc] [CompactSpace Nc] [ChartedSpace E3 Nc]
    [IsManifold I3 ∞ Nc] (Φ : Diffeomorph I3 I3 M Nc ∞) {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (G : ContMDiffRiemannianMetric I3 n E3 (TangentSpace I3 : Nc → Type _))
    (hG : ∀ (x : Nc) (u₁ u₂ : TangentSpace I3 x), 0 ≤ G.sectionalCurvature x u₁ u₂) :
    ∃ P : ConnectedClosedOrientedManifold.{0} 3, Collapse.IsCompactNonnegativeType P ∧
      ∃ Φ' : Diffeomorph I3 I3 M P.Carrier ∞, Φ'.preservesOrientation oM P.orientation := by
  obtain ⟨O, hO⟩ := exists_manifoldOrientation_diffeomorph_map Φ oM
  have instConn_LPA02b : ConnectedSpace Nc := Φ.toHomeomorph.connectedSpace_iff.mp inferInstance
  let P : ConnectedClosedOrientedManifold.{0} 3 := { Carrier := Nc, orientation := O }
  refine ⟨P, isCompactNonnegativeType_of_finite_metric P hn G hG, Φ, fun x => ?_⟩
  change _ = O.orientation (Φ x)
  have hOrientation := (congrFun hO (Φ x)).symm
  rw [Φ.symm_apply_apply] at hOrientation
  exact hOrientation

theorem selected_sublevel_types_withCarrier
    {β : ℕ → ℝ} (hβ : 0 < β 1) (hβone : β 1 < 1) {ζ : ℝ} (hβζ : β 1 < ζ) (hζone : ζ < 1) :
    ∃ ε δ' Λ' : ℝ, 0 < ε ∧ ε < 1 / 4 ∧ 0 < δ' ∧ 0 < Λ' ∧
    ∀ T : ℝ, 0 < T → 20 * Λ' ≤ T → ∀ e : ℝ, 0 < e → e < 1 / 40 →
    ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
      [∀ i, IsManifold I3 ∞ (X i)] [∀ i, CompactSpace (X i)]
      (g : ∀ i, SmoothRiemannianMetric I3 (X i))
      (_ : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
      (α : ℕ → ℝ), Tendsto α atTop atTop →
      (∀ i (p : X i), ENNReal.ofReal (α i * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
        CurvatureRadius.curvatureRadius (g i) p) →
    ∀ (K : ℕ), 10 ≤ K → ∀ (A : ℝ → ℝ → ℝ),
      (∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) →
      (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
        ∀ C, 0 < C → C < α i → ∀ k ≤ K,
        ∀ y ∈ riemannianBallOf (g i) p (C * Comparison.Volume.firstVolumeScale (g i) p v),
          curvatureDerivativeNorm (g i) k y ≤
            A C v * (Comparison.Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
    ∀ oX : ∀ i, ManifoldOrientation (𝓡 3) (X i) 3,
    ∀ (Λ w : ℝ), 0 < Λ → 0 < w → w < 4 * Real.pi / 3 →
    ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ᶠ i in atTop,
      ∀ (ρ : X i → ℝ) (hρ : ∀ p, 0 < ρ p), Continuous ρ →
        (∀ p, ρ p ≤ 2 * Comparison.Volume.firstVolumeScale (g i) p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) →
      ∃ (N C : X i → Type) (_ : ∀ b, MetricSpace (N b)) (_ : ∀ b, ChartedSpace E3 (N b))
        (_ : ∀ b, IsManifold I3 ∞ (N b)) (_ : ∀ b, MetricSpace (C b)) (o : ∀ b, C b),
        ∃ Z : Collapse.ZeroModelFamily I3 (X i) (g i) ρ hρ β N C o δ ε e T V,
          ∀ c (hc : c ∈ Z.centres), ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2,
            Collapse.CompactModelSublevel (oX i) (N (Z.zero c hc).model) {x | (Z.zero c hc).radial x ≤ ρ'} ∨
            Collapse.PointSoulCoreSublevel (N (Z.zero c hc).model) {x | (Z.zero c hc).radial x ≤ ρ'} ∨
            Collapse.CircleSoulCoreSublevel (N (Z.zero c hc).model) {x | (Z.zero c hc).radial x ≤ ρ'} ∨
            Collapse.ProjectiveSoulCoreSublevel (N (Z.zero c hc).model) {x | (Z.zero c hc).radial x ≤ ρ'} ∨
            Collapse.KleinSoulCoreSublevel (N (Z.zero c hc).model) {x | (Z.zero c hc).radial x ≤ ρ'} := by
  have hLFR54 := ZeroModel.finite_zero_model_classification.{0, 0, 0, 0, 0, 0, 0, 0, 0}
  obtain ⟨ε, δ', Λ', hε, hε4, hδ', hΛ', h⟩ :=
    Collapse.exists_uniform_zeroModelFamily_with_carrierMetric hβ hβone hβζ hζone
  refine ⟨ε, δ', Λ', hε, hε4, hδ', hΛ', ?_⟩
  intro T hT hTΛ e he he1 X mX _ _ _ g hmetric α hα hstand K hK A hA hder oX Λ w hΛ hw hwc
  obtain ⟨V₀, hTV, δ₀, hδ0, hδδ', hW⟩ := h T hT hTΛ e he he1 X g hmetric α hα hstand K hK A hA
    hder Λ w hΛ hw hwc
  refine ⟨V₀, hTV, δ₀, hδ0, hδδ', ?_⟩
  filter_upwards [hW] with i hi ρ hρ hρc hρw
  obtain ⟨N, C, mN, cN, hMN, mC, o, u, hmodels, Z, hcore, -⟩ := hi ρ hρ hρc hρw
  refine ⟨N, C, mN, cN, hMN, mC, o, Z, fun c hc ρ' hρ' => ?_⟩
  obtain ⟨T₀, hT₀, Ψ, hΨs, hΨi⟩ := hcore c hc ρ' hρ'
  obtain ⟨hpN, -, -, -, hcases, -⟩ := hmodels (Z.zero c hc).model
  have h1 : (1 : ℝ) ∈ Icc (1 / 5 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hballT := (Z.zero c hc).modelChart_target 1 h1
  rcases hcases with ⟨hcpt, hu, Gc, hGc⟩ | ⟨F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, hF3, hu⟩ |
      ⟨F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, hF2, hu⟩ |
      ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, hF1, hu, nB,
        hnB, kB, hkB⟩
  · left
    obtain ⟨hlip, -, -, -, -, -, hc0, -⟩ := (Z.zero c hc).radial_spec
    have hηc : Continuous (Z.zero c hc).radial :=
      @LipschitzWith.continuous (X i) ℝ ((mX i).rescale ((Z.zero c hc).radius)⁻¹
        (inv_pos.mpr (Z.zero c hc).radius_pos)).toPseudoEMetricSpace _ _ _ hlip
    have hAcl : IsClosed {x | (Z.zero c hc).radial x ≤ ρ'} := isClosed_le hηc continuous_const
    have huniv : Ψ '' {x | (Z.zero c hc).radial x ≤ ρ'} = univ := by
      rw [hΨi]
      exact eq_univ_of_forall fun y => by
        change u (Z.zero c hc).model y ≤ T₀
        rw [hu y]
        exact hT₀.le
    have hsrc : Ψ.source = {x | (Z.zero c hc).radial x ≤ ρ'} := by
      refine Subset.antisymm (fun x hx => ?_) hΨs
      have hy : Ψ x ∈ Ψ '' {x | (Z.zero c hc).radial x ≤ ρ'} := by
        rw [huniv]
        exact mem_univ _
      obtain ⟨a, ha, hax⟩ := hy
      have hax' := Ψ.toPartialEquiv.injOn (hΨs ha) hx hax
      rw [← hax']
      exact ha
    have hne : ({x | (Z.zero c hc).radial x ≤ ρ'} : Set (X i)).Nonempty :=
      ⟨(Z.zero c hc).center, by
        change (Z.zero c hc).radial (Z.zero c hc).center ≤ ρ'
        rw [hc0]
        linarith [hρ'.1]⟩
    have instConn_LPA02 : ConnectedSpace (X i) :=
      connectedSpace_of_aligned_metric (g i) (hmetric i) (Z.zero c hc).center
    have hunivA : {x | (Z.zero c hc).radial x ≤ ρ'} = univ :=
      IsClopen.eq_univ ⟨hAcl, hsrc ▸ Ψ.open_source⟩ hne
    have htgt : Ψ.target = univ := by
      rw [← Ψ.toPartialEquiv.image_source_eq_target]
      rw [hsrc, huniv]
    have instCpt_LPA02b : CompactSpace (N (Z.zero c hc).model) := hcpt
    let Φ := Manifold.globalDiffeomorphOfUniv Ψ
      (hsrc.trans hunivA) htgt
    exact ⟨hunivA, hcpt, ⟨Φ⟩, exists_compactNonnegativeType_of_diffeomorph (oX i) Φ
      (by exact_mod_cast (show 2 ≤ K - 1 by omega)) Gc hGc⟩
  · right; left
    have hd : Module.finrank ℝ ((Fin 0 → ℝ) × F) = 2 + 1 := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, hF3]
    have hΨi' : Ψ '' {x | (Z.zero c hc).radial x ≤ ρ'} = {y | ‖(D.symm y).2‖ ≤ T₀} := by
      rw [hΨi]
      ext y
      simp only [mem_ofPred_eq, hu]
    obtain ⟨Φ, hΦ1, hΦ2⟩ := hLFR54.1 (B := Fin 0 → ℝ) hd (Module.finrank_fin_fun ℝ) D T₀ hT₀
    exact ⟨F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, hd, T₀, hT₀, Ψ, hΨs, hΨi', Φ, hΦ1,
      hΦ2⟩
  · right; right; left
    have hd : Module.finrank ℝ (ℝ × F) = 2 + 1 := finrank_real_prod_eq_three hF2
    have hΨi' : Ψ '' {x | (Z.zero c hc).radial x ≤ ρ'} = {y | ‖(D.symm y).2‖ ≤ T₀} := by
      rw [hΨi]
      ext y
      simp only [mem_ofPred_eq, hu]
    obtain ⟨oV⟩ := DifferentialGeometry.Topology.Manifold.nonempty_smoothOrientation_of_ball_chart (oX i)
      ((Z.zero c hc).modelChart 1 h1) hballT D
    obtain ⟨Φ, hΦ⟩ := hLFR54.2.1 hF2 oV D T₀ hT₀
    exact ⟨F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, hd, T₀, hT₀, Ψ, hΨs, hΨi', Φ, hΦ⟩
  · right; right; right
    have hd : Module.finrank ℝ (E2 × F) = 2 + 1 := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, hF1]
    have hΨi' : Ψ '' {x | (Z.zero c hc).radial x ≤ ρ'} = {y | ‖(D.symm y).2‖ ≤ T₀} := by
      rw [hΨi]
      ext y
      simp only [mem_ofPred_eq, hu]
    obtain ⟨oN⟩ := DifferentialGeometry.Topology.Manifold.nonempty_smoothOrientation_of_ball_chart (oX i)
      ((Z.zero c hc).modelChart 1 h1) hballT D
    have instP_LPA02 : ProperSpace (N (Z.zero c hc).model) := hpN
    rcases hLFR54.2.2.1 hd oN hnB kB hkB D (Z.one_end c hc) T₀ hT₀ with
      ⟨cb, f, hf1, hf2, hf3⟩ | ⟨Φ, hΦ⟩
    · left
      exact ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, hd, T₀,
        hT₀, Ψ, hΨs, hΨi', cb, f, hf1, hf2, hf3⟩
    · right
      exact ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V', j1, j2, j3, j4, j5, j6, j7, D, hd, T₀,
        hT₀, Ψ, hΨs, hΨi', Φ, hΦ⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteZeroCore
