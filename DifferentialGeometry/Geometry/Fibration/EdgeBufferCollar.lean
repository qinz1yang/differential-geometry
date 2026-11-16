module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeCollarConormApplications
public import DifferentialGeometry.Geometry.Fibration.GlobalBlockMap
public import DifferentialGeometry.Analysis.InnerProductSpace.Conorm

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem edgeRowHeight_eq_self {Y : Type*} {Δ : ℝ} (hΔ : 0 < Δ) {F ρ : Y → ℝ} {y : Y}
    (h : 2 * Δ ≤ F y / ρ y) : edgeRowHeight Δ F ρ y = F y / ρ y := by
  unfold edgeRowHeight
  have h2 : 2 ≤ F y / ρ y / Δ := by
    rw [le_div_iff₀ hΔ]
    linarith
  rw [edgeSublevelProfile_eq_self h2]
  field_simp

theorem edgeRowHeight_le_two {Y : Type*} {Δ : ℝ} (hΔ : 0 < Δ) {F ρ : Y → ℝ} {y : Y}
    (h : F y / ρ y ≤ 2 * Δ) : edgeRowHeight Δ F ρ y ≤ 2 * Δ := by
  unfold edgeRowHeight
  have h2 : F y / ρ y / Δ ≤ 2 := by
    rw [div_le_iff₀ hΔ]
    linarith
  have := edgeSublevelProfile_le_two h2
  nlinarith

theorem edgeRowHeight_eq_four_mul_iff {Y : Type*} {Δ : ℝ} (hΔ : 0 < Δ) {F ρ : Y → ℝ} {y : Y} :
    edgeRowHeight Δ F ρ y = 4 * Δ ↔ F y / ρ y = 4 * Δ := by
  constructor
  · intro h
    rcases le_total (F y / ρ y) (2 * Δ) with hl | hl
    · have := edgeRowHeight_le_two hΔ hl
      linarith
    · rwa [← edgeRowHeight_eq_self hΔ hl]
  · intro h
    rw [edgeRowHeight_eq_self hΔ (by linarith), h]

section Pairs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mvfderiv_edgeReferenceCoordinates_congr {f h h' : M → ℝ} {x : M}
    (hh : h =ᶠ[𝓝 x] h') :
    mvfderiv I (Comparison.Toponogov.edgeReferenceCoordinates ![f, h]) x =
      mvfderiv I (Comparison.Toponogov.edgeReferenceCoordinates ![f, h']) x := by
  have he : Comparison.Toponogov.edgeReferenceCoordinates ![f, h] =ᶠ[𝓝 x] Comparison.Toponogov.edgeReferenceCoordinates ![f, h'] := by
    filter_upwards [hh] with y hy
    unfold Comparison.Toponogov.edgeReferenceCoordinates
    congr 1
    funext i
    fin_cases i
    · rfl
    · exact hy
  unfold mvfderiv
  rw [he.mfderiv_eq, he.eq_of_nhds]
  rfl

end Pairs

theorem conorm_homotopy {T : Type*} (S : Set T) (a b : T → EuclideanSpace ℝ (Fin 2))
    {c ε τ : ℝ} (ha : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 → ∃ W ∈ S, c < inner ℝ (a W) ξ)
    (hab : ∀ W ∈ S, ‖b W - a W‖ ≤ ε) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (ξ : EuclideanSpace ℝ (Fin 2)) (hξ : ‖ξ‖ = 1) :
    ∃ W ∈ S, c - ε < inner ℝ ((1 - τ) • a W + τ • b W) ξ :=
  DifferentialGeometry.Analysis.conorm_homotopy S a b ha hab hτ0 hτ1 ξ hξ

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ}

theorem EdgeFamily.collar_conorm_phys
    (Fe : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) (hγc : 0 < γc)
    (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) (hΔ : 0 < Δ) {j : X} (hj : j ∈ Fe.centres)
    {x : X} (hx : x ∈ ball j (100 * Δ * ρ j)) (hη : |Fe.coord j x| < 5 * Δ)
    (ht1 : 39 / 10 * Δ < Fe.smoothing x / ρ x) (ht2 : Fe.smoothing x / ρ x < 41 / 10 * Δ) :
    (99 / 100 ≤ ρ x / ρ j ∧ ρ x / ρ j ≤ 101 / 100) ∧
    ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 → ∃ W : TangentSpace 𝓘(ℝ, E3) x,
      g.inner x W W = ρ j ^ 2 ∧
      (1 - (γc + βc)) / (ρ x / ρ j) < inner ℝ (mvfderiv 𝓘(ℝ, E3)
        (Comparison.Toponogov.edgeReferenceCoordinates ![Fe.coord j, fun z => Fe.smoothing z / ρ z]) x W) ξ ∧
      9 / 10 < inner ℝ (mvfderiv 𝓘(ℝ, E3)
        (Comparison.Toponogov.edgeReferenceCoordinates ![Fe.coord j, fun z => Fe.smoothing z / ρ z]) x W) ξ := by
  have hrj := hρ j
  have hd : (ρ j)⁻¹ * dist x j < 100 * Δ := inv_mul_dist_lt_of_mem_ball hrj hx
  have hq : ∀ y, Fe.smoothing y / ρ j / (ρ y / ρ j) = Fe.smoothing y / ρ y := fun y => by
    have := hρ y
    field_simp
  have hF1 : Δ / 10 ≤ Fe.smoothing x / ρ j / (ρ x / ρ j) := by
    rw [hq]
    linarith
  have hF2 : Fe.smoothing x / ρ j / (ρ x / ρ j) ≤ 10 * Δ := by
    rw [hq]
    linarith
  have h := Fe.collar_conorm hγc hγc1 hβc1 hj
  set η := Fe.coord j with hηdef
  set Fs := Fe.smoothing with hFsdef
  let c := Fe.chart j hj
  let hMc : CompleteSpace X := complete_of_compact
  let _ := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let _ := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let _ : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let _ : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hc : η = c.coord := by
    rw [hηdef]
    unfold EdgeFamily.coord
    rw [dite_eq_left hj]
  have hJ : Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => Fs z / ρ j / (ρ z / ρ j)] =
      Comparison.Toponogov.edgeReferenceCoordinates ![η, fun z => Fs z / ρ z] := by
    rw [hc]
    simp_rw [hq]
  have hη' : |c.coord x| ≤ 10 * Δ := by
    rw [← hc]
    linarith
  have hxR : x ∈ ball j (100 * Δ) := hd
  obtain ⟨hratio, hco⟩ := h x hxR hη' hF1 hF2
  have hxx : x ∈ ball x (100 * (ρ x / ρ j)) :=
    mem_ball_self (mul_pos (by norm_num) (div_pos (hρ x) (hρ j)))
  refine ⟨hratio, fun ξ hξ => ?_⟩
  obtain ⟨W, hW, hlow, h9⟩ := hco x hxx ξ hξ
  refine ⟨W, ?_, ?_, ?_⟩
  · have hw' : (ρ j)⁻¹ ^ 2 * g.inner x W W = 1 := hW
    have hr2 : 0 < ρ j ^ 2 := by positivity
    field_simp at hw'
    linarith
  · rw [← hJ]
    exact hlow
  · rw [← hJ]
    exact h9

theorem EdgeFamily.collar_height_conorm
    (Fe : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) (hγc : 0 < γc)
    (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) (hΔ : 0 < Δ) {j : X} (hj : j ∈ Fe.centres)
    {x : X} (hx : x ∈ ball j (100 * Δ * ρ j)) (hη : |Fe.coord j x| < 5 * Δ)
    (ht1 : 39 / 10 * Δ < Fe.smoothing x / ρ x) (ht2 : Fe.smoothing x / ρ x < 41 / 10 * Δ) :
    edgeRowHeight Δ Fe.smoothing ρ =ᶠ[𝓝 x] (fun z => Fe.smoothing z / ρ z) ∧
    mvfderiv 𝓘(ℝ, E3) (Comparison.Toponogov.edgeReferenceCoordinates ![Fe.coord j, edgeRowHeight Δ Fe.smoothing ρ]) x =
      mvfderiv 𝓘(ℝ, E3)
        (Comparison.Toponogov.edgeReferenceCoordinates ![Fe.coord j, fun z => Fe.smoothing z / ρ z]) x ∧
    Function.Surjective (mvfderiv 𝓘(ℝ, E3)
      (Comparison.Toponogov.edgeReferenceCoordinates ![Fe.coord j, edgeRowHeight Δ Fe.smoothing ρ]) x) ∧
    ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 → ∃ W : TangentSpace 𝓘(ℝ, E3) x,
      g.inner x W W = ρ j ^ 2 ∧
      (1 - (γc + βc)) / (ρ x / ρ j) < inner ℝ (mvfderiv 𝓘(ℝ, E3)
        (Comparison.Toponogov.edgeReferenceCoordinates ![Fe.coord j, edgeRowHeight Δ Fe.smoothing ρ]) x W) ξ ∧
      9 / 10 < inner ℝ (mvfderiv 𝓘(ℝ, E3)
        (Comparison.Toponogov.edgeReferenceCoordinates ![Fe.coord j, edgeRowHeight Δ Fe.smoothing ρ]) x W) ξ := by
  have htc : ContinuousAt (fun z => Fe.smoothing z / ρ z) x :=
    (Fe.contMDiffAt_height_of_collar hj hx (by linarith) (by linarith) (by linarith)).continuousAt
  have hev := edgeRowHeight_eventuallyEq hΔ htc (by linarith)
  have hD := mvfderiv_edgeReferenceCoordinates_congr (I := 𝓘(ℝ, E3)) (f := Fe.coord j) hev
  obtain ⟨-, hco⟩ := Fe.collar_conorm_phys hγc hγc1 hβc1 hΔ hj hx hη ht1 ht2
  refine ⟨hev, hD, ?_, ?_⟩
  · refine surjective_of_conorm_pos (mvfderiv 𝓘(ℝ, E3)
      (Comparison.Toponogov.edgeReferenceCoordinates ![Fe.coord j, edgeRowHeight Δ Fe.smoothing ρ]) x).toLinearMap
      (fun ξ hξ => ?_)
    obtain ⟨W, -, -, h9⟩ := hco ξ hξ
    refine ⟨W, ?_⟩
    change 0 < inner ℝ (mvfderiv 𝓘(ℝ, E3)
      (Comparison.Toponogov.edgeReferenceCoordinates ![Fe.coord j, edgeRowHeight Δ Fe.smoothing ρ]) x W) ξ
    rw [hD]
    linarith
  · intro ξ hξ
    rw [hD]
    exact hco ξ hξ

end DifferentialGeometry.Geometry.Collapse
