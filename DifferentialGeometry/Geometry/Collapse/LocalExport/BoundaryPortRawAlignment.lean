module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithEdgeFamily
public import DifferentialGeometry.Geometry.Collapse.Fibration.RawAlignment
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottIsometryTransport

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section RealLine

variable (Y : Type*) [MetricSpace Y]

end RealLine

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

section Raw

open Classical in
def circleRawCoord
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (j : X) : X → ℝ² :=
  if hj : j ∈ P.circle.centres then fun x =>
    letI := (P.circleAdapted j hj).instY
    (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ _ _ _
      (P.circleAdapted j hj).split x).fst
  else 0

open Classical in
def slimRawCoord (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (j : X) : X → ℝ :=
  if hj : j ∈ L.slim.centres then fun x =>
    letI := (L.slim.centre j hj).instZ
    (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ _ _ _
      (L.slim.centre j hj).split x).fst
  else 0

open Classical in
def edgeRawCoord (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (j : X) : X → ℝ :=
  if hj : j ∈ L.edgeB.centres then
    let C := L.edgeB.chart j hj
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
    fun x => (C.split.toFun x).fst
  else 0

theorem exists_edgeRawCoord
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂) {j : X}
    (hj : j ∈ L.edgeB.centres) :
    ∃ (Y : Type) (mY : MetricSpace Y), letI _y := mY
      ∃ q : Y, ∃ f : @KleinerLottApprox X (WithLp 2 (ℝ × Y))
          (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ j (WithLp.toLp 2 (0, q)) b,
        ∀ x, (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ _ _ _
          f x).fst = edgeRawCoord L j x := by
  have hcen := L.edgeB.chart_center j hj
  unfold edgeRawCoord
  rw [dite_eq_left hj]
  let C := L.edgeB.chart j hj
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
  exact ⟨C.Y, C.instY, C.q, f, fun x => by rw [hf]⟩

theorem circleRawCoord_eq_of_mem_centres
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    {j : X} (hj : j ∈ P.circle.centres) (x : X) :
    circleRawCoord P j x = letI := (P.circleAdapted j hj).instY
      (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ _ _ _
        (P.circleAdapted j hj).split x).fst := by
  unfold circleRawCoord
  rw [dite_eq_left hj]

theorem slimRawCoord_eq_of_mem_centres (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    {j : X} (hj : j ∈ L.slim.centres) (x : X) :
    slimRawCoord L j x = letI := (L.slim.centre j hj).instZ
      (@KleinerLottApprox.toFun X _ (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))) _ _ _ _
        (L.slim.centre j hj).split x).fst := by
  unfold slimRawCoord
  rw [dite_eq_left hj]

end Raw

theorem sectionalBoundedBelowAt_of_buffer
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hL : σ⁻¹ ≤ Lmax) (i : X) (hiU : i ∈ U₁) :
    ∀ y, dist y i < σ⁻¹ * ρ i → SectionalBoundedBelowAt g y (-(σ * (ρ i ^ 2)⁻¹)) := by
  intro y hy
  have h := P.sectional_buffer σ⁻¹ (inv_pos.mpr hσ) hL i hiU y (by rw [mem_ball]; exact hy)
  refine h.mono ?_
  have hri := hρ i
  have he : ((σ⁻¹ * ρ i) ^ 2)⁻¹ = σ ^ 2 * (ρ i ^ 2)⁻¹ := by
    field_simp
  rw [he]
  have hr2 : 0 < (ρ i ^ 2)⁻¹ := by positivity
  nlinarith [mul_nonneg (mul_nonneg hσ.le hr2.le) (sub_nonneg.mpr hσ1)]

end DifferentialGeometry.Geometry.Collapse
