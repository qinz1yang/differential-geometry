module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamiliesOn
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}

namespace SlimCentreOn

variable {β₁ Δ σs : ℝ} {K : ℕ} {j : X}

def cutoff (S : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) : X → ℝ :=
  let P := S.zeroLevelChart
  letI := S.instZ
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  letI : CompleteSpace X :=
    (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  P.cutoff

theorem tsupport_cutoff_subset (S : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) :
    tsupport S.cutoff ⊆ closedBall j (91 / 100 * (10 ^ 6 * Δ) * ρ j) := by
  intro x hx
  have hr := hρ j
  let P := S.zeroLevelChart
  let iZ := S.instZ
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have h := (P.tsupport_cutoff hx).1
  have h' : (ρ j)⁻¹ * @dist X mX.toDist x j ≤ 91 / 100 * (10 ^ 6 * Δ) := h
  rw [inv_mul_le_iff₀ hr] at h'
  change @dist X mX.toDist x j ≤ 91 / 100 * (10 ^ 6 * Δ) * ρ j
  linarith

theorem contMDiff_cutoff (S : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.cutoff := by
  let P := S.zeroLevelChart
  let iZ := S.instZ
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  exact P.contMDiff_cutoff

theorem cutoff_mem_Icc (S : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) (x : X) :
    S.cutoff x ∈ Icc (0 : ℝ) 1 := by
  let P := S.zeroLevelChart
  let iZ := S.instZ
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  exact P.cutoff_mem_Icc x

end SlimCentreOn

namespace SlimFamilyOn

variable {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ} {U₁ U₂ : Set X}

open Classical in
def cutoff (S : SlimFamilyOn X g hmetric ρ hρ β Δ σs K U₁ U₂) (j : X) : X → ℝ :=
  if hj : j ∈ S.centres then (S.centre j hj).cutoff else 0

theorem cutoff_eq_centre_cutoff_of_mem (S : SlimFamilyOn X g hmetric ρ hρ β Δ σs K U₁ U₂) {j : X}
    (hj : j ∈ S.centres) : S.cutoff j = (S.centre j hj).cutoff := by
  unfold cutoff
  rw [dite_eq_left hj]

theorem tsupport_cutoff_subset (S : SlimFamilyOn X g hmetric ρ hρ β Δ σs K U₁ U₂) (j : X) :
    tsupport (S.cutoff j) ⊆ closedBall j (91 / 100 * (10 ^ 6 * Δ) * ρ j) := by
  by_cases hj : j ∈ S.centres
  · rw [S.cutoff_eq_centre_cutoff_of_mem hj]
    exact (S.centre j hj).tsupport_cutoff_subset
  · have h0 : S.cutoff j = 0 := by
      unfold cutoff
      rw [dite_eq_right hj]
    rw [h0, tsupport_zero]
    exact empty_subset _

theorem contMDiff_cutoff (S : SlimFamilyOn X g hmetric ρ hρ β Δ σs K U₁ U₂) (j : X) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (S.cutoff j) := by
  by_cases hj : j ∈ S.centres
  · rw [S.cutoff_eq_centre_cutoff_of_mem hj]
    exact (S.centre j hj).contMDiff_cutoff
  · have h0 : S.cutoff j = fun _ => 0 := by
      unfold cutoff
      rw [dite_eq_right hj]
      rfl
    rw [h0]
    exact contMDiff_const

end SlimFamilyOn

end DifferentialGeometry.Geometry.Collapse
