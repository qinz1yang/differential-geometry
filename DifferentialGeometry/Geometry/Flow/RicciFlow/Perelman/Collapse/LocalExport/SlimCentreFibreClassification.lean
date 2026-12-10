module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.Arctan
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceCarrierNoncompact
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimSurfaceFactor
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingRegularity
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Order.ENatWithTop
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactorGeometry
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullbackOne
public import DifferentialGeometry.Geometry.Collapse.OrientedModelGeometry
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimFibreStandardType
public import DifferentialGeometry.Topology.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.SlimFibreDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "𝓘S" => 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ)

universe u

section Packet

variable {M : Type*} [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M} {hEnorm : IsMetricNorm g} {Δ σ : ℝ}
  {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
  {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}

theorem _root_.DifferentialGeometry.Geometry.Collapse.SlimZeroLevelChart.slim_fibre_standard_type (P : Collapse.SlimZeroLevelChart g hEnorm Δ σ α) {K : ℕ}
    (hK : 5 ≤ K) (hΔ : 1 ≤ Δ) (PM : Collapse.SlimProductModel P.toSlimChart K)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) M 3) {r : ℝ} (hr : r ≤ 905 * 10 ^ 3 * Δ)
    (a : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ) r)
    (h : realSlabOpens (ball p (10 ^ 6 * Δ)) isOpen_ball P.coord
      P.lipschitz.continuous.continuousOn r × ℝ → ℝ)
    (hh : ContMDiff (𝓘(ℝ, E3).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) ∞ h) (h0 : ∀ y, h (y, 0) = P.coord y.1)
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a.1 →
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => h (z, τ)) y))
    {Q : Set (realSlabOpens (ball p (10 ^ 6 * Δ)) isOpen_ball P.coord
      P.lipschitz.continuous.continuousOn r)} (hQ : IsCompact Q)
    (hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a.1 → y ∈ Q) :
    letI := P.fibreChartedSpace le_rfl
      (Collapse.SlimChart.zeroPoint (lt_of_lt_of_le zero_lt_one hΔ))
    letI := regularFiberChartedSpace (fun y => h (y, 1)) a.1 (contMDiff_familySlice hh 1)
      (hreg 1 (right_mem_Icc.mpr zero_le_one))
    Nonempty ({x // P.slabMap (905 * 10 ^ 3 * Δ) x =
        Collapse.SlimChart.zeroPoint (lt_of_lt_of_le zero_lt_one hΔ)} ≃ₘ⟮𝓘S, 𝓘S⟯
          {y // h (y, 1) = a.1}) ∧
      CompactSpace {y // h (y, 1) = a.1} ∧ ConnectedSpace {y // h (y, 1) = a.1} ∧
      (Nonempty ({y // h (y, 1) = a.1} ≃ₘ⟮𝓘S, 𝓡 2⟯ ClosureSphere.{u}) ∨
        Nonempty ({y // h (y, 1) = a.1} ≃ₘ⟮𝓘S, torusModel⟯ Topology.Torus)) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  let _ := P.fibreChartedSpace le_rfl (Collapse.SlimChart.zeroPoint hΔ0)
  let _ := regularFiberChartedSpace (fun y => h (y, 1)) a.1 (contMDiff_familySlice hh 1)
    (hreg 1 (right_mem_Icc.mpr zero_le_one))
  obtain ⟨⟨d₀₁⟩, hcpt, hconn, -⟩ := P.slim_fibre_type hΔ0 hr a h hh h0 hreg hQ hloc
  obtain ⟨Q'⟩ := PM.nonempty_slimSurfaceFactor_of_oriented_source hK hΔ oM
  refine ⟨⟨d₀₁⟩, hcpt, hconn, ?_⟩
  rcases P.toSlimChart.zero_fibre_standard_type.{u} hK hΔ PM Q' with ⟨⟨d⟩⟩ | ⟨⟨d⟩⟩
  · exact Or.inl ⟨d₀₁.symm.trans d⟩
  · exact Or.inr ⟨d₀₁.symm.trans d⟩

end Packet

section Centre

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β₁ Δ σs : ℝ} {K : ℕ} {j : X}

theorem _root_.DifferentialGeometry.Geometry.Collapse.SlimCentre.slim_fibre_standard_type
    (c : Collapse.SlimCentre X g hmetric ρ hρ β₁ Δ σs K j) (hK : 5 ≤ K) (hΔ : 1 ≤ Δ)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3) :
    let P := c.zeroLevelChart
    letI := c.instZ
    let hMc : CompleteSpace X := complete_of_compact
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := Collapse.radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      Collapse.radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    ∀ {r : ℝ} (_ : r ≤ 905 * 10 ^ 3 * Δ) (a : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ) r)
      (h : realSlabOpens (ball j (10 ^ 6 * Δ)) isOpen_ball P.coord
        P.lipschitz.continuous.continuousOn r × ℝ → ℝ)
      (hh : ContMDiff (𝓘(ℝ, E3).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) ∞ h) (_ : ∀ y, h (y, 0) = P.coord y.1)
      (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a.1 →
        Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => h (z, τ)) y))
      {Q : Set (realSlabOpens (ball j (10 ^ 6 * Δ)) isOpen_ball P.coord
        P.lipschitz.continuous.continuousOn r)} (_ : IsCompact Q)
      (_ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a.1 → y ∈ Q),
      letI := regularFiberChartedSpace (fun y => h (y, 1)) a.1 (contMDiff_familySlice hh 1)
        (hreg 1 (right_mem_Icc.mpr zero_le_one))
      Nonempty ({y // h (y, 1) = a.1} ≃ₘ⟮𝓘S, 𝓡 2⟯ ClosureSphere.{0}) ∨
        Nonempty ({y // h (y, 1) = a.1} ≃ₘ⟮𝓘S, torusModel⟯ Topology.Torus) := by
  have PM := c.model
  intro P hMc r hr a h hh h0 hreg Q hQ hloc
  let iZ := c.instZ
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := Collapse.radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    Collapse.radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  exact (P.slim_fibre_standard_type hK hΔ PM oM hr a h hh h0 hreg hQ hloc).2.2.2

end Centre

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.LocalExport
