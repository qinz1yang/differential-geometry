module

public import DifferentialGeometry.Geometry.Collapse.ClosedFamilyDensity
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.Arctan
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceCarrierNoncompact
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimSurfaceFactor
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingRegularity
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactorGeometry
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullbackOne
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Order.ENatWithTop
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveClosedFamilyOrientation

open Set Function Metric Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.orientation {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g) :
    ManifoldOrientation (𝓡 3) M.X 3 :=
  DifferentialGeometry.Topology.Manifold.manifoldOrientationPullback (𝓡 3) W.model
    finrank_euclideanSpace_fin M.ψ M.ψ.contMDiff
    (fun x => by exact (M.ψ.mfderivToContinuousLinearEquiv (by simp) x).bijective) W.orientation

theorem _root_.DifferentialGeometry.Geometry.Boundary.ClosedModel.orientation_map_eq {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g) (x : M.X) :
    Orientation.map (Fin 3) (DifferentialGeometry.Topology.Manifold.differentialEquivOfBijective
      (𝓡 3) W.model M.ψ (fun x => by exact (M.ψ.mfderivToContinuousLinearEquiv (by simp) x).bijective)
        x).toLinearEquiv (M.orientation.orientation x) = W.orientation.orientation (M.ψ x) :=
  DifferentialGeometry.Topology.Manifold.orientation_map_manifoldOrientationPullback (𝓡 3) W.model
    finrank_euclideanSpace_fin M.ψ M.ψ.contMDiff
    (fun x => by exact (M.ψ.mfderivToContinuousLinearEquiv (by simp) x).bijective) W.orientation x

structure ClosedFamilyInstanceOriented (K : ℕ) {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (R : ClosedStaticRegister D T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ) where
  ρ : M.X → ℝ
  ρ_pos : ∀ p, 0 < ρ p
  ρ_bounds : ∀ p, Comparison.Volume.firstVolumeScale M.gX p R.later.scale.w / 2 < ρ p ∧
    ρ p < 2 * Comparison.Volume.firstVolumeScale M.gX p (closedWPrime R.later.scale)
  family : LocalChartFamilyWithZeroSublevelTypes M.X M.gX M.hmetric ρ ρ_pos R.later.scale.Λ R.β R.later.excl.Δ
    R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
    R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
    R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
    R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz M.orientation
  witness : radialConeWitness M.gX K R.later.scale.Λ R.later.scale.w εr R.later.err.co.e₀
    R.later.split.T₀ R.later.split.V δ
  selected : ∀ c (hc : c ∈ family.zero.centres), ∃ s ∈ Icc R.later.split.T₀ R.later.split.V,
    ∃ hs : 0 < s, (family.zero.zero c hc).radius = s * ρ c ∧
      radialConeWitnessAt M.gX K εr R.later.err.co.e₀ δ c (ρ c) s (ρ_pos c) hs

def ClosedFamilyInstanceOriented.toDensityInstance {K : ℕ} {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} {R : ClosedStaticRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceOriented K R M δ εr Λz) : ClosedFamilyInstanceDensity K R M δ εr Λz :=
  ⟨F.ρ, F.ρ_pos, F.ρ_bounds, F.family.toLocalChartFamilyWithWeakEdgeDensity, F.witness, F.selected⟩

theorem nonempty_closed_family_instance_oriented {K : ℕ} {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} (R : ClosedStaticRegister D T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g) {δ εr Λz V : ℝ}
    (hV : R.later.split.V = V) (ρ : M.X → ℝ) (ρ_pos : ∀ p, 0 < ρ p)
    (hwin : ∀ p, Comparison.Volume.firstVolumeScale M.gX p R.later.scale.w / 2 < ρ p ∧
      ρ p < 2 * Comparison.Volume.firstVolumeScale M.gX p (closedWPrime R.later.scale))
    (hwit : radialConeWitness M.gX K R.later.scale.Λ R.later.scale.w εr R.later.err.co.e₀
      R.later.split.T₀ V δ)
    (P : LocalChartFamilyWithZeroSublevelTypes M.X M.gX M.hmetric ρ ρ_pos R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
      R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
      V R.later.err.co.ve R.later.err.co.ζ Λz
      M.orientation)
    (hsel : ∀ c (hc : c ∈ P.zero.centres), ∃ t ∈ Icc R.later.split.T₀ V, ∃ ht : 0 < t,
      (P.zero.zero c hc).radius = t * ρ c ∧
        radialConeWitnessAt M.gX K εr R.later.err.co.e₀ δ c (ρ c) t (ρ_pos c) ht) :
    Nonempty (ClosedFamilyInstanceOriented K R M δ εr Λz) := by
  subst hV
  exact ⟨⟨ρ, ρ_pos, hwin, P, hwit, hsel⟩⟩

def ClosedFamilyOnTailOriented (K : ℕ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier) {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} (R : ClosedStaticRegister D T) (εr δ' Λz : ℝ) : Prop :=
  0 < εr ∧ εr < 1 / 4 ∧ εr < R.later.err.co.ε₀ ∧ 0 < δ' ∧ 0 < Λz ∧
    20 * Λz ≤ T.T₀Low R.stage R.later.circle R.later.excl R.later.err R.later.scale
      R.later.split.b R.later.split.β₁ ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ m, R.later.tail ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
      Nonempty (ClosedFamilyInstanceOriented K R M δ εr Λz) ∧
        hasTwoDimensionalLimitModel R.later.err.σcol R.later.scale.Λ R.later.scale.w M ∧ noThreeSplittingOnScaleWindow R M

def closedFamilyAtOriented (K : ℕ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier) {D : ClosedEarlyData}
    (T : ClosedStaticThresholds D) : Prop :=
  ∃ εrF δ'F ΛzF : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedErrorParameters →
      ClosedScales → ℝ → ℝ → ℝ,
    ∀ R : ClosedStaticRegister D T,
      ClosedFamilyOnTailOriented K Wseq gseq R
        (εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (δ'F R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)

theorem closedFamilyAtOriented.toDensity {K : ℕ} {Wseq : ℕ → CompactCarrier.{u}}
    {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier} {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} (h : closedFamilyAtOriented K Wseq gseq T) :
    closedFamilyAtDensity K Wseq gseq T := by
  obtain ⟨εrF, δ'F, ΛzF, h⟩ := h
  refine ⟨εrF, δ'F, ΛzF, fun R => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, δ, hδ, hδδ', ht⟩ := h R
  exact ⟨h1, h2, h3, h4, h5, h6, δ, hδ, hδδ', fun m hm =>
    (ht m hm).imp fun _ hM => ⟨hM.1.map ClosedFamilyInstanceOriented.toDensityInstance, hM.2⟩⟩

end DifferentialGeometry.Geometry.Collapse

end MoveClosedFamilyOrientation

section MoveSlimModelOrientation

open Bundle Set Filter WithLp Manifold Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Splitting DifferentialGeometry.Manifold
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

attribute [local instance] SlimProductModel.instMetricN SlimProductModel.instChartedN
  SlimProductModel.instManifoldN SlimProductModel.instProperN SlimProductModel.instConnectedN
  SlimProductModel.instBundleN SlimProductModel.instRiemannianN SlimProductModel.instMetricW
  SlimProductModel.instCompactW

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "𝓘P2" => 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ)

local notation "𝓘P" =>
  ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ)

variable {M : Type*} [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]

theorem SlimProductModel.exists_localDiffeomorph_to_source
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {Δ σ : ℝ}
    {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}
    {c : SlimChart g hEnorm Δ σ α} {K : ℕ} (hK : 4 ≤ K) (hΔ : 0 < Δ)
    (P : SlimProductModel c K) :
    ∃ φ : P.N → M, ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) 1 φ ∧
      (∀ x, Bijective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) φ x)) ∧
      ∀ x, ∃ y, |(P.e y).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∧ φ x = P.j y := by
  have hk : (2 : ℕ∞) ≤ ((K - 2 : ℕ) : ℕ∞) := by exact_mod_cast (show 2 ≤ K - 2 by omega)
  let _ := splittingFactorChartedSpace P.G hk P.enorm P.e
  let _ := splittingFactor_isManifold_one P.G hk P.enorm P.e
  let Ψ := splittingProductDiffeomorph P.G hk P.enorm P.e
  have hL : 0 < 10 ^ 6 * Δ / 5 := by positivity
  let s : ℝ → ℝ := fun t => 10 ^ 6 * Δ / 5 * Real.arctan t
  let S : ℝ × {x : P.N // (P.e x).fst = 0} → ℝ × {x : P.N // (P.e x).fst = 0} := Prod.map s id
  let C : P.N → P.N := fun x => Ψ (S (Ψ.symm x))
  have hfst : ∀ x, (P.e (C x)).fst = s (Ψ.symm x).1 := by
    intro x
    change (P.e (Ψ (S (Ψ.symm x)))).fst = _
    rw [DifferentialGeometry.Geometry.Metric.Approximation.splittingProductDiffeomorph_apply]
    change (P.e (P.e.symm (toLp 2
      (s (Ψ.symm x).1, (P.e (Ψ.symm x).2.val).snd)))).fst = _
    rw [IsometryEquiv.apply_symm_apply]
    rfl
  have hcyl : ∀ x, |(P.e (C x)).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) := by
    intro x
    rw [hfst]
    have := Real.abs_mul_arctan_lt hL (Ψ.symm x).1
    have h0 : 0 < 10 ^ 6 * Δ := by positivity
    change |10 ^ 6 * Δ / 5 * Real.arctan (Ψ.symm x).1| ≤ _
    linarith
  have hsrc : ∀ x, C x ∈ P.j.source := fun x => P.cylinder_subset (hcyl x)
  have hn1 : (1 : ℕ∞ω) ≤ (((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2 := by
    rw [DifferentialGeometry.Analysis.withTop_natCast_add_two]
    exact_mod_cast (show 1 ≤ K - 2 + 2 by omega)
  have hK1 : (1 : ℕ∞ω) ≤ (K : ℕ∞ω) := by exact_mod_cast (show 1 ≤ K by omega)
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 s :=
    (contDiff_const.mul Real.contDiff_arctan).contMDiff
  have hS : ContMDiff 𝓘P 𝓘P 1 S :=
    hs.prodMap contMDiff_id
  have hC : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) 1 C :=
    (Ψ.contMDiff.of_le hn1).comp (hS.comp (Ψ.symm.contMDiff.of_le hn1))
  let φ : P.N → M := fun x => P.j (C x)
  have hφ : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) 1 φ := fun x =>
    ((P.j.contMDiffOn.of_le hK1).contMDiffAt (P.j.open_source.mem_nhds (hsrc x))).comp x (hC x)
  refine ⟨φ, hφ, fun x => ?_, fun x => ⟨C x, hcyl x, rfl⟩⟩
  have hn0 : (((K - 2 : ℕ) : ℕ∞) : ℕ∞ω) + 2 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one hn1)
  have hΨd : MDifferentiableAt 𝓘P 𝓘(ℝ, E3) Ψ (S (Ψ.symm x)) :=
    (Ψ.contMDiff.of_le hn1).contMDiffAt.mdifferentiableAt one_ne_zero
  have hΨsd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘P Ψ.symm x :=
    (Ψ.symm.contMDiff.of_le hn1).contMDiffAt.mdifferentiableAt one_ne_zero
  have hjd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) P.j (C x) :=
    P.j.mdifferentiableAt (by exact_mod_cast (show K ≠ 0 by omega)) (hsrc x)
  have hsd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s (Ψ.symm x).1
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s (Ψ.symm x).1) :=
    ((hs _).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hSD : HasMFDerivAt 𝓘P 𝓘P S (Ψ.symm x)
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s (Ψ.symm x).1).prodMap (mfderiv 𝓘P2 𝓘P2 id (Ψ.symm x).2)) :=
    hsd.prodMap (hasMFDerivAt_id _)
  have hD :=
    hjd.hasMFDerivAt.comp x (hΨd.hasMFDerivAt.comp x (hSD.comp x hΨsd.hasMFDerivAt))
  have hb1 : Bijective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) P.j (C x)) :=
    ((P.j.isLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (K : ℕ∞ω) (hsrc x)).mfderivToContinuousLinearEquiv
      (by exact_mod_cast (show K ≠ 0 by omega))).bijective
  have hb2 : Bijective (mfderiv 𝓘P 𝓘(ℝ, E3) Ψ (S (Ψ.symm x))) :=
    (Ψ.mfderivToContinuousLinearEquiv hn0 (S (Ψ.symm x))).bijective
  have hb4 : Bijective (mfderiv 𝓘(ℝ, E3) 𝓘P Ψ.symm x) :=
    (Ψ.symm.mfderivToContinuousLinearEquiv hn0 x).bijective
  have hid : Bijective (mfderiv 𝓘P2 𝓘P2 id (Ψ.symm x).2) :=
    ((Diffeomorph.refl 𝓘P2 {x : P.N // (P.e x).fst = 0} 1).mfderivToContinuousLinearEquiv
      one_ne_zero (Ψ.symm x).2).bijective
  have hb3 : Bijective ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s (Ψ.symm x).1).prodMap
      (mfderiv 𝓘P2 𝓘P2 id (Ψ.symm x).2)) := by
    rw [ContinuousLinearMap.coe_prodMap']
    exact (Real.bijective_mfderiv_mul_arctan hL.ne' _).prodMap hid
  change Bijective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (P.j ∘ C) x)
  rw [hD.mfderiv]
  exact hb1.comp (hb2.comp (hb3.comp hb4))

theorem SlimProductModel.nonempty_orientation_of_oriented_source
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {Δ σ : ℝ}
    {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}
    {c : SlimChart g hEnorm Δ σ α} {K : ℕ} (hK : 5 ≤ K) (hΔ : 1 ≤ Δ)
    (P : SlimProductModel c K) (oM : DifferentialGeometry.ManifoldOrientation (𝓡 3) M 3) :
    Nonempty (DifferentialGeometry.ManifoldOrientation (𝓡 3) P.N 3) := by
  obtain ⟨φ, hφ, hbij, -⟩ := P.exists_localDiffeomorph_to_source (by omega)
    (lt_of_lt_of_le zero_lt_one hΔ)
  exact nonempty_manifoldOrientation_pullback_one 𝓘(ℝ, E3) 𝓘(ℝ, E3) φ hφ hbij oM
    (finrank_euclideanSpace_fin)

theorem SlimProductModel.nonempty_slimSurfaceFactor_of_oriented_source
    {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {Δ σ : ℝ}
    {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}
    {c : SlimChart g hEnorm Δ σ α} {K : ℕ} (hK : 5 ≤ K) (hΔ : 1 ≤ Δ)
    (P : SlimProductModel c K) (oM : DifferentialGeometry.ManifoldOrientation (𝓡 3) M 3) :
    Nonempty (SlimSurfaceFactor P) := by
  obtain ⟨oN⟩ := P.nonempty_orientation_of_oriented_source hK hΔ oM
  exact nonempty_slimSurfaceFactor (by omega) P oN

end DifferentialGeometry.Geometry.Collapse

end MoveSlimModelOrientation

end
