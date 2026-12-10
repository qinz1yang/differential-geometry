module

public import DifferentialGeometry.Geometry.Boundary.ClosedMemberModel
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
public import DifferentialGeometry.Geometry.Collapse.Fibration.AdjustmentChoice
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterFamilyAdapter
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.RankExclusion
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollarAlternative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFamilyCentreClosure
import all Mathlib.Geometry.Manifold.Submersion
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped BigOperators NNReal ContDiff Manifold Topology ENNReal

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric

universe u

def hasTwoDimensionalLimitModel (σ Λ w : ℝ) {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
    (M : Boundary.ClosedModel W g) : Prop :=
  ∀ (p : M.X) (ρ : ℝ) (hρ : 0 < ρ), Comparison.Volume.firstVolumeScale M.gX p w / 2 ≤ ρ →
    ρ ≤ 2 * Comparison.Volume.firstVolumeScale M.gX p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) →
    ∃ (Y : Type) (mY : MetricSpace Y),
      letI := mY
      ∃ q : Y, CompleteSpace Y ∧ ProperSpace Y ∧ dimH (univ : Set Y) ≤ 2 ∧
        Comparison.fourPointComparison 0 (univ : Set Y) ∧
        (∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
          f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
          ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
        Nonempty (@Approximation.KleinerLottApproximation.KleinerLottApprox M.X Y (M.mX.rescale ρ⁻¹ (inv_pos.mpr hρ)) mY p q
          σ)

theorem eventually_has_two_dimensional_limit_model {σ Λ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hΛ : 0 < Λ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (Wseq : ℕ → CompactCarrier.{u})
        (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
        (M : ∀ m, Boundary.ClosedModel (Wseq m) (gseq m)) (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ m (p : (M m).X), ENNReal.ofReal (α m * Comparison.Volume.firstVolumeScale (M m).gX p (α m)⁻¹) ≤
          CurvatureRadius.curvatureRadius (M m).gX p) →
        ∀ᶠ m in atTop, hasTwoDimensionalLimitModel σ Λ w (M m) := by
  obtain ⟨w₀, hw₀, h⟩ := exists_metric_model_tail (I := 𝓘(ℝ, E3))
    finrank_euclideanSpace_fin hσ hσ1 hΛ
  exact ⟨w₀, hw₀, fun w hw hww hwc Wseq gseq M α hα hst =>
    h w hw hww hwc (fun m => (M m).X) (fun m => (M m).gX) (fun m => (M m).hmetric) α hα hst⟩

structure ClosedFamilyInstance (K : ℕ) {D : ClosedEarlyData} {T : ClosedThresholds D}
    (R : ClosedRegister D T) {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
    (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ) where
  ρ : M.X → ℝ
  ρ_pos : ∀ p, 0 < ρ p
  ρ_bounds : ∀ p, Comparison.Volume.firstVolumeScale M.gX p R.later.scale.w / 2 < ρ p ∧
    ρ p < 2 * Comparison.Volume.firstVolumeScale M.gX p (closedWPrime R.later.scale)
  family : LocalChartFamilyWithZeroCurvatureAndEdgeSections M.X M.gX M.hmetric ρ ρ_pos R.later.scale.Λ R.famβ R.later.excl.Δ
    R.famσs K R.famσc R.later.err.μ R.later.split.b R.fams R.famb' R.fams' R.famε R.famγc R.famβc
    R.famLmax R.later.err.τ R.later.circle.γ δ εr R.later.err.e₀ R.later.split.T₀ R.later.split.V
    R.later.err.ve R.famζ Λz

def ClosedFamilyAt (K : ℕ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier) {D : ClosedEarlyData}
    {T : ClosedThresholds D} (R : ClosedRegister D T) : Prop :=
  ∃ δ εr Λz : ℝ, 0 < δ ∧ 0 < εr ∧ εr < R.famCap ∧ 0 < Λz ∧ 20 * Λz ≤ R.later.split.T₀ ∧
    ∀ m, R.later.tail ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
      Nonempty (ClosedFamilyInstance K R M δ εr Λz) ∧
        hasTwoDimensionalLimitModel T.σcol R.later.scale.Λ R.later.scale.w M

structure ClosedThresholdValidity (K : ℕ) (A : ℝ → ℝ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (D : ClosedEarlyData) (T : ClosedThresholds D) : Prop where
  N_ge : gafMultiplicity ≤ D.N
  P_ge : cgpProfileBound ≤ D.P
  L₀_ge : gafDerivativeBound ≤ D.L₀
  Ξ_isSmoothingModulus : ∀ j, isSmoothingModulus (gafStageDim j) K (5 / 3) (D.Ξ j)
  threshold_le_threeSplittingExclusionThreshold : T.beta3UpperBound ≤ threeSplittingExclusionThreshold.{0, 0}
  I₁_eq : T.I₁ = ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2
  standing : ∀ m (p : (Wseq m).Carrier),
    ENNReal.ofReal (T.H m * Comparison.Volume.firstVolumeScale (gseq m) p (T.H m)⁻¹) ≤ CurvatureRadius.curvatureRadius (gseq m) p ∧
    ∀ v, 0 < v → v < 4 * Real.pi / 3 → (T.H m)⁻¹ ≤ v → ∀ C, 0 < C → C < T.H m → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (gseq m) p (C * Comparison.Volume.firstVolumeScale (gseq m) p v),
        curvatureDerivativeNorm (gseq m) k y ≤
          boundaryDerivativeConstant A K C v * (Comparison.Volume.firstVolumeScale (gseq m) p v ^ (k + 2))⁻¹
  family : (∀ m, Boundary.ClosedMemberFacts (Wseq m)) →
    ∀ R : ClosedRegister D T, ClosedFamilyAt K Wseq gseq R

namespace ClosedThresholdValidity

variable {K : ℕ} {A : ℝ → ℝ} {Wseq : ℕ → CompactCarrier.{u}}
  {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier}
  {D : ClosedEarlyData} {T : ClosedThresholds D}

theorem exists_family_on_tail (hv : ClosedThresholdValidity K A Wseq gseq D T)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m)) (R : ClosedRegister D T) :
    ∃ N : ℕ, R.later.tail ≤ N ∧ ∃ δ εr Λz : ℝ, ∀ m, N ≤ m →
      ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty (ClosedFamilyInstance K R M δ εr Λz) := by
  obtain ⟨δ, εr, Λz, -, -, -, -, -, h⟩ := hv.family hf R
  exact ⟨R.later.tail, le_rfl, δ, εr, Λz, fun m hm => (h m hm).imp fun _ hM => hM.1⟩

theorem standing_on_model (hv : ClosedThresholdValidity K A Wseq gseq D T) (m : ℕ)
    (M : Boundary.ClosedModel (Wseq m) (gseq m)) (p : M.X) :
    ENNReal.ofReal (T.H m * Comparison.Volume.firstVolumeScale M.gX p (T.H m)⁻¹) ≤ CurvatureRadius.curvatureRadius M.gX p ∧
    ∀ v, 0 < v → v < 4 * Real.pi / 3 → (T.H m)⁻¹ ≤ v → ∀ C, 0 < C → C < T.H m → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf M.gX p (C * Comparison.Volume.firstVolumeScale M.gX p v),
        curvatureDerivativeNorm M.gX k y ≤
          boundaryDerivativeConstant A K C v * (Comparison.Volume.firstVolumeScale M.gX p v ^ (k + 2))⁻¹ := by
  obtain ⟨h1, h2⟩ := hv.standing m (M.ψ p)
  refine ⟨by rw [M.firstVolumeScale_eq, M.curvatureRadius_eq]; exact h1, ?_⟩
  intro v hv0 hvc hvH C hC hCH k hk y hy
  rw [M.ball_eq_preimage, M.firstVolumeScale_eq] at hy
  rw [M.curvatureDerivativeNorm_eq, M.firstVolumeScale_eq]
  exact h2 v hv0 hvc hvH C hC hCH k hk (M.ψ y) hy

theorem famβ_three_le (hv : ClosedThresholdValidity K A Wseq gseq D T)
    (R : ClosedRegister D T) : R.famβ 3 ≤ threeSplittingExclusionThreshold.{0, 0} := by
  rw [ClosedRegister.famβ_three]
  exact (R.later.β₃_lt.trans_le hv.threshold_le_threeSplittingExclusionThreshold).le

end ClosedThresholdValidity

theorem closed_standing_clauses (K : ℕ) (A : ℝ → ℝ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2)))
    (m : ℕ) (p : (Wseq m).Carrier) :
    ENNReal.ofReal (((m : ℝ) + 2) * Comparison.Volume.firstVolumeScale (gseq m) p ((m : ℝ) + 2)⁻¹) ≤
      CurvatureRadius.curvatureRadius (gseq m) p ∧
    ∀ v, 0 < v → v < 4 * Real.pi / 3 → ((m : ℝ) + 2)⁻¹ ≤ v → ∀ C, 0 < C → C < (m : ℝ) + 2 →
      ∀ k ≤ K, ∀ y ∈ riemannianBallOf (gseq m) p (C * Comparison.Volume.firstVolumeScale (gseq m) p v),
        curvatureDerivativeNorm (gseq m) k y ≤
          boundaryDerivativeConstant A K C v * (Comparison.Volume.firstVolumeScale (gseq m) p v ^ (k + 2))⁻¹ := by
  have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  refine ⟨?_, ?_⟩
  · have h := closed_curvatureRadius_lower_bound_of_closedCollapseHypotheses (n := m + 2) (by omega) (hg m) p
    rwa [hcast] at h
  · intro v _ hvc hvH C _ hCH k hk y hy
    have hvH' : ((m + 2 : ℕ) : ℝ)⁻¹ ≤ v := by rwa [hcast]
    have hCH' : C < ((m + 2 : ℕ) : ℝ) := by rwa [hcast]
    exact closed_reduce_of_closedCollapseHypotheses (n := m + 2) (by omega) (hg m) p hCH' hvH'
      (by unfold euclideanThreeUnitBallVolume; exact hvc) k hk y hy

end DifferentialGeometry.Geometry.Collapse

section MoveBoundaryRegisterValidity

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale DifferentialGeometry.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

universe u

def BoundaryRegister.toClosedRegister {D : BoundaryEarlyData} {T : BoundaryThresholds D}
    (R : BoundaryRegister D T) :
    ClosedRegister D.toClosedEarlyData (T.toClosed R.ϑ R.shortErr R.bcgErr) :=
  ⟨R.stage, R.later⟩

def BoundaryRegister.famεB {D : BoundaryEarlyData} {T : BoundaryThresholds D}
    (R : BoundaryRegister D T) : ℝ :=
  min (1 / 1000) (R.later.split.β₁ ^ 2 / 1000)

def BoundaryCollarLocalModel (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (A : ℝ → ℝ) (δn εB : ℝ)
    (P : BoundaryCollarWithProductOrSeparation W g K A δn εB) (Λ w : ℝ) (β : ℕ → ℝ)
    (Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ) : Prop :=
  ∃ ρ : W.Carrier → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ ρ ∧
    (∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y) ∧
    (∀ p, Comparison.Volume.firstVolumeScale g p w / 2 < ρ p ∧
      ρ p < 2 * Comparison.Volume.firstVolumeScale g p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
    (∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000) ∧
    letI := DifferentialGeometry.Geometry.Boundary.interiorCharted W
    haveI := DifferentialGeometry.Geometry.Boundary.interiorManifold W
    ∃ _ : ConnectedSpace (W.pieceInterior ⊤),
    ∃ ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤),
    ∃ O : Set (W.pieceInterior ⊤), IsOpen O ∧
      {x : W.pieceInterior ⊤ | ENNReal.ofReal 4 ≤ distanceToBoundary W g x} ⊆ O ∧
      (∀ x ∈ O, ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) ∧
      (∀ (x : W.pieceInterior ⊤) (v : TangentSpace 𝓘(ℝ, E3) x),
        (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v) ∧
      letI := inducedMetricSpace ĝ
      ∃ _ : CompleteSpace (W.pieceInterior ⊤),
      ∃ F : LocalChartFamilyWithZeroModelsOn (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
          (fun x => ρ x) (fun x => hρpos x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
          T V {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
          {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x},
        (∀ x : W.pieceInterior ⊤,
          ENNReal.ofReal 5 < distanceToBoundary W g x →
          Approximation.SplittingRankStrata.scaledSplittingRank.{0, 0} (fun y : W.pieceInterior ⊤ => ρ y)
              (fun y => hρpos y) β x =
            @Approximation.SplittingRankStrata.scaledSplittingRank.{0, 0} W.Carrier (inducedMetricSpace g) ρ hρpos β
              x) ∧
        (letI := F.instMetricN
        letI := F.instChartedN
        letI := F.instMetricC
        (∀ z (hz : z ∈ F.zero.centres),
          Subtype.val '' Metric.ball z (F.zero.zero z hz).radius =
            riemannianBallOf g z.val (F.zero.zero z hz).radius) ∧
        ((∃ (i j : Fin P.cusp.count), i ≠ j ∧
          ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1)
            W.Carrier ∞,
            (∀ p, D p ∈ P.cusp.component i ↔ p.2.1 = 0) ∧
              ∀ p, D p ∈ P.cusp.component j ↔ p.2.1 = 1) ∨
        ((∀ i j : Fin P.cusp.count, i ≠ j →
          Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
            ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
          Disjoint {x | P.level i x ≤ 90} {y | P.level j y ≤ 90} ∧
          ∀ x y, P.level i x ≤ 90 → P.level j y ≤ 90 →
            ENNReal.ofReal 1 ≤ riemannianEDistOf g x y) ∧
        (∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
          Disjoint (riemannianBallOf g z.val (F.zero.zero z hz).radius)
            ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
        Disjoint (⋃ z, ⋃ hz : z ∈ F.zero.centres,
            riemannianBallOf g z.val (F.zero.zero z hz).radius)
          (⋃ i, tsupport (P.toBoundaryCollar.block i)))))

def hasBoundaryCollarLocalModel (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (A : ℝ → ℝ) (δn : ℝ)
    (B : NearlyCuspidalBoundary W g K δn) (εB Λ w : ℝ) (β : ℕ → ℝ)
    (Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ) : Prop :=
  ∃ P : BoundaryCollarWithProductOrSeparation W g K A δn εB, P.cusp = B ∧
    BoundaryCollarLocalModel W g K A δn εB P Λ w β Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V

structure BoundaryModel (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary W g K δ) where
  W₀ : CompactCarrier.{0}
  connected₀ : ConnectedSpace W₀.Carrier
  ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier
  g₀ : SmoothRiemannianMetric W₀.model W₀.Carrier
  metric_eq : g₀ = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g ψ
  B₀ : NearlyCuspidalBoundary W₀ g₀ K δ
  count_eq : B₀.count = B.count
  component_eq : ∀ i, ψ '' B₀.component i = B.component (Fin.cast count_eq i)

def BoundaryFamilyAt (K : ℕ) (A : ℝ → ℝ) {D : BoundaryEarlyData} {T : BoundaryThresholds D}
    (R : BoundaryRegister D T) (m : ℕ) (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio D.δStar m)) : Prop :=
  ∃ M : BoundaryModel W g B, ∃ δ εr : ℝ, 0 < δ ∧ 0 < εr ∧ εr < 1 / 4 ∧
    letI := M.connected₀
    hasBoundaryCollarLocalModel M.W₀ M.g₀ K A (boundaryCounterexampleRatio D.δStar m) M.B₀ R.famεB
      R.later.scale.Λ R.later.scale.w R.toClosedRegister.famβ R.later.excl.Δ
      R.toClosedRegister.famσs R.toClosedRegister.famσc R.later.err.μ R.later.split.b
      R.toClosedRegister.fams R.toClosedRegister.famb' R.toClosedRegister.fams'
      R.toClosedRegister.famε R.toClosedRegister.famγc R.toClosedRegister.famβc
      R.toClosedRegister.famLmax R.later.err.τ R.later.circle.γ δ εr R.later.err.e₀
      R.later.split.T₀ R.later.split.V

structure BoundaryThresholdValidity (K : ℕ) (A : ℝ → ℝ) (D : BoundaryEarlyData)
    (T : BoundaryThresholds D) : Prop where
  N_ge : gafMultiplicity ≤ D.N
  P_ge : cgpProfileBound ≤ D.P
  L₀_ge : gafDerivativeBound ≤ D.L₀
  Ξ_isSmoothingModulus : ∀ j, isSmoothingModulus (gafStageDim j) K (5 / 3) (D.Ξ j)
  threshold_le_threeSplittingExclusionThreshold : ∀ ϑ sh bc, (T.interior ϑ sh bc).beta3UpperBound ≤ threeSplittingExclusionThreshold.{0, 0}
  I₁_eq : ∀ ϑ sh bc, (T.interior ϑ sh bc).I₁ = ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2
  family : ∀ (R : BoundaryRegister D T) (m : ℕ), max 2 R.tail ≤ m →
    ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier)
      (B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio D.δStar m)),
      boundaryVolumeCollapsed W g (boundaryCounterexampleRatio D.δStar m) →
      curvatureDerivativesControlled g K A (boundaryCounterexampleRatio D.δStar m) →
      BoundaryFamilyAt K A R m W g B

namespace BoundaryThresholdValidity

variable {K : ℕ} {A : ℝ → ℝ} {D : BoundaryEarlyData} {T : BoundaryThresholds D}

theorem famβ_three_le (hv : BoundaryThresholdValidity.{u} K A D T)
    (R : BoundaryRegister D T) :
    R.toClosedRegister.famβ 3 ≤ threeSplittingExclusionThreshold.{0, 0} := by
  rw [ClosedRegister.famβ_three]
  exact (R.later.β₃_lt.trans_le (hv.threshold_le_threeSplittingExclusionThreshold R.ϑ R.shortErr R.bcgErr)).le

end BoundaryThresholdValidity

theorem BoundaryRegister.famεB_spec {D : BoundaryEarlyData} {T : BoundaryThresholds D}
    (R : BoundaryRegister D T) :
    0 < R.famεB ∧ R.famεB ≤ 1 / 1000 ∧ R.famεB ≤ R.later.split.β₁ ^ 2 / 1000 := by
  have := R.later.β₁_pos
  exact ⟨lt_min (by norm_num) (by positivity), min_le_left _ _, min_le_right _ _⟩

end DifferentialGeometry.Geometry.Collapse

end

end MoveBoundaryRegisterValidity
