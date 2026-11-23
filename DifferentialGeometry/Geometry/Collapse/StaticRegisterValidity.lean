module

public import DifferentialGeometry.Geometry.Boundary.ClosedMemberModel
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
public import DifferentialGeometry.Geometry.Fibration.AdjustmentChoice
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterFamilyAdapter
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.RankExclusion
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollarAlternative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFamilyCentreClosure
import all Mathlib.Geometry.Manifold.Submersion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped BigOperators NNReal ContDiff Manifold Topology ENNReal

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace DifferentialGeometry.MetricGeometry

def isSmoothingModulus (k K : ℕ) (B : ℝ) (Ξ : ℝ → ℝ) : Prop :=
  ∃ θ₁ : ℝ, 0 < θ₁ ∧ Tendsto Ξ (𝓝[>] 0) (𝓝 0) ∧
      ∀ Γ, 0 < Γ → Γ < θ₁ → (∃ m : ℕ, Ξ Γ = (1 / 2 : ℝ) ^ (m + 4)) ∧
      ((∃ F : ℕ → ℝ, (∀ m, 0 ≤ F m) ∧
          ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
          δ₀ ≤ (Ξ Γ) / (3 * finiteCloudJetBudget F C K) ∧ Γ ≤ δ₀ ∧
          ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
            [FiniteDimensional ℝ H] (S T : Set H), S ⊆ T → TotallyBounded S →
            ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
            (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
            ∀ rmin R δ : ℝ, 0 < rmin →
            (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
            0 < δ → δ ≤ δ₀ →
            (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * (Ξ Γ)⁻¹ * max (r y) (r x) →
              r x / B ≤ r y ∧ r y ≤ B * r x) →
            (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / δ))
              ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / δ)) ≤
                ENNReal.ofReal (δ * r x)) →
            ∃ (I : Set H) (hI : I.Finite), I ⊆ S ∧
              I.PairwiseDisjoint (fun i => ball i (r i)) ∧
              (∀ x ∈ S, ∃ i ∈ I, r x ≤ 2 * r i ∧ dist x i < 3 * r i) ∧
              ((⋃ x ∈ S, ball x (8 * (Ξ Γ)⁻¹ * r x)) ⊆
                ⋃ i ∈ I, ball i (20 * (Ξ Γ)⁻¹ * r i)) ∧
              let w : H → H → ℝ := fun i y =>
                  ballCutoff i (40 * (Ξ Γ)⁻¹ * r i) (2 * (40 * (Ξ Γ)⁻¹ * r i)) y /
                  (∑ a ∈ hI.toFinset,
                    ballCutoff a (40 * (Ξ Γ)⁻¹ * r a) (2 * (40 * (Ξ Γ)⁻¹ * r a)) y)
              let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2),
                  Module.End.eigenspace
                  (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
              let η : H → H := fun y => (Q y).starProjection
                (y - ∑ i ∈ hI.toFinset, w i y • i)
              let U : Set H := ⋃ i ∈ I, ball i (20 * (Ξ Γ)⁻¹ * r i)
              let Z : Set H := {z | z ∈ U ∧ η z = 0}
              (IsProperMap (fun z : Z => (⟨z.1, z.2.1⟩ : U)) ∧
                ∃ cs : ChartedSpace (Fin k → ℝ) Z,
                  let _ := cs
                  IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z ∧
                  _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞
                    (Subtype.val : Z → H) ∧
                  let V : S → TopologicalSpace.Opens H := fun x => ⟨ball (x : H) (r x), isOpen_ball⟩
                  let Ω : TopologicalSpace.Opens H :=
                    ⟨⋃ x, (V x : Set H), isOpen_iUnion (fun x => (V x).isOpen)⟩
                  ∃ p : C^∞⟮𝓘(ℝ, H), Ω; 𝓘(ℝ, Fin k → ℝ), Z⟯,
                    _root_.Manifold.IsSubmersion 𝓘(ℝ, H) 𝓘(ℝ, Fin k → ℝ) ∞ p ∧
                    (∀ z : Ω, IsMinOn (fun y => dist (z : H) y) Z (p z : H) ∧
                      (∀ y ∈ Z, IsMinOn (fun w => dist (z : H) w) Z y → y = (p z : H))) ∧
                    (∀ x : S, ∀ z : V x,
                      ‖(p ⟨(z : H), mem_iUnion.mpr ⟨x, z.property⟩⟩ : H) -
                        ((x : H) + (P x).starProjection ((z : H) - x))‖ ≤ (Ξ Γ) * r x ∧
                      (let D : H →L[ℝ] H :=
                        mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (fun y : Ω => (p y : H))
                          ⟨(z : H), mem_iUnion.mpr ⟨x, z.property⟩⟩
                      ‖D - (P x).starProjection‖ ≤ (Ξ Γ))) ∧
                    (let pAmbient : H → H := nearestAmbientExtension Ω Z p
                     ∀ x : S, ∀ z ∈ ball (x : H) (r x), ∀ j : ℕ,
                       ‖iteratedFDeriv ℝ j
                         (fun y => pAmbient y - ((x : H) + (P x).starProjection (y - x))) z‖ ≤
                           C j * δ * r x * ((r x)⁻¹) ^ j) ∧
                    (let pAmbient : H → H := nearestAmbientExtension Ω Z p
                     ∀ x : S, ∀ z ∈ ball (x : H) (r x), ∀ j ≤ K,
                       ‖iteratedFDeriv ℝ j
                         (fun y => pAmbient y - ((x : H) + (P x).starProjection (y - x))) z‖ ≤
                           ((Ξ Γ) / 3) * r x * ((r x)⁻¹) ^ j) ∧
                    (∀ z : Z, ∀ hz : (z : H) ∈ Ω, p ⟨(z : H), hz⟩ = z) ∧
                    (∀ x : S, ∀ z : Z, (z : H) ∈ ball (x : H) (r x) →
                      ‖actualZeroSetNormalProjector k Z z - (P x)ᗮ.starProjection‖ ≤ (Ξ Γ))) ∧
              (let N : Set H := ⋃ x ∈ S, ball x (r x);
                IsProperMap (Subtype.val : {z : N | (z : H) ∈ Z} → N)) ∧
              (Z ⊆ ⋃ q ∈ T, ball q ((Ξ Γ) * r q)) ∧
              (∀ x ∈ S,
                hausdorffEDist (((fun y => (r x)⁻¹ • (y - x)) '' T) ∩ closedBall 0 (Ξ Γ)⁻¹)
                    (((fun y => (r x)⁻¹ • (y - x)) '' Z) ∩ closedBall 0 (Ξ Γ)⁻¹) ≤
                    ENNReal.ofReal (7 * (Ξ Γ) / 16) ∧
                  hausdorffEDist (((fun y => (r x)⁻¹ • (y - x)) '' T) ∩ ball 0 (Ξ Γ)⁻¹)
                    (((fun y => (r x)⁻¹ • (y - x)) '' Z) ∩ ball 0 (Ξ Γ)⁻¹) ≤
                    ENNReal.ofReal (7 * (Ξ Γ) / 16)) ∧
              ∃ g : ∀ x : S, P x → (P x)ᗮ, ∀ x : S,
                ContDiffOn ℝ ∞ (g x) (ball 0 (4 * (Ξ Γ)⁻¹ * r x)) ∧
                (∀ t ∈ ball (0 : P x) (4 * (Ξ Γ)⁻¹ * r x), ‖g x t‖ ≤ r x / 4 ∧
                  (x : H) + orthogonalCoordinateSum (P x) (t, g x t) ∈ Z) ∧
                (∀ t ∈ ball (0 : P x) (4 * (Ξ Γ)⁻¹ * r x),
                  ∀ n ∈ closedBall (0 : (P x)ᗮ) (r x),
                  η ((x : H) + orthogonalCoordinateSum (P x) (t, n)) = 0 ↔ n = g x t) ∧
                (∀ m t, t ∈ ball (0 : P x) (4 * (Ξ Γ)⁻¹ * r x) → ∀ j, j ≤ m →
                  ‖iteratedFDeriv ℝ j (g x) t‖ ≤ F m * δ * r x * ((r x)⁻¹) ^ j) ∧
                Z ∩ ball (x : H) (3 * (Ξ Γ)⁻¹ * r x) =
                  {z : H | ∃ t ∈ ball (0 : P x) (4 * (Ξ Γ)⁻¹ * r x),
                    z = (x : H) + orthogonalCoordinateSum (P x) (t, g x t)} ∩
                      ball (x : H) (3 * (Ξ Γ)⁻¹ * r x) ∧
                (∀ t ∈ ball (0 : P x) (4 * (Ξ Γ)⁻¹ * r x), ∀ j ≤ K + 1,
                  ‖iteratedFDeriv ℝ j (g x) t‖ ≤ ((Ξ Γ) / 3) * r x * ((r x)⁻¹) ^ j)))

theorem exists_smoothing_modulus (k K : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ Ξ : ℝ → ℝ, isSmoothingModulus k K B Ξ := by
  obtain ⟨θ₁, hθ₁, Ξ, hΞ, h⟩ := modulus_row.{0} k K B hB
  exact ⟨Ξ, θ₁, hθ₁, hΞ, h⟩

end DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.MetricGeometry

universe u

def hasTwoDimensionalLimitModel (σ Λ w : ℝ) {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
    (M : Boundary.ClosedModel W g) : Prop :=
  ∀ (p : M.X) (ρ : ℝ) (hρ : 0 < ρ), firstVolumeScale M.gX p w / 2 ≤ ρ →
    ρ ≤ 2 * firstVolumeScale M.gX p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) →
    ∃ (Y : Type) (mY : MetricSpace Y),
      letI := mY
      ∃ q : Y, CompleteSpace Y ∧ ProperSpace Y ∧ dimH (univ : Set Y) ≤ 2 ∧
        fourPointComparison 0 (univ : Set Y) ∧
        (∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
          f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
          ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
        Nonempty (@KleinerLottApprox M.X Y (M.mX.rescale ρ⁻¹ (inv_pos.mpr hρ)) mY p q
          σ)

theorem eventually_has_two_dimensional_limit_model {σ Λ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hΛ : 0 < Λ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (Wseq : ℕ → CompactCarrier.{u})
        (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
        (M : ∀ m, Boundary.ClosedModel (Wseq m) (gseq m)) (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ m (p : (M m).X), ENNReal.ofReal (α m * firstVolumeScale (M m).gX p (α m)⁻¹) ≤
          curvatureRadius (M m).gX p) →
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
  ρ_bounds : ∀ p, firstVolumeScale M.gX p R.later.scale.w / 2 < ρ p ∧
    ρ p < 2 * firstVolumeScale M.gX p (closedWPrime R.later.scale)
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
    ENNReal.ofReal (T.H m * firstVolumeScale (gseq m) p (T.H m)⁻¹) ≤ curvatureRadius (gseq m) p ∧
    ∀ v, 0 < v → v < 4 * Real.pi / 3 → (T.H m)⁻¹ ≤ v → ∀ C, 0 < C → C < T.H m → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (gseq m) p (C * firstVolumeScale (gseq m) p v),
        curvatureDerivativeNorm (gseq m) k y ≤
          boundaryDerivativeConstant A K C v * (firstVolumeScale (gseq m) p v ^ (k + 2))⁻¹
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
    ENNReal.ofReal (T.H m * firstVolumeScale M.gX p (T.H m)⁻¹) ≤ curvatureRadius M.gX p ∧
    ∀ v, 0 < v → v < 4 * Real.pi / 3 → (T.H m)⁻¹ ≤ v → ∀ C, 0 < C → C < T.H m → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf M.gX p (C * firstVolumeScale M.gX p v),
        curvatureDerivativeNorm M.gX k y ≤
          boundaryDerivativeConstant A K C v * (firstVolumeScale M.gX p v ^ (k + 2))⁻¹ := by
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
    ENNReal.ofReal (((m : ℝ) + 2) * firstVolumeScale (gseq m) p ((m : ℝ) + 2)⁻¹) ≤
      curvatureRadius (gseq m) p ∧
    ∀ v, 0 < v → v < 4 * Real.pi / 3 → ((m : ℝ) + 2)⁻¹ ≤ v → ∀ C, 0 < C → C < (m : ℝ) + 2 →
      ∀ k ≤ K, ∀ y ∈ riemannianBallOf (gseq m) p (C * firstVolumeScale (gseq m) p v),
        curvatureDerivativeNorm (gseq m) k y ≤
          boundaryDerivativeConstant A K C v * (firstVolumeScale (gseq m) p v ^ (k + 2))⁻¹ := by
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
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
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
    (∀ p, firstVolumeScale g p w / 2 < ρ p ∧
      ρ p < 2 * firstVolumeScale g p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3))) ∧
    (∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000) ∧
    letI := Collapse.interiorCharted W
    haveI := interiorManifoldT W
    ∃ _ : ConnectedSpace (W.pieceInterior ⊤),
    ∃ ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤),
    ∃ O : Set (W.pieceInterior ⊤), IsOpen O ∧
      {x : W.pieceInterior ⊤ | ENNReal.ofReal 4 ≤ distanceToBoundary W g x} ⊆ O ∧
      (∀ x ∈ O, ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x) ∧
      (∀ (x : W.pieceInterior ⊤) (v : TangentSpace 𝓘(ℝ, E3) x),
        (pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v) ∧
      letI := inducedMetricSpace ĝ
      ∃ _ : CompleteSpace (W.pieceInterior ⊤),
      ∃ F : LocalChartFamilyWithZeroModelsOn (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
          (fun x => ρ x) (fun x => hρpos x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
          T V {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
          {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x},
        (∀ x : W.pieceInterior ⊤,
          ENNReal.ofReal 5 < distanceToBoundary W g x →
          scaledSplittingRank.{0, 0} (fun y : W.pieceInterior ⊤ => ρ y)
              (fun y => hρpos y) β x =
            @scaledSplittingRank.{0, 0} W.Carrier (inducedMetricSpace g) ρ hρpos β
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
  metric_eq : g₀ = Diffeomorph.pullbackMetricCross g ψ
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
