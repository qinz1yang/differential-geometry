module

public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseRegisterConstruction
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterValidity
public import DifferentialGeometry.Geometry.Collapse.Fibration.GraphModelBlocks
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.UniformZeroWitnesses
import all Mathlib.Geometry.Manifold.Submersion
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Metric Filter Bundle Function
open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open scoped BigOperators NNReal ContDiff Manifold Topology ENNReal

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

namespace DifferentialGeometry.Geometry.Collapse

def smoothingModulusAt (k K : ℕ) (B : ℝ) (Ξ : ℝ → ℝ) (Γ : ℝ) : Prop :=
  (∃ m : ℕ, Ξ Γ = (1 / 2 : ℝ) ^ (m + 4)) ∧
      ((∃ F : ℕ → ℝ, (∀ m, 0 ≤ F m) ∧
          ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
          δ₀ ≤ (Ξ Γ) / (3 * DifferentialGeometry.Geometry.Metric.finiteCloudJetBudget F C K) ∧ Γ ≤ δ₀ ∧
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
                    (let pAmbient : H → H := DifferentialGeometry.Geometry.Metric.nearestAmbientExtension Ω Z p
                     ∀ x : S, ∀ z ∈ ball (x : H) (r x), ∀ j : ℕ,
                       ‖iteratedFDeriv ℝ j
                         (fun y => pAmbient y - ((x : H) + (P x).starProjection (y - x))) z‖ ≤
                           C j * δ * r x * ((r x)⁻¹) ^ j) ∧
                    (let pAmbient : H → H := DifferentialGeometry.Geometry.Metric.nearestAmbientExtension Ω Z p
                     ∀ x : S, ∀ z ∈ ball (x : H) (r x), ∀ j ≤ K,
                       ‖iteratedFDeriv ℝ j
                         (fun y => pAmbient y - ((x : H) + (P x).starProjection (y - x))) z‖ ≤
                           ((Ξ Γ) / 3) * r x * ((r x)⁻¹) ^ j) ∧
                    (∀ z : Z, ∀ hz : (z : H) ∈ Ω, p ⟨(z : H), hz⟩ = z) ∧
                    (∀ x : S, ∀ z : Z, (z : H) ∈ ball (x : H) (r x) →
                      ‖DifferentialGeometry.Geometry.Normal.actualZeroSetNormalProjector k Z z - (P x)ᗮ.starProjection‖ ≤ (Ξ Γ))) ∧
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

theorem isSmoothingModulus_iff_exists_threshold {k K : ℕ} {B : ℝ} {Ξ : ℝ → ℝ} :
    DifferentialGeometry.Geometry.Metric.isSmoothingModulus k K B Ξ ↔ ∃ θ₁ : ℝ, 0 < θ₁ ∧ Tendsto Ξ (𝓝[>] 0) (𝓝 0) ∧
      ∀ Γ, 0 < Γ → Γ < θ₁ → smoothingModulusAt k K B Ξ Γ :=
  Iff.rfl

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric

universe u

def radialConeWitnessAt {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold I3 ∞ X]
    (g : SmoothRiemannianMetric I3 X) (K : ℕ) (ε e δ : ℝ) (p : X) (r s : ℝ)
    (hr : 0 < r) (hs : 0 < s) : Prop :=
  ∃ (N : Type) (mN : MetricSpace N) (cN : ChartedSpace E3 N),
    letI := mN
    letI := cN
    ∃ (_ : IsManifold I3 ∞ N)
      (G : ContMDiffRiemannianMetric I3 ((K - 1 : ℕ) : ℕ∞ω) E3 (TangentSpace I3 : N → Type _))
      (q : N),
      ProperSpace N ∧ ConnectedSpace N ∧
      (letI : RiemannianBundle (fun x : N => TangentSpace I3 x) := ⟨G.toRiemannianMetric⟩
       IsRiemannianManifold I3 N) ∧
      (∀ (x : N) (u₁ u₂ : TangentSpace I3 x), 0 ≤ G.sectionalCurvature x u₁ u₂) ∧
      fourPointComparison 0 (univ : Set N) ∧
      (∀ x y : N, ∃ f : Icc (0 : ℝ) 1 → N, Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧
        f ⟨1, by norm_num⟩ = y ∧ ∀ t₁ t₂, dist (f t₁) (f t₂) = dist x y * dist t₁ t₂) ∧
      ∃ (C : Type) (mC : MetricSpace C) (o : C), Nonempty (RadialConeData o) ∧
        ProperSpace C ∧
        (∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R' : ℝ, ∀ hR' : 0 < R', R₀ ≤ R' →
          Nonempty (@Approximation.KleinerLottApproximation.KleinerLottApprox N C (mN.rescale R'⁻¹ (inv_pos.mpr hR')) mC q o τ)) ∧
      ∃ (Ns : Type) (_ : TopologicalSpace Ns) (_ : ChartedSpace E3 Ns)
        (_ : IsManifold I3 ∞ Ns) (_ : Ns ≃ₜ N),
        (∀ y ∈ Metric.ball p (400 * (s * r)),
          SectionalBoundedBelowAt g y (-((1 / 60) ^ 2 * (s * r)⁻¹ ^ 2))) ∧
        Nonempty (@Approximation.KleinerLottApproximation.KleinerLottApprox X C
          (mX.rescale (s * r)⁻¹ (inv_pos.mpr (mul_pos hs hr))) mC p o δ) ∧
        (letI := mX.rescale (s * r)⁻¹ (inv_pos.mpr (mul_pos hs hr))
        let gR := scaleMetric ((s * r)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (mul_pos hs hr)) 2) g
        ∃ F : X → ℝ, LipschitzWith (Real.toNNReal (1 + ε)) F ∧
          (∃ O : Set X, IsOpen O ∧ {x : X | 3 / 40 ≤ dist x p ∧ dist x p ≤ 11} ⊆ O ∧
            ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ F O) ∧
          (∀ x, |F x - Metric.infDist x {p}| < e) ∧
          (∀ x, x ∉ {x : X | 1 / 20 < dist x p ∧ dist x p < 20} →
            F x = Metric.infDist x {p}) ∧
          (∀ x y, |(F x - Metric.infDist x {p}) - (F y - Metric.infDist y {p})| ≤
            ε * dist x y) ∧
          (∀ x, 0 ≤ F x) ∧ F p = 0 ∧
          (∀ q' ∈ {x : X | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10},
            1 - ε ≤ Real.sqrt (gR.inner q' (gradFun gR F q') (gradFun gR F q')) ∧
              Real.sqrt (gR.inner q' (gradFun gR F q') (gradFun gR F q')) ≤ 1 + ε) ∧
          (∀ x, F x ∈ Icc (1 / 5 : ℝ) 2 → 1 / 5 - e < dist x p ∧ dist x p < 2 + e) ∧
          F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ {x : X | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10} ∧
          (∃ O' : Set X, IsOpen O' ∧ F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O' ∧
            ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ F O' ∧ ∀ q' ∈ O', gradFun gR F q' ≠ 0) ∧
          ∃ L : ℝ, 0 ≤ L ∧ (∀ t, |deriv (annularCutoff cutoffProfile) t| ≤ L) ∧
            ContMDiff I3 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (F x)) ∧
            (∀ x, annularCutoff cutoffProfile (F x) ∈ Icc (0 : ℝ) 1) ∧
            (∀ x, F x ∈ Icc (3 / 10 : ℝ) (4 / 5) → annularCutoff cutoffProfile (F x) = 1) ∧
            tsupport (fun x => annularCutoff cutoffProfile (F x)) ⊆
              {x : X | 1 / 5 - e < dist x p ∧ dist x p < 9 / 10 + e} ∧
            ∀ q', Real.sqrt (gR.inner q'
              (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q')
              (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q')) ≤ L * (1 + ε)) ∧
        ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2, ∃ Ψ : PartialDiffeomorph I3 I3 X Ns ∞,
          Ψ.source = Metric.ball p (ρ' * (s * r)) ∧ Ψ.target = univ

def radialConeWitness {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold I3 ∞ X]
    [CompactSpace X] (g : SmoothRiemannianMetric I3 X) (K : ℕ) (Λ w ε e T V δ : ℝ) : Prop :=
  ∀ (p : X) (r : ℝ) (hr : 0 < r), r ≤ 2 * Volume.firstVolumeScale g p (w / (2 * (1 + 2 * Λ⁻¹) ^ 3)) →
    ∃ s ∈ Icc T V, ∃ hs : 0 < s, radialConeWitnessAt g K ε e δ p r s hr hs

theorem witness
    {X : ℕ → Type} [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
    [∀ i, IsManifold I3 ∞ (X i)] [∀ i, CompactSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric I3 (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {α : ℕ → ℝ} (hα : Tendsto α atTop atTop)
    (hstand : ∀ i (p : X i), ENNReal.ofReal (α i * Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
      CurvatureRadius.curvatureRadius (g i) p) (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v)
    (hder : ∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
      ∀ C, 0 < C → C < α i → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (g i) p (C * Volume.firstVolumeScale (g i) p v),
        curvatureDerivativeNorm (g i) k y ≤
          A C v * (Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹)
    {Λ w : ℝ} (hΛ : 0 < Λ) (hw : 0 < w) (hwc : w < 4 * Real.pi / 3)
    {ε δ' e T : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ' : 0 < δ') (he : 0 < e)
    (he1 : e < 1 / 40) :
    ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧
      ∀ᶠ i in atTop, radialConeWitness (g i) K Λ w ε e T V δ :=
  uniform_joint_zero_witnesses g hmetric hα hstand K hK A hA hder hΛ hw hwc hε hε1 hδ' he
    he1

def noThreeSplittingOnCollapseScaleWindow {D : ClosedEarlyData} {T : ClosedCollapseThresholds D} (R : ClosedCollapseRegister D T)
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
    (M : Boundary.ClosedModel W g) : Prop :=
  ∀ (p : M.X) (ρ : ℝ) (hρ : 0 < ρ), Volume.firstVolumeScale M.gX p R.later.scale.w / 2 ≤ ρ →
    ρ ≤ 2 * Volume.firstVolumeScale M.gX p (closedWPrime R.later.scale) →
    ¬ @Approximation.SplittingRank.HasEuclideanSplitting.{0, 0} M.X (M.mX.rescale ρ⁻¹ (inv_pos.mpr hρ)) p 3
      R.later.excl.β₃

theorem noThreeSplittingOnCollapseScaleWindow_of_metric_model {D : ClosedEarlyData} {T : ClosedCollapseThresholds D}
    (R : ClosedCollapseRegister D T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g)
    (hσ : R.later.err.σcol ≤ threeSplittingExclusionThreshold.{0, 0})
    (hβ : R.later.excl.β₃ ≤ threeSplittingExclusionThreshold.{0, 0})
    (h : hasTwoDimensionalLimitModel R.later.err.σcol R.later.scale.Λ R.later.scale.w M) :
    noThreeSplittingOnCollapseScaleWindow R M := by
  intro p ρ hρ h1 h2
  obtain ⟨Y, mY, q, hc, -, hdim, hcomp, hseg, ⟨f⟩⟩ := h p ρ hρ h1 h2
  let := M.mX.rescale ρ⁻¹ (inv_pos.mpr hρ)
  exact threeSplittingExclusionThreshold_excludes q hseg hdim hcomp hσ hβ f

section ZeroInstances

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold I3 ∞ X] [CompactSpace X]
  {g : SmoothRiemannianMetric I3 X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

instance LocalChartAtlas.instMetricSpaceN
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

instance LocalChartAtlas.instChartedSpaceN
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

instance LocalChartAtlas.instMetricSpaceC
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

end ZeroInstances

structure WitnessedClosedFamilyInstance (K : ℕ) {D : ClosedEarlyData} {T : ClosedCollapseThresholds D}
    (R : ClosedCollapseRegister D T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ) where
  ρ : M.X → ℝ
  ρ_pos : ∀ p, 0 < ρ p
  ρ_bounds : ∀ p, Volume.firstVolumeScale M.gX p R.later.scale.w / 2 < ρ p ∧
    ρ p < 2 * Volume.firstVolumeScale M.gX p (closedWPrime R.later.scale)
  family : LocalChartFamilyWithZeroCurvatureAndEdgeSections M.X M.gX M.hmetric ρ ρ_pos R.later.scale.Λ R.β R.later.excl.Δ
    R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
    R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
    R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
    R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz
  witness : radialConeWitness M.gX K R.later.scale.Λ R.later.scale.w εr R.later.err.co.e₀
    R.later.split.T₀ R.later.split.V δ
  selected : ∀ c (hc : c ∈ family.zero.centres), ∃ s ∈ Icc R.later.split.T₀ R.later.split.V,
    ∃ hs : 0 < s, (family.zero.zero c hc).radius = s * ρ c ∧
      radialConeWitnessAt M.gX K εr R.later.err.co.e₀ δ c (ρ c) s (ρ_pos c) hs

def witnessedClosedFamilyOnTail (K : ℕ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier) {D : ClosedEarlyData}
    {T : ClosedCollapseThresholds D} (R : ClosedCollapseRegister D T) (εr δ' Λz : ℝ) : Prop :=
  0 < εr ∧ εr < 1 / 4 ∧ εr < R.later.err.co.ε₀ ∧ 0 < δ' ∧ 0 < Λz ∧
    20 * Λz ≤ T.T₀Low R.stage R.later.circle R.later.excl R.later.err R.later.scale
      R.later.split.b R.later.split.β₁ ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∀ m, R.later.tail ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
      Nonempty (WitnessedClosedFamilyInstance K R M δ εr Λz) ∧
        hasTwoDimensionalLimitModel R.later.err.σcol R.later.scale.Λ R.later.scale.w M ∧ noThreeSplittingOnCollapseScaleWindow R M

def witnessedClosedFamilyAt (K : ℕ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier) {D : ClosedEarlyData}
    (T : ClosedCollapseThresholds D) : Prop :=
  ∃ εrF δ'F ΛzF : ClosedStage D → ClosedCircleParameters → ClosedExclusions → ClosedErrorParameters →
      ClosedScales → ℝ → ℝ → ℝ,
    ∀ R : ClosedCollapseRegister D T,
      witnessedClosedFamilyOnTail K Wseq gseq R
        (εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (δ'F R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)
        (ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
          R.later.split.β₁)

structure PartialClosedThresholdValidity (K : ℕ) (A : ℝ → ℝ) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (D : ClosedEarlyData) (T : ClosedCollapseThresholds D) : Prop where
  N_ge : gafMultiplicity ≤ D.N
  P_ge : cgpProfileBound ≤ D.P
  P_ge_sgp : sgpProfileBound ≤ D.P
  P_ge_zero : zeroProfileBound ≤ D.P
  L₀_ge : gafDerivativeBound ≤ D.L₀
  Ξ_isSmoothingModulus : ∀ j, isSmoothingModulus (gafStageDim j) K (5 / 3) (D.Ξ j)
  Ξ_range : ∀ (st : ClosedStage D) j, smoothingModulusAt (gafStageDim j) K (5 / 3) (D.Ξ j) (st.Γ j)
  threeSplittingExclusionBound_le : T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0}
  I₁_eq : T.I₁ = ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2
  standing : ∀ m (p : (Wseq m).Carrier),
    ENNReal.ofReal (T.H m * Volume.firstVolumeScale (gseq m) p (T.H m)⁻¹) ≤ CurvatureRadius.curvatureRadius (gseq m) p ∧
    ∀ v, 0 < v → v < 4 * Real.pi / 3 → (T.H m)⁻¹ ≤ v → ∀ C, 0 < C → C < T.H m → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf (gseq m) p (C * Volume.firstVolumeScale (gseq m) p v),
        curvatureDerivativeNorm (gseq m) k y ≤
          boundaryDerivativeConstant A K C v * (Volume.firstVolumeScale (gseq m) p v ^ (k + 2))⁻¹
  family : (∀ m, Boundary.ClosedMemberFacts (Wseq m)) → witnessedClosedFamilyAt K Wseq gseq T

namespace PartialClosedThresholdValidity

variable {K : ℕ} {A : ℝ → ℝ} {Wseq : ℕ → CompactCarrier.{u}}
  {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier}
  {D : ClosedEarlyData} {T : ClosedCollapseThresholds D}

theorem exists_family_on_tail (hv : PartialClosedThresholdValidity K A Wseq gseq D T)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m)) (R : ClosedCollapseRegister D T) :
    ∃ N : ℕ, R.later.tail ≤ N ∧ ∃ δ εr Λz : ℝ, 20 * Λz ≤ R.later.split.T₀ ∧ ∀ m, N ≤ m →
      ∃ M : Boundary.ClosedModel (Wseq m) (gseq m), Nonempty (WitnessedClosedFamilyInstance K R M δ εr Λz) := by
  obtain ⟨εrF, δ'F, ΛzF, h⟩ := hv.family hf
  obtain ⟨-, -, -, -, -, hT, δ, -, -, ht⟩ := h R
  refine ⟨R.later.tail, le_rfl, δ, _, _, hT.trans ((le_max_right _ _).trans R.later.T₀_ge),
    fun m hm => (ht m hm).imp fun _ hM => hM.1⟩

theorem standing_on_model (hv : PartialClosedThresholdValidity K A Wseq gseq D T)
    (m : ℕ) (M : Boundary.ClosedModel (Wseq m) (gseq m)) (p : M.X) :
    ENNReal.ofReal (T.H m * Volume.firstVolumeScale M.gX p (T.H m)⁻¹) ≤ CurvatureRadius.curvatureRadius M.gX p ∧
    ∀ v, 0 < v → v < 4 * Real.pi / 3 → (T.H m)⁻¹ ≤ v → ∀ C, 0 < C → C < T.H m → ∀ k ≤ K,
      ∀ y ∈ riemannianBallOf M.gX p (C * Volume.firstVolumeScale M.gX p v),
        curvatureDerivativeNorm M.gX k y ≤
          boundaryDerivativeConstant A K C v * (Volume.firstVolumeScale M.gX p v ^ (k + 2))⁻¹ := by
  obtain ⟨h1, h2⟩ := hv.standing m (M.ψ p)
  refine ⟨by rw [M.firstVolumeScale_eq, M.curvatureRadius_eq]; exact h1, ?_⟩
  intro v hv0 hvc hvH C hC hCH k hk y hy
  rw [M.ball_eq_preimage, M.firstVolumeScale_eq] at hy
  rw [M.curvatureDerivativeNorm_eq, M.firstVolumeScale_eq]
  exact h2 v hv0 hvc hvH C hC hCH k hk (M.ψ y) hy

theorem β_three_le (hv : PartialClosedThresholdValidity K A Wseq gseq D T)
    (R : ClosedCollapseRegister D T) : R.β 3 ≤ threeSplittingExclusionThreshold.{0, 0} := by
  rw [ClosedCollapseRegister.β_three]
  exact (R.later.β₃_lt.trans_le hv.threeSplittingExclusionBound_le).le

theorem Ξ_dyadic (hv : PartialClosedThresholdValidity K A Wseq gseq D T)
    (st : ClosedStage D) (j : Fin 3) : ∃ n : ℕ, D.Ξ j (st.Γ j) = (1 / 2 : ℝ) ^ (n + 4) :=
  (hv.Ξ_range st j).1

theorem vStar_eq (hv : PartialClosedThresholdValidity K A Wseq gseq D T)
    (R : ClosedCollapseRegister D T) :
    closedCollapseVStar T R.later.scale = R.later.scale.w / (2 * (1 + 2 * R.later.scale.Λ⁻¹) ^ 3) /
      (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) := by
  rw [closedCollapseVStar, hv.I₁_eq, closedWPrime]

end PartialClosedThresholdValidity

end DifferentialGeometry.Geometry.Collapse
