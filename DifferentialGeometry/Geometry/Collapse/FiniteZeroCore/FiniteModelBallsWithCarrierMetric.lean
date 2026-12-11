module

public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.FiniteModelBallsWithCarrier
public import DifferentialGeometry.Geometry.Metric.Pullback.CarrierRechartRiemannianUnitRadial
public import DifferentialGeometry.Geometry.Metric.Approximation.IsometryTransport
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBoundScaling
public import DifferentialGeometry.Topology.Manifold.LinearRechart
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Basic.FunLike.Equiv
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Set.Image
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Order.Notation
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Instances.ZMultiples
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.Separation.Regular

open DifferentialGeometry.Geometry.Comparison.FiniteSoul
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric Function
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Comparison.FiniteSoul
open DifferentialGeometry.Topology (TransportedCarrier)
open DifferentialGeometry.Geometry.Metric.Approximation

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
local notation "E2" => EuclideanSpace ℝ (Fin 2)

section Package

variable {X : ℕ → Type} [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
  [∀ i, IsManifold I3 ∞ (X i)] [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]

theorem exists_carrierRechart_pointedGHConverges
    {N : Type} [MetricSpace N] [ProperSpace N] [ChartedSpace E3 N] [IsManifold I3 ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace I3 x)] [IsRiemannianManifold I3 N]
    {r : ℕ∞} (hr : 6 ≤ r)
    (G : ContMDiffRiemannianMetric I3 ((r : ℕ∞ω) + 1) E3 (TangentSpace I3 : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace I3 x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (g : ∀ i, SmoothRiemannianMetric I3 (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (q : N) (jN : ∀ i, PartialDiffeomorph I3 I3 N (X i) ∞)
    (hexh : ∀ K : Set N, IsCompact K → ∀ᶠ i in atTop, K ⊆ (jN i).source)
    (hconv : ∀ (x : N) (L : Set E3), IsCompact L → L ⊆ (extChartAt I3 x).target →
      MapConvergence.MapCPConvergenceOn L 1
        (fun i => pullbackMetricCoefficients (g i) ((jN i : N → X i) ∘ (extChartAt I3 x).symm))
        (chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (jN i x) (jN i y) - dist x y| < ε)
    {EB F : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    {B : Type} [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {V : B → Type} [TopologicalSpace (TotalSpace F V)] [∀ s, NormedAddCommGroup (V s)]
    [∀ s, InnerProductSpace ℝ (V s)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EB)]
    (hdimP : Module.finrank ℝ EB + Module.finrank ℝ F = 3)
    (e : TotalSpace F V ≃ₘ^((r - 2 : ℕ∞) : ℕ∞ω)⟮𝓘(ℝ, EB).prod 𝓘(ℝ, F), I3⟯ N)
    (W : (y : TransportedCarrier e.toHomeomorph) → TangentSpace (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) y)
    (hW : ContMDiff (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) (𝓘(ℝ, EB).prod 𝓘(ℝ, F)).tangent ∞
      (fun y => (⟨y, W y⟩ :
        TangentBundle (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) (TransportedCarrier e.toHomeomorph))))
    {ℓ : ℝ}
    (hdu : ∀ y, ℓ < ‖((TransportedCarrier.diffeomorph (IX := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
        e.toHomeomorph).symm y).2‖ →
      mvfderiv (I := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
        (fun y' => ‖((TransportedCarrier.diffeomorph (IX := 𝓘(ℝ, EB).prod 𝓘(ℝ, F))
          e.toHomeomorph).symm y').2‖) y (W y) = 1)
    (hGH : PointedGHConverges (fun i => jN i q) q) :
    ∃ (N' : Type) (mN' : MetricSpace N') (cN' : ChartedSpace E3 N'),
      letI := mN'
      letI := cN'
      ∃ (_ : IsManifold I3 ∞ N') (κ : N' ≃ᵢ N) (jt : ∀ i, PartialDiffeomorph I3 I3 N' (X i) ∞),
        (∀ i, κ.symm q ∈ (jt i).source ∧ jt i (κ.symm q) = jN i q) ∧
        PointedGHConverges (fun i => jt i (κ.symm q)) (κ.symm q) := by
  obtain ⟨N', mN', cN', hMN', _, _, _, _, _, κ, _, _, jt, hpackage⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_carrierRechart_with_unitRadialField hr G hGnorm g hmetric q jN hexh hconv hdist hdimP e W hW hdu
  have hjtpt := hpackage.2.2.2.2.2.2.2.2.1
  refine ⟨N', mN', cN', hMN', κ, jt, hjtpt, ?_⟩
  have hfun : (fun i => jt i (κ.symm q)) = fun i => jN i q := funext fun i => (hjtpt i).2
  exact hfun.symm ▸ pointedGHConverges_of_isometryEquiv κ hGH

end Package

theorem finite_model_ball_type_all_scales_withCarrierMetric
    (K : ℕ) (hK : 10 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (A : ℝ → ℝ)
    {X : ℕ → Type} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
    [∀ i, IsManifold I3 ∞ (X i)] [∀ i, SigmaCompactSpace (X i)] [hXc : ∀ i, CompleteSpace (X i)]
    [∀ i, ConnectedSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric I3 (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (p : ∀ i, X i)
    (hvol : ∀ᶠ i in atTop, ENNReal.ofReal v ≤
      riemannianVolumeMeasure I3 (X i) (g i) (riemannianBallOf (g i) (p i) r))
    (hcurv : ∀ R > 0, ∀ᶠ i in atTop, ∀ k ≤ K, ∀ y ∈ riemannianBallOf (g i) (p i) R,
      CurvatureOperator.Derivatives.curvDerivNorm k (g i) y ≤ A R)
    {η L : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0)) (hL : Tendsto L atTop atTop)
    (hsec : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) (L i),
      SectionalBoundedBelowAt (g i) y (-η i)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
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
        PointedGHConverges (fun j => p (k j)) q ∧
        ∃ (C : Type) (mC : MetricSpace C) (o : C), Nonempty (DifferentialGeometry.Geometry.Metric.RadialConeData o) ∧ ProperSpace C ∧
          (∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R' : ℝ, ∀ hR' : 0 < R', R₀ ≤ R' →
            Nonempty (@KleinerLottApproximation.KleinerLottApprox N C (mN.rescale R'⁻¹ (inv_pos.mpr hR')) mC q o τ)) ∧
        ∃ (Ns : Type) (_ : TopologicalSpace Ns) (_ : ChartedSpace E3 Ns)
          (_ : IsManifold I3 ∞ Ns) (_ : Ns ≃ₜ N), ∃ R₀ : ℝ, 0 < R₀ ∧
          (∀ R : ℝ, R₀ ≤ R → ∀ᶠ j in atTop, ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2,
            ∃ Ψ : PartialDiffeomorph I3 I3 (X (k j)) Ns ∞,
              Ψ.source = Metric.ball (p (k j)) (ρ' * R) ∧ Ψ.target = univ) ∧
          ((CompactSpace Ns ∧ (∀ᶠ j in atTop, ∀ x : X (k j), dist (p (k j)) x < R₀) ∧
            ∃ G' : ContMDiffRiemannianMetric I3 ((K - 1 : ℕ) : ℕ∞ω) E3 (TangentSpace I3 : Ns → Type _),
              ∀ (x : Ns) (u₁ u₂ : TangentSpace I3 x), 0 ≤ G'.sectionalCurvature x u₁ u₂) ∨
           ∃ u : Ns → ℝ,
            (∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R → ∀ᶠ j in atTop,
              ∀ (ηs : X (k j) → ℝ) (eη : ℝ), eη < 1 / 40 →
              (letI := (mX (k j)).rescale R⁻¹ (inv_pos.mpr hR)
              (∀ x, |ηs x - dist (p (k j)) x| < eη) ∧
                LipschitzWith (1 / 64 : ℝ≥0) (fun x => ηs x - dist (p (k j)) x) ∧
                ∃ Wi : Set (X (k j)), IsOpen Wi ∧
                  (∀ x, 1 / 10 ≤ dist (p (k j)) x → dist (p (k j)) x ≤ 10 → x ∈ Wi) ∧
                  ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ ηs Wi) →
              ∀ ρ ∈ Icc (1 / 5 : ℝ) 2, ∃ T : ℝ, 0 < T ∧
                ∃ Ψ : PartialDiffeomorph I3 I3 (X (k j)) Ns ∞,
                  {y | ηs y ≤ ρ} ⊆ Ψ.source ∧ Ψ '' {y | ηs y ≤ ρ} = {x | u x ≤ T}) ∧
            ((∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
                (_ : FiniteDimensional ℝ F) (V : (Fin 0 → ℝ) → Type)
                (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
                (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
                (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, Fin 0 → ℝ))
                (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 0 → ℝ) ∞ F V)
                (D : Diffeomorph (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Ns ∞),
                Module.finrank ℝ F = 3 ∧ ∀ x, u x = ‖(D.symm x).2‖) ∨
             (∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
                (_ : FiniteDimensional ℝ F) (V : AddCircle (1 : ℝ) → Type)
                (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
                (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
                (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℝ))
                (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ F V)
                (D : Diffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Ns ∞),
                Module.finrank ℝ F = 2 ∧ ∀ x, u x = ‖(D.symm x).2‖) ∨
             ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace E2 B)
                (_ : IsManifold (𝓡 2) ∞ B) (_ : CompactSpace B) (_ : T2Space B)
                (_ : ConnectedSpace B)
                (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
                (_ : FiniteDimensional ℝ F) (V : B → Type)
                (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
                (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
                (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V (𝓡 2))
                (_ : IsContMDiffRiemannianBundle (𝓡 2) ∞ F V)
                (D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Ns ∞),
                Module.finrank ℝ F = 1 ∧ (∀ x, u x = ‖(D.symm x).2‖) ∧
                ∃ nB : ℕ∞ω, 2 ≤ nB ∧
                  ∃ kB : ContMDiffRiemannianMetric (𝓡 2) nB E2 (TangentSpace (𝓡 2) : B → Type _),
                    ∀ (x : B) (u₁ u₂ : TangentSpace (𝓡 2) x),
                      0 ≤ kB.sectionalCurvature x u₁ u₂)) := by
  have instXOne_LPA02 : ∀ i, IsManifold I3 1 (X i) := fun i => inferInstance
  have instXTangentT2_LPA02 : ∀ i, T2Space (TangentBundle I3 (X i)) :=
    fun i => inferInstance
  have instNZ_LPA02 : NeZero (Module.finrank ℝ E3) :=
    ⟨by rw [finrank_euclideanSpace_fin]; norm_num⟩
  obtain ⟨φ, hφ, N, mN, cN, hMN, G, q, j, hprop, hconn, hRiem, hGH, hpt, hexh, hconv, hdist,
      hcov, hsecG⟩ :=
    exists_finite_cheeger_gromov_limit_with_nonneg_sectional_of_eventual_bounds 3 K
      (by norm_num) (by omega) hr hv A g hmetric p hvol hcurv hη hL hsec
  have instSubXOne_LPA02 : ∀ i, IsManifold I3 1 (X (φ i)) :=
    fun i => instXOne_LPA02 (φ i)
  have instSubXTangentT2_LPA02 : ∀ i, T2Space (TangentBundle I3 (X (φ i))) :=
    fun i => instXTangentT2_LPA02 (φ i)
  have instNOne_LPA02 : IsManifold I3 1 N := inferInstance
  have instNTangentT2_LPA02 : T2Space (TangentBundle I3 N) := inferInstance
  obtain ⟨C, mC, o, ⟨Hc⟩, hCp, -, -, hcone⟩ :=
    exists_finite_cone_package_of_limit (by omega : 3 ≤ K) G hRiem hsecG q
  obtain ⟨Hb, hHb, hsecM⟩ := DifferentialGeometry.Geometry.Comparison.exists_curvature_scale_along_of_eventual g hmetric p hη hL hsec hφ
  refine ⟨φ, hφ, N, mN, cN, hMN, G, q, hprop, hconn, hRiem, hsecG, hGH, C, mC, o, ⟨Hc⟩, hCp,
    hcone, ?_⟩
  by_cases hc : CompactSpace N
  · obtain ⟨R₃, hR₃, h3⟩ := exists_scale_eventually_compact_model_type_of_finite_limit
      (X := fun i => X (φ i)) (by omega : 1 ≤ K) (fun i => g (φ i)) (fun i => hmetric (φ i))
      (fun i => p (φ i)) G q j hpt hexh hconv hdist
    refine ⟨N, inferInstance, cN, hMN, Homeomorph.refl N, R₃, hR₃, h3, Or.inl ⟨hc, ?_, G, hsecG⟩⟩
    filter_upwards [h3 R₃ le_rfl] with i hi x
    obtain ⟨Ψ, hΨs, hΨt⟩ := hi (1 / 5) ⟨le_rfl, by norm_num⟩
    have hsrc : Ψ.toPartialEquiv.symm '' Ψ.target = Ψ.source :=
      Ψ.toPartialEquiv.symm_image_target_eq_source
    have hcpt : IsCompact Ψ.source := by
      rw [← hsrc, hΨt]
      refine isCompact_univ.image_of_continuousOn ?_
      have h := Ψ.symm.contMDiffOn.continuousOn
      rw [PartialDiffeomorph.symm_source, hΨt] at h
      exact h
    have hne : Ψ.source.Nonempty := ⟨p (φ i), by
      rw [hΨs]; exact mem_ball_self (by positivity)⟩
    have huniv := (IsClopen.eq_univ ⟨hcpt.isClosed, Ψ.open_source⟩ hne)
    have hx : x ∈ Ψ.source := huniv ▸ mem_univ x
    rw [hΨs, mem_ball, dist_comm] at hx
    linarith
  · have hnc : NoncompactSpace N := not_compactSpace_iff.mp hc
    let rbN_LPA02 : RiemannianBundle (fun x : N => TangentSpace I3 x) := ⟨G.toRiemannianMetric⟩
    have instRM_LPA02 : IsRiemannianManifold I3 N := hRiem
    have hGnorm : ∀ (z : N) (w : TangentSpace I3 z),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner z w w)) := by
      intro z w
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      rfl
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 10 := ⟨K - 10, by omega⟩
    have hr8 : (3 : ℕ∞) ≤ ((m + 8 : ℕ) : ℕ∞) := by exact_mod_cast (show 3 ≤ m + 8 by omega)
    have hr2 : (2 : ℕ∞) ≤ ((m + 8 : ℕ) : ℕ∞) := by exact_mod_cast (show 2 ≤ m + 8 by omega)
    let G8 : ContMDiffRiemannianMetric I3 ((((m + 8 : ℕ) : ℕ∞) : ℕ∞ω) + 1) E3
        (TangentSpace I3 : N → Type _) := G
    have hGnorm8 : ∀ (z : N) (w : TangentSpace I3 z),
        ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G8.inner z w w)) := hGnorm
    have hsec8 : ∀ (x : N) (v w : TangentSpace I3 x), 0 ≤ G8.sectionalCurvature x v w := hsecG
    obtain ⟨jN, hjNpt, -, -, hjNexh, hjNconv, hjNdist, -⟩ :=
      exists_smooth_comparison_maps_of_finite_limit (X := fun i => X (φ i)) (by omega)
        (fun i => g (φ i)) (fun i => hmetric (φ i)) (fun i => p (φ i)) G q j hpt hexh hconv
        hdist
    obtain ⟨S, hSne, hSc, hSconn, -, hslice, -, hd3, htg, hout, ε₀, hε₀, ψ, hψs, hψ, hψexp, -,
        hdS, -, -⟩ := exists_finite_soul_strict_outward_tube_data G8 hr8 hGnorm8 hsec8
    have finish : ∀ {d : ℕ} (_ : IsEmbeddedSliceOfOrder I3 ((((m + 8 : ℕ) : ℕ∞)) : ℕ∞ω) d S)
        (_ : d ≤ 3)
        {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
        (_ : Module.finrank ℝ EB = d)
        {B : Type} [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
        [CompactSpace B] [T2Space B]
        (b : B → N) (_ : ContMDiff 𝓘(ℝ, EB) I3 ((((m + 8 : ℕ) : ℕ∞) - 1 : ℕ∞) : ℕ∞ω) b)
        (_ : Injective b) (_ : range b = S)
        (_ : ∃ R : N → B, (∀ s, R (b s) = s) ∧
          ∀ x ∈ S, ContMDiffAt I3 𝓘(ℝ, EB) ((((m + 8 : ℕ) : ℕ∞) - 1 : ℕ∞) : ℕ∞ω) R x),
        ∃ (N' : Type) (mN' : MetricSpace N') (cN' : ChartedSpace E3 N')
          (_ : IsManifold I3 ∞ N') (_ : N' ≃ᵢ N)
          (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
          (_ : FiniteDimensional ℝ F) (V : B → Type)
          (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
          (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
          (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EB))
          (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ F V)
          (D : Diffeomorph (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) N' ∞),
          Module.finrank ℝ EB + Module.finrank ℝ F = 3 ∧
          ∃ R₃ : ℝ, 0 < R₃ ∧
            (∀ R : ℝ, R₃ ≤ R → ∀ᶠ i in atTop, ∀ ρ ∈ Icc (1 / 5 : ℝ) 2,
              ∃ Ψ : PartialDiffeomorph I3 I3 (X (φ i)) N' ∞,
                Ψ.source = Metric.ball (p (φ i)) (ρ * R) ∧ Ψ.target = univ) ∧
            (∀ R : ℝ, ∀ hR : 0 < R, R₃ ≤ R → ∀ᶠ i in atTop,
              ∀ (ηs : X (φ i) → ℝ) (eη : ℝ), eη < 1 / 40 →
              (letI := (mX (φ i)).rescale R⁻¹ (inv_pos.mpr hR)
              (∀ x, |ηs x - dist (p (φ i)) x| < eη) ∧
                LipschitzWith (1 / 64 : ℝ≥0) (fun x => ηs x - dist (p (φ i)) x) ∧
                ∃ Wi : Set (X (φ i)), IsOpen Wi ∧
                  (∀ x, 1 / 10 ≤ dist (p (φ i)) x → dist (p (φ i)) x ≤ 10 → x ∈ Wi) ∧
                  ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ ηs Wi) →
              ∀ ρ ∈ Icc (1 / 5 : ℝ) 2, ∃ T : ℝ, 0 < T ∧
                ∃ Ψ : PartialDiffeomorph I3 I3 (X (φ i)) N' ∞,
                  {y | ηs y ≤ ρ} ⊆ Ψ.source ∧
                    Ψ '' {y | ηs y ≤ ρ} = {x | ‖(D.symm x).2‖ ≤ T}) := by
      as_aux_lemma =>
        intro d hS hd3' EB instEB1_LPA02 instEB2_LPA02 instEB3_LPA02 hEB B instB1_LPA02
          instB2_LPA02 instB3_LPA02 instB4_LPA02 instB5_LPA02 b hb hbinj hbS hbinv
        obtain ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, ι, hdimP, hι, hιb, hιlin, hιnorm,
            hιν, hιonto⟩ := exists_soul_bundle_data_of_base hr2 G8 hS
              (by rw [finrank_euclideanSpace_fin]; exact hd3') hEB b hb hbS hbinv
        have hdimP' : Module.finrank ℝ EB + Module.finrank ℝ F = 3 := by
          rw [hdimP, finrank_euclideanSpace_fin]
        obtain ⟨X0, ℓ, A₂, eN, hℓ, -, hXB, hmargin, -, W, hW, hWX, -, hdu, -, -, -, -⟩ :=
          noncompact_carrier_data G8 hr8 hGnorm8 hsec8 hSc hSne hout hε₀ ψ hψs hψ hψexp
            hdS b hbinj hbS hbinv ι hι hιb hιlin hιnorm hιν hιonto q
        obtain ⟨N', mN', cN', hMN', rbN', hRM', r', hr', G', κ, D', W', jt, hpN', hG'norm, hκ, hκG,
            -, hW', hW'X, hdu', hjtpt, hjtexh, hjtconv, hjtdist, hjtcov⟩ :=
          DifferentialGeometry.Geometry.Metric.exists_carrierRechart_with_unitRadialField (X := fun i => X (φ i))
            (show (6 : ℕ∞) ≤ ((m + 8 : ℕ) : ℕ∞) by exact_mod_cast (show 6 ≤ m + 8 by omega))
            G8 hGnorm8 (fun i => g (φ i))
            (fun i => hmetric (φ i)) q jN hjNexh
            (fun x L hL hLt => (hjNconv x L hL hLt).mono_order (by omega)) hjNdist hdimP' eN W hW
            hdu
        have hW'dir : ∀ y : N', A₂ ≤ dist (κ.symm q) y →
            ∀ w ∈ G'.finiteMinimizingDirectionsTo {κ.symm q} y,
              G'.inner y (W' y) w ≤ -(1 / 4) := by
          intro y hy w hw
          have hw' := cms3flow2_finiteMinimizingDirectionsTo_map (le_trans (by norm_num) hr')
            (show (2 : ℕ∞) ≤ ((m + 8 : ℕ) : ℕ∞) by exact_mod_cast (show 2 ≤ m + 8 by omega))
            G' hG'norm G8 hGnorm8 (κ : N' → N) hκ (fun a b => κ.dist_eq a b) hκG {κ.symm q} y w hw
          rw [image_singleton, κ.apply_symm_apply] at hw'
          rw [hκG, hW'X, hWX]
          refine hmargin (κ y) ?_ _ hw'
          rw [← κ.apply_symm_apply q, κ.dist_eq]
          exact hy
        have hW'B : ∀ y : N', G'.inner y (W' y) (W' y) ≤ 4 := by
          intro y
          rw [hκG, hW'X, hWX]
          exact hXB (κ y)
        have hcone' := hcone_of_isometryEquiv κ hcone
        have hjtp : ∀ i, jt i (κ.symm q) = p (φ i) := fun i => (hjtpt i).2.trans (hjNpt i).2
        have hGH' : PointedGHConverges (fun i => jt i (κ.symm q)) (κ.symm q) := by
          have h := pointedGHConverges_of_isometryEquiv κ hGH
          have hfun : (fun i => jt i (κ.symm q)) = fun i => p (φ i) := funext hjtp
          rw [hfun]
          exact h
        have hsecM' : ∀ i, ∀ y ∈ Metric.ball (jt i (κ.symm q)) (Hb i),
            SectionalBoundedBelowAt (g (φ i)) y (-((Hb i)⁻¹ ^ 2)) := by
          intro i y hy
          rw [hjtp i] at hy
          exact hsecM i y hy
        obtain ⟨R₃, hR₃, hball⟩ := exists_scale_eventually_open_ball_bundle_type_finite
          (M := fun i => X (φ i))
          (rbM := fun i => ⟨(g (φ i)).toRiemannianMetric⟩)
          (rmM := fun i => isRiemannianManifold_of_aligned (g (φ i)) (hmetric (φ i)))
          (crM := fun i => Bundle.instIsContinuousRiemannianBundle ((g (φ i)).toContinuousRiemannianMetric))
          (finrank_euclideanSpace_fin) (le_trans (by norm_num) hr') G' hG'norm (κ.symm q) Hc
          hcone' (fun i => g (φ i)) (fun i => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle (g (φ i))) jt
          hjtexh hjtconv hjtdist hjtcov hGH' Hb hHb hsecM' D' W' hW' hℓ.le hW'B hW'dir hdu'
        obtain ⟨R₄, hR₄, hclosed⟩ := exists_scale_eventually_sublevel_onto_disc_core
          (M := fun i => X (φ i))
          (rbM := fun i => ⟨(g (φ i)).toRiemannianMetric⟩)
          (rmM := fun i => isRiemannianManifold_of_aligned (g (φ i)) (hmetric (φ i)))
          (crM := fun i => Bundle.instIsContinuousRiemannianBundle ((g (φ i)).toContinuousRiemannianMetric))
          (le_trans (by norm_num) hr') G' hG'norm (κ.symm q) (fun i => g (φ i))
          (fun i => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle (g (φ i))) jt
          hjtexh hjtconv hjtdist hjtcov D' W' hW' hℓ.le hW'B hW'dir hdu'
        refine ⟨N', mN', cN', hMN', κ, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D', hdimP',
          max R₃ R₄, lt_of_lt_of_le hR₃ (le_max_left _ _), fun R hR => ?_, fun R hRpos hR => ?_⟩
        · filter_upwards [hball R ((le_max_left _ _).trans hR)] with i hi ρ hρ
          obtain ⟨Ψ, hΨs, hΨt⟩ := hi ρ hρ
          refine ⟨Ψ.trans D'.toPartialDiffeomorph, ?_, ?_⟩
          · rw [PartialDiffeomorph.trans_source, hΨs, (hjtpt i).2, (hjNpt i).2]
            exact inter_eq_left.mpr fun x _ => mem_univ _
          · apply eq_univ_of_forall
            intro z
            refine ⟨mem_univ z, ?_⟩
            change D'.symm z ∈ Ψ.target
            rw [hΨt]
            exact mem_univ _
        · filter_upwards [hclosed R hRpos ((le_max_right _ _).trans hR)] with i hi ηs eη heη hηs
            ρ hρ
          obtain ⟨h1, h2, Wi, h3, h4, h5⟩ := hηs
          rw [← hjtp i] at h1 h2 h4
          obtain ⟨T, hT, Ψ, hΨs, hΨi, -⟩ := hi ηs eη heη ⟨h1, h2, Wi, h3, h4, h5⟩ ρ hρ
          exact ⟨T, hT, Ψ, hΨs, hΨi⟩
    set d := maxSliceDimOfOrder I3 ((((m + 8 : ℕ) : ℕ∞)) : ℕ∞ω) S with hddef
    have hd : d < 3 := by rw [finrank_euclideanSpace_fin] at hd3; exact hd3
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with h0 | h1 | h2
    · rw [h0] at hslice
      obtain ⟨x, hx⟩ := hSne
      have hSx : S = {x} := eq_singleton_of_isEmbeddedSliceOfOrder_zero hslice
        hSconn.isPreconnected hx
      obtain ⟨b, hb, hbinj, hbS, R, hRb, hR⟩ := soulBase_point_finite (I := I3) x
        ((((m + 8 : ℕ) : ℕ∞) - 1 : ℕ∞) : ℕ∞ω)
      obtain ⟨N', mN', cN', hMN', κ, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D', hdimFD,
          R₃, hR₃, hballs, hclosed⟩ := finish hslice (by norm_num) (EB := Fin 0 → ℝ)
        (Module.finrank_fin_fun ℝ) b hb hbinj (hbS.trans hSx.symm) ⟨R, hRb, hSx ▸ hR⟩
      refine ⟨N', mN'.toUniformSpace.toTopologicalSpace, cN', hMN', κ.toHomeomorph, R₃, hR₃,
        hballs, Or.inr ⟨fun x => ‖(D'.symm x).2‖, hclosed, Or.inl ⟨F, i1, i2, i3, V, j1, j2, j3,
        j4, j5, j6, j7, D', ?_, fun _ => rfl⟩⟩⟩
      rw [Module.finrank_fin_fun] at hdimFD
      omega
    · rw [h1] at hslice
      obtain ⟨p0, ℓ0, hℓ0, hunit, hper, hinj, hSrange⟩ :=
        exists_closedGeodesic_of_slice_dim_one G8 hr2 hGnorm8 hSc hSconn hslice htg
      obtain ⟨b, -, hb, hbinj, hbS, R, hRb, hR⟩ :=
        soulBase_closedGeodesic G8 hr2 hGnorm8 p0 hℓ0 hunit hper hinj
      obtain ⟨N', mN', cN', hMN', κ, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D', hdimFD,
          R₃, hR₃, hballs, hclosed⟩ := finish hslice (by norm_num) (EB := ℝ)
        (Module.finrank_self ℝ) b hb hbinj (hbS.trans hSrange.symm)
        ⟨R, hRb, fun x hx => hR x (hSrange ▸ hx)⟩
      refine ⟨N', mN'.toUniformSpace.toTopologicalSpace, cN', hMN', κ.toHomeomorph, R₃, hR₃,
        hballs, Or.inr ⟨fun x => ‖(D'.symm x).2‖, hclosed, Or.inr (Or.inl ⟨F, i1, i2, i3, V, j1,
        j2, j3, j4, j5, j6, j7, D', ?_, fun _ => rfl⟩)⟩⟩
      rw [Module.finrank_self] at hdimFD
      omega
    · rw [h2] at hslice
      obtain ⟨Shat, hShat, hrest⟩ := soulBase_surface_carrier G8 hr2 hGnorm8
        (finrank_euclideanSpace_fin) hSc ⟨hSne.some, hSne.some_mem⟩ hslice
      let csOld_LPA02 := DifferentialGeometry.Geometry.Comparison.Soul.embeddedSliceChartedSpace hShat
      obtain ⟨hcS, htS, hmS, b, hb, hbinj, hbS, R, hRb, hR⟩ := hrest
      have instC_LPA02 : CompactSpace Shat := hcS
      have instT_LPA02 : T2Space Shat := htS
      have instM_LPA02 : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ Shat := hmS
      obtain ⟨csNew_LPA02, instMNew_LPA02, hb', hR'⟩ :=
        DifferentialGeometry.Topology.exists_euclideanTwo_charts_of_finTwo (IM := I3) b hb R S hR
      have instConn_LPA02 : ConnectedSpace Shat := by
        have himg : R '' S = univ := by
          apply eq_univ_of_forall
          intro s
          exact ⟨b s, hbS ▸ mem_range_self s, hRb s⟩
        have hRc : ContinuousOn R S := fun x hx => (hR x hx).continuousAt.continuousWithinAt
        have hcon := hSconn.image R hRc
        rw [himg] at hcon
        exact connectedSpace_iff_univ.mpr hcon
      obtain ⟨gS, -, hgS⟩ := exists_inducedMetric_sectional_eq (B := Shat) G8
        (show (4 : ℕ∞) ≤ ((m + 8 : ℕ) : ℕ∞) by exact_mod_cast (show 4 ≤ m + 8 by omega))
        hGnorm8 hslice htg b hb' hbS ⟨R, hRb, hR'⟩
      obtain ⟨N', mN', cN', hMN', κ, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D', hdimFD,
          R₃, hR₃, hballs, hclosed⟩ := finish hslice (by norm_num) (EB := E2)
        (finrank_euclideanSpace_fin) b hb' hbinj hbS ⟨R, hRb, hR'⟩
      refine ⟨N', mN'.toUniformSpace.toTopologicalSpace, cN', hMN', κ.toHomeomorph, R₃, hR₃,
        hballs, Or.inr ⟨fun x => ‖(D'.symm x).2‖, hclosed, Or.inr (Or.inr ⟨Shat, inferInstance,
        csNew_LPA02, instMNew_LPA02, instC_LPA02, instT_LPA02, instConn_LPA02, F, i1, i2, i3, V,
        j1, j2, j3, j4, j5, j6, j7, D', ?_, fun _ => rfl, _, ?_, gS, fun s u₁ u₂ => ?_⟩)⟩⟩
      · rw [finrank_euclideanSpace_fin] at hdimFD
        omega
      · have h46 : ((m + 8 : ℕ) : ℕ∞) - 2 = ((m + 6 : ℕ) : ℕ∞) := by
          rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, ← ENat.natCast_sub]
          exact congrArg _ (by omega)
        rw [h46]
        exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show 2 ≤ m + 6 by omega))
      · rw [hgS s u₁ u₂]
        exact hsec8 _ _ _

end DifferentialGeometry.Geometry.Collapse
