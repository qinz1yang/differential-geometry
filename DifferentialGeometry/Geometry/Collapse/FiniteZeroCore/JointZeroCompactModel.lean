module

public import DifferentialGeometry.Analysis.Asymptotics.CurvatureScale
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.FiniteOpenBallModelType
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.ModelCoreTransfer
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.EventualBounds
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.SmoothComparisonMaps
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBoundScaling
public import DifferentialGeometry.Geometry.Metric.Approximation.FiniteConeAtInfinity
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphCompactTarget
public import DifferentialGeometry.Topology.Manifold.TransportedCarrier
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreExhaustion
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.AddGroupWithTop
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.NatCast
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.ENat.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.MinMax
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

section FiniteCompactModelType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]

theorem exists_scale_eventually_compact_model_type_finite
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [CompactSpace N]
    [∀ i, ConnectedSpace (M i)] (n : N) (j : ∀ i, PartialDiffeomorph I I N (M i) ∞)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball n R, ∀ y ∈ ball n R,
      |dist (j i x) (j i y) - dist x y| < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ᶠ i in atTop, ∀ ρ ∈ Icc (1 / 5 : ℝ) 2,
      ∃ Ψ : PartialDiffeomorph I I (M i) N ∞,
        Ψ.source = Metric.ball (j i n) (ρ * R) ∧ Ψ.target = univ := by
  have : Nonempty N := ⟨n⟩
  obtain ⟨D₀, hD₀⟩ := (isCompact_univ (X := N)).isBounded.subset_closedBall n
  set D : ℝ := max D₀ 0 with hDdef
  have hD0 : 0 ≤ D := le_max_right _ _
  have hball : ∀ x : N, x ∈ ball n (D + 1) := fun x => by
    rw [mem_ball]
    linarith [(mem_closedBall.mp (hD₀ (mem_univ x))).trans (le_max_left D₀ 0)]
  refine ⟨5 * (D + 2), by positivity, fun R hR => ?_⟩
  filter_upwards [hexh univ isCompact_univ, hdist (D + 1) 1 one_pos] with i hsrc hdi ρ hρ
  have hsrc' : (j i).source = univ := eq_univ_of_univ_subset hsrc
  obtain ⟨d, hd⟩ := Topology.Manifold.exists_diffeomorph_of_compactSpace (j i) hsrc'
  refine ⟨d.symm.toPartialDiffeomorph, ?_, rfl⟩
  symm
  apply eq_univ_of_forall
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, d x = y := ⟨d.symm y, d.apply_symm_apply y⟩
  rw [hd x, mem_ball, dist_comm]
  have h1 := (abs_lt.mp (hdi n (hball n) x (hball x))).2
  have h2 : dist n x < D + 1 := by rw [dist_comm]; exact mem_ball.mp (hball x)
  have hρR : D + 2 ≤ ρ * R := by nlinarith [hρ.1]
  linarith

end FiniteCompactModelType

section LimitConsumers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E (X i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (X i)] [∀ i, T2Space (TangentBundle 𝓘(ℝ, E) (X i))]
  [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]

theorem exists_scale_eventually_compact_model_type_of_finite_limit {K : ℕ} (hK : 1 ≤ K)
    [∀ i, ConnectedSpace (X i)]
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E) (X i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b)) (p : ∀ i, X i)
    {N : Type*} [MetricSpace N] [ProperSpace N] [CompactSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N]
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ((K - 1 : ℕ) : ℕ∞ω) E
      (TangentSpace 𝓘(ℝ, E) : N → Type _))
    (q : N) (j : ∀ i, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) N (X i) K)
    (hpt : ∀ i, q ∈ (j i).source ∧ j i q = p i)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hcoef : ∀ (x : N) (L : Set E), IsCompact L → L ⊆ (extChartAt 𝓘(ℝ, E) x).target →
      MapCPConvergenceOn L (K - 1)
        (fun i => pullbackMetricCoefficients (g i)
          ((j i : N → X i) ∘ (extChartAt 𝓘(ℝ, E) x).symm))
        (DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing.chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ᶠ i in atTop, ∀ ρ ∈ Icc (1 / 5 : ℝ) 2,
      ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) (X i) N ∞,
        Ψ.source = Metric.ball (p i) (ρ * R) ∧ Ψ.target = univ := by
  obtain ⟨jt, hjtpt, -, -, hjtexh, -, hjtdist, -⟩ :=
    Compactness.CheegerGromov.Finite.exists_smooth_comparison_maps_of_finite_limit hK g hmetric p G q j hpt hexh hcoef hdist
  obtain ⟨R₀, hR₀, h⟩ := exists_scale_eventually_compact_model_type_finite q jt hjtexh hjtdist
  refine ⟨R₀, hR₀, fun R hR => ?_⟩
  filter_upwards [h R hR] with i hi ρ hρ
  rw [← (hjtpt i).2]
  exact hi ρ hρ

end LimitConsumers

section Carrier


variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [CompactSpace B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle IB ∞ F V]

end Carrier

section Kernels

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type} [mM : ∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, SigmaCompactSpace (M i)]

variable [rbM : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x)]
  [rmM : ∀ i, IsRiemannianManifold I (M i)] [hMc : ∀ i, CompleteSpace (M i)]
  [crM : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x)]

theorem exists_scale_eventually_open_ball_bundle_type_finite {mdim : ℕ}
    (hdim : Module.finrank ℝ E = mdim + 1)
    {N : Type} [mN : MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [pN : ProperSpace N]
    [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
    {r : ℕ∞} (hr : 1 ≤ r)
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (n : N) {C : Type} [MetricSpace C] {o : C} (Hc : DifferentialGeometry.Geometry.Metric.RadialConeData o)
    (hcone : ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
      Nonempty (@KleinerLottApprox N C (mN.rescale R⁻¹ (inv_pos.mpr hR)) _ n o τ))
    (gSeq : ∀ i, SmoothRiemannianMetric I (M i)) (hSeqNorm : ∀ i, DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (gSeq i))
    (j : ∀ i, PartialDiffeomorph I I N (M i) ∞)
    (hexh : ∀ K : Set N, IsCompact K → ∀ᶠ i in atTop, K ⊆ (j i).source)
    (hconv : ∀ (x : N) (L : Set E), IsCompact L → L ⊆ (extChartAt I x).target →
      MapCPConvergenceOn L 1
        (fun i => pullbackMetricCoefficients (gSeq i) ((j i : N → M i) ∘ (extChartAt I x).symm))
        (DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing.chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball n R, ∀ y ∈ ball n R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (hcover : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
      ball (j i n) a ⊆ (j i : N → M i) '' ball n b)
    (hGH : DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges (fun i => j i n) n)
    (Hb : ℕ → ℝ) (hHb : Tendsto Hb atTop atTop)
    (hsecM : ∀ i, ∀ y ∈ Metric.ball (j i n) (Hb i),
      SectionalBoundedBelowAt (gSeq i) y (-((Hb i)⁻¹ ^ 2)))
    {EB F : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [CompactSpace B]
    {Vb : B → Type} [TopologicalSpace (TotalSpace F Vb)]
    [∀ b, NormedAddCommGroup (Vb b)] [∀ b, InnerProductSpace ℝ (Vb b)]
    [FiberBundle F Vb] [VectorBundle ℝ F Vb] [IsContMDiffRiemannianBundle IB ∞ F Vb]
    (D : Diffeomorph (IB.prod 𝓘(ℝ, F)) I (TotalSpace F Vb) N ∞)
    (W : (x : N) → TangentSpace I x)
    (hW : ContMDiff I I.tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle I N)))
    {A₂ ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hWB : ∀ x, G.inner x (W x) (W x) ≤ 4)
    (hWdir : ∀ x, A₂ ≤ dist n x → ∀ v ∈ G.finiteMinimizingDirectionsTo {n} x,
      G.inner x (W x) v ≤ -(1 / 4))
    (hdu : ∀ y, ℓ < ‖(D.symm y).2‖ →
      mvfderiv (I := I) (fun y' => ‖(D.symm y').2‖) y (W y) = 1) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ᶠ i in atTop, ∀ ρ ∈ Icc (1 / 5 : ℝ) 2,
      ∃ Ψ : PartialDiffeomorph I (IB.prod 𝓘(ℝ, F)) (M i) (TotalSpace F Vb) ∞,
        Ψ.source = Metric.ball (j i n) (ρ * R) ∧ Ψ.target = univ := by
  obtain ⟨hu, hucpt, -, huW, hcore⟩ := DifferentialGeometry.Topology.VectorBundle.discCore_regularity_and_interiorCharts D
  set u : N → ℝ := fun y => ‖(D.symm y).2‖ with hudef
  have hWu : IsOpen {y : N | 0 < u y} := isOpen_lt continuous_const hu
  obtain ⟨R₀, hR₀, h⟩ := exists_scale_eventually_open_ball_model_type_finite hdim hr G hGnorm n
    Hc hcone gSeq hSeqNorm j hexh hconv hdist hcover hGH Hb hHb hsecM W hWB hWdir hu hucpt
    (T₀ := ℓ + 1) hWu (fun y hy => by
      have hy' : ℓ + 1 ≤ u y := hy
      change 0 < u y
      exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos hℓ one_pos) hy') huW hW.contMDiffOn
    (fun y hy => by
      have hy' : ℓ + 1 ≤ u y := hy
      rw [hdu y (lt_of_lt_of_le (lt_add_one ℓ) hy')]
      exact one_pos)
    (fun T hT => hcore T (lt_trans (add_pos_of_nonneg_of_pos hℓ one_pos) hT))
  refine ⟨R₀, hR₀, fun R hR => ?_⟩
  filter_upwards [h R hR] with i hi ρ hρ
  obtain ⟨Ψ, hΨs, hΨt⟩ := hi ρ hρ
  refine ⟨Ψ.trans D.symm.toPartialDiffeomorph, ?_, ?_⟩
  · rw [PartialDiffeomorph.trans_source, hΨs]
    exact inter_eq_left.mpr fun x _ => mem_univ _
  · apply eq_univ_of_forall
    intro z
    refine ⟨mem_univ z, ?_⟩
    change D z ∈ Ψ.target
    rw [hΨt]
    exact mem_univ _

end Kernels

theorem finite_joint_zero_compactness_compact_limit
    (K : ℕ) (hK : 10 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (A : ℝ → ℝ)
    {X : ℕ → Type u} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
    [∀ i, IsManifold I3 ∞ (X i)] [∀ i, SigmaCompactSpace (X i)]
    [∀ i, T2Space (TangentBundle I3 (X i))] [∀ i, CompleteSpace (X i)]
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
      SectionalBoundedBelowAt (g i) y (-η i))
    {δ ε e T : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1) (he : 0 < e)
    (he1 : e < 1 / 40) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ R : ℝ, T ≤ R ∧ ∃ hR : 0 < R,
    ∃ (N : Type) (mN : MetricSpace N) (cN : ChartedSpace E3 N),
      letI := mN
      letI := cN
      ∃ (_ : IsManifold I3 ∞ N)
        (G : ContMDiffRiemannianMetric I3 ((K - 1 : ℕ) : ℕ∞ω) E3 (TangentSpace I3 : N → Type _))
        (q : N),
        ProperSpace N ∧ ConnectedSpace N ∧
        (letI : RiemannianBundle (fun x : N => TangentSpace I3 x) := ⟨G.toRiemannianMetric⟩
         IsRiemannianManifold I3 N) ∧
        (∀ (x : N) (v w : TangentSpace I3 x), 0 ≤ G.sectionalCurvature x v w) ∧
        DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges (fun j => p (k j)) q ∧
        ∃ (C : Type) (mC : MetricSpace C) (o : C), Nonempty (DifferentialGeometry.Geometry.Metric.RadialConeData o) ∧
          (∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R' : ℝ, ∀ hR' : 0 < R', R₀ ≤ R' →
            Nonempty (@KleinerLottApprox N C (mN.rescale R'⁻¹ (inv_pos.mpr hR')) mC q o τ)) ∧
        ∀ᶠ j in atTop,
          Nonempty (@KleinerLottApprox (X (k j)) C
            ((mX (k j)).rescale R⁻¹ (inv_pos.mpr hR)) mC (p (k j)) o δ) ∧
          (letI := (mX (k j)).rescale R⁻¹ (inv_pos.mpr hR)
          let gR := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (g (k j))
          ∃ F : X (k j) → ℝ, LipschitzWith (Real.toNNReal (1 + ε)) F ∧
            (∃ O : Set (X (k j)), IsOpen O ∧
              {x : X (k j) | 1 / 10 ≤ dist x (p (k j)) ∧ dist x (p (k j)) ≤ 10} ⊆ O ∧
              ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ F O) ∧
            (∀ x, |F x - Metric.infDist x {p (k j)}| < e) ∧
            (∀ x, x ∉ {x : X (k j) | 1 / 20 < dist x (p (k j)) ∧ dist x (p (k j)) < 20} →
              F x = Metric.infDist x {p (k j)}) ∧
            (∀ x y, |(F x - Metric.infDist x {p (k j)}) - (F y - Metric.infDist y {p (k j)})| ≤
              ε * dist x y) ∧
            (∀ x, 0 ≤ F x) ∧ F (p (k j)) = 0 ∧
            (∀ q' ∈ {x : X (k j) | 1 / 10 ≤ dist x (p (k j)) ∧ dist x (p (k j)) ≤ 10},
              1 - ε ≤ Real.sqrt (gR.inner q' (gradFun gR F q') (gradFun gR F q')) ∧
                Real.sqrt (gR.inner q' (gradFun gR F q') (gradFun gR F q')) ≤ 1 + ε) ∧
            (∀ x, F x ∈ Icc (1 / 5 : ℝ) 2 → 1 / 5 - e < dist x (p (k j)) ∧
              dist x (p (k j)) < 2 + e) ∧
            F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆
              {x : X (k j) | 1 / 10 ≤ dist x (p (k j)) ∧ dist x (p (k j)) ≤ 10} ∧
            (∃ O' : Set (X (k j)), IsOpen O' ∧ F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O' ∧
              ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ F O' ∧ ∀ q' ∈ O', gradFun gR F q' ≠ 0) ∧
            ∃ L' : ℝ, 0 ≤ L' ∧ (∀ t, |deriv (annularCutoff cutoffProfile) t| ≤ L') ∧
              ContMDiff I3 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (F x)) ∧
              (∀ x, annularCutoff cutoffProfile (F x) ∈ Icc (0 : ℝ) 1) ∧
              (∀ x, F x ∈ Icc (3 / 10 : ℝ) (4 / 5) → annularCutoff cutoffProfile (F x) = 1) ∧
              tsupport (fun x => annularCutoff cutoffProfile (F x)) ⊆
                {x : X (k j) | 1 / 5 - e < dist x (p (k j)) ∧ dist x (p (k j)) < 9 / 10 + e} ∧
              ∀ q', Real.sqrt (gR.inner q'
                (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q')
                (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q')) ≤ L' * (1 + ε)) ∧
          (CompactSpace N → ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2,
            ∃ Ψ : PartialDiffeomorph I3 I3 (X (k j)) N ∞,
              Ψ.source = Metric.ball (p (k j)) (ρ' * R) ∧ Ψ.target = univ) := by
  have instNZ_LFR49 : NeZero (Module.finrank ℝ E3) := ⟨by rw [finrank_euclideanSpace_fin]; norm_num⟩
  obtain ⟨φ, hφ, N, mN, cN, hMN, G, q, j, hprop, hconn, hRiem, hGH, hpt, hexh, hconv, hdist,
      -, hsecG⟩ :=
    Compactness.CheegerGromov.Finite.exists_finite_cheeger_gromov_limit_with_nonneg_sectional_of_eventual_bounds 3 K
      (by norm_num) (by omega) hr hv A g hmetric p hvol hcurv hη hL hsec
  obtain ⟨C, mC, o, ⟨Hc⟩, -, -, -, hcone⟩ :=
    DifferentialGeometry.Geometry.Metric.Approximation.exists_finite_cone_package_of_limit (by omega : 3 ≤ K) G hRiem hsecG q
  obtain ⟨Hb, hHb, hsecM⟩ := DifferentialGeometry.Geometry.Comparison.exists_curvature_scale_along_of_eventual g hmetric p hη hL hsec hφ
  obtain ⟨R₁, hR₁, h12⟩ := exists_scale_eventually_cone_radial_witnesses
    (M := fun i => X (φ i)) (fun i => g (φ i)) (fun i => hmetric (φ i)) hGH Hc hcone Hb hHb
    hsecM hδ hδ1 hε hε1 he he1
  obtain ⟨R, hTR, hR, hR1, h3⟩ :
      ∃ R : ℝ, T ≤ R ∧ 0 < R ∧ R₁ ≤ R ∧
        ∀ᶠ i in atTop, CompactSpace N → ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2,
          ∃ Ψ : PartialDiffeomorph I3 I3 (X (φ i)) N ∞,
            Ψ.source = Metric.ball (p (φ i)) (ρ' * R) ∧ Ψ.target = univ := by
    by_cases hc : CompactSpace N
    · obtain ⟨R₂, -, h3⟩ := exists_scale_eventually_compact_model_type_of_finite_limit
        (X := fun i => X (φ i)) (by omega : 1 ≤ K) (fun i => g (φ i)) (fun i => hmetric (φ i))
        (fun i => p (φ i)) G q j hpt hexh hconv hdist
      set R : ℝ := max (max R₁ R₂) T with hRdef
      have hR1 : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
      have hR2 : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
      have hR : 0 < R := hR₁.trans_le hR1
      refine ⟨R, le_max_right _ _, hR, hR1, ?_⟩
      exact (h3 R hR2).mono fun _ hi _ => hi
    · set R : ℝ := max R₁ T with hRdef
      have hR1 : R₁ ≤ R := le_max_left _ _
      have hR : 0 < R := hR₁.trans_le hR1
      refine ⟨R, le_max_right _ _, hR, hR1, ?_⟩
      exact Filter.Eventually.of_forall fun _ h => absurd h hc
  refine ⟨φ, hφ, R, hTR, hR, N, mN, cN, hMN, G, q, hprop, hconn, hRiem, hsecG,
    hGH, C, mC, o, ⟨Hc⟩, hcone, ?_⟩
  filter_upwards [h12 R hR hR1, h3] with i h12i h3i
  exact ⟨h12i.1, h12i.2, h3i⟩

end DifferentialGeometry.Geometry.Collapse
