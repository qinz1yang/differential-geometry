module

public import DifferentialGeometry.Geometry.Geodesic.Convergence.CoarseBorderQuotientDerivatives
public import DifferentialGeometry.Geometry.Comparison.Splitting.ThreeManifold
public import DifferentialGeometry.Geometry.Collapse.EdgeRowSlab
public import DifferentialGeometry.Geometry.Collapse.EdgeSourceSlabEnclosure
public import DifferentialGeometry.Geometry.Collapse.EdgeValueComparison
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.VerticalDerivativeBridgeApplications
public import DifferentialGeometry.Geometry.Geodesic.Convergence.VerticalDirectionLimit
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import DifferentialGeometry.Geometry.Comparison.Splitting.AxisDirections
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
public import DifferentialGeometry.Geometry.Metric.Scaling.CarrierRescale
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.EdgeModelCore
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Metric.UnitTangentBundle
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface.EdgeCoreGlobalSmoothingUniform
public import DifferentialGeometry.Geometry.Metric.Approximation.EndpointModel
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Order.ENatWithTop
public import DifferentialGeometry.Geometry.Collapse.EdgeRowSequence
import all DifferentialGeometry.Geometry.Exponential.Flat.FlatTorusSmooth

public section

section

set_option autoImplicit false

noncomputable section

open Bundle Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Comparison

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem edgeRowModelSurface_of_rescaled
    {S : Type} [MetricSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
    [RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) S]
    [CompleteSpace S] [ConnectedSpace S]
    (o : ManifoldOrientation (𝓡 2) S 2) {k : ℕ∞} (hk : 3 ≤ k)
    (κΔ : ContMDiffRiemannianMetric (𝓡 2) ((k : ℕ∞ω) + 1) E2 (TangentSpace (𝓡 2) : S → Type _))
    (hnorm : ∀ (x : S) (w : TangentSpace (𝓡 2) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κΔ.inner x w w)))
    (hsec : ∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κΔ.sectionalCurvature x v w)
    {n' : ℕ∞ω} (κ : ContMDiffRiemannianMetric (𝓡 2) n' E2 (TangentSpace (𝓡 2) : S → Type _))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hκΔ : ∀ (x : S) (v w : TangentSpace (𝓡 2) x), κΔ.inner x v w = Δ⁻¹ ^ 2 * κ.inner x v w)
    {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] {m : WithTop ℕ∞} (hm : m ≠ 0)
    (Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N m)
    {εm : ℝ} (hεm : 0 < εm) (hεm1 : εm < 1 / 100) (s₀ : S) (q : S → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδε : δ ≤ εm ^ 2 / 24000000) (hq0 : q s₀ = 0) (hqnn : ∀ y ∈ closedBall s₀ 10, 0 ≤ q y)
    (hqdist : ∀ y ∈ closedBall s₀ 10, ∀ y' ∈ closedBall s₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hqdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall s₀ 10, |q y - t| ≤ δ)
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1 / 100) :
    ∃ (FS h : S → ℝ) (OF Wh : Set S) (b : ClosedCell 2 → S),
      Continuous FS ∧ (∀ s, |FS s - dist s s₀| < μ) ∧
      IsOpen OF ∧ {x | 3 / 4 ≤ dist x s₀ ∧ dist x s₀ ≤ 91 / 10} ⊆ OF ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ FS OF ∧
      (∀ x ∈ OF, ∀ v ∈ κΔ.finiteMinimizingDirectionsTo ({s₀} : Set S) x,
        ∀ w : TangentSpace (𝓡 2) x,
          |mvfderiv (𝓡 2) FS x w + κΔ.inner x v w| ≤ εm / 25 * Real.sqrt (κΔ.inner x w w)) ∧
      h = edgeModelCore FS ∧
      IsOpen Wh ∧ closedBall s₀ 9 ⊆ Wh ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ h Wh ∧
      (∀ x, dist x s₀ < 9 → h x = 4 → mvfderiv (𝓡 2) h x ≠ 0) ∧
      IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ b ∧ range b = {x | dist x s₀ < 9 ∧ h x ≤ 4} ∧
      IsCompact (Icc (-(Δ / 100)) (Δ / 100) ×ˢ {s : S | dist s s₀ < 9 ∧ h s ≤ 401 / 100}) ∧
      (∀ s : S, dist s s₀ < 9 → 39 / 10 ≤ h s → h s ≤ 41 / 10 → ∀ (t a : ℝ) (Y : E2),
        mvfderiv 𝓘(ℝ, E3) (fun y => Δ * FS (Θ.symm y).2) (Θ (t, s))
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (t, s) (a, Y)) =
            Δ * mvfderiv (𝓡 2) h s Y) ∧
      (∀ s : S, dist s s₀ < 9 → 39 / 10 ≤ h s → h s ≤ 41 / 10 →
        ∃ Y : E2, κ.inner s Y Y ≤ 1 ∧ 1 / 2 ≤ Δ * mvfderiv (𝓡 2) h s Y) := by
  have hr2 : 2 ≤ k := le_trans (by norm_num) hk
  obtain ⟨FS, hFc, hFr, ⟨OF, hOFo, hOF, hFs, hgrad⟩, h, hhdef, ⟨Wh, hWo, hW9, hWs⟩, -, -, hcol,
      hsub, -, h4, -⟩ :=
    FiniteSurface.finiteSurface_edge_model_core_global_uniform o κΔ hk hnorm hsec hεm hεm1 s₀ q δ hδ hδε hq0
      hqnn hqdist hqdense μ hμ hμ1
  obtain ⟨-, -, -, b, hb, hbr, -⟩ := hsub 4 ⟨by norm_num, by norm_num⟩
  obtain ⟨hcpt, -⟩ := hsub (401 / 100) ⟨by norm_num, by norm_num⟩
  have hcollar : ∀ s : S, 39 / 10 ≤ h s → 21 / 10 ≤ dist s s₀ := by
    intro s hs
    rw [hhdef] at hs
    have hF := Collapse.le_of_le_edgeModelCore (by norm_num) hs
    have h1 := (abs_lt.mp (hFr s)).2
    linarith
  refine ⟨FS, h, OF, Wh, b, hFc, hFr, hOFo, hOF, hFs, hgrad, hhdef, hWo, hW9, hWs, h4, hb, hbr,
    isCompact_Icc.prod hcpt, fun s hs9 hs hs' t a Y => ?_, fun s hs9 hs hs' => ?_⟩
  · have h21 := hcollar s hs
    have hsOF : s ∈ OF := hOF ⟨by linarith, by linarith⟩
    have hFd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) FS s :=
      ((hFs s hsOF).contMDiffAt (hOFo.mem_nhds hsOF)).mdifferentiableAt (by simp)
    have hd := Comparison.Splitting.mvfderiv_snd_comp_symm_mfderiv hm Θ Δ (t, s) hFd (a, Y)
    rw [hd, hhdef, Collapse.mvfderiv_edgeModelCore_eq hFc hμ1.le hFr h21]
  · have h21 := hcollar s hs
    obtain ⟨-, hg⟩ := hcol s h21 hs9.le
    obtain ⟨v, hv⟩ := (κΔ.finiteMinimizingDirectionsTo_nonempty_isCompact hr2 hnorm
      isClosed_singleton (singleton_nonempty s₀) s).1
    have hv1 : κΔ.inner s v v = 1 := hv.1
    have hgv := hg v hv v
    rw [hv1, Real.sqrt_one, mul_one] at hgv
    have hκv : κ.inner s v v = Δ ^ 2 := by
      have h1 := hκΔ s v v
      rw [hv1] at h1
      have hΔ2 : Δ⁻¹ ^ 2 * Δ ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hΔ.ne', one_pow]
      have h2 : κ.inner s v v = Δ ^ 2 * (Δ⁻¹ ^ 2 * κ.inner s v v) := by
        rw [← mul_assoc, mul_comm (Δ ^ 2), hΔ2, one_mul]
      rw [h2, ← h1, mul_one]
    refine ⟨-(Δ⁻¹ • v), ?_, ?_⟩
    · have hexp : κ.inner s (-(Δ⁻¹ • v)) (-(Δ⁻¹ • v)) = Δ⁻¹ ^ 2 * κ.inner s v v := by
        rw [ContinuousLinearMap.map_neg₂, ContinuousLinearMap.map_smul₂, map_neg, map_smul,
          smul_eq_mul, smul_eq_mul]
        ring
      rw [hexp, hκv, ← mul_pow, inv_mul_cancel₀ hΔ.ne', one_pow]
    · have hlin : mvfderiv (𝓡 2) h s (-(Δ⁻¹ • v)) = -(Δ⁻¹ * mvfderiv (𝓡 2) h s v) := by
        rw [map_neg, map_smul, smul_eq_mul]
      rw [hlin]
      have hmul : Δ * -(Δ⁻¹ * mvfderiv (𝓡 2) h s v) = -mvfderiv (𝓡 2) h s v := by
        field_simp
      rw [hmul]
      have := (abs_le.mp hgv).2
      linarith

theorem edgeRowModelSurface {N W S : Type} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N] [CompleteSpace N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)] [IsRiemannianManifold 𝓘(ℝ, E3) N]
    [MetricSpace W] [mS : MetricSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
    [CompleteSpace S] [ConnectedSpace S]
    [RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) S]
    {k : ℕ} (hk : 3 ≤ k)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace 𝓘(ℝ, E3) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (κ : ContMDiffRiemannianMetric (𝓡 2) (((k : ℕ∞) : ℕ∞ω) + 1) E2
      (TangentSpace (𝓡 2) : S → Type _))
    (hκnorm : ∀ (x : S) (w : TangentSpace (𝓡 2) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κ.inner x w w)))
    (hκsec : ∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κ.sectionalCurvature x v w)
    (o : ManifoldOrientation (𝓡 2) S 2) (e : N ≃ᵢ WithLp 2 (ℝ × W)) (ψ : S ≃ᵢ W)
    {m : WithTop ℕ∞} (hm : 2 ≤ m) (Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N m)
    (he : ∀ p : ℝ × S, e (Θ p) = WithLp.toLp 2 (p.1, ψ p.2))
    (hpull : ∀ (p : ℝ × S) (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p),
      G.inner (Θ p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p v)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p w) = v.1 * w.1 + κ.inner p.2 v.2 w.2)
    {Δ : ℝ} (hΔ : 0 < Δ) (w₀ : W) (eW : W → ℝ)
    {εm δ μ : ℝ} (hεm : 0 < εm) (hεm1 : εm < 1 / 100) (hδ : 0 < δ)
    (hδε : δ ≤ εm ^ 2 / 24000000) (hμ : 0 < μ) (hμ1 : μ < 1 / 100)
    (heW0 : eW w₀ = 0) (heWnn : ∀ w, dist w w₀ / Δ ≤ 10 → 0 ≤ eW w / Δ)
    (heWdist : ∀ w w', dist w w₀ / Δ ≤ 10 → dist w' w₀ / Δ ≤ 10 →
      |dist (eW w / Δ) (eW w' / Δ) - dist w w' / Δ| ≤ δ)
    (heWdense : ∀ s ∈ Icc (0 : ℝ) 10, ∃ w, dist w w₀ / Δ ≤ 10 ∧ |eW w / Δ - s| ≤ δ) :
    ∃ (s₀ : S) (FS h : S → ℝ) (Wh : Set S) (b : ClosedCell 2 → S), ψ s₀ = w₀ ∧
      h = edgeModelCore FS ∧
      (letI := mS.rescale Δ⁻¹ (inv_pos.mpr hΔ);
        IsOpen Wh ∧ closedBall s₀ 9 ⊆ Wh ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ h Wh ∧
        (∀ x, dist x s₀ < 9 → h x = 4 → mvfderiv (𝓡 2) h x ≠ 0) ∧
        IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ b ∧
        range b = {x | dist x s₀ < 9 ∧ h x ≤ 4} ∧
        IsCompact (Icc (-(Δ / 100)) (Δ / 100) ×ˢ
          {s : S | dist s s₀ < 9 ∧ h s ≤ 401 / 100}) ∧
        (∀ s : S, dist s s₀ < 9 → 39 / 10 ≤ h s → h s ≤ 41 / 10 → ∀ (t a : ℝ) (Y : E2),
          mvfderiv 𝓘(ℝ, E3) (fun y => Δ * FS (Θ.symm y).2) (Θ (t, s))
            (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (t, s) (a, Y)) =
              Δ * mvfderiv (𝓡 2) h s Y) ∧
        (∀ s : S, dist s s₀ < 9 → 39 / 10 ≤ h s → h s ≤ 41 / 10 →
          ∃ Y : E2, κ.inner s Y Y ≤ 1 ∧ 1 / 2 ≤ Δ * mvfderiv (𝓡 2) h s Y)) ∧
      (∀ x : N, |(e x).fst| ≤ 10 * Δ → 5 / 2 * Δ ≤ dist (e x).snd w₀ →
        dist (e x).snd w₀ ≤ 13 / 2 * Δ →
        ∀ v ∈ G.finiteMinimizingDirectionsTo (e ⁻¹' {z | z.snd = w₀}) x,
          ∀ X : TangentSpace 𝓘(ℝ, E3) x,
            |mvfderiv 𝓘(ℝ, E3) (fun y => Δ * FS (Θ.symm y).2) x X + G.inner x v X| ≤
              εm / 25 * Real.sqrt (G.inner x X X)) ∧
      ∀ x : N, |Δ * FS (Θ.symm x).2 - dist (e x).snd w₀| < μ * Δ := by
  have hΔi : 0 < Δ⁻¹ := inv_pos.mpr hΔ
  have hk' : (3 : ℕ∞) ≤ (k : ℕ∞) := ENat.natCast_le_natCast.mpr hk
  have hk2 : (2 : ℕ∞) ≤ (k : ℕ∞) := le_trans (by norm_num) hk'
  have hm0 : m ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hm)
  obtain ⟨κΔ, hκΔ, hsecΔ, htrans, -, hpkg⟩ :=
    Geometry.Metric.exists_rescaled_carrier_metric κ hκnorm hκsec hΔ
  obtain ⟨hRiemR, hcR, hnR⟩ := hpkg
  have hψw : ψ (ψ.symm w₀) = w₀ := ψ.apply_symm_apply w₀
  have hdR : ∀ y y' : S, @dist S (mS.rescale Δ⁻¹ hΔi).toDist y y' = dist (ψ y) (ψ y') / Δ := by
    intro y y'
    rw [MetricSpace.rescale_dist, ψ.dist_eq, div_eq_inv_mul]
  have hdR0 : ∀ y : S, @dist S (mS.rescale Δ⁻¹ hΔi).toDist y (ψ.symm w₀) = dist (ψ y) w₀ / Δ := by
    intro y
    rw [hdR, hψw]
  set s₀ : S := ψ.symm w₀ with hs₀def
  set q : S → ℝ := fun s => eW (ψ s) / Δ with hqdef
  have hq0 : q s₀ = 0 := by
    change eW (ψ (ψ.symm w₀)) / Δ = 0
    rw [ψ.apply_symm_apply, heW0, zero_div]
  have hqnn : ∀ y, @dist S (mS.rescale Δ⁻¹ hΔi).toDist y s₀ ≤ 10 → 0 ≤ q y := fun y hy =>
    heWnn (ψ y) (by rw [hdR0] at hy; exact hy)
  have hqdist : ∀ y, @dist S (mS.rescale Δ⁻¹ hΔi).toDist y s₀ ≤ 10 →
      ∀ y', @dist S (mS.rescale Δ⁻¹ hΔi).toDist y' s₀ ≤ 10 →
      |dist (q y) (q y') - @dist S (mS.rescale Δ⁻¹ hΔi).toDist y y'| ≤ δ := by
    intro y hy y' hy'
    rw [hdR0] at hy hy'
    rw [hdR]
    exact heWdist (ψ y) (ψ y') hy hy'
  have hqdense : ∀ t ∈ Icc (0 : ℝ) 10, ∃ y, @dist S (mS.rescale Δ⁻¹ hΔi).toDist y s₀ ≤ 10 ∧
      |q y - t| ≤ δ := by
    intro t ht
    obtain ⟨w, hw, hwt⟩ := heWdense t ht
    refine ⟨ψ.symm w, ?_, ?_⟩
    · rw [hdR0, ψ.apply_symm_apply]
      exact hw
    · simp only [hqdef, ψ.apply_symm_apply]
      exact hwt
  obtain ⟨FS, h, OF, Wh, b, hFc, hFr, hOFo, hOF, hFs, hgrad, hhdef, hWo, hW9, hWs, h4, hb, hbr,
      hQ, hGN, hdir⟩ :=
    letI := mS.rescale Δ⁻¹ hΔi
    letI : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x) := ⟨κΔ.toRiemannianMetric⟩
    haveI := hRiemR
    haveI := hcR
    edgeRowModelSurface_of_rescaled o hk' κΔ hnR hsecΔ κ hΔ hκΔ hm0 Θ hεm hεm1 s₀ q hδ hδε hq0
      hqnn hqdist hqdense hμ hμ1
  have hB7 := gradient_clause_of_rescaled_product G hk2 hGnorm κ κΔ hk2 hκnorm e ψ hm Θ he
    hpull hΔ hκΔ htrans s₀ (div_nonneg hεm.le (by norm_num)) hOFo hOF hFs hgrad
  rw [hψw] at hB7
  refine ⟨s₀, FS, h, Wh, b, hψw, hhdef, ⟨hWo, hW9, hWs, h4, hb, hbr, hQ, hGN, hdir⟩, hB7, fun x => ?_⟩
  set p : ℝ × S := Θ.symm x with hp
  have hx : x = Θ p := (Θ.apply_symm_apply x).symm
  have hsnd : (e x).snd = ψ p.2 := by
    rw [hx, he]
    rfl
  have hFp := hFr p.2
  rw [hdR0] at hFp
  rw [hsnd]
  have hrw : Δ * FS p.2 - dist (ψ p.2) w₀ = Δ * (FS p.2 - dist (ψ p.2) w₀ / Δ) := by
    rw [mul_sub, ← mul_div_assoc, mul_comm Δ (dist (ψ p.2) w₀),
      mul_div_cancel_right₀ _ hΔ.ne']
  rw [hrw, abs_mul, abs_of_pos hΔ, mul_comm μ Δ]
  exact mul_lt_mul_of_pos_left hFp hΔ

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
end

end

set_option autoImplicit false

noncomputable section

open Bundle Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Manifold DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Geodesic.Convergence
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Operator

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem eventually_edgeSourceSlab_disk_bundle
    {N : Type} [MetricSpace N] [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N] [ProperSpace N]
    [ConnectedSpace N]
    [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)] [IsRiemannianManifold 𝓘(ℝ, E3) N]
    {M : ℕ → Type} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace E3 (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E3) ∞ (M i)]
    [∀ i, SigmaCompactSpace (M i)]
    [∀ i, RiemannianBundle (fun x : M i => TangentSpace 𝓘(ℝ, E3) x)]
    [∀ i, IsRiemannianManifold 𝓘(ℝ, E3) (M i)] [∀ i, CompleteSpace (M i)]
    [∀ i, IsContinuousRiemannianBundle E3 (fun x : M i => TangentSpace 𝓘(ℝ, E3) x)]
    {k : ℕ} (hk : 3 ≤ k)
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace 𝓘(ℝ, E3) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (hGsec : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x), 0 ≤ G.sectionalCurvature x v w)
    (oN : ManifoldOrientation (𝓡 3) N 3)
    (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E3) (M i)) (hEnorm : ∀ i, IsMetricNorm (g i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    (q : N) (j : ∀ i, PartialDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) N (M i) ((k + 2 : ℕ) : ℕ∞ω))
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hconv : ∀ (x : N) (L : Set E3), IsCompact L → L ⊆ (extChartAt 𝓘(ℝ, E3) x).target →
      MapCPConvergenceOn L 1
        (fun i => pullbackMetricCoefficients (g i)
          ((j i : N → M i) ∘ (extChartAt 𝓘(ℝ, E3) x).symm))
        (DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing.chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (hcover : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
      ball (j i q) a ⊆ (j i : N → M i) '' ball q b)
    (hcov : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ ball (j i q) R,
      ∃ x ∈ ball q (R + 1), dist (j i x) y < ε)
    {W : Type} [MetricSpace W] (e : N ≃ᵢ WithLp 2 (ℝ × W)) {w₀ : W}
    (heq : e q = WithLp.toLp 2 ((0 : ℝ), w₀))
    {Δ σ ε μ τ κs : ℝ} {Λ : ℝ≥0} (hΔ : 1 ≤ Δ) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 10 ^ 10) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 10 ^ 8) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1 / 10 ^ 8) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 10 ^ 30) (hΛ : 100 * Δ * Λ ≤ 1 / 10 ^ 8)
    (hκs : 0 < κs) (hκsΔ : κs * Δ ≤ 1 / 100)
    (Q : ∀ i, M i → WithLp 2 (ℝ × ℝ)) (A : ∀ i, Set (M i)) (U F f ρ : ∀ i, M i → ℝ)
    (hU : ∀ C : Set N, IsCompact C →
      TendstoUniformlyOn (fun i x => U i (j i x)) (fun x => (e x).fst) atTop C)
    (hQU : ∀ i z, (Q i z).fst = U i z)
    (hQp : ∀ i, Q i (j i q) = 0)
    (hQdist : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), ∀ y ∈ ball (j i q) (200 * Δ),
      |dist (Q i x) (Q i y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), 0 ≤ (Q i x).snd)
    (hQcover : ∀ i, ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ x ∈ ball (j i q) (200 * Δ), dist (Q i x) z ≤ τ * Δ)
    (hAc : ∀ i, IsClosed (A i)) (hpA : ∀ i, j i q ∈ A i)
    (hborder : ∀ i, ∀ a ∈ A i ∩ ball (j i q) (190 * Δ), (Q i a).snd ≤ τ * Δ)
    (hbordercover : ∀ i, ∀ t : ℝ, |t| ≤ 100 * Δ →
      ∃ a ∈ A i ∩ ball (j i q) (190 * Δ), dist (Q i a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)
    (hsec : ∀ i, ∀ z ∈ ball (j i q) (1000 * Δ), Comparison.SectionalBoundedBelowAt (g i) z (-κs ^ 2))
    (hF : ∀ i x, |F i x - infDist x (A i)| < μ * Δ)
    (OF : ∀ i, Set (M i)) (hOF : ∀ i, IsOpen (OF i))
    (hCO : ∀ i, closedBall (j i q) (20 * Δ) ∩
      {y | 3 / 4 * Δ ≤ infDist y (A i) ∧ infDist y (A i) ≤ 21 / 2 * Δ} ⊆ OF i)
    (hFs : ∀ i, ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (F i) (OF i))
    (hFgrad : ∀ i, ∀ y ∈ closedBall (j i q) (20 * Δ) ∩
        {y | 3 / 4 * Δ ≤ infDist y (A i) ∧ infDist y (A i) ≤ 21 / 2 * Δ},
      ∀ v ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo (g i) (A i) y,
        Real.sqrt ((g i).inner y (gradFun (g i) (F i) y + v) (gradFun (g i) (F i) y + v)) < ε)
    (hquot : ∀ i, ∀ y ∈ closedBall (j i q) (20 * Δ) ∩
        {y | 3 / 4 * Δ ≤ infDist y (A i) ∧ infDist y (A i) ≤ 21 / 2 * Δ},
      Real.sqrt ((g i).inner y (gradFun (g i) (fun z => F i z / ρ i z) y - gradFun (g i) (F i) y)
        (gradFun (g i) (fun z => F i z / ρ i z) y - gradFun (g i) (F i) y)) ≤ 100 * Δ * Λ)
    (hHs : ∀ i, ∀ x ∈ ball (j i q) (20 * Δ), infDist x (A i) < 41 / 4 * Δ →
      ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (Collapse.edgeRowHeight Δ (F i) (ρ i)) x)
    (hρ : ∀ i, LipschitzWith Λ (ρ i)) (hρp : ∀ i, ρ i (j i q) = 1)
    (hρs : ∀ i, ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (ρ i) (ball (j i q) (100 * Δ)))
    (Of : ∀ i, Set (M i)) (hOf : ∀ i, IsOpen (Of i))
    (hOfb : ∀ i, closedBall (j i q) (100 * Δ) ⊆ Of i)
    (hfs : ∀ i, ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (f i) (Of i))
    (hflip : ∀ i, LipschitzWith (Real.toNNReal (1 + σ)) (f i))
    (hfval : ∀ i, ∀ x ∈ ball (j i q) (100 * Δ), |f i x - U i x| < μ * Δ)
    (hftest : ∀ i, ∀ x ∈ ball (j i q) (100 * Δ), ∀ x' ∈ ball (j i q) (1000 * Δ),
      100 * Δ < dist x x' → ∀ w : TangentSpace 𝓘(ℝ, E3) x, (g i).inner x w w = 1 →
      intrinsicGeodesic (g i) (hEnorm i) x w (dist x x') = x' →
      |mvfderiv 𝓘(ℝ, E3) (f i) x w - (U i x' - U i x) / dist x x'| < σ) :
    ∀ᶠ i in atTop,
      ∃ O : TopologicalSpace.Opens (M i),
      (O : Set (M i)) ⊆ ball (j i q) (20 * Δ) ∧
      (∀ y ∈ ball (j i q) (100 * Δ), |f i y| ≤ 4 * Δ → Collapse.edgeRowHeight Δ (F i) (ρ i) y ≤ 4 * Δ → y ∈ O) ∧
      ∀ (a₀ b₀ : ℝ), -(4 * Δ) < a₀ → ∀ (h0 : (0 : ℝ) ∈ Ioo a₀ b₀), b₀ < 4 * Δ →
      letI := chartedSpaceTransHomeomorph (M := O) Manifold.euclideanThreeProdHomeomorph
      letI : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ O := Manifold.edgeSource_isManifold
      ∃ (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (fun y : O => f i y))
        (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
          (fun y : O => 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y))
        (hreg : ∀ y : O, f i y = 0 → 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y →
          Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (fun y : O => f i y) y))
        (hregb : ∀ y : O, f i y = 0 → 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y = 0 →
          Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
            (fun y : O => ((f i y, 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y) : ℝ × ℝ)) y)),
        letI := regularSublevelChartedSpace finrank_real_prod_euclideanTwo hΨ hB hreg hregb
        let Q₀ : TopologicalSpace.Opens ℝ := ⟨Ioo a₀ b₀, isOpen_Ioo⟩
        Nonempty (ClosedCell 2 ≃ₘ⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯
          {y : O // f i y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y}) ∧
        CompactSpace {y : O // f i y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y} ∧
        ConnectedSpace {y : O // f i y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y} ∧
        (∃ Θ' : {y : O // f i y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y} × Q₀ → O,
          ContMDiff ((𝓡∂ (1 + 1)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ Θ' ∧
          (∀ p, f i (Θ' p) = p.2 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) (Θ' p)) ∧
          (∀ x, Θ' (x, ⟨0, h0⟩) = x) ∧ Injective Θ' ∧
          ∃ O' : Set O, IsOpen O' ∧
            (∀ y : O, f i y ∈ Ioo a₀ b₀ → 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y → y ∈ O') ∧
            ∃ R : O → O, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ R O' ∧
              ∀ (y : O) (hy : f i y ∈ Ioo a₀ b₀),
                0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y →
                ∃ hR : f i (R y) = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) (R y),
                  Θ' (⟨R y, hR⟩, ⟨f i y, hy⟩) = y) ∧
        ∀ y : {y : O // f i y = 0 ∧ 0 ≤ 4 * Δ - Collapse.edgeRowHeight Δ (F i) (ρ i) y},
          (𝓡∂ (1 + 1)).IsBoundaryPoint y ↔ Collapse.edgeRowHeight Δ (F i) (ρ i) y = 4 * Δ := by
  have hΔ0 : 0 < Δ := by linarith
  have hΔi : 0 < Δ⁻¹ := inv_pos.mpr hΔ0
  have hk2 : (2 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast (show 2 ≤ k by omega)
  have _ : CompleteSpace N := complete_of_proper
  have _ : SecondCountableTopology N := secondCountable_of_proper
  obtain ⟨S, mS, cS, _iS, ψ, κ0, Θ, _hcS, _hconnS, ⟨oS⟩, hsecS, hRS, he, hpull, hvert⟩ :=
    Comparison.Splitting.exists_productChart_of_metricSplitting G hk2 hGnorm hGsec oN e
  let _ := mS
  let _ := cS
  let _ : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x) := ⟨κ0.toRiemannianMetric⟩
  obtain ⟨_hRiemS, hκnorm⟩ := hRS
  let κ : ContMDiffRiemannianMetric (𝓡 2) (((k : ℕ∞) : ℕ∞ω) + 1) E2
      (TangentSpace (𝓡 2) : S → Type _) :=
    { κ0 with contMDiff := by rw [withTop_natCast_add_one]; exact κ0.contMDiff }
  have _ : ProperSpace S := Manifold.properSpace_of_isRiemannianManifold (𝓡 2)
  have hcoord : TendstoUniformlyOn (fun i x => (Q i (j i x)).fst) (fun x => (e x).fst) atTop
      (closedBall q (100 * Δ)) := by
    have h := hU _ (isCompact_closedBall q (100 * Δ))
    simp only [← hQU] at h
    exact h
  obtain ⟨eW, heW0, -, -, -, heWnn, heWdist, heWdense⟩ :=
    Metric.exists_endpoint_model_of_metric_approximation (fun i => (j i : N → M i)) q hdist hcov e heq hΔ hτ
      (by linarith) Q hQp hQdist hheight hQcover hcoord
  have hδε : 20 * τ ≤ (1 / 1000 : ℝ) ^ 2 / 24000000 := by
    have h1 : (1 / 1000 : ℝ) ^ 2 / 24000000 = 1 / 24000000000000 := by norm_num
    rw [h1]
    have h2 : (20 : ℝ) / 10 ^ 30 ≤ 1 / 24000000000000 := by norm_num
    linarith
  have hm : (2 : WithTop ℕ∞) ≤ ((k + 2 : ℕ) : ℕ∞ω) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
  obtain ⟨s₀, FS, h, Wh, b, hψs₀, hhdef, hmod, hGgrad, hGval⟩ :=
    edgeRowModelSurface hk G hGnorm κ (fun x w => hκnorm x w) (fun x v w => hsecS x v w) oS e ψ hm
      Θ he hpull hΔ0 w₀ eW (εm := 1 / 1000) (δ := 20 * τ) (μ := μ) (by norm_num) (by norm_num)
      (by positivity) hδε hμ (by linarith) heW0 heWnn heWdist heWdense
  obtain ⟨hW, hW9, hh, h4, hb, hrange, hQ, hGN, hdir⟩ := hmod
  have hℓ : (0 : ℝ) < 200 * Δ := by positivity
  obtain ⟨V, hVdir, hVcont, -⟩ := exists_vertical_field_eventually_inverse_directions_close hk2 G
    hGnorm g hmetric (by omega : 2 ≤ k + 2) q j hexh hconv hdist hcover e hℓ
    (isCompact_singleton (x := q))
  have hΘV : ∀ p : ℝ × S,
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p ((1 : ℝ), (0 : E2)) = V (Θ p) := fun p =>
    Collapse.mfderiv_edgeCylinder_eq_verticalField G e Θ (fun p => hvert p (200 * Δ) hℓ) V hVdir p
  have hΘfst : ∀ p : ℝ × S, (e (Θ p)).fst = p.1 := fun p => by
    rw [he]
    rfl
  have hΘrad : ∀ p : ℝ × S,
      dist (e (Θ p)).snd w₀ = Δ * @dist S (mS.rescale Δ⁻¹ hΔi).toDist p.2 s₀ := by
    intro p
    rw [MetricSpace.rescale_dist, he, ← hψs₀]
    change dist (ψ p.2) (ψ s₀) = _
    rw [ψ.dist_eq, ← mul_assoc, mul_inv_cancel₀ hΔ0.ne', one_mul]
  have hεN : (0 : ℝ) ≤ 1 / 1000 / 25 := by norm_num
  have hbudget : ε + 100 * Δ * Λ + 1 / 1000 / 25 ≤ 1 / 2000 := by linarith
  have _hlcS : LocallyCompactSpace S := inferInstance
  have _hscS : SecondCountableTopology S := inferInstance
  let _ : MetricSpace S := mS.rescale Δ⁻¹ hΔi
  exact Collapse.eventually_edgeSourceSlab_disk_bundle_of_model hk G hGnorm hGsec g hEnorm hmetric q j hexh
    hconv hdist hcover e heq hΔ hhdef hW hW9 hh h4 hb hrange hQ κ Θ hΘfst hΘrad hpull V hVdir
    hVcont hΘV hGN hdir hσ hσ1 hε hεN hbudget hμ hμ1 hτ hτ1 hΛ hκs hκsΔ hGgrad hGval Q A U F f ρ
    hU hQU hQp hQdist hheight hQcover hAc hpA hborder hbordercover hsec hF OF hOF hCO hFs hFgrad
    hquot hHs hρ hρp hρs Of hOf hOfb hfs hflip hfval hftest

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
