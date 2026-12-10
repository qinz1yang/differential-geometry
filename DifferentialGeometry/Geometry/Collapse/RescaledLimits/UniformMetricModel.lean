module

public import DifferentialGeometry.Geometry.Collapse.DistanceSmoothing.BufferedRadialFunctionAtScale
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.LowDimensionalLimit
public import DifferentialGeometry.Geometry.Collapse.RiemannianConeAtInfinity
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.ProperSpace
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.UniformJointScaleModel
public import DifferentialGeometry.Geometry.Comparison.CurvatureRescaling
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.BufferedRadialFunctionAtScale
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialAnnularBand
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottConvergence
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_uniform_metric_model (hdim : Module.finrank ℝ E = 3) {σ : ℝ} (hσ : 0 < σ)
    (hσ1 : σ < 1) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 4 * Real.pi / 3 ∧ ∃ L₀ : ℝ, 4 ≤ L₀ ∧
      ∀ (M : Type u) [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [CompleteSpace M]
        (g : SmoothRiemannianMetric I M),
        (∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) →
        ∀ (p : M) (ρ w r : ℝ) (hρ : 0 < ρ), 0 < w → w < w₀ → 0 < r → r ≤ 2 * ρ →
          DifferentialGeometry.Geometry.Measure.ballVolume g p r = ENNReal.ofReal (w * r ^ 3) →
          (∀ y ∈ riemannianBallOf g p (L₀ * ρ),
            SectionalBoundedBelowAt g y (-((L₀ * ρ) ^ 2)⁻¹)) →
          ∃ (Y : Type) (mY : MetricSpace Y),
            letI := mY
            ∃ q : Y, CompleteSpace Y ∧ ProperSpace Y ∧ dimH (univ : Set Y) ≤ 2 ∧
              fourPointComparison 0 (univ : Set Y) ∧
              (∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
                f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
                ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
              Nonempty (@KleinerLottApprox M Y (m.rescale ρ⁻¹ (inv_pos.mpr hρ)) mY p q σ) := by
  by_contra hneg
  let W : ℕ → ℝ := fun n => min (2 * Real.pi / 3) (1 / ((n : ℝ) + 1))
  have hW : ∀ n, 0 < W n ∧ W n < 4 * Real.pi / 3 := fun n =>
    ⟨lt_min (by positivity) (by positivity),
      (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])⟩
  push Not at hneg
  have hcounter := fun n : ℕ => hneg (W n) (hW n).1 (hW n).2 ((n : ℝ) + 4)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  choose M mM cM iM sM kM g hmetric p ρ w r hρ hw hwW hr hrρ hvol hsec hnot using hcounter
  have hL : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop
  have hwzero : Tendsto w atTop (𝓝 0) :=
    squeeze_zero (fun n => (hw n).le) (fun n => (hwW n).le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨Y, mY, q, φ, -, hcomplete, hproper, hconv, hdim2, hcomp, hseg⟩ :=
    exists_rescaled_pointed_limit_dimH_le_two (mX := mM) hdim g hmetric p hρ hL hsec hw hwzero hr
      hrρ hvol
  let := mY
  let : ∀ n, MetricSpace (M (φ n)) := fun n =>
    (mM (φ n)).rescale (ρ (φ n))⁻¹ (inv_pos.mpr (hρ (φ n)))
  obtain ⟨n, hn⟩ := (hconv.eventually_kleinerLott_approx hσ hσ1).exists
  exact (hnot (φ n) Y mY q hcomplete hproper hdim2 hcomp hseg).false hn.some

section

open _root_.Bundle _root_.Manifold Set Real Filter
open scoped _root_.Topology ContDiff _root_.Manifold NNReal
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

open DifferentialGeometry.Geometry.Metric.Convergence

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_uniform_scale_zero_model_data {mdim : ℕ}
    (hdim : Module.finrank ℝ E = mdim + 1)
    {M : ℕ → Type} [mM : ∀ α, MetricSpace (M α)] [∀ α, ChartedSpace H (M α)]
    [∀ α, IsManifold I ∞ (M α)] [∀ α, SigmaCompactSpace (M α)] [∀ α, ConnectedSpace (M α)]
    [hMc : ∀ α, CompleteSpace (M α)]
    (g : ∀ α, SmoothRiemannianMetric I (M α))
    (hmetric : ∀ α a b, riemannianEDistOf (g α) a b = ENNReal.ofReal (dist a b))
    (ρ : ∀ α, M α → ℝ) (hρ : ∀ α x, 0 < ρ α x)
    {ι : Type} {N C : ι → Type} [mN : ∀ b, MetricSpace (N b)] [∀ b, ChartedSpace H (N b)]
    [∀ b, IsManifold I ∞ (N b)] [∀ b, SigmaCompactSpace (N b)] [∀ b, ConnectedSpace (N b)]
    [∀ b, RiemannianBundle (fun x : N b => TangentSpace I x)] [∀ b, IsRiemannianManifold I (N b)]
    [∀ b, CompleteSpace (N b)]
    [∀ b, IsContinuousRiemannianBundle E (fun x : N b => TangentSpace I x)]
    [∀ b, T2Space (TangentBundle I (N b))] [mC : ∀ b, MetricSpace (C b)]
    (gN : ∀ b, SmoothRiemannianMetric I (N b)) (hgN : ∀ b, DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (gN b))
    (hsecN : ∀ b x, SectionalBoundedBelowAt (gN b) x 0)
    (n : ∀ b, N b) (o : ∀ b, C b) (Hc : ∀ b, DifferentialGeometry.Geometry.Metric.RadialConeData (o b))
    (hcone : ∀ b : ι, ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
      Nonempty (@KleinerLottApprox (N b) (C b) ((mN b).rescale R⁻¹ (inv_pos.mpr hR)) (mC b)
        (n b) (o b) τ))
    (hmodel : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∀ z : ∀ j, M (a j),
      ∃ b : ι, ∃ k : ℕ → ℕ, StrictMono k ∧
        @DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges (fun j => M (a (k j)))
          (fun j => (mM (a (k j))).rescale (ρ (a (k j)) (z (k j)))⁻¹ (inv_pos.mpr (hρ _ _)))
          (N b) (mN b) (fun j => z (k j)) (n b) ∧
        (∃ jm : ∀ j, PartialDiffeomorph I I (N b) (M (a (k j))) ∞, (∀ j, jm j (n b) = z (k j)) ∧
          ∀ r : ℝ, 0 < r → ∃ i₀ : ℕ, ∃ hsub : ∀ l,
            ((⟨Metric.ball (n b) r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens (N b)) :
              Set (N b)) ⊆ (jm (l + i₀)).source,
            ∀ K : Set (⟨Metric.ball (n b) r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens (N b)),
              IsCompact K → MetricCPConvergenceOn K 1
                (fun l => DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (jm (l + i₀)) _ (hsub l)
                  (scaleMetric ((ρ (a (k (l + i₀))) (z (k (l + i₀))))⁻¹ ^ 2)
                    (pow_pos (inv_pos.mpr (hρ _ _)) 2) (g (a (k (l + i₀))))))
                ((gN b).restrictOpen _) ((gN b).restrictOpen _)) ∧
        ∃ Hb : ℕ → ℝ, Tendsto Hb atTop atTop ∧ ∀ j,
          ∀ y ∈ @Metric.ball (M (a (k j)))
            ((mM (a (k j))).rescale (ρ (a (k j)) (z (k j)))⁻¹
              (inv_pos.mpr (hρ _ _))).toPseudoMetricSpace (z (k j)) (Hb j),
            SectionalBoundedBelowAt (scaleMetric ((ρ (a (k j)) (z (k j)))⁻¹ ^ 2)
              (pow_pos (inv_pos.mpr (hρ _ _)) 2) (g (a (k j)))) y (-((Hb j)⁻¹ ^ 2)))
    {ε δ' e T : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ' : 0 < δ') (he : 0 < e)
    (he1 : e < 1 / 40) :
    ∃ V : ℝ, T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ ∃ α₀ : ℕ, ∀ α : ℕ, α₀ < α → ∀ p : M α,
      ∃ s ∈ Icc T V, ∃ hs : 0 < s, ∃ b : ι,
        (∀ y ∈ Metric.ball p (400 * (s * ρ α p)),
          SectionalBoundedBelowAt (g α) y (-((1 / 60) ^ 2 * (s * ρ α p)⁻¹ ^ 2))) ∧
        Nonempty (@KleinerLottApprox (M α) (C b)
          ((mM α).rescale (s * ρ α p)⁻¹ (inv_pos.mpr (mul_pos hs (hρ α p)))) (mC b)
          p (o b) δ) ∧
        (letI := (mM α).rescale (s * ρ α p)⁻¹ (inv_pos.mpr (mul_pos hs (hρ α p)))
        let gR := scaleMetric ((s * ρ α p)⁻¹ ^ 2)
          (pow_pos (inv_pos.mpr (mul_pos hs (hρ α p))) 2) (g α)
        ∃ F : M α → ℝ, LipschitzWith (Real.toNNReal (1 + ε)) F ∧
          (∃ O : Set (M α), IsOpen O ∧ {x : M α | 3 / 40 ≤ dist x p ∧ dist x p ≤ 11} ⊆ O ∧
            ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O) ∧
          (∀ x, |F x - Metric.infDist x {p}| < e) ∧
          (∀ x, x ∉ {x : M α | 1 / 20 < dist x p ∧ dist x p < 20} →
            F x = Metric.infDist x {p}) ∧
          (∀ x y, |(F x - Metric.infDist x {p}) - (F y - Metric.infDist y {p})| ≤
            ε * dist x y) ∧
          (∀ x, 0 ≤ F x) ∧ F p = 0 ∧
          (∀ q ∈ {x : M α | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10},
            1 - ε ≤ Real.sqrt (gR.inner q (gradFun gR F q) (gradFun gR F q)) ∧
              Real.sqrt (gR.inner q (gradFun gR F q) (gradFun gR F q)) ≤ 1 + ε) ∧
          (∀ x, F x ∈ Icc (1 / 5 : ℝ) 2 → 1 / 5 - e < dist x p ∧ dist x p < 2 + e) ∧
          F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ {x : M α | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10} ∧
          (∃ O' : Set (M α), IsOpen O' ∧ F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O' ∧
            ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O' ∧ ∀ q ∈ O', gradFun gR F q ≠ 0) ∧
          ∃ L : ℝ, 0 ≤ L ∧ (∀ t, |deriv (annularCutoff cutoffProfile) t| ≤ L) ∧
            ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (F x)) ∧
            (∀ x, annularCutoff cutoffProfile (F x) ∈ Icc (0 : ℝ) 1) ∧
            (∀ x, F x ∈ Icc (3 / 10 : ℝ) (4 / 5) → annularCutoff cutoffProfile (F x) = 1) ∧
            tsupport (fun x => annularCutoff cutoffProfile (F x)) ⊆
              {x : M α | 1 / 5 - e < dist x p ∧ dist x p < 9 / 10 + e} ∧
            ∀ q, Real.sqrt (gR.inner q (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q)
              (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q)) ≤ L * (1 + ε)) ∧
        ∀ ρ' ∈ Icc (1 / 5 : ℝ) 2, ∃ Ψ : PartialDiffeomorph I I (M α) (N b) ∞,
          Ψ.source = Metric.ball p (ρ' * (s * ρ α p)) ∧ Ψ.target = univ := by
  obtain ⟨δ, hδ0, hδδ', hδr⟩ :=
    DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.exists_pos_lt_radialSmoothingConeError
      (θ := ε / 4) (by positivity) hδ'
  have hδ1 : δ < 1 := by
    have hle : DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.radialSmoothingConeError
        (ε / 4) ≤ 1 / 600 := min_le_left _ _
    linarith
  obtain ⟨V, hTV, α₀, hGC⟩ := exists_uniform_scale_interval_joint_witnesses hdim g hmetric ρ hρ
    gN hgN hsecN n o Hc hcone hmodel (T := T) hδ0 hδ1 hε hε1 he he1
  obtain ⟨α₁, hbuf⟩ := eventually_sectionalBound_of_sequential_normalized_bound g ρ hρ
    (fun a ha z => by
      obtain ⟨-, k, hk, -, -, Hb, hHb, hsec⟩ := hmodel a ha z
      exact ⟨k, hk, Hb, hHb, hsec⟩) V
  refine ⟨V, hTV, δ, hδ0, hδδ', max α₀ α₁, fun α hα p => ?_⟩
  obtain ⟨s, hsI, hs, b, ⟨φ⟩, -, h3⟩ := hGC α ((le_max_left _ _).trans_lt hα) p
  have hsec := hbuf α ((le_max_right _ _).trans_lt hα) p s hs hsI.2
  exact ⟨s, hsI, hs, b, hsec, ⟨φ⟩,
    DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.exists_buffered_radial_cutoff_of_kleinerLottApprox_at_scale (g α) (hmetric α) (mul_pos hs (hρ α p)) φ (Hc b) hsec
      hε hε1 hδr he he1, h3⟩

end

end DifferentialGeometry.Geometry.Collapse
