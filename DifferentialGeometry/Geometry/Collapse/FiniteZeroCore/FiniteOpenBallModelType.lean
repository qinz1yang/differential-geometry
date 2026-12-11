module

public import DifferentialGeometry.Topology.Morse.RegularLevel.OutwardFieldIsotopy
public import DifferentialGeometry.Geometry.Metric.Distance.DerivativeBound
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphInterior
public import DifferentialGeometry.Geometry.Metric.BallComparison
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.UniformCollarTransfer
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.FiniteCollarMargins
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialFunctionAtScale
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianConeScale
public import DifferentialGeometry.Analysis.Calculus.Cutoff.AnnularCutoffComp
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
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
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.ModelCoreTransfer
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialClausesAtScale
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.ScaledMinimizingDirections
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic

public section

set_option autoImplicit false

noncomputable section

section MovePulledCoreType

open Set Filter Bundle Metric
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology.Morse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type} [mM : ∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, SigmaCompactSpace (M i)]
  [rbM : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x)]
  [rmM : ∀ i, IsRiemannianManifold I (M i)] [cM : ∀ i, CompleteSpace (M i)]
  [crM : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x)]

theorem eventually_open_ball_core_type_of_pulled_core {m : ℕ}
    (hdim : Module.finrank ℝ E = m + 1)
    {N : Type} [mN : MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [pN : ProperSpace N]
    (gSeq : ∀ i, SmoothRiemannianMetric I (M i)) (hSeqNorm : ∀ i, IsMetricNorm (gSeq i))
    (n : N) (j : ∀ i, PartialDiffeomorph I I N (M i) ∞)
    (hsrc : ∀ᶠ i in atTop, Metric.closedBall n 4 ⊆ (j i).source)
    (hdist : ∀ᶠ i in atTop, ∀ x ∈ Metric.ball n 4, ∀ y ∈ Metric.ball n 4,
      |dist (j i x) (j i y) - dist x y| < 1 / 40)
    (hcov : ∀ᶠ i in atTop, Metric.ball (j i n) 3 ⊆ (j i : N → M i) '' Metric.ball n 4)
    (V : (x : N) → TangentSpace I x) {α B : ℝ} {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 32)
    (hεB : (ε : ℝ) * B < α)
    (hpair : ∀ᶠ i in atTop, ∀ x ∈ (j i).source, 1 / 20 ≤ dist n x → dist n x ≤ 3 →
      √((gSeq i).inner (j i x) (mfderiv I I (j i : N → M i) x (V x))
        (mfderiv I I (j i : N → M i) x (V x))) ≤ B ∧
      ∀ w ∈ Comparison.Soul.inwardMinimizingDirections (I := I) (gSeq i) (hSeqNorm i) (j i n) (j i x),
        (gSeq i).inner (j i x) (mfderiv I I (j i : N → M i) x (V x)) w ≤ -α)
    {u : N → ℝ} (hu : Continuous u) (hucpt : ∀ T, IsCompact {x | u x ≤ T})
    {T₀ : ℝ} (hT₀ : {x | u x ≤ T₀} ⊆ Metric.ball n (1 / 20))
    {Wu : Set N} (hWu : IsOpen Wu) (hWuT : {x | T₀ ≤ u x} ⊆ Wu)
    (huW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u Wu)
    (hVW : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle I N)) Wu)
    (huV : ∀ x, T₀ ≤ u x → 0 < mvfderiv (I := I) u x (V x))
    (η : ∀ i, M i → ℝ) (eη : ℕ → ℝ)
    (hη : ∀ᶠ i in atTop, eη i < 1 / 40 ∧ (∀ x, |η i x - dist (j i n) x| < eη i) ∧
      LipschitzWith ε (fun x => η i x - dist (j i n) x) ∧
      ∃ Wi : Set (M i), IsOpen Wi ∧
        (∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 → x ∈ Wi) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (η i) Wi ∧
        ∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 →
          (1 - (ε : ℝ)) ^ 2 ≤ (gSeq i).inner x (gradientFun (I := I) (gSeq i) (η i) x)
            (gradientFun (I := I) (gSeq i) (η i) x)) :
    ∃ T₁ : ℝ, T₀ < T₁ ∧ ∀ᶠ i in atTop, ∀ ρ ∈ Icc (1 / 5 : ℝ) 2, ∀ ρ' ∈ Ioo T₀ T₁,
      ∃ Ψ : PartialDiffeomorph I I (M i) N ∞,
        Ψ.source = Metric.ball (j i n) ρ ∧ Ψ.target = interior {x | u x ≤ ρ'} := by
  obtain ⟨Tb, hTb⟩ : ∃ Tb : ℝ, ∀ x ∈ closedBall n 3, u x < Tb := by
    obtain ⟨c, hc⟩ := ((isCompact_closedBall n 3).image hu).isBounded.bddAbove
    exact ⟨c + 1, fun x hx => by linarith [hc (mem_image_of_mem u hx)]⟩
  set T₁ : ℝ := max Tb (T₀ + 1) with hT₁def
  have hT₀₁ : T₀ < T₁ := by linarith [le_max_right Tb (T₀ + 1)]
  refine ⟨T₁, hT₀₁, ?_⟩
  filter_upwards [hsrc, hdist, hcov, hpair, hη] with i hsrci hdisti hcovi hpairi hηi ρ hρ ρ' hρ'
  obtain ⟨heη, hclη, hlipη, Wi, hWi, hCWi, hηWi, hgradη⟩ := hηi
  have heη0 : 0 ≤ eη i := (abs_nonneg _).trans (hclη (j i n)).le
  have hηc : Continuous (η i) :=
    (hlipη.continuous.add (continuous_const.dist continuous_id)).congr
      (fun x => sub_add_cancel (η i x) (dist (j i n) x))
  have hn4 : n ∈ ball n 4 := mem_ball_self (by norm_num)
  have hb4 : ball n 4 ⊆ (j i).source := ball_subset_closedBall.trans hsrci
  have hb3 : closedBall n 3 ⊆ ball n 4 := closedBall_subset_ball (by norm_num)
  obtain ⟨J, hJs, hJt, -⟩ := DifferentialGeometry.Geometry.Metric.exists_open_distance_ball_diffeomorph hdim (gSeq i) (hSeqNorm i)
    (by linarith : (ε : ℝ) < 1 / 4) heη hclη hlipη hWi hCWi hηWi hgradη hρ
  set D : Set N := closedBall n 3 ∩ {x | η i (j i x) ≤ ρ} with hDdef
  have hDsrc : D ⊆ (j i).source := fun x hx => hb4 (hb3 hx.1)
  have hsmall : ∀ x ∈ ball n 4, η i (j i x) ≤ ρ → dist x n < 3 := by
    intro x hx hxη
    have h1 := (abs_lt.mp (hdisti n hn4 x hx)).1
    have h2 := (abs_lt.mp (hclη (j i x))).1
    rw [dist_comm]
    linarith [hρ.2]
  have hjD : (j i : N → M i) '' D = {y | η i y ≤ ρ} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hy
      have hy' : η i y ≤ ρ := hy
      have hyb : y ∈ ball (j i n) 3 := by
        rw [mem_ball, dist_comm]
        have := (abs_lt.mp (hclη y)).1
        linarith [hρ.2]
      obtain ⟨x, hx, rfl⟩ := hcovi hyb
      exact ⟨x, ⟨mem_closedBall.mpr (hsmall x hx hy').le, hy'⟩, rfl⟩
  have hηjc : ContinuousOn (fun x => η i (j i x)) (closedBall n 3) :=
    hηc.comp_continuousOn ((j i).contMDiffOn.continuousOn.mono fun x hx => hb4 (hb3 hx))
  have hDcl : IsClosed D := hηjc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  set O : Set N := ((j i).source ∩ ball n 4) ∩ (fun x => η i (j i x)) ⁻¹' Iio ρ with hOdef
  have hOo : IsOpen O :=
    (hηc.comp_continuousOn ((j i).contMDiffOn.continuousOn.mono inter_subset_left)).isOpen_inter_preimage
      ((j i).open_source.inter isOpen_ball) isOpen_Iio
  have hOD : O ⊆ D := fun x hx => by
    have hlt : η i (j i x) < ρ := hx.2
    exact ⟨mem_closedBall.mpr (hsmall x hx.1.2 hlt.le).le, show η i (j i x) ≤ ρ from hlt.le⟩
  have hAD : {x | u x ≤ T₀} ⊆ interior D := by
    intro x hx
    have hxn : x ∈ ball n (1 / 20) := hT₀ hx
    have hx4 : x ∈ ball n 4 := _root_.Metric.ball_subset_ball (by norm_num) hxn
    refine interior_maximal hOD hOo ⟨⟨hb4 hx4, hx4⟩, ?_⟩
    have h1 := (abs_lt.mp (hdisti n hn4 x hx4)).2
    have h2 := (abs_lt.mp (hclη (j i x))).2
    have h3 : dist n x < 1 / 20 := by rw [dist_comm]; exact mem_ball.mp hxn
    change η i (j i x) < ρ
    linarith [hρ.1]
  have hDb : D ⊆ {x | u x < T₁} := fun x hx =>
    lt_of_lt_of_le (hTb x hx.1) (le_max_left _ _)
  have hKc : IsCompact (u ⁻¹' Icc T₀ T₁) :=
    (hucpt T₁).of_isClosed_subset (isClosed_Icc.preimage hu) fun x hx => hx.2
  have hKW : u ⁻¹' Icc T₀ T₁ ⊆ Wu := fun x hx => hWuT hx.1
  have hpos : ∀ x ∈ u ⁻¹' Icc T₀ T₁, 0 < mvfderiv (I := I) u x (V x) := fun x hx => huV x hx.1
  have hdef : ∀ q ∈ frontier D, ∃ U : Set N, IsOpen U ∧ q ∈ U ∧ ∃ f : N → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U ∧ D ∩ U = {x | f x ≤ 0} ∩ U ∧
        0 < mvfderiv (I := I) f q (V q) := by
    intro q hq
    have hqD : q ∈ D := hDcl.frontier_subset hq
    have hq4 : q ∈ ball n 4 := hb3 hqD.1
    have hqs : q ∈ (j i).source := hb4 hq4
    have hqρ : η i (j i q) = ρ := by
      refine le_antisymm hqD.2 (not_lt.mp fun hlt => hq.2 ?_)
      exact interior_maximal hOD hOo ⟨⟨hqs, hq4⟩, hlt⟩
    have hcl := abs_lt.mp (hclη (j i q))
    have hdq := abs_lt.mp (hdisti n hn4 q hq4)
    have hlo : 1 / 10 ≤ dist (j i n) (j i q) := by linarith [hρ.1]
    have hhi : dist (j i n) (j i q) ≤ 10 := by linarith [hρ.2]
    have hjqW : j i q ∈ Wi := hCWi (j i q) hlo hhi
    refine ⟨((j i).source ∩ ball n 4) ∩ (j i : N → M i) ⁻¹' Wi,
      ((j i).contMDiffOn.continuousOn.mono inter_subset_left).isOpen_inter_preimage
        ((j i).open_source.inter isOpen_ball) hWi,
      ⟨⟨hqs, hq4⟩, hjqW⟩, fun x => η i (j i x) - ρ, ?_, ?_, ?_⟩
    · intro x hx
      have hjx : ContMDiffAt I I ∞ (j i : N → M i) x :=
        (j i).contMDiffOn.contMDiffAt ((j i).open_source.mem_nhds hx.1.1)
      have hηx : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (η i) (j i x) :=
        hηWi.contMDiffAt (hWi.mem_nhds hx.2)
      exact ((hηx.comp x hjx).sub contMDiffAt_const).contMDiffWithinAt
    · ext x
      constructor
      · rintro ⟨hxD, hxU⟩
        have hxρ : η i (j i x) ≤ ρ := hxD.2
        exact ⟨show η i (j i x) - ρ ≤ 0 from sub_nonpos.mpr hxρ, hxU⟩
      · rintro ⟨hxf, hxU⟩
        have hxρ : η i (j i x) ≤ ρ := sub_nonpos.mp (show η i (j i x) - ρ ≤ 0 from hxf)
        exact ⟨⟨mem_closedBall.mpr (hsmall x hxU.1.2 hxρ).le, hxρ⟩, hxU⟩
    · have hjd : MDifferentiableAt I I (j i : N → M i) q :=
        (j i).mdifferentiableAt (by simp) hqs
      have hηd : MDifferentiableAt I 𝓘(ℝ, ℝ) (η i) (j i q) :=
        (hηWi.contMDiffAt (hWi.mem_nhds hjqW)).mdifferentiableAt (by simp)
      have hcomp : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => η i (j i x)) q := hηd.comp q hjd
      have hsub : mvfderiv (I := I) (fun x => η i (j i x) - ρ) q (V q) =
          mvfderiv (I := I) (η i) (j i q) (mfderiv I I (j i : N → M i) q (V q)) := by
        have h1 : mvfderiv (I := I) (fun x => η i (j i x) - ρ) q =
            mvfderiv (I := I) (fun x => η i (j i x)) q -
              mvfderiv (I := I) (fun _ : N => ρ) q :=
          mvfderiv_fun_sub hcomp mdifferentiableAt_const
        rw [h1, mvfderiv_const, sub_zero]
        exact mvfderiv_comp_apply q hηd hjd (V q)
      rw [hsub]
      have hpq : j i n ≠ j i q := fun h => by
        rw [h, dist_self] at hlo
        norm_num at hlo
      have hann1 : 1 / 20 ≤ dist n q := by linarith [hρ.1]
      have hann2 : dist n q ≤ 3 := by linarith [hρ.2]
      obtain ⟨hZB, hdir⟩ := hpairi q hqs hann1 hann2
      have h := DifferentialGeometry.Geometry.Metric.Distance.sub_mul_le_mvfderiv_of_lipschitz_sub_dist (I := I) (gSeq i) (hSeqNorm i) hpq
        hηd hlipη hZB hdir
      linarith
  obtain ⟨K, -, -, -, -, hK1⟩ := exists_isotopy_of_common_outward_field hu hWu huW
    (⟨hρ'.1, hρ'.2⟩ : ρ' ∈ Ioo T₀ T₁) hKc hKW V hVW hpos hDcl hAD hDb hdef
  have hA : (Diffeomorph.refl I (M i) ∞) '' ((j i : N → M i) '' D) = {y | η i y ≤ ρ} := by
    rw [hjD]
    exact image_id _
  obtain ⟨Ψ, hΨs, hΨt, -⟩ := Topology.Manifold.exists_partialDiffeomorph_interior_of_core_isotopies (j i) hDsrc
    (Diffeomorph.refl I (M i) ∞) hA J hJs hJt (K 1) hK1
  exact ⟨Ψ.symm, by rw [PartialDiffeomorph.symm_source, hΨt],
    by rw [PartialDiffeomorph.symm_target, hΨs]⟩

end DifferentialGeometry.Geometry.Collapse

end MovePulledCoreType

open Set Filter Bundle Metric
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Comparison.FiniteMetric

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

private theorem sqrt_scale_le_four {a c : ℝ} (hc : 0 ≤ c) (ha : a ≤ 16) :
    Real.sqrt (c ^ 2 * a) ≤ 4 * c := by
  rw [Real.sqrt_le_left (mul_nonneg (by norm_num) hc)]
  calc
    c ^ 2 * a ≤ c ^ 2 * 16 := mul_le_mul_of_nonneg_left ha (sq_nonneg c)
    _ = (4 * c) ^ 2 := by ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type} [mM : ∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, SigmaCompactSpace (M i)]
  [rbM : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x)]
  [rmM : ∀ i, IsRiemannianManifold I (M i)] [hMc : ∀ i, CompleteSpace (M i)]
  [crM : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x)]

theorem exists_scale_eventually_open_ball_model_type_finite {mdim : ℕ}
    (hdim : Module.finrank ℝ E = mdim + 1)
    {N : Type} [mN : MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [pN : ProperSpace N]
    [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
    {r : ℕ∞} (hr : 1 ≤ r)
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (n : N) {C : Type} [MetricSpace C] {o : C} (Hc : RadialConeData o)
    (hcone : ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
      Nonempty (@Approximation.KleinerLottApproximation.KleinerLottApprox N C (mN.rescale R⁻¹ (inv_pos.mpr hR)) _ n o τ))
    (gSeq : ∀ i, SmoothRiemannianMetric I (M i)) (hSeqNorm : ∀ i, IsMetricNorm (gSeq i))
    (j : ∀ i, PartialDiffeomorph I I N (M i) ∞)
    (hexh : ∀ K : Set N, IsCompact K → ∀ᶠ i in atTop, K ⊆ (j i).source)
    (hconv : ∀ (x : N) (L : Set E), IsCompact L → L ⊆ (extChartAt I x).target →
      MapCPConvergenceOn L 1
        (fun i => pullbackMetricCoefficients (gSeq i) ((j i : N → M i) ∘ (extChartAt I x).symm))
        (Approximation.FiniteMetric.Smoothing.chartCoeff G x))
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball n R, ∀ y ∈ ball n R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (hcover : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
      ball (j i n) a ⊆ (j i : N → M i) '' ball n b)
    (hGH : Approximation.PointedGHConverges (fun i => j i n) n)
    (Hb : ℕ → ℝ) (hHb : Tendsto Hb atTop atTop)
    (hsecM : ∀ i, ∀ y ∈ Metric.ball (j i n) (Hb i),
      Comparison.SectionalBoundedBelowAt (gSeq i) y (-((Hb i)⁻¹ ^ 2)))
    (V : (x : N) → TangentSpace I x) {A₂ : ℝ}
    (hVB : ∀ x, G.inner x (V x) (V x) ≤ 4)
    (hVdir : ∀ x, A₂ ≤ dist n x → ∀ v ∈ G.finiteMinimizingDirectionsTo {n} x,
      G.inner x (V x) v ≤ -(1 / 4))
    {u : N → ℝ} (hu : Continuous u) (hucpt : ∀ T, IsCompact {x | u x ≤ T}) {T₀ : ℝ}
    {Wu : Set N} (hWu : IsOpen Wu) (hWuT : {x | T₀ ≤ u x} ⊆ Wu)
    (huW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u Wu)
    (hVW : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle I N)) Wu)
    (huV : ∀ x, T₀ ≤ u x → 0 < mvfderiv (I := I) u x (V x))
    (hcore : ∀ T : ℝ, T₀ < T → ∃ Ψ : PartialDiffeomorph I I N N ∞,
      Ψ.source = interior {x | u x ≤ T} ∧ Ψ.target = univ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ᶠ i in atTop, ∀ ρ ∈ Icc (1 / 5 : ℝ) 2,
      ∃ Ψ : PartialDiffeomorph I I (M i) N ∞,
        Ψ.source = Metric.ball (j i n) (ρ * R) ∧ Ψ.target = univ := by
  obtain ⟨B₀, hB₀⟩ := (hucpt T₀).isBounded.subset_ball n
  have hmetricM : ∀ i a b, riemannianEDistOf (gSeq i) a b = ENNReal.ofReal (dist a b) :=
    fun i => DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment (gSeq i) (hSeqNorm i)
  obtain ⟨R₂, -, hG1⟩ := exists_scale_eventually_cone_radial_witnesses (M := M) gSeq hmetricM
    hGH Hc hcone Hb hHb hsecM (δ := 1 / 2) (ε := ((1 / 64 : ℝ≥0) : ℝ)) (e := 1 / 80)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max R₂ (max (20 * |A₂| + 1) (20 * |B₀| + 1)),
    lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans (le_max_right _ _)),
    fun R hRR => ?_⟩
  have hR2 : R₂ ≤ R := (le_max_left _ _).trans hRR
  have hRA : 20 * |A₂| + 1 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hRR)
  have hRB : 20 * |B₀| + 1 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hRR)
  have hR : 0 < R := by linarith only [hRA, abs_nonneg A₂]
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have hA₂R : A₂ ≤ R / 20 := by linarith only [hRA, le_abs_self A₂]
  have hB₀R : B₀ < R / 20 := by linarith only [hRB, le_abs_self B₀]
  let Q : ∀ i, (M i → ℝ) → Prop := fun i F =>
    letI := (mM i).rescale R⁻¹ (inv_pos.mpr hR)
    let gR : SmoothRiemannianMetric I (M i) :=
      scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (gSeq i)
    (1 / 80 : ℝ) < 1 / 40 ∧ (∀ x, |F x - dist (j i n) x| < 1 / 80) ∧
      LipschitzWith (1 / 64 : ℝ≥0) (fun x => F x - dist (j i n) x) ∧
      ∃ W : Set (M i), IsOpen W ∧ (∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 → x ∈ W) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F W ∧
        ∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 →
          (1 - ((1 / 64 : ℝ≥0) : ℝ)) ^ 2 ≤ gR.inner x (gradientFun (I := I) gR F x)
            (gradientFun (I := I) gR F x)
  have hQ : ∀ᶠ i in atTop, ∃ F, Q i F := by
    filter_upwards [hG1 R hR hR2] with i hi
    obtain ⟨-, F, -, hFO, hFclose, -, hFdiff, -, -, hFgrad, -⟩ := hi
    exact ⟨F, core_clauses_of_radial_clauses_at_scale (gSeq i) hR (j i n) (by norm_num)
      (by norm_num) ⟨hFO, hFclose, hFdiff, fun q hq => (hFgrad q hq).1⟩⟩
  let η : ∀ i, M i → ℝ := fun i =>
    @dite _ (∃ F, Q i F) (Classical.propDecidable _) (fun h => h.choose) (fun _ _ => 0)
  have hηQ : ∀ᶠ i in atTop, Q i (η i) := by
    filter_upwards [hQ] with i hi
    have hηi : η i = hi.choose := dite_eq_left hi
    rw [hηi]
    exact hi.choose_spec
  set CR : Set N := {x | R / 20 ≤ dist n x ∧ dist n x ≤ 3 * R} with hCRdef
  have hCRc : IsCompact CR := by
    refine (isCompact_closedBall n (3 * R)).of_isClosed_subset ?_ fun x hx => ?_
    · exact (isClosed_le continuous_const (continuous_const.dist continuous_id)).inter
        (isClosed_le (continuous_const.dist continuous_id) continuous_const)
    · rw [mem_closedBall, dist_comm]
      exact hx.2
  have hCRW : CR ⊆ Wu := by
    intro x hx
    apply hWuT
    by_contra hlt
    have hlt' : u x < T₀ := not_le.mp hlt
    have hxb := hB₀ (show u x ≤ T₀ from hlt'.le)
    rw [mem_ball, dist_comm] at hxb
    exact (not_lt_of_ge hx.1) (hxb.trans hB₀R)
  let jK : ∀ i, PartialDiffeomorph I I N (M i) (2 : ℕ) := fun i =>
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE (j i) (WithTop.coe_le_coe.mpr le_top)
  have hB4 := eventually_pushforward_inner_le_of_finite_limit hr G hGnorm gSeq hmetricM
    (K := 2) le_rfl n jK hexh hconv hdist hcover hCRc n V (hVW.continuousOn.mono hCRW)
    (a := 1 / 4) (B := 2) two_pos
    (fun x hx v hv => hVdir x (hA₂R.trans hx.1) v hv)
    (fun x _ => by norm_num; exact hVB x) (α := 1 / 8) (by norm_num)
  refine (fun hstep => ?_) (eventually_open_ball_core_type_of_pulled_core
    (mM := fun i => (mM i).rescale R⁻¹ hRi)
    (rbM := fun i => radialScaledBundle (gSeq i) R⁻¹ hRi)
    (rmM := fun i => radialScaledManifold (m := mM i) (gSeq i) (hmetricM i) R⁻¹ hRi)
    (cM := fun i => ((mM i).rescale_completeSpace_iff R⁻¹ hRi).mpr (hMc i))
    (crM := fun i => Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos hRi 2) (gSeq i)).toContinuousRiemannianMetric))
    (mN := mN.rescale R⁻¹ hRi) (pN := (_root_.MetricSpace.properSpace_rescale_iff mN R⁻¹ hRi).mpr pN)
    hdim (fun i => scaleMetric (R⁻¹ ^ 2) (pow_pos hRi 2) (gSeq i))
    (fun i => isMetricNorm_of_riemannianBundle _) n j ?hsrc ?hdist ?hcov V
    (α := 1 / 8 * R⁻¹) (B := 4 * R⁻¹) (ε := (1 / 64 : ℝ≥0)) ?hε ?hεB ?hpair hu hucpt
    (T₀ := T₀) ?hT₀ hWu hWuT huW hVW huV η (fun _ => 1 / 80) ?hη)
  case hsrc =>
    filter_upwards [hexh _ (isCompact_closedBall n (4 * R))] with i hi x hx
    apply hi
    have hx' : R⁻¹ * dist x n ≤ 4 := hx
    rw [mem_closedBall]
    have := mul_le_mul_of_nonneg_left hx' hR.le
    rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, mul_comm] at this
  case hdist =>
    filter_upwards [hdist (4 * R) (R / 40) (by positivity)] with i hi x hx y hy
    have hx' : R⁻¹ * dist x n < 4 := hx
    have hy' : R⁻¹ * dist y n < 4 := hy
    have hx4 : x ∈ ball n (4 * R) := by
      rw [mem_ball]
      have := mul_lt_mul_of_pos_left hx' hR
      rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, mul_comm] at this
    have hy4 : y ∈ ball n (4 * R) := by
      rw [mem_ball]
      have := mul_lt_mul_of_pos_left hy' hR
      rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, mul_comm] at this
    have h := hi x hx4 y hy4
    change |R⁻¹ * dist (j i x) (j i y) - R⁻¹ * dist x y| < 1 / 40
    rw [← mul_sub, abs_mul, abs_of_pos hRi]
    calc R⁻¹ * |dist (j i x) (j i y) - dist x y| < R⁻¹ * (R / 40) :=
          mul_lt_mul_of_pos_left h hRi
      _ = 1 / 40 := by field_simp
  case hcov =>
    filter_upwards [hcover (3 * R) (4 * R) (by positivity) (by linarith only [hR])] with i hi
    have h1 := MetricSpace.rescale_ball (mM i) R⁻¹ hRi (j i n) (3 * R)
    have h2 := MetricSpace.rescale_ball mN R⁻¹ hRi n (4 * R)
    rw [show R⁻¹ * (3 * R) = 3 by field_simp] at h1
    rw [show R⁻¹ * (4 * R) = 4 by field_simp] at h2
    rw [h1, h2]
    exact hi
  case hε => norm_num
  case hεB =>
    have : ((1 / 64 : ℝ≥0) : ℝ) = 1 / 64 := by norm_num
    rw [this]
    nlinarith only [hRi]
  case hpair =>
    filter_upwards [hB4] with i hi x hxs h1 h2
    have h1' : 1 / 20 ≤ R⁻¹ * dist n x := h1
    have h2' : R⁻¹ * dist n x ≤ 3 := h2
    have hxC : x ∈ CR := by
      constructor
      · have hscaled := mul_le_mul_of_nonneg_left h1' hR.le
        rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at hscaled
        linarith only [hscaled]
      · have hscaled := mul_le_mul_of_nonneg_left h2' hR.le
        rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at hscaled
        linarith only [hscaled]
    obtain ⟨hZB, hZdir⟩ := hi x hxC
    set Z := mfderiv I I (j i : N → M i) x (V x) with hZdef
    refine ⟨?_, ?_⟩
    · change √(R⁻¹ ^ 2 * (gSeq i).inner (j i x) Z Z) ≤ 4 * R⁻¹
      have hZB0 : (gSeq i).inner (j i x) Z Z ≤ (2 * 2) ^ 2 := hZB
      have hZB' : (gSeq i).inner (j i x) Z Z ≤ 16 := by norm_num at hZB0; exact hZB0
      exact sqrt_scale_le_four hRi.le hZB'
    · have hV' : ∀ w ∈ Comparison.Soul.inwardMinimizingDirections (I := I) (gSeq i) (hSeqNorm i) (j i n) (j i x),
          (gSeq i).inner (j i x) (R⁻¹ • Z) w ≤ -(1 / 8 * R⁻¹) := by
        intro w hw
        have h : (gSeq i).inner (j i x) Z w ≤ -(1 / 8) :=
          inner_le_of_mem_inwardMinimizingDirections_of_finite (gSeq i) (hSeqNorm i) hZdir hw
        rw [map_smul, smul_apply, smul_eq_mul]
        have hscaled := mul_le_mul_of_nonneg_left h hRi.le
        linarith only [hscaled]
      have h := radialScaled_field_pairing_le (gSeq i) (hSeqNorm i) hR (j i n) (j i x)
        (R⁻¹ • Z) hV'
      rwa [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at h
  case hT₀ =>
    intro x hx
    have hb := hB₀ hx
    rw [mem_ball] at hb
    change R⁻¹ * dist x n < 1 / 20
    calc R⁻¹ * dist x n < R⁻¹ * (R / 20) :=
          mul_lt_mul_of_pos_left (hb.trans hB₀R) hRi
      _ = 1 / 20 := by field_simp
  case hη =>
    filter_upwards [hηQ] with i hi
    exact hi
  obtain ⟨T₁, hT₁, hfin⟩ := hstep
  obtain ⟨Ψb, hΨbs, hΨbt⟩ := hcore ((T₀ + T₁) / 2) (by linarith only [hT₁])
  filter_upwards [hfin] with i hi ρ hρ
  obtain ⟨Ψ, hΨs, hΨt⟩ := hi ρ hρ ((T₀ + T₁) / 2)
    ⟨by linarith only [hT₁], by linarith only [hT₁]⟩
  have hball' : @Metric.ball (M i) ((mM i).rescale R⁻¹ hRi).toPseudoMetricSpace (j i n) ρ =
      Metric.ball (j i n) (ρ * R) := by
    have h := MetricSpace.rescale_ball (mM i) R⁻¹ hRi (j i n) (ρ * R)
    rwa [show R⁻¹ * (ρ * R) = ρ by field_simp] at h
  refine ⟨Ψ.trans Ψb, ?_, ?_⟩
  · rw [PartialDiffeomorph.trans_source, hΨs, hΨbs]
    refine (inter_eq_left.mpr fun y hy => ?_).trans hball'
    have hy' : y ∈ Ψ.source := by rw [hΨs]; exact hy
    have h := Ψ.toPartialEquiv.map_source hy'
    rw [hΨt] at h
    exact h
  · apply eq_univ_of_forall
    intro w
    have hw : w ∈ Ψb.target := by rw [hΨbt]; exact mem_univ w
    refine ⟨hw, ?_⟩
    have h := Ψb.toPartialEquiv.map_target hw
    change Ψb.symm w ∈ Ψ.target
    rw [hΨt]
    rw [hΨbs] at h
    exact h

end DifferentialGeometry.Geometry.Collapse
