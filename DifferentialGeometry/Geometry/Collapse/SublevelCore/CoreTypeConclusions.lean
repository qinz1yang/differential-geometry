module

public import DifferentialGeometry.Geometry.Collapse.SublevelCore.PointDistanceCoreApplications
public import DifferentialGeometry.Geometry.Metric.BallComparison
public import DifferentialGeometry.Geometry.Metric.Distance.DerivativeBound
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphInterior
public import DifferentialGeometry.Topology.Morse.RegularLevel.OutwardFieldIsotopy
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

section MovePulledCoreClosed

public section

set_option autoImplicit false

noncomputable section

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

theorem eventually_closed_core_of_pulled_core
    {N : Type} [mN : MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [pN : ProperSpace N]
    (gSeq : ∀ i, SmoothRiemannianMetric I (M i)) (hSeqNorm : ∀ i, IsMetricNorm (gSeq i))
    (n : N) (j : ∀ i, PartialDiffeomorph I I N (M i) ∞)
    (hsrc : ∀ᶠ i in atTop, Metric.closedBall n 4 ⊆ (j i).source)
    (hdist : ∀ᶠ i in atTop, ∀ x ∈ Metric.ball n 4, ∀ y ∈ Metric.ball n 4,
      |dist (j i x) (j i y) - dist x y| < 1 / 40)
    (hcov : ∀ᶠ i in atTop, Metric.ball (j i n) 3 ⊆ (j i : N → M i) '' Metric.ball n 4)
    (V : (x : N) → TangentSpace I x) {α B : ℝ} {ε : ℝ≥0}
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
    (huV : ∀ x, T₀ ≤ u x → 0 < mvfderiv (I := I) u x (V x)) :
    ∃ T₁ : ℝ, T₀ < T₁ ∧ ∀ᶠ i in atTop, ∀ (η : M i → ℝ) (eη : ℝ), eη < 1 / 40 →
      (∀ x, |η x - dist (j i n) x| < eη) →
      LipschitzWith ε (fun x => η x - dist (j i n) x) →
      (∃ Wi : Set (M i), IsOpen Wi ∧
        (∀ x, 1 / 10 ≤ dist (j i n) x → dist (j i n) x ≤ 10 → x ∈ Wi) ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η Wi) →
      ∀ ρ ∈ Icc (1 / 5 : ℝ) 2, ∀ ρ' ∈ Ioo T₀ T₁,
        ∃ Ψ : PartialDiffeomorph I I (M i) N ∞,
          {y | η y ≤ ρ} ⊆ Ψ.source ∧ Ψ '' {y | η y ≤ ρ} = {x | u x ≤ ρ'} := by
  obtain ⟨Tb, hTb⟩ : ∃ Tb : ℝ, ∀ x ∈ closedBall n 3, u x < Tb := by
    obtain ⟨c, hc⟩ := ((isCompact_closedBall n 3).image hu).isBounded.bddAbove
    exact ⟨c + 1, fun x hx => by linarith [hc (mem_image_of_mem u hx)]⟩
  set T₁ : ℝ := max Tb (T₀ + 1) with hT₁def
  have hT₀₁ : T₀ < T₁ := by linarith [le_max_right Tb (T₀ + 1)]
  refine ⟨T₁, hT₀₁, ?_⟩
  filter_upwards [hsrc, hdist, hcov, hpair] with i hsrci hdisti hcovi hpairi η eη heη hclη hlipη
    hηW ρ hρ ρ' hρ'
  obtain ⟨Wi, hWi, hCWi, hηWi⟩ := hηW
  have hηc : Continuous η :=
    (hlipη.continuous.add (continuous_const.dist continuous_id)).congr
      (fun x => sub_add_cancel (η x) (dist (j i n) x))
  have hn4 : n ∈ ball n 4 := mem_ball_self (by norm_num)
  have hb4 : ball n 4 ⊆ (j i).source := ball_subset_closedBall.trans hsrci
  have hb3 : closedBall n 3 ⊆ ball n 4 := closedBall_subset_ball (by norm_num)
  set D : Set N := closedBall n 3 ∩ {x | η (j i x) ≤ ρ} with hDdef
  have hDsrc : D ⊆ (j i).source := fun x hx => hb4 (hb3 hx.1)
  have hsmall : ∀ x ∈ ball n 4, η (j i x) ≤ ρ → dist x n < 3 := by
    intro x hx hxη
    have h1 := (abs_lt.mp (hdisti n hn4 x hx)).1
    have h2 := (abs_lt.mp (hclη (j i x))).1
    rw [dist_comm]
    linarith [hρ.2]
  have hjD : (j i : N → M i) '' D = {y | η y ≤ ρ} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hy
      have hy' : η y ≤ ρ := hy
      have hyb : y ∈ ball (j i n) 3 := by
        rw [mem_ball, dist_comm]
        have := (abs_lt.mp (hclη y)).1
        linarith [hρ.2]
      obtain ⟨x, hx, rfl⟩ := hcovi hyb
      exact ⟨x, ⟨mem_closedBall.mpr (hsmall x hx hy').le, hy'⟩, rfl⟩
  have hηjc : ContinuousOn (fun x => η (j i x)) (closedBall n 3) :=
    hηc.comp_continuousOn ((j i).contMDiffOn.continuousOn.mono fun x hx => hb4 (hb3 hx))
  have hDcl : IsClosed D := hηjc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  set O : Set N := ((j i).source ∩ ball n 4) ∩ (fun x => η (j i x)) ⁻¹' Iio ρ with hOdef
  have hOo : IsOpen O :=
    (hηc.comp_continuousOn ((j i).contMDiffOn.continuousOn.mono inter_subset_left)).isOpen_inter_preimage
      ((j i).open_source.inter isOpen_ball) isOpen_Iio
  have hOD : O ⊆ D := fun x hx => by
    have hlt : η (j i x) < ρ := hx.2
    exact ⟨mem_closedBall.mpr (hsmall x hx.1.2 hlt.le).le, show η (j i x) ≤ ρ from hlt.le⟩
  have hAD : {x | u x ≤ T₀} ⊆ interior D := by
    intro x hx
    have hxn : x ∈ ball n (1 / 20) := hT₀ hx
    have hx4 : x ∈ ball n 4 := _root_.Metric.ball_subset_ball (by norm_num) hxn
    refine interior_maximal hOD hOo ⟨⟨hb4 hx4, hx4⟩, ?_⟩
    have h1 := (abs_lt.mp (hdisti n hn4 x hx4)).2
    have h2 := (abs_lt.mp (hclη (j i x))).2
    have h3 : dist n x < 1 / 20 := by rw [dist_comm]; exact mem_ball.mp hxn
    change η (j i x) < ρ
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
    have hqρ : η (j i q) = ρ := by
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
      ⟨⟨hqs, hq4⟩, hjqW⟩, fun x => η (j i x) - ρ, ?_, ?_, ?_⟩
    · intro x hx
      have hjx : ContMDiffAt I I ∞ (j i : N → M i) x :=
        (j i).contMDiffOn.contMDiffAt ((j i).open_source.mem_nhds hx.1.1)
      have hηx : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ η (j i x) :=
        hηWi.contMDiffAt (hWi.mem_nhds hx.2)
      exact ((hηx.comp x hjx).sub contMDiffAt_const).contMDiffWithinAt
    · ext x
      constructor
      · rintro ⟨hxD, hxU⟩
        have hxρ : η (j i x) ≤ ρ := hxD.2
        exact ⟨show η (j i x) - ρ ≤ 0 from sub_nonpos.mpr hxρ, hxU⟩
      · rintro ⟨hxf, hxU⟩
        have hxρ : η (j i x) ≤ ρ := sub_nonpos.mp (show η (j i x) - ρ ≤ 0 from hxf)
        exact ⟨⟨mem_closedBall.mpr (hsmall x hxU.1.2 hxρ).le, hxρ⟩, hxU⟩
    · have hjd : MDifferentiableAt I I (j i : N → M i) q :=
        (j i).mdifferentiableAt (by simp) hqs
      have hηd : MDifferentiableAt I 𝓘(ℝ, ℝ) η (j i q) :=
        (hηWi.contMDiffAt (hWi.mem_nhds hjqW)).mdifferentiableAt (by simp)
      have hcomp : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => η (j i x)) q := hηd.comp q hjd
      have hsub : mvfderiv (I := I) (fun x => η (j i x) - ρ) q (V q) =
          mvfderiv (I := I) η (j i q) (mfderiv I I (j i : N → M i) q (V q)) := by
        have h1 : mvfderiv (I := I) (fun x => η (j i x) - ρ) q =
            mvfderiv (I := I) (fun x => η (j i x)) q -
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
  refine ⟨(j i).symm.trans (K 1).toPartialDiffeomorph, ?_, ?_⟩
  · rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.symm_source, ← hjD]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(j i).map_source (hDsrc hx), mem_univ _⟩
  · rw [← hjD, ← hK1, image_image]
    refine image_congr fun x hx => ?_
    change (K 1) ((j i).toPartialEquiv.symm ((j i).toPartialEquiv x)) = (K 1) x
    rw [(j i).toPartialEquiv.left_inv (hDsrc hx)]

end DifferentialGeometry.Geometry.Collapse
end
end
end MovePulledCoreClosed

section MoveOpenBallSublevelType

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Manifold

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type} [mN : MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [SigmaCompactSpace N]
  [rbN : RiemannianBundle (fun x : N => TangentSpace I x)] [rmN : IsRiemannianManifold I N]
  [cN : CompleteSpace N] [crN : IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]
  {M : ℕ → Type} [mM : ∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, SigmaCompactSpace (M i)]
  [rbM : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x)]
  [rmM : ∀ i, IsRiemannianManifold I (M i)] [cM : ∀ i, CompleteSpace (M i)]
  [crM : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x)]

theorem eventually_open_ball_sublevel_type {m : ℕ} (hdim : Module.finrank ℝ E = m + 1)
    (g : SmoothRiemannianMetric I N) (hNorm : IsMetricNorm g)
    (U : TopologicalSpace.Opens N) (n : U)
    (hbuffer : Metric.closedBall (n : N) 10 ⊆ U)
    (hSeq : ℕ → SmoothRiemannianMetric I U)
    (gSeq : ∀ i, SmoothRiemannianMetric I (M i))
    (hSeqNorm : ∀ i, IsMetricNorm (gSeq i))
    (j : ∀ i, PartialDiffeomorph I I U (M i) ∞)
    (hj : ∀ i, (j i).source = univ)
    (hmetric : ∀ i, ∀ x : U, ∀ v w : TangentSpace I x,
      (hSeq i).inner x v w = (gSeq i).inner (j i x)
        (mfderiv I I (j i : U → M i) x v) (mfderiv I I (j i : U → M i) x w))
    (hconv : ∀ C : Set U, IsCompact C →
      MetricCPConvergenceOn C 1 hSeq (g.restrictOpen U) (g.restrictOpen U))
    {ζ : N → ℝ} {εN : ℝ≥0} (hεN : (εN : ℝ) ≤ 1 / 64)
    (hclose : ∀ x, |ζ x - dist (n : N) x| < 1 / 80)
    (hlip : LipschitzWith εN (fun x => ζ x - dist (n : N) x))
    {Wζ : Set N} (hWζ : IsOpen Wζ)
    (hcollarW : ∀ x, 3 / 4 < dist (n : N) x → dist (n : N) x < 5 / 4 → x ∈ Wζ)
    (hζW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ζ Wζ)
    (V : (x : N) → TangentSpace I x)
    (hVB : ∀ x, 3 / 4 < dist (n : N) x → dist (n : N) x < 5 / 4 → g.inner x (V x) (V x) ≤ 4)
    (hVdir : ∀ x, 3 / 4 < dist (n : N) x → dist (n : N) x < 5 / 4 →
      ∀ w ∈ Comparison.Soul.inwardMinimizingDirections (I := I) g hNorm (n : N) x, g.inner x (V x) w ≤ -(1 / 4))
    {u : N → ℝ} (hu : Continuous u) (hucpt : ∀ T, IsCompact {x | u x ≤ T})
    {T₀ : ℝ} (hT₀ : {x | u x ≤ T₀} ⊆ Metric.ball (n : N) (1 / 2))
    {Wu : Set N} (hWu : IsOpen Wu) (hWuT : {x | T₀ ≤ u x} ⊆ Wu)
    (huW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u Wu)
    (hVW : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle I N)) Wu)
    (huV : ∀ x, T₀ ≤ u x → 0 < mvfderiv (I := I) u x (V x))
    {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 32)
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
  obtain ⟨T₁, hT₁, hK, hM⟩ := eventually_core_isotopies_of_point_distance_core g hNorm U n hbuffer
    hSeq gSeq hSeqNorm j hj hmetric hconv hεN hclose hlip hWζ hcollarW hζW V hVB hVdir hu hucpt
    hT₀ hWu hWuT huW hVW huV hε η eη hη
  have hD2 : {x | ζ x ≤ 1} ⊆ Metric.ball (n : N) 2 := fun x hx => by
    have h := abs_lt.mp (hclose x)
    change ζ x ≤ 1 at hx
    rw [Metric.mem_ball, dist_comm]
    linarith [h.1]
  have hDU : {x | ζ x ≤ 1} ⊆ U := fun x hx =>
    hbuffer (_root_.Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 10)
      (Metric.ball_subset_closedBall (hD2 hx)))
  refine ⟨T₁, hT₁, ?_⟩
  filter_upwards [hM, hη] with i hi hηi ρ hρ ρ' hρ'
  obtain ⟨heη, hclη, hlipη, Wi, hWi, hCWi, hηWi, hgradη⟩ := hηi
  obtain ⟨Hs, -, hHs⟩ := hi ρ hρ
  obtain ⟨K, -, hKD⟩ := hK ρ' hρ'
  obtain ⟨J, hJs, hJt, -⟩ := DifferentialGeometry.Geometry.Metric.exists_open_distance_ball_diffeomorph hdim (gSeq i) (hSeqNorm i)
    (by linarith : (ε : ℝ) < 1 / 4) heη hclη hlipη hWi hCWi hηWi hgradη hρ
  let ι := openSubtypePartialDiffeomorph I U ⟨n⟩
  let Φ := ι.symm.trans (j i)
  have hDΦ : {x | ζ x ≤ 1} ⊆ Φ.source := by
    intro x hx
    rw [PartialDiffeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · rw [PartialDiffeomorph.symm_source, openSubtypePartialDiffeomorph_target]
      exact hDU hx
    · rw [mem_preimage, hj i]
      exact mem_univ _
  have hΦD : Φ '' {x | ζ x ≤ 1} = (j i : U → M i) '' (Subtype.val ⁻¹' {x | ζ x ≤ 1}) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hDU hx⟩, hx, ?_⟩
      change j i ⟨x, hDU hx⟩ = j i (ι.symm x)
      rw [openSubtypePartialDiffeomorph_symm_apply I U ⟨n⟩ (hDU hx)]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.1, hx, ?_⟩
      change j i (ι.symm x.1) = j i x
      rw [openSubtypePartialDiffeomorph_symm_apply I U ⟨n⟩ x.2]
  obtain ⟨Ψa, hΨas, hΨat, -⟩ := Topology.Manifold.exists_partialDiffeomorph_interior_of_core_isotopies Φ hDΦ
    (Hs 1) (by rw [hΦD]; exact hHs) J hJs hJt (K 1) hKD
  refine ⟨Ψa.symm, ?_, ?_⟩
  · rw [PartialDiffeomorph.symm_source, hΨat]
  · rw [PartialDiffeomorph.symm_target, hΨas]

end DifferentialGeometry.Geometry.Collapse
end
end
end MoveOpenBallSublevelType
