module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.CubicBarrier

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle
open scoped Manifold ContDiff BigOperators

section Barrier

def curvatureCubicReaction (c0 a : Real) : Real :=
  c0 * (a * Real.sqrt a)

def curvatureNormSqBarrier (c0 Q0 t : Real) : Real :=
  Q0 ^ 2 / ((1 - c0 * Q0 * t / 2) * (1 - c0 * Q0 * t / 2))

def curvatureDoublingSpan (c0 Q0 : Real) : Real :=
  1 / (c0 * Q0)

theorem curvatureCubicReaction_monotone
    {c0 : Real} (hc0 : 0 ≤ c0) {a b : Real} (hba : b ≤ a) :
    curvatureCubicReaction c0 b ≤ curvatureCubicReaction c0 a := by
  change cubicReaction c0 b ≤ cubicReaction c0 a
  exact cubicReaction_monotone hc0 hba

theorem lipschitzOnWith_curvatureCubicReaction
    {c0 R : Real} (hc0 : 0 ≤ c0) :
    LipschitzOnWith (Real.toNNReal (3 * c0 * Real.sqrt R))
      (fun a : Real => curvatureCubicReaction c0 a) (Set.Iic R) := by
  change LipschitzOnWith (Real.toNNReal (3 * c0 * Real.sqrt R))
    (fun a : Real => cubicReaction c0 a) (Set.Iic R)
  exact lipschitzOnWith_cubicReaction hc0

theorem curvatureNormSqBarrier_zero (c0 Q0 : Real) :
    curvatureNormSqBarrier c0 Q0 0 = Q0 ^ 2 := by
  change cubicBarrier c0 Q0 0 = Q0 ^ 2
  exact cubicBarrier_zero c0 Q0

theorem curvatureDoublingSpan_mul_le_one
    {c0 Q0 t : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (ht : t ≤ curvatureDoublingSpan c0 Q0) :
    c0 * Q0 * t ≤ 1 := by
  have ht' : t ≤ cubicDoublingTime c0 Q0 := ht
  exact cubicDoublingTime_mul_le_one hc0 hQ0 ht'

theorem curvatureNormSqBarrier_denominator_pos
    {c0 Q0 t : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (ht : t ≤ curvatureDoublingSpan c0 Q0) :
    (1 : Real) / 2 ≤ 1 - c0 * Q0 * t / 2 := by
  have ht' : t ≤ cubicDoublingTime c0 Q0 := ht
  exact cubicBarrier_denominator_pos hc0 hQ0 ht'

theorem curvatureNormSqBarrier_hasDerivWithinAt
    (s : Set Real) {c0 Q0 t : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (ht : t ≤ curvatureDoublingSpan c0 Q0) :
    HasDerivWithinAt (curvatureNormSqBarrier c0 Q0)
      (curvatureCubicReaction c0 (curvatureNormSqBarrier c0 Q0 t)) s t := by
  change HasDerivWithinAt (cubicBarrier c0 Q0)
    (cubicReaction c0 (cubicBarrier c0 Q0 t)) s t
  exact cubicBarrier_hasDerivWithinAt s hc0 hQ0 ht

theorem curvatureNormSqBarrier_continuousOn
    {c0 Q0 T : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (hT : T ≤ curvatureDoublingSpan c0 Q0) :
    ContinuousOn (curvatureNormSqBarrier c0 Q0) (Set.Icc 0 T) := by
  change ContinuousOn (cubicBarrier c0 Q0) (Set.Icc 0 T)
  exact cubicBarrier_continuousOn hc0 hQ0 hT

theorem curvatureNormSqBarrier_le_four_mul_sq
    {c0 Q0 t : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (ht : t ≤ curvatureDoublingSpan c0 Q0) :
    curvatureNormSqBarrier c0 Q0 t ≤ 4 * Q0 ^ 2 := by
  change cubicBarrier c0 Q0 t ≤ 4 * Q0 ^ 2
  exact cubicBarrier_le_four_mul_sq hc0 hQ0 ht

end Barrier

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem cubic_heat_subsolution_le_curvatureNormSqBarrier
    [CompactSpace M] [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {c0 Q0 T : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (hT0 : 0 ≤ T) (hTspan : T ≤ curvatureDoublingSpan c0 Q0)
    (u : Real -> M -> Real)
    (hsub : IsHeatPotSubsolutionOn (RealTimeInterval.closed 0 T hT0) G
      (fun t x => c0 * Real.sqrt (u t x)) u)
    (hinit : ∀ x : M, u 0 x ≤ Q0 ^ 2) :
    ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M,
      u t x ≤ curvatureNormSqBarrier c0 Q0 t := by
  have hTspan' : T ≤ cubicDoublingTime c0 Q0 := hTspan
  have hmain := heat_subsolution_le_of_cubic_reaction (I := I) G hc0 hQ0 hT0 hTspan' u hsub hinit
  intro t ht x
  exact hmain t ht x
omit [I.Boundaryless] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] [CompleteSpace E] in
theorem isHeatPotSubsolutionOn_timeShift_flowG
    {D Dsub Dsub' : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (V u : Real -> M -> Real) (tau : Real)
    (hsub : IsHeatPotSubsolutionOn Dsub (flowG (I := I) S) V u)
    (hcar : ∀ s : Real, s ∈ Dsub'.carrier -> s + tau ∈ Dsub.carrier)
    (hreg : ∀ s : Real, s ∈ Dsub'.regular -> s + tau ∈ Dsub.regular) :
    IsHeatPotSubsolutionOn Dsub' (flowG (I := I) (S.timeShift tau))
      (fun s x => V (s + tau) x) (fun s x => u (s + tau) x) where
  jointSmooth := by
    have hshift : ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I)
        (∞ : WithTop ℕ∞) (fun q : Real × M => (q.1 + tau, q.2)) :=
      ContMDiff.prodMk (contMDiff_fst.add contMDiff_const) contMDiff_snd
    have hmaps : Dsub'.regular ×ˢ (Set.univ : Set M) ⊆
        (fun q : Real × M => (q.1 + tau, q.2)) ⁻¹'
          (Dsub.regular ×ˢ (Set.univ : Set M)) := by
      intro q hq
      exact ⟨hreg q.1 hq.1, trivial⟩
    exact hsub.jointSmooth.comp hshift.contMDiffOn hmaps
  jointCont := by
    have hcont : Continuous (fun q : Real × M => (q.1 + tau, q.2)) := by
      fun_prop
    have hmaps : Dsub'.carrier ×ˢ (Set.univ : Set M) ⊆
        (fun q : Real × M => (q.1 + tau, q.2)) ⁻¹'
          (Dsub.carrier ×ˢ (Set.univ : Set M)) := by
      intro q hq
      exact ⟨hcar q.1 hq.1, trivial⟩
    exact hsub.jointCont.comp hcont.continuousOn hmaps
  sliceSmooth := fun s hs => hsub.sliceSmooth (s + tau) (hcar s hs)
  timeDiff := by
    intro t ht x
    have h2 := (hsub.timeDiff (t + tau) (hreg t ht) x).hasDerivAt
    exact (HasDerivAt.comp_add_const t tau h2).differentiableAt
  equation_le := by
    intro t ht x
    have h2 := (hsub.timeDiff (t + tau) (hreg t ht) x).hasDerivAt
    have h3 : HasDerivAt (fun r : Real => u (r + tau) x)
        (deriv (fun s : Real => u s x) (t + tau)) t :=
      HasDerivAt.comp_add_const t tau h2
    have hgoal : deriv (fun r : Real => u (r + tau) x) t ≤
        laplacianAt (I := I) (flowG (I := I) S) (t + tau) (u (t + tau)) x +
          V (t + tau) x * u (t + tau) x := by
      rw [h3.deriv]
      exact hsub.equation_le (t + tau) (hreg t ht) x
    exact hgoal

omit [SigmaCompactSpace M] in
theorem curvature_norm_sq_doubling
    [CompactSpace M] [VectorBundle Real E (TangentSpace I : M -> Type _)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 T c0 Q0 : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (hT0 : 0 ≤ T) (hTspan : T ≤ curvatureDoublingSpan c0 Q0)
    (hsub : IsHeatPotSubsolutionOn
      (RealTimeInterval.closed t0 (t0 + T) (le_add_of_nonneg_right hT0))
      (flowG (I := I) S)
      (fun t x => c0 * Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S 0 t x))
      (nablaKRm04NormSqIntrinsic (I := I) S 0))
    (hQ : ∀ x : M, nablaKRm04NormSqIntrinsic (I := I) S 0 t0 x ≤ Q0 ^ 2) :
    ∀ s : Real, s ∈ Set.Icc t0 (t0 + T) -> ∀ x : M,
      nablaKRm04NormSqIntrinsic (I := I) S 0 s x ≤ 4 * Q0 ^ 2 := by
  have hcar : ∀ s : Real, s ∈ (RealTimeInterval.closed 0 T hT0).carrier ->
      s + t0 ∈ (RealTimeInterval.closed t0 (t0 + T)
        (le_add_of_nonneg_right hT0)).carrier := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : Real) T := hs
    exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have hreg : ∀ s : Real, s ∈ (RealTimeInterval.closed 0 T hT0).regular ->
      s + t0 ∈ (RealTimeInterval.closed t0 (t0 + T)
        (le_add_of_nonneg_right hT0)).regular := by
    intro s hs
    have hs' : s ∈ Set.Ioo (0 : Real) T := hs
    exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have hshift := isHeatPotSubsolutionOn_timeShift_flowG
    (Dsub' := RealTimeInterval.closed 0 T hT0) S
    (fun t x => c0 * Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S 0 t x))
    (nablaKRm04NormSqIntrinsic (I := I) S 0) t0 hsub hcar hreg
  have hinit : ∀ x : M,
      nablaKRm04NormSqIntrinsic (I := I) S 0 (0 + t0) x ≤ Q0 ^ 2 := by
    intro x
    simpa using hQ x
  have hle := cubic_heat_subsolution_le_curvatureNormSqBarrier
    (I := I) (flowG (I := I) (S.timeShift t0)) hc0 hQ0 hT0 hTspan
    (fun s x => nablaKRm04NormSqIntrinsic (I := I) S 0 (s + t0) x) hshift hinit
  intro s hs x
  have hs' : s - t0 ∈ Set.Icc (0 : Real) T :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hbound := hle (s - t0) hs' x
  have hbar := curvatureNormSqBarrier_le_four_mul_sq (c0 := c0) (Q0 := Q0)
    (t := s - t0) hc0 hQ0 (le_trans hs'.2 hTspan)
  have heq : s - t0 + t0 = s := by ring
  rw [heq] at hbound
  linarith

def Rm04NormSqUnboundedOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ K : Real, ∃ t : Real, ∃ x : M,
    t ∈ D.carrier ∧ K < nablaKRm04NormSqIntrinsic (I := I) S 0 t x

omit [SigmaCompactSpace M] in
theorem curvatureDoublingSpan_le_of_rm04NormSqUnbounded
    [CompactSpace M] [VectorBundle Real E (TangentSpace I : M -> Type _)]
    {alpha omega : Real} {halphaomega : alpha < omega}
    (S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega halphaomega))
    {t0 c0 Q0 : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (hsub : IsHeatPotSubsolutionOn
      (RealTimeInterval.closedOpen alpha omega halphaomega) (flowG (I := I) S)
      (fun t x => c0 * Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S 0 t x))
      (nablaKRm04NormSqIntrinsic (I := I) S 0))
    (hunb : Rm04NormSqUnboundedOn (I := I) S)
    (ht0 : t0 ∈ Set.Ico alpha omega)
    (hQ : ∀ x : M, nablaKRm04NormSqIntrinsic (I := I) S 0 t0 x ≤ Q0 ^ 2) :
    curvatureDoublingSpan c0 Q0 ≤ omega - t0 := by
  classical
  by_contra hnot
  have hlt : omega - t0 < curvatureDoublingSpan c0 Q0 := lt_of_not_ge hnot
  have hearly_cont : ContinuousOn
      (fun p : Real × M => nablaKRm04NormSqIntrinsic (I := I) S 0 p.1 p.2)
      (Set.Icc alpha t0 ×ˢ (Set.univ : Set M)) := by
    refine hsub.jointCont.mono ?_
    intro q hq
    exact ⟨⟨hq.1.1, lt_of_le_of_lt hq.1.2 ht0.2⟩, trivial⟩
  have hcompact : IsCompact (Set.Icc alpha t0 ×ˢ (Set.univ : Set M)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B, hB⟩ := (hcompact.image_of_continuousOn hearly_cont).bddAbove
  have hearly : ∀ t : Real, ∀ x : M, alpha ≤ t -> t ≤ t0 ->
      nablaKRm04NormSqIntrinsic (I := I) S 0 t x ≤ B := by
    intro t x h1 h2
    exact hB ⟨(t, x), ⟨⟨h1, h2⟩, trivial⟩, rfl⟩
  have hlate : ∀ t : Real, ∀ x : M, t0 ≤ t -> t < omega ->
      nablaKRm04NormSqIntrinsic (I := I) S 0 t x ≤ 4 * Q0 ^ 2 := by
    intro t x h1 h2
    have hT0 : (0 : Real) ≤ t - t0 := by linarith
    have hTspan : t - t0 ≤ curvatureDoublingSpan c0 Q0 := by linarith
    have hcar : (RealTimeInterval.closed t0 (t0 + (t - t0))
        (le_add_of_nonneg_right hT0)).carrier ⊆
        (RealTimeInterval.closedOpen alpha omega halphaomega).carrier := by
      intro s hs
      have hs' : s ∈ Set.Icc t0 (t0 + (t - t0)) := hs
      exact ⟨by linarith [hs'.1, ht0.1], by linarith [hs'.2]⟩
    have hreg : (RealTimeInterval.closed t0 (t0 + (t - t0))
        (le_add_of_nonneg_right hT0)).regular ⊆
        (RealTimeInterval.closedOpen alpha omega halphaomega).regular := by
      intro s hs
      have hs' : s ∈ Set.Ioo t0 (t0 + (t - t0)) := hs
      exact ⟨by linarith [hs'.1, ht0.1], by linarith [hs'.2]⟩
    have hsub' := hsub.mono hcar hreg
    exact curvature_norm_sq_doubling (I := I) S hc0 hQ0 hT0 hTspan hsub' hQ t
      ⟨h1, by linarith⟩ x
  obtain ⟨t, x, ht, hgt⟩ := hunb (max B (4 * Q0 ^ 2))
  have ht' : t ∈ Set.Ico alpha omega := ht
  rcases le_total t t0 with hcase | hcase
  · have := hearly t x ht'.1 hcase
    have hmax : B ≤ max B (4 * Q0 ^ 2) := le_max_left _ _
    linarith
  · have := hlate t x hcase ht'.2
    have hmax : 4 * Q0 ^ 2 ≤ max B (4 * Q0 ^ 2) := le_max_right _ _
    linarith

end Geometry

section OrderZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem rm04NormSqInFrame_cubic_heat_inequality
    {D : RealTimeInterval}
    (Rm04 : Real -> Tensor04Section (I := I) (M := M))
    (gInv : Real -> InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (rmNormLap nablaRmNormSq : Real -> M -> Real)
    (hheat : Rm04NormHeatEquationOn (D := D)
      (rm04NormSqInFrame (I := I) Rm04 gInv frame) rmNormLap nablaRmNormSq
      (rmReactionInFrame (I := I) Rm04 gInv frame))
    (horth : ∀ (t : Real) (x : M), InverseMetricOrthonormalAt (M := M) gInv t x)
    (hnabla : ∀ (t : Real) (x : M), 0 ≤ nablaRmNormSq t x)
    (t : RealTimeInterval.RegularTime D) (x : M) :
    ∃ d : Real,
      HasDerivWithinAt
        (fun s : Real => rm04NormSqInFrame (I := I) Rm04 gInv frame s x) d
        D.carrier (t : Real) ∧
      d ≤ rmNormLap (t : Real) x +
        16 * (Fintype.card Idx : Real) ^ 6 *
          rm04NormSqInFrame (I := I) Rm04 gInv frame (t : Real) x ^ (3 / 2 : Real) := by
  refine ⟨_, hheat t x, ?_⟩
  have habs := abs_rmReactionInFrame_le (I := I) Rm04 gInv frame (t : Real) x
    (horth (t : Real) x)
  have hre := le_of_abs_le habs
  have hn := hnabla (t : Real) x
  linarith

omit [SigmaCompactSpace M] [T2Space M] in
theorem rm04NormSqInFrame_cubic_heat_inequality_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> Tensor04Section (I := I) (M := M))
    (gInv : Real -> InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (rm04Dt : Real -> M -> Idx -> Idx -> Idx -> Idx -> Real)
    (rmNormLap roughLapInner nablaRmNormSq : Real -> M -> Real)
    (h_raw : Rm04NormRawDerivativeEquationOn (I := I) S Rm04 gInv frame rm04Dt)
    (h_simplify : Rm04NormDerivativeSimplifiesInFrame (I := I) S Rm04 gInv frame
      rm04Dt roughLapInner (rmReactionInFrame (I := I) Rm04 gInv frame))
    (h_lap : Rm04NormLaplacianComponentsOn rmNormLap roughLapInner nablaRmNormSq)
    (horth : ∀ (t : Real) (x : M), InverseMetricOrthonormalAt (M := M) gInv t x)
    (hnabla : ∀ (t : Real) (x : M), 0 ≤ nablaRmNormSq t x)
    (t : RealTimeInterval.RegularTime D) (x : M) :
    ∃ d : Real,
      HasDerivWithinAt
        (fun s : Real => rm04NormSqInFrame (I := I) Rm04 gInv frame s x) d
        D.carrier (t : Real) ∧
      d ≤ rmNormLap (t : Real) x +
        16 * (Fintype.card Idx : Real) ^ 6 *
          rm04NormSqInFrame (I := I) Rm04 gInv frame (t : Real) x ^ (3 / 2 : Real) :=
  rm04NormSqInFrame_cubic_heat_inequality (I := I) Rm04 gInv frame rmNormLap
    nablaRmNormSq
    (rm04NormHeatEquationOn_of_solution (I := I) S Rm04 gInv frame rm04Dt
      rmNormLap roughLapInner nablaRmNormSq h_raw h_simplify h_lap)
    horth hnabla t x

end OrderZero

end DifferentialGeometry.RicciFlow
