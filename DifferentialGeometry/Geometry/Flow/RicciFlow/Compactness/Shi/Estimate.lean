module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.SolutionHeatEquation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Components
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Analysis.Parabolic.Bernstein.Truncation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Regularity.NormJoint
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set DifferentialGeometry.Tensor0SBundle

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

theorem movingRmBoundSolution
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega)}
    (beta : Real) (hBeta : beta ∈ Set.Ioo alpha omega) (order : Nat)
    (hdim : Module.finrank Real E = 3)
    (hS : IsSolutionOn (I := I) S)
    (hbound : exists K0 : Real, forall t : Real, forall x : M,
      alpha <= t -> t < omega ->
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) <= K0) :
    ∃ KRm : Real, 0 <= KRm ∧
      ∀ psi : Real, psi ∈ Set.Ico beta omega ->
        ∀ k : Nat, k <= order -> ∀ t : Real, t ∈ Set.Icc beta psi -> ∀ x : M,
          nablaKRm04NormSqIntrinsic (I := I) S k t x <= KRm := by
  classical
  obtain ⟨K0, hK0⟩ := hbound
  obtain ⟨t0, hAlphaT0, hT0Beta⟩ := exists_between hBeta.1
  have hT0Omega : t0 < omega := hT0Beta.trans hBeta.2
  have hShift : alpha - t0 < omega - t0 := sub_lt_sub_right hAlphaOmega t0
  let DShift := RealTimeInterval.closedOpen (alpha - t0) (omega - t0) hShift
  let SShift : SolutionOn (I := I) (M := M) DShift :=
    (S.timeShift t0).timeRestrict DShift
  have hSShift : IsSolutionOn (I := I) SShift := by
    apply isSolutionOn_timeRestrict (I := I) (isSolutionOn_timeShift (I := I) hS t0)
    · intro s hs
      change s + t0 ∈ Set.Ico alpha omega
      change s ∈ Set.Ico (alpha - t0) (omega - t0) at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · intro s hs
      change s + t0 ∈ Set.Ioo alpha omega
      change s ∈ Set.Ioo (alpha - t0) (omega - t0) at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hZeroOmega : 0 < omega - t0 := sub_pos.mpr hT0Omega
  let D0 := RealTimeInterval.closedOpen 0 (omega - t0) hZeroOmega
  let S0 : SolutionOn (I := I) (M := M) D0 := SShift.timeRestrict D0
  have hS0 : IsSolutionOn (I := I) S0 := by
    simpa only [S0, D0, DShift] using
      (isSolutionOn_tailRestrict (I := I) hSShift (sub_neg.mpr hAlphaT0) hZeroOmega)
  have hHeat (k : Nat) :
      TowerHeatBoundOn (D := D0)
        (nablaKRm04NormSqIntrinsic (I := I) S0)
        (nablaKNormLap (I := I) S0) (towerSolutionConst k) k := by
    simpa only [S0, D0, DShift] using
      (towerHeatSolution (I := I) hSShift (sub_neg.mpr hAlphaT0) hZeroOmega hdim k)
  let delta : Real := beta - t0
  have hDelta : 0 < delta := by simpa only [delta] using sub_pos.mpr hT0Beta
  let K : Real := max 1 K0
  have hKOne : 1 <= K := by exact le_max_left 1 K0
  have hKPos : 0 < K := lt_of_lt_of_le zero_lt_one hKOne
  have hK0K : K0 <= K := by exact le_max_right 1 K0
  let aScale : Real := K * (omega - t0)
  have hScale : 0 <= aScale := by
    exact mul_nonneg hKPos.le hZeroOmega.le
  let levels : Finset Nat := Finset.range (order + 1)
  have hLevels : levels.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [levels, Finset.mem_range]
    omega
  let c : Real := max 0 (levels.sup' hLevels towerSolutionConst)
  have hc : 0 <= c := le_max_left _ _
  have hLevel (k : Nat) (hk : k <= order) : towerSolutionConst k <= c := by
    have hkMem : k ∈ levels := by
      simp only [levels, Finset.mem_range]
      omega
    exact (Finset.le_sup' towerSolutionConst hkMem).trans (le_max_right _ _)
  let B : Nat -> Real := fun k =>
    (BernsteinTower.towerConst c aScale k) ^ 2 * K ^ 2 / delta ^ k
  let KRm : Real := levels.sup' hLevels B
  have hKRm : 0 <= KRm := by
    have hB0 : 0 <= B 0 := by
      simp only [B, pow_zero, div_one]
      positivity
    have hZeroMem : 0 ∈ levels := by
      simp only [levels, Finset.mem_range]
      omega
    exact hB0.trans (Finset.le_sup' B hZeroMem)
  refine ⟨KRm, hKRm, ?_⟩
  intro psi hPsi k hk t ht x
  have hT : 0 < psi - t0 := by linarith [hT0Beta, hPsi.1]
  have hSlab : Set.Icc 0 (psi - t0) ⊆ D0.carrier := by
    intro s hs
    change s ∈ Set.Ico 0 (omega - t0)
    exact ⟨hs.1, by linarith [hs.2, hPsi.2]⟩
  have hRegular : forall s : Real, s ∈ Set.Icc 0 (psi - t0) -> 0 < s ->
      s ∈ D0.regular := by
    intro s hs hsPos
    change s ∈ Set.Ioo 0 (omega - t0)
    exact ⟨hsPos, by linarith [hs.2, hPsi.2]⟩
  have hw0 : forall s : Real, s ∈ Set.Icc 0 (psi - t0) -> forall y : M,
      nablaKRm04NormSqIntrinsic (I := I) S0 0 s y <= K ^ 2 := by
    intro s hs y
    have hRaw := hK0 (s + t0) y (by linarith [hAlphaT0, hs.1])
      (by linarith [hs.2, hPsi.2])
    have hRaw' : nablaKRm04NormSqIntrinsic (I := I) S0 0 s y <= K0 := by
      rw [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero]
      change normSq0S (I := I) (S.base.metric (s + t0)) y 4
        (S.base.rm04 (s + t0) y) ≤ K0
      exact hRaw
    nlinarith [hK0K, hKOne]
  have hTK : psi - t0 <= aScale / K := by
    calc
      psi - t0 <= omega - t0 := by linarith [hPsi.2]
      _ = aScale / K := by
        apply (eq_div_iff (ne_of_gt hKPos)).2
        dsimp only [aScale]
        ring
  have hLap : forall j : Nat, forall s : Real, s ∈ Set.Icc 0 (psi - t0) ->
      0 < s -> forall y : M,
        heatOperatorWithDrift (I := I) (flowG (I := I) S0) s
          (fun _z : M => (0 : TangentSpace I _z))
          (nablaKRm04NormSqIntrinsic (I := I) S0 j s) y =
            nablaKNormLap (I := I) S0 j s y := by
    intro j s _hs _hsPos y
    rw [heatOperatorWithDrift_zero_drift, heatOperator_eq_laplacianAt,
      laplacianAt_eq]
    rfl
  have hwCont : forall j : Nat, ContinuousOn
      (fun p : Real × M => nablaKRm04NormSqIntrinsic (I := I) S0 j p.1 p.2)
      (spacetimeSlab (M := M) (psi - t0)) := by
    intro j
    have hJoint := (towerNorm_joint (I := I) hSShift j).continuousOn
    have hSub : spacetimeSlab (M := M) (psi - t0) ⊆ DShift.regular ×ˢ Set.univ := by
      intro p hp
      change p.1 ∈ Set.Icc 0 (psi - t0) ∧ p.2 ∈ Set.univ at hp
      change p.1 ∈ Set.Ioo (alpha - t0) (omega - t0) ∧ p.2 ∈ Set.univ
      exact ⟨⟨by linarith [hAlphaT0, hp.1.1], by linarith [hp.1.2, hPsi.2]⟩, hp.2⟩
    have hfun :
        (fun p : Real × M => nablaKRm04NormSqIntrinsic (I := I) S0 j p.1 p.2) =
          (fun p : Real × M => nablaKRm04NormSqIntrinsic (I := I) SShift j p.1 p.2) := by
      funext p
      simp only [nablaKRm04NormSqIntrinsic]
      rw [nablaKRm_eq_iterCov (I := I) S0 p.1 j,
        nablaKRm_eq_iterCov (I := I) SShift p.1 j]
      rfl
    rw [hfun]
    exact hJoint.mono hSub
  have hwSpace : forall j : Nat, forall s : Real, s ∈ Set.Icc 0 (psi - t0) ->
      0 < s -> forall y : M,
        MDifferentiableAt I (modelWithCornersSelf Real Real)
          (nablaKRm04NormSqIntrinsic (I := I) S0 j s) y := by
    intro j s _hs _hsPos y
    exact (nablaKNorm_smooth (I := I) S0 s j).contMDiffAt.mdifferentiableAt (by simp)
  have htShiftMem : t - t0 ∈ Set.Icc 0 (psi - t0) :=
    ⟨by linarith [hT0Beta, ht.1], by linarith [ht.2]⟩
  have htShiftPos : 0 < t - t0 := by linarith [hT0Beta, ht.1]
  have hEstimate := DifferentialGeometry.Analysis.Parabolic.BernsteinTower.le_towerConst_sq_mul_sq_div_pow (I := I)
    (D := D0) (flowG (I := I) S0)
    (w := nablaKRm04NormSqIntrinsic (I := I) S0)
    (wLap := nablaKNormLap (I := I) S0) towerSolutionConst
    K aScale (psi - t0) hT hKPos hScale hSlab hRegular
    (fun j s y => nablaKRm04NormSqIntrinsic_nonneg (I := I) S0 j s y)
    hw0 hTK hHeat hLap hwCont hwSpace
    (fun j s _hs _hsPos y => gradientFun_mdiffAt (I := I) (S0.base.metric s)
      (nablaKNorm_smooth (I := I) S0 s j) y)
    k c hc
    (fun j hj => hLevel j (hj.trans hk)) htShiftMem htShiftPos x
  have hNum : 0 <= (BernsteinTower.towerConst c aScale k) ^ 2 * K ^ 2 := by positivity
  have hPow : delta ^ k <= (t - t0) ^ k := by
    gcongr
    linarith [ht.1]
  have hUniform : nablaKRm04NormSqIntrinsic (I := I) S0 k (t - t0) x <=
      (BernsteinTower.towerConst c aScale k) ^ 2 * K ^ 2 / delta ^ k :=
    hEstimate.trans (div_le_div_of_nonneg_left hNum (pow_pos hDelta k) hPow)
  have hField :
      nablaKRm04Field (I := I) S0 (t - t0) k =
        nablaKRm04Field (I := I) S t k := by
    have hTime : t - t0 + t0 = t := by ring
    rw [nablaKRm_eq_iterCov (I := I) S0 (t - t0) k,
      nablaKRm_eq_iterCov (I := I) S t k]
    simp [S0, SShift, SolutionOn.timeRestrict, SolutionOn.timeShift,
      SolutionFamily.timeShift, SolutionFamily.rm04, hTime]
  have hUniformS : nablaKRm04NormSqIntrinsic (I := I) S k t x <= B k := by
    unfold nablaKRm04NormSqIntrinsic at hUniform ⊢
    rw [hField] at hUniform
    simpa [B, S0, SShift, SolutionOn.timeRestrict, SolutionOn.timeShift,
      SolutionFamily.timeShift] using hUniform
  have hkMem : k ∈ levels := by
    simp only [levels, Finset.mem_range]
    omega
  exact hUniformS.trans (Finset.le_sup' B hkMem)

theorem movingShiBoundN
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega)}
    (beta : Real) (hBeta : beta ∈ Set.Ioo alpha omega) (order : Nat)
    (hdim : Module.finrank Real E = 3)
    (hS : IsSolutionOn (I := I) S)
    (hbound : exists K0 : Real, forall t : Real, forall x : M,
      alpha <= t -> t < omega ->
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) <= K0) :
    exists KShi : Real, 0 <= KShi ∧
      forall psi : Real, psi ∈ Set.Ico beta omega ->
        MovingShiBoundOn (I := I) Set.univ beta psi
          (fun _ t => S.base.metric t) order KShi := by
  classical
  obtain ⟨KRm, hKRm, hRm⟩ :=
    movingRmBoundSolution (I := I) beta hBeta order hdim hS hbound
  let levels : Finset Nat := Finset.range (order + 1)
  have hLevels : levels.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [levels, Finset.mem_range]
    omega
  let A : Nat -> Real := fun k =>
    (Module.finrank Real E : Real) ^ ((2 + k) + 2) * KRm
  let KShi : Real := Real.sqrt (levels.sup' hLevels A)
  have hKShi : 0 <= KShi := Real.sqrt_nonneg _
  refine ⟨KShi, hKShi, ?_⟩
  intro psi hPsi k hk _i t ht x _hx
  have hRmK := hRm psi hPsi k hk t ht x
  have hRic := ricTower_normSq_le (I := I) S t k x
  have hRicA :
      normSq0S (I := I) (S.base.metric t) x (2 + k)
          (ricCovTower (I := I) (S.base.metric t) (S.base.metric t) k x) <= A k := by
    calc
      _ <= (Module.finrank Real E : Real) ^ ((2 + k) + 2) *
          nablaKRm04NormSqIntrinsic (I := I) S k t x := hRic
      _ <= (Module.finrank Real E : Real) ^ ((2 + k) + 2) * KRm :=
        mul_le_mul_of_nonneg_left hRmK (by positivity)
      _ = A k := rfl
  have hkMem : k ∈ levels := by
    simp only [levels, Finset.mem_range]
    omega
  have hTerm : Real.sqrt (A k) <= KShi := by
    exact (Real.sqrt_le_sqrt (Finset.le_sup' A hkMem))
  exact (Real.sqrt_le_sqrt hRicA).trans hTerm

theorem movingShiBoundSolution
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega)}
    (hdim : Module.finrank Real E = 3)
    (hS : IsSolutionOn (I := I) S)
    (hbound : exists K0 : Real, forall t : Real, forall x : M,
      alpha <= t -> t < omega ->
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) <= K0) :
    ∃ KShi : Real, 0 <= KShi ∧ ∃ tShi : Real, tShi ∈ Set.Ico alpha omega ∧
      ∀ psi : Real, psi ∈ Set.Ico tShi omega ->
        MovingShiBoundOn (I := I) Set.univ tShi psi
          (fun _ t => S.base.metric t) 3 KShi := by
  obtain ⟨tShi, hAlphaShi, hShiOmega⟩ := exists_between hAlphaOmega
  obtain ⟨KShi, hKShi, hShi⟩ :=
    movingShiBoundN (I := I) tShi ⟨hAlphaShi, hShiOmega⟩ 3 hdim hS hbound
  exact ⟨KShi, hKShi, tShi, ⟨hAlphaShi.le, hShiOmega⟩, hShi⟩

theorem exists_uniform_nablaKRm04NormSqIntrinsic_bound_of_boundedRm04
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    (S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega))
    (hS : IsSolutionOn (I := I) S)
    (hdim : Module.finrank Real E = 3)
    (Rm04 : Real -> Tensor04Section (I := I) (M := M))
    (hRm : forall t : RealTimeInterval.FlowTime
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega),
      rm04RealizesConnection (I := I)
        (S.family.metric (t : Real)) (S.family.connection (t : Real)) (Rm04 (t : Real)))
    (hbound : exists K : Real, forall (t : Real) (x : M),
      alpha <= t -> t < omega ->
        normSq0S (I := I) (S.base.metric t) x 4 (Rm04 t x) <= K) :
    forall m : Nat, exists C : Real, forall (t : Real) (x : M),
      (alpha + omega) / 2 <= t -> t < omega ->
        nablaKRm04NormSqIntrinsic (I := I) S m t x <= C := by
  intro m
  have hBeta : (alpha + omega) / 2 ∈ Set.Ioo alpha omega := by
    constructor <;> linarith
  have hRmRaw : ∀ t ∈ Set.Ico alpha omega,
      rm04RealizesConnection (I := I) (S.base.metric t)
        (metricCov (I := I) (M := M) (S.base.metric t)) (Rm04 t) := by
    intro t ht
    have h := hRm ⟨t, ht⟩
    simpa [SolutionOn.family, SolutionFamily.connection, metricCov] using h
  have hboundCan := SolutionOn.canonical_curvature_norm_sq_bounded_of_realization
    (I := I) Rm04 hRmRaw hbound
  obtain ⟨C, _hC, hC⟩ := movingRmBoundSolution (I := I)
    ((alpha + omega) / 2) hBeta m hdim hS hboundCan
  refine ⟨C, ?_⟩
  intro t x htBeta htOmega
  exact hC t ⟨htBeta, htOmega⟩ m le_rfl t ⟨htBeta, le_rfl⟩ x

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set DifferentialGeometry.Tensor0SBundle

open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [T2Space M]
variable [I.Boundaryless] [CompactSpace M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [DecidableEq Idx] in
theorem towerLevelConst_mono {k m : ℕ} (hkm : k <= m) :
    2 * (Fintype.card Idx : Real) ^ (6 + k) <= 2 * (Fintype.card Idx : Real) ^ (6 + m) := by
  have hcard : (0 : Real) <= (Fintype.card Idx : Real) := by positivity
  have hpow : (Fintype.card Idx : Real) ^ (6 + k) <= (Fintype.card Idx : Real) ^ (6 + m) := by
    rcases Nat.eq_zero_or_pos (Fintype.card Idx) with hc0 | hcpos
    · rw [hc0]
      simp only [Nat.cast_zero]
      rw [zero_pow (by omega : 6 + k ≠ 0), zero_pow (by omega : 6 + m ≠ 0)]
    · have h1 : (1 : Real) <= (Fintype.card Idx : Real) := by
        have : (1 : ℕ) <= Fintype.card Idx := hcpos
        exact_mod_cast this
      exact pow_le_pow_right₀ h1 (by omega)
  linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : Real) <= 2)]

omit [DecidableEq Idx] in
omit [CompleteSpace E] [T2Space M] in
theorem bernsteinShi_solution_estimate
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    {level : (k : ℕ) → Real → M → (Fin (4 + k) → Idx) → Real}
    {star : (k : ℕ) → Real → M → ℕ → (Fin (4 + k) → Idx) → Real}
    {w wLap : ℕ → Real → M → Real}
    (tower : IteratedRmTowerOn (D := D) level star w wLap)
    (K α T : Real)
    (hT : 0 < T) (hK : 0 < K) (hα : 0 <= α)
    (hslab : Set.Icc 0 T ⊆ D.carrier)
    (hregular : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> t ∈ D.regular)
    (hw_nonneg : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M, 0 <= w k t x)
    (hw0_bound : ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M, w 0 t x <= K ^ 2)
    (hTK : T <= α / K)
    (hLap : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
        (fun _y : M => (0 : TangentSpace I _y)) (w k t) x = wLap k t x)
    (hw_cont : ∀ k : ℕ, ContinuousOn (fun p : Real × M => w k p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T))
    (hw_space : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real) (w k t) y)
    (hw_grad : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (w k t) y) x)
    (m : ℕ) {t : Real} (htmem : t ∈ Set.Icc 0 T) (htpos : 0 < t) (x : M) :
    w m t x <=
      (Analysis.Parabolic.BernsteinTower.towerConst (2 * (Fintype.card Idx : Real) ^ (6 + m)) α m) ^ 2 * K ^ 2 / t ^ m := by
  classical
  let c : Real := 2 * (Fintype.card Idx : Real) ^ (6 + m)
  have hc_nonneg : 0 ≤ c := by
    dsimp only [c]
    positivity
  have hlevelC : ∀ k : Nat, k ≤ m → 2 * (Fintype.card Idx : Real) ^ (6 + k) ≤ c := by
    intro k hk
    dsimp only [c]
    exact towerLevelConst_mono (Idx := Idx) hk
  have hw_nonneg_global : ∀ k : Nat, ∀ t : Real, ∀ x : M, 0 ≤ w k t x := by
    intro k t x
    by_cases ht : t ∈ Set.Icc 0 T
    · exact hw_nonneg k t ht x
    · rw [tower.wDef k t x]
      exact compNormSqMulti_nonneg _
  exact DifferentialGeometry.Analysis.Parabolic.BernsteinTower.le_towerConst_sq_mul_sq_div_pow
    (I := I) (M := M) (D := D) G
    (w := w) (wLap := wLap) (levelC := fun k => 2 * (Fintype.card Idx : Real) ^ (6 + k))
    K α T hT hK hα hslab hregular hw_nonneg_global hw0_bound hTK
    (fun k => iteratedRmTower_heatBound tower k) hLap hw_cont hw_space hw_grad
    m c hc_nonneg hlevelC htmem htpos x

end DifferentialGeometry.RicciFlow
