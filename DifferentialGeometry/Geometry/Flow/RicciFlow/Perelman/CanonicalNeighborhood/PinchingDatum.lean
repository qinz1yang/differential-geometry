module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorBounds
public import DifferentialGeometry.Geometry.Curvature.HamiltonIveyRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.MaximumPrinciple
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Analysis.Pinching.Envelope

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open Bundle _root_.DifferentialGeometry.Tensor0SBundle
open Filter Set
open DifferentialGeometry.Analysis
open scoped _root_.Manifold ContDiff _root_.Topology

namespace Perelman

theorem admissiblePinchingFunction_const {c : Real} (hc : 0 < c) :
    AdmissiblePinchingFunction (fun _ => c) where
  contDiff := contDiff_const
  pos := fun _ => hc
  mono := monotone_const
  quotientAntitoneOn := by
    intro a ha b hb hab
    have ha' : (0 : Real) < a := ha
    have hb' : (0 : Real) < b := hb
    dsimp only
    rw [div_le_div_iff₀ hb' ha']
    nlinarith
  quotientTendsto := tendsto_const_nhds.div_atTop tendsto_id

theorem AdmissiblePinchingFunction.add_const {Phi : Real → Real} {c : Real}
    (hPhi : AdmissiblePinchingFunction Phi) (hc : 0 ≤ c) :
    AdmissiblePinchingFunction (fun s => Phi s + c) where
  contDiff := ContDiff.add hPhi.contDiff contDiff_const
  pos := fun s => by linarith [hPhi.pos s]
  mono := fun a b hab => by
    have := hPhi.mono hab
    dsimp only
    linarith
  quotientAntitoneOn := by
    intro a ha b hb hab
    have ha' : (0 : Real) < a := ha
    have hb' : (0 : Real) < b := hb
    have h1 := hPhi.quotientAntitoneOn ha hb hab
    dsimp only at h1 ⊢
    have h2 : c / b ≤ c / a := by
      rw [div_le_div_iff₀ hb' ha']
      nlinarith
    rw [add_div, add_div]
    linarith
  quotientTendsto := by
    have heq : (fun s : Real => (Phi s + c) / s) = fun s : Real => Phi s / s + c / s := by
      funext s
      rw [add_div]
    rw [heq]
    simpa using hPhi.quotientTendsto.add (tendsto_const_nhds.div_atTop tendsto_id)

theorem eventually_neg_le_div_of_admissiblePinchingFunction {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {lam scal Q : Nat → Real} {C : Real}
    (hQpos : ∀ᶠ i in atTop, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinch : ∀ᶠ i in atTop, -Phi (scal i) ≤ lam i)
    (hbound : ∀ᶠ i in atTop, scal i ≤ C * Q i) {eps : Real} (heps : 0 < eps) :
    ∀ᶠ i in atTop, -eps ≤ lam i / Q i := by
  have hC : (0 : Real) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hPhi.quotientTendsto (eps / (2 * max C 1))
    (by positivity)
  have hbig : ∀ᶠ i in atTop, max N 1 * (Phi (max N 1) / eps) ≤ Q i :=
    Filter.tendsto_atTop.mp hQ (max N 1 * (Phi (max N 1) / eps))
  have hbig' : ∀ᶠ i in atTop, Phi (max N 1) / eps ≤ Q i := by
    filter_upwards [hbig] with i hi
    have h1 : (1 : Real) ≤ max N 1 := le_max_right N 1
    have h2 : 0 ≤ Phi (max N 1) / eps := le_of_lt (div_pos (hPhi.pos _) heps)
    nlinarith
  filter_upwards [hQpos, hpinch, hbound, hbig'] with i hQi hpi hbi hbgi
  have hkey : Phi (scal i) ≤ eps * Q i := by
    rcases le_total (scal i) (max N 1) with hcase | hcase
    · have h1 : Phi (scal i) ≤ Phi (max N 1) := hPhi.mono hcase
      have h2 : Phi (max N 1) ≤ eps * Q i := by
        rw [div_le_iff₀ heps] at hbgi
        linarith
      linarith
    · have hNpos : (0 : Real) < max N 1 := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
      have hspos : (0 : Real) < scal i := lt_of_lt_of_le hNpos hcase
      have hdist := hN (scal i) (le_trans (le_max_left N 1) hcase)
      rw [Real.dist_eq, sub_zero] at hdist
      have hquot : Phi (scal i) / scal i < eps / (2 * max C 1) := lt_of_abs_lt hdist
      rw [div_lt_iff₀ hspos] at hquot
      have hsC : scal i ≤ max C 1 * Q i := by
        have h1 : C * Q i ≤ max C 1 * Q i :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (le_of_lt hQi)
        linarith
      have hmul : eps / (2 * max C 1) * scal i ≤ eps / (2 * max C 1) * (max C 1 * Q i) :=
        mul_le_mul_of_nonneg_left hsC (le_of_lt (by positivity))
      have hsimp : eps / (2 * max C 1) * (max C 1 * Q i) = eps * Q i / 2 := by
        field_simp
      have hQinn : 0 ≤ eps * Q i := le_of_lt (mul_pos heps hQi)
      rw [hsimp] at hmul
      linarith
  have hlow : -(eps * Q i) ≤ lam i := by linarith
  rw [le_div_iff₀ hQi]
  linarith

theorem nonneg_of_tendsto_div_of_admissiblePinchingFunction {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {lam scal Q : Nat → Real} {C L : Real}
    (hQpos : ∀ᶠ i in atTop, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinch : ∀ᶠ i in atTop, -Phi (scal i) ≤ lam i)
    (hbound : ∀ᶠ i in atTop, scal i ≤ C * Q i)
    (hlam : Tendsto (fun i => lam i / Q i) atTop (nhds L)) :
    0 ≤ L := by
  by_contra hcon
  have hneg : L < 0 := not_le.mp hcon
  have heps : (0 : Real) < -L / 2 := by linarith
  have hev := eventually_neg_le_div_of_admissiblePinchingFunction hPhi hQpos hQ hpinch hbound heps
  have hle : -(-L / 2) ≤ L := ge_of_tendsto hlam hev
  linarith

def RescaledCurvatureTendsto (lam scal Q : Nat → Real) (lamLimit scalLimit : Real) : Prop :=
  Tendsto (fun i => lam i / Q i) atTop (nhds lamLimit) ∧
    Tendsto (fun i => scal i / Q i) atTop (nhds scalLimit)

theorem nonneg_of_rescaledCurvatureTendsto {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {lam scal Q : Nat → Real} {lamLimit scalLimit : Real}
    (hQpos : ∀ᶠ i in atTop, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinch : ∀ᶠ i in atTop, -Phi (scal i) ≤ lam i)
    (hconv : RescaledCurvatureTendsto lam scal Q lamLimit scalLimit) :
    0 ≤ lamLimit := by
  have hscal : ∀ᶠ i in atTop, scal i / Q i ≤ scalLimit + 1 := by
    have hlt : ∀ᶠ i in atTop, scal i / Q i < scalLimit + 1 :=
      hconv.2.eventually_lt_const (by linarith)
    filter_upwards [hlt] with i hi
    exact le_of_lt hi
  have hbound : ∀ᶠ i in atTop, scal i ≤ (scalLimit + 1) * Q i := by
    filter_upwards [hQpos, hscal] with i hQi hi
    rw [div_le_iff₀ hQi] at hi
    linarith
  exact nonneg_of_tendsto_div_of_admissiblePinchingFunction hPhi hQpos hQ hpinch hbound hconv.1

end Perelman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

namespace Perelman

omit [FiniteDimensional Real E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem algebraicCurvatureOperatorQuadraticEval_of_coe_smul
    {x : M} {n : Nat} (Q : Real)
    (A B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (hB : (B : Tensor04At (I := I) (M := M) x) = Q • (A : Tensor04At (I := I) (M := M) x))
    (c : Fin n → Real) (v w : Fin n → TangentSpace I x) :
    algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) B c v w =
      Q * algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) A c v w := by
  unfold algebraicCurvatureOperatorQuadraticEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hval : tensor04StandardAt (I := I) (M := M) (B : Tensor04At (I := I) (M := M) x)
      (v i) (w i) (w j) (v j) =
      Q * tensor04StandardAt (I := I) (M := M) (A : Tensor04At (I := I) (M := M) x)
        (v i) (w i) (w j) (v j) := by
    unfold tensor04StandardAt
    rw [hB]
    simp
  rw [hval]
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem algebraicCurvatureIdentityQuadraticEval_scaleMetric
    {x : M} {n : Nat} {Q : Real} (hQ : 0 < Q) (g : SmoothRiemannianMetric I M)
    (c : Fin n → Real) (v w : Fin n → TangentSpace I x) :
    algebraicCurvatureIdentityQuadraticEval (I := I) (M := M)
        (scaleMetric (I := I) Q hQ g) c v w =
      Q ^ 2 * algebraicCurvatureIdentityQuadraticEval (I := I) (M := M) g c v w := by
  unfold algebraicCurvatureIdentityQuadraticEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [scaleMetric_inner]
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem curvatureOperatorLowerBoundAt_scaleMetric_smul_iff
    {Q : Real} (hQ : 0 < Q) (g g' : SmoothRiemannianMetric I M) (x : M)
    (A B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) (K : Real)
    (hg : g' = scaleMetric (I := I) Q hQ g)
    (hB : (B : Tensor04At (I := I) (M := M) x) = Q • (A : Tensor04At (I := I) (M := M) x)) :
    curvatureOperatorLowerBoundAt (I := I) g' x B (Q⁻¹ * K) ↔
      curvatureOperatorLowerBoundAt (I := I) g x A K := by
  subst hg
  have hkey : ∀ (n : Nat) (c : Fin n → Real) (v w : Fin n → TangentSpace I x),
      algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) B c v w +
          Q⁻¹ * K * algebraicCurvatureIdentityQuadraticEval (I := I) (M := M)
            (scaleMetric (I := I) Q hQ g) c v w =
        Q * (algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) A c v w +
          K * algebraicCurvatureIdentityQuadraticEval (I := I) (M := M) g c v w) := by
    intro n c v w
    rw [algebraicCurvatureOperatorQuadraticEval_of_coe_smul Q A B hB,
      algebraicCurvatureIdentityQuadraticEval_scaleMetric hQ g]
    field_simp
  constructor
  · intro h n c v w
    have hn := h n c v w
    rw [hkey n c v w] at hn
    nlinarith [hn, hQ]
  · intro h n c v w
    have hn := h n c v w
    rw [hkey n c v w]
    exact mul_nonneg (le_of_lt hQ) hn

def PhiAlmostNonnegative {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (W : Set Real) (Phi : Real → Real) : Prop :=
  ∀ t ∈ W, ∀ x : M,
    curvatureOperatorLowerBoundAt (I := I) (S.base.metric t) x
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩ (Phi (S.scalar t x))

omit [SigmaCompactSpace M] in
theorem phiAlmostNonnegative_iff_neg_le_leastCurvatureOperatorEigenvalueAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (W : Set Real)
    (Phi : Real → Real) (hdim : Module.finrank Real E = 3) :
    PhiAlmostNonnegative (I := I) (M := M) S W Phi ↔
      ∀ t ∈ W, ∀ x : M,
        -Phi (S.scalar t x) ≤ leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ := by
  have hdimT : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3 := by
    intro x
    calc Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
      _ = 3 := hdim
  constructor
  · intro h t ht x
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) (S.base.metric t) x (hdimT x)
    have hiff := curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := I)
      (S.base.metric t) basis horth
      (A := ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩) (K := Phi (S.scalar t x))
    have hle := hiff.mp (h t ht x)
    rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) (S.base.metric t) x
      basis horth]
    linarith
  · intro h t ht x
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) (S.base.metric t) x (hdimT x)
    have hle := h t ht x
    rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) (S.base.metric t) x
      basis horth] at hle
    refine (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := I)
      (S.base.metric t) basis horth
      (A := ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩) (K := Phi (S.scalar t x))).mpr ?_
    linarith

omit [SigmaCompactSpace M] in
theorem neg_le_orderedSectionalCurvaturesAt_of_phiAlmostNonnegative
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D} {W : Set Real}
    {Phi : Real → Real} (h : PhiAlmostNonnegative (I := I) (M := M) S W Phi)
    {t : Real} (ht : t ∈ W) {x : M} (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis) (i : Fin 3) :
    -Phi (S.scalar t x) ≤ orderedSectionalCurvaturesAt (I := I) x basis
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩ i := by
  have hmin := (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := I)
    (S.base.metric t) basis horth
    (A := ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩) (K := Phi (S.scalar t x))).mp (h t ht x)
  have hi : i ≤ (2 : Fin 3) := by
    fin_cases i <;> decide
  have hle := orderedSectionalCurvaturesAt_antitone (I := I) x basis
    ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩ hi
  linarith

noncomputable def hamiltonIveyPinchingBound (K s : Real) : Real :=
  sInf {y : Real | ∃ d : Real, 0 < d ∧ y = d * max s 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹)}

private theorem bddBelow_hamiltonIveyPinchingSet {K : Real} (hK : 0 ≤ K) (s : Real) :
    BddBelow {y : Real |
      ∃ d : Real, 0 < d ∧ y = d * max s 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹)} := by
  refine ⟨0, ?_⟩
  rintro y ⟨d, hd, rfl⟩
  have h1 : 0 ≤ d * max s 0 := mul_nonneg (le_of_lt hd) (le_max_right s 0)
  have h2 : 0 ≤ 2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
    mul_nonneg (mul_nonneg (by linarith) hK) (le_of_lt (Real.exp_pos _))
  linarith

private theorem nonempty_hamiltonIveyPinchingSet (K s : Real) :
    {y : Real |
      ∃ d : Real, 0 < d ∧ y = d * max s 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹)}.Nonempty :=
  ⟨1 * max s 0 + 2 * 1 * K * Real.exp (2 + (2 * 1)⁻¹), 1, one_pos, rfl⟩

theorem hamiltonIveyPinchingBound_nonneg {K : Real} (hK : 0 ≤ K) (s : Real) :
    0 ≤ hamiltonIveyPinchingBound K s := by
  refine le_csInf (nonempty_hamiltonIveyPinchingSet K s) ?_
  rintro y ⟨d, hd, rfl⟩
  have h1 : 0 ≤ d * max s 0 := mul_nonneg (le_of_lt hd) (le_max_right s 0)
  have h2 : 0 ≤ 2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
    mul_nonneg (mul_nonneg (by linarith) hK) (le_of_lt (Real.exp_pos _))
  linarith

theorem hamiltonIveyPinchingBound_monotone {K : Real} (hK : 0 ≤ K) :
    Monotone (hamiltonIveyPinchingBound K) := by
  intro s1 s2 h12
  refine le_csInf (nonempty_hamiltonIveyPinchingSet K s2) ?_
  rintro y ⟨d, hd, rfl⟩
  have hle : hamiltonIveyPinchingBound K s1 ≤
      d * max s1 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
    csInf_le (bddBelow_hamiltonIveyPinchingSet hK s1) ⟨d, hd, rfl⟩
  have hmax : max s1 0 ≤ max s2 0 := max_le_max h12 (le_refl 0)
  nlinarith [hle, hmax, hd]

theorem hamiltonIveyPinchingBound_le_affine {K : Real} (hK : 0 ≤ K) {d : Real} (hd : 0 < d)
    {s : Real} (hs : 0 ≤ s) :
    hamiltonIveyPinchingBound K s ≤ d * s + 2 * d * K * Real.exp (2 + (2 * d)⁻¹) := by
  have h : hamiltonIveyPinchingBound K s ≤
      d * max s 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
    csInf_le (bddBelow_hamiltonIveyPinchingSet hK s) ⟨d, hd, rfl⟩
  rwa [max_eq_left hs] at h

theorem hamiltonIveyPinchingBound_le_of_nonpos {K : Real} (hK : 0 ≤ K) {s : Real} (hs : s ≤ 0) :
    hamiltonIveyPinchingBound K s ≤ K * Real.exp 3 := by
  have h : hamiltonIveyPinchingBound K s ≤
      1 / 2 * max s 0 + 2 * (1 / 2) * K * Real.exp (2 + (2 * (1 / 2 : Real))⁻¹) :=
    csInf_le (bddBelow_hamiltonIveyPinchingSet hK s) ⟨1 / 2, by norm_num, rfl⟩
  have heq : 2 * (1 / 2 : Real) * K * Real.exp (2 + (2 * (1 / 2 : Real))⁻¹) = K * Real.exp 3 := by
    norm_num
  rw [max_eq_right hs, heq] at h
  linarith

theorem hamiltonIveyPinchingBound_quotient_tendsto {K : Real} (hK : 0 ≤ K) :
    Tendsto (fun s : Real => hamiltonIveyPinchingBound K s / s) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  have hd : (0 : Real) < eps / 4 := by linarith
  obtain ⟨C, hC, hCle⟩ : ∃ C : Real, 0 ≤ C ∧ ∀ s : Real, 0 ≤ s →
      hamiltonIveyPinchingBound K s ≤ eps / 4 * s + C :=
    ⟨2 * (eps / 4) * K * Real.exp (2 + (2 * (eps / 4))⁻¹),
      mul_nonneg (mul_nonneg (by linarith) hK) (le_of_lt (Real.exp_pos _)),
      fun s hs => hamiltonIveyPinchingBound_le_affine hK hd hs⟩
  refine ⟨max 1 (4 * C / eps), ?_⟩
  intro s hs
  have hs1 : (1 : Real) ≤ s := le_trans (le_max_left _ _) hs
  have hspos : (0 : Real) < s := lt_of_lt_of_le zero_lt_one hs1
  have hsC : 4 * C / eps ≤ s := le_trans (le_max_right _ _) hs
  rw [div_le_iff₀ heps] at hsC
  have hCs : C / s ≤ eps / 4 := by
    rw [div_le_div_iff₀ hspos (by norm_num : (0 : Real) < 4)]
    linarith
  have hnn := hamiltonIveyPinchingBound_nonneg hK s
  have hdiv : hamiltonIveyPinchingBound K s / s ≤ eps / 4 + C / s := by
    rw [div_le_iff₀ hspos]
    have hexp : (eps / 4 + C / s) * s = eps / 4 * s + C := by
      field_simp
    rw [hexp]
    exact hCle s (le_of_lt hspos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnn (le_of_lt hspos))]
  linarith

private theorem half_neg_le_hamiltonIveyPinchingBound_of_fixedHamiltonIveyRegion
    {a₀ a R ν : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (h : (R, ν) ∈ fixedHamiltonIveyRegion a) :
    -ν / 2 ≤ hamiltonIveyPinchingBound ((2 * a₀)⁻¹) R := by
  by_cases hν : 0 ≤ ν
  · exact (by linarith : -ν / 2 ≤ 0).trans
      (hamiltonIveyPinchingBound_nonneg (by positivity) R)
  have hX : 0 < -ν := by linarith
  have hbar : fixedHamiltonIveyBarrier a (-ν) ≤ R := h.resolve_left hν
  have hbar₀ : fixedHamiltonIveyBarrier a₀ (-ν) ≤ R := by
    apply le_trans ?_ hbar
    unfold fixedHamiltonIveyBarrier
    apply mul_le_mul_of_nonneg_left _ hX.le
    exact sub_le_sub_right (Real.log_le_log (mul_pos ha₀ hX)
      (mul_le_mul_of_nonneg_right ha hX.le)) 3
  unfold hamiltonIveyPinchingBound
  refine le_csInf ⟨1 * max R 0 + 2 * 1 * (2 * a₀)⁻¹ * Real.exp (2 + (2 * 1 : ℝ)⁻¹),
    1, one_pos, rfl⟩ ?_
  rintro y ⟨d, hd, rfl⟩
  have hK : 0 < (2 * a₀)⁻¹ := by positivity
  have hbarhalf : hamiltonIveyBarrier ((2 * a₀)⁻¹) 0 (-ν / 2) ≤ R / 2 := by
    have heq := two_mul_hamiltonIveyBarrier_eq_fixedHamiltonIveyBarrier
      (K := (2 * a₀)⁻¹) (t := 0) hK le_rfl hX
    have hparam : (2 * (2 * a₀)⁻¹)⁻¹ + 0 = a₀ := by field_simp; ring
    rw [hparam] at heq
    linarith
  have hlin := pinchHeight_le_linear_sectionalSum_of_barrier hK hd le_rfl
    (by positivity : 0 ≤ -ν / 2) hbarhalf
  have hmax : d * R ≤ d * max R 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le
  simp only [mul_zero, add_zero, div_one] at hlin
  nlinarith

theorem exists_admissiblePinchingFunction_neg_le_of_fixedHamiltonIveyRegion
    {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi ∧
      ∀ a : ℝ, a₀ ≤ a → ∀ R ν : ℝ,
        (R, ν) ∈ fixedHamiltonIveyRegion a → -ν ≤ Phi R := by
  let K := (2 * a₀)⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨Phi₀, hPhi₀, hge⟩ := DifferentialGeometry.Analysis.exists_admissiblePinchingFunction_ge
    (psi := fun R => 2 * hamiltonIveyPinchingBound K R)
    (fun x _ y _ hxy => mul_le_mul_of_nonneg_left
      (hamiltonIveyPinchingBound_monotone hK.le hxy) (by norm_num))
    (fun R _ => mul_nonneg (by norm_num) (hamiltonIveyPinchingBound_nonneg hK.le R))
    (by
      have hlim := (hamiltonIveyPinchingBound_quotient_tendsto hK.le).const_mul 2
      simpa only [mul_zero, mul_div_assoc] using hlim)
  let C := 2 * K * Real.exp 3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨fun R => Phi₀ R + C, DifferentialGeometry.RicciFlow.Perelman.AdmissiblePinchingFunction.add_const hPhi₀ hC, ?_⟩
  intro a ha R ν h
  have hb := half_neg_le_hamiltonIveyPinchingBound_of_fixedHamiltonIveyRegion ha₀ ha h
  change -ν / 2 ≤ hamiltonIveyPinchingBound K R at hb
  by_cases hR : 0 ≤ R
  · have hm := hge R hR
    dsimp only
    linarith
  · have hm := hamiltonIveyPinchingBound_le_of_nonpos hK.le (le_of_not_ge hR)
    have hp := hPhi₀.pos R
    dsimp [C]
    nlinarith

omit [SigmaCompactSpace M] in
private theorem neg_leastCurvatureOperatorEigenvalueAt_le_hamiltonIveyPinchingBound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 T K : Real} (hK : 0 < K)
    (hprop : curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T)
    {t : Real} (ht : t ∈ Set.Icc t0 (t0 + T)) (x : M) :
    -leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
        ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t) x⟩ ≤
      hamiltonIveyPinchingBound K (S.scalar t x) := by
  refine le_csInf (nonempty_hamiltonIveyPinchingSet K (S.scalar t x)) ?_
  rintro y ⟨d, hd, rfl⟩
  have hmain := hamilton_ivey_asymptotic_pinching_of_curvatureOperatorRegionPropagationOn
    (I := I) (M := M) S hK hd hprop t ht x
  have hpinch : -leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩ ≤
      pinchHeight3 (leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
        ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t) x⟩) := le_max_left _ _
  have hden : (1 : Real) ≤ 1 + 2 * K * (t - t0) := by
    have h := ht.1
    nlinarith
  have hnum : 0 ≤ 2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
    mul_nonneg (mul_nonneg (by linarith) (le_of_lt hK)) (le_of_lt (Real.exp_pos _))
  have hfrac : 2 * d * K * Real.exp (2 + (2 * d)⁻¹) / (1 + 2 * K * (t - t0)) ≤
      2 * d * K * Real.exp (2 + (2 * d)⁻¹) := div_le_self hnum hden
  have hmax : d * S.scalar t x ≤ d * max (S.scalar t x) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hd)
  linarith

omit [SigmaCompactSpace M] in
theorem exists_admissiblePinchingFunction_phiAlmostNonnegative_of_curvatureOperatorRegionPropagationOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 T K : Real} (hK : 0 < K)
    (hprop : curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T) :
    ∃ Phi : Real → Real, AdmissiblePinchingFunction Phi ∧
      PhiAlmostNonnegative (I := I) (M := M) S (Set.Icc t0 (t0 + T)) Phi := by
  obtain ⟨Phi0, hPhi0, hge⟩ := DifferentialGeometry.Analysis.exists_admissiblePinchingFunction_ge
    (psi := hamiltonIveyPinchingBound K)
    (MonotoneOn.mono (Monotone.monotoneOn (hamiltonIveyPinchingBound_monotone (le_of_lt hK))
      Set.univ) (Set.subset_univ _))
    (fun s _ => hamiltonIveyPinchingBound_nonneg (le_of_lt hK) s)
    (hamiltonIveyPinchingBound_quotient_tendsto (le_of_lt hK))
  have hKexp : (0 : Real) < K * Real.exp 3 := mul_pos hK (Real.exp_pos 3)
  refine ⟨fun s => Phi0 s + K * Real.exp 3, DifferentialGeometry.RicciFlow.Perelman.AdmissiblePinchingFunction.add_const hPhi0 (le_of_lt hKexp), ?_⟩
  intro t ht x
  obtain ⟨basis, horth, _⟩ := hprop t ht x
  have hbound := neg_leastCurvatureOperatorEigenvalueAt_le_hamiltonIveyPinchingBound
    (I := I) (M := M) S hK hprop ht x
  have hkey : -leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩ ≤ Phi0 (S.scalar t x) + K * Real.exp 3 := by
    rcases le_total 0 (S.scalar t x) with hR | hR
    · have h1 := hge (S.scalar t x) hR
      linarith
    · have h1 := hamiltonIveyPinchingBound_le_of_nonpos (le_of_lt hK) hR
      have h2 := hPhi0.pos (S.scalar t x)
      linarith
  have heq := leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) (S.base.metric t) x
    basis horth
    ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩
  dsimp only
  rw [curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := I) (S.base.metric t)
    basis horth
    (A := ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩)
    (K := Phi0 (S.scalar t x) + K * Real.exp 3), ← heq]
  exact hkey

omit [SigmaCompactSpace M] in
theorem exists_admissiblePinchingFunction_phiAlmostNonnegative_of_curvatureOperatorLowerBoundAt
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T K : Real} (hT : 0 ≤ T) (hK : 0 < K)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t0) x⟩ K) :
    ∃ Phi : Real → Real, AdmissiblePinchingFunction Phi ∧
      PhiAlmostNonnegative (I := I) (M := M) S (Set.Icc t0 (t0 + T)) Phi :=
  exists_admissiblePinchingFunction_phiAlmostNonnegative_of_curvatureOperatorRegionPropagationOn
    (I := I) (M := M) S hK
    (curvatureOperatorRegionPropagationOn_of_initial_lower_bound (I := I) (M := M) S hS hT hK
      hslab hreg hdim hinit)

theorem exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {a b : ℝ} (hab : a < b)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen a b hab))
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 3) :
    ∃ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi ∧
      PhiAlmostNonnegative S (Ico a b) Phi := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨K, hK, hKbound⟩ :=
    exists_curvatureOperatorLowerBoundAt_metricRm04 (S.base.metric a) hdim
  have hinit : ∀ x : M, curvatureOperatorLowerBoundAt (S.base.metric a) x
      ⟨S.base.rm04 a x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (S.base.metric a) x⟩ K := by
    simpa only [SolutionFamily.rm04, metricRm04_apply] using hKbound
  obtain ⟨Phi0, hPhi0, hge⟩ := DifferentialGeometry.Analysis.exists_admissiblePinchingFunction_ge
    (psi := hamiltonIveyPinchingBound K)
    (MonotoneOn.mono (Monotone.monotoneOn (hamiltonIveyPinchingBound_monotone hK.le)
      Set.univ) (Set.subset_univ _))
    (fun s _ => hamiltonIveyPinchingBound_nonneg hK.le s)
    (hamiltonIveyPinchingBound_quotient_tendsto hK.le)
  have hKexp : (0 : ℝ) < K * Real.exp 3 := mul_pos hK (Real.exp_pos 3)
  refine ⟨fun s => Phi0 s + K * Real.exp 3, DifferentialGeometry.RicciFlow.Perelman.AdmissiblePinchingFunction.add_const hPhi0 hKexp.le, ?_⟩
  apply (phiAlmostNonnegative_iff_neg_le_leastCurvatureOperatorEigenvalueAt
    S (Ico a b) (fun s => Phi0 s + K * Real.exp 3) hdim).mpr
  intro t ht x
  have hslab : Icc a (a + (t - a)) ⊆
      (RealTimeInterval.closedOpen a b hab).carrier := by
    intro s hs
    exact ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hreg : Ioo a (a + (t - a)) ⊆
      (RealTimeInterval.closedOpen a b hab).regular := by
    intro s hs
    exact ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have htt : t ∈ Icc a (a + (t - a)) := ⟨ht.1, by ring_nf; exact le_rfl⟩
  have hprop := curvatureOperatorRegionPropagationOn_of_initial_lower_bound
    S hS (sub_nonneg.mpr ht.1) hK hslab hreg hdim hinit
  have hbound := neg_leastCurvatureOperatorEigenvalueAt_le_hamiltonIveyPinchingBound
    S hK hprop htt x
  rcases le_total 0 (S.scalar t x) with hR | hR
  · have h1 := hge (S.scalar t x) hR
    linarith
  · have h1 := hamiltonIveyPinchingBound_le_of_nonpos hK.le hR
    have h2 := hPhi0.pos (S.scalar t x)
    linarith

section Rescaling

variable [IsManifold I 1 M]

omit [SigmaCompactSpace M] in
theorem phiAlmostNonnegative_paraSolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {tau Q : Real} (hQ : 0 < Q) (htau : tau ∈ D.carrier) {W : Set Real} {Phi : Real → Real}
    (h : PhiAlmostNonnegative (I := I) (M := M) S W Phi) :
    PhiAlmostNonnegative (I := I) (M := M) (parabolicSolution (I := I) S tau Q hQ htau)
      {s : Real | parabolicTime tau Q s ∈ W} (rescalePinchingFunction Q Phi) := by
  intro s hs x
  have hbase := h (parabolicTime tau Q s) hs x
  have hscalar : (parabolicSolution (I := I) S tau Q hQ htau).scalar s x =
      Q⁻¹ * S.scalar (parabolicTime tau Q s) x := by
    rw [parabolicSolution_scalar]
  have hrescale : rescalePinchingFunction Q Phi
      ((parabolicSolution (I := I) S tau Q hQ htau).scalar s x) =
      Q⁻¹ * Phi (S.scalar (parabolicTime tau Q s) x) := by
    rw [hscalar]
    unfold rescalePinchingFunction
    congr 2
    field_simp
  rw [hrescale]
  refine (curvatureOperatorLowerBoundAt_scaleMetric_smul_iff (I := I) (M := M) hQ
    (S.base.metric (parabolicTime tau Q s)) _ x
    ⟨S.base.rm04 (parabolicTime tau Q s) x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric (parabolicTime tau Q s)) x⟩ _
    (Phi (S.scalar (parabolicTime tau Q s) x)) rfl ?_).mpr hbase
  exact parabolicSolution_rm04 (I := I) S tau Q hQ htau s x

omit [SigmaCompactSpace M] in
theorem exists_admissiblePinchingFunction_phiAlmostNonnegative_paraSolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 T K Q : Real} (hK : 0 < K) (hQ : 0 < Q) (ht0 : t0 ∈ D.carrier)
    (hprop : curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T) :
    ∃ Phi : Real → Real, AdmissiblePinchingFunction (rescalePinchingFunction Q Phi) ∧
      PhiAlmostNonnegative (I := I) (M := M) (parabolicSolution (I := I) S t0 Q hQ ht0)
        {s : Real | parabolicTime t0 Q s ∈ Set.Icc t0 (t0 + T)} (rescalePinchingFunction Q Phi) := by
  obtain ⟨Phi, hPhi, hanc⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_of_curvatureOperatorRegionPropagationOn
      (I := I) (M := M) S hK hprop
  exact ⟨Phi, hPhi.rescale hQ, phiAlmostNonnegative_paraSolution (I := I) (M := M) S hQ ht0 hanc⟩

end Rescaling

end Perelman

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Analysis

theorem rescalePinchingFunction_antitone {Φ : ℝ → ℝ} (hΦ : AdmissiblePinchingFunction Φ)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : A₀ ≤ A) (v : ℝ) :
    rescalePinchingFunction A Φ v ≤ rescalePinchingFunction A₀ Φ v := by
  have hApos : 0 < A := hA₀.trans_le hA
  unfold rescalePinchingFunction
  rcases le_or_gt v 0 with hv | hv
  · have h1 : Φ (A * v) ≤ Φ (A₀ * v) := hΦ.mono (by nlinarith)
    have h2 : A⁻¹ ≤ A₀⁻¹ := inv_anti₀ hA₀ hA
    have h3 := hΦ.pos (A * v)
    calc A⁻¹ * Φ (A * v) ≤ A₀⁻¹ * Φ (A * v) := mul_le_mul_of_nonneg_right h2 h3.le
      _ ≤ A₀⁻¹ * Φ (A₀ * v) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hA₀.le)
  · have hq := hΦ.quotientAntitoneOn (show A₀ * v ∈ Set.Ioi 0 from mul_pos hA₀ hv)
      (show A * v ∈ Set.Ioi 0 from mul_pos hApos hv) (mul_le_mul_of_nonneg_right hA hv.le)
    have e1 : A⁻¹ * Φ (A * v) = v * (Φ (A * v) / (A * v)) := by
      field_simp
    have e2 : A₀⁻¹ * Φ (A₀ * v) = v * (Φ (A₀ * v) / (A₀ * v)) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hq hv.le

end DifferentialGeometry.PDE.RicciFlow.Perelman
