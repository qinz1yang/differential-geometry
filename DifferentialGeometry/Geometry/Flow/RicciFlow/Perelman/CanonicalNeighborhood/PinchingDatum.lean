module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorBounds
public import DifferentialGeometry.Geometry.Curvature.HamiltonIveyRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.MaximumPrinciple
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Analysis.Calculus.PinchingEnvelope

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open _root_.Bundle
open Filter Set
open DifferentialGeometry.Analysis
open scoped _root_.Manifold ContDiff _root_.Topology

namespace Perelman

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
  exact DifferentialGeometry.Analysis.AdmissiblePinchingFunction.nonneg_of_tendsto_div
    hPhi hQpos hQ hpinch hbound hconv.1

end Perelman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

namespace Perelman

def PhiAlmostNonnegative (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (W : Set Real) (Phi : Real → Real) : Prop :=
  ∀ t ∈ W, ∀ x : M,
    curvatureOperatorLowerBoundAt (I := I) (S.metric t) x
      ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.metric t) x⟩ (Phi (S.scalar t x))

omit [SigmaCompactSpace M] in
theorem phiAlmostNonnegative_iff_neg_le_leastCurvatureOperatorEigenvalueAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (W : Set Real)
    (Phi : Real → Real) (hdim : Module.finrank Real E = 3) :
    PhiAlmostNonnegative (I := I) (M := M) S W Phi ↔
      ∀ t ∈ W, ∀ x : M,
        -Phi (S.scalar t x) ≤ leastCurvatureOperatorEigenvalueAt (I := I) (S.metric t) x
          ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.metric t) x⟩ := by
  have hdimT : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3 := by
    intro x
    calc Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
      _ = 3 := hdim
  constructor
  · intro h t ht x
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) (S.metric t) x (hdimT x)
    have hiff := curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := I)
      (S.metric t) basis horth
      (A := ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.metric t) x⟩) (K := Phi (S.scalar t x))
    have hle := hiff.mp (h t ht x)
    rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) (S.metric t) x
      basis horth]
    linarith
  · intro h t ht x
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) (S.metric t) x (hdimT x)
    have hle := h t ht x
    rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) (S.metric t) x
      basis horth] at hle
    refine (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := I)
      (S.metric t) basis horth
      (A := ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.metric t) x⟩) (K := Phi (S.scalar t x))).mpr ?_
    linarith

omit [SigmaCompactSpace M] in
theorem neg_le_orderedSectionalCurvaturesAt_of_phiAlmostNonnegative
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {W : Set Real}
    {Phi : Real → Real} (h : PhiAlmostNonnegative (I := I) (M := M) S W Phi)
    {t : Real} (ht : t ∈ W) {x : M} (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) (S.metric t) x basis) (i : Fin 3) :
    -Phi (S.scalar t x) ≤ orderedSectionalCurvaturesAt (I := I) x basis
      ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.metric t) x⟩ i := by
  have hmin := (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := I)
    (S.metric t) basis horth
    (A := ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.metric t) x⟩) (K := Phi (S.scalar t x))).mp (h t ht x)
  have hi : i ≤ (2 : Fin 3) := by
    fin_cases i <;> decide
  have hle := orderedSectionalCurvaturesAt_antitone (I := I) x basis
    ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.metric t) x⟩ hi
  linarith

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

omit [SigmaCompactSpace M] in
private theorem neg_leastCurvatureOperatorEigenvalueAt_le_hamiltonIveyPinchingBound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {t0 T K : Real} (hK : 0 < K)
    (hprop : curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T)
    {t : Real} (ht : t ∈ Set.Icc t0 (t0 + T)) (x : M) :
    -leastCurvatureOperatorEigenvalueAt (I := I) (S.metric t) x
        ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.metric t) x⟩ ≤
      hamiltonIveyPinchingBound K (S.scalar t x) := by
  refine le_csInf (nonempty_hamiltonIveyPinchingSet K (S.scalar t x)) ?_
  rintro y ⟨d, hd, rfl⟩
  have hmain := hamilton_ivey_asymptotic_pinching_of_curvatureOperatorRegionPropagationOn
    (I := I) (M := M) S hK hd hprop t ht x
  have hpinch : -leastCurvatureOperatorEigenvalueAt (I := I) (S.metric t) x
      ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.metric t) x⟩ ≤
      pinchHeight3 (leastCurvatureOperatorEigenvalueAt (I := I) (S.metric t) x
        ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.metric t) x⟩) := le_max_left _ _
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
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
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
  refine ⟨fun s => Phi0 s + K * Real.exp 3, hPhi0.add_const (le_of_lt hKexp), ?_⟩
  intro t ht x
  obtain ⟨basis, horth, _⟩ := hprop t ht x
  have hbound := neg_leastCurvatureOperatorEigenvalueAt_le_hamiltonIveyPinchingBound
    (I := I) (M := M) S hK hprop ht x
  have hkey : -leastCurvatureOperatorEigenvalueAt (I := I) (S.metric t) x
      ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.metric t) x⟩ ≤ Phi0 (S.scalar t x) + K * Real.exp 3 := by
    rcases le_total 0 (S.scalar t x) with hR | hR
    · have h1 := hge (S.scalar t x) hR
      linarith
    · have h1 := hamiltonIveyPinchingBound_le_of_nonpos (le_of_lt hK) hR
      have h2 := hPhi0.pos (S.scalar t x)
      linarith
  have heq := leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) (S.metric t) x
    basis horth
    ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.metric t) x⟩
  dsimp only
  rw [curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := I) (S.metric t)
    basis horth
    (A := ⟨S.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.metric t) x⟩)
    (K := Phi0 (S.scalar t x) + K * Real.exp 3), ← heq]
  exact hkey

omit [SigmaCompactSpace M] in
theorem exists_admissiblePinchingFunction_phiAlmostNonnegative_of_curvatureOperatorLowerBoundAt
    [I.Boundaryless] [CompactSpace M]
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {t0 T K : Real} (hT : 0 ≤ T) (hK : 0 < K)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.metric t0) x
      ⟨S.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.metric t0) x⟩ K) :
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
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S (TimeInterval.RealTimeInterval.closedOpen a b hab)) (hdim : Module.finrank ℝ E = 3) :
    ∃ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi ∧
      PhiAlmostNonnegative S (Ico a b) Phi := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K, hK, hKbound⟩ :=
    exists_curvatureOperatorLowerBoundAt_metricRm04 (S.metric a) hdim
  have hinit : ∀ x : M, curvatureOperatorLowerBoundAt (S.metric a) x
      ⟨S.rm04 a x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (S.metric a) x⟩ K := by
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using hKbound
  obtain ⟨Phi0, hPhi0, hge⟩ := DifferentialGeometry.Analysis.exists_admissiblePinchingFunction_ge
    (psi := hamiltonIveyPinchingBound K)
    (MonotoneOn.mono (Monotone.monotoneOn (hamiltonIveyPinchingBound_monotone hK.le)
      Set.univ) (Set.subset_univ _))
    (fun s _ => hamiltonIveyPinchingBound_nonneg hK.le s)
    (hamiltonIveyPinchingBound_quotient_tendsto hK.le)
  have hKexp : (0 : ℝ) < K * Real.exp 3 := mul_pos hK (Real.exp_pos 3)
  refine ⟨fun s => Phi0 s + K * Real.exp 3, hPhi0.add_const hKexp.le, ?_⟩
  apply (phiAlmostNonnegative_iff_neg_le_leastCurvatureOperatorEigenvalueAt
    S (Ico a b) (fun s => Phi0 s + K * Real.exp 3) hdim).mpr
  intro t ht x
  have hslab : Icc a (a + (t - a)) ⊆
      (TimeInterval.RealTimeInterval.closedOpen a b hab).carrier := by
    intro s hs
    exact ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hreg : Ioo a (a + (t - a)) ⊆
      (TimeInterval.RealTimeInterval.closedOpen a b hab).regular := by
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
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {tau Q : Real} (hQ : 0 < Q) {W : Set Real} {Phi : Real → Real}
    (h : PhiAlmostNonnegative (I := I) (M := M) S W Phi) :
    PhiAlmostNonnegative (I := I) (M := M) (parabolicSolution (I := I) S tau Q hQ)
      {s : Real | parabolicTime tau Q s ∈ W} (rescalePinchingFunction Q Phi) := by
  intro s hs x
  have hbase := h (parabolicTime tau Q s) hs x
  have hscalar : (parabolicSolution (I := I) S tau Q hQ).scalar s x =
      Q⁻¹ * S.scalar (parabolicTime tau Q s) x := by
    rw [parabolicSolution_scalar]
  have hrescale : rescalePinchingFunction Q Phi
      ((parabolicSolution (I := I) S tau Q hQ).scalar s x) =
      Q⁻¹ * Phi (S.scalar (parabolicTime tau Q s) x) := by
    rw [hscalar]
    unfold rescalePinchingFunction
    congr 2
    field_simp
  rw [hrescale]
  refine (curvatureOperatorLowerBoundAt_scaleMetric_smul_iff (I := I) (M := M) hQ
    (S.metric (parabolicTime tau Q s)) _ x
    ⟨S.rm04 (parabolicTime tau Q s) x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.metric (parabolicTime tau Q s)) x⟩ _
    (Phi (S.scalar (parabolicTime tau Q s) x)) rfl ?_).mpr hbase
  exact parabolicSolution_rm04 (I := I) S tau Q hQ s x

omit [SigmaCompactSpace M] in
theorem exists_admissiblePinchingFunction_phiAlmostNonnegative_paraSolution
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {t0 T K Q : Real} (hK : 0 < K) (hQ : 0 < Q)
    (hprop : curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T) :
    ∃ Phi : Real → Real, AdmissiblePinchingFunction (rescalePinchingFunction Q Phi) ∧
      PhiAlmostNonnegative (I := I) (M := M) (parabolicSolution (I := I) S t0 Q hQ)
        {s : Real | parabolicTime t0 Q s ∈ Set.Icc t0 (t0 + T)} (rescalePinchingFunction Q Phi) := by
  obtain ⟨Phi, hPhi, hanc⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_of_curvatureOperatorRegionPropagationOn
      (I := I) (M := M) S hK hprop
  exact ⟨Phi, hPhi.rescale hQ, phiAlmostNonnegative_paraSolution (I := I) (M := M) S hQ hanc⟩

end Rescaling

end Perelman

end DifferentialGeometry.RicciFlow
