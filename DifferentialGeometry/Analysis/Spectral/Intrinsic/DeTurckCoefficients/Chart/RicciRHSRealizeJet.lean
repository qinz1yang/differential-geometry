module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.GramRealizeDifferenceJet
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.JetLipschitzClosure
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.SummandLipschitz
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

section

open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart




open DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

private structure ChartJetEstimates
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (K : Set E)
    (F : SmoothRiemannianMetric I M → E → ℝ) (d : ℕ) : Prop where
  contDiff : HasChartJetContDiff (I := I) (M := M) α F
  bound : HasChartJetBound g₁ g₂ α K F
  lip : HasChartJetLip g₁ g₂ α K F d

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem ChartJetEstimates.congr
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    {F F' : SmoothRiemannianMetric I M → E → ℝ} {d : ℕ}
    (hF : ChartJetEstimates g₁ g₂ α K F d) (hFF' : ∀ g, F g = F' g) :
    ChartJetEstimates g₁ g₂ α K F' d :=
  ⟨HasChartJetContDiff.congr hF.contDiff hFF',
    HasChartJetBound.congr hF.bound hFF',
    HasChartJetLip.congr hF.lip hFF'⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem ChartJetEstimates.of_le
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    {F : SmoothRiemannianMetric I M → E → ℝ} {d d' : ℕ} (hF : ChartJetEstimates g₁ g₂ α K F d)
    (hd : d ≤ d') :
    ChartJetEstimates g₁ g₂ α K F d' :=
  ⟨hF.contDiff, hF.bound, hF.lip.of_le hd⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem ChartJetEstimates.const_smul
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    {F : SmoothRiemannianMetric I M → E → ℝ} {d : ℕ} (hF : ChartJetEstimates g₁ g₂ α K F d)
    (hKsub : K ⊆ interior (extChartAt I α).target) (c : ℝ) :
    ChartJetEstimates g₁ g₂ α K (fun g z => c * F g z) d :=
  ⟨HasChartJetContDiff.const_smul hF.contDiff c,
    HasChartJetBound.const_smul hKsub hF.contDiff hF.bound c,
    HasChartJetLip.const_smul hKsub hF.contDiff hF.lip c⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem ChartJetEstimates.add
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    {F G : SmoothRiemannianMetric I M → E → ℝ} {dF dG : ℕ}
    (hF : ChartJetEstimates g₁ g₂ α K F dF) (hKsub : K ⊆ interior (extChartAt I α).target)
    (hG : ChartJetEstimates g₁ g₂ α K G dG) :
    ChartJetEstimates g₁ g₂ α K (fun g z => F g z + G g z) (max dF dG) :=
  ⟨HasChartJetContDiff.add hF.contDiff hG.contDiff,
    HasChartJetBound.add hKsub hF.contDiff hG.contDiff hF.bound hG.bound,
    HasChartJetLip.add hKsub hF.contDiff hG.contDiff hF.lip hG.lip⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem ChartJetEstimates.mul
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    {F G : SmoothRiemannianMetric I M → E → ℝ} {dF dG : ℕ}
    (hF : ChartJetEstimates g₁ g₂ α K F dF) (hKsub : K ⊆ interior (extChartAt I α).target)
    (hG : ChartJetEstimates g₁ g₂ α K G dG) :
    ChartJetEstimates g₁ g₂ α K (fun g z => F g z * G g z) (max dF dG) :=
  ⟨HasChartJetContDiff.mul hF.contDiff hG.contDiff,
    HasChartJetBound.mul hKsub hF.contDiff hG.contDiff hF.bound hG.bound,
    HasChartJetLip.mul hKsub hF.contDiff hG.contDiff hF.bound hG.bound hF.lip hG.lip⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem ChartJetEstimates.partialDeriv
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    {F : SmoothRiemannianMetric I M → E → ℝ} {d : ℕ}
    (hF : ChartJetEstimates g₁ g₂ α K F d) (hKsub : K ⊆ interior (extChartAt I α).target)
    (i : Fin (Module.finrank ℝ E)) :
    ChartJetEstimates g₁ g₂ α K
      (fun g => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i (F g)) (d + 1) :=
  ⟨HasChartJetContDiff.partialDeriv hF.contDiff i,
    HasChartJetBound.partialDeriv hKsub hF.contDiff hF.bound i,
    HasChartJetLip.partialDeriv hKsub hF.contDiff hF.lip i⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem ChartJetEstimates.sum
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    {ι : Type*} (hKsub : K ⊆ interior (extChartAt I α).target) (u : Finset ι)
    {F : ι → SmoothRiemannianMetric I M → E → ℝ} {d : ℕ}
    (hF : ∀ j ∈ u, ChartJetEstimates g₁ g₂ α K (F j) d) :
    ChartJetEstimates g₁ g₂ α K (fun g z => ∑ j ∈ u, F j g z) d :=
  ⟨HasChartJetContDiff.sum u (fun j hj => (hF j hj).contDiff),
    HasChartJetBound.sum hKsub u (fun j hj => (hF j hj).contDiff) (fun j hj => (hF j hj).bound),
    HasChartJetLip.sum hKsub u (fun j hj => (hF j hj).contDiff) (fun j hj => (hF j hj).lip)⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem ChartJetEstimates.seminorm_le
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    {F : SmoothRiemannianMetric I M → E → ℝ} {d : ℕ}
    (hF : ChartJetEstimates g₁ g₂ α K F d) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K,
      iteratedFDerivSeminorm N (fun z => F g₁ z - F g₂ z)
          (interior (extChartAt I α).target) y ≤
        C * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + d) g₁ g₂ α
          (interior (extChartAt I α).target) y :=
  HasChartJetLip.seminorm_le hF.lip N

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem ChartJetEstimates.uniformBound
    {g₁ g₂ : SmoothRiemannianMetric I M} {α : M} {K : Set E}
    {F : SmoothRiemannianMetric I M → E → ℝ} {d : ℕ}
    (hF : ChartJetEstimates g₁ g₂ α K F d) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : SmoothRiemannianMetric I M),
      (g = g₁ ∨ g = g₂) → ∀ y ∈ K, ∀ m : ℕ, m ≤ N →
        ‖iteratedFDerivWithin ℝ m (F g) (interior (extChartAt I α).target) y‖ ≤ B :=
  HasChartJetLip.uniformBound hF.bound N

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem chartJetEstimates_chartGramOnE
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (a b : Fin (Module.finrank ℝ E)) :
    ChartJetEstimates g₁ g₂ α K (fun g => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a b) 0 :=
  ⟨hasChartJetContDiff_chartGramOnE (I := I) (M := M) α a b,
    hasChartJetBound_chartGramOnE (I := I) (M := M) g₁ g₂ α hK hKsub a b,
    hasChartJetLip_chartGramOnE (I := I) (M := M) g₁ g₂ α a b⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem chartJetEstimates_chartInvGramOnE
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (k l : Fin (Module.finrank ℝ E)) :
    ChartJetEstimates g₁ g₂ α K (fun g => chartInvGramOnE (I := I) g α k l) 0 :=
  ⟨hasChartJetContDiff_chartInvGramOnE (I := I) (M := M) α k l,
    hasChartJetBound_chartInvGramOnE (I := I) (M := M) g₁ g₂ α hK hKsub k l,
    hasChartJetLip_chartInvGramOnE (I := I) (M := M) g₁ g₂ α hK hKsub k l⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem chartJetEstimates_const
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    {F : SmoothRiemannianMetric I M → E → ℝ} {f₀ : E → ℝ}
    (hf₀ : ContDiffOn ℝ ∞ f₀ (interior (extChartAt I α).target))
    (hFconst : ∀ g, F g = f₀) :
    ChartJetEstimates g₁ g₂ α K F 0 :=
  ⟨hasChartJetContDiff_const hf₀ hFconst,
    hasChartJetBound_const g₁ g₂ α hK hKsub hf₀ hFconst,
    hasChartJetLip_const g₁ g₂ α hFconst⟩

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem chartJetEstimates_chartChristoffelBracket
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i j l : Fin (Module.finrank ℝ E)) :
    ChartJetEstimates g₁ g₂ α K (fun g => chartChristoffelBracket (I := I) g α i j l) 1 := by
  have hbr : ChartJetEstimates g₁ g₂ α K
      (fun g => fun z =>
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j) z +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv j
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i) z) +
        (-1 : ℝ) * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv l
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) z) 1 := by
    have h1 := (chartJetEstimates_chartGramOnE g₁ g₂ α hK hKsub l j).partialDeriv hKsub i
    have h2 := (chartJetEstimates_chartGramOnE g₁ g₂ α hK hKsub l i).partialDeriv hKsub j
    have h3 := (chartJetEstimates_chartGramOnE g₁ g₂ α hK hKsub i j).partialDeriv hKsub l
    have h3' := h3.const_smul hKsub (-1 : ℝ)
    have h12 := (h1.add hKsub h2)
    have h123 := h12.add hKsub h3'
    simpa only [max_self, zero_add] using h123
  refine hbr.congr ?_
  intro g
  funext z
  simp only [chartChristoffelBracket]
  ring

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem chartJetEstimates_chartChristoffel
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i j k : Fin (Module.finrank ℝ E)) :
    ChartJetEstimates g₁ g₂ α K (fun g => ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) 1 := by
  have hprodL : ∀ l : Fin (Module.finrank ℝ E),
      ChartJetEstimates g₁ g₂ α K
        (fun g => fun z => chartInvGramOnE (I := I) g α k l z *
          chartChristoffelBracket (I := I) g α i j l z) 1 := by
    intro l
    have hinv := chartJetEstimates_chartInvGramOnE g₁ g₂ α hK hKsub k l
    have hbr := chartJetEstimates_chartChristoffelBracket g₁ g₂ α hK hKsub i j l
    have := hinv.mul hKsub hbr
    simpa only [max_eq_right (Nat.zero_le 1)] using this
  have hsum := ChartJetEstimates.sum hKsub (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (F := fun l g => fun z => chartInvGramOnE (I := I) g α k l z *
      chartChristoffelBracket (I := I) g α i j l z) (fun l _ => hprodL l)
  have hsmul := hsum.const_smul hKsub (1 / 2 : ℝ)
  refine hsmul.congr ?_
  intro g
  funext z
  rw [chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket]

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem chartJetEstimates_chartDeTurckVFComp
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (k : Fin (Module.finrank ℝ E)) :
    ChartJetEstimates g₁ g₂ α K
      (fun g => fun z => chartDeTurckVFComp (I := I) g g_bg α k z) 1 := by
  have hbgconst : ∀ a b : Fin (Module.finrank ℝ E),
      ChartJetEstimates g₁ g₂ α K
        (fun _ => fun z => ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z) 0 := by
    intro a b
    exact chartJetEstimates_const g₁ g₂ α hK hKsub
      (f₀ := fun z => ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z)
      (chartChristoffel_contDiffOn_interior (I := I) g_bg α a b k)
      (fun _ => rfl)
  have hprodAB : ∀ a b : Fin (Module.finrank ℝ E),
      ChartJetEstimates g₁ g₂ α K
        (fun g => fun z => chartInvGramOnE (I := I) g α a b z *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z)) 1 := by
    intro a b
    have hinv := chartJetEstimates_chartInvGramOnE g₁ g₂ α hK hKsub a b
    have hΓ := chartJetEstimates_chartChristoffel g₁ g₂ α hK hKsub a b k
    have hΓbg := hbgconst a b
    have hΓbg' := hΓbg.const_smul hKsub (-1 : ℝ)
    have hΓdiff := (hΓ.add hKsub hΓbg')
    have hΓdiff1 : ChartJetEstimates g₁ g₂ α K
        (fun g => fun z => ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z) 1 := by
      refine (hΓdiff.congr ?_)
      intro g; funext z; ring
    have := hinv.mul hKsub hΓdiff1
    simpa only [max_eq_right (Nat.zero_le 1)] using this
  have hsumB : ∀ a : Fin (Module.finrank ℝ E),
      ChartJetEstimates g₁ g₂ α K
        (fun g => fun z => ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b z *
            (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
              ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z)) 1 :=
    fun a => ChartJetEstimates.sum hKsub (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      (F := fun b g => fun z => chartInvGramOnE (I := I) g α a b z *
        (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z)) (fun b _ => hprodAB a b)
  have hsumA := ChartJetEstimates.sum hKsub (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (F := fun a g => fun z => ∑ b : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g α a b z *
        (ChartBridge.Christoffel.chartChristoffel (I := I) g α a b k z -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k z)) (fun a _ => hsumB a)
  refine hsumA.congr ?_
  intro g
  funext z
  rw [chartDeTurckVFComp_def]

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem chartJetEstimates_chartRiemannTensor
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i j k l : Fin (Module.finrank ℝ E)) :
    ChartJetEstimates g₁ g₂ α K
      (fun g => fun z => chartRiemannTensor (I := I) g α i j k l z) 2 := by
  have hdΓ1 : ChartJetEstimates g₁ g₂ α K
      (fun g => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv j
        (ChartBridge.Christoffel.chartChristoffel (I := I) g α i k l)) 2 := by
    have := (chartJetEstimates_chartChristoffel g₁ g₂ α hK hKsub i k l).partialDeriv hKsub j
    simpa using this
  have hdΓ2 : ChartJetEstimates g₁ g₂ α K
      (fun g => fun z => (-1 : ℝ) *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv k
          (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j l) z) 2 := by
    have h := (chartJetEstimates_chartChristoffel g₁ g₂ α hK hKsub i j l).partialDeriv hKsub k
    have h' := h.const_smul hKsub (-1 : ℝ)
    simpa using h'
  have hprodM : ∀ m : Fin (Module.finrank ℝ E),
      ChartJetEstimates g₁ g₂ α K
        (fun g => fun z => ChartBridge.Christoffel.chartChristoffel (I := I) g α j m l z *
            ChartBridge.Christoffel.chartChristoffel (I := I) g α i k m z +
          (-1 : ℝ) * (ChartBridge.Christoffel.chartChristoffel (I := I) g α k m l z *
            ChartBridge.Christoffel.chartChristoffel (I := I) g α i j m z)) 2 := by
    intro m
    have hA := (chartJetEstimates_chartChristoffel g₁ g₂ α hK hKsub j m l).mul hKsub
      (chartJetEstimates_chartChristoffel g₁ g₂ α hK hKsub i k m)
    have hB := (chartJetEstimates_chartChristoffel g₁ g₂ α hK hKsub k m l).mul hKsub
      (chartJetEstimates_chartChristoffel g₁ g₂ α hK hKsub i j m)
    have hB' := hB.const_smul hKsub (-1 : ℝ)
    have hAB := (hA.add hKsub hB')
    exact (hAB.of_le (by norm_num)).congr (fun g => rfl)
  have hsumM := ChartJetEstimates.sum hKsub (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (F := fun m g => fun z => ChartBridge.Christoffel.chartChristoffel (I := I) g α j m l z *
        ChartBridge.Christoffel.chartChristoffel (I := I) g α i k m z +
      (-1 : ℝ) * (ChartBridge.Christoffel.chartChristoffel (I := I) g α k m l z *
        ChartBridge.Christoffel.chartChristoffel (I := I) g α i j m z)) (fun m _ => hprodM m)
  have htotal := ((hdΓ1.add hKsub hdΓ2).add hKsub hsumM)
  refine (htotal.of_le (by norm_num)).congr ?_
  intro g
  funext z
  rw [chartRiemannTensor_def]
  rw [show (∑ m : Fin (Module.finrank ℝ E),
        (ChartBridge.Christoffel.chartChristoffel (I := I) g α j m l z *
            ChartBridge.Christoffel.chartChristoffel (I := I) g α i k m z +
          (-1 : ℝ) * (ChartBridge.Christoffel.chartChristoffel (I := I) g α k m l z *
            ChartBridge.Christoffel.chartChristoffel (I := I) g α i j m z))) =
      ∑ m : Fin (Module.finrank ℝ E),
        (ChartBridge.Christoffel.chartChristoffel (I := I) g α j m l z *
            ChartBridge.Christoffel.chartChristoffel (I := I) g α i k m z -
          ChartBridge.Christoffel.chartChristoffel (I := I) g α k m l z *
            ChartBridge.Christoffel.chartChristoffel (I := I) g α i j m z) from by
    refine Finset.sum_congr rfl (fun m _ => by ring)]
  ring

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem chartJetEstimates_chartRicciTensor
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i k : Fin (Module.finrank ℝ E)) :
    ChartJetEstimates g₁ g₂ α K (fun g => chartRicciTensor (I := I) g α i k) 2 := by
  have hsum := ChartJetEstimates.sum hKsub (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (F := fun j g => fun z => chartRiemannTensor (I := I) g α i j k j z)
    (fun j _ => chartJetEstimates_chartRiemannTensor g₁ g₂ α hK hKsub i j k j)
  refine hsum.congr ?_
  intro g
  funext z
  rw [chartRicciTensor_def]

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem chartJetEstimates_chartLieDeTurckComp
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i j : Fin (Module.finrank ℝ E)) :
    ChartJetEstimates g₁ g₂ α K
      (fun g => LieCorrection.chartLieDeTurckComp (I := I) g g_bg α i j) 2 := by
  have hgroup0 : ∀ k : Fin (Module.finrank ℝ E),
      ChartJetEstimates g₁ g₂ α K
        (fun g => fun z => chartDeTurckVFComp (I := I) g g_bg α k z *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv k
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) z) 2 := by
    intro k
    have hW := chartJetEstimates_chartDeTurckVFComp g₁ g₂ g_bg α hK hKsub k
    have hdG := (chartJetEstimates_chartGramOnE g₁ g₂ α hK hKsub i j).partialDeriv hKsub k
    have := hW.mul hKsub hdG
    exact this.of_le (by norm_num)
  have hgroup1 : ∀ k : Fin (Module.finrank ℝ E),
      ChartJetEstimates g₁ g₂ α K
        (fun g => fun z => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k j z *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
            (fun w => chartDeTurckVFComp (I := I) g g_bg α k w) z) 2 := by
    intro k
    have hG := chartJetEstimates_chartGramOnE g₁ g₂ α hK hKsub k j
    have hdW := (chartJetEstimates_chartDeTurckVFComp g₁ g₂ g_bg α hK hKsub k).partialDeriv hKsub i
    have := hG.mul hKsub hdW
    exact this.of_le (by norm_num)
  have hgroup2 : ∀ k : Fin (Module.finrank ℝ E),
      ChartJetEstimates g₁ g₂ α K
        (fun g => fun z => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i k z *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv j
            (fun w => chartDeTurckVFComp (I := I) g g_bg α k w) z) 2 := by
    intro k
    have hG := chartJetEstimates_chartGramOnE g₁ g₂ α hK hKsub i k
    have hdW := (chartJetEstimates_chartDeTurckVFComp g₁ g₂ g_bg α hK hKsub k).partialDeriv hKsub j
    have := hG.mul hKsub hdW
    exact this.of_le (by norm_num)
  have hsum0 := ChartJetEstimates.sum hKsub (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (F := fun k g => fun z => chartDeTurckVFComp (I := I) g g_bg α k z *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv k
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) z) (fun k _ => hgroup0 k)
  have hsum1 := ChartJetEstimates.sum hKsub (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (F := fun k g => fun z => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k j z *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv i
        (fun w => chartDeTurckVFComp (I := I) g g_bg α k w) z) (fun k _ => hgroup1 k)
  have hsum2 := ChartJetEstimates.sum hKsub (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (F := fun k g => fun z => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i k z *
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv j
        (fun w => chartDeTurckVFComp (I := I) g g_bg α k w) z) (fun k _ => hgroup2 k)
  have htotal := ((hsum0.add hKsub hsum1).add hKsub hsum2)
  refine (htotal.of_le (by norm_num)).congr ?_
  intro g
  funext z
  rw [LieCorrection.chartLieDeTurckComp_def]

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetContDiff_chartRicciTensor
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i k : Fin (Module.finrank ℝ E)) :
    HasChartJetContDiff (I := I) (M := M) α
      (fun g => chartRicciTensor (I := I) g α i k) :=
  (chartJetEstimates_chartRicciTensor g₁ g₂ α hK hKsub i k).contDiff

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetContDiff_chartLieDeTurckComp
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i j : Fin (Module.finrank ℝ E)) :
    HasChartJetContDiff (I := I) (M := M) α
      (fun g => LieCorrection.chartLieDeTurckComp (I := I) g g_bg α i j) :=
  (chartJetEstimates_chartLieDeTurckComp g₁ g₂ g_bg α hK hKsub i j).contDiff

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetLip_chartChristoffelBracket
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i j l : Fin (Module.finrank ℝ E)) :
    HasChartJetLip g₁ g₂ α K (fun g => chartChristoffelBracket (I := I) g α i j l) 1 :=
  (chartJetEstimates_chartChristoffelBracket g₁ g₂ α hK hKsub i j l).lip

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetLip_chartChristoffel
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i j k : Fin (Module.finrank ℝ E)) :
    HasChartJetLip g₁ g₂ α K (fun g => ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) 1 :=
  (chartJetEstimates_chartChristoffel g₁ g₂ α hK hKsub i j k).lip

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetLip_chartDeTurckVFComp
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (k : Fin (Module.finrank ℝ E)) :
    HasChartJetLip g₁ g₂ α K (fun g => chartDeTurckVFComp (I := I) g g_bg α k) 1 :=
  (chartJetEstimates_chartDeTurckVFComp g₁ g₂ g_bg α hK hKsub k).lip

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetLip_chartRiemannTensor
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i j k l : Fin (Module.finrank ℝ E)) :
    HasChartJetLip g₁ g₂ α K (fun g => chartRiemannTensor (I := I) g α i j k l) 2 :=
  (chartJetEstimates_chartRiemannTensor g₁ g₂ α hK hKsub i j k l).lip

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetLip_chartRicciTensor
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i k : Fin (Module.finrank ℝ E)) :
    HasChartJetLip g₁ g₂ α K (fun g => chartRicciTensor (I := I) g α i k) 2 :=
  (chartJetEstimates_chartRicciTensor g₁ g₂ α hK hKsub i k).lip

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetLip_chartLieDeTurckComp
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i j : Fin (Module.finrank ℝ E)) :
    HasChartJetLip g₁ g₂ α K (fun g => LieCorrection.chartLieDeTurckComp (I := I) g g_bg α i j) 2 :=
  (chartJetEstimates_chartLieDeTurckComp g₁ g₂ g_bg α hK hKsub i j).lip

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem exists_chartRicciTensor_iteratedFDeriv_lipschitz_on_compact
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ i k : Fin (Module.finrank ℝ E),
      ‖iteratedFDerivWithin ℝ N
          (fun z => chartRicciTensor (I := I) g₁ α i k z -
            chartRicciTensor (I := I) g₂ α i k z)
          (interior (extChartAt I α).target) y‖ ≤
        C * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + 2) g₁ g₂ α
          (interior (extChartAt I α).target) y := by
  classical
  have hindexed : ∀ i k : Fin (Module.finrank ℝ E),
      ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K,
        ‖iteratedFDerivWithin ℝ N
            (fun z => chartRicciTensor (I := I) g₁ α i k z -
              chartRicciTensor (I := I) g₂ α i k z)
            (interior (extChartAt I α).target) y‖ ≤
          C * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + 2) g₁ g₂ α
            (interior (extChartAt I α).target) y :=
    fun i k => (chartJetEstimates_chartRicciTensor g₁ g₂ α hK hKsub i k).lip N
  choose Cik hCik_pos hCik using hindexed
  refine ⟨(Finset.univ : Finset (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))).sup'
      Finset.univ_nonempty (fun p => Cik p.1 p.2), ?_, fun y hy i k => ?_⟩
  · obtain ⟨p₀⟩ := (inferInstance :
      Nonempty (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))
    exact lt_of_lt_of_le (hCik_pos p₀.1 p₀.2)
      (Finset.le_sup' (fun p => Cik p.1 p.2) (Finset.mem_univ p₀))
  · refine (hCik i k y hy).trans ?_
    refine mul_le_mul_of_nonneg_right ?_
      (InverseGram.chartGramJetDiffSeminormSum_nonneg (I := I) (M := M) (N + 2) g₁ g₂ α _ y)
    exact Finset.le_sup' (fun p => Cik p.1 p.2) (Finset.mem_univ (i, k))

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem exists_chartLieDeTurckComp_iteratedFDeriv_lipschitz_on_compact
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
      ‖iteratedFDerivWithin ℝ N
          (fun z => LieCorrection.chartLieDeTurckComp (I := I) g₁ g_bg α i j z -
            LieCorrection.chartLieDeTurckComp (I := I) g₂ g_bg α i j z)
          (interior (extChartAt I α).target) y‖ ≤
        C * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + 2) g₁ g₂ α
          (interior (extChartAt I α).target) y := by
  classical
  have hindexed : ∀ i j : Fin (Module.finrank ℝ E),
      ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K,
        ‖iteratedFDerivWithin ℝ N
            (fun z => LieCorrection.chartLieDeTurckComp (I := I) g₁ g_bg α i j z -
              LieCorrection.chartLieDeTurckComp (I := I) g₂ g_bg α i j z)
            (interior (extChartAt I α).target) y‖ ≤
          C * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + 2) g₁ g₂ α
            (interior (extChartAt I α).target) y :=
    fun i j => (chartJetEstimates_chartLieDeTurckComp g₁ g₂ g_bg α hK hKsub i j).lip N
  choose Cij hCij_pos hCij using hindexed
  refine ⟨(Finset.univ : Finset (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))).sup'
      Finset.univ_nonempty (fun p => Cij p.1 p.2), ?_, fun y hy i j => ?_⟩
  · obtain ⟨p₀⟩ := (inferInstance :
      Nonempty (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))
    exact lt_of_lt_of_le (hCij_pos p₀.1 p₀.2)
      (Finset.le_sup' (fun p => Cij p.1 p.2) (Finset.mem_univ p₀))
  · refine (hCij i j y hy).trans ?_
    refine mul_le_mul_of_nonneg_right ?_
      (InverseGram.chartGramJetDiffSeminormSum_nonneg (I := I) (M := M) (N + 2) g₁ g₂ α _ y)
    exact Finset.le_sup' (fun p => Cij p.1 p.2) (Finset.mem_univ (i, j))




end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart

end

end

open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasChartJetLip_chartDeTurckRicciRHS
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i k : Fin (Module.finrank ℝ E)) :
    HasChartJetLip g₁ g₂ α K
      (fun g => fun z => chartDeTurckRicciRHS (I := I) g g_bg α i k z) 2 := by
  have hcontRic := hasChartJetContDiff_chartRicciTensor (I := I) (M := M) g₁ g₂ α hK hKsub i k
  have hcontLie := hasChartJetContDiff_chartLieDeTurckComp (I := I) (M := M) g₁ g₂ g_bg α hK hKsub i k
  have hRic := HasChartJetLip.const_smul hKsub hcontRic
    (hasChartJetLip_chartRicciTensor (I := I) (M := M) g₁ g₂ α hK hKsub i k) (-2 : ℝ)
  have hLie := hasChartJetLip_chartLieDeTurckComp (I := I) (M := M) g₁ g₂ g_bg α hK hKsub i k
  have hcontRic' := HasChartJetContDiff.const_smul hcontRic (-2 : ℝ)
  have hAdd := HasChartJetLip.add hKsub hcontRic' hcontLie hRic hLie
  have hmax : max 2 2 = 2 := by norm_num
  rw [hmax] at hAdd
  refine hAdd.congr ?_
  intro g
  funext z
  rw [chartDeTurckRicciRHS_def]

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem chartDeTurckRicciRHS_realize_seminorm_le_chartComponentJetSeminormSum
    (g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g_bg 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g_bg (ccTensorBilinSymm (I := I) g_bg T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g_bg (ccTensorBilinSymm (I := I) g_bg T') δ')
    (α : M) {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target)
    (i k : Fin (Module.finrank ℝ E)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K,
      iteratedFDerivSeminorm N
          (fun z => chartDeTurckRicciRHS (I := I)
              (tensorSectionRealizeMetric (I := I) g_bg T hδ_lt hδ) g_bg α i k z -
            chartDeTurckRicciRHS (I := I)
              (tensorSectionRealizeMetric (I := I) g_bg T' hδ'_lt hδ') g_bg α i k z)
          (interior (extChartAt I α).target) y ≤
        C * chartComponentJetSeminormSum (I := I) (M := M) g_bg (T - T') α (N + 2) y := by
  classical
  set g₁ := tensorSectionRealizeMetric (I := I) g_bg T hδ_lt hδ with hg₁_def
  set g₂ := tensorSectionRealizeMetric (I := I) g_bg T' hδ'_lt hδ' with hg₂_def
  obtain ⟨C, hC_pos, hC⟩ :=
    HasChartJetLip.seminorm_le
      (hasChartJetLip_chartDeTurckRicciRHS (I := I) (M := M) g₁ g₂ g_bg α hK hKsub i k) N
  refine ⟨C * ((Module.finrank ℝ E) : ℝ), by positivity, fun y hy => ?_⟩
  have hyint : y ∈ interior (extChartAt I α).target := hKsub hy
  refine (hC y hy).trans ?_
  have hgram := chartGramJetDiffSeminormSum_realize_le_chartComponentJetSeminormSum (I := I) (M := M)
    g_bg T T' hδ_lt hδ hδ'_lt hδ' α (N + 2) hyint
  rw [hg₁_def, hg₂_def]
  calc C * InverseGram.chartGramJetDiffSeminormSum (I := I) (M := M) (N + 2) g₁ g₂ α
        (interior (extChartAt I α).target) y
      ≤ C * (((Module.finrank ℝ E) : ℝ) *
          chartComponentJetSeminormSum (I := I) (M := M) g_bg (T - T') α (N + 2) y) :=
        mul_le_mul_of_nonneg_left hgram hC_pos.le
    _ = (C * ((Module.finrank ℝ E) : ℝ)) *
          chartComponentJetSeminormSum (I := I) (M := M) g_bg (T - T') α (N + 2) y := by ring

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart
