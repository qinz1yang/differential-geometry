module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Convergence
public import DifferentialGeometry.Analysis.Order.DiagonalSubsequence

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold TopologicalSpace
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedFlowSeq (I := I)}
variable {P : PointedRiemannianManifold (I := I)}
variable {subseq : Nat → Nat}
variable (Φ : PointedCGHMaps (I := I) X P subseq)

structure BumpMetricConvergence
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (ρ : Nat → Nat)
    (gInf : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real → SmoothRiemannianMetric I P.M)
    (β ψ : Real) : Prop where
  convergence : letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    ∀ K : Set P.M, IsCompact K → ∀ p : Nat, ∀ ε : Real, 0 < ε →
      ∃ k₀ : Nat, ∀ k : Nat, k₀ ≤ k → ∀ t, t ∈ Set.Icc β ψ →
        metricDerivNormSupOn (I := I) K p
          (gSeqExt (I := I) Φ R bf hsrc htgt (ρ k) t) (gInf t) R < ε
  convergencePt : letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    ∀ K : Set P.M, IsCompact K → ∀ p : Nat, ∀ ε : Real, 0 < ε →
      ∃ k₀ : Nat, ∀ k : Nat, k₀ ≤ k → ∀ t, t ∈ Set.Icc β ψ →
        ∀ a : Nat, a ≤ p → ∀ x, x ∈ K →
          metricDerivNorm (I := I) a
            (gSeqExt (I := I) Φ R bf hsrc htgt (ρ k) t) (gInf t) R x < ε

namespace BumpMetricConvergence

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem comp
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    {ρ : Nat → Nat}
    {gInf : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real → SmoothRiemannianMetric I P.M}
    {β ψ : Real}
    (h : BumpMetricConvergence (I := I) Φ R bf hsrc htgt ρ gInf β ψ)
    (η : Nat → Nat) (hη : StrictMono η) :
    BumpMetricConvergence (I := I) Φ R bf hsrc htgt (ρ ∘ η) gInf β ψ := by
  refine ⟨?_, ?_⟩
  · intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := h.convergence K hK p ε hε
    refine ⟨k₀, fun k hk t ht => ?_⟩
    simpa only [Function.comp_apply] using
      hk₀ (η k) (hk.trans (hη.id_le k)) t ht
  · intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := h.convergencePt K hK p ε hε
    refine ⟨k₀, fun k hk t ht a ha x hx => ?_⟩
    simpa only [Function.comp_apply] using
      hk₀ (η k) (hk.trans (hη.id_le k)) t ht a ha x hx

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem of_compSubseq
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    (ρ : Nat -> Nat) (hρ : StrictMono ρ) {τ : Nat -> Nat}
    {gInf : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real -> SmoothRiemannianMetric I P.M}
    {β ψ : Real}
    (h : BumpMetricConvergence (I := I) (Φ.compSubseq ρ hρ) R
      (BumpFamily.compSubseq (I := I) Φ bf ρ hρ)
      (SourceIsSigmaCompact.compSubseq (I := I) Φ hsrc ρ hρ)
      (TargetIsSigmaCompact.compSubseq (I := I) Φ htgt ρ hρ) τ gInf β ψ) :
    BumpMetricConvergence (I := I) Φ R bf hsrc htgt (ρ ∘ τ) gInf β ψ := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  refine ⟨?_, ?_⟩
  · intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := h.convergence K hK p ε hε
    refine ⟨k₀, fun k hk t ht => ?_⟩
    change metricDerivNormSupOn (I := I) K p
      (gSeqExt (I := I) Φ R bf hsrc htgt (ρ (τ k)) t) (gInf t) R < ε
    rw [← gSeqExt_compSubseq (I := I) (Φ := Φ) R bf hsrc htgt ρ hρ]
    exact hk₀ k hk t ht
  · intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := h.convergencePt K hK p ε hε
    refine ⟨k₀, fun k hk t ht a ha x hx => ?_⟩
    change metricDerivNorm (I := I) a
      (gSeqExt (I := I) Φ R bf hsrc htgt (ρ (τ k)) t) (gInf t) R x < ε
    rw [← gSeqExt_compSubseq (I := I) (Φ := Φ) R bf hsrc htgt ρ hρ]
    exact hk₀ k hk t ht a ha x hx

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem of_tail
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    {ρ : Nat → Nat}
    {gInf : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real → SmoothRiemannianMetric I P.M}
    {β ψ : Real} (m : Nat)
    (h : BumpMetricConvergence (I := I) Φ R bf hsrc htgt
      (fun k => ρ (k + m)) gInf β ψ) :
    BumpMetricConvergence (I := I) Φ R bf hsrc htgt ρ gInf β ψ := by
  refine ⟨?_, ?_⟩
  · intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := h.convergence K hK p ε hε
    refine ⟨k₀ + m, fun k hk t ht => ?_⟩
    have hval := hk₀ (k - m) (by omega) t ht
    simpa only [Nat.sub_add_cancel (show m ≤ k by omega)] using hval
  · intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := h.convergencePt K hK p ε hε
    refine ⟨k₀ + m, fun k hk t ht a ha x hx => ?_⟩
    have hval := hk₀ (k - m) (by omega) t ht a ha x hx
    simpa only [Nat.sub_add_cancel (show m ≤ k by omega)] using hval

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem mono
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    {ρ : Nat → Nat}
    {gInf : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real → SmoothRiemannianMetric I P.M}
    {β ψ c d : Real}
    (h : BumpMetricConvergence (I := I) Φ R bf hsrc htgt ρ gInf β ψ)
    (hsub : Set.Icc c d ⊆ Set.Icc β ψ) :
    BumpMetricConvergence (I := I) Φ R bf hsrc htgt ρ gInf c d := by
  refine ⟨?_, ?_⟩
  · intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := h.convergence K hK p ε hε
    exact ⟨k₀, fun k hk t ht => hk₀ k hk t (hsub ht)⟩
  · intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := h.convergencePt K hK p ε hε
    exact ⟨k₀, fun k hk t ht => hk₀ k hk t (hsub ht)⟩

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
protected theorem congr
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    {ρ : Nat → Nat}
    {A B : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real → SmoothRiemannianMetric I P.M}
    {β ψ : Real}
    (h : BumpMetricConvergence (I := I) Φ R bf hsrc htgt ρ A β ψ)
    (hAB : ∀ t, t ∈ Set.Icc β ψ → A t = B t) :
    BumpMetricConvergence (I := I) Φ R bf hsrc htgt ρ B β ψ := by
  refine ⟨?_, ?_⟩
  · intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := h.convergence K hK p ε hε
    refine ⟨k₀, fun k hk t ht => ?_⟩
    simpa only [← hAB t ht] using hk₀ k hk t ht
  · intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := h.convergencePt K hK p ε hε
    refine ⟨k₀, fun k hk t ht a ha x hx => ?_⟩
    simpa only [← hAB t ht] using hk₀ k hk t ht a ha x hx

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem unique
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    {ρ : Nat → Nat}
    {A B : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real → SmoothRiemannianMetric I P.M}
    {β₁ ψ₁ β₂ ψ₂ t : Real}
    (hA : BumpMetricConvergence (I := I) Φ R bf hsrc htgt ρ A β₁ ψ₁)
    (hB : BumpMetricConvergence (I := I) Φ R bf hsrc htgt ρ B β₂ ψ₂)
    (htA : t ∈ Set.Icc β₁ ψ₁) (htB : t ∈ Set.Icc β₂ ψ₂) :
    A t = B t := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  refine metricCInf_unique (I := I)
    (fun k => gSeqExt (I := I) Φ R bf hsrc htgt (ρ k) t) (A t) (B t) R R ?_ ?_
  · intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := hA.convergence K hK p ε hε
    exact ⟨k₀, fun k hk => hk₀ k hk t htA⟩
  · intro K hK p ε hε
    obtain ⟨k₀, hk₀⟩ := hB.convergence K hK p ε hε
    exact ⟨k₀, fun k hk => hk₀ k hk t htB⟩

end BumpMetricConvergence

namespace FlowMetricConvergenceData

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem bump_convergence
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    {β ψ : Real} (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc htgt β ψ) :
    BumpMetricConvergence (I := I) Φ R bf hsrc htgt co.φ co.gInf β ψ :=
  ⟨co.convergence, co.convergencePt⟩

end FlowMetricConvergenceData

structure OpenMetricConvergenceData
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (a b t₀ : Real) where
  φ : Nat → Nat
  strictMono : StrictMono φ
  gInf : letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    Real → SmoothRiemannianMetric I P.M
  convergenceOn : ∀ n : Nat,
    BumpMetricConvergence (I := I) Φ R bf hsrc htgt φ gInf
      (RealTimeInterval.openWindowLeft a t₀ n)
      (RealTimeInterval.openWindowRight b t₀ n)

namespace OpenMetricConvergenceData

noncomputable def atWindow
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    {a b t₀ : Real}
    (co : OpenMetricConvergenceData (I := I) Φ R bf hsrc htgt a b t₀) (n : Nat) :
    FlowMetricConvergenceData (I := I) Φ R bf hsrc htgt
      (RealTimeInterval.openWindowLeft a t₀ n)
      (RealTimeInterval.openWindowRight b t₀ n) where
  φ := co.φ
  strictMono := co.strictMono
  gInf := co.gInf
  convergence := (co.convergenceOn n).convergence
  convergencePt := (co.convergenceOn n).convergencePt

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem convergence_Icc
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    {a b t₀ c d : Real}
    (co : OpenMetricConvergenceData (I := I) Φ R bf hsrc htgt a b t₀)
    (ht₀ : t₀ ∈ Set.Ioo a b) (hcd : Set.Icc c d ⊆ Set.Ioo a b) :
    BumpMetricConvergence (I := I) Φ R bf hsrc htgt co.φ co.gInf c d := by
  obtain ⟨n, hn⟩ := RealTimeInterval.exists_window_superset ht₀ hcd
  exact BumpMetricConvergence.mono (Φ := Φ) (co.convergenceOn n) hn

end OpenMetricConvergenceData

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem nonempty_openMetricConvergenceData
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    {a b t₀ : Real} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hrefine : ∀ n : Nat, ∀ ρ : Nat → Nat, StrictMono ρ →
      ∃ τ : Nat → Nat, StrictMono τ ∧
        ∃ gN : letI : TopologicalSpace P.M := P.topology
          letI : ChartedSpace H P.M := P.charted
          letI : IsManifold I ∞ P.M := P.smooth
          Real → SmoothRiemannianMetric I P.M,
          BumpMetricConvergence (I := I) Φ R bf hsrc htgt (ρ ∘ τ) gN
            (RealTimeInterval.openWindowLeft a t₀ n)
            (RealTimeInterval.openWindowRight b t₀ n)) :
    Nonempty (OpenMetricConvergenceData (I := I) Φ R bf hsrc htgt a b t₀) := by
  classical
  let Pwin : Nat → (Nat → Nat) → Prop := fun n ρ =>
    ∃ gN : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real → SmoothRiemannianMetric I P.M,
      BumpMetricConvergence (I := I) Φ R bf hsrc htgt ρ gN
        (RealTimeInterval.openWindowLeft a t₀ n)
        (RealTimeInterval.openWindowRight b t₀ n)
  obtain ⟨φ, hφ, hPφ⟩ := DifferentialGeometry.Analysis.Order.exists_strictMono_forall Pwin
    (fun n ρ hρ => by
      obtain ⟨τ, hτ, gN, hgN⟩ := hrefine n ρ hρ
      exact ⟨τ, hτ, gN, hgN⟩)
    (fun _n _ρ τ hτ hP => by
      obtain ⟨gN, hgN⟩ := hP
      exact ⟨gN, BumpMetricConvergence.comp (Φ := Φ) hgN τ hτ⟩)
    (fun _n ρ m hP => by
      obtain ⟨gN, hgN⟩ := hP
      exact ⟨gN, BumpMetricConvergence.of_tail (Φ := Φ) m hgN⟩)
  choose gN hgN using hPφ
  let idx : Real → Nat := fun t =>
    if ht : t ∈ Set.Ioo a b then
      Classical.choose (RealTimeInterval.mem_openWindow (t₀ := t₀) ht)
    else 0
  have hidx : ∀ {t : Real}, t ∈ Set.Ioo a b →
      t ∈ RealTimeInterval.openWindow a b t₀ (idx t) := by
    intro t ht
    dsimp only [idx]
    rw [dite_eq_left ht]
    exact Classical.choose_spec (RealTimeInterval.mem_openWindow (t₀ := t₀) ht)
  let gInf : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      Real → SmoothRiemannianMetric I P.M := fun t =>
    if ht : t ∈ Set.Ioo a b then gN (idx t) t else R
  have hgInf : ∀ n : Nat, ∀ t : Real,
      t ∈ RealTimeInterval.openWindow a b t₀ n → gInf t = gN n t := by
    intro n t ht
    have htOpen : t ∈ Set.Ioo a b := RealTimeInterval.openWindow_subset ht₀ n ht
    have hdef : gInf t = gN (idx t) t := by
      dsimp only [gInf]
      rw [dite_eq_left htOpen]
    rw [hdef]
    exact BumpMetricConvergence.unique (Φ := Φ) (hgN (idx t)) (hgN n) (hidx htOpen) ht
  exact ⟨{
    φ := φ
    strictMono := hφ
    gInf := gInf
    convergenceOn := fun n =>
      BumpMetricConvergence.congr (Φ := Φ) (hgN n) fun t ht => (hgInf n t ht).symm
  }⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_openMetricConvergenceData_of_bounds
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    {a b t₀ : Real} (ht₀ : t₀ ∈ Set.Ioo a b)
    (cLow : Nat -> Real) (hcLow : ∀ n, 0 < cLow n)
    (hbound : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
      ∀ n k : Nat, ∀ t : Real,
        t ∈ RealTimeInterval.openWindow a b t₀ n ->
        ∀ (y : SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
                sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
                sourceDomCharted (I := I) Φ k
            TangentSpace I y),
          cLow n * R.inner (y : P.M) v v <=
            letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
              sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
              sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) :=
              sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ hsrc htgt k t).inner y v v)
    (hcovTail : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold I ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ n q : Nat, ∃ C : Real, ∀ (k : Nat) (t : Real),
        t ∈ RealTimeInterval.openWindow a b t₀ n ->
        ∀ z : P.M, z ∈ bf.grow k ->
          metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ R bf hsrc htgt k t) R z <= C)
    (hlipTail : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold I ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ n p : Nat, ∃ Lt : Real, 0 <= Lt /\
        ∀ (k : Nat) (s t : Real),
          s ∈ RealTimeInterval.openWindow a b t₀ n ->
          t ∈ RealTimeInterval.openWindow a b t₀ n ->
          ∀ q : Nat, q <= p -> ∀ z : P.M, z ∈ bf.grow k ->
            metricDerivNorm (I := I) q
              (gSeqExt (I := I) Φ R bf hsrc htgt k s)
              (gSeqExt (I := I) Φ R bf hsrc htgt k t) R z <=
                Lt * |s - t|)
    (hlipSource : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold I ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ n k : Nat,
        letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
          sourceDomTop (I := I) Φ k
        letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
          sourceDomCharted (I := I) Φ k
        letI : T2Space (SourceDomain (I := I) Φ k) := sourceDomT2 (I := I) Φ k
        letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) :=
          sourceDomSmooth (I := I) Φ k
        letI : SigmaCompactSpace (SourceDomain (I := I) Φ k) :=
          sourceDomSigmaOf (I := I) Φ k (hsrc k)
        letI : SigmaCompactSpace ↥(sourceOpen (I := I) Φ k) :=
          sourceDomSigmaOf (I := I) Φ k (hsrc k)
        letI : T2Space ↥(sourceOpen (I := I) Φ k) := sourceDomT2 (I := I) Φ k
        ∀ C : Set (SourceDomain (I := I) Φ k), IsCompact C -> ∀ p : Nat,
          ∃ Ls : Real, 0 <= Ls /\
            ∀ (s t : Real),
              s ∈ RealTimeInterval.openWindow a b t₀ n ->
              t ∈ RealTimeInterval.openWindow a b t₀ n ->
              ∀ q : Nat, q <= p ->
                ∀ y : SourceDomain (I := I) Φ k, y ∈ C ->
                  metricDerivNorm (I := I) q
                    (sourceMetric (I := I) Φ hsrc htgt k s)
                    (sourceMetric (I := I) Φ hsrc htgt k t)
                    (sourceMetricRestriction (I := I) Φ R k) y <= Ls * |s - t|) :
    Nonempty (OpenMetricConvergenceData (I := I) Φ R bf hsrc htgt a b t₀) := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  refine nonempty_openMetricConvergenceData (Φ := Φ) ht₀ ?_
  intro n ρ hρ
  let bfρ := BumpFamily.compSubseq (I := I) Φ bf ρ hρ
  let hsrcρ := SourceIsSigmaCompact.compSubseq (I := I) Φ hsrc ρ hρ
  let htgtρ := TargetIsSigmaCompact.compSubseq (I := I) Φ htgt ρ hρ
  have hboundρ : ∀ (k : Nat) (t : Real),
      t ∈ RealTimeInterval.openWindow a b t₀ n ->
      ∀ (y : SourceDomain (I := I) (Φ.compSubseq ρ hρ) k)
        (v : letI : TopologicalSpace
              (SourceDomain (I := I) (Φ.compSubseq ρ hρ) k) :=
                sourceDomTop (I := I) (Φ.compSubseq ρ hρ) k
          letI : ChartedSpace H
              (SourceDomain (I := I) (Φ.compSubseq ρ hρ) k) :=
                sourceDomCharted (I := I) (Φ.compSubseq ρ hρ) k
          TangentSpace I y),
        cLow n * R.inner (y : P.M) v v <=
          letI : TopologicalSpace
              (SourceDomain (I := I) (Φ.compSubseq ρ hρ) k) :=
                sourceDomTop (I := I) (Φ.compSubseq ρ hρ) k
          letI : ChartedSpace H
              (SourceDomain (I := I) (Φ.compSubseq ρ hρ) k) :=
                sourceDomCharted (I := I) (Φ.compSubseq ρ hρ) k
          letI : IsManifold I ∞
              (SourceDomain (I := I) (Φ.compSubseq ρ hρ) k) :=
                sourceDomSmooth (I := I) (Φ.compSubseq ρ hρ) k
          (sourceMetric (I := I) (Φ.compSubseq ρ hρ) hsrcρ htgtρ k t).inner y v v := by
    intro k t ht y v
    have hb := hbound n (ρ k) t ht y v
    rw [← sourceMetric_compSubseq (I := I) (Φ := Φ) hsrc htgt ρ hρ k] at hb
    exact hb
  have hcovTailρ : ∀ q : Nat, ∃ C : Real, ∀ (k : Nat) (t : Real),
      t ∈ RealTimeInterval.openWindow a b t₀ n ->
      ∀ z : P.M, z ∈ bfρ.grow k ->
        metricCovDerivNorm (I := I) q
          (gSeqExt (I := I) (Φ.compSubseq ρ hρ) R bfρ hsrcρ htgtρ k t) R z <= C := by
    intro q
    obtain ⟨C, hC⟩ := hcovTail n q
    refine ⟨C, fun k t ht z hz => ?_⟩
    dsimp only [bfρ, hsrcρ, htgtρ]
    rw [gSeqExt_compSubseq]
    exact hC (ρ k) t ht z hz
  have hlipTailρ : ∀ p : Nat, ∃ Lt : Real, 0 <= Lt /\
      ∀ (k : Nat) (s t : Real),
        s ∈ RealTimeInterval.openWindow a b t₀ n ->
        t ∈ RealTimeInterval.openWindow a b t₀ n ->
        ∀ q : Nat, q <= p -> ∀ z : P.M, z ∈ bfρ.grow k ->
          metricDerivNorm (I := I) q
            (gSeqExt (I := I) (Φ.compSubseq ρ hρ) R bfρ hsrcρ htgtρ k s)
            (gSeqExt (I := I) (Φ.compSubseq ρ hρ) R bfρ hsrcρ htgtρ k t) R z <=
              Lt * |s - t| := by
    intro p
    obtain ⟨Lt, hLt0, hLt⟩ := hlipTail n p
    refine ⟨Lt, hLt0, fun k s t hs ht q hq z hz => ?_⟩
    dsimp only [bfρ, hsrcρ, htgtρ]
    rw [gSeqExt_compSubseq, gSeqExt_compSubseq]
    exact hLt (ρ k) s t hs ht q hq z hz
  have hlipSourceρ : ∀ k : Nat,
      letI : TopologicalSpace (SourceDomain (I := I) (Φ.compSubseq ρ hρ) k) :=
        sourceDomTop (I := I) (Φ.compSubseq ρ hρ) k
      letI : ChartedSpace H (SourceDomain (I := I) (Φ.compSubseq ρ hρ) k) :=
        sourceDomCharted (I := I) (Φ.compSubseq ρ hρ) k
      letI : T2Space (SourceDomain (I := I) (Φ.compSubseq ρ hρ) k) :=
        sourceDomT2 (I := I) (Φ.compSubseq ρ hρ) k
      letI : IsManifold I ∞ (SourceDomain (I := I) (Φ.compSubseq ρ hρ) k) :=
        sourceDomSmooth (I := I) (Φ.compSubseq ρ hρ) k
      letI : SigmaCompactSpace (SourceDomain (I := I) (Φ.compSubseq ρ hρ) k) :=
        sourceDomSigmaOf (I := I) (Φ.compSubseq ρ hρ) k (hsrcρ k)
      letI : SigmaCompactSpace ↥(sourceOpen (I := I) (Φ.compSubseq ρ hρ) k) :=
        sourceDomSigmaOf (I := I) (Φ.compSubseq ρ hρ) k (hsrcρ k)
      letI : T2Space ↥(sourceOpen (I := I) (Φ.compSubseq ρ hρ) k) :=
        sourceDomT2 (I := I) (Φ.compSubseq ρ hρ) k
      ∀ C : Set (SourceDomain (I := I) (Φ.compSubseq ρ hρ) k), IsCompact C ->
        ∀ p : Nat, ∃ Ls : Real, 0 <= Ls /\
          ∀ (s t : Real),
            s ∈ RealTimeInterval.openWindow a b t₀ n ->
            t ∈ RealTimeInterval.openWindow a b t₀ n ->
            ∀ q : Nat, q <= p ->
              ∀ y : SourceDomain (I := I) (Φ.compSubseq ρ hρ) k, y ∈ C ->
                metricDerivNorm (I := I) q
                  (sourceMetric (I := I) (Φ.compSubseq ρ hρ) hsrcρ htgtρ k s)
                  (sourceMetric (I := I) (Φ.compSubseq ρ hρ) hsrcρ htgtρ k t)
                  (sourceMetricRestriction (I := I) (Φ.compSubseq ρ hρ) R k) y <=
                    Ls * |s - t| := by
    intro k C hC p
    obtain ⟨Ls, hLs0, hLs⟩ := hlipSource n (ρ k) C hC p
    refine ⟨Ls, hLs0, fun s t hs ht q hq y hy => ?_⟩
    have hst := hLs s t hs ht q hq y hy
    rw [← refRes_compSubseq (I := I) (Φ := Φ) R ρ hρ k] at hst
    exact hst
  have hβψ : RealTimeInterval.openWindowLeft a t₀ n <=
      RealTimeInterval.openWindowRight b t₀ n :=
    (RealTimeInterval.initial_mem_window ht₀ n).1.trans
      (RealTimeInterval.initial_mem_window ht₀ n).2
  let coρ := flowMetricConvergenceData (I := I) (Φ := Φ.compSubseq ρ hρ) R bfρ hsrcρ htgtρ
    (RealTimeInterval.openWindowLeft a t₀ n)
    (RealTimeInterval.openWindowRight b t₀ n) hβψ (cLow n) (hcLow n)
    hboundρ hcovTailρ hlipTailρ hlipSourceρ
  refine ⟨coρ.φ, coρ.strictMono, coρ.gInf, ?_⟩
  exact BumpMetricConvergence.of_compSubseq (Φ := Φ) ρ hρ
    (FlowMetricConvergenceData.bump_convergence (Φ := Φ.compSubseq ρ hρ) coρ)

end CheegerGromovCompactness
end DifferentialGeometry
