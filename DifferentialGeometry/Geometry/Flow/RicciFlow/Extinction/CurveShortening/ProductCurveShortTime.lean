module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurveShortTime
public import DifferentialGeometry.Geometry.Flow.CurveShortening.ProductSolutionCorrespondence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.TerminalSolutionExtension

open DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}



def TerminalClosure [T2Space M]
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) : Prop :=
  ∀ (T : ℝ), a < T → T ≤ b → ∀ (c : ProductCurve M) (K : ℝ), 0 ≤ K →
    c.IsSolutionOn (I := I) B.family.metric lambda (Ico a T) →
    (∀ x t, t ∈ Ico a T → c.curvature (I := I) B.family.metric lambda x t ≤ K) →
    ∃ closed : ProductCurve M,
      closed.IsSolutionOn (I := I) B.family.metric lambda (Icc a T) ∧
      ∀ z t, t ∈ Ico a T → closed.map z t = c.map z t

def Extension [T2Space M]
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) : Prop :=
  ∀ (T : ℝ), a < T → T < b → ∀ (c : ProductCurve M) (K : ℝ), 0 ≤ K →
    c.IsSolutionOn (I := I) B.family.metric lambda (Ico a T) →
    (∀ x t, t ∈ Ico a T → c.curvature (I := I) B.family.metric lambda x t ≤ K) →
    ∃ τ > 0, T + τ ≤ b ∧ ∃ extended : ProductCurve M,
      extended.IsSolutionOn (I := I) B.family.metric lambda (Icc a (T + τ)) ∧
      ∀ z t, t ∈ Ico a T → extended.map z t = c.map z t

def Continuation [T2Space M]
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) : Prop :=
  ∀ (T : ℝ), a < T → T ≤ b → ∀ (c : ProductCurve M) (K : ℝ), 0 ≤ K →
    c.IsSolutionOn (I := I) B.family.metric lambda (Ico a T) →
    (∀ x t, t ∈ Ico a T → c.curvature (I := I) B.family.metric lambda x t ≤ K) →
    (∃ closed : ProductCurve M,
        closed.IsSolutionOn (I := I) B.family.metric lambda (Icc a T) ∧
        ∀ z t, t ∈ Ico a T → closed.map z t = c.map z t) ∧
      (T < b → ∃ τ > 0, T + τ ≤ b ∧ ∃ extended : ProductCurve M,
        extended.IsSolutionOn (I := I) B.family.metric lambda (Icc a (T + τ)) ∧
        ∀ z t, t ∈ Ico a T → extended.map z t = c.map z t)

theorem continuation_iff_terminalClosure_and_extension [T2Space M]
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) :
    Continuation B lambda ↔ TerminalClosure B lambda ∧ Extension B lambda := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro T haT hTb c K hK hc hcurv
      exact (h T haT hTb c K hK hc hcurv).1
    · intro T haT hTb c K hK hc hcurv
      exact (h T haT hTb.le c K hK hc hcurv).2 hTb
  · rintro ⟨hclose, hext⟩ T haT hTb c K hK hc hcurv
    exact ⟨hclose T haT hTb c K hK hc hcurv,
      fun hlt => hext T haT hlt c K hK hc hcurv⟩

theorem terminalClosure_of_quotient (A : QuotientProductAtlas I M)
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ∀ (Bhat : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) D a b),
      Bhat.family.metric =
        (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) →
      TerminalClosure B lambda := by
  let := A.charts
  let := A.smoothManifold
  intro Bhat hBhat T haT hTb c K hK hc hcurv
  have H := RicciFlow.Extinction.CurveShortening.curveShorteningTerminalClosure_of_ricciBackground Bhat
  have hU : (c.unitTangent B.family.metric lambda).SmoothOn (I := I) (Ico a T) :=
    c.field_smoothOn_unitTangent (I := I) B.family.metric lambda hlambda hc.smooth hc.immersed
  have hmap : c.map.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
      (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) (Ico a T) :=
    c.map_isSolutionOn_of_interval_of_isSolutionOn (I := I) A B.family.metric lambda hlambda
      haT (Or.inl rfl) hc
  have hcurvMap : ∀ x t, t ∈ Ico a T →
      c.map.curvature (I := I.prod 𝓘(ℝ, ℝ))
        (fun s => quotientProductMetric A (B.family.metric s) lambda hlambda) x t ≤ K :=
    fun x t ht => by
      rw [c.map_curvature_eq (I := I) A B.family.metric lambda hlambda hc.smooth hU x t ht]
      exact hcurv x t ht
  obtain ⟨closed, hsol, hagr⟩ := H T haT hTb c.map K hK (by rw [hBhat]; exact hmap)
    (fun x t ht => by rw [hBhat]; exact hcurvMap x t ht)
  obtain ⟨ĉ, hĉsol, hĉmap⟩ := product_solution_lift (I := I) (M := M) A
    (fun t => B.family.metric t) lambda hlambda closed haT (Icc a T) (Or.inr rfl)
    (by rw [← hBhat]; exact hsol)
  exact ⟨ĉ, hĉsol, fun z t ht =>
    (hĉmap z t ⟨ht.1, ht.2.le⟩).trans (hagr z t ht)⟩

theorem extension_of_quotient (A : QuotientProductAtlas I M)
    [T2Space M] [I.Boundaryless]
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ∀ (Bhat : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) D a b),
      Bhat.family.metric =
        (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) →
      RicciFlow.Extinction.CurveShortening.curveShorteningExtension (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) Bhat →
      Extension B lambda := by
  let := A.charts
  let := A.smoothManifold
  intro Bhat hBhat H T haT hTb c K hK hc hcurv
  have hU : (c.unitTangent B.family.metric lambda).SmoothOn (I := I) (Ico a T) :=
    c.field_smoothOn_unitTangent (I := I) B.family.metric lambda hlambda hc.smooth hc.immersed
  have hmap : c.map.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
      (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) (Ico a T) :=
    c.map_isSolutionOn_of_interval_of_isSolutionOn (I := I) A B.family.metric lambda hlambda
      haT (Or.inl rfl) hc
  have hcurvMap : ∀ x t, t ∈ Ico a T →
      c.map.curvature (I := I.prod 𝓘(ℝ, ℝ))
        (fun s => quotientProductMetric A (B.family.metric s) lambda hlambda) x t ≤ K :=
    fun x t ht => by
      rw [c.map_curvature_eq (I := I) A B.family.metric lambda hlambda hc.smooth hU x t ht]
      exact hcurv x t ht
  obtain ⟨τ, hτ, hτb, extended, hsol, hagr⟩ := H T haT hTb c.map K hK
    (by rw [hBhat]; exact hmap) (fun x t ht => by rw [hBhat]; exact hcurvMap x t ht)
  have hsu : a < T + τ := by linarith
  obtain ⟨ê, hêsol, hêmap⟩ := product_solution_lift (I := I) (M := M) A
    (fun t => B.family.metric t) lambda hlambda extended hsu (Icc a (T + τ)) (Or.inr rfl)
    (by rw [← hBhat]; exact hsol)
  exact ⟨τ, hτ, hτb, ê, hêsol, fun z t ht =>
    (hêmap z t ⟨ht.1, by linarith [ht.2, hτ]⟩).trans (hagr z t ht)⟩

theorem continuation_of_quotient (A : QuotientProductAtlas I M)
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ∀ (Bhat : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) D a b),
      Bhat.family.metric =
        (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) →
      RicciFlow.Extinction.CurveShortening.curveShorteningContinuation (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) Bhat →
      Continuation B lambda := by
  let := A.charts
  let := A.smoothManifold
  intro Bhat hBhat H
  have hsplit := (RicciFlow.Extinction.CurveShortening.curveShorteningContinuation_iff_terminalClosure_and_extension
    (I := I.prod 𝓘(ℝ, ℝ)) (M := M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) Bhat).mp H
  exact (continuation_iff_terminalClosure_and_extension
      (I := I) (M := M) B lambda).mpr
    ⟨terminalClosure_of_quotient (I := I) (M := M) A B lambda hlambda Bhat hBhat,
      extension_of_quotient (I := I) (M := M) A B lambda hlambda Bhat hBhat hsplit.2⟩





variable [IsEmpty M]

theorem terminalClosure_of_isEmpty [T2Space M]
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) :
    TerminalClosure B lambda := by
  intro T haT hTb c
  exact ((isEmpty_of_isEmpty : IsEmpty (ProductCurve M)).false c).elim

theorem extension_of_isEmpty [T2Space M]
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) :
    Extension B lambda := by
  intro T haT hTb c
  exact ((isEmpty_of_isEmpty : IsEmpty (ProductCurve M)).false c).elim

theorem continuation_of_isEmpty [T2Space M]
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) :
    Continuation B lambda := by
  intro T haT hTb c
  exact ((isEmpty_of_isEmpty : IsEmpty (ProductCurve M)).false c).elim



end DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve
