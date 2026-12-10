module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic
public import DifferentialGeometry.Analysis.Calculus.RightSlope

public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  [hNonempty : Nonempty M] [SigmaCompactSpace M]
  {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] hBoundary hT2 hCompact
  hNonempty [SigmaCompactSpace M] in
theorem continuousOn_deriv_embeddedLoopFamily {N : ℕ}
    (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) J) :
    ContinuousOn
      (fun p : ℝ × ℝ => deriv (fun s : ℝ => e.map (γ p.2 (s : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) p.1)
      (univ ×ˢ J) := by
  have hJ' : UniqueDiffOn ℝ J := hJ
  let Ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin N) := fun q =>
    e.map (γ q.1 (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
  have hγ' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ p.2 ((p.1 : ℝ) : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
      (univ ×ˢ J) := hγ
  have hswapCD : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun q : ℝ × ℝ => (q.2, q.1)) (J ×ˢ univ) := by
    rw [contMDiffOn_iff_contDiffOn]
    fun_prop
  have hγswap : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ => γ q.1 (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (J ×ˢ univ) :=
    hγ'.comp hswapCD (fun q hq => ⟨mem_univ _, hq.1⟩)
  have hΨmd : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
      Ψ (J ×ˢ univ) :=
    (e.smooth.contMDiffOn (s := univ)).comp hγswap (fun q _ => mem_univ _)
  have hΨ : ContDiffOn ℝ ∞ Ψ (J ×ˢ univ) :=
    contMDiffOn_iff_contDiffOn.mp hΨmd
  have hderiv : ContinuousOn
      (fun q : ℝ × ℝ => derivWithin (fun τ : ℝ => Ψ (q.1, τ)) univ q.2)
      (J ×ˢ univ) := by
    intro z hz
    have hcd := DifferentialGeometry.Analysis.contDiffWithinAt_derivWithin_snd (Φ := Ψ) (U := J)
      (J := univ) (z := z) (m := 0) (n := ∞) uniqueDiffOn_univ hz
      (hΨ.contDiffWithinAt hz) (by simp)
    exact hcd.continuousWithinAt
  have hswap : Continuous (fun p : ℝ × ℝ => (p.2, p.1)) :=
    continuous_snd.prodMk continuous_fst
  have hswapCO : ContinuousOn (fun p : ℝ × ℝ => (p.2, p.1))
      (univ ×ˢ J) := hswap.continuousOn
  have hcomp := hderiv.comp hswapCO
    (fun p hp => ⟨hp.2, Set.mem_univ _⟩)
  simpa [Function.comp_def, derivWithin_univ, Ψ] using hcomp

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem exists_continuousOn_contractibleRegularLoop_family
    (γ : ℝ → ContinuousFreeLoop M) {a b : ℝ}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t)) :
    ∃ Γ : ℝ → DifferentialGeometry.Topology.LoopSpace.ContractibleRegularLoop (I := I) (Q := M),
      ContinuousOn Γ (Icc a b) ∧ ∀ t ∈ Icc a b, (Γ t).1.toContinuousLoop = γ t := by
  classical
  let Γ : ℝ → DifferentialGeometry.Topology.LoopSpace.ContractibleRegularLoop (I := I) (Q := M) := fun t =>
    if ht : t ∈ Icc a b then ⟨AreaEvolution.Basic.regularLoopSlice γ hγ t ht, hctr t ht⟩
    else DifferentialGeometry.Topology.LoopSpace.constantContractibleRegularLoop (I := I) (Q := M)
      (Classical.choice (inferInstance : Nonempty M))
  refine ⟨Γ, ?_, ?_⟩
  · by_cases hab : a < b
    · obtain ⟨N, ⟨e⟩⟩ := DifferentialGeometry.Topology.LoopSpace.smoothLoopEmbedding_exists (I := I) (Q := M)
      have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
      have hreindex : Continuous (fun p : ↥(Icc a b) × ℝ => (p.2, p.1.1)) := by fun_prop
      have hmem : ∀ p : ↥(Icc a b) × ℝ, (p.2, p.1.1) ∈ (univ : Set ℝ) ×ˢ Icc a b :=
        fun p => ⟨mem_univ _, p.1.2⟩
      have hGc : ContinuousOn
          (fun p : ℝ × ℝ => e.map (γ p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
          (univ ×ˢ Icc a b) :=
        ((e.smooth.contMDiffOn (s := univ)).comp hγ fun p _ => mem_univ _).continuousOn
      have hvalℝ : Continuous
          (fun p : ↥(Icc a b) × ℝ => e.map (γ p.1.1 (p.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) :=
        hGc.comp_continuous hreindex hmem
      have hval : Continuous
          (fun p : ↥(Icc a b) × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => e.map (γ p.1.1 p.2)) :=
        (IsOpenQuotientMap.id.prodMap
          (QuotientAddGroup.isOpenQuotientMap_mk)).continuous_comp_iff.mp hvalℝ
      have hder : Continuous (fun p : ↥(Icc a b) × ℝ =>
          deriv (fun t : ℝ => e.map (γ p.1.1 (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) p.2) :=
        (continuousOn_deriv_embeddedLoopFamily (I := I) (M := M) e γ huniq hγ).comp_continuous
          hreindex hmem
      have hslice : Continuous (fun τ : ↥(Icc a b) => AreaEvolution.Basic.regularLoopSlice γ hγ τ.1 τ.2) :=
        (DifferentialGeometry.Topology.LoopSpace.continuous_regularLoop_iff (I := I) (Q := M) e _).mpr ⟨hval, hder⟩
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hslice.subtype_mk (fun τ => hctr τ.1 τ.2)).congr fun τ => by
        simp only [Γ, Set.domRestrict_apply, dite_eq_left τ.2]
    · rw [not_lt] at hab
      refine (continuousOn_singleton Γ a).mono fun x hx => ?_
      simp only [mem_singleton_iff]
      linarith [hx.1, hx.2, hab]
  · intro t ht
    simp only [Γ, dite_eq_left ht]
    rfl

end DifferentialGeometry.Geometry.Flow.CurveShortening
