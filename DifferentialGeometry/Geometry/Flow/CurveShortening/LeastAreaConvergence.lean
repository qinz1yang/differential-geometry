module

public import Mathlib.Topology.Sequences
public import DifferentialGeometry.Geometry.Flow.CurveShortening.LoopFamilyContinuity

public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem deriv_embeddedLoopFamily_eq_fderivWithin {N : ℕ}
    (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M) {J : Set ℝ}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    deriv (fun s : ℝ => e.map (γ t (s : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) x =
      fderivWithin ℝ (fun p : ℝ × ℝ => e.map (γ p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
        (univ ×ˢ J) (x, t) (1, 0) := by
  have hG : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => e.map (γ p.2 (p.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) (univ ×ˢ J) :=
    contMDiffOn_iff_contDiffOn.mp
      ((e.smooth.contMDiffOn (s := univ)).comp hγ fun p _ => mem_univ _)
  have hd := ((hG.contDiffWithinAt (x := (x, t)) ⟨mem_univ x, ht⟩).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have hι : HasDerivWithinAt (fun s : ℝ => (s, t)) (1, 0) univ x :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t).hasDerivAt.hasDerivWithinAt
  exact (hd.comp_hasDerivWithinAt (t := (univ : Set ℝ) ×ˢ J) x hι
    (fun s (_ : s ∈ (univ : Set ℝ)) => ⟨mem_univ _, ht⟩)).hasDerivAt univ_mem |>.deriv

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [CompactSpace M]

theorem uniform_loopFamilyLeastArea_of_uniform_c1
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D g)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.carrier) {N : ℕ}
    (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M) (γseq : ℕ → ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hγseq : ∀ j, (curveOfLoopFamily (γseq j)).SmoothOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t))
    (hctrseq : ∀ j t, t ∈ Icc a b → IsContractibleLoop (γseq j t))
    (hconv : ∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ m : ℕ, m ≤ 1 →
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
        ‖iteratedFDerivWithin ℝ m
            (fun q : ℝ × ℝ => e.map (γseq j q.2 (q.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
            (univ ×ˢ Icc a b) p -
          iteratedFDerivWithin ℝ m
            (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
            (univ ×ˢ Icc a b) p‖ < ε) :
    ∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
      |AreaEvolution.Basic.loopFamilyLeastArea g (γseq j) t - AreaEvolution.Basic.loopFamilyLeastArea g γ t| < ε := by
  classical
  let _ : Nonempty M := ⟨γ a 0⟩
  obtain ⟨Γ, hΓ, hΓeq⟩ := exists_continuousOn_contractibleRegularLoop_family γ hγ hctr
  choose Γseq hΓseq hΓseqeq using fun j =>
    exists_continuousOn_contractibleRegularLoop_family (γseq j) (hγseq j) (hctrseq j)
  have hjets : ∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
      dist (DifferentialGeometry.Topology.LoopSpace.embeddingFirstJet e (Γseq j t).1)
        (DifferentialGeometry.Topology.LoopSpace.embeddingFirstJet e (Γ t).1) < ε := by
    intro ε hε
    obtain ⟨j₀, hj₀⟩ := hconv ε hε
    refine ⟨j₀, fun j hj t ht => (ContinuousMap.dist_lt_iff hε).mpr ?_⟩
    intro x
    change dist
      (e.map ((Γseq j t).1.toContinuousLoop (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)),
        deriv (e.map ∘ DifferentialGeometry.Topology.LoopSpace.loopLift (Γseq j t).1.toContinuousLoop) x.1)
      (e.map ((Γ t).1.toContinuousLoop (x.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)),
        deriv (e.map ∘ DifferentialGeometry.Topology.LoopSpace.loopLift (Γ t).1.toContinuousLoop) x.1) < ε
    rw [hΓseqeq j t ht, hΓeq t ht, Prod.dist_eq, max_lt_iff]
    constructor
    · have hv := hj₀ j hj 0 (by omega) (x.1, t) ⟨x.2, ht⟩
      simpa only [← dist_eq_norm, dist_iteratedFDerivWithin_zero] using hv
    · change dist (deriv (fun s : ℝ => e.map (γseq j t (s : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) x.1)
        (deriv (fun s : ℝ => e.map (γ t (s : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) x.1) < ε
      rw [deriv_embeddedLoopFamily_eq_fderivWithin e (γseq j) (hγseq j) x.1 t ht,
        deriv_embeddedLoopFamily_eq_fderivWithin e γ hγ x.1 t ht]
      have hu : UniqueDiffWithinAt ℝ ((univ : Set ℝ) ×ˢ Icc a b) (x.1, t) :=
        (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)) (x.1, t) ⟨mem_univ _, ht⟩
      have hd := hj₀ j hj 1 le_rfl (x.1, t) ⟨x.2, ht⟩
      rw [← dist_eq_norm, dist_iteratedFDerivWithin_one _ _ hu hu, dist_eq_norm] at hd
      refine lt_of_le_of_lt ?_ hd
      rw [dist_eq_norm, ← sub_apply]
      simpa using (ContinuousLinearMap.le_opNorm
        (fderivWithin ℝ
          (fun q : ℝ × ℝ => e.map (γseq j q.2 (q.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
          (univ ×ˢ Icc a b) (x.1, t) -
        fderivWithin ℝ
          (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
          (univ ×ˢ Icc a b) (x.1, t)) (1, 0))
  obtain harea := MinimalSurface.Width.uniform_regularLeastArea_of_uniform_embeddingFirstJet
    D g hg hreg e Γ Γseq hΓ hjets
  intro ε hε
  obtain ⟨j₀, hj₀⟩ := harea ε hε
  refine ⟨j₀, fun j hj t ht => ?_⟩
  simpa only [DifferentialGeometry.Geometry.Measure.Area.regularLeastArea, DifferentialGeometry.Geometry.Measure.Area.leastArea, hΓseqeq j t ht, hΓeq t ht,
    AreaEvolution.Basic.loopFamilyLeastArea] using hj₀ j hj t ht

end DifferentialGeometry.Geometry.Flow.CurveShortening

end
