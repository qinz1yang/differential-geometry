module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.FiniteTime.Solution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Maximal.Time

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]

structure FlowTo (g0 : SmoothRiemannianMetric I M) (T : Real) where
  time_pos : 0 < T
  S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)
  isSolution : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T time_pos)
  start : S.metric 0 = g0
  joint : ∀ (x0 : M) (i j : Fin (Module.finrank Real E)),
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) ∞
      (fun p : Real × M =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (S.metric p.1) x0 p.2 i j)
      (Ico 0 T ×ˢ (trivializationAt E (TangentSpace I) x0).baseSet)
  pde : ∀ t ∈ Ico 0 T, ∀ x : M, ∀ v w : TangentSpace I x,
    HasDerivWithinAt (fun s : Real => (S.metric s).inner x v w)
      ((-2 : Real) * ricciTensor (I := I) (S.metric t) x v w) (Ici 0) t

private structure FlowCover
    (g0 : SmoothRiemannianMetric I M) (t : Real) where
  T : Real
  flow : FlowTo (I := I) (M := M) g0 T
  lt_end : t < T

omit [SigmaCompactSpace M] in
theorem flow_to_seed (g0 : SmoothRiemannianMetric I M) :
    ∃ T : Real, Nonempty (FlowTo (I := I) (M := M) g0 T) := by
  rcases ricci_flow_short_time_existence (I := I) (M := M) g0 with
    ⟨T, hT, g, hstart, hjoint, hpde⟩
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) :=
    { metric := g }
  have hS : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) :=
    solutionOn_of_joint (I := I) (M := M) hT g hjoint hpde
  refine ⟨T, ⟨⟨hT, S, hS, ?_, ?_, ?_⟩⟩⟩
  · simpa [S] using hstart
  · simpa [S] using hjoint
  · simpa [S] using hpde

omit [SigmaCompactSpace M] in
theorem flow_to_agree
    {g0 : SmoothRiemannianMetric I M} {T U : Real}
    (P : FlowTo (I := I) (M := M) g0 T)
    (Q : FlowTo (I := I) (M := M) g0 U) :
    ∀ t ∈ Ico 0 (min T U), P.S.metric t = Q.S.metric t := by
  have hTU : 0 < min T U := lt_min P.time_pos Q.time_pos
  apply ricci_flow_forward_unique (I := I) (M := M)
    P.S.metric Q.S.metric hTU
  · intro x0 i j
    exact (P.joint x0 i j).mono fun p hp =>
      ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 (min_le_left T U)⟩, hp.2⟩
  · intro x0 i j
    exact (Q.joint x0 i j).mono fun p hp =>
      ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 (min_le_right T U)⟩, hp.2⟩
  · intro t ht x v w
    exact P.pde t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left T U)⟩ x v w
  · intro t ht x v w
    exact Q.pde t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right T U)⟩ x v w
  · exact P.start.trans Q.start.symm

omit [SigmaCompactSpace M] in
theorem flow_to_eq
    {g0 : SmoothRiemannianMetric I M} {T U t : Real}
    (P : FlowTo (I := I) (M := M) g0 T)
    (Q : FlowTo (I := I) (M := M) g0 U)
    (h0 : 0 ≤ t) (hT : t < T) (hU : t < U) :
    P.S.metric t = Q.S.metric t :=
  flow_to_agree (I := I) (M := M) P Q t ⟨h0, lt_min hT hU⟩

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless] in
theorem flow_to_extend
    {g0 : SmoothRiemannianMetric I M} {T : Real}
    (P : FlowTo (I := I) (M := M) g0 T)
    (hext : extendsPastTerminalTime (I := I) P.S 0 T) :
    ∃ eps : Real, 0 < eps ∧
      Nonempty (FlowTo (I := I) (M := M) g0 (T + eps)) := by
  rcases hext with ⟨eps, heps, hwide, Shat, hShat, hagree⟩
  have hmetric : ∀ t ∈ Ico 0 T,
      P.S.metric t = Shat.metric t := by
    intro t ht
    exact (hagree t ht).1
  have hstart : Shat.metric 0 = g0 := by
    exact (hmetric 0 ⟨le_rfl, P.time_pos⟩).symm.trans P.start
  have hjoint : ∀ (x0 : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) ∞
        (fun p : Real × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
            (Shat.metric p.1) x0 p.2 i j)
        (Ico 0 (T + eps) ×ˢ
          (trivializationAt E (TangentSpace I) x0).baseSet) := by
    intro x0 i j
    apply contMDiffOn_of_locally_contMDiffOn
    intro p hp
    by_cases hpt : p.1 < T
    · refine ⟨Iio T ×ˢ (trivializationAt E (TangentSpace I) x0).baseSet,
        isOpen_Iio.prod (trivializationAt E (TangentSpace I) x0).open_baseSet,
        ⟨hpt, hp.2⟩, ?_⟩
      refine ((P.joint x0 i j).mono ?_).congr ?_
      · intro q hq
        exact ⟨⟨hq.1.1.1, hq.2.1⟩, hq.2.2⟩
      · intro q hq
        rw [hmetric q.1 ⟨hq.1.1.1, hq.2.1⟩]
    · have hTp : T ≤ p.1 := le_of_not_gt hpt
      refine ⟨Ioo 0 (T + eps) ×ˢ
          (trivializationAt E (TangentSpace I) x0).baseSet,
        isOpen_Ioo.prod (trivializationAt E (TangentSpace I) x0).open_baseSet,
        ⟨⟨lt_of_lt_of_le P.time_pos hTp, hp.1.2⟩, hp.2⟩, ?_⟩
      simpa using
        ((chartGram_smooth_of_solution (I := I) (M := M) hShat x0 i j).mono
          Set.inter_subset_right)
  have hpde : ∀ t ∈ Ico 0 (T + eps), ∀ x : M,
      ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : Real => (Shat.metric s).inner x v w)
        ((-2 : Real) * ricciTensor (I := I) (Shat.metric t) x v w)
        (Ici 0) t := by
    intro t ht x v w
    by_cases htT : t < T
    · have ht_old : t ∈ Ico 0 T := ⟨ht.1, htT⟩
      have heq :
          (fun s : Real => (Shat.metric s).inner x v w) =ᶠ[nhdsWithin t (Ici 0)]
            (fun s : Real => (P.S.metric s).inner x v w) := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)] with s hs0 hsT
        exact congrArg (fun g : SmoothRiemannianMetric I M => g.inner x v w)
          (hmetric s ⟨hs0, hsT⟩).symm
      have heq_t : (Shat.metric t).inner x v w =
          (P.S.metric t).inner x v w :=
        congrArg (fun g : SmoothRiemannianMetric I M => g.inner x v w)
          (hmetric t ht_old).symm
      have htransport :=
        (P.pde t ht_old x v w).congr_of_eventuallyEq heq heq_t
      rw [hmetric t ht_old] at htransport
      exact htransport
    · have ht_pos : 0 < t := lt_of_lt_of_le P.time_pos (le_of_not_gt htT)
      simpa using
        ricciFlowPDE_Ici_of_solution (I := I) (M := M) hShat t
          ⟨le_of_lt ht_pos, ht.2⟩ x v w
  refine ⟨eps, heps, ⟨⟨hwide, Shat, hShat, hstart, hjoint, hpde⟩⟩⟩

omit [SigmaCompactSpace M] in
theorem exists_maximal_flowTo_of_bddAbove
    (g0 : SmoothRiemannianMetric I M)
    (hbounded : BddAbove {T : ℝ | Nonempty (FlowTo (I := I) (M := M) g0 T)}) :
    ∃ omega : ℝ, ∃ P : FlowTo (I := I) (M := M) g0 omega,
      isMaximalAtTerminalTime (I := I) P.S 0 omega := by
  classical
  let ends : Set Real :=
    {T : Real | Nonempty (FlowTo (I := I) (M := M) g0 T)}
  rcases flow_to_seed (I := I) (M := M) g0 with ⟨T0, hseed⟩
  let P0 : FlowTo (I := I) (M := M) g0 T0 := Classical.choice hseed
  have hT0_mem : T0 ∈ ends := by
    change Nonempty (FlowTo (I := I) (M := M) g0 T0)
    exact hseed
  have hends_nonempty : ends.Nonempty := ⟨T0, hT0_mem⟩
  have hends_bdd : BddAbove ends := hbounded
  let omega : Real := sSup ends
  have hT0_le : T0 ≤ omega := by
    dsimp [omega]
    exact le_csSup hends_bdd hT0_mem
  have h0omega : 0 < omega := lt_of_lt_of_le P0.time_pos hT0_le
  have hcover : ∀ t : Real, t ∈ Ico 0 omega →
      Nonempty (FlowCover (I := I) (M := M) g0 t) := by
    intro t ht
    have ht_sup : t < sSup ends := by simpa [omega] using ht.2
    rcases exists_lt_of_lt_csSup hends_nonempty ht_sup with ⟨T, hT, htT⟩
    change Nonempty (FlowTo (I := I) (M := M) g0 T) at hT
    rcases hT with ⟨P⟩
    exact ⟨⟨T, P, htT⟩⟩
  let cover (t : Real) (ht : t ∈ Ico 0 omega) :
      FlowCover (I := I) (M := M) g0 t :=
    Classical.choice (hcover t ht)
  let gmax : Real → SmoothRiemannianMetric I M := fun t =>
    if ht : t ∈ Ico 0 omega then
      (cover t ht).flow.S.metric t
    else g0
  have hmax_eq : ∀ (t : Real) (ht : t ∈ Ico 0 omega),
      ∀ {U : Real} (Q : FlowTo (I := I) (M := M) g0 U), t < U →
        gmax t = Q.S.metric t := by
    intro t ht U Q htU
    simp only [gmax, dite_eq_left ht]
    exact flow_to_eq (I := I) (M := M) (cover t ht).flow Q ht.1
      (cover t ht).lt_end htU
  have hstart : gmax 0 = g0 := by
    have hzero : (0 : Real) ∈ Ico 0 omega := ⟨le_rfl, h0omega⟩
    simp only [gmax, dite_eq_left hzero]
    exact (cover 0 hzero).flow.start
  have hjoint : ∀ (x0 : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) ∞
        (fun p : Real × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gmax p.1) x0 p.2 i j)
        (Ico 0 omega ×ˢ
          (trivializationAt E (TangentSpace I) x0).baseSet) := by
    intro x0 i j
    apply contMDiffOn_of_locally_contMDiffOn
    intro p hp
    let C : FlowCover (I := I) (M := M) g0 p.1 := cover p.1 hp.1
    refine ⟨Iio C.T ×ˢ (trivializationAt E (TangentSpace I) x0).baseSet,
      isOpen_Iio.prod (trivializationAt E (TangentSpace I) x0).open_baseSet,
      ⟨C.lt_end, hp.2⟩, ?_⟩
    refine ((C.flow.joint x0 i j).mono ?_).congr ?_
    · intro q hq
      exact ⟨⟨hq.1.1.1, hq.2.1⟩, hq.2.2⟩
    · intro q hq
      rw [hmax_eq q.1 hq.1.1 C.flow hq.2.1]
  have hpde : ∀ t ∈ Ico 0 omega, ∀ x : M,
      ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : Real => (gmax s).inner x v w)
        ((-2 : Real) * ricciTensor (I := I) (gmax t) x v w)
        (Ici 0) t := by
    intro t ht x v w
    let C : FlowCover (I := I) (M := M) g0 t := cover t ht
    have ht_bound : t < min omega C.T := lt_min ht.2 C.lt_end
    have heq : (fun s : Real => (gmax s).inner x v w) =ᶠ[nhdsWithin t (Ici 0)]
        (fun s : Real => (C.flow.S.metric s).inner x v w) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht_bound)] with s hs0 hs_bound
      have hs_omega : s < omega :=
        lt_of_lt_of_le hs_bound (min_le_left omega C.T)
      have hs_C : s < C.T :=
        lt_of_lt_of_le hs_bound (min_le_right omega C.T)
      exact congrArg (fun g : SmoothRiemannianMetric I M => g.inner x v w)
        (hmax_eq s ⟨hs0, hs_omega⟩ C.flow hs_C)
    have heq_t : (gmax t).inner x v w =
        (C.flow.S.metric t).inner x v w :=
      congrArg (fun g : SmoothRiemannianMetric I M => g.inner x v w)
        (hmax_eq t ht C.flow C.lt_end)
    have htransport :=
      (C.flow.pde t ⟨ht.1, C.lt_end⟩ x v w).congr_of_eventuallyEq heq heq_t
    rw [← hmax_eq t ht C.flow C.lt_end] at htransport
    exact htransport
  let Smax : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) :=
    { metric := gmax }
  have hSmax : IsSolutionOn (I := I) Smax (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega) := by
    simpa [Smax] using
      solutionOn_of_joint (I := I) (M := M) h0omega gmax hjoint hpde
  have hstart_max : Smax.metric 0 = g0 := by
    simpa [Smax] using hstart
  have hjoint_max : ∀ (x0 : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
          (Smax.metric p.1) x0 p.2 i j)
        (Ico 0 omega ×ˢ
          (trivializationAt E (TangentSpace I) x0).baseSet) := by
    simpa [Smax] using hjoint
  have hpde_max : ∀ t ∈ Ico 0 omega, ∀ x : M,
      ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : Real => (Smax.metric s).inner x v w)
        ((-2 : Real) * ricciTensor (I := I) (Smax.metric t) x v w)
        (Ici 0) t := by
    simpa [Smax] using hpde
  let Pmax : FlowTo (I := I) (M := M) g0 omega :=
    ⟨h0omega, Smax, hSmax, hstart_max, hjoint_max, hpde_max⟩
  have hmaximal : isMaximalAtTerminalTime (I := I) Smax 0 omega := by
    intro hext
    have hext_P : extendsPastTerminalTime (I := I) Pmax.S 0 omega := by
      simpa [Pmax] using hext
    rcases flow_to_extend (I := I) (M := M) Pmax hext_P with
      ⟨eps, heps, hlong⟩
    have hlong_mem : omega + eps ∈ ends := by
      change Nonempty (FlowTo (I := I) (M := M) g0 (omega + eps))
      exact hlong
    have hle : omega + eps ≤ omega := by
      simpa [omega] using le_csSup hends_bdd hlong_mem
    linarith
  exact ⟨omega, Pmax, hmaximal⟩

omit [SigmaCompactSpace M] in
theorem exists_flowTo_beyond_or_maximal_before
    (g0 : SmoothRiemannianMetric I M) (B : ℝ) :
    (∃ T : ℝ, B < T ∧ Nonempty (FlowTo (I := I) (M := M) g0 T)) ∨
      ∃ omega : ℝ, ∃ P : FlowTo (I := I) (M := M) g0 omega,
        omega ≤ B ∧ isMaximalAtTerminalTime (I := I) P.S 0 omega := by
  classical
  by_cases h : ∃ T : ℝ, B < T ∧ Nonempty (FlowTo (I := I) (M := M) g0 T)
  · exact Or.inl h
  · have hb : ∀ T : ℝ, Nonempty (FlowTo (I := I) (M := M) g0 T) → T ≤ B := by
      intro T hT
      exact le_of_not_gt (fun hBT => h ⟨T, hBT, hT⟩)
    obtain ⟨omega, P, hmax⟩ := exists_maximal_flowTo_of_bddAbove g0 ⟨B, hb⟩
    exact Or.inr ⟨omega, P, hb omega ⟨P⟩, hmax⟩

omit [SigmaCompactSpace M] in
theorem exists_max_flow
    [Nonempty M]
    (g0 : SmoothRiemannianMetric I M)
    (hdim : Module.finrank Real E = 3)
    (hscalar_pos : ∀ x : M,
      0 < metricScalarAt (I := I) (M := M) g0 x) :
    ∃ omega : Real, ∃ h0omega : 0 < omega,
      ∃ Smax : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M),
        IsSolutionOn (I := I) Smax (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega) ∧
          Smax.metric 0 = g0 ∧
          isMaximalAtTerminalTime (I := I) Smax 0 omega := by
  classical
  have hscalar_cont : Continuous (fun x : M =>
      metricScalarAt (I := I) (M := M) g0 x) := by
    simpa using (metricScalar_smooth (I := I) (M := M) g0).continuous
  rcases exists_initialScalarMinimum_of_continuous
      (M := M) (fun _t x => metricScalarAt (I := I) (M := M) g0 x)
      (by simpa using hscalar_cont) with
    ⟨c0, hc0⟩
  have hends_bdd : BddAbove
      {T : ℝ | Nonempty (FlowTo (I := I) (M := M) g0 T)} := by
    refine ⟨3 / (2 * c0), ?_⟩
    intro T hT
    change Nonempty (FlowTo (I := I) (M := M) g0 T) at hT
    let P : FlowTo (I := I) (M := M) g0 T := Classical.choice hT
    exact flow_end_le (I := I) (M := M) g0 hdim hscalar_pos P.time_pos hc0
      P.S P.isSolution P.start
  obtain ⟨omega, Pmax, hmax⟩ := exists_maximal_flowTo_of_bddAbove g0 hends_bdd
  exact ⟨omega, Pmax.time_pos, Pmax.S, Pmax.isSolution, Pmax.start, hmax⟩

end DifferentialGeometry.RicciFlow
