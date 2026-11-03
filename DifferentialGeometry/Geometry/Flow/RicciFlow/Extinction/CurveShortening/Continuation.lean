module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.FamilyDependence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ParabolicUniqueness
public import DifferentialGeometry.Analysis.Parabolic.ContinuousDependence

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [t2M : T2Space M] [compactM : CompactSpace M] [nonemptyM : Nonempty M]
  [hBoundary : I.Boundaryless]
include t2M compactM nonemptyM hBoundary
variable {D : RealTimeInterval} {a b : ℝ}

omit [FiniteDimensional ℝ E] [CompleteSpace E] t2M compactM nonemptyM hBoundary
  [SigmaCompactSpace M] in
theorem compact_family_regular_homotopy_at_start
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {P : Type*} [TopologicalSpace P]
    (initial : P → SmoothImmersion (I := I) (M := M))
    (hinit : @Continuous P _ inferInstance (smoothImmersionTopology e) initial)
    (h : immersionContinuityIntoRegularLoops (I := I) (M := M)) :
    ∃ homotopy : C(P × Icc a a, Width.RegularLoop I M),
      ∀ (p : P) (t : Icc a a) z, homotopy (p, t) z = (initial p).map z := by
  obtain ⟨loops, hloops⟩ := smooth_immersion_regular_family e initial hinit h
  exact ⟨loops.comp ⟨Prod.fst, continuous_fst⟩, fun p _ z => hloops p z⟩

omit [SigmaCompactSpace M] compactM nonemptyM hBoundary in
theorem rfs_csf_continuation (B : RicciBackground (I := I) (M := M) D a b)
    {T : ℝ} (haT : a < T) (hTb : T ≤ b)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    (K : ℝ) (hK : 0 ≤ K)
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (hclose : curveShorteningTerminalClosure (I := I) (M := M) B)
    (hwin : curveShorteningLocalWindow (I := I) (M := M) B.toSmoothMetricWindow)
    (huniq : curveShorteningLocalUniqueness (I := I) (M := M) B.toSmoothMetricWindow)
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N) :
    ∃ cT : SmoothImmersion (I := I) (M := M),
      (∀ (N : ℕ) (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N),
        letI := smoothImmersionTopology e
        Tendsto
          (fun t : {t : ℝ // t ∈ Ico a T} => SmoothImmersion.slice c hc.smooth hc.immersed t.1 t.2)
          (Filter.comap Subtype.val (𝓝[<] T)) (𝓝 cT)) ∧
      (∃ closed : CurveMap M, closed.IsSolutionOn B.family.metric (Icc a T) ∧
        (∀ z t, t ∈ Ico a T → closed z t = c z t) ∧ (∀ z, closed z T = cT.map z)) ∧
      (T < b → ∃ τ > 0, T + τ ≤ b ∧ ∃ extended : CurveMap M,
        extended.IsSolutionOn B.family.metric (Icc a (T + τ)) ∧
        (∀ z t, t ∈ Ico a T → extended z t = c z t)) := by
  obtain ⟨closed, hsol, hagr⟩ := hclose T haT hTb c K hK hc hcurv
  refine ⟨SmoothImmersion.slice closed hsol.smooth hsol.immersed T ⟨haT.le, le_rfl⟩, ?_,
    ⟨closed, hsol, hagr, fun z => rfl⟩, ?_⟩
  · intro N' e'
    exact CurveMap.tendsto_slice_of_terminalClosure e' haT hsol hagr hc.smooth hc.immersed
  · intro hTb'
    exact exists_extension_of_localWindow B.toSmoothMetricWindow e haT hTb' hc
      ⟨closed, hsol, hagr⟩ hwin huniq

omit [SigmaCompactSpace M] compactM nonemptyM hBoundary in
theorem maximal_curvature_unbounded (B : RicciBackground (I := I) (M := M) D a b)
    {T : ℝ} (haT : a < T) (hTb : T < b)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    (hmax : ∀ u : ℝ, T < u → u ≤ b →
      ¬∃ extended : CurveMap M, extended.IsSolutionOn B.family.metric (Icc a u) ∧
        ∀ z t, t ∈ Ico a T → extended z t = c z t)
    (hclose : curveShorteningTerminalClosure (I := I) (M := M) B)
    (hwin : curveShorteningLocalWindow (I := I) (M := M) B.toSmoothMetricWindow)
    (huniq : curveShorteningLocalUniqueness (I := I) (M := M) B.toSmoothMetricWindow)
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N) :
    ∀ K : ℝ, ∃ x t, t ∈ Ico a T ∧ K < c.curvature B.family.metric x t := by
  intro K
  by_contra! hbound
  have hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ max K 0 := by
    intro x t ht
    exact (hbound x t ht).trans (le_max_left K 0)
  obtain ⟨cT, hlimit, hclosed, hextend⟩ :=
    rfs_csf_continuation B haT hTb.le c hc (max K 0) (le_max_right K 0) hcurv hclose hwin huniq e
  obtain ⟨τ, hτ, hτb, extended, hsol, heq⟩ := hextend hTb
  exact hmax (T + τ) (lt_add_of_pos_right T hτ) hτb ⟨extended, hsol, heq⟩

omit [CompleteSpace E] [SigmaCompactSpace M] nonemptyM in
theorem rfs_csf_family_dependence (B : SmoothMetricWindow (I := I) (M := M) D a b)
    {d : ℝ} (had : a < d) (hdb : d ≤ b)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc a d))
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N) :
    letI := smoothImmersionTopology e
    ∃ U : Set (SmoothImmersion (I := I) (M := M)),
      IsOpen U ∧ SmoothImmersion.slice c hc.smooth hc.immersed a ⟨le_rfl, had.le⟩ ∈ U ∧
      ∃ solutions : U → CurveMap M,
        (@Continuous U (CurveMap M) inferInstance (smoothCylinderTopology e (Icc a d)) solutions) ∧
        ∀ p : U, (solutions p).IsSolutionOn B.family.metric (Icc a d) ∧
          ∀ z, solutions p z a = p.1.map z := by
  exact rfs_csf_family_dependence_of_localUniformDependence B
    (fun _ B' _ => curveShorteningLocalUniformDependence_of_compact B')
    (fun _ B' _ => curveShorteningLocalUniqueness_of_compact B') had hdb c hc e

omit [CompleteSpace E] [SigmaCompactSpace M] nonemptyM in
theorem compact_family_solution_continuous
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    {d : ℝ} (had : a < d) (hdb : d ≤ b)
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {P : Type*} [TopologicalSpace P]
    (initial : P → SmoothImmersion (I := I) (M := M))
    (hinit : @Continuous P _ inferInstance (smoothImmersionTopology e) initial)
    (solutions : P → CurveMap M)
    (hsol : ∀ p, (solutions p).IsSolutionOn B.family.metric (Icc a d))
    (htrace : ∀ p z, solutions p z a = (initial p).map z)
    (huniq : curveShorteningLocalUniqueness (I := I) (M := M) B) :
    @Continuous P (CurveMap M) inferInstance (smoothCylinderTopology e (Icc a d)) solutions :=
  letI instImm : TopologicalSpace (SmoothImmersion (I := I) (M := M)) := smoothImmersionTopology e
  letI instCyl : TopologicalSpace (CurveMap M) := smoothCylinderTopology e (Icc a d)
  by
    classical
    let clamp : CurveMap M → CurveMap M := fun c z t => if t ∈ Icc a d then c z t else c z a
    have ha : a ∈ Icc a d := ⟨le_rfl, had.le⟩
    have hclamp_sol : ∀ c : CurveMap M, c.IsSolutionOn B.family.metric (Icc a d) →
        (clamp c).IsSolutionOn B.family.metric (Icc a d) := by
      intro c hc
      exact CurveMap.isSolutionOn_congr (c' := clamp c) (c := c)
        (g := B.family.metric) (J := Icc a d)
        (fun x t ht => by simp only [CurveMap.lift, clamp, ht, ↓reduceIte]) hc
    have hclamp_closed : ∀ c : CurveMap M,
        ∀ z t, t ∉ Icc a d → clamp c z t = clamp c z a := by
      intro c z t ht
      simp only [clamp, ht, ha, ↓reduceIte]
    have hclamp_cont : Continuous clamp := by
      have h := smoothCylinderTopology_induced_eq_of_eqOn e (J := Icc a d)
        id clamp
        (fun c z t ht => by simp only [id_eq, clamp, ht, ↓reduceIte])
      rw [induced_id] at h
      exact continuous_iff_le_induced.mpr h.le
    have hmain : Continuous (fun p : P => clamp (solutions p)) := by
      refine DifferentialGeometry.Analysis.Parabolic.continuous_solution_family_of_continuous_initial_and_unique
        (Solves := fun (x : SmoothImmersion (I := I) (M := M)) (_ : ℝ) (f : CurveMap M) =>
          f.IsSolutionOn B.family.metric (Icc a d) ∧ ∀ z t, t ∉ Icc a d → f z t = f z a)
        (Init := fun (f : CurveMap M) (x : SmoothImmersion (I := I) (M := M)) =>
          ∀ z, f z a = x.map z)
        d initial hinit ?_ ?_ (fun p => clamp (solutions p)) ?_
      · intro p₀
        obtain ⟨U, hUo, hmem, sols, hcont, hprop⟩ :=
          rfs_csf_family_dependence B had hdb (solutions p₀) (hsol p₀) e
        refine ⟨U, hUo.mem_nhds ?_, fun y => clamp (sols y), hclamp_cont.comp hcont, ?_⟩
        · have hslice : SmoothImmersion.slice (solutions p₀) (hsol p₀).smooth
              (hsol p₀).immersed a ⟨le_rfl, had.le⟩ = initial p₀ := by
            exact (SmoothImmersion.mk.injEq _ _ _ _ _ _).mpr (funext fun z => htrace p₀ z)
          simpa only [hslice] using hmem
        · intro y
          exact ⟨⟨hclamp_sol (sols y) (hprop y).1, hclamp_closed (sols y)⟩,
            fun z => by
              simp only [clamp, ha, ↓reduceIte]
              exact (hprop y).2 z⟩
      · intro x f g hf hg hif hig
        funext z t
        by_cases ht : t ∈ Icc a d
        · exact local_solution_unique B le_rfl had had hdb hdb f g hf.1 hg.1
            (fun z => by rw [hif z, hig z]) huniq z t (by simpa only [min_self] using ht)
        · calc
            f z t = f z a := hf.2 z t ht
            _ = x.map z := hif z
            _ = g z a := (hig z).symm
            _ = g z t := (hg.2 z t ht).symm
      · intro p
        exact ⟨⟨hclamp_sol (solutions p) (hsol p), hclamp_closed (solutions p)⟩,
          fun z => by
            simp only [clamp, ha, ↓reduceIte]
            exact htrace p z⟩
    have htransfer : TopologicalSpace.induced solutions (smoothCylinderTopology e (Icc a d)) =
        TopologicalSpace.induced (fun p : P => clamp (solutions p))
          (smoothCylinderTopology e (Icc a d)) :=
      smoothCylinderTopology_induced_eq_of_eqOn e (J := Icc a d)
        solutions (fun p => clamp (solutions p))
        (fun p z t ht => by simp only [clamp, ht, ↓reduceIte])
    rw [continuous_iff_le_induced] at hmain ⊢
    rwa [← htransfer] at hmain

omit [CompleteSpace E] [SigmaCompactSpace M] t2M compactM nonemptyM hBoundary in
theorem compact_family_regular_homotopy
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    {d : ℝ} (had : a < d)
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {P : Type*} [TopologicalSpace P]
    (solutions : P → CurveMap M)
    (hsol : ∀ p, (solutions p).IsSolutionOn B.family.metric (Icc a d))
    (hcont : @Continuous P (CurveMap M) inferInstance (smoothCylinderTopology e (Icc a d)) solutions)
    (hreg : immersionContinuityIntoRegularLoops (I := I) (M := M)) :
    ∃ homotopy : C(P × Icc a d, Width.RegularLoop I M),
      ∀ (p : P) (t : Icc a d) z, homotopy (p, t) z = solutions p z t :=
  letI : TopologicalSpace (SmoothImmersion (I := I) (M := M)) := smoothImmersionTopology e
  by
    have hbridge : Continuous (fun q : P × Icc a d => SmoothImmersion.slice (solutions q.1)
        (hsol q.1).smooth (hsol q.1).immersed q.2.1 q.2.2) :=
      continuous_iff_continuousAt.mpr fun q =>
        continuousAt_slice_smoothImmersion e had hcont (fun p => (hsol p).smooth)
          (fun p => (hsol p).immersed) q
    refine ⟨⟨fun q => regularLoopOfImmersion (SmoothImmersion.slice (solutions q.1) (hsol q.1).smooth
      (hsol q.1).immersed q.2.1 q.2.2), ?_⟩, ?_⟩
    · exact (@Continuous.comp (P × Icc a d) (SmoothImmersion (I := I) (M := M))
        (Width.RegularLoop I M) inferInstance (smoothImmersionTopology e)
        (Width.regularLoopTopologicalSpace (I := I) (Q := M))
        (fun q : P × Icc a d => SmoothImmersion.slice (solutions q.1) (hsol q.1).smooth
          (hsol q.1).immersed q.2.1 q.2.2) (regularLoopOfImmersion (I := I) (M := M)) (hreg N e)
        hbridge)
    · intro p t z
      rfl

omit [CompleteSpace E] [SigmaCompactSpace M] nonemptyM in
theorem CurveMap.exists_solution_extension
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    (c : CurveMap M) {T : ℝ} (haT : a < T) (hTb : T < b)
    (hc : c.IsSolutionOn B.family.metric (Icc a T)) :
    ∃ u : ℝ, T < u ∧ u ≤ b ∧ ∃ extended : CurveMap M,
      extended.IsSolutionOn B.family.metric (Icc a u) ∧
      ∀ z t, t ∈ Icc a T → extended z t = c z t := by
  let : Nonempty M := ⟨c 0 a⟩
  obtain ⟨N, ⟨e⟩⟩ := Width.smoothLoopEmbedding_exists (I := I) (Q := M)
  have hcont : @Continuous Unit (CurveMap M) inferInstance
      (smoothCylinderTopology e (Icc a T)) (fun _ => c) :=
    @continuous_const Unit (CurveMap M) inferInstance
      (smoothCylinderTopology e (Icc a T)) c
  obtain ⟨u, hTu, hub, V, _, hV, solutions, _, hsol, hagree, _⟩ :=
    exists_continuous_solution_family_extension B
      (curveShorteningLocalUniformDependence_of_compact B)
      (curveShorteningLocalUniqueness_of_compact B) e haT hTb
      (fun _ : Unit => c) hcont (fun _ => hc) ()
  exact ⟨u, hTu, hub, solutions ⟨(), hV⟩, hsol ⟨(), hV⟩, hagree ⟨(), hV⟩⟩

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
