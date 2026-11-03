module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.FamilyDependence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ParabolicUniqueness
public import DifferentialGeometry.Analysis.Parabolic.LocalUniformExistence

@[expose] public section

section

noncomputable section

open Set Filter
open scoped ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : RealTimeInterval} {a b : ℝ}

theorem exists_continuous_compact_solution_family_of_localUniformDependence
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    (hlocal : curveShorteningLocalUniformDependence (I := I) (M := M) B)
    (huniq : curveShorteningLocalUniqueness (I := I) (M := M) B)
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (initial : P → SmoothImmersion (I := I) (M := M))
    (hcontinuous : @Continuous P _ inferInstance (smoothImmersionTopology e) initial) :
    ∃ d : ℝ, a < d ∧ d ≤ b ∧ ∃ solutions : P → CurveMap M,
      @Continuous P (CurveMap M) inferInstance (smoothCylinderTopology e (Icc a d)) solutions ∧
      ∀ p, (solutions p).IsSolutionOn (I := I) B.family.metric (Icc a d) ∧
        ∀ z, solutions p z a = (initial p).map z := by
  classical
  let : TopologicalSpace (SmoothImmersion (I := I) (M := M)) := smoothImmersionTopology e
  rcases isEmpty_or_nonempty P with hP | hP
  · let := hP
    refine ⟨b, B.lt, le_rfl, (fun p => isEmptyElim p), ?_, fun p => isEmptyElim p⟩
    let : TopologicalSpace (CurveMap M) := smoothCylinderTopology e (Icc a b)
    exact continuous_of_discreteTopology
  · let := hP
    let Top : ℝ → TopologicalSpace (CurveMap M) :=
      fun d => smoothCylinderTopology e (Icc a d)
    let X := AddCircle (1 : ℝ) → M
    let initialMap : P → X := fun p => (initial p).map
    let Solves : X → ℝ → CurveMap M → Prop :=
      fun x d f => ∃ s : ℝ, a < s ∧ d ≤ s ∧ s ≤ b ∧
        f.IsSolutionOn (I := I) B.family.metric (Icc a s) ∧ ∀ z, f z a = x z
    let AgreesOn : ℝ → CurveMap M → CurveMap M → Prop :=
      fun d f g => ∀ z t, t ∈ Icc a d → f z t = g z t
    let initialOf : CurveMap M → X := fun f z => f z a
    have hmap : ∀ p, ∃ V : Set P, IsOpen V ∧ p ∈ V ∧ ∃ d : ℝ, a < d ∧
        ∃ sol : V → CurveMap M,
          (∀ s : ℝ, a < s → s ≤ d →
            @Continuous V (CurveMap M) inferInstance (Top s) sol) ∧
          ∀ q : V, Solves (initialMap q.1) d (sol q) ∧
            initialOf (sol q) = initialMap q.1 := by
      intro p
      obtain ⟨T, haT, hTb, U, hU, hmem, sols, hcont, hsol, hinit⟩ :=
        exists_continuous_solution_family_on_initial_interval B hlocal e (initial p)
      let V : Set P := initial ⁻¹' U
      have hV : IsOpen V := hU.preimage hcontinuous
      have hpV : p ∈ V := hmem
      let lift : V → U := fun q => ⟨initial q.1, q.2⟩
      have hlift : Continuous lift :=
        (hcontinuous.comp continuous_subtype_val).subtype_mk _
      let family : V → CurveMap M := fun q => sols (lift q)
      have hfamily : @Continuous V (CurveMap M) inferInstance
          (smoothCylinderTopology e (Icc a T)) family := by
        let : TopologicalSpace (CurveMap M) := smoothCylinderTopology e (Icc a T)
        exact hcont.comp hlift
      refine ⟨V, hV, hpV, T, haT, family, ?_, ?_⟩
      · intro s has hsT
        exact smoothCylinderTopology_continuous_mono e (Icc_subset_Icc le_rfl hsT)
          (uniqueDiffOn_Icc has) (uniqueDiffOn_Icc haT) hfamily
          (fun q => (hsol (lift q)).smooth)
      · intro q
        exact ⟨⟨T, haT, le_rfl, hTb.le, hsol (lift q), hinit (lift q)⟩,
          funext (hinit (lift q))⟩
    have hmono : ∀ x d d' f, Solves x d f → d' ≤ d → Solves x d' f := by
      rintro x d d' f ⟨s, has, hds, hsb, hf, hinit⟩ hd'
      exact ⟨s, has, hd'.trans hds, hsb, hf, hinit⟩
    have hunique : ∀ x d f g, Solves x d f → Solves x d g →
        initialOf f = x → initialOf g = x → AgreesOn d f g := by
      rintro x d f g ⟨sf, hasf, hdf, hsfb, hf, hfi⟩
        ⟨sg, hasg, hdg, hsg, hg, hgi⟩ _ _
      intro z t ht
      have hstart : ∀ z, f z a = g z a := by
        intro z
        rw [hfi, hgi]
      exact huniq a sf sg le_rfl hasf hasg hsfb hsg f g hf hg hstart z t
        ⟨ht.1, ht.2.trans (le_min hdf hdg)⟩
    have hcongr : ∀ {V : Set P} {d : ℝ} {f g : V → CurveMap M},
        (∀ p, AgreesOn d (f p) (g p)) →
        @Continuous V (CurveMap M) inferInstance (Top d) f →
        @Continuous V (CurveMap M) inferInstance (Top d) g := by
      intro V d f g hagree hf
      let : TopologicalSpace (CurveMap M) := Top d
      apply continuous_iff_continuousAt.mpr
      intro p
      exact smoothCylinderTopology_continuousAt_congr e
        (fun q z t ht => hagree q z t ht) hf.continuousAt
    obtain ⟨d, had, sol, hcont, hsol⟩ :=
      DifferentialGeometry.Analysis.Parabolic.exists_continuous_solution_family_of_compact_of_localExistence_unique
        (P := P) (X := X) (Y := CurveMap M)
        Top Solves AgreesOn initialOf a initialMap hmap hmono hunique hcongr
    have hdb : d ≤ b :=
      Exists.elim (hsol (Classical.arbitrary P)).1
        (fun s hs => hs.2.1.trans hs.2.2.1)
    refine ⟨d, had, hdb, sol, hcont, ?_⟩
    intro p
    exact Exists.elim (hsol p).1 (fun s hs =>
      ⟨hs.2.2.2.1.mono_Icc le_rfl hs.2.1 had, fun z => congrFun (hsol p).2 z⟩)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end
end

section

open Set
open scoped ContDiff
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval} {a b : ℝ}

theorem exists_continuous_solution_family_of_compact
    (B : SmoothMetricWindow (I := I) (M := M) D a b)
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (initial : P → SmoothImmersion (I := I) (M := M))
    (hcontinuous : @Continuous P _ inferInstance (smoothImmersionTopology e) initial) :
    ∃ d : ℝ, a < d ∧ d ≤ b ∧ ∃ solutions : P → CurveMap M,
      @Continuous P (CurveMap M) inferInstance (smoothCylinderTopology e (Icc a d)) solutions ∧
      ∀ p, (solutions p).IsSolutionOn (I := I) B.family.metric (Icc a d) ∧
        ∀ z, solutions p z a = (initial p).map z :=
  exists_continuous_compact_solution_family_of_localUniformDependence B
    (curveShorteningLocalUniformDependence_of_compact B)
    (curveShorteningLocalUniqueness_of_compact B) e initial hcontinuous

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end
