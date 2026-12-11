module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

noncomputable def setFirstCoordinate {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℝ (Fin n)) (a : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update z.ofLp 0 a)

@[simp] private theorem setFirstCoordinate_zero {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℝ (Fin n)) (a : ℝ) : setFirstCoordinate z a 0 = a := by
  simp [setFirstCoordinate, WithLp.ofLp_toLp]

@[simp] private theorem setFirstCoordinate_ne {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℝ (Fin n)) (a : ℝ) {i : Fin n} (hi : i ≠ 0) :
    setFirstCoordinate z a i = z i := by
  simp [setFirstCoordinate, hi]

private theorem contDiff_setFirstCoordinate_exp {n : ℕ} [NeZero n] :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) =>
      setFirstCoordinate z (Real.exp (z 0))) := by
  apply PiLp.contDiff_toLp.comp
  rw [contDiff_pi]
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [Function.update, ↓reduceDIte]
    fun_prop
  · simp only [Function.update, hi, ↓reduceDIte]
    fun_prop

private theorem contDiffOn_setFirstCoordinate_log {n : ℕ} [NeZero n] :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) =>
      setFirstCoordinate z (Real.log (z 0))) {z | 0 < z 0} := by
  apply PiLp.contDiff_toLp.comp_contDiffOn
  rw [contDiffOn_pi]
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [Function.update, ↓reduceDIte]
    intro z hz
    have hz0 : z 0 ≠ 0 := hz.ne'
    convert (Real.contDiffAt_log.2 hz0).comp_contDiffWithinAt z
      (by fun_prop : ContDiffWithinAt ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin n) => z 0) {z | 0 < z 0} z) using 1
    ext x
    rfl
  · simp only [Function.update, hi, ↓reduceDIte]
    fun_prop

noncomputable def interiorHalfSpaceChart {n : ℕ} [NeZero n] :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) where
  toFun z := ⟨setFirstCoordinate z (Real.exp (z 0)), Real.exp_pos _ |>.le⟩
  invFun z := setFirstCoordinate z.1 (Real.log (z.1 0))
  source := univ
  target := {z | 0 < z.1 0}
  map_source' := fun _ _ => Real.exp_pos _
  map_target' := fun _ _ => Set.mem_univ _
  left_inv' := by
    intro z _
    ext i
    by_cases hi : i = 0
    · subst i
      simp [Real.log_exp]
    · simp [setFirstCoordinate_ne, hi]
  right_inv' := by
    intro z hz
    apply EuclideanHalfSpace.ext
    ext i
    by_cases hi : i = 0
    · subst i
      simp [Real.exp_log hz]
    · simp [setFirstCoordinate_ne, hi]
  continuousOn_toFun := by
    have hset : Continuous (fun z : EuclideanSpace ℝ (Fin n) =>
        setFirstCoordinate z (Real.exp (z 0))) :=
      PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ) |>.comp <|
        (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).update 0
          (Real.continuous_exp.comp (PiLp.continuous_apply 2 _ 0))
    exact (hset.subtype_mk _).continuousOn
  continuousOn_invFun := by
    have hlog : ContinuousOn (fun z : EuclideanHalfSpace n =>
        Real.log (z.1 0)) {z | 0 < z.1 0} :=
      Real.continuousOn_log.comp
        (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).continuousOn) (by
          intro z hz
          exact hz.ne')
    have hupdate : ContinuousOn (fun z : EuclideanHalfSpace n =>
        Function.update z.1.ofLp 0 (Real.log (z.1 0))) {z | 0 < z.1 0} := by
      rw [continuousOn_pi]
      intro i
      by_cases hi : i = 0
      · subst i
        simpa using hlog
      · simp only [Function.update, hi, ↓reduceDIte]
        exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp
          continuous_subtype_val).continuousOn
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp_continuousOn hupdate
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)

private noncomputable def interiorHSAmbientChart {n : ℕ} [NeZero n] :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) where
  toFun z := setFirstCoordinate z (Real.exp (z 0))
  invFun z := setFirstCoordinate z (Real.log (z 0))
  source := univ
  target := {z | 0 < z 0}
  map_source' := fun _ _ => Real.exp_pos _
  map_target' := fun _ _ => Set.mem_univ _
  left_inv' := by
    intro z _
    ext i
    by_cases hi : i = 0
    · subst i
      simp [Real.log_exp]
    · simp [setFirstCoordinate_ne, hi]
  right_inv' := by
    intro z hz
    ext i
    by_cases hi : i = 0
    · subst i
      simp [Real.exp_log hz]
    · simp [setFirstCoordinate_ne, hi]
  continuousOn_toFun := contDiff_setFirstCoordinate_exp.continuous.continuousOn
  continuousOn_invFun := contDiffOn_setFirstCoordinate_log.continuousOn
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)

noncomputable def openSubtypeChart {n : ℕ} [NeZero n] {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {s : Set N} (hs : IsOpen s) (p : s) :
    OpenPartialHomeomorph s (EuclideanHalfSpace n) :=
  ((chartAt (EuclideanSpace ℝ (Fin n)) p.1).subtypeRestr (s := ⟨s, hs⟩) ⟨p⟩).trans
    interiorHalfSpaceChart

theorem openSubtypeChart_mem_source {n : ℕ} [NeZero n] {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {s : Set N} (hs : IsOpen s) (p : s) :
    p ∈ (openSubtypeChart (n := n) hs p).source := by
  rw [openSubtypeChart, OpenPartialHomeomorph.trans_source]
  refine ⟨?_, Set.mem_univ _⟩
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact mem_chart_source (EuclideanSpace ℝ (Fin n)) p.1

@[instance_reducible]
noncomputable def openSubtypeChartedSpace {n : ℕ} [NeZero n] {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {s : Set N} (hs : IsOpen s) : ChartedSpace (EuclideanHalfSpace n) s where
  atlas := Set.range (openSubtypeChart (n := n) hs)
  chartAt := openSubtypeChart (n := n) hs
  mem_chart_source p := openSubtypeChart_mem_source hs p
  chart_mem_atlas p := ⟨p, rfl⟩

private theorem contDiffOn_interiorized_transition {n : ℕ} [NeZero n]
    {X : Type*} [TopologicalSpace X]
    (a b : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (hm : ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source) :
    let t := (a.trans interiorHalfSpaceChart).symm.trans (b.trans interiorHalfSpaceChart)
    ContDiffOn ℝ ∞ ((𝓡∂ n) ∘ t ∘ (𝓡∂ n).symm)
      ((𝓡∂ n).symm ⁻¹' t.source ∩ Set.range (𝓡∂ n)) := by
  intro t
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
    setFirstCoordinate z (Real.exp (z 0))
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
    setFirstCoordinate z (Real.log (z 0))
  let m := a.symm.trans b
  let D := (𝓡∂ n).symm ⁻¹' t.source ∩ Set.range (𝓡∂ n)
  have hpositive : D ⊆ {z : EuclideanSpace ℝ (Fin n) | 0 < z 0} := by
    intro z hz
    have ht : (𝓡∂ n).symm z ∈ t.source := hz.1
    change (𝓡∂ n).symm z ∈
      ((a.trans interiorHalfSpaceChart).symm.trans (b.trans interiorHalfSpaceChart)).source at ht
    have hfirst : (𝓡∂ n).symm z ∈ (a.trans interiorHalfSpaceChart).target := by
      rw [OpenPartialHomeomorph.trans_source] at ht
      exact ht.1
    rw [OpenPartialHomeomorph.trans_target] at hfirst
    have htarget : (𝓡∂ n).symm z ∈ interiorHalfSpaceChart.target := hfirst.1
    have hval : ((𝓡∂ n).symm z).1 = z :=
      (𝓡∂ n).right_inv hz.2
    change 0 < ((𝓡∂ n).symm z).1 0 at htarget
    rwa [hval] at htarget
  have hmaps : MapsTo G D m.source := by
    intro z hz
    have ht : (𝓡∂ n).symm z ∈ t.source := hz.1
    change (𝓡∂ n).symm z ∈
      ((a.trans interiorHalfSpaceChart).symm.trans (b.trans interiorHalfSpaceChart)).source at ht
    have hval : ((𝓡∂ n).symm z).1 = z :=
      (𝓡∂ n).right_inv hz.2
    rw [OpenPartialHomeomorph.trans_source] at ht
    have haTarget' : (𝓡∂ n).symm z ∈ (a.trans interiorHalfSpaceChart).target := ht.1
    rw [OpenPartialHomeomorph.trans_target] at haTarget'
    have haTarget : interiorHalfSpaceChart.symm ((𝓡∂ n).symm z) ∈ a.target :=
      haTarget'.2
    have hbSource' :
        (a.trans interiorHalfSpaceChart).symm ((𝓡∂ n).symm z) ∈
          (b.trans interiorHalfSpaceChart).source := ht.2
    rw [OpenPartialHomeomorph.trans_source] at hbSource'
    have hbSource :
        a.symm (interiorHalfSpaceChart.symm ((𝓡∂ n).symm z)) ∈ b.source := by
      simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_apply] using hbSource'.1
    change setFirstCoordinate ((𝓡∂ n).symm z).1
      (Real.log (((𝓡∂ n).symm z).1 0)) ∈ a.target at haTarget
    change a.symm (setFirstCoordinate ((𝓡∂ n).symm z).1
      (Real.log (((𝓡∂ n).symm z).1 0))) ∈ b.source at hbSource
    rw [hval] at haTarget hbSource
    change G z ∈ a.target ∩ a.symm ⁻¹' b.source
    constructor
    · exact haTarget
    · exact hbSource
  have hcomp : ContDiffOn ℝ ∞ (F ∘ m ∘ G) D :=
    contDiff_setFirstCoordinate_exp.comp_contDiffOn
      (hm.comp
        (contDiffOn_setFirstCoordinate_log.mono hpositive) hmaps)
  apply hcomp.congr
  intro z hz
  have hval : ((𝓡∂ n).symm z).1 = z :=
    (𝓡∂ n).right_inv hz.2
  change (((𝓡∂ n) ∘ t ∘ (𝓡∂ n).symm) z) =
    ((F ∘ m ∘ G) z)
  simp only [Function.comp_apply]
  change ((𝓡∂ n)
      (((a.trans interiorHalfSpaceChart).symm.trans (b.trans interiorHalfSpaceChart))
        ((𝓡∂ n).symm z))) =
    ((F ∘ m ∘ G) z)
  rw [OpenPartialHomeomorph.trans_apply,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_apply,
    OpenPartialHomeomorph.trans_apply]
  have hin : interiorHalfSpaceChart.symm ((𝓡∂ n).symm z) = G z := by
    change setFirstCoordinate ((𝓡∂ n).symm z).1
      (Real.log (((𝓡∂ n).symm z).1 0)) = G z
    simp only [G]
    rw [hval]
  rw [hin]
  rfl

theorem isManifold_openSubtype {n : ℕ} [NeZero n] {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ∞ N]
    {s : Set N} (hs : IsOpen s) :
    letI := openSubtypeChartedSpace (n := n) hs
    IsManifold (𝓡∂ n) ∞ s := by
  let _ := openSubtypeChartedSpace (n := n) hs
  apply isManifold_of_contDiffOn (𝓡∂ n) ∞
  rintro e e' ⟨p, rfl⟩ ⟨q, rfl⟩
  let U : TopologicalSpace.Opens N := ⟨s, hs⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) U := TopologicalSpace.Opens.instChartedSpace U
  let _ : HasGroupoid U (contDiffGroupoid ∞
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))) :=
    TopologicalSpace.Opens.instHasGroupoid (contDiffGroupoid ∞
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))) U
  let a := ((chartAt (EuclideanSpace ℝ (Fin n)) p.1).subtypeRestr (s := U)
    ⟨(⟨p.1, p.2⟩ : U)⟩)
  let b := ((chartAt (EuclideanSpace ℝ (Fin n)) q.1).subtypeRestr (s := U)
    ⟨(⟨q.1, q.2⟩ : U)⟩)
  have ha : a ∈ atlas (EuclideanSpace ℝ (Fin n)) U := by
    simpa only [a, TopologicalSpace.Opens.chartAt_eq] using
      (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (x := (⟨p.1, p.2⟩ : U)))
  have hb : b ∈ atlas (EuclideanSpace ℝ (Fin n)) U := by
    simpa only [b, TopologicalSpace.Opens.chartAt_eq] using
      (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (x := (⟨q.1, q.2⟩ : U)))
  have habG : a.symm.trans b ∈ contDiffGroupoid ∞
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) :=
    (contDiffGroupoid ∞ (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))).compatible ha hb
  have hab := (mem_groupoid_of_pregroupoid.mp habG).1
  have hab' : ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source := by
    simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, preimage_id_eq, range_id, inter_univ, id_eq] using hab
  have hgoal := contDiffOn_interiorized_transition (n := n) a b hab'
  simpa only [openSubtypeChart, a, b, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_assoc] using hgoal

end DifferentialGeometry.Topology.Manifold
