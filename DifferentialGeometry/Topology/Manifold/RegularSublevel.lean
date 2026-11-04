module

public import DifferentialGeometry.Topology.Morse.RegularLevel.Sublevel
import all DifferentialGeometry.Topology.Morse.RegularLevel.LevelSet
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Affine
public import DifferentialGeometry.Topology.Manifold.RatioCompatibleDefiner
public import DifferentialGeometry.Topology.Manifold.RegularLevel.SublevelPieces

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Topology.Manifold

variable {m : ℕ} {H : Type} [TopologicalSpace H]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
  [I.Boundaryless] [IsManifold I (⊤ : WithTop ℕ∞) M]

set_option backward.isDefEq.respectTransparency false in
omit [I.Boundaryless] [IsManifold I (⊤ : WithTop ℕ∞) M] in
private theorem smooth_sublevel_inclusion_of_chart
    (f : M → ℝ) (a : ℝ) [ChartedSpace (MorseHalfSpace m) (SublevelSpace f a)]
    (x : SublevelSpace f a)
    (b : ContDiffBump ((extChartAt I x.1) x.1))
    (hb : Metric.closedBall ((extChartAt I x.1) x.1) b.rOut ⊆ (extChartAt I x.1).target)
    (mc : OpenPartialHomeomorph (SublevelSpace (sublevelPullbackCutoff I f x.1 b) a)
      (MorseHalfSpace m))
    (hchart : chartAt (MorseHalfSpace m) x = (sublevelPullbackChart I f a x b hb).trans mc)
    (R : MorseModel (m + 1) → MorseModel (m + 1)) (D : Set (MorseModel (m + 1)))
    (hD : IsOpen D)
    (hDx : (extChartAt (morseModelWithCornersHalfSpace m) x x) ∈ D)
    (hR : ContDiffOn ℝ ∞ R D)
    (hvalue : ∀ z ∈ mc.target, (mc.symm z).1 = R (morseModelWithCornersHalfSpace m z)) :
    ContMDiffAt (morseModelWithCornersHalfSpace m) I ∞
      (fun y : SublevelSpace f a ↦ y.1) x := by
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  let F := extChartAt I x.1 ∘ (fun y : SublevelSpace f a ↦ y.1) ∘
    (extChartAt (morseModelWithCornersHalfSpace m) x).symm
  have heq : F =ᶠ[𝓝[Set.range (morseModelWithCornersHalfSpace m)]
      (extChartAt (morseModelWithCornersHalfSpace m) x x)] R := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := morseModelWithCornersHalfSpace m) x]
      with z hz
    have hzrange : z ∈ Set.range (morseModelWithCornersHalfSpace m) := by
      simpa only [ModelWithCorners.target_eq] using hz.1
    have hzt : (morseModelWithCornersHalfSpace m).symm z ∈
        ((sublevelPullbackChart I f a x b hb).trans mc).target := by
      rw [← hchart]
      exact hz.2
    have hzmc := hzt.1
    have hze := hzt.2
    have hball : (mc.symm ((morseModelWithCornersHalfSpace m).symm z)).1 ∈
        Metric.ball ((extChartAt I x.1) x.1) b.rIn := hze
    have hambient := hb (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball b.rIn_lt_rOut.le hball))
    change (extChartAt I x.1)
      (((extChartAt (morseModelWithCornersHalfSpace m) x).symm z : SublevelSpace f a).1) = R z
    change (extChartAt I x.1)
      (((chartAt (MorseHalfSpace m) x).symm ((morseModelWithCornersHalfSpace m).symm z)).1) = R z
    rw [hchart]
    change (extChartAt I x.1)
      (((sublevelPullbackChart I f a x b hb).symm
        (mc.symm ((morseModelWithCornersHalfSpace m).symm z))).1) = R z
    rw [sublevelPullbackChart_symm_value I f a x b hb hze,
      (extChartAt I x.1).right_inv hambient, hvalue _ hzmc,
      (morseModelWithCornersHalfSpace m).right_inv hzrange]
  exact ((hR.contDiffAt (hD.mem_nhds hDx)).contDiffWithinAt).congr_of_eventuallyEq
    heq (heq.eq_of_nhdsWithin (by exact Set.mem_range_self _))

theorem contMDiff_manifoldSublevelInclusion
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hreg : ∀ x, f x = a → ¬ IsCriticalPointAt I f x) :
    let _ := manifoldSublevelChartedSpace I f a hf hreg
    ContMDiff (morseModelWithCornersHalfSpace m) I ∞
      (fun x : SublevelSpace f a ↦ x.1) := by
  classical
  dsimp only
  let _ := manifoldSublevelChartedSpace I f a hf hreg
  intro x
  let b := sublevelPullbackBump I x.1
  have hb := sublevelPullbackBump_closedBall_target (I := I) x.1
  let g := sublevelPullbackCutoff I f x.1 b
  let p := sublevelPullbackCutoffPoint I f a x b
  have hg := contDiff_sublevelPullbackCutoff I f hf x.1 b hb
  by_cases hx : f x.1 = a
  · have hp := sublevelPullbackCutoffPoint_value I f a x b hx
    have hr := fderiv_sublevelPullbackCutoffPoint_ne_zero I f hf a hreg x b hx
    let mc := sublevelBoundaryChart g a p hp hg hr
    have hc : chartAt (MorseHalfSpace m) x =
        (sublevelPullbackChart I f a x b hb).trans mc := by
      change (if h : f x.1 = a then _ else _) = _
      rw [dite_eq_left hx]
      rfl
    apply smooth_sublevel_inclusion_of_chart f a x b hb mc hc
      (sublevelBoundaryChartInvValueRaw g a p hp hg hr)
      (sublevelBoundaryChartDomain g a p hp hg hr)
      (isOpen_sublevelBoundaryChartDomain g a p hp hg hr)
    · have ht := (chartAt (MorseHalfSpace m) x).map_source (mem_chart_source _ x)
      rw [hc] at ht
      change ((chartAt (MorseHalfSpace m) x x : MorseHalfSpace m) : MorseModel (m + 1)) ∈ _
      rw [hc]
      exact ht.1
    · exact contDiffOn_sublevelBoundaryChartInvValueRaw g a p hp hg hr
    · intro z hz
      rw [sublevelBoundaryChart_symm_value g a p hp hg hr hz]
      rfl
  · have hp := sublevelPullbackCutoffPoint_value_lt I f a x b
      (lt_of_le_of_ne (show f x.1 ≤ a from x.2) hx)
    let mc := sublevelInteriorChart g a p hp hg
    have hc : chartAt (MorseHalfSpace m) x =
        (sublevelPullbackChart I f a x b hb).trans mc := by
      change (if h : f x.1 = a then _ else _) = _
      rw [dite_eq_right hx]
      rfl
    apply smooth_sublevel_inclusion_of_chart f a x b hb mc hc
      (morseHalfSpaceShift (-(sublevelInteriorShift g a p hp hg))) Set.univ
      isOpen_univ (Set.mem_univ _)
      (contDiff_morseHalfSpaceShift _).contDiffOn
    intro z hz
    rw [sublevelInteriorChart_symm_value g a p hp hg hz]
    rfl

theorem mem_boundary_manifoldSublevel_iff
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hreg : ∀ x, f x = a → ¬ IsCriticalPointAt I f x) (x : SublevelSpace f a) :
    let _ := manifoldSublevelChartedSpace I f a hf hreg
    x ∈ (morseModelWithCornersHalfSpace m).boundary (SublevelSpace f a) ↔ f x.1 = a := by
  classical
  dsimp only
  let _ := manifoldSublevelChartedSpace I f a hf hreg
  change (extChartAt (morseModelWithCornersHalfSpace m) x x) ∈
    frontier (Set.range (morseModelWithCornersHalfSpace m)) ↔ _
  rw [frontier_morseHalfSpace_range]
  change ((chartAt (MorseHalfSpace m) x x : MorseHalfSpace m) :
    MorseModel (m + 1)) (Fin.last m) = 0 ↔ _
  by_cases hx : f x.1 = a
  · have hc : chartAt (MorseHalfSpace m) x =
        manifoldSublevelBoundaryChart I f a x hx hf hreg := by
      change (if h : f x.1 = a then _ else _) = _
      rw [dite_eq_left hx]
    rw [hc]
    exact iff_of_true (manifoldSublevelBoundaryChart_extend_last_zero I f a hf hreg x hx) hx
  · have hxlt := lt_of_le_of_ne (show f x.1 ≤ a from x.2) hx
    have hc : chartAt (MorseHalfSpace m) x =
        manifoldSublevelInteriorChart I f a x hxlt hf := by
      change (if h : f x.1 = a then _ else _) = _
      rw [dite_eq_right hx]
    rw [hc]
    exact iff_of_false
      (ne_of_gt (manifoldSublevelInteriorChart_extend_last_pos I f a hf x hxlt)) hx

end DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Topology.Manifold

open Set Function _root_.Manifold
open scoped ContDiff

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section SublevelUnion

variable {ι : Type*} [Finite ι]

private theorem interior_iUnion_of_disjoint_closed {X : Type*} [TopologicalSpace X]
    {P : ι → Set X} (hc : ∀ i, IsClosed (P i)) (hd : Pairwise (Disjoint on P)) :
    interior (⋃ i, P i) = ⋃ i, interior (P i) := by
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => interior_mono
    (subset_iUnion P i))
  obtain ⟨i, hi⟩ := mem_iUnion.mp (interior_subset hx)
  have hopen : IsOpen (interior (⋃ j, P j) ∩ ⋂ j : {j // j ≠ i}, (P j)ᶜ) :=
    isOpen_interior.inter (isOpen_iInter_of_finite fun j => (hc j).isOpen_compl)
  have hxN : x ∈ interior (⋃ j, P j) ∩ ⋂ j : {j // j ≠ i}, (P j)ᶜ :=
    ⟨hx, mem_iInter.mpr fun j hxj => Set.disjoint_left.mp (hd j.2.symm) hi hxj⟩
  have hsub : interior (⋃ j, P j) ∩ ⋂ j : {j // j ≠ i}, (P j)ᶜ ⊆ P i := by
    rintro y ⟨hy, hy'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (interior_subset hy)
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact absurd hj (mem_iInter.mp hy' ⟨j, hji⟩)
  exact mem_iUnion.mpr ⟨i, mem_interior.mpr ⟨_, hsub, hopen, hxN⟩⟩

variable {W : DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.{0}}

private theorem mfderiv_eq_zero_of_isLocalMin {f : W.Carrier → ℝ} {x : W.Carrier}
    (hx : W.model.IsInteriorPoint x) (hf : IsLocalMin f x) :
    mfderiv W.model 𝓘(ℝ, ℝ) f x = 0 := by
  by_cases hd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) f x
  · rw [hd.mfderiv]
    have h0 : fderivWithin ℝ (writtenInExtChartAt W.model 𝓘(ℝ, ℝ) x f) (range W.model)
        ((extChartAt W.model x) x) = 0 := by
      rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
      apply IsLocalMin.fderiv_eq_zero
      have hw : writtenInExtChartAt W.model 𝓘(ℝ, ℝ) x f = f ∘ (extChartAt W.model x).symm := by
        ext y
        simp [writtenInExtChartAt]
      rw [hw]
      apply IsLocalMin.comp_continuous
      · rw [extChartAt_to_inv]
        exact hf
      · exact continuousAt_extChartAt_symm x
    rw [h0]
    ext v
    simp
  · exact mfderiv_zero_of_not_mdifferentiableAt hd

private theorem mem_closure_lt_of_mfderiv_ne_zero {f : W.Carrier → ℝ} {x : W.Carrier}
    (hx : W.model.IsInteriorPoint x) (hf : mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0) :
    x ∈ closure {y | f y < f x} := by
  rw [mem_closure_iff_nhds]
  intro U hU
  by_contra h
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at h
  refine hf (mfderiv_eq_zero_of_isLocalMin hx (Filter.mem_of_superset hU fun y hy => ?_))
  exact not_lt.mp fun hlt : f y < f x => h y ⟨hy, hlt⟩

theorem interior_sublevel_eq {t : W.Carrier → ℝ}
    (ht : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ t)
    (hreg : ∀ x, t x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) t x ≠ 0)
    (hint : ∀ x, t x = 0 → W.model.IsInteriorPoint x) :
    interior {x | t x ≤ 0} = {x | t x < 0} := by
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal (fun y (hy : t y < 0) => hy.le)
    (isOpen_lt ht.continuous continuous_const))
  have hle' : x ∈ {x | t x ≤ 0} := interior_subset hx
  have hle : t x ≤ 0 := hle'
  rcases hle.lt_or_eq with hlt | h0
  · exact hlt
  · exfalso
    have hd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) t x := (ht x).mdifferentiableAt (by simp)
    have hne : mfderiv W.model 𝓘(ℝ, ℝ) (fun y => 0 - t y) x ≠ 0 := by
      intro h0'
      apply hreg x h0
      have h := DifferentialGeometry.Manifold.mfderiv_const_sub_real hd 0
      have h' : -(show E3 →L[ℝ] ℝ from mfderiv W.model 𝓘(ℝ, ℝ) t x) = 0 := h.symm.trans h0'
      exact neg_eq_zero.mp h'
    have hcl := mem_closure_lt_of_mfderiv_ne_zero (f := fun y => 0 - t y) (hint x h0) hne
    rw [mem_closure_iff_nhds] at hcl
    obtain ⟨y, hyU, hy⟩ := hcl _ (mem_interior_iff_mem_nhds.mp hx)
    have h1 : t y ≤ 0 := hyU
    have h2 : 0 - t y < 0 - t x := hy
    rw [h0] at h2
    linarith

theorem compl_interior_iUnion_sublevel [Fintype ι] {t : ι → W.Carrier → ℝ}
    (hsm : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (t i))
    (hreg : ∀ i x, t i x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) (t i) x ≠ 0)
    (hint : ∀ i x, t i x = 0 → W.model.IsInteriorPoint x)
    (hdisj : Pairwise (Disjoint on fun i => {x | t i x ≤ 0})) :
    (interior (⋃ i, {x | t i x ≤ 0}))ᶜ = {x | 0 ≤ ∏ i, t i x} := by
  classical
  have hI : ∀ i, interior {x | t i x ≤ 0} = {x | t i x < 0} := fun i =>
    interior_sublevel_eq (hsm i) (hreg i) (hint i)
  rw [interior_iUnion_of_disjoint_closed
    (fun i => isClosed_le (hsm i).continuous continuous_const) hdisj]
  simp_rw [hI]
  ext x
  simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists, not_lt]
  constructor
  · intro h
    exact Finset.prod_nonneg fun i _ => h i
  · intro h i
    by_contra hneg
    rw [not_le] at hneg
    have hpos : ∀ j ∈ Finset.univ.erase i, 0 < t j x := fun j hj => by
      by_contra hle
      rw [not_lt] at hle
      exact Set.disjoint_left.mp (hdisj (Finset.ne_of_mem_erase hj))
        (show x ∈ {x | t j x ≤ 0} from hle) (show x ∈ {x | t i x ≤ 0} from hneg.le)
    have hprod : ∏ j, t j x = t i x * ∏ j ∈ Finset.univ.erase i, t j x :=
      (Finset.mul_prod_erase Finset.univ (fun j => t j x) (Finset.mem_univ i)).symm
    have : ∏ j, t j x < 0 := by
      rw [hprod]
      exact mul_neg_of_neg_of_pos hneg (Finset.prod_pos hpos)
    linarith

private theorem exists_isManifold_of_sublevel_set {S : Set W.Carrier} (f : W.Carrier → ℝ)
    (hS : S = {x | f x ≤ 0}) (hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) f x ≠ 0)
    (hint : ∀ x, f x = 0 → x ∈ W.interior) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) ↥S,
      letI := cs
      IsManifold (𝓡∂ 3) ∞ ↥S ∧ ContMDiff (𝓡∂ 3) W.model ∞ (fun x : ↥S => x.1) ∧
      (∀ x : ↥S, Function.Bijective
        (mfderiv (𝓡∂ 3) W.model (fun y : ↥S => y.1) x)) ∧
      (∀ x : ↥S, (𝓡∂ 3).IsBoundaryPoint x ↔ (W.model.IsBoundaryPoint x.1 ∨ f x.1 = 0)) := by
  cases hS
  exact ⟨regularSublevelChartedSpace W f 0 hf hreg hint,
    regularSublevel_isManifold W f 0 hf hreg hint,
    regularSublevel_contMDiff_val W f 0 hf hreg hint,
    fun x => regularSublevel_mfderiv_val_bijective W f 0 hf hreg hint x,
    fun x => regularSublevel_isBoundaryPoint_iff hf hreg hint (x := x)⟩

theorem isManifold_compl_interior_iUnion_sublevel {t : ι → W.Carrier → ℝ}
    (hsm : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (t i))
    (hreg : ∀ i x, t i x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) (t i) x ≠ 0)
    (hint : ∀ i x, t i x = 0 → W.model.IsInteriorPoint x)
    (hdisj : Pairwise (Disjoint on fun i => {x | t i x ≤ 0})) {S : Set W.Carrier}
    (hS : S = (interior (⋃ i, {x | t i x ≤ 0}))ᶜ) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) ↥S,
      letI := cs
      IsManifold (𝓡∂ 3) ∞ ↥S ∧ ContMDiff (𝓡∂ 3) W.model ∞ (fun x : ↥S => x.1) ∧
      (∀ x : ↥S, Function.Bijective
        (mfderiv (𝓡∂ 3) W.model (fun y : ↥S => y.1) x)) ∧
      (∀ x : ↥S, (𝓡∂ 3).IsBoundaryPoint x ↔
        (W.model.IsBoundaryPoint x.1 ∨ ∃ i, t i x.1 = 0)) := by
  classical
  let _ := Fintype.ofFinite ι
  have hset : S = {x | 0 - ∏ i, t i x ≤ 0} := by
    rw [hS, compl_interior_iUnion_sublevel hsm hreg hint hdisj]
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hf : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (fun x => 0 - ∏ i, t i x) :=
    contMDiff_const.sub (contMDiff_finsetProd (fun i _ => hsm i))
  have hzero : ∀ x, (0 - ∏ i, t i x) = 0 → ∃ j, t j x = 0 := fun x hx => by
    have h : ∏ i, t i x = 0 := by linarith
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h
    exact ⟨j, hj⟩
  have hreg' : ∀ x, (0 - ∏ i, t i x) = 0 →
      mfderiv W.model 𝓘(ℝ, ℝ) (fun y => 0 - ∏ i, t i y) x ≠ 0 := by
    intro x hx
    obtain ⟨j, hj⟩ := hzero x hx
    have hpos : ∀ i ∈ Finset.univ.erase j, 0 < t i x := fun i hi => by
      by_contra hle
      rw [not_lt] at hle
      exact Set.disjoint_left.mp (hdisj (Finset.ne_of_mem_erase hi))
        (show x ∈ {x | t i x ≤ 0} from hle) (show x ∈ {x | t j x ≤ 0} from hj.le)
    have hR : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (fun y => ∏ i ∈ Finset.univ.erase j, t i y) :=
      contMDiff_finsetProd (fun i _ => hsm i)
    have hPeq : (fun y => ∏ i, t i y) =
        fun y => t j y * ∏ i ∈ Finset.univ.erase j, t i y :=
      funext fun y => (Finset.mul_prod_erase Finset.univ (fun i => t i y)
        (Finset.mem_univ j)).symm
    have hP : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (fun y => ∏ i, t i y) x :=
      ((contMDiff_finsetProd (fun i _ => hsm i)) x).mdifferentiableAt (by simp)
    have hmul := mfderiv_mul_of_eq_zero ((hsm j x).mdifferentiableAt (by simp))
      ((hR x).mdifferentiableAt (by simp)) hj
    have hne : mfderiv W.model 𝓘(ℝ, ℝ) (fun y => ∏ i, t i y) x ≠ 0 := by
      rw [hPeq, hmul]
      exact smul_ne_zero (Finset.prod_pos hpos).ne' (hreg j x hj)
    intro h0
    apply hne
    have h := DifferentialGeometry.Manifold.mfderiv_const_sub_real hP 0
    have h' : -(show E3 →L[ℝ] ℝ from mfderiv W.model 𝓘(ℝ, ℝ) (fun y => ∏ i, t i y) x) = 0 :=
      h.symm.trans h0
    exact neg_eq_zero.mp h'
  have hint' : ∀ x, (0 - ∏ i, t i x) = 0 → x ∈ W.interior := fun x hx => by
    obtain ⟨j, hj⟩ := hzero x hx
    exact hint j x hj
  obtain ⟨cs, h1, h2, h3, h4⟩ := exists_isManifold_of_sublevel_set _ hset hf hreg' hint'
  refine ⟨cs, ?_⟩
  let _ := cs
  refine ⟨h1, h2, h3, fun x => (h4 x).trans (or_congr_right ⟨hzero x.1, fun ⟨j, hj⟩ => ?_⟩)⟩
  have : ∏ i, t i x.1 = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
  linarith

end SublevelUnion

end DifferentialGeometry.Topology.Manifold
