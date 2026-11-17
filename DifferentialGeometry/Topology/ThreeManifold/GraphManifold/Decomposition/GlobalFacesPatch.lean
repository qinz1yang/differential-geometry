module

public import DifferentialGeometry.Topology.Ehresmann.SideBoundaryInterval
public import DifferentialGeometry.Topology.Manifold.Corner
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

theorem contMDiff_mul_of_tsupport {β ψ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hβU : tsupport β ⊆ U) (hβ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ β)
    (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ ψ U) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun u => β u * ψ u := by
  refine contMDiff_of_tsupport fun x hx => ?_
  have hxU : x ∈ U := hβU (tsupport_mul_subset_left hx)
  exact (hβ x).mul ((hψ x hxU).contMDiffAt (hU.mem_nhds hxU))

theorem surjective_iff_ne_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : F →L[ℝ] ℝ} : Surjective L ↔ L ≠ 0 := by
  constructor
  · rintro h rfl
    obtain ⟨w, hw⟩ := h 1
    simp at hw
  · intro h r
    obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h (ContinuousLinearMap.ext hcon)
    exact ⟨(r / L w) • w, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]⟩

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

private theorem tsupport_finset_sum_subset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (g : ι → X → ℝ) :
    tsupport (fun x => s.sum fun i => g i x) ⊆ ⋃ i ∈ s, tsupport (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hts : tsupport (fun x => g i x + s.sum (fun j => g j x)) ⊆
          tsupport (g i) ∪ tsupport (fun x => s.sum fun j => g j x) := by
        simpa [tsupport, closure_union] using
          (closure_mono (Function.support_add (g i)
            (fun x => s.sum fun j => g j x)))
      refine hts.trans ?_
      refine union_subset ?_ ?_
      · intro x hx
        exact mem_iUnion₂.mpr ⟨i, by simp, hx⟩
      · refine ih.trans ?_
        intro x hx
        rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
        exact mem_iUnion₂.mpr ⟨j, by simp [hj], hxj⟩

theorem exists_regular_open {φ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hφ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ U) {c : M} (hcU : c ∈ U)
    (hc : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ c ≠ 0) :
    ∃ U' : Set M, IsOpen U' ∧ c ∈ U' ∧ U' ⊆ U ∧
      ∀ y ∈ U', mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ y ≠ 0 := by
  let _ : T2Space M := inferInstance
  let Uo : TopologicalSpace.Opens M := ⟨U, hU⟩
  let φU : Uo → ℝ := fun u => φ u
  have hφU : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ φU :=
    hφ.comp_contMDiff contMDiff_subtype_val fun x => x.2
  let S : Set Uo := {u | Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φU u)}
  have hS : IsOpen S := DifferentialGeometry.Topology.Ehresmann.isOpen_setOf_surjective_mfderiv hφU
  have hder : ∀ u : Uo, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φU u =
      DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) φ u := by
    intro u
    rw [DifferentialGeometry.mfderiv_restrict_open]
    rfl
  refine ⟨Subtype.val '' S, hU.isOpenMap_subtype_val S hS, ⟨⟨c, hcU⟩, ?_, rfl⟩, ?_, ?_⟩
  · change Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φU ⟨c, hcU⟩)
    rw [hder]
    exact (surjective_iff_ne_zero (L := DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) φ c)).2 hc
  · rintro y ⟨u, -, rfl⟩
    exact u.2
  · rintro y ⟨u, huS, rfl⟩
    change Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φU u) at huS
    rw [hder] at huS
    exact (surjective_iff_ne_zero (L := DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) φ u)).1 huS

theorem exists_bump_cover {Q : Set M} (hQ : IsCompact Q) (N : M → Set M)
    (hN : ∀ y ∈ Q, N y ∈ 𝓝 y) :
    ∃ (t : Finset M) (β : M → M → ℝ), (∀ y, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (β y)) ∧
      (∀ y u, 0 ≤ β y u) ∧ (∀ y ∈ Q, tsupport (β y) ⊆ N y) ∧ (∀ y ∈ t, y ∈ Q) ∧
      Q ⊆ ⋃ y ∈ t, support (β y) := by
  classical
  obtain ⟨t₀, -, hcov⟩ := hQ.elim_nhds_subcover
    (fun x : M => (chartAt (EuclideanSpace ℝ (Fin 2)) x).source)
    (fun x _ => chart_source_mem_nhds (EuclideanSpace ℝ (Fin 2)) x)
  let U : TopologicalSpace.Opens M :=
    ⟨⋃ x : t₀, (chartAt (EuclideanSpace ℝ (Fin 2)) x.1).source,
      isOpen_iUnion fun x => (chartAt (EuclideanSpace ℝ (Fin 2)) x.1).open_source⟩
  have hQU : Q ⊆ U := by
    intro q hq
    rcases mem_iUnion₂.mp (hcov hq) with ⟨x, hx, hqx⟩
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hqx⟩
  let sU : Set U := Set.range fun x : t₀ =>
    (⟨x.1, mem_iUnion.mpr ⟨x, mem_chart_source (EuclideanSpace ℝ (Fin 2)) x.1⟩⟩ : U)
  have hscover : ⋃ x ∈ sU, (chartAt (EuclideanSpace ℝ (Fin 2)) x).source = univ := by
    ext u
    constructor
    · intro _; trivial
    · intro _
      rcases mem_iUnion.mp (show (u : M) ∈ ⋃ x : t₀,
          (chartAt (EuclideanSpace ℝ (Fin 2)) x.1).source from u.2) with ⟨x, hx⟩
      let xu : U :=
        ⟨x.1, mem_iUnion.mpr ⟨x, mem_chart_source (EuclideanSpace ℝ (Fin 2)) x.1⟩⟩
      have hxu : xu ∈ sU := ⟨x, rfl⟩
      refine mem_iUnion₂.mpr ⟨xu, hxu, ?_⟩
      rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
      exact hx
  have hUsecond : SecondCountableTopology U :=
    ChartedSpace.secondCountable_of_countable_cover (M := U)
      (H := EuclideanSpace ℝ (Fin 2)) hscover (Set.finite_range _).countable
  have hLoc : LocallyCompactSpace U :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) (M := U)
  have hSigma : SigmaCompactSpace U :=
    @sigmaCompactSpace_of_locallyCompact_secondCountable U inferInstance hLoc hUsecond
  let Q' : Set U := Subtype.val ⁻¹' Q
  have hQ'closed : IsClosed Q' := hQ.isClosed.preimage continuous_subtype_val
  let N' : U → Set U := fun u => Subtype.val ⁻¹' N (u : M)
  have hN' : ∀ u ∈ Q', N' u ∈ 𝓝 u := by
    intro u hu
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds (hN u hu)
  obtain ⟨ι, f, hf⟩ := SmoothBumpCovering.exists_isSubordinate (I := 𝓡 2) (s := Q')
    (U := N')  hQ'closed hN'
  have hCompactQ : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  have hQ'compact : IsCompact Q' := by
    have hcont : Continuous fun q : Q =>
        (⟨q.1, hQU q.2⟩ : U) := by continuity
    have hrange : Set.range (fun q : Q => (⟨q.1, hQU q.2⟩ : U)) = Q' := by
      ext u
      constructor
      · rintro ⟨q, rfl⟩
        exact q.2
      · intro hu
        exact ⟨⟨u.1, hu⟩, rfl⟩
    simpa [hrange] using isCompact_range hcont
  let I₀ : Set ι := {i | (support (f i) ∩ Q').Nonempty}
  have hI₀fin : I₀.Finite := f.locallyFinite.finite_nonempty_inter_compact hQ'compact
  let sI : Finset ι := hI₀fin.toFinset
  let t : Finset M := sI.image fun i => (f.c i : M)
  let G : ι → U → ℝ := fun i u => 1 - f i u
  let F : ι → M → ℝ := fun i => 1 - (Subtype.val : U → M).extend (G i) fun _ => (1 : ℝ)
  have hG_smooth : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (G i) := fun i =>
    contMDiff_const.sub (f i).contMDiff
  have hG_supp : ∀ i, HasCompactMulSupport (G i) := by
    intro i
    refine HasCompactMulSupport.of_mulSupport_subset_isCompact (f i).hasCompactSupport ?_
    intro u hu
    rw [Function.mem_mulSupport] at hu
    exact subset_tsupport (f i) (by
      intro hzero
      apply hu
      simp [G, hzero])
  have hF_smooth : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (F i) := by
    intro i
    have hExt := ContMDiff.extend_one (I := 𝓡 2) (f := G i) (hG_supp i) (hG_smooth i)
    exact contMDiff_const.sub hExt
  have hF_on : ∀ i (u : U), F i u = f i u := by
    intro i u
    change 1 - (Subtype.val : U → M).extend (G i) (fun _ => (1 : ℝ)) u = f i u
    rw [Subtype.val_injective.extend_apply]
    simp [G]
  have hF_off : ∀ i {x : M}, x ∉ U → F i x = 0 := by
    intro i x hx
    change 1 - (Subtype.val : U → M).extend (G i) (fun _ => (1 : ℝ)) x = 0
    rw [Function.extend_apply' (f := (Subtype.val : U → M)) (g := G i)
      (e' := fun _ : M => (1 : ℝ)) (b := x) (by simpa using hx)]
    simp
  have hF_nonneg : ∀ i x, 0 ≤ F i x := by
    intro i x
    by_cases hx : x ∈ U
    · rw [hF_on i ⟨x, hx⟩]
      exact (f i).nonneg
    · rw [hF_off i hx]
  have hF_tsupport : ∀ i, tsupport (F i) ⊆ N (f.c i) := by
    intro i
    have hsupport : Function.support (F i) = Subtype.val '' Function.support (f i) := by
      ext x
      constructor
      · intro hx
        by_contra hxnot
        have hxU : x ∉ U := by
          intro hxU
          apply hxnot
          exact ⟨⟨x, hxU⟩, by simpa [hF_on i ⟨x, hxU⟩] using hx, rfl⟩
        rw [Function.mem_support] at hx
        exact hx (hF_off i hxU)
      · rintro ⟨u, hu, rfl⟩
        rw [Function.mem_support] at hu ⊢
        simpa [hF_on i u] using hu
    have hts : tsupport (F i) ⊆ Subtype.val '' tsupport (f i) := by
      rw [tsupport, hsupport]
      refine closure_minimal ?_ ((f i).hasCompactSupport.image continuous_subtype_val).isClosed
      rintro x ⟨u, hu, rfl⟩
      exact ⟨u, subset_tsupport (f i) hu, rfl⟩
    refine hts.trans ?_
    rintro x ⟨u, hu, rfl⟩
    exact hf i hu
  have hF_zero (i : ι) {x : M} (hx : x ∉ U) : F i x = 0 := hF_off i hx
  let β : M → M → ℝ := fun y x =>
    if y ∈ t then (sI.filter fun i => (f.c i : M) = y).sum fun i => F i x else 0
  refine ⟨t, β, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ t
    · rw [show β y = fun x => (sI.filter fun i => (f.c i : M) = y).sum fun i => F i x by
        funext x; simp [β, hy]]
      exact contMDiff_finsetSum fun i _ => hF_smooth i
    · rw [show β y = 0 by funext x; simp [β, hy]]
      exact contMDiff_const
  · intro y x
    by_cases hy : y ∈ t
    · rw [show β y x = (sI.filter fun i => (f.c i : M) = y).sum fun i => F i x by
        simp [β, hy]]
      exact Finset.sum_nonneg fun i _ => hF_nonneg i x
    · simp [β, hy]
  · intro y hy
    by_cases hyt : y ∈ t
    · rw [show β y = fun x => (sI.filter fun i => (f.c i : M) = y).sum fun i => F i x by
        funext x; simp [β, hyt]]
      refine (tsupport_finset_sum_subset _ _).trans ?_
      rintro x hx
      rcases mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
      have hi' : i ∈ sI ∧ (f.c i : M) = y := Finset.mem_filter.mp hi
      have hci : (f.c i : M) = y := hi'.2
      exact hci ▸ hF_tsupport i hxi
    · rw [show β y = 0 by funext x; simp [β, hyt], tsupport_zero]
      exact empty_subset _
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
    exact f.c_mem' i
  · intro q hq
    let q' : U := ⟨q, hQU hq⟩
    have hq'Q : q' ∈ Q' := hq
    obtain ⟨i, hi⟩ := f.eventuallyEq_one' q' hq'Q
    have hqsupp : q' ∈ support (f i) := by
      rw [Function.mem_support, hi.eq_of_nhds]
      norm_num
    have hiI₀ : i ∈ I₀ := ⟨q', hqsupp, hq'Q⟩
    have hisI : i ∈ sI := hI₀fin.mem_toFinset.mpr hiI₀
    let y : M := f.c i
    have hyt : y ∈ t := Finset.mem_image.mpr ⟨i, hisI, rfl⟩
    refine mem_iUnion₂.mpr ⟨y, hyt, ?_⟩
    have hterm : 0 < F i q := by
      rw [hF_on i q']
      exact lt_of_le_of_ne (f i).nonneg (by simpa [Function.mem_support] using hqsupp.symm)
    have hsumpos : 0 < (sI.filter fun j => (f.c j : M) = y).sum fun j => F j q := by
      refine Finset.sum_pos' (fun j _ => hF_nonneg j q) ⟨i, ?_, hterm⟩
      exact Finset.mem_filter.mpr ⟨hisI, rfl⟩
    rw [Function.mem_support]
    rw [show β y q = (sI.filter fun j => (f.c j : M) = y).sum fun j => F j q by
      simp [β, hyt]]
    exact ne_of_gt hsumpos

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
