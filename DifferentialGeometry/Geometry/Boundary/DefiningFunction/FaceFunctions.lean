module

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import DifferentialGeometry.Analysis.Calculus.SupportedMultiplication
public import DifferentialGeometry.Analysis.FiniteSum.WeightedSum
public import DifferentialGeometry.Geometry.Boundary.DefiningFunction.Comparison
public import DifferentialGeometry.Topology.Ehresmann.SideBoundaryInterval
public import DifferentialGeometry.Topology.Manifold.Corner
public import DifferentialGeometry.Topology.Manifold.Corner.DefiningFunctions

@[expose] public section

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Boundary.DefiningFunction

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

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M]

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
    (U := N') hQ'closed hN'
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

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem dirDeriv_neg_of_sublevel {K : Set M} {z : M} {φ ψ : M → ℝ}
    (hφd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) φ z) (hψd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) ψ z)
    (hφ0 : φ z = 0) (hψ0 : ψ z = 0) (hψr : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ψ z ≠ 0)
    (hφK : ∀ᶠ u in 𝓝 z, u ∈ K ↔ φ u ≤ 0) (hψK : ∀ᶠ u in 𝓝 z, u ∈ K ↔ ψ u ≤ 0)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) φ z v < 0) :
    DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) ψ z v < 0 := by
  change DifferentialGeometry.Geometry.Boundary.realMfderiv (𝓡 2) ψ z v < 0
  apply DifferentialGeometry.Geometry.Boundary.dirDeriv_neg_of_sublevel_of_regular (I := 𝓡 2)
    hφd hψd hφ0 hψ0 hψr hφK hψK
  change DifferentialGeometry.Geometry.Boundary.realMfderiv (𝓡 2) φ z v < 0 at hv
  exact hv

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem hasMFDerivAt_sum_mul {J : Type*} [Fintype J] (β ψ : J → M → ℝ) (U : J → Set M)
    (hU : ∀ j, IsOpen (U j)) (hβU : ∀ j, tsupport (β j) ⊆ U j)
    (hβ : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (β j))
    (hψ : ∀ j, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ψ j) (U j)) {z : M}
    (hz0 : ∀ j, z ∈ U j → ψ j z = 0) :
    HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun u => ∑ j, β j u * ψ j u) z
      (∑ j, β j z • DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (ψ j) z) := by
  change HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun u => ∑ j, β j u * ψ j u) z
    (∑ j, β j z • mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (ψ j) z)
  exact DifferentialGeometry.Analysis.hasMFDerivAt_finset_sum_mul_of_eq_zero
    (I := 𝓡 2) β ψ U hU hβU hβ hψ hz0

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
    exact (LinearMap.surjective_iff_ne_zero (f := (DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) φ c).toLinearMap)).2
      (fun h0 => hc (ContinuousLinearMap.ext fun w => DFunLike.congr_fun h0 w))
  · rintro y ⟨u, -, rfl⟩
    exact u.2
  · rintro y ⟨u, huS, rfl⟩
    change Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φU u) at huS
    rw [hder] at huS
    have hu0 := (LinearMap.surjective_iff_ne_zero (f := (DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) φ u).toLinearMap)).1 huS
    intro h
    exact hu0 (LinearMap.ext fun w => DFunLike.congr_fun h w)

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem mfderiv_sum_mul_sub_ne_zero {J : Type*} [Fintype J] {K : Set M}
    (β ψ : J → M → ℝ) (U : J → Set M) (hU : ∀ j, IsOpen (U j))
    (hβU : ∀ j, tsupport (β j) ⊆ U j) (hβ : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (β j))
    (hψ : ∀ j, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ψ j) (U j)) (hβnn : ∀ j u, 0 ≤ β j u)
    {G : M → ℝ} {z : M} (hG : G =ᶠ[𝓝 z] 0) (hz0 : ∀ j, z ∈ U j → ψ j z = 0)
    (hreg : ∀ j, z ∈ U j → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (ψ j) z ≠ 0)
    (hsign : ∀ j, z ∈ U j → ∀ᶠ u in 𝓝 z, u ∈ K ↔ ψ j u ≤ 0) {j₀ : J} (hj₀ : 0 < β j₀ z) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun u => ∑ j, β j u * ψ j u - G u) z ≠ 0 := by
  classical
  have hmemU : ∀ j, 0 < β j z → z ∈ U j := fun j hj =>
    hβU j (subset_tsupport _ (ne_of_gt hj))
  have hψd : ∀ j, z ∈ U j → MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (ψ j) z := fun j hj =>
    ((hψ j z hj).contMDiffAt ((hU j).mem_nhds hj)).mdifferentiableAt (by simp)
  have hj₀U := hmemU j₀ hj₀
  obtain ⟨w, hw⟩ := DifferentialGeometry.Topology.Manifold.exists_dirDeriv_neg (hreg j₀ hj₀U)
  have h1 := hasMFDerivAt_sum_mul β ψ U hU hβU hβ hψ hz0
  have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) G z (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (hasMFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hG
  have h3 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun u => ∑ j, β j u * ψ j u - G u) z
      ((∑ j, β j z • DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (ψ j) z) - (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) :=
    h1.sub h2
  rw [h3.mfderiv]
  intro h0
  have happ : ((∑ j, β j z • DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (ψ j) z) -
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) w = 0 := by
    rw [h0]
    rfl
  simp only [sub_zero, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at happ
  have hterm : ∀ j, β j z * DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (ψ j) z w ≤ 0 := by
    intro j
    rcases (hβnn j z).eq_or_lt with hj | hj
    · rw [← hj, zero_mul]
    · have hjU := hmemU j hj
      have hlt : DifferentialGeometry.Topology.Manifold.dirDeriv (𝓡 2) (ψ j) z w < 0 :=
        dirDeriv_neg_of_sublevel (hψd j₀ hj₀U) (hψd j hjU) (hz0 j₀ hj₀U) (hz0 j hjU)
          (hreg j hjU) (hsign j₀ hj₀U) (hsign j hjU) hw
      exact (mul_neg_of_pos_of_neg hj hlt).le
  have hlt₀ : β j₀ z * DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (ψ j₀) z w < 0 := mul_neg_of_pos_of_neg hj₀ hw
  have hsum : ∑ j, β j z * DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (ψ j) z w < 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have : ∑ j ∈ Finset.univ.erase j₀, β j z * DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (ψ j) z w ≤ 0 :=
      Finset.sum_nonpos fun j _ => hterm j
    linarith
  linarith

theorem exists_faceFunction {ι ε : Type*} [Finite ε] {K : Set M} (hK : IsCompact K)
    {Bf : Set M} (hBc : IsClosed Bf) (hBK : Bf ⊆ K) (f : ι)
    (p : ε → M) (hp : Injective p) (a b : ε → ι) (hab : ∀ e, a e ≠ b e)
    (V : ε → Set M) (hV : ∀ e, IsOpen (V e)) (hpV : ∀ e, p e ∈ V e)
    (X Y : ε → M → ℝ) (hX : ∀ e, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (X e) (V e))
    (hY : ∀ e, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (Y e) (V e))
    (hX0 : ∀ e, X e (p e) = 0) (hY0 : ∀ e, Y e (p e) = 0)
    (hXr : ∀ e, ∀ c ∈ V e, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (X e) c ≠ 0)
    (hYr : ∀ e, ∀ c ∈ V e, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (Y e) c ≠ 0)
    (hXY0 : ∀ e, ∀ c ∈ V e, X e c = 0 → Y e c = 0 → c = p e)
    (hKV : ∀ e, ∀ c ∈ V e, c ∈ K ↔ 0 ≤ X e c ∧ 0 ≤ Y e c)
    (hBa : ∀ e, a e = f → ∀ c ∈ V e, c ∈ Bf ↔ c ∈ K ∧ X e c = 0)
    (hBb : ∀ e, b e = f → ∀ c ∈ V e, c ∈ Bf ↔ c ∈ K ∧ Y e c = 0)
    (hpB : ∀ e, p e ∈ Bf → a e = f ∨ b e = f)
    (hloc : ∀ c ∈ Bf, c ∉ range p → ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ φ : M → ℝ,
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ U ∧ mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧
      (∀ y ∈ U, y ∈ K ↔ φ y ≤ 0) ∧ (∀ y ∈ U, y ∈ K → (φ y = 0 ↔ y ∈ Bf))) :
    ∃ F : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ F ∧ (∀ c ∈ K, F c ≤ 0) ∧
      (∀ c ∈ K, F c = 0 ↔ c ∈ Bf) ∧
      (∀ c ∈ Bf, c ∉ range p → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) F c ≠ 0) ∧
      (∀ c ∈ Bf, c ∉ range p → ∀ᶠ u in 𝓝 c, u ∉ K → 0 < F u) ∧
      (∀ e, a e = f → F =ᶠ[𝓝 (p e)] fun u => -X e u) ∧
      (∀ e, b e = f → F =ᶠ[𝓝 (p e)] fun u => -Y e u) := by
  classical
  have : Fintype ε := Fintype.ofFinite ε
  have hPc : IsClosed (range p) := (Set.finite_range p).isClosed
  have hpK : ∀ e, p e ∈ K := fun e => (hKV e (p e) (hpV e)).2 ⟨(hX0 e).ge, (hY0 e).ge⟩
  let Uc : ε → Set M := fun e => V e ∩ (p '' {e' | e' ≠ e})ᶜ
  have hUc : ∀ e, IsOpen (Uc e) := fun e =>
    (hV e).inter ((Set.toFinite _).image p).isClosed.isOpen_compl
  have hpUc : ∀ e, p e ∈ Uc e := fun e => ⟨hpV e, by
    rintro ⟨e', he', hpe⟩
    exact he' (hp hpe)⟩
  have hUcV : ∀ e, Uc e ⊆ V e := fun e => inter_subset_left
  have hnotUc : ∀ e e', e' ≠ e → p e ∉ Uc e' := fun e e' hne h => h.2 ⟨e, hne.symm, rfl⟩
  have hbc : ∀ e, ∃ g : SmoothBumpFunction (𝓡 2) (p e), tsupport g ⊆ Uc e := fun e =>
    (SmoothBumpFunction.nhds_basis_support (I := 𝓡 2) ((hUc e).mem_nhds (hpUc e))).ex_mem
  choose bc hbc using hbc
  have hcpa : ∀ e, a e = f → _ := fun e he => DifferentialGeometry.Topology.Manifold.cornerPatch (K := K) (Bf := Bf) (hV e)
    (hUcV e) (hY e) (hXr e) (hXY0 e) (hKV e) (hBa e he)
  have hcpb : ∀ e, b e = f → _ := fun e he => DifferentialGeometry.Topology.Manifold.cornerPatch (K := K) (Bf := Bf) (hV e)
    (hUcV e) (hX e) (hYr e) (fun c hc h1 h2 => hXY0 e c hc h2 h1)
    (fun c hc => (hKV e c hc).trans and_comm) (hBb e he)
  let Sc : Set M := (⋃ e ∈ {e | a e = f}, support (bc e)) ∪ ⋃ e ∈ {e | b e = f}, support (bc e)
  have hSc : IsOpen Sc := (isOpen_biUnion fun e _ => (bc e).isOpen_support).union
    (isOpen_biUnion fun e _ => (bc e).isOpen_support)
  let Q : Set M := Bf \ Sc
  have hQ : IsCompact Q := (hK.of_isClosed_subset hBc hBK).diff hSc
  have hQP : ∀ y ∈ Q, y ∉ range p := by
    rintro y ⟨hyB, hyS⟩ ⟨e, rfl⟩
    rcases hpB e hyB with h | h
    · exact hyS (Or.inl (mem_biUnion h (bc e).c_mem_support))
    · exact hyS (Or.inr (mem_biUnion h (bc e).c_mem_support))
  have hsing : ∀ y ∈ Q, ∃ U : Set M, IsOpen U ∧ y ∈ U ∧ U ⊆ (range p)ᶜ ∧ ∃ φ : M → ℝ,
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ U ∧ (∀ z ∈ U, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ z ≠ 0) ∧
      (∀ z ∈ U, z ∈ K ↔ φ z ≤ 0) ∧ (∀ z ∈ U, z ∈ K → (φ z = 0 ↔ z ∈ Bf)) := by
    intro y hy
    obtain ⟨U, hU, hyU, φ, hφ, hr, hφK, hφB⟩ := hloc y hy.1 (hQP y hy)
    obtain ⟨U', hU', hyU', hU'U, hr'⟩ := exists_regular_open (hU.inter hPc.isOpen_compl)
      (hφ.mono inter_subset_left) ⟨hyU, hQP y hy⟩ hr
    exact ⟨U', hU', hyU', fun z hz => (hU'U hz).2, φ, hφ.mono (hU'U.trans inter_subset_left),
      hr', fun z hz => hφK z (hU'U hz).1, fun z hz => hφB z (hU'U hz).1⟩
  choose! Us hUs hyUs hUsP φs hφs hφsr hφsK hφsB using hsing
  obtain ⟨t, βs, hβs, hβsnn, hβsU, htQ, hQcov⟩ :=
    DifferentialGeometry.Geometry.Boundary.DefiningFunction.exists_bump_cover hQ Us fun y hy => (hUs y hy).mem_nhds (hyUs y hy)
  let J := {e // a e = f} ⊕ {e // b e = f} ⊕ {y // y ∈ t}
  let β : J → M → ℝ := Sum.elim (fun e => (bc e.1 : M → ℝ))
    (Sum.elim (fun e => (bc e.1 : M → ℝ)) fun y => βs y.1)
  let ψ : J → M → ℝ := Sum.elim (fun e u => -X e.1 u)
    (Sum.elim (fun e u => -Y e.1 u) fun y => φs y.1)
  let U : J → Set M := Sum.elim (fun e => Uc e.1) (Sum.elim (fun e => Uc e.1) fun y => Us y.1)
  have hU : ∀ j, IsOpen (U j) := by
    rintro (e | e | y)
    · exact hUc e.1
    · exact hUc e.1
    · exact hUs y.1 (htQ y.1 y.2)
  have hβU : ∀ j, tsupport (β j) ⊆ U j := by
    rintro (e | e | y)
    · exact hbc e.1
    · exact hbc e.1
    · exact hβsU y.1 (htQ y.1 y.2)
  have hβ : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (β j) := by
    rintro (e | e | y)
    · exact (bc e.1).contMDiff
    · exact (bc e.1).contMDiff
    · exact hβs y.1
  have hβnn : ∀ j u, 0 ≤ β j u := by
    rintro (e | e | y) u
    · exact (bc e.1).nonneg
    · exact (bc e.1).nonneg
    · exact hβsnn y.1 u
  have hψ : ∀ j, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ψ j) (U j) := by
    rintro (e | e | y)
    · exact ((hX e.1).neg).mono (hUcV e.1)
    · exact ((hY e.1).neg).mono (hUcV e.1)
    · exact hφs y.1 (htQ y.1 y.2)
  have hψK : ∀ j, ∀ c ∈ U j, c ∈ K → ψ j c ≤ 0 := by
    rintro (e | e | y)
    · exact (hcpa e.1 e.2).1
    · exact (hcpb e.1 e.2).1
    · exact fun c hc hcK => (hφsK y.1 (htQ y.1 y.2) c hc).1 hcK
  have hψ0 : ∀ j, ∀ c ∈ U j, c ∈ K → (ψ j c = 0 ↔ c ∈ Bf) := by
    rintro (e | e | y)
    · exact (hcpa e.1 e.2).2.1
    · exact (hcpb e.1 e.2).2.1
    · exact hφsB y.1 (htQ y.1 y.2)
  have hψr : ∀ j, ∀ c ∈ U j, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (ψ j) c ≠ 0 := by
    rintro (e | e | y)
    · exact (hcpa e.1 e.2).2.2.1
    · exact (hcpb e.1 e.2).2.2.1
    · exact hφsr y.1 (htQ y.1 y.2)
  have hψs : ∀ j, ∀ c ∈ U j, c ∈ Bf → c ∉ range p → ∀ᶠ u in 𝓝 c, u ∈ K ↔ ψ j u ≤ 0 := by
    rintro (e | e | y)
    · exact fun c hc hcB hcP => (hcpa e.1 e.2).2.2.2 c hc hcB fun h => hcP ⟨e.1, h.symm⟩
    · exact fun c hc hcB hcP => (hcpb e.1 e.2).2.2.2 c hc hcB fun h => hcP ⟨e.1, h.symm⟩
    · intro c hc _ _
      filter_upwards [(hUs y.1 (htQ y.1 y.2)).mem_nhds hc] with u hu
      exact hφsK y.1 (htQ y.1 y.2) u hu
  have hcov : Bf ⊆ ⋃ j, support (β j) := by
    intro c hcB
    by_cases hcS : c ∈ Sc
    · rcases hcS with hcS | hcS
      · obtain ⟨e, he, hce⟩ := mem_iUnion₂.1 hcS
        exact mem_iUnion.2 ⟨Sum.inl ⟨e, he⟩, hce⟩
      · obtain ⟨e, he, hce⟩ := mem_iUnion₂.1 hcS
        exact mem_iUnion.2 ⟨Sum.inr (Sum.inl ⟨e, he⟩), hce⟩
    · obtain ⟨y, hyt, hcy⟩ := mem_iUnion₂.1 (hQcov ⟨hcB, hcS⟩)
      exact mem_iUnion.2 ⟨Sum.inr (Sum.inr ⟨y, hyt⟩), hcy⟩
  let R : Set M := K \ ⋃ j, support (β j)
  have hR : IsCompact R :=
    hK.diff (isOpen_iUnion fun j => (hβ j).continuous.isOpen_support)
  obtain ⟨t', γ, hγ, hγnn, hγU, ht'R, hRcov⟩ := DifferentialGeometry.Geometry.Boundary.DefiningFunction.exists_bump_cover hR (fun _ => Bfᶜ)
    fun y hy => hBc.isOpen_compl.mem_nhds fun hyB => hy.2 (hcov hyB)
  let G : M → ℝ := fun u => ∑ y ∈ t', γ y u
  have hGsm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ G := contMDiff_finsetSum fun y _ => hγ y
  have hGnn : ∀ u, 0 ≤ G u := fun u => Finset.sum_nonneg fun y _ => hγnn y u
  have hG0 : ∀ c ∈ Bf, G =ᶠ[𝓝 c] 0 := by
    intro c hcB
    have h : ∀ᶠ u in 𝓝 c, ∀ y ∈ t', γ y u = 0 := by
      rw [Filter.eventually_all_finset]
      intro y hy
      have hc : c ∉ tsupport (γ y) := fun h => hγU y (ht'R y hy) h hcB
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hc] with u hu
      exact hu
    filter_upwards [h] with u hu
    exact Finset.sum_eq_zero hu
  have hGpos : ∀ c ∈ R, 0 < G c := by
    intro c hc
    obtain ⟨y, hyt, hcy⟩ := mem_iUnion₂.1 (hRcov hc)
    exact Finset.sum_pos' (fun y _ => hγnn y c) ⟨y, hyt, lt_of_le_of_ne (hγnn y c) (Ne.symm hcy)⟩
  refine ⟨fun u => ∑ j, β j u * ψ j u - G u, ?_, fun c hcK => ?_, fun c hcK => ?_,
    fun c hcB hcP => ?_, fun c hcB hcP => ?_, fun e he => ?_, fun e he => ?_⟩
  · exact (contMDiff_finsetSum fun j _ =>
      DifferentialGeometry.Analysis.contMDiff_mul_of_tsupport (hU j) (hβU j) (hβ j) (hψ j)).sub hGsm
  · exact DifferentialGeometry.Analysis.sum_mul_sub_nonpos β ψ U hβU hβnn hψK hGnn hcK
  · constructor
    · intro h0
      by_contra hcB
      have hneg : (∃ j, 0 < β j c ∧ ψ j c < 0) ∨ 0 < G c := by
        by_cases hcS : c ∈ ⋃ j, support (β j)
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hcS
          have hjU : c ∈ U j := hβU j (subset_tsupport _ hj)
          refine Or.inl ⟨j, lt_of_le_of_ne (hβnn j c) (Ne.symm hj), ?_⟩
          exact lt_of_le_of_ne (hψK j c hjU hcK) fun h => hcB ((hψ0 j c hjU hcK).1 h)
        · exact Or.inr (hGpos c ⟨hcK, hcS⟩)
      have := DifferentialGeometry.Analysis.sum_mul_sub_neg β ψ U hβU hβnn hψK hGnn hcK hneg
      linarith
    · intro hcB
      exact DifferentialGeometry.Analysis.sum_mul_sub_eq_zero β ψ U hβU (fun j hj => (hψ0 j c hj hcK).2 hcB)
        (hG0 c hcB).eq_of_nhds
  · obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 (hcov hcB)
    exact mfderiv_sum_mul_sub_ne_zero β ψ U hU hβU hβ hψ hβnn (hG0 c hcB)
      (fun j hj => (hψ0 j c hj (hBK hcB)).2 hcB) (fun j hj => hψr j c hj)
      (fun j hj => hψs j c hj hcB hcP) (j₀ := j₀) (lt_of_le_of_ne (hβnn j₀ c) (Ne.symm hj₀))
  · obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 (hcov hcB)
    have hact : ∀ j, ∀ᶠ u in 𝓝 c, u ∉ K → 0 < β j u → 0 < ψ j u := by
      intro j
      by_cases hj : c ∈ tsupport (β j)
      · filter_upwards [hψs j c (hβU j hj) hcB hcP] with u hu huK _
        exact lt_of_not_ge fun h => huK (hu.2 h)
      · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hj] with u hu _ hpos
        exact absurd hu (ne_of_gt hpos)
    have hβ₀ : ∀ᶠ u in 𝓝 c, 0 < β j₀ u :=
      Filter.mem_of_superset ((hβ j₀).continuous.isOpen_support.mem_nhds hj₀) fun u hu =>
        lt_of_le_of_ne (hβnn j₀ u) (Ne.symm hu)
    filter_upwards [Filter.eventually_all.2 hact, hβ₀, hG0 c hcB] with u hu hu₀ hGu huK
    have hGu' : G u = 0 := hGu
    rw [hGu', sub_zero]
    exact DifferentialGeometry.Analysis.sum_mul_pos β ψ hβnn (fun j hj => hu j huK hj) hu₀
  · have hpB' : p e ∈ Bf := (hBa e he (p e) (hpV e)).2 ⟨hpK e, hX0 e⟩
    have hoff : ∀ j, j ≠ Sum.inl ⟨e, he⟩ → ∀ᶠ u in 𝓝 (p e), β j u = 0 := by
      rintro (⟨e', he'⟩ | ⟨e', he'⟩ | ⟨y, hy⟩) hj
      · have hne : e' ≠ e := fun h => hj (by subst h; rfl)
        exact notMem_tsupport_iff_eventuallyEq.1 fun h => hnotUc e e' hne (hbc e' h)
      · have hne : e' ≠ e := fun h => hab e (by subst h; exact he.trans he'.symm)
        exact notMem_tsupport_iff_eventuallyEq.1 fun h => hnotUc e e' hne (hbc e' h)
      · exact notMem_tsupport_iff_eventuallyEq.1 fun h =>
          hUsP y (htQ y hy) (hβsU y (htQ y hy) h) ⟨e, rfl⟩
    have hall : ∀ᶠ u in 𝓝 (p e), ∀ j, j ≠ Sum.inl ⟨e, he⟩ → β j u = 0 := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj : j = Sum.inl ⟨e, he⟩
      · exact Filter.Eventually.of_forall fun u h => absurd hj h
      · filter_upwards [hoff j hj] with u hu _ using hu
    filter_upwards [hall, (bc e).eventuallyEq_one, hG0 (p e) hpB'] with u hu h1 hGu
    have hGu' : G u = 0 := hGu
    have h1' : (bc e : M → ℝ) u = 1 := h1
    rw [hGu', sub_zero, Finset.sum_eq_single (Sum.inl ⟨e, he⟩)
      (fun j _ hj => by rw [hu j hj, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
    change (bc e : M → ℝ) u * -X e u = -X e u
    rw [h1', one_mul]
  · have hpB' : p e ∈ Bf := (hBb e he (p e) (hpV e)).2 ⟨hpK e, hY0 e⟩
    have hoff : ∀ j, j ≠ Sum.inr (Sum.inl ⟨e, he⟩) → ∀ᶠ u in 𝓝 (p e), β j u = 0 := by
      rintro (⟨e', he'⟩ | ⟨e', he'⟩ | ⟨y, hy⟩) hj
      · have hne : e' ≠ e := fun h => hab e (by subst h; exact he'.trans he.symm)
        exact notMem_tsupport_iff_eventuallyEq.1 fun h => hnotUc e e' hne (hbc e' h)
      · have hne : e' ≠ e := fun h => hj (by subst h; rfl)
        exact notMem_tsupport_iff_eventuallyEq.1 fun h => hnotUc e e' hne (hbc e' h)
      · exact notMem_tsupport_iff_eventuallyEq.1 fun h =>
          hUsP y (htQ y hy) (hβsU y (htQ y hy) h) ⟨e, rfl⟩
    have hall : ∀ᶠ u in 𝓝 (p e), ∀ j, j ≠ Sum.inr (Sum.inl ⟨e, he⟩) → β j u = 0 := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj : j = Sum.inr (Sum.inl ⟨e, he⟩)
      · exact Filter.Eventually.of_forall fun u h => absurd hj h
      · filter_upwards [hoff j hj] with u hu _ using hu
    filter_upwards [hall, (bc e).eventuallyEq_one, hG0 (p e) hpB'] with u hu h1 hGu
    have hGu' : G u = 0 := hGu
    have h1' : (bc e : M → ℝ) u = 1 := h1
    rw [hGu', sub_zero, Finset.sum_eq_single (Sum.inr (Sum.inl ⟨e, he⟩))
      (fun j _ hj => by rw [hu j hj, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
    change (bc e : M → ℝ) u * -Y e u = -Y e u
    rw [h1', one_mul]

theorem exists_globalFaceFunctions_kernel {ι ε : Type*} [Finite ι] [Finite ε]
    {K : Set M} (hK : IsCompact K) (B : ι → Set M) (hBc : ∀ f, IsClosed (B f))
    (hBK : ∀ f, B f ⊆ K) (hint : ∀ c ∈ K, (∀ f, c ∉ B f) → c ∈ interior K)
    (p : ε → M) (hp : Injective p) (a b : ε → ι) (hab : ∀ e, a e ≠ b e)
    (V : ε → Set M) (hV : ∀ e, IsOpen (V e)) (hpV : ∀ e, p e ∈ V e)
    (X Y : ε → M → ℝ) (hX : ∀ e, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (X e) (V e))
    (hY : ∀ e, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (Y e) (V e))
    (hX0 : ∀ e, X e (p e) = 0) (hY0 : ∀ e, Y e (p e) = 0)
    (hXr : ∀ e, ∀ c ∈ V e, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (X e) c ≠ 0)
    (hYr : ∀ e, ∀ c ∈ V e, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (Y e) c ≠ 0)
    (hXY : ∀ e, Surjective fun w : TangentSpace (𝓡 2) (p e) =>
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (X e) (p e) w, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (Y e) (p e) w))
    (hXY0 : ∀ e, ∀ c ∈ V e, X e c = 0 → Y e c = 0 → c = p e)
    (hKV : ∀ e, ∀ c ∈ V e, c ∈ K ↔ 0 ≤ X e c ∧ 0 ≤ Y e c)
    (hBa : ∀ e, ∀ c ∈ V e, c ∈ B (a e) ↔ c ∈ K ∧ X e c = 0)
    (hBb : ∀ e, ∀ c ∈ V e, c ∈ B (b e) ↔ c ∈ K ∧ Y e c = 0)
    (hBo : ∀ e g, g ≠ a e → g ≠ b e → Disjoint (B g) (V e))
    (htwo : ∀ c f g, f ≠ g → c ∈ B f → c ∈ B g → c ∈ range p)
    (hloc : ∀ f, ∀ c ∈ B f, (∀ g, g ≠ f → c ∉ B g) → ∃ U : Set M, IsOpen U ∧ c ∈ U ∧
      ∃ φ : M → ℝ, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ U ∧ mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧
        (∀ y ∈ U, y ∈ K ↔ φ y ≤ 0) ∧ (∀ y ∈ U, y ∈ K → (φ y = 0 ↔ y ∈ B f))) :
    ∃ (base : TopologicalSpace.Opens M) (fn : ι → M → ℝ),
      K ⊆ base ∧ (∀ f, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fn f) base) ∧
      (∀ f, ∀ c ∈ base, fn f c = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fn f) c ≠ 0) ∧
      K = {c | c ∈ base ∧ ∀ f, fn f c ≤ 0} ∧
      (∀ f, {c | c ∈ K ∧ fn f c = 0} = B f) ∧
      (∀ c ∈ base, Set.ncard {f | fn f c = 0} ≤ 2) ∧
      (∀ c ∈ base, ∀ f f', f ≠ f' → fn f c = 0 → fn f' c = 0 →
        Surjective fun w : TangentSpace (𝓡 2) c =>
          (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fn f) c w, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fn f') c w)) ∧
      (∀ c ∈ base, ∀ f f', f ≠ f' → fn f c = 0 → fn f' c = 0 →
        ∃ e, c = p e ∧ ((f = a e ∧ f' = b e) ∨ (f = b e ∧ f' = a e)) ∧
          ∀ f'', f'' ≠ f → f'' ≠ f' → fn f'' c < 0) ∧
      (∀ e, ∃ O : TopologicalSpace.Opens M, p e ∈ O ∧ (O : Set M) ⊆ (base : Set M) ∩ V e ∧
        ∀ c ∈ O, fn (a e) c = -X e c ∧ fn (b e) c = -Y e c) := by
  classical
  have hpK : ∀ e, p e ∈ K := fun e => (hKV e (p e) (hpV e)).2 ⟨(hX0 e).ge, (hY0 e).ge⟩
  have hFex : ∀ f, ∃ F : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ F ∧ (∀ c ∈ K, F c ≤ 0) ∧
      (∀ c ∈ K, F c = 0 ↔ c ∈ B f) ∧
      (∀ c ∈ B f, c ∉ range p → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) F c ≠ 0) ∧
      (∀ c ∈ B f, c ∉ range p → ∀ᶠ u in 𝓝 c, u ∉ K → 0 < F u) ∧
      (∀ e, a e = f → F =ᶠ[𝓝 (p e)] fun u => -X e u) ∧
      (∀ e, b e = f → F =ᶠ[𝓝 (p e)] fun u => -Y e u) := fun f =>
    exists_faceFunction hK (hBc f) (hBK f) f p hp a b hab V hV hpV X Y hX hY hX0 hY0 hXr hYr
      hXY0 hKV (fun e he => he ▸ hBa e) (fun e he => he ▸ hBb e)
      (fun e hpe => by
        by_contra h
        push Not at h
        exact Set.disjoint_left.1 (hBo e f (Ne.symm h.1) (Ne.symm h.2)) hpe (hpV e))
      (fun c hc hcP => hloc f c hc fun g hg hcg => hcP (htwo c f g (Ne.symm hg) hc hcg))
  choose F hFsm hFnp hFz hFr hFpos hFa hFb using hFex
  have hFneg : ∀ f, ∀ c ∈ K, c ∉ B f → F f c < 0 := fun f c hcK hcB =>
    lt_of_le_of_ne (hFnp f c hcK) fun h => hcB ((hFz f c hcK).1 h)
  have hOa : ∀ e, ∃ O : Set M, IsOpen O ∧ p e ∈ O ∧ O ⊆ V e ∧ ∀ u ∈ O,
      F (a e) u = -X e u ∧ F (b e) u = -Y e u := by
    intro e
    obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 (((hFa (a e) e rfl).and (hFb (b e) e rfl)).and
      ((hV e).mem_nhds (hpV e)))
    exact ⟨O, hOo, hpO, fun u hu => (hO u hu).2, fun u hu => (hO u hu).1⟩
  choose O hOo hpO hOV hOF using hOa
  have hderX : ∀ e, ∀ c ∈ O e, HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (F (a e)) c
      (-DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (X e) c) := by
    intro e c hc
    have hXd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (X e) c :=
      ((hX e c (hOV e hc)).contMDiffAt ((hV e).mem_nhds (hOV e hc))).mdifferentiableAt (by simp)
    have h : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (-(X e)) c (-DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (X e) c) :=
      hXd.hasMFDerivAt.neg
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(hOo e).mem_nhds hc] with u hu using (hOF e u hu).1
  have hderY : ∀ e, ∀ c ∈ O e, HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (F (b e)) c
      (-DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (Y e) c) := by
    intro e c hc
    have hYd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (Y e) c :=
      ((hY e c (hOV e hc)).contMDiffAt ((hV e).mem_nhds (hOV e hc))).mdifferentiableAt (by simp)
    have h : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (-(Y e)) c (-DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (Y e) c) :=
      hYd.hasMFDerivAt.neg
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(hOo e).mem_nhds hc] with u hu using (hOF e u hu).2
  let Good : M → Prop := fun c =>
    (∀ f, F f c = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (F f) c ≠ 0) ∧ (c ∉ K → ∃ f, 0 < F f c) ∧
      Set.ncard {f | F f c = 0} ≤ 2 ∧
      (∀ f f', f ≠ f' → F f c = 0 → F f' c = 0 →
        Surjective fun w : TangentSpace (𝓡 2) c =>
          (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (F f) c w, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (F f') c w)) ∧
      (∀ f f', f ≠ f' → F f c = 0 → F f' c = 0 →
        ∃ e, c = p e ∧ ((f = a e ∧ f' = b e) ∨ (f = b e ∧ f' = a e)) ∧
          ∀ f'', f'' ≠ f → f'' ≠ f' → F f'' c < 0)
  have hgood : ∀ c₀ ∈ K, ∀ᶠ c in 𝓝 c₀, Good c := by
    intro c₀ hc₀
    by_cases hcP : c₀ ∈ range p
    · obtain ⟨e, rfl⟩ := hcP
      have hothers : ∀ᶠ c in 𝓝 (p e), ∀ g, g ≠ a e → g ≠ b e → F g c < 0 := by
        rw [Filter.eventually_all]
        intro g
        by_cases hg : g ≠ a e ∧ g ≠ b e
        · have hlt : F g (p e) < 0 := hFneg g (p e) (hpK e)
            fun h => Set.disjoint_left.1 (hBo e g hg.1 hg.2) h (hpV e)
          filter_upwards [(hFsm g).continuous.continuousAt.eventually (gt_mem_nhds hlt)] with c hc
            _ _ using hc
        · push Not at hg
          exact Filter.Eventually.of_forall fun c h1 h2 => absurd (hg h1) h2
      filter_upwards [hothers, (hOo e).mem_nhds (hpO e)] with c hc hcO
      have hcV := hOV e hcO
      have hzero : ∀ f, F f c = 0 → f = a e ∨ f = b e := by
        intro f hf
        by_contra h
        push Not at h
        exact (hc f h.1 h.2).ne hf
      have hXz : F (a e) c = 0 → X e c = 0 := fun h => by
        rw [(hOF e c hcO).1] at h
        linarith
      have hYz : F (b e) c = 0 → Y e c = 0 := fun h => by
        rw [(hOF e c hcO).2] at h
        linarith
      refine ⟨fun f hf => ?_, fun hcK => ?_, ?_, fun f f' hff' hf hf' => ?_,
        fun f f' hff' hf hf' => ?_⟩
      · rcases hzero f hf with rfl | rfl
        · rw [(hderX e c hcO).mfderiv]
          exact neg_ne_zero.2 (hXr e c hcV)
        · rw [(hderY e c hcO).mfderiv]
          exact neg_ne_zero.2 (hYr e c hcV)
      · have h : ¬ (0 ≤ X e c ∧ 0 ≤ Y e c) := fun h => hcK ((hKV e c hcV).2 h)
        by_cases hXc : 0 ≤ X e c
        · refine ⟨b e, ?_⟩
          rw [(hOF e c hcO).2]
          have : Y e c < 0 := lt_of_not_ge fun hY' => h ⟨hXc, hY'⟩
          linarith
        · refine ⟨a e, ?_⟩
          rw [(hOF e c hcO).1]
          linarith
      · have hsub : {f | F f c = 0} ⊆ {a e, b e} := fun f hf => hzero f hf
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
      · have hpc : c = p e := by
          rcases hzero f hf with rfl | rfl <;> rcases hzero f' hf' with h' | h'
          · exact absurd h'.symm hff'
          · subst h'
            exact hXY0 e c hcV (hXz hf) (hYz hf')
          · subst h'
            exact hXY0 e c hcV (hXz hf') (hYz hf)
          · exact absurd h'.symm hff'
        subst hpc
        rcases hzero f hf with rfl | rfl <;> rcases hzero f' hf' with h' | h'
        · exact absurd h'.symm hff'
        · subst h'
          rw [(hderX e (p e) hcO).mfderiv, (hderY e (p e) hcO).mfderiv]
          intro r
          obtain ⟨w, hw⟩ := hXY e (-r.1, -r.2)
          refine ⟨w, ?_⟩
          have h1 := congrArg Prod.fst hw
          have h2 := congrArg Prod.snd hw
          simp only at h1 h2
          have h1' : DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (X e) (p e) w = -r.1 := h1
          have h2' : DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (Y e) (p e) w = -r.2 := h2
          refine Prod.ext ?_ ?_
          · change -(DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (X e) (p e) w) = r.1
            rw [h1']
            exact neg_neg _
          · change -(DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (Y e) (p e) w) = r.2
            rw [h2']
            exact neg_neg _
        · subst h'
          rw [(hderY e (p e) hcO).mfderiv, (hderX e (p e) hcO).mfderiv]
          intro r
          obtain ⟨w, hw⟩ := hXY e (-r.2, -r.1)
          refine ⟨w, ?_⟩
          have h1 := congrArg Prod.fst hw
          have h2 := congrArg Prod.snd hw
          simp only at h1 h2
          have h1' : DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (X e) (p e) w = -r.2 := h1
          have h2' : DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (Y e) (p e) w = -r.1 := h2
          refine Prod.ext ?_ ?_
          · change -(DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (Y e) (p e) w) = r.1
            rw [h2']
            exact neg_neg _
          · change -(DifferentialGeometry.Topology.Manifold.mderivR (𝓡 2) (X e) (p e) w) = r.2
            rw [h1']
            exact neg_neg _
        · exact absurd h'.symm hff'
      · have hpc : c = p e := by
          rcases hzero f hf with rfl | rfl <;> rcases hzero f' hf' with h' | h'
          · exact absurd h'.symm hff'
          · subst h'
            exact hXY0 e c hcV (hXz hf) (hYz hf')
          · subst h'
            exact hXY0 e c hcV (hXz hf') (hYz hf)
          · exact absurd h'.symm hff'
        refine ⟨e, hpc, ?_, ?_⟩
        · rcases hzero f hf with rfl | rfl <;> rcases hzero f' hf' with h' | h'
          · exact absurd h'.symm hff'
          · exact Or.inl ⟨rfl, h'⟩
          · exact Or.inr ⟨rfl, h'⟩
          · exact absurd h'.symm hff'
        · intro f'' h1 h2
          refine hc f'' ?_ ?_
          · rintro rfl
            rcases hzero f hf with h3 | h3 <;> rcases hzero f' hf' with h4 | h4
            · exact hff' (h3.trans h4.symm)
            · exact h1 h3.symm
            · exact h2 h4.symm
            · exact hff' (h3.trans h4.symm)
          · rintro rfl
            rcases hzero f hf with h3 | h3 <;> rcases hzero f' hf' with h4 | h4
            · exact hff' (h3.trans h4.symm)
            · exact h2 h4.symm
            · exact h1 h3.symm
            · exact hff' (h3.trans h4.symm)
    · by_cases hcB : ∃ f, c₀ ∈ B f
      · obtain ⟨f, hf⟩ := hcB
        have hsing : ∀ g, g ≠ f → c₀ ∉ B g := fun g hg hcg => hcP (htwo c₀ f g (Ne.symm hg) hf hcg)
        have hothers : ∀ᶠ c in 𝓝 c₀, ∀ g, g ≠ f → F g c < 0 := by
          rw [Filter.eventually_all]
          intro g
          by_cases hg : g = f
          · exact Filter.Eventually.of_forall fun c h => absurd hg h
          · have hlt := hFneg g c₀ hc₀ (hsing g hg)
            filter_upwards [(hFsm g).continuous.continuousAt.eventually (gt_mem_nhds hlt)] with c hc
              _ using hc
        filter_upwards [hothers, hFpos f c₀ hf hcP,
          (Set.finite_range p).isClosed.isOpen_compl.mem_nhds hcP] with c hc hcpos hcP'
        have hzero : ∀ g, F g c = 0 → g = f := fun g hg => by
          by_contra h
          exact (hc g h).ne hg
        have hcK : F f c = 0 → c ∈ K := fun h => by
          by_contra hK'
          exact (hcpos hK').ne' h
        refine ⟨fun g hg => ?_, fun hK' => ⟨f, hcpos hK'⟩, ?_, fun g g' hgg' hg hg' => ?_,
          fun g g' hgg' hg hg' => ?_⟩
        · obtain rfl := hzero g hg
          exact hFr g c ((hFz g c (hcK hg)).1 hg) hcP'
        · have hsub : {g | F g c = 0} ⊆ {f} := fun g hg => hzero g hg
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton]; omega)
        · exact absurd ((hzero g hg).trans (hzero g' hg').symm) hgg'
        · exact absurd ((hzero g hg).trans (hzero g' hg').symm) hgg'
      · push Not at hcB
        have hall : ∀ᶠ c in 𝓝 c₀, ∀ g, F g c < 0 := by
          rw [Filter.eventually_all]
          intro g
          exact (hFsm g).continuous.continuousAt.eventually (gt_mem_nhds (hFneg g c₀ hc₀ (hcB g)))
        filter_upwards [hall, isOpen_interior.mem_nhds (hint c₀ hc₀ hcB)] with c hc hcK
        refine ⟨fun g hg => absurd hg (hc g).ne, fun h => absurd (interior_subset hcK) h, ?_,
          fun g _ _ hg _ => absurd hg (hc g).ne, fun g _ _ hg _ => absurd hg (hc g).ne⟩
        have hemp : {g | F g c = 0} = ∅ := Set.eq_empty_of_forall_notMem fun g hg => (hc g).ne hg
        rw [hemp, Set.ncard_empty]
        omega
  have hKb : K ⊆ interior {c | Good c} := fun c hc =>
    mem_interior_iff_mem_nhds.2 (hgood c hc)
  have hG : ∀ c ∈ interior {c | Good c}, Good c := fun c hc =>
    (interior_subset hc : c ∈ {c | Good c})
  refine ⟨⟨interior {c | Good c}, isOpen_interior⟩, F, hKb, fun f => (hFsm f).contMDiffOn,
    fun f c hc => (hG c hc).1 f, ?_, fun f => ?_, fun c hc => (hG c hc).2.2.1,
    fun c hc => (hG c hc).2.2.2.1, fun c hc => (hG c hc).2.2.2.2, fun e => ?_⟩
  · ext c
    constructor
    · intro hc
      exact ⟨hKb hc, fun f => hFnp f c hc⟩
    · rintro ⟨hcb, hle⟩
      by_contra hcK
      obtain ⟨f, hf⟩ := (hG c hcb).2.1 hcK
      linarith [hle f]
  · ext c
    constructor
    · rintro ⟨hcK, h0⟩
      exact (hFz f c hcK).1 h0
    · intro hc
      exact ⟨hBK f hc, (hFz f c (hBK f hc)).2 hc⟩
  · refine ⟨⟨interior {c | Good c} ∩ O e, isOpen_interior.inter (hOo e)⟩, ⟨hKb (hpK e), hpO e⟩,
      fun c hc => ⟨hc.1, hOV e hc.2⟩, fun c hc => hOF e c hc.2⟩

end DifferentialGeometry.Geometry.Boundary.DefiningFunction
