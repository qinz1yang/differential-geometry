module

public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.FiniteOrder.Suspension
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.Isotopy.GraphMap

public section

set_option autoImplicit false
open scoped Manifold ContDiff Topology
open Set Function Filter Bundle DifferentialGeometry.Analysis.ODE
noncomputable section
namespace DifferentialGeometry.Topology.Manifold.Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem contMDiff_timeSection :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      (fun p : ℝ × N => (⟨p, ((1 : ℝ), (0 : E))⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × N))) := by
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × N => (⟨q.2, (fun (_ : ℝ) (_ : N) => (0 : E)) q.1 q.2⟩ : TangentBundle I N)) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := N))).comp contMDiff_snd
  exact contMDiff_autonomizedFlowVF_section (fun (_ : ℝ) (_ : N) => (0 : E)) h0

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem contMDiffOn_timeDerivative {F : ℝ × N → M} {s : Set (ℝ × N)} (hs : IsOpen s)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ F s) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × N => (⟨F p, mfderiv (𝓘(ℝ, ℝ).prod I) I F p ((1 : ℝ), (0 : E))⟩ :
        TangentBundle I M)) s := by
  have hT := hF.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hs.uniqueMDiffOn
  have hσ := (contMDiff_timeSection (I := I) (N := N)).contMDiffOn (s := s)
  have := hT.comp hσ (fun p hp => hp)
  refine this.congr fun p hp => ?_
  simp only [Function.comp, tangentMapWithin, mfderivWithin_of_isOpen hs hp]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
private theorem smul_section_contMDiffWithinAt
    (X : ℝ → ∀ x : M, TangentSpace I x) (ρ : ℝ × M → ℝ)
    {u : Set (ℝ × M)} {q₀ : ℝ × M}
    (hρ : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ ρ u q₀)
    (hX : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)) u q₀) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (ρ q • X q.1 q.2) : TangentBundle I M))
      u q₀ := by
  rw [Bundle.contMDiffWithinAt_totalSpace_iff] at hX ⊢
  obtain ⟨hXproj, hXfib⟩ := hX
  refine ⟨hXproj, ?_⟩
  set e := trivializationAt E (TangentSpace I) (q₀.2) with he
  have hfib := hρ.smul hXfib
  have hbase : ContinuousWithinAt (fun q : ℝ × M => q.2) u q₀ :=
    continuous_snd.continuousWithinAt
  have hmem : e.baseSet ∈ 𝓝 (q₀.2) :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' q₀.2)
  have hpre : (fun q : ℝ × M => q.2) ⁻¹' e.baseSet ∈ 𝓝[u] q₀ := hbase hmem
  refine hfib.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hpre] with x hx
    simpa using (e.linear ℝ hx).2 (ρ x) (X x.1 x.2)
  · simpa using
      (e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' q₀.2)).2 (ρ q₀) (X q₀.1 q₀.2)

private theorem exists_localField [T2Space M]
    {F : ℝ × N → M} {J : Set ℝ} {U : Set N} (hJ : IsOpen J) (hU : IsOpen U)
    {K : Set N} (hK : IsCompact K) (hKU : K ⊆ U) {c d : ℝ}
    (hJcd : Icc c d ⊆ J)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ F (J ×ˢ U))
    (himm : ∀ t ∈ J, ∀ x ∈ U, Function.Injective (mfderiv I I (fun y => F (t, y)) x))
    (hinj : ∀ t ∈ J, InjOn (fun y => F (t, y)) K) :
    ∃ (T : Set (ℝ × M)) (X : ℝ → ∀ y : M, TangentSpace I y), IsOpen T ∧
      DifferentialGeometry.Topology.Manifold.Isotopy.graphMap F '' (Icc c d ×ˢ K) ⊆ T ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
        (fun q : ℝ × M => (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)) T ∧
      ∀ s ∈ Icc c d, ∀ x ∈ K,
        X s (F (s, x)) = mfderiv (𝓘(ℝ, ℝ).prod I) I F (s, x) ((1 : ℝ), (0 : E)) := by
  classical
  have hopen : IsOpen (J ×ˢ U) := hJ.prod hU
  set S : Set (ℝ × N) := Icc c d ×ˢ K with hSdef
  by_cases hSne : S.Nonempty
  swap
  · have : S = ∅ := not_nonempty_iff_eq_empty.mp hSne
    refine ⟨∅, fun _ _ => 0, isOpen_empty, by simp [this], fun q hq => hq.elim, ?_⟩
    intro s hs x hx
    exact absurd ⟨(s, x), hs, hx⟩ hSne
  have hSc : IsCompact S := isCompact_Icc.prod hK
  have hSJU : S ⊆ J ×ˢ U := prod_mono hJcd hKU
  have hloc : IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (DifferentialGeometry.Topology.Manifold.Isotopy.graphMap F) S := fun p =>
    isLocalDiffeomorphAt_graphMap hJ hU hF himm (hSJU p.2)
  have hinjG : InjOn (DifferentialGeometry.Topology.Manifold.Isotopy.graphMap F) S := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩ ⟨t', x'⟩ ⟨ht', hx'⟩ h
    have h1 : t = t' := (Prod.ext_iff.mp h).1
    subst h1
    have h2 : F (t, x) = F (t, x') := (Prod.ext_iff.mp h).2
    exact Prod.ext rfl (hinj t (hJcd ht) hx hx' h2)
  obtain ⟨Φ0, hSΦ0, hΦ0⟩ := DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hloc hSc hSne hinjG
  let Φ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ0 (J ×ˢ U) hopen
  have hΦapp : ∀ p, Φ p = DifferentialGeometry.Topology.Manifold.Isotopy.graphMap F p := fun p => congrFun hΦ0 p
  have hΦsrc : Φ.source = Φ0.source ∩ (J ×ˢ U) := rfl
  have hSΦ : S ⊆ Φ.source := fun p hp => by rw [hΦsrc]; exact ⟨hSΦ0 hp, hSJU hp⟩
  have hsrcJU : Φ.source ⊆ J ×ˢ U := fun p hp => by rw [hΦsrc] at hp; exact hp.2
  have hS'T : DifferentialGeometry.Topology.Manifold.Isotopy.graphMap F '' S ⊆ Φ.target := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← hΦapp]
    exact Φ.toPartialEquiv.map_source (hSΦ hp)
  let X : ℝ → ∀ y : M, TangentSpace I y := fun s y =>
    (mfderiv (𝓘(ℝ, ℝ).prod I) I F (Φ.toPartialEquiv.symm (s, y)) ((1 : ℝ), (0 : E)) : E)
  have hinv : ∀ q ∈ Φ.target, F (Φ.toPartialEquiv.symm q) = q.2 := by
    intro q hq
    have := hΦapp (Φ.toPartialEquiv.symm q)
    rw [Φ.toPartialEquiv.right_inv hq] at this
    exact (Prod.ext_iff.mp this).2.symm
  refine ⟨Φ.target, X, Φ.open_target, hS'T, ?_, ?_⟩
  · have hT := contMDiffOn_timeDerivative hopen hF
    have hΦinv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ Φ.toPartialEquiv.symm Φ.target :=
      Φ.contMDiffOn_invFun
    have hc := hT.comp hΦinv (fun q hq => hsrcJU (Φ.toPartialEquiv.map_target hq))
    refine hc.congr fun q hq => ?_
    simp only [Function.comp]
    have h1 := hinv q hq
    refine Bundle.TotalSpace.ext ?_ ?_
    · exact h1.symm
    · rfl
  · intro s hs x hx
    have hp : (s, x) ∈ S := ⟨hs, hx⟩
    have h2 : Φ.toPartialEquiv.symm (s, F (s, x)) = (s, x) := by
      have := Φ.toPartialEquiv.left_inv (hSΦ hp)
      rw [hΦapp] at this
      exact this
    change (mfderiv (𝓘(ℝ, ℝ).prod I) I F (Φ.toPartialEquiv.symm (s, F (s, x)))
      ((1 : ℝ), (0 : E)) : E) = _
    rw [h2]

omit [I.Boundaryless] in
private theorem exists_bumpSection [T2Space M] [SigmaCompactSpace M]
    {T : Set (ℝ × M)} (hT : IsOpen T) {S' : Set (ℝ × M)} (hS'c : IsCompact S') (hS'T : S' ⊆ T)
    {X : ℝ → ∀ y : M, TangentSpace I y}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M => (⟨q.2, X q.1 q.2⟩ : TangentBundle I M)) T) :
    ∃ (Z : ℝ → ∀ y : M, TangentSpace I y) (L : Set (ℝ × M)), IsCompact L ∧ L ⊆ T ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
        (fun q : ℝ × M => (⟨q.2, Z q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ s y, (s, y) ∉ L → Z s y = 0) ∧ ∀ s y, (s, y) ∈ S' → Z s y = X s y := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  obtain ⟨L, hLc, hS'L, hLT⟩ := exists_compact_between hS'c hT hS'T
  obtain ⟨ρ, hρ1, hρ0, hρ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, ℝ).prod I) (n := ⊤) hS'c.isClosed hS'L
  have hsuppρ : tsupport (fun q => ρ q) ⊆ L := by
    refine closure_minimal ?_ hLc.isClosed
    intro q hq
    by_contra hqL
    exact hq (hρ0 q hqL)
  have hρsm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => ρ q) := ρ.contMDiff
  refine ⟨fun s y => ρ (s, y) • X s y, L, hLc, hLT, ?_, ?_, ?_⟩
  · have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (ρ q • X q.1 q.2) : TangentBundle I M))
        T := fun q hq =>
      smul_section_contMDiffWithinAt X (fun q => ρ q) ((hρsm q).contMDiffWithinAt) (hX q hq)
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (ρ q • X q.1 q.2) : TangentBundle I M))
        (tsupport (fun q : ℝ × M => ρ q))ᶜ := by
      have hzero : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
          (fun q : ℝ × M => (TotalSpace.mk' E q.2 (0 : TangentSpace I q.2) : TangentBundle I M))
          (tsupport (fun q : ℝ × M => ρ q))ᶜ :=
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := M))).comp
          contMDiff_snd).contMDiffOn
      refine hzero.congr ?_
      intro q hq
      have hη0 : ρ q = 0 := by
        have hnotsupp : q ∉ Function.support (fun q : ℝ × M => ρ q) :=
          fun hc => hq (subset_tsupport _ hc)
        simpa [Function.mem_support] using hnotsupp
      simp [hη0]
    have hcover : T ∪ (tsupport (fun q : ℝ × M => ρ q))ᶜ = Set.univ := by
      refine Set.eq_univ_of_forall (fun q => ?_)
      by_cases h : q ∈ tsupport (fun q : ℝ × M => ρ q)
      · exact Or.inl (hLT (hsuppρ h))
      · exact Or.inr h
    exact contMDiff_of_contMDiffOn_union_of_isOpen h1 h2 hcover hT
      (isClosed_tsupport _).isOpen_compl
  · intro s y hy
    have : ρ (s, y) = 0 := hρ0 (s, y) hy
    simp [this]
  · intro s y hy
    have h1 : ρ (s, y) = 1 := hρ1.self_of_nhdsSet _ hy
    change ρ (s, y) • X s y = X s y
    rw [h1, one_smul]

theorem exists_velocityField [T2Space M] [SigmaCompactSpace M]
    {F : ℝ × N → M} {J : Set ℝ} {U : Set N} (hJ : IsOpen J) (hU : IsOpen U)
    {K : Set N} (hK : IsCompact K) (hKU : K ⊆ U) {c d : ℝ}
    (hJcd : Icc c d ⊆ J)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ F (J ×ˢ U))
    (himm : ∀ t ∈ J, ∀ x ∈ U, Function.Injective (mfderiv I I (fun y => F (t, y)) x))
    (hinj : ∀ t ∈ J, InjOn (fun y => F (t, y)) K) :
    ∃ (W : ℝ → ∀ y : M, TangentSpace I y) (C : Set M), IsCompact C ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
        (fun q : ℝ × M => (⟨q.2, W q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ s y, y ∉ C → W s y = 0) ∧
      ∀ s ∈ Icc c d, ∀ x ∈ K,
        W s (F (s, x)) = mfderiv (𝓘(ℝ, ℝ).prod I) I F (s, x) ((1 : ℝ), (0 : E)) := by
  obtain ⟨T, X, hT, hST, hXsm, hXval⟩ := exists_localField hJ hU hK hKU hJcd hF himm hinj
  have hS'c : IsCompact (DifferentialGeometry.Topology.Manifold.Isotopy.graphMap F '' (Icc c d ×ˢ K)) := by
    have hGcont : ContinuousOn (DifferentialGeometry.Topology.Manifold.Isotopy.graphMap F) (J ×ˢ U) :=
      (contMDiffOn_fst.prodMk hF).continuousOn
    exact (isCompact_Icc.prod hK).image_of_continuousOn
      (hGcont.mono (prod_mono hJcd hKU))
  obtain ⟨Z, L, hLc, hLT, hZsm, hZ0, hZX⟩ := exists_bumpSection hT hS'c hST hXsm
  refine ⟨Z, Prod.snd '' L, hLc.image continuous_snd, hZsm, ?_, ?_⟩
  · intro s y hy
    exact hZ0 s y (fun h => hy ⟨(s, y), h, rfl⟩)
  · intro s hs x hx
    rw [hZX s (F (s, x)) ⟨(s, x), ⟨hs, hx⟩, rfl⟩]
    exact hXval s hs x hx

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem add_section_contMDiffWithinAt
    (X Y : ℝ → ∀ x : M, TangentSpace I x)
    {u : Set (ℝ × M)} {q₀ : ℝ × M}
    (hX : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)) u q₀)
    (hY : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y q.1 q.2) : TangentBundle I M)) u q₀) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2 + Y q.1 q.2) : TangentBundle I M))
      u q₀ := by
  rw [Bundle.contMDiffWithinAt_totalSpace_iff] at hX hY ⊢
  obtain ⟨hXproj, hXfib⟩ := hX
  obtain ⟨-, hYfib⟩ := hY
  refine ⟨hXproj, ?_⟩
  set e := trivializationAt E (TangentSpace I) (q₀.2) with he
  have hfib := hXfib.add hYfib
  have hbase : ContinuousWithinAt (fun q : ℝ × M => q.2) u q₀ :=
    continuous_snd.continuousWithinAt
  have hmem : e.baseSet ∈ 𝓝 (q₀.2) :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' q₀.2)
  have hpre : (fun q : ℝ × M => q.2) ⁻¹' e.baseSet ∈ 𝓝[u] q₀ := hbase hmem
  refine hfib.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hpre] with x hx
    simpa using (e.linear ℝ hx).1 (X x.1 x.2) (Y x.1 x.2)
  · simpa using
      (e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' q₀.2)).1 (X q₀.1 q₀.2) (Y q₀.1 q₀.2)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem contMDiff_finset_sum_section {ι : Type*}
    (Z : ι → ℝ → ∀ x : M, TangentSpace I x)
    (hZ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M => (⟨q.2, Z i q.1 q.2⟩ : TangentBundle I M))) (s : Finset ι) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M => (⟨q.2, ∑ i ∈ s, Z i q.1 q.2⟩ : TangentBundle I M)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
        (fun q : ℝ × M => (⟨q.2, (0 : TangentSpace I q.2)⟩ : TangentBundle I M)) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := M))).comp contMDiff_snd
    simp only [Finset.sum_empty]
    exact h0
  | insert j s hj ih =>
    intro q
    have h := add_section_contMDiffWithinAt (I := I) (Z j) (fun t y => ∑ i ∈ s, Z i t y)
      (u := univ) (q₀ := q) (hZ j q).contMDiffWithinAt (ih q).contMDiffWithinAt
    simp only [Finset.sum_insert hj]
    exact contMDiffWithinAt_univ.mp h

variable {ι : Type*} [Finite ι] {N : ι → Type*}
  [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)] [∀ i, IsManifold I ∞ (N i)]

theorem exists_velocityField_multi [T2Space M] [SigmaCompactSpace M]
    {F : ∀ i, ℝ × N i → M} {J : Set ℝ} {U : ∀ i, Set (N i)} (hJ : IsOpen J)
    (hU : ∀ i, IsOpen (U i))
    {K : ∀ i, Set (N i)} (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i) {c d : ℝ}
    (hJcd : Icc c d ⊆ J)
    (hF : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (F i) (J ×ˢ U i))
    (himm : ∀ i, ∀ t ∈ J, ∀ x ∈ U i, Function.Injective (mfderiv I I (fun y => F i (t, y)) x))
    (hinj : ∀ i, ∀ t ∈ J, InjOn (fun y => F i (t, y)) (K i))
    (hdisj : ∀ i j, i ≠ j → ∀ t ∈ Icc c d, ∀ x ∈ K i, ∀ x' ∈ K j, F i (t, x) ≠ F j (t, x')) :
    ∃ (W : ℝ → ∀ y : M, TangentSpace I y) (C : Set M), IsCompact C ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
        (fun q : ℝ × M => (⟨q.2, W q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ s y, y ∉ C → W s y = 0) ∧
      ∀ i, ∀ s ∈ Icc c d, ∀ x ∈ K i,
        W s (F i (s, x)) = mfderiv (𝓘(ℝ, ℝ).prod I) I (F i) (s, x) ((1 : ℝ), (0 : E)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose T X hT hST hXsm hXval using fun i =>
    exists_localField hJ (hU i) (hK i) (hKU i) hJcd (hF i) (himm i) (hinj i)
  let S' : ∀ i, Set (ℝ × M) := fun i => DifferentialGeometry.Topology.Manifold.Isotopy.graphMap (F i) '' (Icc c d ×ˢ K i)
  have hS'c : ∀ i, IsCompact (S' i) := fun i => by
    have hGcont : ContinuousOn (DifferentialGeometry.Topology.Manifold.Isotopy.graphMap (F i)) (J ×ˢ U i) :=
      (contMDiffOn_fst.prodMk (hF i)).continuousOn
    exact (isCompact_Icc.prod (hK i)).image_of_continuousOn
      (hGcont.mono (prod_mono hJcd (hKU i)))
  have hS'disj : ∀ i j, i ≠ j → ∀ q, q ∈ S' i → q ∉ S' j := by
    rintro i j hij _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩ ⟨⟨t', x'⟩, ⟨ht', hx'⟩, h⟩
    have h1 : t' = t := (Prod.ext_iff.mp h).1
    subst h1
    exact hdisj i j hij t' ht x hx x' hx' (Prod.ext_iff.mp h).2.symm
  let A : ι → Set (ℝ × M) := fun i => ⋃ j : {j // j ≠ i}, S' j
  have hAc : ∀ i, IsCompact (A i) := fun i => isCompact_iUnion fun j => hS'c j
  let T' : ι → Set (ℝ × M) := fun i => T i ∩ (A i)ᶜ
  have hT' : ∀ i, IsOpen (T' i) := fun i => (hT i).inter (hAc i).isClosed.isOpen_compl
  have hS'T' : ∀ i, S' i ⊆ T' i := fun i q hq =>
    ⟨hST i hq, fun hA => by
      obtain ⟨⟨j, hj⟩, hqj⟩ := Set.mem_iUnion.mp hA
      exact hS'disj i j (Ne.symm hj) q hq hqj⟩
  choose Z L hLc hLT hZsm hZ0 hZX using fun i =>
    exists_bumpSection (hT' i) (hS'c i) (hS'T' i) ((hXsm i).mono inter_subset_left)
  refine ⟨fun s y => ∑ i, Z i s y, ⋃ i, Prod.snd '' L i,
    isCompact_iUnion fun i => (hLc i).image continuous_snd,
    contMDiff_finset_sum_section Z hZsm Finset.univ, ?_, ?_⟩
  · intro s y hy
    refine Finset.sum_eq_zero fun i _ => hZ0 i s y (fun h => hy (Set.mem_iUnion.mpr ⟨i, _, h, rfl⟩))
  · intro i s hs x hx
    have hq : (s, F i (s, x)) ∈ S' i := ⟨(s, x), ⟨hs, hx⟩, rfl⟩
    change ∑ j, Z j s (F i (s, x)) = _
    rw [Finset.sum_eq_single i]
    · rw [hZX i s (F i (s, x)) hq]
      exact hXval i s hs x hx
    · intro j _ hji
      refine hZ0 j s (F i (s, x)) fun hL => ?_
      exact (hLT j hL).2 (Set.mem_iUnion.mpr ⟨⟨i, Ne.symm hji⟩, hq⟩)
    · exact fun h => absurd (Finset.mem_univ i) h

end DifferentialGeometry.Topology.Manifold.Isotopy
