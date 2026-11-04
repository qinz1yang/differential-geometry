module

public import DifferentialGeometry.Topology.Manifold.FamilyIsotopyMain
public import DifferentialGeometry.Topology.Homeomorph.OpenEmbeddingExtension

@[expose] public section

set_option autoImplicit false
open scoped Manifold ContDiff Topology
open Set Function Filter Bundle DifferentialGeometry.Analysis.ODE
noncomputable section
namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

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
  rw [Bundle.contMDiffWithinAt_totalSpace] at hX hY ⊢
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
theorem contMDiff_finset_sum_section {ι : Type*} [DecidableEq ι]
    (Z : ι → ℝ → ∀ x : M, TangentSpace I x)
    (hZ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M => (⟨q.2, Z i q.1 q.2⟩ : TangentBundle I M))) (s : Finset ι) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M => (⟨q.2, ∑ i ∈ s, Z i q.1 q.2⟩ : TangentBundle I M)) := by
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

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → Type*}
  [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)] [∀ i, IsManifold I ∞ (N i)]

theorem exists_field_multi [T2Space M] [SigmaCompactSpace M]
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
        W s (F i (s, x)) = mfderiv (𝓘(ℝ, ℝ).prod I) I (F i) (s, x) ((1 : ℝ), (0 : E)) :=
  let _ : DecidableEq ι := ‹DecidableEq ι›
  DifferentialGeometry.Topology.Manifold.Isotopy.exists_velocityField_multi hJ hU hK hKU hJcd hF himm hinj hdisj

theorem exists_ambient_isotopy_of_smooth_families [T2Space M] [SigmaCompactSpace M]
    {F : ∀ i, ℝ × N i → M} {J : Set ℝ} {U : ∀ i, Set (N i)} (hJ : IsOpen J)
    (hU : ∀ i, IsOpen (U i))
    {K : ∀ i, Set (N i)} (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i) {a b : ℝ}
    (hab : a ≤ b) (hJab : Icc a b ⊆ J)
    (hF : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (F i) (J ×ˢ U i))
    (himm : ∀ i, ∀ t ∈ J, ∀ x ∈ U i, Function.Injective (mfderiv I I (fun y => F i (t, y)) x))
    (hinj : ∀ i, ∀ t ∈ J, InjOn (fun y => F i (t, y)) (K i))
    (hdisj : ∀ i j, i ≠ j → ∀ t ∈ J, ∀ x ∈ K i, ∀ x' ∈ K j, F i (t, x) ≠ F j (t, x')) :
    ∃ (Φ : ℝ → ℝ → M → M) (C : Set M), IsCompact C ∧
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
        (fun q : (ℝ × ℝ) × M => Φ q.1.1 q.1.2 q.2) ∧
      (∀ s y, Φ s s y = y) ∧ (∀ s t u y, Φ t u (Φ s t y) = Φ s u y) ∧
      (∀ s t y, y ∉ C → Φ s t y = y) ∧
      ∀ i, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x ∈ K i, Φ s t (F i (s, x)) = F i (t, x) :=
  let _ : DecidableEq ι := ‹DecidableEq ι›
  DifferentialGeometry.Topology.Manifold.Isotopy.exists_ambient_isotopy_of_smooth_families hJ hU hK hKU hab hJab hF himm hinj hdisj

omit [DecidableEq ι] in
theorem exists_ambient_homeo_of_smooth_families [T2Space M] [SigmaCompactSpace M]
    {F : ∀ i, ℝ × N i → M} {J : Set ℝ} {U : ∀ i, Set (N i)} (hJ : IsOpen J)
    (hU : ∀ i, IsOpen (U i))
    {K : ∀ i, Set (N i)} (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i) {a b : ℝ}
    (hab : a ≤ b) (hJab : Icc a b ⊆ J)
    (hF : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (F i) (J ×ˢ U i))
    (himm : ∀ i, ∀ t ∈ J, ∀ x ∈ U i, Function.Injective (mfderiv I I (fun y => F i (t, y)) x))
    (hinj : ∀ i, ∀ t ∈ J, InjOn (fun y => F i (t, y)) (K i))
    (hdisj : ∀ i j, i ≠ j → ∀ t ∈ J, ∀ x ∈ K i, ∀ x' ∈ K j, F i (t, x) ≠ F j (t, x'))
    {Ys Yt : Type*} [TopologicalSpace Ys] [TopologicalSpace Yt] [T2Space Ys]
    {ιs : M → Ys} {ιt : M → Yt} (hιs : Topology.IsOpenEmbedding ιs) (e : Ys ≃ₜ Yt)
    (he : ∀ p, e (ιs p) = ιt p) (fs : ∀ i, N i → Ys) (ft : ∀ i, N i → Yt) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hfs : ∀ i, ∀ x ∈ K i, fs i x = ιs (F i (s, x)))
    (hft : ∀ i, ∀ x ∈ K i, ft i x = ιt (F i (t, x))) :
    ∃ Φ : Ys ≃ₜ Yt, ∀ i, ∀ x ∈ K i, Φ (fs i x) = ft i x := by
  obtain ⟨Ψ, C, hCc, hsm, hself, hcoc, hsupp, hmap⟩ :=
    DifferentialGeometry.Topology.Manifold.Isotopy.exists_ambient_isotopy_of_smooth_families
      hJ hU hK hKU hab hJab hF himm hinj hdisj
  let ψ : M ≃ₜ M := DifferentialGeometry.Topology.Manifold.Isotopy.isotopyHomeo Ψ hsm.continuous hself hcoc s t
  obtain ⟨ψ', hψ', -⟩ := Topology.Homeomorph.exists_extension_of_isOpenEmbedding hιs hCc ψ (fun x hx => hsupp s t x hx)
  refine ⟨ψ'.trans e, fun i x hx => ?_⟩
  change e (ψ' (fs i x)) = ft i x
  rw [hfs i x hx, hψ', he, hft i x hx]
  exact congrArg ιt (hmap i s hs t ht x hx)

end DifferentialGeometry.RicciFlow.LongTime
