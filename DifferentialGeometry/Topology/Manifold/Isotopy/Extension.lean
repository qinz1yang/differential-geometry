module

public import Mathlib.Topology.MetricSpace.Thickening
public import DifferentialGeometry.Topology.Manifold.FamilyIsotopyFlow
public import DifferentialGeometry.Topology.Manifold.Isotopy.VelocityField
public import DifferentialGeometry.Topology.Manifold.Isotopy.Homeomorph
public import DifferentialGeometry.Topology.Homeomorph.OpenEmbeddingExtension

@[expose] public section

set_option autoImplicit false
open scoped Manifold ContDiff Topology
open Set Function Filter Bundle DifferentialGeometry.Analysis.ODE
noncomputable section
namespace DifferentialGeometry.Topology.Manifold.Isotopy

private theorem exists_thickening_Icc_subset {J : Set ℝ} (hJ : IsOpen J) {a b : ℝ} (hab : a ≤ b)
    (hJab : Icc a b ⊆ J) : ∃ δ : ℝ, 0 < δ ∧ Icc (a - 2 * δ) (b + 2 * δ) ⊆ J := by
  obtain ⟨ε, hε, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open hJ hJab
  refine ⟨ε / 2, by positivity, fun y hy => hsub ?_⟩
  have h1 := hy.1
  have h2 := hy.2
  refine Metric.mem_cthickening_of_dist_le y (max a (min y b)) ε _
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩ ?_
  rw [Real.dist_eq, abs_le]
  constructor <;> rcases le_total y b with h | h <;> rcases le_total a y with h' | h' <;>
    simp [*] <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_ambient_isotopy_of_smooth_family [T2Space M] [SigmaCompactSpace M]
    {F : ℝ × N → M} {J : Set ℝ} {U : Set N} (hJ : IsOpen J) (hU : IsOpen U)
    {K : Set N} (hK : IsCompact K) (hKU : K ⊆ U) {a b : ℝ} (hab : a ≤ b)
    (hJab : Icc a b ⊆ J)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ F (J ×ˢ U))
    (himm : ∀ t ∈ J, ∀ x ∈ U, Function.Injective (mfderiv I I (fun y => F (t, y)) x))
    (hinj : ∀ t ∈ J, InjOn (fun y => F (t, y)) K) :
    ∃ (Φ : ℝ → ℝ → M → M) (C : Set M), IsCompact C ∧
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
        (fun q : (ℝ × ℝ) × M => Φ q.1.1 q.1.2 q.2) ∧
      (∀ s y, Φ s s y = y) ∧ (∀ s t u y, Φ t u (Φ s t y) = Φ s u y) ∧
      (∀ s t y, y ∉ C → Φ s t y = y) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x ∈ K, Φ s t (F (s, x)) = F (t, x) := by
  obtain ⟨δ, hδ, hJ2⟩ := exists_thickening_Icc_subset hJ hab hJab
  obtain ⟨W, C, hCc, hWsm, hWsupp, hWF⟩ := exists_velocityField hJ hU hK hKU
    (c := a - 2 * δ) (d := b + 2 * δ) hJ2 hF himm hinj
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ :=
    DifferentialGeometry.RicciFlow.LongTime.exists_ambient_isotopy_of_field hJ hU hKU hδ hab hJ2 hF
      W hCc hWsm hWsupp hWF
  exact ⟨Φ, C, hCc, h1, h2, h3, h4, h5⟩

variable {ι : Type*} [Finite ι] {N : ι → Type*}
  [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)] [∀ i, IsManifold I ∞ (N i)]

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
      ∀ i, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x ∈ K i, Φ s t (F i (s, x)) = F i (t, x) := by
  obtain ⟨δ, hδ, hJ2⟩ := exists_thickening_Icc_subset hJ hab hJab
  obtain ⟨W, C, hCc, hWsm, hWsupp, hWF⟩ := exists_velocityField_multi hJ hU hK hKU
    (c := a - 2 * δ) (d := b + 2 * δ) hJ2 hF himm hinj
    (fun i j hij t ht => hdisj i j hij t (hJ2 ht))
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ :=
    DifferentialGeometry.RicciFlow.LongTime.exists_flow_of_reparamField W hCc hWsm hWsupp
      (DifferentialGeometry.RicciFlow.LongTime.contDiff_timeReparam a b δ)
  refine ⟨Φ, C, hCc, h1, h2, h3, h4, ?_⟩
  intro i s hs t ht x hx
  have := h5 (fun τ => F i (DifferentialGeometry.RicciFlow.LongTime.timeReparam a b δ τ, x))
    (fun τ => DifferentialGeometry.RicciFlow.LongTime.hasMFDerivAt_reparamCurve hJ (hU i) hδ hab hJ2
      (hF i) (hKU i hx) W (fun s hs => hWF i s hs x hx) τ) s t
  simpa [DifferentialGeometry.RicciFlow.LongTime.timeReparam_eq_self hδ hs,
    DifferentialGeometry.RicciFlow.LongTime.timeReparam_eq_self hδ ht] using this.symm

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
  obtain ⟨ψ', hψ', -⟩ := DifferentialGeometry.Topology.Homeomorph.exists_extension_of_isOpenEmbedding hιs hCc ψ (fun x hx => hsupp s t x hx)
  refine ⟨ψ'.trans e, fun i x hx => ?_⟩
  change e (ψ' (fs i x)) = ft i x
  rw [hfs i x hx, hψ', he, hft i x hx]
  exact congrArg ιt (hmap i s hs t ht x hx)

end DifferentialGeometry.Topology.Manifold.Isotopy
