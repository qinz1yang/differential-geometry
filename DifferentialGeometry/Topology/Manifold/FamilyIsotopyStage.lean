module

public import DifferentialGeometry.Topology.Manifold.FamilyIsotopyMain
public import DifferentialGeometry.Topology.Homeomorph.OpenEmbeddingExtension

@[expose] public section

set_option autoImplicit false
open scoped Manifold ContDiff Topology
open Set Function
noncomputable section
namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]

theorem exists_ambient_homeo_of_smooth_family [T2Space P] [SigmaCompactSpace P]
    {F : ℝ × N → P} {J : Set ℝ} {U : Set N} (hJ : IsOpen J) (hU : IsOpen U)
    {K : Set N} (hK : IsCompact K) (hKU : K ⊆ U) {a b : ℝ} (hab : a ≤ b)
    (hJab : Icc a b ⊆ J)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ F (J ×ˢ U))
    (himm : ∀ t ∈ J, ∀ x ∈ U, Function.Injective (mfderiv I I (fun y => F (t, y)) x))
    (hinj : ∀ t ∈ J, InjOn (fun y => F (t, y)) K)
    {Ys Yt : Type*} [TopologicalSpace Ys] [TopologicalSpace Yt] [T2Space Ys]
    {ιs : P → Ys} {ιt : P → Yt} (hιs : Topology.IsOpenEmbedding ιs) (e : Ys ≃ₜ Yt)
    (he : ∀ p, e (ιs p) = ιt p) (fs : N → Ys) (ft : N → Yt) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hfs : ∀ x ∈ K, fs x = ιs (F (s, x))) (hft : ∀ x ∈ K, ft x = ιt (F (t, x))) :
    ∃ Φ : Ys ≃ₜ Yt, ∀ x ∈ K, Φ (fs x) = ft x := by
  obtain ⟨Ψ, C, hCc, hsm, hself, hcoc, hsupp, hmap⟩ :=
    DifferentialGeometry.Topology.Manifold.Isotopy.exists_ambient_isotopy_of_smooth_family
      hJ hU hK hKU hab hJab hF himm hinj
  let ψ : P ≃ₜ P := DifferentialGeometry.Topology.Manifold.Isotopy.isotopyHomeo Ψ hsm.continuous hself hcoc s t
  obtain ⟨ψ', hψ', -⟩ := Topology.Homeomorph.exists_extension_of_isOpenEmbedding hιs hCc ψ (fun x hx => hsupp s t x hx)
  refine ⟨ψ'.trans e, fun x hx => ?_⟩
  change e (ψ' (fs x)) = ft x
  rw [hfs x hx, hψ', he, hft x hx]
  exact congrArg ιt (hmap s hs t ht x hx)

end DifferentialGeometry.RicciFlow.LongTime
