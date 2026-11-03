module

public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import DifferentialGeometry.Topology.Manifold.ImmersionDifferential

@[expose] public section

noncomputable section

open Set Function Manifold TopologicalSpace
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry

theorem exists_smoothTrivialization_of_prodChart
    {EU HU U EF HF F EB HB E BB HB' B : Type*}
    [NormedAddCommGroup EU] [NormedSpace ℝ EU] [TopologicalSpace HU]
    [FiniteDimensional ℝ EU]
    {IU : ModelWithCorners ℝ EU HU}
    [TopologicalSpace U] [ChartedSpace HU U] [IsManifold IU ∞ U]
    [IU.Boundaryless]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
    [FiniteDimensional ℝ EF]
    {IF : ModelWithCorners ℝ EF HF}
    [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [Nonempty F]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    [FiniteDimensional ℝ EB]
    {IB : ModelWithCorners ℝ EB HB}
    [TopologicalSpace E] [ChartedSpace HB E] [IsManifold IB ∞ E]
    [NormedAddCommGroup BB] [NormedSpace ℝ BB] [TopologicalSpace HB']
    [FiniteDimensional ℝ BB]
    {JB : ModelWithCorners ℝ BB HB'}
    [TopologicalSpace B] [ChartedSpace HB' B] [IsManifold JB ∞ B]
    [JB.Boundaryless]
    (q : C(E, B)) (hq : ContMDiff IB JB ∞ q)
    (hsub : ∀ x, Surjective (mfderiv IB JB q x))
    (φ : U × F → E) (hφ : IsSmoothEmbedding (IU.prod IF) IB ∞ φ)
    (σ : U → B) (hσ : Function.Injective σ)
    (hproj : ∀ x z, q (φ (x, z)) = σ x)
    (hrange : q ⁻¹' (Set.range σ) = Set.range φ)
    (hUdim : Module.finrank ℝ EU = Module.finrank ℝ BB)
    (hFdim : Module.finrank ℝ EU + Module.finrank ℝ EF = Module.finrank ℝ EB) :
    ∃ N : Opens B, (N : Set B) = Set.range σ ∧
      (∃ Ψ : U ≃ₘ⟮IU, JB⟯ N, ∀ x, (Ψ x : B) = σ x) ∧
      ∃ T : Opens.comap q N ≃ₘ⟮IB, (JB.prod IF)⟯ N × F,
        ∀ x, ((T x).1 : B) = q x := by
  classical
  let z0 : F := Classical.choice (inferInstance : Nonempty F)
  have hσs : ContMDiff IU JB ∞ σ := by
    have hi : ContMDiff IU (IU.prod IF) ∞ (fun x : U => (x, z0)) :=
      contMDiff_id.prodMk contMDiff_const
    have h : ContMDiff IU JB ∞ (fun x : U => q (φ (x, z0))) :=
      hq.comp (hφ.contMDiff.comp hi)
    exact h.congr fun x => (hproj x z0).symm
  have himm : ∀ x, Function.Injective (mfderiv IU JB σ x) := by
    intro x
    let p : U × F := (x, z0)
    have hB : Function.Bijective (mfderiv (IU.prod IF) IB φ p) :=
      DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt
        (IU.prod IF) IB φ p (hφ.isImmersion.isImmersionAt p) (by
          rw [Module.finrank_prod, hFdim])
    have hS : Function.Surjective (mfderiv (IU.prod IF) JB (q ∘ φ) p) := by
      rw [mfderiv_comp p (hq.mdifferentiableAt (by simp))
        (hφ.contMDiff.mdifferentiableAt (by simp))]
      exact (hsub (φ p)).comp hB.2
    have hcomp : (fun p : U × F => σ p.1) = q ∘ φ :=
      funext fun p => (hproj p.1 p.2).symm
    have hS2 : Function.Surjective (mfderiv (IU.prod IF) JB (fun p : U × F => σ p.1) p) := by
      rw [hcomp]
      exact hS
    have hfst : MDifferentiableAt (IU.prod IF) IU (Prod.fst : U × F → U) p :=
      (contMDiff_fst (I := IU) (J := IF) (n := ∞)).mdifferentiableAt (by simp)
    have hS3 : Function.Surjective (mfderiv IU JB σ x) := by
      have h := mfderiv_comp p (g := σ) (f := (Prod.fst : U × F → U))
        (hσs.mdifferentiableAt (by simp)) hfst
      have h' : mfderiv (IU.prod IF) JB (fun p : U × F => σ p.1) p =
          (mfderiv IU JB σ x).comp (mfderiv (IU.prod IF) IU Prod.fst p) := h
      rw [h'] at hS2
      exact Function.Surjective.of_comp hS2
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hUdim).2 hS3
  obtain ⟨N, Ψ, hNr, hΨapply, hΨsymm⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_onto_range_of_injective_immersion
      (I := IU) (J := JB) σ hσs hσ himm hUdim
  let Φ : U × F → Opens.comap q N := fun p =>
    ⟨φ p, by
      change q (φ p) ∈ (N : Set B)
      rw [hproj p.1 p.2, hNr]
      exact Set.mem_range_self p.1⟩
  have hΦ : IsSmoothEmbedding (IU.prod IF) IB ∞ Φ :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
      (I := IU.prod IF) (J := IB) (N := E) (Opens.comap q N) Φ
      (by
        rw [show Subtype.val ∘ Φ = φ from funext fun p => rfl]
        exact hφ)
  have hΦsurj : Function.Surjective Φ := by
    intro y
    have hyq : q (y : E) ∈ (N : Set B) := y.2
    have hyq' : q (y : E) ∈ Set.range σ := by simpa only [hNr] using hyq
    have hyφ : (y : E) ∈ Set.range φ := by
      rw [← hrange]
      exact hyq'
    obtain ⟨p, hp⟩ := hyφ
    exact ⟨p, Subtype.ext hp⟩
  let E₀ : (U × F) ≃ₘ⟮IU.prod IF, IB⟯ Opens.comap q N :=
    hΦ.diffeomorphOfSurjective hΦsurj
  let T : Opens.comap q N ≃ₘ⟮IB, (JB.prod IF)⟯ N × F :=
    E₀.symm.trans (Ψ.prodCongr (Diffeomorph.refl IF F ∞))
  refine ⟨N, hNr, ⟨Ψ, hΨapply⟩, T, ?_⟩
  intro x
  let p : U × F := E₀.symm x
  have hx : E₀ p = x := E₀.apply_symm_apply x
  have hEp : E₀ p = Φ p := by
    simp only [E₀, IsSmoothEmbedding.diffeomorphOfSurjective_apply]
  have hxval : φ p = (x : E) := by
    have h := congrArg Subtype.val hx
    rw [hEp] at h
    exact h
  have hTval : (T x).1 = Ψ p.1 := by
    change ((Ψ.prodCongr (Diffeomorph.refl IF F ∞)) p).1 = Ψ p.1
    rw [Diffeomorph.coe_prodCongr]
    rfl
  calc
    ((T x).1 : B) = (Ψ p.1 : B) := by rw [hTval]
    _ = σ p.1 := hΨapply p.1
    _ = q (φ p) := (hproj p.1 p.2).symm
    _ = q (x : E) := by rw [hxval]

end DifferentialGeometry
