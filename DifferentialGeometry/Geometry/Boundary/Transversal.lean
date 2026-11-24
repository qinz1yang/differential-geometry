module

public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.Boundary.NormalDerivative
public import DifferentialGeometry.Analysis.Calculus.Manifold.ChainRule
public import DifferentialGeometry.Topology.Manifold.Embedding
public import DifferentialGeometry.Topology.Maps.SaturatedFaces
public import Mathlib.Geometry.Manifold.SmoothEmbedding

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Boundary

theorem mfderiv_pos_of_boundary_min_of_range {m : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (m + 1))) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {z : M → ℝ} {y : M} (hy : I.IsBoundaryPoint y)
    (hrange : range I = {v : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ v 0})
    (hz : ContMDiffAt I 𝓘(ℝ, ℝ) 1 z y)
    (hmin : ∀ x, 0 ≤ z x) (hzero : z y = 0)
    (hne : mfderiv I 𝓘(ℝ, ℝ) z y ≠ 0)
    {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : 0 < v 0) :
    0 < (show ℝ from mfderiv I 𝓘(ℝ, ℝ) z y v) := by
  have hzd : MDifferentiableAt I 𝓘(ℝ, ℝ) z y :=
    hz.mdifferentiableAt (by simp)
  have hψ0 : (extChartAt I y y) 0 = 0 := by
    have h := (ModelWithCorners.isBoundaryPoint_iff (I := I)).mp hy
    rw [hrange] at h
    have hsub := frontier_le_subset_eq (continuous_const (y := (0 : ℝ)))
      ((EuclideanSpace.proj (0 : Fin (m + 1))).continuous) h
    exact hsub.symm
  have hnonneg : ∀ w : EuclideanSpace ℝ (Fin (m + 1)), 0 ≤ w 0 →
      (0 : ℝ) ≤ (mfderiv I 𝓘(ℝ, ℝ) z y :
        EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) w := by
    intro w hw
    have hD := hzd.hasMFDerivAt.2
    have hmin' : IsLocalMinOn (writtenInExtChartAt I 𝓘(ℝ, ℝ) y z)
        (range I) (extChartAt I y y) := by
      refine Filter.Eventually.of_forall fun q => ?_
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        comp_apply, id_eq, extChartAt_to_inv]
      rw [hzero]
      exact hmin _
    have hcone : w ∈ posTangentConeAt (range I) (extChartAt I y y) := by
      apply mem_posTangentConeAt_of_segment_subset
      refine I.convex_range.segment_subset
        (extChartAt_target_subset_range y (mem_extChartAt_target y)) ?_
      rw [hrange]
      change 0 ≤ (extChartAt I y y + w) 0
      rw [PiLp.add_apply, hψ0, zero_add]
      exact hw
    exact hmin'.hasFDerivWithinAt_nonneg hD hcone
  exact DifferentialGeometry.Topology.Manifold.SmoothApproximation.pos_of_nonneg_on_halfSpace
    hnonneg hne hv

theorem mfderiv_pos_of_boundary_min {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
    {z : M → ℝ} {y : M}
    (hy : (𝓡∂ (m + 1)).IsBoundaryPoint y)
    (hz : ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) 1 z y)
    (hmin : ∀ x, 0 ≤ z x) (hzero : z y = 0)
    (hne : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) z y ≠ 0)
    {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : 0 < v 0) :
    0 < (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) z y v) :=
  mfderiv_pos_of_boundary_min_of_range hy
    (range_modelWithCornersEuclideanHalfSpace (m + 1)) hz hmin hzero hne hv


theorem exists_isOpen_slice_isolated
    {EM HM M EF HF F : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
    [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F] [ChartedSpace HF F]
    {φ : EuclideanSpace ℝ (Fin 1) × F → M} (hφ : IsSmoothEmbedding ((𝓡 1).prod IF) IM ∞ φ)
    (hdim : Module.finrank ℝ EM = 1 + Module.finrank ℝ EF)
    {Fd : M → ℝ} (hFd : ContMDiff IM 𝓘(ℝ, ℝ) ∞ Fd) {z₀ : F} {c : ℝ}
    (hzero : ∀ z, Fd (φ (0, z)) = c) (hreg : mfderiv IM 𝓘(ℝ, ℝ) Fd (φ (0, z₀)) ≠ 0) :
    ∃ O : Set ℝ, IsOpen O ∧ (0 : ℝ) ∈ O ∧
      ∀ s ∈ O, Fd (φ (s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), z₀)) = c → s = 0 := by
  set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ) with he₁
  have hA : ContMDiff ((𝓡 1).prod IF) 𝓘(ℝ, ℝ) ∞ (Fd ∘ φ) := hFd.comp hφ.contMDiff
  obtain ⟨hgd, hgeq⟩ :=
    DifferentialGeometry.Analysis.mfderiv_comp_horizontal hφ hFd (z₀ := z₀) e₁
  have hu : HasDerivAt (fun s : ℝ => Fd (φ (s • e₁, z₀)))
      (fderiv ℝ (fun t : EuclideanSpace ℝ (Fin 1) => Fd (φ (t, z₀))) 0 e₁) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • e₁) e₁ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₁
    have h2 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 1) => Fd (φ (t, z₀)))
        (fderiv ℝ (fun t : EuclideanSpace ℝ (Fin 1) => Fd (φ (t, z₀))) 0)
        ((fun s : ℝ => s • e₁) 0) := by
      simpa using hgd.hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hne : fderiv ℝ (fun t : EuclideanSpace ℝ (Fin 1) => Fd (φ (t, z₀))) 0 e₁ ≠ 0 := by
    intro h0
    apply hreg
    have hsurj : Function.Surjective
        (mfderiv ((𝓡 1).prod IF) IM φ ((0 : EuclideanSpace ℝ (Fin 1)), z₀)) := by
      have hinj : Function.Injective
          (mfderiv ((𝓡 1).prod IF) IM φ ((0 : EuclideanSpace ℝ (Fin 1)), z₀)) :=
        hφ.isImmersion.mfderiv_injective (by simp) ((0 : EuclideanSpace ℝ (Fin 1)), z₀)
      have : FiniteDimensional ℝ
          (TangentSpace ((𝓡 1).prod IF) ((0 : EuclideanSpace ℝ (Fin 1)), z₀)) := by
        infer_instance
      have : FiniteDimensional ℝ
          (TangentSpace IM (φ ((0 : EuclideanSpace ℝ (Fin 1)), z₀))) := by
        infer_instance
      have hfin : Module.finrank ℝ
          (TangentSpace ((𝓡 1).prod IF) ((0 : EuclideanSpace ℝ (Fin 1)), z₀)) =
          Module.finrank ℝ (TangentSpace IM (φ ((0 : EuclideanSpace ℝ (Fin 1)), z₀))) := by
        change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EF) = Module.finrank ℝ EM
        rw [Module.finrank_prod, finrank_euclideanSpace_fin, hdim]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
        (f := (mfderiv ((𝓡 1).prod IF) IM φ
          ((0 : EuclideanSpace ℝ (Fin 1)), z₀)).toLinearMap)).mp hinj
    have hhor : ∀ a : EuclideanSpace ℝ (Fin 1),
        mfderiv ((𝓡 1).prod IF) 𝓘(ℝ, ℝ) (Fd ∘ φ) (0, z₀)
          (show TangentSpace ((𝓡 1).prod IF) ((0 : EuclideanSpace ℝ (Fin 1)), z₀) from (a, 0)) =
          0 := fun a => by
      rw [← (DifferentialGeometry.Analysis.mfderiv_comp_horizontal hφ hFd (z₀ := z₀) a).2]
      have ha : a = a 0 • e₁ := by
        ext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        simp [he₁]
      rw [ha, map_smul, h0, smul_zero]
      rfl
    have hall : mfderiv ((𝓡 1).prod IF) 𝓘(ℝ, ℝ) (Fd ∘ φ) (0, z₀) = 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨a, b⟩ : EuclideanSpace ℝ (Fin 1) × EF := v
      have hsplit : (show TangentSpace ((𝓡 1).prod IF) ((0 : EuclideanSpace ℝ (Fin 1)), z₀)
          from (a, b)) = (show TangentSpace ((𝓡 1).prod IF) ((0 : EuclideanSpace ℝ (Fin 1)), z₀)
            from (a, 0)) + (show TangentSpace ((𝓡 1).prod IF)
              ((0 : EuclideanSpace ℝ (Fin 1)), z₀) from (0, b)) :=
        Prod.ext (add_zero a).symm (zero_add b).symm
      change mfderiv ((𝓡 1).prod IF) 𝓘(ℝ, ℝ) (Fd ∘ φ) (0, z₀)
        (show TangentSpace ((𝓡 1).prod IF) ((0 : EuclideanSpace ℝ (Fin 1)), z₀) from (a, b)) = 0
      rw [hsplit, map_add, hhor a,
        DifferentialGeometry.Analysis.mfderiv_comp_vertical hφ hFd hzero b, add_zero]
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := hsurj w
    have hcomp := mfderiv_comp ((0 : EuclideanSpace ℝ (Fin 1)), z₀)
      ((hFd (φ (0, z₀))).mdifferentiableAt (by simp))
      ((hφ.contMDiff (0, z₀)).mdifferentiableAt (by simp))
    have h3 := congrArg (fun L => L v) hcomp
    rw [hall] at h3
    exact h3.symm
  obtain ⟨O, hO, hOs⟩ :=
    DifferentialGeometry.Topology.exists_isOpen_inter_preimage_eq_singleton_of_hasDerivAt hu hne
  refine ⟨O, hO, ?_, fun s hs hs0 => ?_⟩
  · have h0 : (0 : ℝ) ∈ ({0} : Set ℝ) := rfl
    rw [← hOs] at h0
    exact h0.1
  · have h0 : (fun s : ℝ => Fd (φ (s • e₁, z₀))) 0 = c := by
      simp only [zero_smul]
      exact hzero z₀
    have hmem : s ∈ O ∩ (fun s : ℝ => Fd (φ (s • e₁, z₀))) ⁻¹'
        {(fun s : ℝ => Fd (φ (s • e₁, z₀))) 0} :=
      ⟨hs, by rw [mem_preimage, mem_singleton_iff, h0]; exact hs0⟩
    rw [hOs] at hmem
    exact hmem

end DifferentialGeometry.Geometry.Boundary
