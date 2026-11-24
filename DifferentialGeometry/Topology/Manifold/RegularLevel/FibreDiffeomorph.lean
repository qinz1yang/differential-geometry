module

public import DifferentialGeometry.Topology.Manifold.RegularLevel.Isotopy
public import DifferentialGeometry.Topology.Manifold.RegularLevel.RegularSublevelSlice

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Manifold.SmoothApproximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ G] [IsManifold I ∞ M] [IsManifold I ∞ Y] in
theorem source_regular {r : ℕ} (hr : 1 ≤ r) (j : PartialDiffeomorph I I M Y r)
    (hj : j.source = univ) {f : Y → E'} (hf : ContMDiff I 𝓘(ℝ, E') ∞ f) {F : ℝ × M → E'}
    {φ : E' → G} (hφ : ContDiff ℝ ∞ φ) {β : E' → ℝ} (hF1 : ∀ x, F (1, x) = f (j x))
    (htrans1 : ∀ x, φ (F (1, x)) = 0 → 0 ≤ β (F (1, x)) →
      Surjective (mfderiv I 𝓘(ℝ, G) (fun y => φ (F (1, y))) x))
    (henc : ∀ y, φ (f y) = 0 → 0 ≤ β (f y) → y ∈ j.target) :
    ∀ y, φ (f y) = 0 → 0 ≤ β (f y) → Surjective (mfderiv I 𝓘(ℝ, G) (fun y => φ (f y)) y) := by
  intro y h0 h1
  have hy := henc y h0 h1
  have hjy : j (j.symm y) = y := j.right_inv hy
  have hx : j.symm y ∈ j.source := by rw [hj]; exact mem_univ _
  have hfun : (fun z => φ (F (1, z))) = fun z => φ (f (j z)) := funext fun z => by rw [hF1]
  have hs := htrans1 (j.symm y) (by rw [hF1, hjy]; exact h0) (by rw [hF1, hjy]; exact h1)
  rw [hfun, hF1] at hs
  have h : Surjective (mfderiv I 𝓘(ℝ, G) (fun y => φ (f y)) (j (j.symm y))) := by
    have hr0 : (r : WithTop ℕ∞) ≠ 0 := by
      have : r ≠ 0 := by omega
      exact_mod_cast this
    have hjd : MDifferentiableAt I I j (j.symm y) := j.mdifferentiableAt hr0 hx
    have hgd : MDifferentiableAt I 𝓘(ℝ, G) (fun y => φ (f y)) (j (j.symm y)) :=
      (hφ.contMDiff.comp hf).mdifferentiableAt (by simp)
    have hc : mfderiv I 𝓘(ℝ, G) (fun y => (fun z => φ (f z)) (j y)) (j.symm y) =
        (mfderiv I 𝓘(ℝ, G) (fun y => φ (f y)) (j (j.symm y))).comp
          (mfderiv I I j (j.symm y)) :=
      mfderiv_comp (j.symm y) hgd hjd
    rw [hc, ContinuousLinearMap.coe_comp] at hs
    exact hs.of_comp
  rwa [hjy] at h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ G] [IsManifold I ∞ M] [IsManifold I ∞ Y] in
theorem source_regular_boundary {r : ℕ} (hr : 1 ≤ r) (j : PartialDiffeomorph I I M Y r)
    (hj : j.source = univ) {f : Y → E'} (hf : ContMDiff I 𝓘(ℝ, E') ∞ f) {F : ℝ × M → E'}
    {φ : E' → G} (hφ : ContDiff ℝ ∞ φ) {β : E' → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hF1 : ∀ x, F (1, x) = f (j x))
    (htransb1 : ∀ x, φ (F (1, x)) = 0 → β (F (1, x)) = 0 →
      Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (φ (F (1, y)), β (F (1, y)))) x))
    (henc : ∀ y, φ (f y) = 0 → 0 ≤ β (f y) → y ∈ j.target) :
    ∀ y, φ (f y) = 0 → β (f y) = 0 →
      Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (φ (f y), β (f y))) y) := by
  intro y h0 h1
  have hy := henc y h0 h1.ge
  have hjy : j (j.symm y) = y := j.right_inv hy
  have hx : j.symm y ∈ j.source := by rw [hj]; exact mem_univ _
  have hfun : (fun z => (φ (F (1, z)), β (F (1, z)))) = fun z => (φ (f (j z)), β (f (j z))) :=
    funext fun z => by rw [hF1]
  have hs := htransb1 (j.symm y) (by rw [hF1, hjy]; exact h0) (by rw [hF1, hjy]; exact h1)
  rw [hfun, hF1] at hs
  have hg : ContMDiff I 𝓘(ℝ, G × ℝ) ∞ (fun y => (φ (f y), β (f y))) :=
    (hφ.contMDiff.comp hf).prodMk_space (hβ.contMDiff.comp hf)
  have h : Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (φ (f y), β (f y))) (j (j.symm y))) := by
    have hr0 : (r : WithTop ℕ∞) ≠ 0 := by
      have : r ≠ 0 := by omega
      exact_mod_cast this
    have hjd : MDifferentiableAt I I j (j.symm y) := j.mdifferentiableAt hr0 hx
    have hgd : MDifferentiableAt I 𝓘(ℝ, G × ℝ) (fun y => (φ (f y), β (f y))) (j (j.symm y)) :=
      hg.mdifferentiableAt (by simp)
    have hc : mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (fun z => (φ (f z), β (f z))) (j y)) (j.symm y) =
        (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (φ (f y), β (f y))) (j (j.symm y))).comp
          (mfderiv I I j (j.symm y)) :=
      mfderiv_comp (j.symm y) hgd hjd
    rw [hc, ContinuousLinearMap.coe_comp] at hs
    exact hs.of_comp
  rwa [hjy] at h

end DifferentialGeometry.Topology.Manifold.SmoothApproximation

namespace DifferentialGeometry.Topology.Manifold.RegularLevel

open DifferentialGeometry.Manifold.RegularLevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem nonempty_diffeomorph_regularSublevel {r : ℕ} (hr : 2 ≤ r) {d : ℕ}
    (hdim : Module.finrank ℝ E = d + 1 + Module.finrank ℝ G)
    (j : PartialDiffeomorph I I M Y r) (hj : j.source = univ)
    {f : Y → E'} (hf : ContMDiff I 𝓘(ℝ, E') ∞ f) {F : ℝ × M → E'}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E') r F (Icc 0 1 ×ˢ univ))
    (hF0 : ContMDiff I 𝓘(ℝ, E') ∞ (fun x => F (0, x)))
    {φ : E' → G} (hφ : ContDiff ℝ ∞ φ) {β : E' → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hF1 : ∀ x, F (1, x) = f (j x))
    (htrans : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, φ (F (t, x)) = 0 → 0 ≤ β (F (t, x)) →
      Surjective (mfderiv I 𝓘(ℝ, G) (fun y => φ (F (t, y))) x))
    (htransb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, φ (F (t, x)) = 0 → β (F (t, x)) = 0 →
      Surjective (mfderiv I 𝓘(ℝ, G × ℝ) (fun y => (φ (F (t, y)), β (F (t, y)))) x))
    {Q : Set M} (hQ : IsCompact Q)
    (hencl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, φ (F (t, x)) = 0 → 0 ≤ β (F (t, x)) → x ∈ Q)
    (henc : ∀ y, φ (f y) = 0 → 0 ≤ β (f y) → y ∈ j.target) :
    letI := regularSublevelChartedSpace (Ψ := fun x => φ (F (0, x))) (B := fun x => β (F (0, x)))
      hdim (hφ.contMDiff.comp hF0) (hβ.contMDiff.comp hF0)
      (htrans 0 (left_mem_Icc.2 zero_le_one)) (htransb 0 (left_mem_Icc.2 zero_le_one))
    letI := regularSublevelChartedSpace (Ψ := fun y => φ (f y)) (B := fun y => β (f y))
      hdim (hφ.contMDiff.comp hf) (hβ.contMDiff.comp hf)
      (DifferentialGeometry.Topology.Manifold.SmoothApproximation.source_regular (by omega) j hj hf hφ hF1
        (htrans 1 (right_mem_Icc.2 zero_le_one)) henc)
      (DifferentialGeometry.Topology.Manifold.SmoothApproximation.source_regular_boundary (by omega) j hj hf hφ hβ hF1
        (htransb 1 (right_mem_Icc.2 zero_le_one)) henc)
    Nonempty ({x : M // φ (F (0, x)) = 0 ∧ 0 ≤ β (F (0, x))} ≃ₘ^((r - 1 : ℕ) : WithTop ℕ∞)⟮
      𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ {y : Y // φ (f y) = 0 ∧ 0 ≤ β (f y)}) := by
  obtain ⟨-, P, -, -, -, himg, -⟩ :=
    exists_isotopy_image_regularSublevel_Icc hr j hF hφ hβ hF1 htrans htransb hQ hencl
      isOpen_univ (fun _ _ _ _ _ => mem_univ _)
      (fun y h0 h1 => ⟨j.symm y, j.right_inv (henc y h0 h1)⟩)
  let c₀ := regularSublevelChartedSpace (Ψ := fun x => φ (F (0, x)))
    (B := fun x => β (F (0, x))) hdim (hφ.contMDiff.comp hF0) (hβ.contMDiff.comp hF0)
    (htrans 0 (left_mem_Icc.2 zero_le_one)) (htransb 0 (left_mem_Icc.2 zero_le_one))
  let c₁ := regularSublevelChartedSpace (Ψ := fun y => φ (f y)) (B := fun y => β (f y))
    hdim (hφ.contMDiff.comp hf) (hβ.contMDiff.comp hf)
    (DifferentialGeometry.Topology.Manifold.SmoothApproximation.source_regular (by omega) j hj hf hφ hF1
      (htrans 1 (right_mem_Icc.2 zero_le_one)) henc)
    (DifferentialGeometry.Topology.Manifold.SmoothApproximation.source_regular_boundary (by omega) j hj hf hφ hβ hF1
      (htransb 1 (right_mem_Icc.2 zero_le_one)) henc)
  have hr1 : (((r - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by
    exact_mod_cast Nat.sub_le r 1
  have hjsm : ContMDiff I I ((r - 1 : ℕ) : WithTop ℕ∞) j := by
    have h : ContMDiffOn I I r j univ := by rw [← hj]; exact j.contMDiffOn
    exact (contMDiffOn_univ.mp h).of_le hr1
  have hjsymm : ContMDiffOn I I ((r - 1 : ℕ) : WithTop ℕ∞) j.symm j.target :=
    j.symm.contMDiffOn.of_le hr1
  have hto : ∀ x : {x : M // φ (F (0, x)) = 0 ∧ 0 ≤ β (F (0, x))},
      φ (f (j (P x))) = 0 ∧ 0 ≤ β (f (j (P x))) := by
    intro x
    have hmem : j (P x) ∈ {y | φ (f y) = 0 ∧ 0 ≤ β (f y)} := by
      rw [← himg]
      exact mem_image_of_mem _ x.2
    exact hmem
  have hinvmem : ∀ y : {y : Y // φ (f y) = 0 ∧ 0 ≤ β (f y)},
      P.symm (j.symm y.1) ∈ {x : M | φ (F (0, x)) = 0 ∧ 0 ≤ β (F (0, x))} := by
    intro y
    have hy := henc y.1 y.2.1 y.2.2
    have hmem : y.1 ∈ (fun x => j (P x)) '' {x : M | φ (F (0, x)) = 0 ∧ 0 ≤ β (F (0, x))} := by
      rw [himg]
      exact y.2
    obtain ⟨a, ha, haeq⟩ := hmem
    have hPa : P (P.symm (j.symm y.1)) = P a := by
      apply j.toPartialEquiv.injOn
      · rw [hj]; exact mem_univ _
      · rw [hj]; exact mem_univ _
      · rw [P.apply_symm_apply]
        exact (j.right_inv hy).trans haeq.symm
    have hz : P.symm (j.symm y.1) = a := P.injective hPa
    rw [hz]
    exact ha
  let e : {x : M // φ (F (0, x)) = 0 ∧ 0 ≤ β (F (0, x))} ≃
      {y : Y // φ (f y) = 0 ∧ 0 ≤ β (f y)} :=
    { toFun := fun x => ⟨j (P x), hto x⟩
      invFun := fun y => ⟨P.symm (j.symm y), hinvmem y⟩
      left_inv := fun x => by
        apply Subtype.ext
        change P.symm (j.toPartialEquiv.symm (j.toPartialEquiv (P x.1))) = x.1
        have hx : P x.1 ∈ j.source := by rw [hj]; exact mem_univ _
        rw [j.toPartialEquiv.left_inv hx, P.symm_apply_apply]
      right_inv := fun y => by
        apply Subtype.ext
        change j.toPartialEquiv (P (P.symm (j.toPartialEquiv.symm y.1))) = y.1
        rw [P.apply_symm_apply]
        exact j.toPartialEquiv.right_inv (henc y.1 y.2.1 y.2.2) }
  refine ⟨{ toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩
  · apply (regularSublevel_contMDiff_iff (Ψ := fun y => φ (f y)) (B := fun y => β (f y)) hdim
      (hφ.contMDiff.comp hf) (hβ.contMDiff.comp hf) _ _ (n := ((r - 1 : ℕ) : ℕ∞))).mpr
    have hval := (regularSublevel_contMDiff_val (Ψ := fun x => φ (F (0, x)))
      (B := fun x => β (F (0, x))) hdim (hφ.contMDiff.comp hF0) (hβ.contMDiff.comp hF0)
      (htrans 0 (left_mem_Icc.2 zero_le_one)) (htransb 0 (left_mem_Icc.2 zero_le_one))).of_le
      (show (((r - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast le_top)
    exact hjsm.comp (P.contMDiff.comp hval)
  · apply (regularSublevel_contMDiff_iff (Ψ := fun x => φ (F (0, x)))
      (B := fun x => β (F (0, x))) hdim (hφ.contMDiff.comp hF0) (hβ.contMDiff.comp hF0) _ _
      (n := ((r - 1 : ℕ) : ℕ∞))).mpr
    have hval := (regularSublevel_contMDiff_val (Ψ := fun y => φ (f y)) (B := fun y => β (f y))
      hdim (hφ.contMDiff.comp hf) (hβ.contMDiff.comp hf)
      (DifferentialGeometry.Topology.Manifold.SmoothApproximation.source_regular (by omega) j hj hf hφ hF1
        (htrans 1 (right_mem_Icc.2 zero_le_one)) henc)
      (DifferentialGeometry.Topology.Manifold.SmoothApproximation.source_regular_boundary (by omega) j hj hf hφ hβ hF1
        (htransb 1 (right_mem_Icc.2 zero_le_one)) henc)).of_le
      (show (((r - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast le_top)
    exact P.symm.contMDiff.comp (hjsymm.comp_contMDiff hval
      (fun y => henc y.1 y.2.1 y.2.2))

end DifferentialGeometry.Topology.Manifold.RegularLevel
