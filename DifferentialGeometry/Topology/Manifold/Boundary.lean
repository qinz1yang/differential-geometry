module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Constructions
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import DifferentialGeometry.Geometry.Metric.SourceTangent
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDiskTrace
public import DifferentialGeometry.Topology.RelativeInterior.RelativeInteriorRemoval
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry Set Manifold
open DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N]

theorem exists_open_inter_boundary_image_eq {f : M → N} (hf : Topology.IsEmbedding f)
    {F : Set M} (hFsub : F ⊆ I.boundary M)
    (hF : IsOpen (Subtype.val ⁻¹' F : Set (I.boundary M))) :
    ∃ O : Set N, IsOpen O ∧ O ∩ f '' (I.boundary M) = f '' F := by
  obtain ⟨U, hU, hUF⟩ := isOpen_induced_iff.1 hF
  obtain ⟨O, hO, hOU⟩ := hf.isInducing.isOpen_iff.1 hU
  refine ⟨O, hO, ?_⟩
  ext z
  constructor
  · rintro ⟨hzO, p, hp, rfl⟩
    have hpU : p ∈ U := by
      rw [← hOU]
      exact hzO
    have hpF : p ∈ F := by
      have h : (⟨p, hp⟩ : I.boundary M) ∈ Subtype.val ⁻¹' U := hpU
      rw [hUF] at h
      exact h
    exact ⟨p, hpF, rfl⟩
  · rintro ⟨p, hpF, rfl⟩
    have hp : p ∈ I.boundary M := hFsub hpF
    refine ⟨?_, p, hp, rfl⟩
    have hpU : p ∈ U := by
      have h : (⟨p, hp⟩ : I.boundary M) ∈ Subtype.val ⁻¹' U := by
        rw [hUF]
        exact hpF
      exact h
    have : p ∈ f ⁻¹' O := by
      rw [hOU]
      exact hpU
    exact this

namespace Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem not_mem_relInt_of_exists {Y : Type*} [TopologicalSpace Y] {M₂ Ed : Set Y} {x : Y}
    (h : ∀ O : Set Y, IsOpen O → x ∈ O → ∃ p ∈ O, p ∈ M₂ ∧ p ∉ Ed) :
    x ∉ Subtype.val '' interior (Subtype.val ⁻¹' Ed : Set M₂) := by
  intro hx
  obtain ⟨-, O, hO, hxO, hOE⟩ := (mem_image_interior_preimage_val_iff).mp hx
  obtain ⟨p, hpO, hpM, hpE⟩ := h O hO hxO
  exact hpE (hOE ⟨hpO, hpM⟩)

theorem isClosed_relative_removal {M : Type*} [TopologicalSpace M] {M₁ : Set M} (S : Set M)
    (hM₁ : IsClosed M₁) :
    IsClosed (M₁ \ Subtype.val '' interior (Subtype.val ⁻¹' S : Set M₁)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hxM : x ∈ M₁
  · have hrel : x ∈ Subtype.val '' interior (Subtype.val ⁻¹' S : Set M₁) := by
      by_contra h
      exact hx ⟨hxM, h⟩
    obtain ⟨-, O, hO, hxO, hOA⟩ :=
      DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp hrel
    exact ⟨O, fun y hyO hy => hy.2
      (DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mpr
        ⟨hy.1, O, hO, hyO, hOA⟩), hO, hxO⟩
  · exact ⟨M₁ᶜ, fun y hy hy2 => hy hy2.1, hM₁.isOpen_compl, hxM⟩

theorem contMDiffOn_halfPoint_max {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {u : M → ℝ} {s : Set M} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u s) (hpos : ∀ x ∈ s, 0 ≤ u x) :
    ContMDiffOn I (𝓡∂ 1) ∞ (fun x => halfSpacePoint (max (u x) 0) (le_max_right _ _)) s := by
  have hcu : ContinuousOn u s := hu.continuousOn
  intro x hx
  rw [contMDiffWithinAt_iff_target]
  refine ⟨?_, ?_⟩
  · have hind : Topology.IsInducing
        (Subtype.val : EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1)) :=
      Topology.IsEmbedding.subtypeVal.isInducing
    exact hind.continuousWithinAt_iff.mpr (((PiLp.continuous_toLp 2 _).comp_continuousOn
      (continuousOn_pi.mpr fun _ => (continuous_id.max continuous_const).comp_continuousOn hcu)) x hx)
  · have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (fun r : ℝ => (WithLp.toLp 2 (fun _ : Fin 1 => r) : EuclideanSpace ℝ (Fin 1))) :=
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.contDiff.comp
        (contDiff_pi.mpr fun _ => contDiff_id)).contMDiff
    refine ((hlin.comp_contMDiffOn hu) x hx).congr (fun y hy => ?_) ?_
    · change (WithLp.toLp 2 (fun _ : Fin 1 => max (u y) 0) : EuclideanSpace ℝ (Fin 1)) = _
      simp only [Function.comp_apply, max_eq_left (hpos y hy)]
    · change (WithLp.toLp 2 (fun _ : Fin 1 => max (u x) 0) : EuclideanSpace ℝ (Fin 1)) = _
      simp only [Function.comp_apply, max_eq_left (hpos x hx)]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem isSmoothEmbeddedLoop_diskBoundary_of_isEmbedding
    {u : C(closedDisk, M)} {U : ℂ → M}
    (hu : Topology.IsEmbedding u)
    (hU : Geometry.SmoothDiskExtension (E := E) u U)
    (himm : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)) :
    Geometry.IsSmoothEmbeddedLoop (E := E) (diskTrace u) := by
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
      (fun t : ℝ => diskTrace u (t : loopCircle)) :=
    (Geometry.SmoothDiskExtension.smoothUpToBoundary hU).trace
  obtain ⟨heq, N, hN, hDN, hUs⟩ := hU
  have hboundary : Topology.IsEmbedding diskBoundary := by
    apply Topology.IsEmbedding.of_comp diskBoundary.continuous continuous_subtype_val
    change Topology.IsEmbedding (fun θ : loopCircle => (AddCircle.toCircle θ : ℂ))
    have heq' :
        (fun θ : loopCircle => (AddCircle.toCircle θ : ℂ)) =
          (Subtype.val : Circle → ℂ) ∘
            (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero) := by
      funext θ
      exact congrArg Subtype.val
        (AddCircle.homeomorphCircle_apply one_ne_zero θ).symm
    rw [heq']
    exact Topology.IsEmbedding.subtypeVal.comp
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).isEmbedding
  refine ⟨hsmooth, ?_, ?_⟩
  · simpa [diskTrace] using hu.comp hboundary
  · intro t
    let b : ℝ → ℂ := fun s => circleMap 0 1 (2 * Real.pi * s)
    have hb (s : ℝ) : b s = (diskBoundary (s : loopCircle) : ℂ) := by
      simp [b, circleMap, diskBoundary_coe]
    have hbmem (s : ℝ) : b s ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [hb]
      exact (diskBoundary (s : loopCircle)).property
    have htrace' : U ∘ b = fun s : ℝ => u (diskBoundary (s : loopCircle)) := by
      funext s
      rw [Function.comp_apply, hb s]
      exact heq (diskBoundary (s : loopCircle))
    have hbder : HasDerivAt b
        ((2 * Real.pi) • (circleMap 0 1 (2 * Real.pi * t) * Complex.I)) t := by
      have hscale : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      exact (hasDerivAt_circleMap 0 1 (2 * Real.pi * t)).scomp t hscale
    have hUt : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (b t) :=
      (hUs.contMDiffAt (hN.mem_nhds (hDN (hbmem t)))).mdifferentiableAt (by simp)
    have hv := congrArg
      (fun p : TangentBundle (𝓘(ℝ, E)) M => (p.2 : E))
      (Geometry.tangent_velocity_comp hUt hbder.differentiableAt)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ b) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (b t) (deriv b t) at hv
    erw [htrace', hbder.deriv] at hv
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun s : ℝ => u (diskBoundary (s : loopCircle))) t (1 : ℝ) ≠ 0
    intro hzero
    have hvec : (2 * Real.pi) •
        (circleMap 0 1 (2 * Real.pi * t) * Complex.I) = (0 : ℂ) :=
      (himm _ (hbmem t)) (hv.symm.trans (hzero.trans (map_zero _).symm))
    have hcircle : circleMap 0 1 (2 * Real.pi * t) ≠ (0 : ℂ) :=
      circleMap_ne_center one_ne_zero
    exact (smul_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      (mul_ne_zero hcircle Complex.I_ne_zero)) hvec

theorem boundaryChart_iff_of_open_eq {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y] {V V' : TopologicalSpace.Opens Y} (hV : V = V')
    {C : Set V} {C' : Set V'}
    (hC : ∀ y (hy : y ∈ V), (⟨y, hy⟩ : V) ∈ C ↔ (⟨y, hV ▸ hy⟩ : V') ∈ C')
    (H : ∀ c ∈ frontier C', ∃ U : TopologicalSpace.Opens V', c ∈ U ∧
      ∃ φ : V' → ℝ, ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧
        mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧ C' ∩ U = {c' | c' ∈ U ∧ 0 ≤ φ c'}) :
    ∀ c ∈ frontier C, ∃ U : TopologicalSpace.Opens V, c ∈ U ∧
      ∃ φ : V → ℝ, ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧
        mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧ C ∩ U = {c' | c' ∈ U ∧ 0 ≤ φ c'} := by
  subst hV
  have hCC : C = C' := by
    ext ⟨y, hy⟩
    exact hC y hy
  subst hCC
  exact H

end Topology

end DifferentialGeometry
