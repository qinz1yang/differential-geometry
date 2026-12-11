module

public import DifferentialGeometry.Topology.Ehresmann.DiskFibration
public import DifferentialGeometry.Topology.ProperMap.Slab
public import DifferentialGeometry.Topology.ProperMap.SigmaCompact

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Ehresmann

open DifferentialGeometry.Topology.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

@[expose] def realSlabOpens (W : Set M) (hW : IsOpen W) (η : M → ℝ) (hη : ContinuousOn η W) (r : ℝ) :
    TopologicalSpace.Opens M :=
  ⟨W ∩ η ⁻¹' ball 0 r, hη.isOpen_inter_preimage hW isOpen_ball⟩

theorem mem_realSlabOpens_iff {W : Set M} {hW : IsOpen W} {η : M → ℝ} {hη : ContinuousOn η W}
    {r : ℝ} {x : M} : x ∈ realSlabOpens W hW η hη r ↔ x ∈ W ∧ |η x| < r := by
  change x ∈ W ∧ η x ∈ ball (0 : ℝ) r ↔ _
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs]

@[expose] def realSlabMap (W : Set M) (hW : IsOpen W) (η : M → ℝ) (hη : ContinuousOn η W) (r : ℝ) :
    realSlabOpens W hW η hη r → DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ) r :=
  fun x => ⟨η x, DifferentialGeometry.Topology.FiberBundle.mem_normedBallOpens_iff.mpr (by
    rw [Real.norm_eq_abs]
    exact (mem_realSlabOpens_iff.mp x.2).2)⟩

theorem realSlabMap_coe (W : Set M) (hW : IsOpen W) (η : M → ℝ) (hη : ContinuousOn η W) (r : ℝ)
    (x : realSlabOpens W hW η hη r) : (realSlabMap W hW η hη r x : ℝ) = η x :=
  rfl

theorem continuous_realSlabMap {W : Set M} (hW : IsOpen W) {η : M → ℝ} (hη : ContinuousOn η W)
    (r : ℝ) : Continuous (realSlabMap W hW η hη r) :=
  (hη.comp_continuous continuous_subtype_val (fun x => x.2.1)).subtype_mk _

theorem contMDiff_realSlabMap {W : Set M} (hW : IsOpen W) {η : M → ℝ}
    (hη : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W) (r : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (realSlabMap W hW η hη.continuousOn r) := by
  apply (ContMDiff.subtypeVal_comp_iff (DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ) r) _).mp
  exact hη.comp_contMDiff contMDiff_subtype_val (fun x => x.2.1)

private theorem mfderiv_realSlabMap {W : Set M} (hW : IsOpen W) {η : M → ℝ}
    (hη : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W) (r : ℝ) (x : realSlabOpens W hW η hη.continuousOn r) :
    mfderiv I 𝓘(ℝ, ℝ) (realSlabMap W hW η hη.continuousOn r) x = mfderiv I 𝓘(ℝ, ℝ) η x.1 := by
  set f := realSlabMap W hW η hη.continuousOn r
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x :=
    ((contMDiff_realSlabMap hW hη r) x).mdifferentiableAt (by simp)
  have hηd : MDifferentiableAt I 𝓘(ℝ, ℝ) η x.1 :=
    ((hη x.1 x.2.1).contMDiffAt (hW.mem_nhds x.2.1)).mdifferentiableAt (by simp)
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ) (Subtype.val ∘ f) x
      ((ContinuousLinearMap.id ℝ ℝ).comp (mfderiv I 𝓘(ℝ, ℝ) f x)) :=
    (DifferentialGeometry.hasMFDerivAt_subtype_val (I := 𝓘(ℝ, ℝ)) (DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ) r)
      (f x)).comp x hfd.hasMFDerivAt
  have h2 : HasMFDerivAt I 𝓘(ℝ, ℝ) (η ∘ Subtype.val) x
      ((mfderiv I 𝓘(ℝ, ℝ) η x.1).comp (ContinuousLinearMap.id ℝ E)) :=
    hηd.hasMFDerivAt.comp x (DifferentialGeometry.hasMFDerivAt_subtype_val (I := I) _ x)
  have h1' : HasMFDerivAt I 𝓘(ℝ, ℝ) (η ∘ Subtype.val) x
      ((ContinuousLinearMap.id ℝ ℝ).comp (mfderiv I 𝓘(ℝ, ℝ) f x)) := h1
  have := hasMFDerivAt_unique h1' h2
  ext v
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) this

private theorem surjective_realLinear_of_apply_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {L : V →L[ℝ] ℝ} {w : V} (hw : L w ≠ 0) : Surjective L :=
  fun s => ⟨(s / L w) • w, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ s hw]⟩

theorem surjective_mfderiv_realSlabMap {W : Set M} (hW : IsOpen W)
    {η : M → ℝ} (hη : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W) {r : ℝ}
    (hreg : ∀ x ∈ W, |η x| < r → ∃ w : E, mfderiv I 𝓘(ℝ, ℝ) η x w ≠ 0)
    (x : realSlabOpens W hW η hη.continuousOn r) :
    Surjective (mfderiv I 𝓘(ℝ, ℝ) (realSlabMap W hW η hη.continuousOn r) x) := by
  rw [mfderiv_realSlabMap hW hη r x]
  obtain ⟨w, hw⟩ := hreg x.1 x.2.1 (mem_realSlabOpens_iff.mp x.2).2
  exact surjective_realLinear_of_apply_ne_zero hw

private theorem isProperMap_realSlabMap [T2Space M] {W : Set M} (hW : IsOpen W) {η : M → ℝ}
    (hη : ContinuousOn η W) {r : ℝ} {K : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hencl : ∀ x ∈ W, |η x| < r → x ∈ K) : IsProperMap (realSlabMap W hW η hη r) := by
  refine DifferentialGeometry.Topology.isProperMap_slab_coord
    (W := W) (η := η) (r := r) (K := K) hη hK hKW ?_
  intro x hxW hxball
  apply hencl x hxW
  rw [mem_ball, Real.dist_eq, sub_zero] at hxball
  exact hxball

theorem exists_trivial_proper_slab_of_enclosure [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M]
    {W : Set M} (hW : IsOpen W) {η : M → ℝ} (hη : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W) {r : ℝ}
    (hreg : ∀ x ∈ W, |η x| < r → ∃ w : E, mfderiv I 𝓘(ℝ, ℝ) η x w ≠ 0)
    {K : Set M} (hK : IsCompact K) (hKW : K ⊆ W) (hencl : ∀ x ∈ W, |η x| < r → x ∈ K) :
    let f := realSlabMap W hW η hη.continuousOn r
    ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, Surjective (mfderiv I 𝓘(ℝ, ℝ) f x)) ∧ IsProperMap f ∧
      ∀ R (hR : 0 < R) (hRr : R < r),
        let y₀ : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ) r := ⟨0, DifferentialGeometry.Topology.FiberBundle.zero_mem_normedBallOpens (hR.trans hRr)⟩
        let _ := regularFiberChartedSpace f y₀ (contMDiff_realSlabMap hW hη r)
          (fun x _ ↦ surjective_mfderiv_realSlabMap hW hη hreg x)
        let U : TopologicalSpace.Opens (realSlabOpens W hW η hη.continuousOn r) :=
          ⟨f ⁻¹' DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ) r R,
            (DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ) r R).isOpen.preimage (continuous_realSlabMap hW _ r)⟩
        ∃ (hy : y₀ ∈ DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ) r R) (Θ : Diffeomorph
            (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ).prod 𝓘(ℝ, ℝ)) I
            ({x // f x = y₀} × DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ) r R) U ∞),
          (∀ q, f (Θ q).1 = q.2.1) ∧ (∀ x, (Θ (x, ⟨y₀, hy⟩)).1 = x.1) := by
  intro f
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := contMDiff_realSlabMap hW hη r
  have hsub : ∀ x, Surjective (mfderiv I 𝓘(ℝ, ℝ) f x) :=
    surjective_mfderiv_realSlabMap hW hη hreg
  have hprop : IsProperMap f := isProperMap_realSlabMap hW hη.continuousOn hK hKW hencl
  have : LocallyCompactSpace (DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ) r) :=
    (DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ) r).isOpen.locallyCompactSpace
  have : SigmaCompactSpace (realSlabOpens W hW η hη.continuousOn r) :=
    DifferentialGeometry.Topology.sigmaCompactSpace_of_isProperMap hprop
  exact ⟨hf, hsub, hprop, fun R hR hRr =>
    DifferentialGeometry.Topology.FiberBundle.exists_trivialization_over_normedBallInner_of_proper f hf hprop hsub hR hRr⟩

end DifferentialGeometry.Topology.Ehresmann
