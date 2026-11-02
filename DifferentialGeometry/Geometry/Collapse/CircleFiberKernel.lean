import DifferentialGeometry.Topology.Ehresmann.BallTrivialization
import DifferentialGeometry.Topology.Ehresmann.DiskFibration

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

def diskPreimageOpens (W : Set M) (hW : IsOpen W) (η : M → ℝ²) (hη : ContinuousOn η W) (r : ℝ) :
    TopologicalSpace.Opens M :=
  ⟨W ∩ η ⁻¹' ball 0 r, hη.isOpen_inter_preimage hW isOpen_ball⟩

def diskPreimageMap (W : Set M) (hW : IsOpen W) (η : M → ℝ²) (hη : ContinuousOn η W) (r : ℝ) :
    diskPreimageOpens W hW η hη r → planeBallOpens r :=
  fun x => ⟨η x, mem_planeBallOpens_iff.mpr (by
    have h := x.2.2
    rwa [mem_preimage, mem_ball, dist_zero_right] at h)⟩

theorem diskPreimageMap_coe (W : Set M) (hW : IsOpen W) (η : M → ℝ²) (hη : ContinuousOn η W)
    (r : ℝ) (x : diskPreimageOpens W hW η hη r) :
    (diskPreimageMap W hW η hη r x : ℝ²) = η x :=
  rfl

theorem contMDiff_diskPreimageMap {W : Set M} (hW : IsOpen W) {η : M → ℝ²}
    (hη : ContMDiffOn I 𝓘(ℝ, ℝ²) ∞ η W) (r : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ²) ∞ (diskPreimageMap W hW η hη.continuousOn r) := by
  apply (ContMDiff.subtypeVal_comp_iff (planeBallOpens r) _).mp
  exact hη.comp_contMDiff contMDiff_subtype_val (fun x => x.2.1)

theorem mfderiv_diskPreimageMap {W : Set M} (hW : IsOpen W) {η : M → ℝ²}
    (hη : ContMDiffOn I 𝓘(ℝ, ℝ²) ∞ η W) (r : ℝ) (x : diskPreimageOpens W hW η hη.continuousOn r) :
    mfderiv I 𝓘(ℝ, ℝ²) (diskPreimageMap W hW η hη.continuousOn r) x =
      mfderiv I 𝓘(ℝ, ℝ²) η x.1 := by
  set f := diskPreimageMap W hW η hη.continuousOn r
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ²) f x :=
    ((contMDiff_diskPreimageMap hW hη r) x).mdifferentiableAt (by simp)
  have hηd : MDifferentiableAt I 𝓘(ℝ, ℝ²) η x.1 :=
    ((hη x.1 x.2.1).contMDiffAt (hW.mem_nhds x.2.1)).mdifferentiableAt (by simp)
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ²) (Subtype.val ∘ f) x
      ((ContinuousLinearMap.id ℝ ℝ²).comp (mfderiv I 𝓘(ℝ, ℝ²) f x)) :=
    (DifferentialGeometry.hasMFDerivAt_subtype_val (I := 𝓘(ℝ, ℝ²)) (planeBallOpens r)
      (f x)).comp x hfd.hasMFDerivAt
  have h2 : HasMFDerivAt I 𝓘(ℝ, ℝ²) (η ∘ Subtype.val) x
      ((mfderiv I 𝓘(ℝ, ℝ²) η x.1).comp (ContinuousLinearMap.id ℝ E)) :=
    hηd.hasMFDerivAt.comp x (DifferentialGeometry.hasMFDerivAt_subtype_val (I := I) _ x)
  have h1' : HasMFDerivAt I 𝓘(ℝ, ℝ²) (η ∘ Subtype.val) x
      ((ContinuousLinearMap.id ℝ ℝ²).comp (mfderiv I 𝓘(ℝ, ℝ²) f x)) := h1
  have := hasMFDerivAt_unique h1' h2
  ext v
  exact congrArg (fun L : E →L[ℝ] ℝ² => L v) this

theorem surjective_mfderiv_diskPreimageMap {W : Set M} (hW : IsOpen W)
    {η : M → ℝ²} (hη : ContMDiffOn I 𝓘(ℝ, ℝ²) ∞ η W)
    (hreg : ∀ x ∈ W, Surjective (mfderiv I 𝓘(ℝ, ℝ²) η x)) (r : ℝ)
    (x : diskPreimageOpens W hW η hη.continuousOn r) :
    Surjective (mfderiv I 𝓘(ℝ, ℝ²) (diskPreimageMap W hW η hη.continuousOn r) x) := by
  rw [mfderiv_diskPreimageMap hW hη r x]
  exact hreg x.1 x.2.1

theorem continuous_diskPreimageMap {W : Set M} (hW : IsOpen W) {η : M → ℝ²}
    (hη : ContinuousOn η W) (r : ℝ) : Continuous (diskPreimageMap W hW η hη r) :=
  (hη.comp_continuous continuous_subtype_val (fun x => x.2.1)).subtype_mk _

theorem isProperMap_diskPreimageMap [T2Space M] {W : Set M} (hW : IsOpen W) {η : M → ℝ²}
    (hη : ContinuousOn η W) {r : ℝ} {K : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hencl : ∀ x ∈ W, ‖η x‖ < r → x ∈ K) : IsProperMap (diskPreimageMap W hW η hη r) := by
  rw [_root_.isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_diskPreimageMap hW hη r, fun C hC => ?_⟩
  set f := diskPreimageMap W hW η hη r
  have hC' : IsCompact (Subtype.val '' C : Set ℝ²) := hC.image continuous_subtype_val
  have himage : Subtype.val '' (f ⁻¹' C) = K ∩ η ⁻¹' (Subtype.val '' C) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hnorm : ‖η u.1‖ < r := by
        have h := u.2.2
        rwa [mem_preimage, mem_ball, dist_zero_right] at h
      exact ⟨hencl u.1 u.2.1 hnorm, f u, hu, rfl⟩
    · rintro ⟨hxK, c, hc, hcx⟩
      have hxb : η x ∈ ball (0 : ℝ²) r := by
        rw [← hcx]
        have := c.2
        rwa [mem_planeBallOpens_iff, ← dist_zero_right, ← mem_ball] at this
      refine ⟨⟨x, hKW hxK, hxb⟩, ?_, rfl⟩
      have hfx : f ⟨x, hKW hxK, hxb⟩ = c := Subtype.ext hcx.symm
      rw [mem_preimage, hfx]
      exact hc
  rw [Subtype.isCompact_iff, himage]
  exact hK.of_isClosed_subset ((hη.mono hKW).preimage_isClosed_of_isClosed hK.isClosed
    hC'.isClosed) inter_subset_left

theorem sigmaCompactSpace_of_isProperMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SigmaCompactSpace Y] {f : X → Y} (hf : IsProperMap f) : SigmaCompactSpace X :=
  ⟨⟨fun n => f ⁻¹' compactCovering Y n,
    fun n => hf.isCompact_preimage (isCompact_compactCovering Y n), by
      rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩

theorem exists_trivial_proper_submersion_of_enclosure [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M]
    {W : Set M} (hW : IsOpen W) {η : M → ℝ²} (hη : ContMDiffOn I 𝓘(ℝ, ℝ²) ∞ η W)
    (hreg : ∀ x ∈ W, Surjective (mfderiv I 𝓘(ℝ, ℝ²) η x)) {r : ℝ}
    {K : Set M} (hK : IsCompact K) (hKW : K ⊆ W) (hencl : ∀ x ∈ W, ‖η x‖ < r → x ∈ K)
    {p : M} (hpW : p ∈ W) (hp : η p = 0) {ρ : ℝ} (hρr : ρ < r)
    (hjoin : ∀ x ∈ W, η x = 0 → JoinedIn {y | y ∈ W ∧ ‖η y‖ < ρ} x p) :
    let f := diskPreimageMap W hW η hη.continuousOn r
    ContMDiff I 𝓘(ℝ, ℝ²) ∞ f ∧ (∀ x, Surjective (mfderiv I 𝓘(ℝ, ℝ²) f x)) ∧ IsProperMap f ∧
      Surjective f ∧ (∀ z, IsCompact (f ⁻¹' {z}) ∧ IsConnected (f ⁻¹' {z})) ∧
      ∀ R (hR : 0 < R) (hRr : R < r),
        let y₀ : planeBallOpens r := ⟨0, zero_mem_planeBallOpens (hR.trans hRr)⟩
        let _ := regularFiberChartedSpace f y₀ (contMDiff_diskPreimageMap hW hη r)
          (fun x _ ↦ surjective_mfderiv_diskPreimageMap hW hη hreg r x)
        let U : TopologicalSpace.Opens (diskPreimageOpens W hW η hη.continuousOn r) :=
          ⟨f ⁻¹' planeBallInner r R,
            (planeBallInner r R).isOpen.preimage (continuous_diskPreimageMap hW _ r)⟩
        ∃ (hy : y₀ ∈ planeBallInner r R) (Θ : Diffeomorph
            (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ²) → ℝ).prod 𝓘(ℝ, ℝ²)) I
            ({x // f x = y₀} × planeBallInner r R) U ∞),
          (∀ q, f (Θ q).1 = q.2.1) ∧ (∀ x, (Θ (x, ⟨y₀, hy⟩)).1 = x.1) := by
  convert DifferentialGeometry.Topology.Ehresmann.exists_trivialization_of_proper_submersion
      hW hη hreg hK hKW hencl hpW hp hρr hjoin using 1
  rfl

end DifferentialGeometry.Geometry.Collapse
