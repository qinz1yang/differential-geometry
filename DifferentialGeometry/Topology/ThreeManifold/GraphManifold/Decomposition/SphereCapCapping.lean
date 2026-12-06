module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.HalfSpaceLiftPoint
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCapCarrier
public import DifferentialGeometry.Topology.Embedding.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.Orientation.OpenCoverGluing
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Calculus
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Immersion
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCapAtlas
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCapBoundary
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCapHalfFold
public import Mathlib.Algebra.Order.PUnit
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section LocalParameter

variable {E F G H K L M P N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {Z : ModelWithCorners ℝ G L}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace P] [ChartedSpace K P]
  [TopologicalSpace N] [ChartedSpace L N]

private theorem sphereCapLocalParameter_bijective
    (e : PartialDiffeomorph I J M P ∞) (f : P → N)
    (hf : ContMDiffOn I Z ∞ (f ∘ e) e.source)
    (hb : ∀ p ∈ e.source, Bijective (mfderiv I Z (f ∘ e) p))
    {x : P} (hx : x ∈ e.target) : Bijective (mfderiv J Z f x) :=
  (DifferentialGeometry.PartialDiffeomorph.contMDiffAt_of_comp e f hf hb hx).2

end LocalParameter

section HalfFold

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
  {J : ModelWithCorners ℝ E H}

private theorem sphereCapHalfFold_smooth
    (e : PartialDiffeomorph sphereSignedCollarModel J (ClosureSphere.{u} × ℝ) N ∞)
    (he : e.source = sphereSignedCollarSource) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ContMDiffOn sphereHalfCollarModel J ∞ (e ∘ sphereCapHalfSignedCoordinate σ)
      sphereHalfCollarSource := by
  apply e.contMDiffOn.comp (sphereCapHalfSignedCoordinate_contMDiff σ).contMDiffOn
  intro p hp
  rw [he]
  exact sphereCapHalfSignedCoordinate_mem hσ hp

private theorem sphereCapHalfFold_bijective
    (e : PartialDiffeomorph sphereSignedCollarModel J (ClosureSphere.{u} × ℝ) N ∞)
    (he : e.source = sphereSignedCollarSource) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {p : ClosureSphere.{u} × EuclideanHalfSpace 1} (hp : p ∈ sphereHalfCollarSource) :
    Bijective (mfderiv sphereHalfCollarModel J (e ∘ sphereCapHalfSignedCoordinate σ) p) := by
  have hz : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have ht : sphereCapHalfSignedCoordinate σ p ∈ e.source :=
    he.symm ▸ sphereCapHalfSignedCoordinate_mem hσ hp
  rw [mfderiv_comp p (e.mdifferentiableAt (by simp) ht)
    ((sphereCapHalfSignedCoordinate_contMDiff σ).mdifferentiableAt (by simp))]
  exact (carrierSurgeryPatchTangentEquiv e ht).bijective.comp
    (sphereCapHalfSignedCoordinate_bijective hz p)

end HalfFold

namespace MixedBoundaryCertificate

local instance sphereCapFoldBallCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

local instance sphereCapFoldLiftedBallCharts :
    ChartedSpace (EuclideanHalfSpace 3) (ULift.{u} sphereCapBallOpen) :=
  uliftChartedSpace (EuclideanHalfSpace 3) sphereCapBallOpen

local instance sphereCapFoldBallSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

variable {C : CompactCarrier.{u}} (B : MixedBoundaryCertificate C)
  [ChartedSpace (EuclideanHalfSpace 3) B.SphereCapQuotient]
  (hA : ∀ a : B.SphereCapPatchIndex,
    ContMDiffOn (B.sphereCapPatchModel a) (𝓡∂ 3) ∞
      (B.sphereCapPatch a) (B.sphereCapPatch a).source ∧
    ContMDiffOn (𝓡∂ 3) (B.sphereCapPatchModel a) ∞
      (B.sphereCapPatch a).symm (B.sphereCapPatch a).target)

include hA

private theorem sphereCapCoreHalf_eq (i : Fin B.sphereCount)
    {p : ClosureSphere.{u} × EuclideanHalfSpace 1} (hp : p ∈ sphereHalfCollarSource) :
    B.sphereCapCore (B.sphere i p) =
      B.sphereCapPatchDiffeomorph hA (.inr (.inr i)) (sphereCapHalfSignedCoordinate 1 p) := by
  change B.sphereCapCore (B.sphere i p) =
    B.sphereCapSignedSeam i (p.1, 1 * p.2.val 0)
  rw [one_mul, B.sphereCapSignedSeam_positive i p.1 (p.2.val 0) p.2.property hp]
  rw [← DifferentialGeometry.Topology.ThreeManifold.GraphManifold.halfSpaceOneLift_eq_halfSpacePoint_of_nonneg _ _, DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_of_eq p.2 rfl]

private theorem sphereCapBallHalf_eq (i : Fin B.sphereCount)
    {p : ClosureSphere.{u} × EuclideanHalfSpace 1} (hp : p ∈ sphereHalfCollarSource) :
    B.sphereCapBall i (sphereCapBallCollar.{u} p) =
      B.sphereCapPatchDiffeomorph hA (.inr (.inr i)) (sphereCapHalfSignedCoordinate (-1) p) := by
  change B.sphereCapBall i (sphereCapBallCollar.{u} p) =
    B.sphereCapSignedSeam i (p.1, -1 * p.2.val 0)
  rw [neg_one_mul, B.sphereCapSignedSeam_negative i p.1 (-p.2.val 0)
    (neg_nonpos.mpr p.2.property) (by linarith [show p.2.val 0 < 1 from hp])]
  congr 1
  exact congrArg (fun y => sphereCapBallCollar.{u} (p.1, y))
    ((DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_of_eq p.2 (by simp)).symm.trans
      (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.halfSpaceOneLift_eq_halfSpacePoint_of_nonneg (-(-p.2.val 0)) (by simpa using p.2.property)))

theorem sphereCapCoreHalf_smooth (i : Fin B.sphereCount) :
    ContMDiffOn sphereHalfCollarModel (𝓡∂ 3) ∞
      (B.sphereCapCore ∘ B.sphere i) sphereHalfCollarSource := by
  let e := B.sphereCapPatchDiffeomorph hA (.inr (.inr i))
  have he : e.source = sphereSignedCollarSource := B.sphereCapSignedSeam_source i
  exact (sphereCapHalfFold_smooth e he (Or.inl rfl)).congr
    (fun p hp => B.sphereCapCoreHalf_eq hA i hp)

theorem sphereCapBallHalf_smooth (i : Fin B.sphereCount) :
    ContMDiffOn sphereHalfCollarModel (𝓡∂ 3) ∞
      (B.sphereCapBall i ∘ sphereCapBallCollar.{u}) sphereHalfCollarSource := by
  let e := B.sphereCapPatchDiffeomorph hA (.inr (.inr i))
  have he : e.source = sphereSignedCollarSource := B.sphereCapSignedSeam_source i
  exact (sphereCapHalfFold_smooth e he (Or.inr rfl)).congr
    (fun p hp => B.sphereCapBallHalf_eq hA i hp)

theorem sphereCapCoreHalf_bijective (i : Fin B.sphereCount)
    {p : ClosureSphere.{u} × EuclideanHalfSpace 1} (hp : p ∈ sphereHalfCollarSource) :
    Bijective (mfderiv sphereHalfCollarModel (𝓡∂ 3) (B.sphereCapCore ∘ B.sphere i) p) := by
  let e := B.sphereCapPatchDiffeomorph hA (.inr (.inr i))
  have he : e.source = sphereSignedCollarSource := B.sphereCapSignedSeam_source i
  have hfun : (B.sphereCapCore ∘ B.sphere i) =ᶠ[𝓝 p]
      (e ∘ sphereCapHalfSignedCoordinate 1) := by
    have hopen : IsOpen (sphereHalfCollarSource :
        Set (ClosureSphere.{u} × EuclideanHalfSpace 1)) := by
      change IsOpen {q : ClosureSphere.{u} × EuclideanHalfSpace 1 | q.2.val 0 < 1}
      exact isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact B.sphereCapCoreHalf_eq hA i hq
  rw [hfun.mfderiv_eq]
  exact sphereCapHalfFold_bijective e he (Or.inl rfl) hp

theorem sphereCapBallHalf_bijective (i : Fin B.sphereCount)
    {p : ClosureSphere.{u} × EuclideanHalfSpace 1} (hp : p ∈ sphereHalfCollarSource) :
    Bijective (mfderiv sphereHalfCollarModel (𝓡∂ 3)
      (B.sphereCapBall i ∘ sphereCapBallCollar.{u}) p) := by
  let e := B.sphereCapPatchDiffeomorph hA (.inr (.inr i))
  have he : e.source = sphereSignedCollarSource := B.sphereCapSignedSeam_source i
  have hfun : (B.sphereCapBall i ∘ sphereCapBallCollar.{u}) =ᶠ[𝓝 p]
      (e ∘ sphereCapHalfSignedCoordinate (-1)) := by
    have hopen : IsOpen (sphereHalfCollarSource :
        Set (ClosureSphere.{u} × EuclideanHalfSpace 1)) := by
      change IsOpen {q : ClosureSphere.{u} × EuclideanHalfSpace 1 | q.2.val 0 < 1}
      exact isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact B.sphereCapBallHalf_eq hA i hq
  rw [hfun.mfderiv_eq]
  exact sphereCapHalfFold_bijective e he (Or.inr rfl) hp

private def sphereCapCoreLocalDiffeomorph (x : C.Carrier) (hx : x ∈ B.sphereCapCoreOpen) :
    PartialDiffeomorph C.model (𝓡∂ 3) C.Carrier B.SphereCapQuotient ∞ :=
  (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph C.model
    B.sphereCapCoreOpen ⟨⟨x, hx⟩⟩).symm.trans
      (B.sphereCapPatchDiffeomorph hA (.inl ⟨x, hx⟩))

private theorem sphereCapCoreLocalDiffeomorph_mem (x : C.Carrier)
    (hx : x ∈ B.sphereCapCoreOpen) :
    x ∈ (B.sphereCapCoreLocalDiffeomorph hA x hx).source := by
  change x ∈ (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph C.model
    B.sphereCapCoreOpen ⟨⟨x, hx⟩⟩).target ∧ _ ∈ univ
  rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
  exact ⟨hx, mem_univ _⟩

private theorem sphereCapCoreLocalDiffeomorph_eq (x : C.Carrier)
    (hx : x ∈ B.sphereCapCoreOpen) {y : C.Carrier} (hy : y ∈ B.sphereCapCoreOpen) :
    B.sphereCapCoreLocalDiffeomorph hA x hx y = B.sphereCapCore y := by
  let e := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph C.model
    B.sphereCapCoreOpen ⟨⟨x, hx⟩⟩
  have hyt : y ∈ e.target := by
    rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
    exact hy
  change B.sphereCapCore (e.symm y).val = B.sphereCapCore y
  exact congrArg B.sphereCapCore (e.toOpenPartialHomeomorph.right_inv hyt)

private theorem sphereCapCoreLocalDiffeomorph_eventuallyEq (x : C.Carrier)
    (hx : x ∈ B.sphereCapCoreOpen) :
    B.sphereCapCore =ᶠ[𝓝 x] B.sphereCapCoreLocalDiffeomorph hA x hx := by
  filter_upwards [B.sphereCapCoreOpen.isOpen.mem_nhds hx] with y hy
  exact (B.sphereCapCoreLocalDiffeomorph_eq hA x hx hy).symm

theorem sphereCapCore_smooth : ContMDiff C.model (𝓡∂ 3) ∞ B.sphereCapCore := by
  intro x
  by_cases hx : x ∈ B.sphereCapCoreOpen
  · let e := B.sphereCapCoreLocalDiffeomorph hA x hx
    have hxe : x ∈ e.source := B.sphereCapCoreLocalDiffeomorph_mem hA x hx
    exact (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hxe)).congr_of_eventuallyEq
      (B.sphereCapCoreLocalDiffeomorph_eventuallyEq hA x hx)
  · have hxS : x ∈ B.sphereImage := by simpa [sphereCapCoreOpen] using hx
    obtain ⟨i, z, hz⟩ := mem_iUnion.mp hxS
    have hp : (z, halfZero) ∈ (B.sphere i).source := by
      rw [B.sphere_source]
      change (0 : ℝ) < 1
      exact zero_lt_one
    have ht : x ∈ (B.sphere i).target := hz ▸ (B.sphere i).map_source' hp
    apply PartialDiffeomorph.contMDiffAt_of_comp_of_contMDiffOn (B.sphere i) B.sphereCapCore ?_ ht
    rw [B.sphere_source]
    exact B.sphereCapCoreHalf_smooth hA i

theorem sphereCapCore_mfderiv_bijective (x : C.Carrier) :
    Bijective (mfderiv C.model (𝓡∂ 3) B.sphereCapCore x) := by
  by_cases hx : x ∈ B.sphereCapCoreOpen
  · let e := B.sphereCapCoreLocalDiffeomorph hA x hx
    have hxe : x ∈ e.source := B.sphereCapCoreLocalDiffeomorph_mem hA x hx
    rw [(B.sphereCapCoreLocalDiffeomorph_eventuallyEq hA x hx).mfderiv_eq]
    exact (carrierSurgeryPatchTangentEquiv e hxe).bijective
  · have hxS : x ∈ B.sphereImage := by simpa [sphereCapCoreOpen] using hx
    obtain ⟨i, z, hz⟩ := mem_iUnion.mp hxS
    have hp : (z, halfZero) ∈ (B.sphere i).source := by
      rw [B.sphere_source]
      change (0 : ℝ) < 1
      exact zero_lt_one
    have ht : x ∈ (B.sphere i).target := hz ▸ (B.sphere i).map_source' hp
    apply sphereCapLocalParameter_bijective (B.sphere i) B.sphereCapCore ?_ ?_ ht
    · rw [B.sphere_source]
      exact B.sphereCapCoreHalf_smooth hA i
    · intro p hp
      exact B.sphereCapCoreHalf_bijective hA i ((B.sphere_source i).subset hp)

private theorem sphereCapBallPatch_source (i : Fin B.sphereCount) :
    (B.sphereCapPatchDiffeomorph hA (.inr (.inl i))).source = univ := by
  simp only [sphereCapPatchDiffeomorph, sphereCapPatch, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ]

private def sphereCapBallLocalDiffeomorph (i : Fin B.sphereCount) (x : ClosedCell 3)
    (hx : x ∈ sphereCapBallOpen) :
    PartialDiffeomorph (𝓡∂ 3) (𝓡∂ 3) (ClosedCell 3) B.SphereCapQuotient ∞ :=
  (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡∂ 3)
    sphereCapBallOpen ⟨⟨x, hx⟩⟩).symm.trans
      ((uliftDiffeomorph (𝓡∂ 3) sphereCapBallOpen).toPartialDiffeomorph.trans
        (B.sphereCapPatchDiffeomorph hA (.inr (.inl i))))

private theorem sphereCapBallLocalDiffeomorph_mem (i : Fin B.sphereCount) (x : ClosedCell 3)
    (hx : x ∈ sphereCapBallOpen) :
    x ∈ (B.sphereCapBallLocalDiffeomorph hA i x hx).source := by
  change x ∈ (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡∂ 3)
    sphereCapBallOpen ⟨⟨x, hx⟩⟩).target ∧ _ ∈ _
  rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
  refine ⟨hx, ?_⟩
  change _ ∈ univ ∧ _ ∈ (B.sphereCapPatchDiffeomorph hA (.inr (.inl i))).source
  rw [B.sphereCapBallPatch_source hA i]
  exact ⟨mem_univ _, mem_univ _⟩

private theorem sphereCapBallLocalDiffeomorph_eq (i : Fin B.sphereCount) (x : ClosedCell 3)
    (hx : x ∈ sphereCapBallOpen) {y : ClosedCell 3} (hy : y ∈ sphereCapBallOpen) :
    B.sphereCapBallLocalDiffeomorph hA i x hx y = B.sphereCapBall i y := by
  let e := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡∂ 3)
    sphereCapBallOpen ⟨⟨x, hx⟩⟩
  have hyt : y ∈ e.target := by
    rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
    exact hy
  change B.sphereCapBall i (e.symm y).val = B.sphereCapBall i y
  exact congrArg (B.sphereCapBall i) (e.toOpenPartialHomeomorph.right_inv hyt)

private theorem sphereCapBallLocalDiffeomorph_eventuallyEq (i : Fin B.sphereCount)
    (x : ClosedCell 3) (hx : x ∈ sphereCapBallOpen) :
    B.sphereCapBall i =ᶠ[𝓝 x] B.sphereCapBallLocalDiffeomorph hA i x hx := by
  filter_upwards [sphereCapBallOpen.isOpen.mem_nhds hx] with y hy
  exact (B.sphereCapBallLocalDiffeomorph_eq hA i x hx hy).symm

omit hA in
theorem sphereCapBallCollar_target_of_not_open (x : ClosedCell 3)
    (hx : x ∉ sphereCapBallOpen) : x ∈ sphereCapBallCollar.{u}.target := by
  have hn : ‖x.val‖ = 1 := by
    have hb : ‖x.val‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using x.property
    exact le_antisymm hb (le_of_not_gt hx)
  let z : ClosureSphere.{u} := ULift.up ⟨x.val, by
    simpa [Metric.mem_sphere, dist_zero_right] using hn⟩
  have he : closureSphereToBall z = x := rfl
  have hs : (z, halfZero) ∈ sphereCapBallCollar.source := by
    rw [sphereCapBallCollar_source]
    change (0 : ℝ) < 1
    exact zero_lt_one
  have ht := sphereCapBallCollar.toOpenPartialHomeomorph.map_source hs
  change sphereCapBallCollar.{u} (z, halfZero) ∈ sphereCapBallCollar.{u}.target at ht
  rwa [sphereCapBallCollar_zero z, he] at ht

theorem sphereCapBall_smooth (i : Fin B.sphereCount) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (B.sphereCapBall i) := by
  intro x
  by_cases hx : x ∈ sphereCapBallOpen
  · let e := B.sphereCapBallLocalDiffeomorph hA i x hx
    have hxe : x ∈ e.source := B.sphereCapBallLocalDiffeomorph_mem hA i x hx
    exact (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hxe)).congr_of_eventuallyEq
      (B.sphereCapBallLocalDiffeomorph_eventuallyEq hA i x hx)
  · have ht := sphereCapBallCollar_target_of_not_open.{u} x hx
    apply PartialDiffeomorph.contMDiffAt_of_comp_of_contMDiffOn sphereCapBallCollar.{u} (B.sphereCapBall i) ?_ ht
    rw [sphereCapBallCollar_source]
    exact B.sphereCapBallHalf_smooth hA i

theorem sphereCapBall_mfderiv_bijective (i : Fin B.sphereCount) (x : ClosedCell 3) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (B.sphereCapBall i) x) := by
  by_cases hx : x ∈ sphereCapBallOpen
  · let e := B.sphereCapBallLocalDiffeomorph hA i x hx
    have hxe : x ∈ e.source := B.sphereCapBallLocalDiffeomorph_mem hA i x hx
    rw [(B.sphereCapBallLocalDiffeomorph_eventuallyEq hA i x hx).mfderiv_eq]
    exact (carrierSurgeryPatchTangentEquiv e hxe).bijective
  · have ht := sphereCapBallCollar_target_of_not_open.{u} x hx
    apply sphereCapLocalParameter_bijective sphereCapBallCollar.{u} (B.sphereCapBall i) ?_ ?_ ht
    · rw [sphereCapBallCollar_source]
      exact B.sphereCapBallHalf_smooth hA i
    · intro p hp
      exact B.sphereCapBallHalf_bijective hA i (sphereCapBallCollar_source.subset hp)

end MixedBoundaryCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

private abbrev CapE1 := EuclideanSpace ℝ (Fin 1)
abbrev CapE2 := EuclideanSpace ℝ (Fin 2)
private abbrev CapE3 := EuclideanSpace ℝ (Fin 3)

private def capAngularTranslation (v : CapE2) : CapE2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ CapE2 where
  toFun z := z + v
  invFun z := z - v
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

private def capOneReal : CapE1 ≃L[ℝ] ℝ where
  toFun v := v 0
  invFun r := WithLp.toLp 2 (Function.const (Fin 1) r)
  left_inv v := by
    ext i
    exact congrArg v (Subsingleton.elim 0 i)
  right_inv r := rfl
  map_add' v w := rfl
  map_smul' r v := rfl
  continuous_toFun := (EuclideanSpace.proj 0).continuous
  continuous_invFun := by
    fun_prop

private def capSignedLinear : (CapE2 × ℝ) ≃L[ℝ] CapE3 :=
  ((ContinuousLinearEquiv.refl ℝ CapE2).prodCongr
    capOneReal.symm).trans
      EuclideanSpace.finAddEquivProd.symm

private theorem capSignedLinear_zero (v : CapE2) (s : ℝ) :
    capSignedLinear (v, s) 0 = v 0 := rfl

private theorem capInteriorZero_val (v : CapE3) (hv : 0 < v 0) :
    (halfSpaceThreeInteriorPartialDiffeomorph 0 v).val = v := by
  apply halfSpaceThreeSplit.injective
  apply Prod.ext
  · change max ((halfSpaceThreeSplit v).1 - 0) 0 = (halfSpaceThreeSplit v).1
    have h : 0 ≤ (halfSpaceThreeSplit v).1 := hv.le
    rw [sub_zero, max_eq_left h]
  · change (halfSpaceThreeSplit (halfSpaceThreeSplit.symm
      (max ((halfSpaceThreeSplit v).1 - 0) 0, (halfSpaceThreeSplit v).2))).2 = _
    rw [ContinuousLinearEquiv.apply_symm_apply]

private def capNormalSign (σ : ℝ) :
    CapE1 ≃L[ℝ] CapE1 := by
  exact if σ = 1 then ContinuousLinearEquiv.refl ℝ CapE1
    else ContinuousLinearEquiv.neg ℝ

private theorem capNormalSign_apply (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (v : CapE1) :
    capNormalSign σ v = σ • v := by
  rcases hσ with h | h
  · subst σ
    simp [capNormalSign]
  · subst σ
    simp [capNormalSign, show (-1 : ℝ) ≠ 1 by norm_num]

private theorem capHalfSelfCharts :
    prodChartedSpace CapE2 CapE2 (EuclideanHalfSpace 1) (EuclideanHalfSpace 1) =
      chartedSpaceSelf (ModelProd CapE2 (EuclideanHalfSpace 1)) := by
  change prodChartedSpace CapE2 CapE2 (EuclideanHalfSpace 1) (EuclideanHalfSpace 1) =
    chartedSpaceSelf (CapE2 × EuclideanHalfSpace 1)
  exact chartedSpaceSelf_prod

private theorem capHalfSigned_immersion
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N]
    (e : PartialDiffeomorph sphereSignedCollarModel (𝓡∂ 3)
      (ClosureSphere.{u} × ℝ) N ∞) (he : e.source = sphereSignedCollarSource)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    {p : ClosureSphere.{u} × EuclideanHalfSpace 1} (hp : p ∈ sphereHalfCollarSource) :
    IsImmersionAtOfComplement PUnit.{1} sphereHalfCollarModel (𝓡∂ 3) ∞
      (e ∘ sphereCapHalfSignedCoordinate σ) p := by
  let a₀ := PartialDiffeomorph.extendedChart (I := 𝓡 2) p.1
  let v : CapE2 := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 1 - a₀ p.1 0 else 0)
  let a := a₀.trans (capAngularTranslation v).toPartialDiffeomorph
  have hpa : p.1 ∈ a.source := ⟨mem_extChartAt_source p.1, mem_univ _⟩
  have ha0 : 0 < a p.1 0 := by
    change 0 < a₀ p.1 0 + (1 - a₀ p.1 0)
    linarith
  let d := DifferentialGeometry.Topology.PartialDiffeomorph.prod a
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).toPartialDiffeomorph
  let b := DifferentialGeometry.Topology.PartialDiffeomorph.prod a
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).toPartialDiffeomorph
  let ld : (CapE2 × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), 𝓡 3⟯ CapE3 :=
    { toEquiv := capSignedLinear.toEquiv
      contMDiff_toFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact capSignedLinear.contDiff.contMDiff
      contMDiff_invFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact capSignedLinear.symm.contDiff.contMDiff }
  let l := ld.toPartialDiffeomorph
  let c := ((e.symm.trans b).trans l).trans (halfSpaceThreeInteriorPartialDiffeomorph 0)
  let s : Set (ClosureSphere.{u} × EuclideanHalfSpace 1) :=
    sphereHalfCollarSource ∩ (d.source ∩ d ⁻¹' {q | 0 < q.1 0})
  have hs : IsOpen s := by
    apply IsOpen.inter ?_
      (d.contMDiffOn.continuousOn.isOpen_inter_preimage d.open_source
        (isOpen_lt continuous_const ((EuclideanSpace.proj 0).continuous.comp continuous_fst)))
    exact isOpen_lt (by fun_prop) continuous_const
  have hps : p ∈ s := ⟨hp, ⟨hpa, mem_univ _⟩, ha0⟩
  let α := d.toOpenPartialHomeomorph.restr s
  have hαsource : α.source = s := by
    rw [OpenPartialHomeomorph.restr_source' d.toOpenPartialHomeomorph s hs,
      inter_eq_right]
    exact fun q hq => hq.2.1
  have hαmax : α ∈ IsManifold.maximalAtlas sphereHalfCollarModel ∞
      (ClosureSphere.{u} × EuclideanHalfSpace 1) :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ sphereHalfCollarModel)
      (IsManifold.mem_maximalAtlas_prod
        (a.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
          a.contMDiffOn_toFun a.contMDiffOn_invFun)
        (by
          let r := Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞
          have hr : r.toPartialDiffeomorph.toOpenPartialHomeomorph =
                OpenPartialHomeomorph.refl (EuclideanHalfSpace 1) := by
            ext q : 1 <;> rfl
          rw [hr]
          simpa only [chartAt_self_eq] using
            (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 1) (n := ∞) p.2))) hs
  have hcmax : c.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ N :=
    c.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      c.contMDiffOn_toFun c.contMDiffOn_invFun
  let L : (CapE2 × CapE1) ≃L[ℝ] CapE3 :=
    ((ContinuousLinearEquiv.refl ℝ CapE2).prodCongr
      (capNormalSign σ)).trans EuclideanSpace.finAddEquivProd.symm
  have hsource (q : ClosureSphere.{u} × EuclideanHalfSpace 1) (hq : q ∈ s) :
      e (sphereCapHalfSignedCoordinate σ q) ∈ c.source := by
    have hqe : sphereCapHalfSignedCoordinate σ q ∈ e.source := by
      rw [he]
      exact sphereCapHalfSignedCoordinate_mem hσ hq.1
    have hleft : e.symm.toPartialEquiv (e.toPartialEquiv
        (sphereCapHalfSignedCoordinate σ q)) = sphereCapHalfSignedCoordinate σ q :=
      e.left_inv hqe
    change ((e (sphereCapHalfSignedCoordinate σ q) ∈ e.target ∧
      e.symm (e (sphereCapHalfSignedCoordinate σ q)) ∈ b.source) ∧
      b (e.symm (e (sphereCapHalfSignedCoordinate σ q))) ∈ l.source) ∧
      l (b (e.symm (e (sphereCapHalfSignedCoordinate σ q)))) ∈
        (halfSpaceThreeInteriorPartialDiffeomorph 0).source
    rw [hleft]
    refine ⟨⟨⟨e.map_source hqe, ⟨hq.2.1.1, mem_univ _⟩⟩, mem_univ _⟩, ?_⟩
    change capSignedLinear (a q.1, σ * q.2.val 0) ∈
      (halfSpaceThreeInteriorChart 0).source
    rw [halfSpaceThreeInteriorChart_mem_source]
    change 0 < capSignedLinear (a q.1, σ * q.2.val 0) 0
    rw [capSignedLinear_zero]
    exact hq.2.2
  have hformula (q : ClosureSphere.{u} × EuclideanHalfSpace 1) (hq : q ∈ s) :
      c.toOpenPartialHomeomorph.extend (𝓡∂ 3)
        (e (sphereCapHalfSignedCoordinate σ q)) = L ((α.extend sphereHalfCollarModel) q) := by
    have hqe : sphereCapHalfSignedCoordinate σ q ∈ e.source := by
      rw [he]
      exact sphereCapHalfSignedCoordinate_mem hσ hq.1
    have hleft : e.symm.toPartialEquiv (e.toPartialEquiv
        (sphereCapHalfSignedCoordinate σ q)) = sphereCapHalfSignedCoordinate σ q :=
      e.left_inv hqe
    change (halfSpaceThreeInteriorPartialDiffeomorph 0
      (capSignedLinear (a (e.symm (e (sphereCapHalfSignedCoordinate σ q))).1,
        (e.symm (e (sphereCapHalfSignedCoordinate σ q))).2))).val =
      L (a q.1, q.2.val)
    rw [hleft, capInteriorZero_val _ (by rw [capSignedLinear_zero]; exact hq.2.2)]
    change EuclideanSpace.finAddEquivProd.symm
      (a q.1, capOneReal.symm (σ * q.2.val 0)) =
        EuclideanSpace.finAddEquivProd.symm (a q.1, capNormalSign σ q.2.val)
    apply congrArg EuclideanSpace.finAddEquivProd.symm
    change (a q.1, capOneReal.symm
      (σ * q.2.val 0)) = (a q.1, capNormalSign σ q.2.val)
    rw [capNormalSign_apply σ hσ]
    refine Prod.ext rfl ?_
    apply capOneReal.injective
    change σ * q.2.val 0 = (σ • q.2.val) 0
    rfl
  refine IsImmersionAtOfComplement.mk_of_charts
    ((ContinuousLinearEquiv.prodUnique ℝ (CapE2 × CapE1) PUnit.{1}).trans L)
    α c.toOpenPartialHomeomorph (hαsource.symm ▸ hps) (hsource p hps)
    hαmax hcmax (fun q hq => hsource q (hαsource ▸ hq)) ?_
  intro v hv
  let q := (α.extend sphereHalfCollarModel).symm v
  have hq : q ∈ s := by
    have h := (α.extend sphereHalfCollarModel).map_target hv
    rwa [OpenPartialHomeomorph.extend_source, hαsource] at h
  change c.toOpenPartialHomeomorph.extend (𝓡∂ 3)
    (e (sphereCapHalfSignedCoordinate σ q)) = L v
  rw [hformula q hq]
  exact congrArg L ((α.extend sphereHalfCollarModel).right_inv hv)

private def capEuclideanTranslation (v : CapE3) : CapE3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ CapE3 where
  toFun z := z + v
  invFun z := z - v
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

private theorem capEuclideanPDImmersion
    {M N : Type u} [TopologicalSpace M] [ChartedSpace CapE3 M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N]
    (e : PartialDiffeomorph (𝓡 3) (𝓡∂ 3) M N ∞) {x : M} (hx : x ∈ e.source) :
    IsImmersionAtOfComplement PUnit.{1} (𝓡 3) (𝓡∂ 3) ∞ e x := by
  let a₀ := PartialDiffeomorph.extendedChart (I := 𝓡 3) x
  let v : CapE3 := WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then 1 - a₀ x 0 else 0)
  let a := a₀.trans (capEuclideanTranslation v).toPartialDiffeomorph
  have hxa : x ∈ a.source := ⟨mem_extChartAt_source x, mem_univ _⟩
  have ha0 : 0 < a x 0 := by
    change 0 < a₀ x 0 + (1 - a₀ x 0)
    linarith
  let s : Set M := e.source ∩ (a.source ∩ a ⁻¹' {v | 0 < v 0})
  have hs : IsOpen s := e.open_source.inter
    (a.contMDiffOn.continuousOn.isOpen_inter_preimage a.open_source
      (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous))
  let α := a.toOpenPartialHomeomorph.restr s
  let c := (e.symm.trans a).trans (halfSpaceThreeInteriorPartialDiffeomorph 0)
  have hαsource : α.source = s := by
    rw [OpenPartialHomeomorph.restr_source' a.toOpenPartialHomeomorph s hs,
      inter_eq_right]
    exact fun y hy => hy.2.1
  have hxs : x ∈ s := ⟨hx, hxa, ha0⟩
  have hαmax : α ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3))
      (a.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
        a.contMDiffOn_toFun a.contMDiffOn_invFun) hs
  have hcmax : c.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ N :=
    c.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      c.contMDiffOn_toFun c.contMDiffOn_invFun
  have hsource (y : M) (hy : y ∈ s) : e y ∈ c.source := by
    have hleft : e.symm.toPartialEquiv (e.toPartialEquiv y) = y := e.left_inv hy.1
    change (e y ∈ e.target ∧ e.symm (e y) ∈ a.source) ∧
      a (e.symm (e y)) ∈ (halfSpaceThreeInteriorPartialDiffeomorph 0).source
    rw [hleft]
    refine ⟨⟨e.map_source hy.1, hy.2.1⟩, ?_⟩
    change a y ∈ (halfSpaceThreeInteriorChart 0).source
    exact (halfSpaceThreeInteriorChart_mem_source 0 (a y)).mpr hy.2.2
  have hformula (y : M) (hy : y ∈ s) :
      c.toOpenPartialHomeomorph.extend (𝓡∂ 3) (e y) = (α.extend (𝓡 3)) y := by
    have hleft : e.symm.toPartialEquiv (e.toPartialEquiv y) = y := e.left_inv hy.1
    change (halfSpaceThreeInteriorPartialDiffeomorph 0 (a (e.symm (e y)))).val = a y
    rw [hleft]
    exact capInteriorZero_val _ hy.2.2
  refine IsImmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.prodUnique ℝ CapE3 PUnit.{1})
    α c.toOpenPartialHomeomorph (hαsource.symm ▸ hxs) (hsource x hxs)
    hαmax hcmax (fun y hy => hsource y (hαsource ▸ hy)) ?_
  intro v hv
  let y := (α.extend (𝓡 3)).symm v
  have hy : y ∈ s := by
    have h := (α.extend (𝓡 3)).map_target hv
    rwa [OpenPartialHomeomorph.extend_source, hαsource] at h
  change c.toOpenPartialHomeomorph.extend (𝓡∂ 3) (e y) = v
  rw [hformula y hy]
  exact (α.extend (𝓡 3)).right_inv hv

section Parameter

variable {E F G H H' H'' M P N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace P] [ChartedSpace H' P]
  [TopologicalSpace N] [ChartedSpace H'' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {Z : ModelWithCorners ℝ G H''} [IsManifold J ∞ P]

end Parameter

def capHalfProductDiffeomorph :
    ModelProd CapE2 (EuclideanHalfSpace 1) ≃ₘ⟮sphereHalfCollarModel, 𝓡∂ 3⟯
      EuclideanHalfSpace 3 :=
  DifferentialGeometry.Manifold.modelLinearHomeomorphDiffeomorph
    sphereHalfCollarModel (𝓡∂ 3)
    DifferentialGeometry.Manifold.euclideanHalfSpaceProdHomeomorph
    DifferentialGeometry.Manifold.euclideanHalfSpaceProdCoordinates
    DifferentialGeometry.Manifold.euclideanHalfSpaceProdHomeomorph_model

namespace MixedBoundaryCertificate

local instance capBallCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

local instance capBallSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

local instance capLiftedBallCharts :
    ChartedSpace (EuclideanHalfSpace 3) (ULift.{u} sphereCapBallOpen) :=
  uliftChartedSpace (EuclideanHalfSpace 3) sphereCapBallOpen

variable {C : CompactCarrier.{u}} (B : MixedBoundaryCertificate C)
  [ChartedSpace (EuclideanHalfSpace 3) B.SphereCapQuotient]
  [IsManifold (𝓡∂ 3) ∞ B.SphereCapQuotient]
  (hA : ∀ a : B.SphereCapPatchIndex,
    ContMDiffOn (B.sphereCapPatchModel a) (𝓡∂ 3) ∞
      (B.sphereCapPatch a) (B.sphereCapPatch a).source ∧
    ContMDiffOn (𝓡∂ 3) (B.sphereCapPatchModel a) ∞
      (B.sphereCapPatch a).symm (B.sphereCapPatch a).target)

include hA

private theorem capBallHalfImmersion (i : Fin B.sphereCount)
    {p : ClosureSphere.{u} × EuclideanHalfSpace 1} (hp : p ∈ sphereHalfCollarSource) :
    IsImmersionAtOfComplement PUnit.{1} sphereHalfCollarModel (𝓡∂ 3) ∞
      (B.sphereCapBall i ∘ sphereCapBallCollar.{u}) p := by
  let e := B.sphereCapPatchDiffeomorph hA (.inr (.inr i))
  have he : e.source = sphereSignedCollarSource := B.sphereCapSignedSeam_source i
  apply (capHalfSigned_immersion e he (-1) (Or.inr rfl) hp).congr_of_eventuallyEq
  have hopen : IsOpen (sphereHalfCollarSource :
      Set (ClosureSphere.{u} × EuclideanHalfSpace 1)) :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds hp] with q hq
  change B.sphereCapSignedSeam i (q.1, -1 * q.2.val 0) =
    B.sphereCapBall i (sphereCapBallCollar.{u} q)
  rw [neg_one_mul, B.sphereCapSignedSeam_negative i q.1 (-q.2.val 0)
    (neg_nonpos.mpr q.2.property) (by linarith [show q.2.val 0 < 1 from hq])]
  congr 1
  exact congrArg (fun y => sphereCapBallCollar.{u} (q.1, y))
    ((DifferentialGeometry.Topology.ThreeManifold.GraphManifold.halfSpaceOneLift_eq_halfSpacePoint_of_nonneg (-(-q.2.val 0)) (by simpa using q.2.property)).symm.trans
      (DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_of_eq q.2 (by simp)))

private theorem capCoreHalfImmersion (i : Fin B.sphereCount)
    {p : ClosureSphere.{u} × EuclideanHalfSpace 1} (hp : p ∈ sphereHalfCollarSource) :
    IsImmersionAtOfComplement PUnit.{1} sphereHalfCollarModel (𝓡∂ 3) ∞
      (B.sphereCapCore ∘ B.sphere i) p := by
  let e := B.sphereCapPatchDiffeomorph hA (.inr (.inr i))
  have he : e.source = sphereSignedCollarSource := B.sphereCapSignedSeam_source i
  apply (capHalfSigned_immersion e he 1 (Or.inl rfl) hp).congr_of_eventuallyEq
  have hopen : IsOpen (sphereHalfCollarSource :
      Set (ClosureSphere.{u} × EuclideanHalfSpace 1)) :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds hp] with q hq
  change B.sphereCapSignedSeam i (q.1, 1 * q.2.val 0) = B.sphereCapCore (B.sphere i q)
  rw [one_mul, B.sphereCapSignedSeam_positive i q.1 (q.2.val 0) q.2.property hq]
  rw [← DifferentialGeometry.Topology.ThreeManifold.GraphManifold.halfSpaceOneLift_eq_halfSpacePoint_of_nonneg _ _, DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_of_eq q.2 rfl]

private theorem capBallOpenImmersion (i : Fin B.sphereCount) (x : ClosedCell 3)
    (hx : x ∈ sphereCapBallOpen) :
    IsImmersionAtOfComplement PUnit.{1} (𝓡∂ 3) (𝓡∂ 3) ∞ (B.sphereCapBall i) x := by
  let d := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡∂ 3)
    sphereCapBallOpen ⟨⟨x, hx⟩⟩
  let lift : sphereCapBallOpen ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ULift.{u} sphereCapBallOpen :=
    uliftDiffeomorph (𝓡∂ 3) sphereCapBallOpen
  let e := d.symm.trans
    (lift.toPartialDiffeomorph.trans
      (B.sphereCapPatchDiffeomorph hA (.inr (.inl i))))
  have hpatch : (B.sphereCapPatchDiffeomorph hA (.inr (.inl i))).source = univ := by
    simp only [sphereCapPatchDiffeomorph, sphereCapPatch, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
  have hxe : x ∈ e.source := by
    change x ∈ d.target ∧ d.symm x ∈
      (lift.toPartialDiffeomorph.trans
        (B.sphereCapPatchDiffeomorph hA (.inr (.inl i)))).source
    rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
    refine ⟨hx, ?_⟩
    change d.symm x ∈ (univ : Set sphereCapBallOpen) ∧
      lift (d.symm x) ∈ (B.sphereCapPatchDiffeomorph hA (.inr (.inl i))).source
    rw [hpatch]
    exact ⟨mem_univ _, mem_univ _⟩
  have hi := (IsImmersionOfComplement.id (I := 𝓡∂ 3) (n := ∞)
    (M := ClosedCell 3) x).isLocalDiffeomorphAt_comp
      (e.isLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ hxe)
  apply hi.congr_of_eventuallyEq
  filter_upwards [sphereCapBallOpen.isOpen.mem_nhds hx] with y hy
  change B.sphereCapBall i (d.symm y).val = B.sphereCapBall i y
  exact congrArg (B.sphereCapBall i) (d.right_inv (by
    rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target]
    exact hy))

theorem sphereCapBall_isSmoothEmbedding (i : Fin B.sphereCount) :
    IsSmoothEmbedding (𝓡∂ 3) (𝓡∂ 3) ∞ (B.sphereCapBall i) := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := PUnit.{1}) ?_,
    (B.sphereCapBall_embedding i).isEmbedding⟩
  intro x
  by_cases hx : x ∈ sphereCapBallOpen
  · exact B.capBallOpenImmersion hA i x hx
  · have ht := sphereCapBallCollar_target_of_not_open.{u} x hx
    let p := sphereCapBallCollar.{u}.symm x
    have hp : p ∈ sphereCapBallCollar.{u}.source := sphereCapBallCollar.map_target ht
    have he : sphereCapBallCollar.{u} p = x := sphereCapBallCollar.right_inv ht
    rw [← he]
    apply DifferentialGeometry.PartialDiffeomorph.isImmersionAt_of_comp sphereCapBallCollar.{u} (B.sphereCapBall i)
      (B.sphereCapBall_smooth hA i) capHalfProductDiffeomorph
      DifferentialGeometry.Manifold.euclideanHalfSpaceProdCoordinates
      DifferentialGeometry.Manifold.euclideanHalfSpaceProdHomeomorph_model hp
    exact B.capBallHalfImmersion hA i ((sphereCapBallCollar_source).subset hp)

theorem sphereCapCore_isSmoothEmbedding :
    IsSmoothEmbedding C.model (𝓡∂ 3) ∞ B.sphereCapCore := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := PUnit.{1}) ?_,
    B.sphereCapCore_embedding.isEmbedding⟩
  rcases C with @⟨k, M, t, a, m, ht, hc, hs, O⟩
  cases k with
  | closed =>
    intro x
    have hx : x ∈ B.sphereCapCoreOpen := by
      by_contra h
      have hxS : x ∈ B.sphereImage := by simpa [sphereCapCoreOpen] using h
      obtain ⟨i, z, hz⟩ := mem_iUnion.mp hxS
      have hb := B.sphere_zero_boundary i z
      change (𝓡 3).IsBoundaryPoint (B.sphere i (z, halfZero)) at hb
      rw [ModelWithCorners.isBoundaryPoint_iff, (𝓡 3).range_eq_univ,
        frontier_univ] at hb
      exact hb
    let e := B.sphereCapCoreOpenDiffeomorph hA ⟨x, hx⟩
    have hxe : x ∈ e.source := by
      rw [B.sphereCapCoreOpenDiffeomorph_source]
      exact hx
    apply (capEuclideanPDImmersion e hxe).congr_of_eventuallyEq
    filter_upwards [B.sphereCapCoreOpen.isOpen.mem_nhds hx] with y hy
    exact B.sphereCapCoreOpenDiffeomorph_apply hA ⟨x, hx⟩ hy
  | withBoundary =>
    intro x
    by_cases hx : x ∈ B.sphereCapCoreOpen
    · let e := B.sphereCapCoreOpenDiffeomorph hA ⟨x, hx⟩
      have hxe : x ∈ e.source := by
        rw [B.sphereCapCoreOpenDiffeomorph_source]
        exact hx
      have hi := (IsImmersionOfComplement.id (I := 𝓡∂ 3) (n := ∞)
        (M := M) x).isLocalDiffeomorphAt_comp
          (e.isLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ hxe)
      apply hi.congr_of_eventuallyEq
      filter_upwards [B.sphereCapCoreOpen.isOpen.mem_nhds hx] with y hy
      exact B.sphereCapCoreOpenDiffeomorph_apply hA ⟨x, hx⟩ hy
    · have hxS : x ∈ B.sphereImage := by simpa [sphereCapCoreOpen] using hx
      obtain ⟨i, z, hz⟩ := mem_iUnion.mp hxS
      have hp : (z, halfZero) ∈ (B.sphere i).source := by
        rw [B.sphere_source]
        change (0 : ℝ) < 1
        exact zero_lt_one
      rw [← hz]
      apply DifferentialGeometry.PartialDiffeomorph.isImmersionAt_of_comp (B.sphere i) B.sphereCapCore
        (B.sphereCapCore_smooth hA) capHalfProductDiffeomorph
        DifferentialGeometry.Manifold.euclideanHalfSpaceProdCoordinates
        DifferentialGeometry.Manifold.euclideanHalfSpaceProdHomeomorph_model hp
      exact B.capCoreHalfImmersion hA i ((B.sphere_source i).subset hp)

omit [ChartedSpace (EuclideanHalfSpace 3) B.SphereCapQuotient]
  [IsManifold (𝓡∂ 3) ∞ B.SphereCapQuotient] hA in
theorem sphereCapCore_isSmoothEmbedding_canonical :
    letI := B.sphereCapQuotientChartedSpace
    IsSmoothEmbedding C.model (𝓡∂ 3) ∞ B.sphereCapCore := by
  let := B.sphereCapQuotientChartedSpace
  let := B.sphereCapQuotientIsManifold
  exact B.sphereCapCore_isSmoothEmbedding B.exists_sphereCapQuotientAtlas.choose_spec.2

omit [ChartedSpace (EuclideanHalfSpace 3) B.SphereCapQuotient]
  [IsManifold (𝓡∂ 3) ∞ B.SphereCapQuotient] hA in
theorem sphereCapBall_isSmoothEmbedding_canonical (i : Fin B.sphereCount) :
    letI := B.sphereCapQuotientChartedSpace
    IsSmoothEmbedding (𝓡∂ 3) (𝓡∂ 3) ∞ (B.sphereCapBall i) := by
  let := B.sphereCapQuotientChartedSpace
  let := B.sphereCapQuotientIsManifold
  exact B.sphereCapBall_isSmoothEmbedding B.exists_sphereCapQuotientAtlas.choose_spec.2 i

end MixedBoundaryCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.MixedBoundaryCertificate

local instance sphereCapCappingBallCharts :
    ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2

local instance sphereCapCappingBallSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

variable {C : CompactCarrier.{u}} (B : MixedBoundaryCertificate C)

theorem sphereCapCoreOpen_of_interior {x : C.Carrier}
    (hx : C.model.IsInteriorPoint x) : x ∈ B.sphereCapCoreOpen := by
  intro hs
  obtain ⟨i, z, hz⟩ := mem_iUnion.mp hs
  have hb : C.model.IsBoundaryPoint x := hz ▸ B.sphere_zero_boundary i z
  exact (C.model.isInteriorPoint_iff_not_isBoundaryPoint x).mp hx hb

theorem sphereCapReparameterizedCap_range (i : Fin B.sphereCount) :
    range (B.sphereCapReparameterizedCap i) = range (B.sphereCapBall i) :=
  (B.sphereCapOrientationData.reparameterization i).surjective.range_comp (B.sphereCapBall i)

set_option backward.isDefEq.respectTransparency false in
def sphereCapRelativeCapping : RelativeSphereCapping C B.sphereCapCarrier B := by
  letI := B.sphereCapQuotientChartedSpace
  letI := B.sphereCapQuotientIsManifold
  let hA := B.exists_sphereCapQuotientAtlas.choose_spec.2
  refine {
    core := B.sphereCapCore
    core_embedding := B.sphereCapCore_isSmoothEmbedding hA
    cap := B.sphereCapReparameterizedCap
    cap_embedding := ?_
    attaching := B.sphereCapOrientationData.attaching
    boundary_eq := B.sphereCapReparameterizedCap_boundary
    covers := ?_
    core_cap_intersection := ?_
    cap_disjoint := ?_
    retained := B.sphereCapRetained
    retained_collar := fun i p hp => B.sphereCapRetained_collar i hp
    boundary_exhausted := B.sphereCapRetained_exhausted
    core_positive := ?_
    cap_positive := B.sphereCapReparameterizedCap_positive }
  · intro i
    let D := B.sphereCapOrientationData.reparameterization i
    exact (B.sphereCapBall_isSmoothEmbedding hA i).comp_diffeomorph D
  · change range B.sphereCapCore ∪ ⋃ i, range (B.sphereCapReparameterizedCap i) = univ
    simp only [B.sphereCapReparameterizedCap_range]
    exact B.sphereCap_covers
  · intro i
    change range B.sphereCapCore ∩ range (B.sphereCapReparameterizedCap i) =
      range (fun z => B.sphereCapCore (B.sphere i (z, halfZero)))
    rw [B.sphereCapReparameterizedCap_range]
    exact B.sphereCapCore_ball_intersection i
  · intro i j hij
    change Disjoint (range (B.sphereCapReparameterizedCap i))
      (range (B.sphereCapReparameterizedCap j))
    rw [B.sphereCapReparameterizedCap_range, B.sphereCapReparameterizedCap_range]
    exact B.sphereCapBall_disjoint hij
  · intro x hx
    exact B.sphereCapCore_positive ⟨x, B.sphereCapCoreOpen_of_interior hx⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.MixedBoundaryCertificate

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_relativeSphereCapping (C : CompactCarrier.{u})
    (B : MixedBoundaryCertificate C) :
    ∃ Q : CompactCarrier.{u}, Nonempty (RelativeSphereCapping C Q B) :=
  ⟨B.sphereCapCarrier, ⟨B.sphereCapRelativeCapping⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end
