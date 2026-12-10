module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import DifferentialGeometry.Topology.Diffeomorph.Restriction
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def openSubtypePartialDiffeomorph (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    PartialDiffeomorph I I U M ∞ where
  toPartialEquiv := (U.openPartialHomeomorphSubtypeCoe hU).toPartialEquiv
  open_source := (U.openPartialHomeomorphSubtypeCoe hU).open_source
  open_target := (U.openPartialHomeomorphSubtypeCoe hU).open_target
  contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
  contMDiffOn_invFun := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (ContMDiffAt.subtypeVal_comp_iff U _ x).mp
    have htarget : x ∈ U := by
      simpa only [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] using! hx
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [U.isOpen.mem_nhds htarget] with y hy
    exact (U.openPartialHomeomorphSubtypeCoe hU).right_inv (by
      simpa only [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] using hy)

@[simp]
theorem openSubtypePartialDiffeomorph_apply (U : TopologicalSpace.Opens M)
    (hU : Nonempty U) (x : U) : openSubtypePartialDiffeomorph I U hU x = x.val := rfl

@[simp]
theorem openSubtypePartialDiffeomorph_source (U : TopologicalSpace.Opens M)
    (hU : Nonempty U) : (openSubtypePartialDiffeomorph I U hU).source = univ := rfl

@[simp]
theorem openSubtypePartialDiffeomorph_target (U : TopologicalSpace.Opens M)
    (hU : Nonempty U) : (openSubtypePartialDiffeomorph I U hU).target = U :=
  U.openPartialHomeomorphSubtypeCoe_target hU

theorem openSubtypePartialDiffeomorph_symm_apply (U : TopologicalSpace.Opens M)
    (hU : Nonempty U) {x : M} (hx : x ∈ U) :
    (openSubtypePartialDiffeomorph I U hU).symm x = ⟨x, hx⟩ := by
  apply Subtype.ext
  exact (openSubtypePartialDiffeomorph I U hU).right_inv (by simpa using hx)

theorem openSubtypePartialDiffeomorph_symm_trans
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (U : TopologicalSpace.Opens M) (hU : Nonempty U)
    (F : PartialDiffeomorph I I U N ∞) :
    ((openSubtypePartialDiffeomorph I U hU).symm.trans F).source =
        Subtype.val '' F.source ∧
      ∀ x : U,
        ((openSubtypePartialDiffeomorph I U hU).symm.trans F) x.val = F x := by
  constructor
  · ext x
    constructor
    · intro hx
      have hxU : x ∈ U := by
        simpa [openSubtypePartialDiffeomorph_target] using hx.1
      refine ⟨⟨x, hxU⟩, ?_, rfl⟩
      exact (openSubtypePartialDiffeomorph_symm_apply I U hU hxU) ▸ hx.2
    · rintro ⟨y, hy, rfl⟩
      constructor
      · simp [openSubtypePartialDiffeomorph_target]
      · simp only [OpenPartialHomeomorph.symm_symm]
        change (openSubtypePartialDiffeomorph I U hU).symm y.val ∈ F.source
        exact (openSubtypePartialDiffeomorph_symm_apply I U hU y.property).symm ▸ hy
  · intro x
    change F ((openSubtypePartialDiffeomorph I U hU).symm x.val) = F x
    rw [openSubtypePartialDiffeomorph_symm_apply I U hU x.property]

def opensComapDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (e : M ≃ₘ⟮I, J⟯ N) (V : TopologicalSpace.Opens N) :
    TopologicalSpace.Opens.comap ⟨e, e.continuous⟩ V ≃ₘ⟮I, J⟯ V where
  toFun x := ⟨e x.val, x.property⟩
  invFun y := ⟨e.symm y.val, by
    change e (e.symm y.val) ∈ V
    rw [e.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    (e.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    (e.symm.contMDiff.comp contMDiff_subtype_val)

@[simp]
theorem opensComapDiffeomorph_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (e : M ≃ₘ⟮I, J⟯ N) (V : TopologicalSpace.Opens N)
    (x : TopologicalSpace.Opens.comap ⟨e, e.continuous⟩ V) :
    (opensComapDiffeomorph e V x : N) = e x.val := rfl

def topOpensDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    (⊤ : TopologicalSpace.Opens M) ≃ₘ⟮I, I⟯ M where
  toFun := Subtype.val
  invFun x := ⟨x, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_id

@[simp]
theorem topOpensDiffeomorph_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (x : (⊤ : TopologicalSpace.Opens M)) :
    topOpensDiffeomorph (I := I) M x = x.val := rfl

end DifferentialGeometry.Manifold

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

def restrOpen (e : Diffeomorph I J M N n) (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens N) (h : e '' U = V) : Diffeomorph I J U V n :=
  restrict e (fun x => by
    constructor
    · intro hx
      change e x ∈ (V : Set N)
      rw [← h]
      exact mem_image_of_mem e hx
    · intro hx
      have hx' : e x ∈ e '' (U : Set M) := by simpa [h] using hx
      obtain ⟨y, hy, hyx⟩ := hx'
      rwa [e.injective hyx] at hy)

def opensOfForallMem (U : TopologicalSpace.Opens M) (h : ∀ x : M, x ∈ U) : Diffeomorph I I U M ∞ where
  toFun := Subtype.val
  invFun x := ⟨x, h x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U _).mp contMDiff_id

end Diffeomorph

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']

theorem Topology.Manifold.IsLocalDiffeomorph.subtypeMap
    (Phi : Diffeomorph I I M M' ∞) (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens M') (hUV : Set.MapsTo Phi U V)
    (hVU : Set.MapsTo Phi.symm V U) :
    _root_.IsLocalDiffeomorph I I ∞
      (fun x : U => (⟨Phi x, hUV x.property⟩ : V)) := by
  let φ : PartialDiffeomorph I I U V ∞ :=
    { toFun := fun x : U => (⟨Phi x, hUV x.property⟩ : V)
      invFun := fun y : V => (⟨Phi.symm y, hVU y.property⟩ : U)
      source := Set.univ
      target := Set.univ
      map_source' := fun x _ => Set.mem_univ _
      map_target' := fun y _ => Set.mem_univ _
      left_inv' := fun x _ => Subtype.ext (Phi.left_inv (x : M))
      right_inv' := fun y _ => Subtype.ext (Phi.right_inv (y : M'))
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := by
        intro x _
        rw [← ContMDiffWithinAt.subtypeVal_comp_iff (U := V)]
        exact Phi.contMDiff.contMDiffAt.comp_contMDiffWithinAt x
          (contMDiff_subtype_val (U := U)).contMDiffAt.contMDiffWithinAt
      contMDiffOn_invFun := by
        intro y _
        rw [← ContMDiffWithinAt.subtypeVal_comp_iff (U := U)]
        exact Phi.symm.contMDiff.contMDiffAt.comp_contMDiffWithinAt y
          (contMDiff_subtype_val (U := V)).contMDiffAt.contMDiffWithinAt }
  exact fun x => ⟨φ, Set.mem_univ x, fun y _ => rfl⟩

end DifferentialGeometry
