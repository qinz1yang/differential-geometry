module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Logic.Equiv.Prod
public import DifferentialGeometry.Geometry.Submanifold.IsometricImmersion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry

variable {EN HN N E H M : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace Submanifold

def normalSpaceAt
    (IN : ModelWithCorners ℝ EN HN)
    (gM : SmoothRiemannianMetric I M) (iota : N → M) (x : N) :
    Submodule ℝ (TangentSpace I (iota x)) :=
  (gM.inner (iota x)).toBilinForm.orthogonal
    (mfderiv IN I iota x).range

end Submanifold

namespace IsRiemannianIsometricImmersion

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ E] [IsManifold IN ∞ N] in
theorem mem_normalSpaceAt_iff
    {gM : SmoothRiemannianMetric I M} {iota : N → M}
    (x : N) (v : TangentSpace I (iota x)) :
    v ∈ Submanifold.normalSpaceAt IN gM iota x ↔
      ∀ u : TangentSpace IN x,
        gM.inner (iota x) v (mfderiv IN I iota x u) = 0 := by
  rw [Submanifold.normalSpaceAt, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hv u
    rw [gM.symm]
    exact hv (mfderiv IN I iota x u) ⟨u, rfl⟩
  · intro hv w hw
    obtain ⟨u, rfl⟩ := hw
    change gM.inner (iota x) (mfderiv IN I iota x u) v = 0
    rw [gM.symm]
    exact hv u

abbrev NormalBundleTotalSpace
    (IN : ModelWithCorners ℝ EN HN)
    (gM : SmoothRiemannianMetric I M) (iota : N → M) : Type _ :=
  Σ x : N, Submanifold.normalSpaceAt IN gM iota x

def normalBundleProjection
    (IN : ModelWithCorners ℝ EN HN)
    (gM : SmoothRiemannianMetric I M) (iota : N → M) :
    NormalBundleTotalSpace IN gM iota → N :=
  Sigma.fst

def normalZeroSection
    (IN : ModelWithCorners ℝ EN HN)
    (gM : SmoothRiemannianMetric I M) (iota : N → M) :
    N → NormalBundleTotalSpace IN gM iota :=
  fun x ↦ ⟨x, 0⟩

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ E] in
@[simp]
theorem normalBundleProjection_normalZeroSection
    (IN : ModelWithCorners ℝ EN HN)
    (gM : SmoothRiemannianMetric I M) (iota : N → M) (x : N) :
    normalBundleProjection IN gM iota (normalZeroSection IN gM iota x) = x :=
  rfl

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ E] in
theorem normalZeroSection_injective
    (IN : ModelWithCorners ℝ EN HN)
    (gM : SmoothRiemannianMetric I M) (iota : N → M) :
    Function.Injective (normalZeroSection IN gM iota) :=
  Function.LeftInverse.injective (normalBundleProjection_normalZeroSection IN gM iota)

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ E] [IsManifold IN ∞ N] in
theorem nonempty_normalBundleTotalSpace_iff
    (IN : ModelWithCorners ℝ EN HN)
    (gM : SmoothRiemannianMetric I M) (iota : N → M) :
    Nonempty (NormalBundleTotalSpace IN gM iota) ↔ Nonempty N := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.1⟩
  · rintro ⟨x⟩
    exact ⟨normalZeroSection IN gM iota x⟩

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ E] [IsManifold IN ∞ N] in
theorem normalSpaceAt_eq_top_of_derivative_eq_zero
    {gM : SmoothRiemannianMetric I M} {iota : N → M}
    (x : N) (hzero : mfderiv IN I iota x = 0) :
    Submanifold.normalSpaceAt IN gM iota x = ⊤ := by
  ext v
  constructor
  · intro _
    exact Submodule.mem_top
  · intro _
    rw [mem_normalSpaceAt_iff]
    intro u
    rw [hzero]
    simp

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ E] [IsManifold IN ∞ N] in
theorem range_inf_normalSpaceAt_eq_bot
    {gM : SmoothRiemannianMetric I M} {iota : N → M} (x : N) :
    (mfderiv IN I iota x).range ⊓ Submanifold.normalSpaceAt IN gM iota x = ⊥ := by
  apply le_antisymm
  · intro v hv
    rw [Submodule.mem_bot]
    obtain ⟨hvRange, hvNormal⟩ := hv
    obtain ⟨u, rfl⟩ := hvRange
    have huOrth := (mem_normalSpaceAt_iff x _).mp hvNormal u
    by_contra hv0
    have hpos := gM.pos (iota x) (mfderiv IN I iota x u) hv0
    exact hpos.ne' huOrth
  · exact bot_le

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ E] [IsManifold IN ∞ N] in
theorem normalSpaceAt_eq_bot_of_surjective_derivative
    {gM : SmoothRiemannianMetric I M} {iota : N → M} (x : N)
    (hsurj : Function.Surjective (mfderiv IN I iota x)) :
    Submanifold.normalSpaceAt IN gM iota x = ⊥ := by
  ext v
  constructor
  · intro hv
    rw [Submodule.mem_bot]
    obtain ⟨u, hu⟩ := hsurj v
    have hvv := (mem_normalSpaceAt_iff x v).mp hv u
    rw [hu] at hvv
    by_contra hv0
    exact (gM.pos (iota x) v hv0).ne' hvv
  · intro hv
    rw [Submodule.mem_bot] at hv
    subst v
    exact Submodule.zero_mem _

omit [FiniteDimensional ℝ E] [IsManifold IN ∞ N] [IsManifold I ∞ M] in
theorem mfderiv_eq_zero_of_finrank_eq_zero
    {iota : N → M}
    (hdim : Module.finrank ℝ EN = 0) (x : N) :
    mfderiv IN I iota x = 0 := by
  let _ : Subsingleton EN := Module.finrank_zero_iff.mp hdim
  apply ContinuousLinearMap.ext
  intro u
  have hu : u = 0 :=
    (tangentSpaceModelContinuousLinearEquiv (I := IN) x).injective
      (Subsingleton.elim _ _)
  rw [hu]
  exact ContinuousLinearMap.map_zero _

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ E] [IsManifold IN ∞ N] in
def normalSpaceAtEquivTangentSpaceOfEqTop
    {gM : SmoothRiemannianMetric I M} {iota : N → M} (x : N)
    (htop : Submanifold.normalSpaceAt IN gM iota x = ⊤) :
    Submanifold.normalSpaceAt IN gM iota x ≃ TangentSpace I (iota x) where
  toFun v := v.1
  invFun v := ⟨v, by rw [htop]; exact Submodule.mem_top⟩
  left_inv v := Subtype.ext rfl
  right_inv _ := rfl

def normalBundleTotalSpaceEquivTangentSpaceAt
    (IN : ModelWithCorners ℝ EN HN)
    (gM : SmoothRiemannianMetric I M) (iota : N → M)
    [Subsingleton N] (x0 : N) (hdim : Module.finrank ℝ EN = 0) :
    NormalBundleTotalSpace IN gM iota ≃ TangentSpace I (iota x0) := by
  letI : Unique N :=
    { default := x0
      uniq := fun x ↦ Subsingleton.elim x x0 }
  refine (Equiv.uniqueSigma (fun x ↦ Submanifold.normalSpaceAt IN gM iota x)).trans ?_
  apply normalSpaceAtEquivTangentSpaceOfEqTop (IN := IN) (gM := gM) (iota := iota) x0
  exact normalSpaceAt_eq_top_of_derivative_eq_zero (IN := IN) (gM := gM) (iota := iota) x0
    (mfderiv_eq_zero_of_finrank_eq_zero hdim x0)

end IsRiemannianIsometricImmersion
end DifferentialGeometry.Geometry
