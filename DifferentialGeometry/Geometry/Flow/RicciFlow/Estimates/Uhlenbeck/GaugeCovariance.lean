module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci
public import DifferentialGeometry.Analysis.ODE.EnergyUniqueness
public import DifferentialGeometry.Geometry.Metric.Path.Composition

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

theorem ricci_ode_inner_self_eq_initial
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hflow : ∀ t ∈ J, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v w)
        (-2 * ricciTensor (I := I) (g t) x v w) J t)
    (x : M) (Z : ℝ → TangentSpace I x)
    (hZ : ∀ t ∈ J, HasDerivWithinAt Z (ricciSharp (I := I) (g t) x (Z t)) J t) :
    ∀ t ∈ J, (g t).inner x (Z t) (Z t) = (g t₀).inner x (Z t₀) (Z t₀) := by
  let _ : NormedAddCommGroup (TangentSpace I x) := DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup x
  let _ : NormedSpace ℝ (TangentSpace I x) := DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace x
  exact DifferentialGeometry.Analysis.ODE.inner_eq_initial_of_hasDerivWithinAt_selfAdjoint
    hJ ht₀ (fun t ht v w => by
      have hricci : ((g t).inner x) (ricciSharp (I := I) (g t) x v) w =
          ricciTensor (I := I) (g t) x v w := inner_ricciSharp (I := I) (g t) x v w
      simpa only [hricci] using hflow t ht x v w)
    (fun t ht v => by rw [inner_ricciSharp, inner_ricciSharp_right]) hZ

theorem ricci_ode_unique_on_interval
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hflow : ∀ t ∈ J, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v w)
        (-2 * ricciTensor (I := I) (g t) x v w) J t)
    (x : M) (Z W : ℝ → TangentSpace I x)
    (hZ : ∀ t ∈ J, HasDerivWithinAt Z (ricciSharp (I := I) (g t) x (Z t)) J t)
    (hW : ∀ t ∈ J, HasDerivWithinAt W (ricciSharp (I := I) (g t) x (W t)) J t)
    (hinit : Z t₀ = W t₀) : Set.EqOn Z W J := by
  let _ : NormedAddCommGroup (TangentSpace I x) := DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup x
  let _ : NormedSpace ℝ (TangentSpace I x) := DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace x
  exact DifferentialGeometry.Analysis.ODE.eqOn_of_hasDerivWithinAt_selfAdjoint
    hJ ht₀ (fun t ht v hv => (g t).pos x v hv)
    (fun t ht v w => by
      have hricci : ((g t).inner x) (ricciSharp (I := I) (g t) x v) w =
          ricciTensor (I := I) (g t) x v w := inner_ricciSharp (I := I) (g t) x v w
      simpa only [hricci] using hflow t ht x v w)
    (fun t ht v => by rw [inner_ricciSharp, inner_ricciSharp_right]) hZ hW hinit

theorem ricci_ode_equiv_eq_comp_initial
    {V W : M → Type*}
    [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, NormedSpace ℝ (W x)]
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hflow : ∀ t ∈ J, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v w)
        (-2 * ricciTensor (I := I) (g t) x v w) J t)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (κ : ℝ → ∀ x, W x ≃L[ℝ] TangentSpace I x)
    (hι : ∀ x v, ∀ t ∈ J, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (I := I) (g t) x (ι t x v)) J t)
    (hκ : ∀ x v, ∀ t ∈ J, HasDerivWithinAt (fun s => κ s x v)
      (ricciSharp (I := I) (g t) x (κ t x v)) J t) :
    let U := fun x => (κ t₀ x).trans (ι t₀ x).symm
    ∀ t ∈ J, ∀ x, κ t x = (U x).trans (ι t x) := by
  intro U t ht x
  ext v
  exact ricci_ode_unique_on_interval hJ ht₀ g hflow x
    (fun s => κ s x v) (fun s => ι s x (U x v))
    (hκ x v) (hι x (U x v))
    ((ι t₀ x).apply_symm_apply (κ t₀ x v)).symm ht

end DifferentialGeometry.RicciFlow
