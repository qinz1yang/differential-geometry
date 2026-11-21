module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Tactic.Linarith

@[expose] public section

section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasFDerivAt_of_touching_differentiable_bounds
    {f lower upper : E → ℝ} {x : E} {lower' upper' : E →L[ℝ] ℝ}
    (hlower : HasFDerivAt lower lower' x) (hupper : HasFDerivAt upper upper' x)
    (hlower_eq : lower x = f x) (hupper_eq : upper x = f x)
    (hlower_le : ∀ᶠ y in 𝓝 x, lower y ≤ f y)
    (hupper_le : ∀ᶠ y in 𝓝 x, f y ≤ upper y) :
    lower' = upper' ∧ HasFDerivAt f lower' x := by
  have hmin : IsLocalMin (fun y => upper y - lower y) x := by
    change ∀ᶠ y in 𝓝 x, upper x - lower x ≤ upper y - lower y
    filter_upwards [hlower_le, hupper_le] with y hly huy
    rw [hupper_eq, hlower_eq, sub_self]
    exact sub_nonneg.mpr (hly.trans huy)
  have hdifference : upper' - lower' = 0 :=
    hmin.hasFDerivAt_eq_zero (hupper.sub hlower)
  have heq : upper' = lower' := sub_eq_zero.mp hdifference
  have hupper_same : HasFDerivAt upper lower' x := heq ▸ hupper
  refine ⟨heq.symm, HasFDerivAt.of_isLittleO ?_⟩
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [hlower.isLittleO.bound hε, hupper_same.isLittleO.bound hε,
    hlower_le, hupper_le] with y hlow_rem hupp_rem hly huy
  rw [Real.norm_eq_abs, hlower_eq] at hlow_rem
  rw [Real.norm_eq_abs, hupper_eq] at hupp_rem
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  have hl := (abs_le.mp hlow_rem).1
  have hu := (abs_le.mp hupp_rem).2
  constructor <;> linarith only [hl, hu, hly, huy]

theorem differentiableAt_of_opposite_upper_supports
    {f phi psi : E → ℝ} {x : E}
    (hphi : DifferentiableAt ℝ phi x) (hpsi : DifferentiableAt ℝ psi x)
    (hphi_eq : phi x = f x) (hpsi_eq : psi x = -f x)
    (hphi_le : ∀ᶠ y in 𝓝 x, f y ≤ phi y)
    (hpsi_le : ∀ᶠ y in 𝓝 x, -f y ≤ psi y) :
    DifferentiableAt ℝ f x := by
  have hlower_eq : -psi x = f x := by rw [hpsi_eq, neg_neg]
  have hlower_le : ∀ᶠ y in 𝓝 x, -psi y ≤ f y := by
    filter_upwards [hpsi_le] with y hy
    linarith only [hy]
  have h := hasFDerivAt_of_touching_differentiable_bounds
    hpsi.hasFDerivAt.neg hphi.hasFDerivAt hlower_eq hphi_eq hlower_le hphi_le
  exact h.2.differentiableAt

end DifferentialGeometry.Analysis

end

set_option autoImplicit false
noncomputable section

open Set Filter Function Manifold
open scoped Topology Manifold

namespace DifferentialGeometry.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem mdifferentiableAt_of_opposite_upper_supports
    {f phi psi : M → ℝ} {x : M}
    (hphi : MDifferentiableAt I 𝓘(ℝ, ℝ) phi x)
    (hpsi : MDifferentiableAt I 𝓘(ℝ, ℝ) psi x)
    (hphi_eq : phi x = f x) (hpsi_eq : psi x = -f x)
    (hphi_le : ∀ᶠ y in 𝓝 x, f y ≤ phi y)
    (hpsi_le : ∀ᶠ y in 𝓝 x, -f y ≤ psi y) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
  let e := extChartAt I x
  let z : E := e x
  have hleft : e.symm z = x := (extChartAt I x).left_inv (mem_extChartAt_source x)
  have htarget : z ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source (mem_extChartAt_source x)
  have hinv : MDifferentiableAt 𝓘(ℝ, E) I e.symm z := by
    simpa only [I.range_eq_univ, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm (I := I) htarget)
  have htend : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    simpa only [hleft] using hinv.continuousAt.tendsto
  have hphi_chart : DifferentiableAt ℝ (phi ∘ e.symm) z :=
    (hphi.comp_of_eq z hinv hleft).differentiableAt
  have hpsi_chart : DifferentiableAt ℝ (psi ∘ e.symm) z :=
    (hpsi.comp_of_eq z hinv hleft).differentiableAt
  have hphi_contact : (phi ∘ e.symm) z = (f ∘ e.symm) z := by
    simpa only [comp_apply, hleft] using hphi_eq
  have hpsi_contact : (psi ∘ e.symm) z = -(f ∘ e.symm) z := by
    simpa only [comp_apply, hleft] using hpsi_eq
  have hf_chart : DifferentiableAt ℝ (f ∘ e.symm) z :=
    differentiableAt_of_opposite_upper_supports hphi_chart hpsi_chart
      hphi_contact hpsi_contact (htend.eventually hphi_le) (htend.eventually hpsi_le)
  apply (mdifferentiableAt_iff_source_of_mem_source (I := I) (I' := 𝓘(ℝ, ℝ))
    (x := x) (f := f) (ChartedSpace.mem_chart_source x)).mpr
  exact hf_chart.mdifferentiableAt.mdifferentiableWithinAt

end DifferentialGeometry.Analysis

end
