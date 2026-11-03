module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis

theorem contMDiff_block_slot {EM HM M V : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {R ζ : M → ℝ} {η : M → V} {U : Set M} (hU : IsOpen U)
    (hη : ContMDiffOn I (modelWithCornersSelf ℝ V) ∞ η U)
    (hζ : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ ζ)
    (hR : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ R) (hsupp : tsupport ζ ⊆ U) :
    ContMDiff I (modelWithCornersSelf ℝ (WithLp 2 (V × ℝ))) ∞
      (fun p => WithLp.toLp 2 ((R p * ζ p) • η p, R p * ζ p)) := by
  have hmark : ContMDiff I 𝓘(ℝ) ∞ fun p => R p * ζ p := hR.mul hζ
  have hvec : ContMDiff I 𝓘(ℝ, V) ∞ fun p => (R p * ζ p) • η p := by
    intro p
    by_cases hp : p ∈ tsupport ζ
    · exact ContMDiffAt.smul (hmark p) (hη.contMDiffAt (hU.mem_nhds (hsupp hp)))
    · have hev : (fun q => (R q * ζ q) • η q) =ᶠ[𝓝 p] fun _ => (0 : V) := by
        filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hp] with q hq
        rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, zero_smul]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm :
    (V × ℝ) →L[ℝ] WithLp 2 (V × ℝ)).contMDiff.comp (hvec.prodMk_space hmark)

end DifferentialGeometry.Analysis
