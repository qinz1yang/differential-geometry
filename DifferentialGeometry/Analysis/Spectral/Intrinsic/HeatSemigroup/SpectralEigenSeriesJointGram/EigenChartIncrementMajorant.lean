module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.SpectralEigenSeriesJointGram.RawComponentJetBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.WeylSummability
public import DifferentialGeometry.Analysis.Spectral.Eigenfunction.JointSmoothness
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Module.RCLike.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral


open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

def eigenChartIncrementMode
    (g : SmoothRiemannianMetric I M)
    (φ : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (α : M) (i' j' : Fin (Module.finrank ℝ E))
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) : ℝ × E → ℝ :=
  fun q : ℝ × E =>
    φ i q.1 *
      ccTensorBilinSymm (I := I) g
        (DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth
          (I := I) (M := M) g 0 2 i)
        ((extChartAt I α).symm q.2)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i' ((extChartAt I α).symm q.2))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j' ((extChartAt I α).symm q.2))

omit [BoundarylessManifold I M] in
theorem eigenChartIncrementMode_contDiffOn
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (φ : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i))
    (α : M) (i' j' : Fin (Module.finrank ℝ E))
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    ContDiffOn ℝ ∞ (eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  set S := DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth
    (I := I) (M := M) g 0 2 i with hS_def
  have hB : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        b (ccTensorBilinSymm (I := I) g S b))
      (trivializationAt E (TangentSpace I) α).baseSet :=
    (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm_contMDiff (I := I) g S).contMDiffOn
  have hv := DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec_contMDiffOn (I := I) α i'
  have hw := DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec_contMDiffOn (I := I) α j'
  have happ :
      ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun m : M => (⟨m,
            ccTensorBilinSymm (I := I) g S m
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i' m)
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j' m)⟩ :
              TotalSpace ℝ (Bundle.Trivial M ℝ)))
        (trivializationAt E (TangentSpace I) α).baseSet :=
    ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ) (b := id) hB hv hw
  have hScal : ContMDiffOn I 𝓘(ℝ) ∞
      (fun m : M => ccTensorBilinSymm (I := I) g S m
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i' m)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j' m))
      (trivializationAt E (TangentSpace I) α).baseSet := by
    intro x hx
    have hpx := happ x hx
    rw [Bundle.contMDiffWithinAt_totalSpace_iff] at hpx
    exact hpx.2
  rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source (I := I)] at hScal
  have hsource_eq : (chartAt H α).source = (extChartAt I α).source := by
    rw [extChartAt_source (I := I)]
  rw [hsource_eq] at hScal
  have hmapsTo : Set.MapsTo (extChartAt I α).symm (interior (extChartAt I α).target)
      (extChartAt I α).source := by
    intro y hy
    have hy' : y ∈ (extChartAt I α).target := interior_subset hy
    exact (extChartAt I α).map_target hy'
  have hsymm_cmdiff : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
      (interior (extChartAt I α).target) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) α).mono interior_subset
  have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun y : E => ccTensorBilinSymm (I := I) g S ((extChartAt I α).symm y)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i' ((extChartAt I α).symm y))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j' ((extChartAt I α).symm y)))
      (interior (extChartAt I α).target) :=
    hScal.comp hsymm_cmdiff hmapsTo
  have hSpace : ContDiffOn ℝ ∞
      (fun y : E => ccTensorBilinSymm (I := I) g S ((extChartAt I α).symm y)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i' ((extChartAt I α).symm y))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j' ((extChartAt I α).symm y)))
      (interior (extChartAt I α).target) :=
    hcomp.contDiffOn
  have htime : ContDiffOn ℝ ∞ (fun q : ℝ × E => φ i q.1)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    ((hφ_smooth i).contDiffOn).comp contDiffOn_fst (Set.mapsTo_fst_prod)
  have hspaceComp : ContDiffOn ℝ ∞
      (fun q : ℝ × E => ccTensorBilinSymm (I := I) g S ((extChartAt I α).symm q.2)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i' ((extChartAt I α).symm q.2))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j' ((extChartAt I α).symm q.2)))
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    hSpace.comp contDiffOn_snd (Set.mapsTo_snd_prod)
  exact htime.mul hspaceComp

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth) in
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components (tensorChartComponentRaw) in
private def eigenSpatialFactor
    (g : SmoothRiemannianMetric I M) (α : M) (i' j' : Fin (Module.finrank ℝ E))
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) : E → ℝ :=
  fun y : E =>
    ccTensorBilinSymm (I := I) g
      (eigenvectorSmooth (I := I) (M := M) g 0 2 i)
      ((extChartAt I α).symm y)
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i' ((extChartAt I α).symm y))
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j' ((extChartAt I α).symm y))

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth) in
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components (tensorChartComponentRaw) in
omit [BoundarylessManifold I M] in
private lemma eigenSpatialFactor_eqOn
    (g : SmoothRiemannianMetric I M) (α : M) (i' j' : Fin (Module.finrank ℝ E))
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    Set.EqOn (eigenSpatialFactor (I := I) (M := M) g α i' j' i)
      (fun y : E => (1 / 2 : ℝ) *
        (tensorChartComponentOnModel (I := I) (M := M) g
          (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α ![i', j'] y +
          tensorChartComponentOnModel (I := I) (M := M) g
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α ![j', i'] y))
      (interior (extChartAt I α).target) := by
  intro y hy
  have hsrc : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    have hyt : y ∈ (extChartAt I α).target := interior_subset hy
    have := (extChartAt I α).map_target hyt
    rwa [extChartAt_source (I := I)] at this
  rw [eigenSpatialFactor,
    ccTensorBilinSymm_eq_half_rawComponent (I := I) (M := M) g
      (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α i' j' hsrc]
  rfl

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth) in
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components (tensorChartComponentRaw) in
omit [BoundarylessManifold I M] in
private lemma eigenSpatialFactor_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M) (i' j' : Fin (Module.finrank ℝ E))
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    ContDiffOn ℝ ∞ (eigenSpatialFactor (I := I) (M := M) g α i' j' i)
      (interior (extChartAt I α).target) := by
  refine ContDiffOn.congr ?_ (eigenSpatialFactor_eqOn (I := I) (M := M) g α i' j' i)
  have hadd : ContDiffOn ℝ ∞
      (fun y : E => tensorChartComponentOnModel (I := I) (M := M) g
        (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α ![i', j'] y +
          tensorChartComponentOnModel (I := I) (M := M) g
            (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α ![j', i'] y)
      (interior (extChartAt I α).target) :=
    (rawCompOnE_contDiffOn (I := I) (M := M) g (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α
      ![i', j']).add
      (rawCompOnE_contDiffOn (I := I) (M := M) g (eigenvectorSmooth (I := I) (M := M) g 0 2 i) α
        ![j', i'])
  exact contDiffOn_const.mul hadd

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth) in
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components (tensorChartComponentRaw) in
private lemma exists_eigenSpatialFactor_jet_le_lambda_pow
    (g : SmoothRiemannianMetric I M) (α : M) (i' j' : Fin (Module.finrank ℝ E)) (m : ℕ)
    {B : Set E} (hB_compact : IsCompact B) (hB : B ⊆ interior (extChartAt I α).target) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧
      ∀ (m' : ℕ), m' ≤ m → ∀ (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2), ∀ y ∈ B,
        ‖iteratedFDerivWithin ℝ m' (eigenSpatialFactor (I := I) (M := M) g α i' j' i)
            (interior (extChartAt I α).target) y‖ ≤
          C * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ p := by
  classical
  set O : Set E := interior (extChartAt I α).target with hO_def
  have hUDO : UniqueDiffOn ℝ O := isOpen_interior.uniqueDiffOn
  set kE : ℕ := Module.finrank ℝ E + 2 * m + 1 with hkE_def
  have hper : ∀ m' : ℕ, m' ≤ m → ∃ Cm' : ℝ, 0 ≤ Cm' ∧
      ∀ (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2), ∀ y ∈ B,
        ‖iteratedFDerivWithin ℝ m' (eigenSpatialFactor (I := I) (M := M) g α i' j' i) O y‖ ≤
          Cm' * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE) := by
   intro m' hm'
   have h_super : 2 * kE > Module.finrank ℝ E + 2 * m' := by rw [hkE_def]; omega
   obtain ⟨Cab, hCab_nn, hCab⟩ :=
     exists_rawCompOnE_jet_le_toHs_on_compact (I := I) (M := M) g α ![i', j'] m' kE h_super
       hB_compact hB
   obtain ⟨Cba, hCba_nn, hCba⟩ :=
     exists_rawCompOnE_jet_le_toHs_on_compact (I := I) (M := M) g α ![j', i'] m' kE h_super
       hB_compact hB
   obtain ⟨Cdec, hCdec_nn, hCdec⟩ :=
     eigenvectorSmooth_toHs_norm_le_lambda_pow (I := I) (M := M) g kE
   refine ⟨(1 / 2 : ℝ) * (Cab + Cba) * Cdec, by positivity, fun i y hy => ?_⟩
   set S := eigenvectorSmooth (I := I) (M := M) g 0 2 i with hS_def
   have hcongr : iteratedFDerivWithin ℝ m' (eigenSpatialFactor (I := I) (M := M) g α i' j' i) O y =
       iteratedFDerivWithin ℝ m'
         ((1 / 2 : ℝ) • (tensorChartComponentOnModel (I := I) (M := M) g S α ![i', j'] +
           tensorChartComponentOnModel (I := I) (M := M) g S α ![j', i'])) O y := by
     refine iteratedFDerivWithin_congr ?_ (hB hy) m'
     intro z hz
     rw [eigenSpatialFactor_eqOn (I := I) (M := M) g α i' j' i hz]
     simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hS_def]
   rw [hcongr]
   have hcd_ab : ContDiffWithinAt ℝ (m' : ℕ∞)
     (tensorChartComponentOnModel (I := I) (M := M) g S α ![i', j']) O y :=
     ((rawCompOnE_contDiffOn (I := I) (M := M) g S α ![i', j']).contDiffWithinAt (hB hy)).of_le
       (by exact_mod_cast le_top)
   have hcd_ba : ContDiffWithinAt ℝ (m' : ℕ∞)
     (tensorChartComponentOnModel (I := I) (M := M) g S α ![j', i']) O y :=
     ((rawCompOnE_contDiffOn (I := I) (M := M) g S α ![j', i']).contDiffWithinAt (hB hy)).of_le
       (by exact_mod_cast le_top)
   rw [iteratedFDerivWithin_const_smul_apply
     (f := tensorChartComponentOnModel (I := I) (M := M) g S α ![i', j'] +
         tensorChartComponentOnModel (I := I) (M := M) g S α ![j', i']) (hcd_ab.add hcd_ba) hUDO
           (hB hy),
     iteratedFDerivWithin_add_apply hcd_ab hcd_ba hUDO (hB hy)]
   refine le_trans (norm_smul_le (1 / 2 : ℝ)
     (iteratedFDerivWithin ℝ m' (tensorChartComponentOnModel (I := I) (M := M) g S α ![i', j']) O y
       +
       iteratedFDerivWithin ℝ m' (tensorChartComponentOnModel (I := I) (M := M) g S α ![j', i']) O
         y)) ?_
   have htri : ‖iteratedFDerivWithin ℝ m'
     (tensorChartComponentOnModel (I := I) (M := M) g S α ![i', j']) O y +
         iteratedFDerivWithin ℝ m' (tensorChartComponentOnModel (I := I) (M := M) g S α ![j', i']) O
           y‖ ≤
       Cab * ‖Sobolev.TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) (2 * kE) S‖ +
         Cba * ‖Sobolev.TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) (2 * kE) S‖ :=
     le_trans (norm_add_le _ _) (add_le_add (hCab S y hy) (hCba S y hy))
   set N : ℝ := ‖Sobolev.TensorHilbert.Hilbert.toHs (g := g) (r := 0) (s := 2) (2 * kE) S‖ with hN_def
   have hN_nn : 0 ≤ N := norm_nonneg _
   have hdec : N ≤ Cdec * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE) := hCdec i
   have hbase_nn : (0 : ℝ) ≤ (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE) :=
     pow_nonneg (by have := tensor_lambda_nonneg (I := I) (M := M) i; linarith) _
   calc ‖(1 / 2 : ℝ)‖ * ‖iteratedFDerivWithin ℝ m'
          (tensorChartComponentOnModel (I := I) (M := M) g S α ![i', j']) O y +
           iteratedFDerivWithin ℝ m' (tensorChartComponentOnModel (I := I) (M := M) g S α ![j', i'])
             O y‖
       ≤ ‖(1 / 2 : ℝ)‖ * ((Cab + Cba) * N) := by
         refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
         calc ‖iteratedFDerivWithin ℝ m'
                (tensorChartComponentOnModel (I := I) (M := M) g S α ![i', j']) O y +
               iteratedFDerivWithin ℝ m'
                 (tensorChartComponentOnModel (I := I) (M := M) g S α ![j', i']) O y‖
             ≤ Cab * N + Cba * N := htri
           _ = (Cab + Cba) * N := by ring
     _ ≤ ‖(1 / 2 : ℝ)‖ * ((Cab + Cba) *
       (Cdec * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * kE))) := by
         refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
         exact mul_le_mul_of_nonneg_left hdec (by positivity)
     _ = (1 / 2 : ℝ) * (Cab + Cba) * Cdec * (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^
       (2 * kE) := by
         rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]; ring
  choose Cf hCf_nn hCf using hper
  set Cmax : ℝ := (Finset.range (m + 1)).sup'
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
    (fun b => if hb : b ≤ m then Cf b hb else 0) with hCmax_def
  have hCmax_ge : ∀ (m' : ℕ) (h : m' ≤ m), Cf m' h ≤ Cmax := by
    intro m' h
    rw [hCmax_def]
    refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun b => if hb : b ≤ m then Cf b hb else 0)
      (Finset.mem_range.mpr (by omega : m' < m + 1)))
    rw [dite_eq_left h]
  refine ⟨Cmax, 2 * kE, ?_, fun m' hm' i y hy => ?_⟩
  · exact le_trans (hCf_nn 0 (Nat.zero_le m)) (hCmax_ge 0 (Nat.zero_le m))
  · refine le_trans (hCf m' hm' i y hy) ?_
    refine mul_le_mul_of_nonneg_right (hCmax_ge m' hm') ?_
    exact pow_nonneg (by have := tensor_lambda_nonneg (I := I) (M := M) i; linarith) _

private lemma eigenChartIncrement_weighted_sq_abs_le
    (W A x : ℝ) (hW : 0 < W) (h : W ^ 2 * x ^ 2 ≤ A) :
    |x| ≤ Real.sqrt A / W := by
  have hA : 0 ≤ A := le_trans (mul_nonneg (sq_nonneg W) (sq_nonneg x)) h
  rw [le_div_iff₀ hW]
  have hs : (|x| * W) ^ 2 ≤ (Real.sqrt A) ^ 2 := by
    rw [Real.sq_sqrt hA, mul_pow, sq_abs]
    simpa only [mul_comm] using h
  exact (sq_le_sq₀ (mul_nonneg (abs_nonneg x) hW.le) (Real.sqrt_nonneg A)).mp hs

private lemma eigenChartIncrement_sqrt_mul_le
    (A W : ℝ) (hA : 0 ≤ A) :
    Real.sqrt A * W ≤ (A + W ^ 2) / 2 := by
  nlinarith only [sq_nonneg (Real.sqrt A - W), Real.sq_sqrt hA]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative (eigenvectorSmooth) in
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components (tensorChartComponentRaw) in
theorem eigenChartIncrementMode_iteratedFDerivWithin_summable_majorant
    (g : SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T)
    (φ : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ → ℝ)
    (hφ_smooth : ∀ i, ContDiff ℝ ∞ (φ i))
    (hmodemass : ∀ (k : ℕ) (σ : ℝ), 0 ≤ σ →
      ∃ Cmaj : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ, Summable Cmaj ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
              (iteratedDeriv k (φ i) t) ^ 2 ≤ Cmaj i)
    (α : M) (i' j' : Fin (Module.finrank ℝ E))
    {B : Set E} (hB_compact : IsCompact B) (hB_uniq : UniqueDiffOn ℝ B)
    (hB : B ⊆ interior (extChartAt I α).target) :
    ∀ k : ℕ, ∃ v : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ, Summable v ∧
      ∀ (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) (q : ℝ × E),
        q ∈ Set.Icc (0 : ℝ) T ×ˢ B →
        ‖iteratedFDerivWithin ℝ k (eigenChartIncrementMode (I := I) (M := M) g φ α i' j' i)
            (Set.Icc (0 : ℝ) T ×ˢ B) q‖ ≤ v i := by
  classical
  intro k
  let w : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    fun i => 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i
  have hw : ∀ i, 1 ≤ w i := by
    intro i
    dsimp [w]
    linarith [tensor_lambda_nonneg (I := I) (M := M) i]
  have hweyl : ∃ r : ℝ, 0 < r ∧ Summable (fun i => w i ^ (-r)) := by
    refine ⟨(Tensor.Spectrum.weylSobolevExp (E := E) : ℝ) + 1, by positivity, ?_⟩
    have h := Tensor.Spectrum.tensorEigen_summable_negpow (I := I) (M := M) g
      ((Tensor.Spectrum.weylSobolevExp (E := E) : ℝ) + 1) (by
        have h0 : (0 : ℝ) ≤ (Tensor.Spectrum.weylSobolevExp (E := E) : ℝ) := by positivity
        linarith)
    simpa [w, Tensor.SobolevScale.tensorSobolevWeight] using h
  have hmajor := exists_iteratedFDerivWithin_summable_majorant_of_weighted_deriv_bounds
    (w := w) hw hweyl φ (fun i => eigenSpatialFactor (I := I) (M := M) g α i' j' i)
    hT isOpen_interior hB_uniq hB ∞ le_rfl hφ_smooth
    (fun i => eigenSpatialFactor_contDiffOn (I := I) (M := M) g α i' j' i)
    (fun j _ sigma hsigma => by
      obtain ⟨Cmaj, hsum, hbound⟩ := hmodemass j sigma hsigma
      exact ⟨Cmaj, hsum, fun i t ht => by
        simpa [w, Tensor.SobolevScale.tensorSobolevWeight] using hbound i t ht⟩)
    (fun j _ => by
      obtain ⟨C, p, hC, hbound⟩ :=
        exists_eigenSpatialFactor_jet_le_lambda_pow (I := I) (M := M) g α i' j' j hB_compact hB
      exact ⟨C, p, hC, fun i y hy => by simpa [w] using hbound j le_rfl i y hy⟩)
  exact hmajor k (by simp)

end Spectral
end Analysis
end DifferentialGeometry

end
