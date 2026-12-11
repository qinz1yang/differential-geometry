module

public import DifferentialGeometry.Topology.Manifold.FineChartCover
public import DifferentialGeometry.Analysis.Sobolev.Tensor.Fine.Sobolev
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.Compactness.Paracompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Tensor

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

local notation "EuclN" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))


abbrev FineCompArray (ι : Type*) (r s : ℕ) :=
  ι → TensorCompIdx (E := E) r s → EuclN → ℝ

noncomputable def modelReconstruct (r s : ℕ)
    (u : TensorCompIdx (E := E) r s → EuclN → ℝ)
    (y : EuclN) : TensorRSModel r s ℝ E :=
  ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
    ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
      u (Idx, Jdx) y •
        tensorChartBasisElement (E := E) r s Idx Jdx

omit [NeZero (Module.finrank ℝ E)] in
theorem modelReconstruct_proj (r s : ℕ)
    (u : TensorCompIdx (E := E) r s → EuclN → ℝ)
    (P : TensorCompIdx (E := E) r s) (y : EuclN) :
    tensorChartComponentProjection (E := E) r s P.1 P.2
        (modelReconstruct (E := E) r s u y) =
      u P y := by
  classical
  rw [modelReconstruct, ← Finset.sum_product', map_sum,
    Finset.sum_eq_single_of_mem P
      (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)]
  · rw [map_smul, smul_eq_mul,
      DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentProjection_basisElement (E := E)
        r s P.1 P.1 P.2 P.2, ite_eq_left rfl, ite_eq_left rfl,
      mul_one, mul_one]
  · intro p _ hp
    rw [map_smul, smul_eq_mul,
      DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentProjection_basisElement (E := E)
        r s P.1 p.1 P.2 p.2]
    by_cases h1 : p.1 = P.1
    · have h2 : p.2 ≠ P.2 := by
        intro h2
        exact hp (Prod.ext h1 h2)
      rw [ite_eq_left h1.symm, ite_eq_right h2, mul_zero, mul_zero]
    · rw [ite_eq_right (Ne.symm h1), zero_mul, mul_zero]

omit [NeZero (Module.finrank ℝ E)] in
theorem modelReconstruct_eq (r s : ℕ) (T : TensorRSModel r s ℝ E)
    (y : EuclN) :
    modelReconstruct (E := E) r s
        (fun P _ =>
          tensorChartComponentProjection (E := E) r s P.1 P.2 T) y =
      T := by
  change (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
        tensorChartComponentProjection (E := E) r s Idx Jdx T •
          tensorChartBasisElement (E := E) r s Idx Jdx) = T
  exact (DifferentialGeometry.Geometry.Coordinates.Tensor.tensorRSModel_eq_sum_basis (E := E) r s T).symm

noncomputable def chartExtract (r s : ℕ) (α : M)
    (S : RSTensorSection I M r s) :
    TensorCompIdx (E := E) r s → EuclN → ℝ :=
  fun P => Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
    (secCompRaw (I := I) (M := M) r s S α P.1 P.2)

noncomputable def chartReconstruct (r s : ℕ) (α : M)
    (u : TensorCompIdx (E := E) r s → EuclN → ℝ) :
    RSTensorSection I M r s :=
  secModelPull (I := I) (M := M) r s α
    (modelReconstruct (E := E) r s u)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem secCompRaw_chartReconstruct (r s : ℕ) (α : M)
    (u : TensorCompIdx (E := E) r s → EuclN → ℝ)
    (P : TensorCompIdx (E := E) r s) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    secCompRaw (I := I) (M := M) r s
        (chartReconstruct (I := I) (M := M) r s α u) α P.1 P.2 x =
      u P (toEuclidean (E := E) (extChartAt I α x)) := by
  rw [chartReconstruct,
    secPull_raw_eq (E := E) (I := I) (M := M) r s α
      (modelReconstruct (E := E) r s u) P.1 P.2 hx,
    modelReconstruct_proj (E := E) r s u P]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
theorem chartExtract_coord (r s : ℕ) (α : M)
    (S : RSTensorSection I M r s)
    (P : TensorCompIdx (E := E) r s) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    chartExtract (I := I) (M := M) r s α S P
        (toEuclidean (E := E) (extChartAt I α x)) =
      secCompRaw (I := I) (M := M) r s S α P.1 P.2 x := by
  unfold chartExtract
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _
      (Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid
        (I := I) (M := M) α hx),
    Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.symm_toEuclidean_symm_toEuclidean_extChartAt
      (I := I) (M := M) α hx]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem rsTriv_base (r s : ℕ) (α : M) :
    (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet =
        (chartAt H α).source := by
  change (trivializationAt (Tensor0SModel r ℝ E)
      (fun y : M => Tensor0SSpace r I y) α).baseSet ∩
      (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).baseSet =
    (chartAt H α).source
  change (trivializationAt E (TangentSpace I) α).baseSet ∩
      (trivializationAt E (TangentSpace I) α).baseSet =
    (chartAt H α).source
  rw [Set.inter_self]
  exact trivializationAt_baseSet_eq_chartAt_source (I := I) α

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
theorem chartReconstruct_extract (r s : ℕ) (α : M)
    (S : RSTensorSection I M r s) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    chartReconstruct (I := I) (M := M) r s α
        (chartExtract (I := I) (M := M) r s α S) x =
      S x := by
  classical
  have hmodel :
      modelReconstruct (E := E) r s
          (chartExtract (I := I) (M := M) r s α S)
          (toEuclidean (E := E) (extChartAt I α x)) =
        secTriv (I := I) (M := M) r s S α x := by
    unfold modelReconstruct
    rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorRSModel_eq_sum_basis (E := E) r s
      (secTriv (I := I) (M := M) r s S α x)]
    refine Finset.sum_congr rfl ?_
    intro Idx _
    refine Finset.sum_congr rfl ?_
    intro Jdx _
    rw [chartExtract_coord (E := E) (I := I) (M := M)
      r s α S (Idx, Jdx) hx]
    rfl
  have hxbase : x ∈
      (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).baseSet := by
    rw [rsTriv_base (E := E) (I := I) (M := M) r s α]
    exact hx
  unfold chartReconstruct secModelPull
  rw [dite_eq_left hx, hmodel]
  unfold secTriv
  rw [(trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).symmL_continuousLinearMapAt
        (R := ℝ) hxbase (S x)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem chartReconstruct_fine (r s : ℕ) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (S : RSTensorSection I M r s) (x : M) :
    chartReconstruct (I := I) (M := M) r s α
        (fun P => fineLocalComp (I := I) (M := M) r s φ S α P) x =
      ((φ : M → ℝ) x *
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) • S x := by
  classical
  by_cases hx : x ∈ (chartAt H α).source
  · have hy : toEuclidean (E := E) (extChartAt I α x) ∈
        chartTargetEuclid (I := I) (M := M) α :=
      Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid
        (I := I) (M := M) α hx
    let c : ℝ := (φ : M → ℝ) x *
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x
    have hmodel :
        modelReconstruct (E := E) r s
            (fun P => fineLocalComp (I := I) (M := M) r s φ S α P)
            (toEuclidean (E := E) (extChartAt I α x)) =
          c • secTriv (I := I) (M := M) r s S α x := by
      unfold modelReconstruct
      calc
        (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              fineLocalComp (I := I) (M := M) r s φ S α (Idx, Jdx)
                  (toEuclidean (E := E) (extChartAt I α x)) •
                tensorChartBasisElement (E := E) r s Idx Jdx) =
            ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
              ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                c •
                  (secCompRaw (I := I) (M := M) r s S α Idx Jdx x •
                    tensorChartBasisElement (E := E) r s Idx Jdx) := by
          refine Finset.sum_congr rfl ?_
          intro Idx _
          refine Finset.sum_congr rfl ?_
          intro Jdx _
          rw [fineLocal_apply (I := I) (M := M) r s φ S α
              (Idx, Jdx) hy,
            secComp_coord (I := I) (M := M) r s S α (Idx, Jdx) hx,
            Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.symm_toEuclidean_symm_toEuclidean_extChartAt
              (I := I) (M := M) α hx]
          unfold secCompPou c
          rw [smul_smul]
          congr 1
          ring
        _ = c •
            (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
              ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                secCompRaw (I := I) (M := M) r s S α Idx Jdx x •
                  tensorChartBasisElement (E := E) r s Idx Jdx) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl ?_
          intro Idx _
          rw [Finset.smul_sum]
        _ = c • secTriv (I := I) (M := M) r s S α x := by
          apply congrArg (fun T : TensorRSModel r s ℝ E => c • T)
          simpa only [secCompRaw] using
            (DifferentialGeometry.Geometry.Coordinates.Tensor.tensorRSModel_eq_sum_basis (E := E) r s
              (secTriv (I := I) (M := M) r s S α x)).symm
    have hxbase : x ∈
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).baseSet := by
      rw [rsTriv_base (E := E) (I := I) (M := M) r s α]
      exact hx
    unfold chartReconstruct secModelPull
    rw [dite_eq_left hx, hmodel]
    rw [ContinuousLinearMap.map_smul]
    unfold secTriv
    rw [(trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).symmL_continuousLinearMapAt
          (R := ℝ) hxbase (S x)]
  · have hρ :
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0 := by
      by_contra hne
      exact hx (chartAtlasPOU_isSubordinate I M α
        (subset_tsupport _ hne))
    unfold chartReconstruct secModelPull
    rw [dite_eq_right hx, hρ, mul_zero, zero_smul]

noncomputable def finePouReconstruct
    {κ : M → Type*} [∀ α, Fintype (κ α)]
    (r s : ℕ) (φ : ∀ α, κ α → C^∞⟮I, M; ℝ⟯)
    (S : RSTensorSection I M r s) : RSTensorSection I M r s :=
  fun x =>
    ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      ∑ z : κ α,
        chartReconstruct (I := I) (M := M) r s α
          (fun P => fineLocalComp (I := I) (M := M) r s (φ α z) S α P) x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem finePou_retract
    {κ : M → Type*} [∀ α, Fintype (κ α)]
    (r s : ℕ) (φ : ∀ α, κ α → C^∞⟮I, M; ℝ⟯)
    (hsum : ∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      ∀ x ∈ tsupport
        (((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)),
        ∑ z : κ α, ((φ α z : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 1)
    (S : RSTensorSection I M r s) :
    finePouReconstruct (I := I) (M := M) r s φ S = S := by
  classical
  funext x
  unfold finePouReconstruct
  have hinner : ∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      (∑ z : κ α,
          chartReconstruct (I := I) (M := M) r s α
            (fun P => fineLocalComp (I := I) (M := M) r s
              (φ α z) S α P) x) =
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x • S x := by
    intro α hα
    calc
      (∑ z : κ α,
          chartReconstruct (I := I) (M := M) r s α
            (fun P => fineLocalComp (I := I) (M := M) r s
              (φ α z) S α P) x) =
        ∑ z : κ α,
          (((φ α z : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) • S x := by
          refine Finset.sum_congr rfl ?_
          intro z _
          exact chartReconstruct_fine (I := I) (M := M) r s α (φ α z) S x
      _ = ((∑ z : κ α,
            ((φ α z : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) *
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) • S x := by
          rw [Finset.sum_mul, Finset.sum_smul]
      _ = ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x • S x := by
          by_cases hρ :
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0
          · rw [hρ, mul_zero]
          · rw [hsum α hα x (subset_tsupport _ hρ), one_mul]
  calc
    (∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        ∑ z : κ α,
          chartReconstruct (I := I) (M := M) r s α
            (fun P => fineLocalComp (I := I) (M := M) r s
              (φ α z) S α P) x) =
      ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x • S x := by
          refine Finset.sum_congr rfl ?_
          intro α hα
          exact hinner α hα
    _ = (∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) • S x := by
        rw [Finset.sum_smul]
    _ = S x := by
      rw [Integration.Measure.Chart.chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x, one_smul]

noncomputable def canonicalFineChartCover
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α) (α : M) :
    DifferentialGeometry.Topology.Manifold.FineChartCover (I := I)
      (DifferentialGeometry.Topology.Manifold.extChartOpenPartialHomeomorph (I := I) α)
      (tsupport (((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)))
      (rFine α) :=
  Classical.choice (DifferentialGeometry.Topology.Manifold.existsFineChartCover (I := I)
    (DifferentialGeometry.Topology.Manifold.extChartOpenPartialHomeomorph (I := I) α)
    (isClosed_tsupport _).isCompact
    (by
      change tsupport
        (((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) ⊆
          (extChartAt I α).source
      rw [extChartAt_source]
      exact chartAtlasPOU_isSubordinate I M α)
    (hr α))

abbrev CanonicalFineIndex
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α) (α : M) : Type _ :=
  (canonicalFineChartCover (I := I) (M := M) rFine hr α).S

noncomputable def canonicalFineWeight
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (α : M) (z : CanonicalFineIndex (I := I) (M := M) rFine hr α) :
    C^∞⟮I, M; ℝ⟯ :=
  (canonicalFineChartCover (I := I) (M := M) rFine hr α).rho z

noncomputable def canonicalFineChi
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (α : M) (z : CanonicalFineIndex (I := I) (M := M) rFine hr α) :
    C^∞⟮I, M; ℝ⟯ :=
  (canonicalFineChartCover (I := I) (M := M) rFine hr α).chi z

noncomputable def canonicalFinePsi
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (α : M) (z : CanonicalFineIndex (I := I) (M := M) rFine hr α) :
    C^∞⟮I, M; ℝ⟯ :=
  (canonicalFineChartCover (I := I) (M := M) rFine hr α).psi z

abbrev CanonicalChartIndex : Type _ :=
  Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)

abbrev CanonicalFineFlatIndex
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α) : Type _ :=
  Σ a : CanonicalChartIndex (I := I) (M := M),
    CanonicalFineIndex (I := I) (M := M) rFine hr a.1

def canonicalFlatBase
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (z : CanonicalFineFlatIndex (I := I) (M := M) rFine hr) : M :=
  z.1.1

noncomputable def canonicalFlatWeight
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (z : CanonicalFineFlatIndex (I := I) (M := M) rFine hr) :
    C^∞⟮I, M; ℝ⟯ :=
  canonicalFineWeight (I := I) (M := M) rFine hr z.1.1 z.2

noncomputable def canonicalFlatChi
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (z : CanonicalFineFlatIndex (I := I) (M := M) rFine hr) :
    C^∞⟮I, M; ℝ⟯ :=
  canonicalFineChi (I := I) (M := M) rFine hr z.1.1 z.2

noncomputable def canonicalFlatPsi
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (z : CanonicalFineFlatIndex (I := I) (M := M) rFine hr) :
    C^∞⟮I, M; ℝ⟯ :=
  canonicalFinePsi (I := I) (M := M) rFine hr z.1.1 z.2

omit [NeZero (Module.finrank ℝ E)] in
theorem canonChi_weight
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (α : M) (z : CanonicalFineIndex (I := I) (M := M) rFine hr α)
    (x : M) :
    ((canonicalFineChi (I := I) (M := M) rFine hr α z :
        C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
        ((canonicalFineWeight (I := I) (M := M) rFine hr α z :
          C^∞⟮I, M; ℝ⟯) : M → ℝ) x =
      ((canonicalFineWeight (I := I) (M := M) rFine hr α z :
        C^∞⟮I, M; ℝ⟯) : M → ℝ) x := by
  by_cases hρ :
      ((canonicalFineWeight (I := I) (M := M) rFine hr α z :
        C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0
  · rw [hρ, mul_zero]
  · have hx : x ∈ tsupport
        (((canonicalFineChartCover (I := I) (M := M) rFine hr α).rho z :
          C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
      subset_tsupport _ hρ
    have hχ :
        ((canonicalFineChi (I := I) (M := M) rFine hr α z :
          C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 1 := by
      exact ((canonicalFineChartCover (I := I) (M := M) rFine hr α).chi_one z)
        |>.self_of_nhdsSet x hx
    rw [hχ, one_mul]

noncomputable def canonicalFineQMap
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    WkpTensorQuot (I := I) (M := M) r s k p hp →
      FineWkpArray (E := E)
        (CanonicalFineFlatIndex (I := I) (M := M) rFine hr) r s k p hp :=
  fineExtractMap (I := I) (M := M) r s k hp
    (canonicalFlatWeight (I := I) (M := M) rFine hr)
    (canonicalFlatBase (I := I) (M := M) rFine hr)

theorem canonicalFineQ_add
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    canonicalFineQMap (I := I) (M := M) rFine hr r s k hp
        (qadd (I := I) (M := M) r s k p hp a b) =
      fun z P => eadd k p hp Set.univ
        (canonicalFineQMap (I := I) (M := M) rFine hr r s k hp a z P)
        (canonicalFineQMap (I := I) (M := M) rFine hr r s k hp b z P) := by
  exact fineExtract_add (I := I) (M := M) r s k hp
    (canonicalFlatWeight (I := I) (M := M) rFine hr)
    (canonicalFlatBase (I := I) (M := M) rFine hr) a b

theorem canonicalFineQ_smul
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (c : ℝ) (a : WkpTensorQuot (I := I) (M := M) r s k p hp) :
    canonicalFineQMap (I := I) (M := M) rFine hr r s k hp
        (qsmul (I := I) (M := M) r s k p hp c a) =
      fun z P => esmul k p hp Set.univ c
        (canonicalFineQMap (I := I) (M := M) rFine hr r s k hp a z P) := by
  exact fineExtract_smul (I := I) (M := M) r s k hp
    (canonicalFlatWeight (I := I) (M := M) rFine hr)
    (canonicalFlatBase (I := I) (M := M) rFine hr) c a

noncomputable def canonicalFineRaw
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (r s : ℕ) (S : RSTensorSection I M r s) :
    FineCompArray (E := E)
      (CanonicalFineFlatIndex (I := I) (M := M) rFine hr) r s :=
  fun z P => fineLocalComp (I := I) (M := M) r s
    (canonicalFlatWeight (I := I) (M := M) rFine hr z) S
    (canonicalFlatBase (I := I) (M := M) rFine hr z) P

noncomputable def canonicalCutReconstruct
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (r s : ℕ)
    (u : FineCompArray (E := E)
      (CanonicalFineFlatIndex (I := I) (M := M) rFine hr) r s) :
    RSTensorSection I M r s :=
  fun x =>
    ∑ a : CanonicalChartIndex (I := I) (M := M),
      ∑ z : CanonicalFineIndex (I := I) (M := M) rFine hr a.1,
        ((canonicalFineChi (I := I) (M := M) rFine hr a.1 z :
          C^∞⟮I, M; ℝ⟯) : M → ℝ) x •
          chartReconstruct (I := I) (M := M) r s a.1
            (u ⟨a, z⟩) x

omit [NeZero (Module.finrank ℝ E)] in
theorem canonicalCut_retract
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (r s : ℕ) (S : RSTensorSection I M r s) :
    canonicalCutReconstruct (I := I) (M := M) rFine hr r s
        (canonicalFineRaw (I := I) (M := M) rFine hr r s S) =
      S := by
  classical
  funext x
  unfold canonicalCutReconstruct canonicalFineRaw
  have hinner : ∀ a : CanonicalChartIndex (I := I) (M := M),
      (∑ z : CanonicalFineIndex (I := I) (M := M) rFine hr a.1,
          ((canonicalFineChi (I := I) (M := M) rFine hr a.1 z :
            C^∞⟮I, M; ℝ⟯) : M → ℝ) x •
            chartReconstruct (I := I) (M := M) r s a.1
              (fun P => fineLocalComp (I := I) (M := M) r s
                (canonicalFineWeight (I := I) (M := M) rFine hr a.1 z)
                S a.1 P) x) =
        ((chartAtlasPOU I M a.1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x • S x := by
    intro a
    calc
      (∑ z : CanonicalFineIndex (I := I) (M := M) rFine hr a.1,
          ((canonicalFineChi (I := I) (M := M) rFine hr a.1 z :
            C^∞⟮I, M; ℝ⟯) : M → ℝ) x •
            chartReconstruct (I := I) (M := M) r s a.1
              (fun P => fineLocalComp (I := I) (M := M) r s
                (canonicalFineWeight (I := I) (M := M) rFine hr a.1 z)
                S a.1 P) x) =
        ∑ z : CanonicalFineIndex (I := I) (M := M) rFine hr a.1,
          (((canonicalFineWeight (I := I) (M := M) rFine hr a.1 z :
              C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
            ((chartAtlasPOU I M a.1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) •
              S x := by
          refine Finset.sum_congr rfl ?_
          intro z _
          rw [chartReconstruct_fine (I := I) (M := M) r s a.1
            (canonicalFineWeight (I := I) (M := M) rFine hr a.1 z) S x,
            smul_smul]
          congr 1
          rw [← mul_assoc,
            canonChi_weight (I := I) (M := M) rFine hr a.1 z x]
      _ = ((∑ z : CanonicalFineIndex (I := I) (M := M) rFine hr a.1,
            ((canonicalFineWeight (I := I) (M := M) rFine hr a.1 z :
              C^∞⟮I, M; ℝ⟯) : M → ℝ) x) *
          ((chartAtlasPOU I M a.1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) • S x := by
          rw [Finset.sum_mul, Finset.sum_smul]
      _ = ((chartAtlasPOU I M a.1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x • S x := by
          by_cases hρ :
              ((chartAtlasPOU I M a.1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0
          · rw [hρ, mul_zero]
          · have hsum :
                (∑ z : CanonicalFineIndex (I := I) (M := M) rFine hr a.1,
                  ((canonicalFineWeight (I := I) (M := M) rFine hr a.1 z :
                    C^∞⟮I, M; ℝ⟯) : M → ℝ) x) = 1 := by
              simpa only [canonicalFineWeight] using
                (canonicalFineChartCover (I := I) (M := M) rFine hr a.1).rho_sum
                  (subset_tsupport _ hρ)
            rw [hsum, one_mul]
  have hcanon :
      (∑ a : CanonicalChartIndex (I := I) (M := M),
          ((chartAtlasPOU I M a.1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) = 1 := by
    exact (Finset.sum_subtype
      (s := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M))
      (p := fun a => a ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M))
      (fun _ => Iff.rfl)
      (fun a =>
        ((chartAtlasPOU I M a : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)).symm.trans
          (Integration.Measure.Chart.chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x)
  calc
    (∑ a : CanonicalChartIndex (I := I) (M := M),
        ∑ z : CanonicalFineIndex (I := I) (M := M) rFine hr a.1,
          ((canonicalFineChi (I := I) (M := M) rFine hr a.1 z :
            C^∞⟮I, M; ℝ⟯) : M → ℝ) x •
            chartReconstruct (I := I) (M := M) r s a.1
              (fun P => fineLocalComp (I := I) (M := M) r s
                (canonicalFineWeight (I := I) (M := M) rFine hr a.1 z)
                S a.1 P) x) =
      ∑ a : CanonicalChartIndex (I := I) (M := M),
        ((chartAtlasPOU I M a.1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x • S x := by
          refine Finset.sum_congr rfl ?_
          intro a _
          exact hinner a
    _ = (∑ a : CanonicalChartIndex (I := I) (M := M),
          ((chartAtlasPOU I M a.1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) • S x := by
        rw [Finset.sum_smul]
    _ = S x := by rw [hcanon, one_smul]

omit [NeZero (Module.finrank ℝ E)] in
theorem canonicalFine_retract
    (rFine : M → ℝ) (hr : ∀ α, 0 < rFine α)
    (r s : ℕ) (S : RSTensorSection I M r s) :
    finePouReconstruct (I := I) (M := M)
        (κ := fun α => CanonicalFineIndex (I := I) (M := M) rFine hr α)
        r s (canonicalFineWeight (I := I) (M := M) rFine hr) S =
      S := by
  apply finePou_retract (I := I) (M := M) r s
    (canonicalFineWeight (I := I) (M := M) rFine hr)
  intro α _hα x hx
  exact (canonicalFineChartCover (I := I) (M := M) rFine hr α).rho_sum hx

noncomputable def fineExtract {ι : Type*} (r s : ℕ) (α : ι → M)
    (S : RSTensorSection I M r s) : FineCompArray (E := E) ι r s :=
  fun z => chartExtract (I := I) (M := M) r s (α z) S

noncomputable def fineReconstruct {ι : Type*} [Fintype ι]
    (r s : ℕ) (α : ι → M) (ρ : ι → M → ℝ)
    (u : FineCompArray (E := E) ι r s) : RSTensorSection I M r s :=
  fun x => ∑ z : ι, ρ z x •
    chartReconstruct (I := I) (M := M) r s (α z) (u z) x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
theorem fineReconstruct_extract {ι : Type*} [Fintype ι]
    (r s : ℕ) (α : ι → M) (ρ : ι → M → ℝ)
    (hsupp : ∀ z x, ρ z x ≠ 0 → x ∈ (chartAt H (α z)).source)
    (hsum : ∀ x, ∑ z : ι, ρ z x = 1)
    (S : RSTensorSection I M r s) :
    fineReconstruct (I := I) (M := M) r s α ρ
        (fineExtract (I := I) (M := M) r s α S) =
      S := by
  classical
  funext x
  unfold fineReconstruct fineExtract
  calc
    (∑ z : ι, ρ z x •
        chartReconstruct (I := I) (M := M) r s (α z)
          (chartExtract (I := I) (M := M) r s (α z) S) x) =
        ∑ z : ι, ρ z x • S x := by
          refine Finset.sum_congr rfl ?_
          intro z _
          by_cases hz : ρ z x = 0
          · simp [hz]
          · rw [chartReconstruct_extract (E := E) (I := I) (M := M)
              r s (α z) S (hsupp z x hz)]
    _ = (∑ z : ι, ρ z x) • S x := by
      rw [Finset.sum_smul]
    _ = S x := by
      rw [hsum x, one_smul]

noncomputable def fineProject {ι : Type*} [Fintype ι]
    (r s : ℕ) (α : ι → M) (ρ : ι → M → ℝ)
    (u : FineCompArray (E := E) ι r s) :
    FineCompArray (E := E) ι r s :=
  fineExtract (I := I) (M := M) r s α
    (fineReconstruct (I := I) (M := M) r s α ρ u)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
theorem fineReconstruct_project {ι : Type*} [Fintype ι]
    (r s : ℕ) (α : ι → M) (ρ : ι → M → ℝ)
    (hsupp : ∀ z x, ρ z x ≠ 0 → x ∈ (chartAt H (α z)).source)
    (hsum : ∀ x, ∑ z : ι, ρ z x = 1)
    (u : FineCompArray (E := E) ι r s) :
    fineReconstruct (I := I) (M := M) r s α ρ
        (fineProject (I := I) (M := M) r s α ρ u) =
      fineReconstruct (I := I) (M := M) r s α ρ u := by
  exact fineReconstruct_extract (E := E) (I := I) (M := M)
    r s α ρ hsupp hsum
    (fineReconstruct (I := I) (M := M) r s α ρ u)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
theorem fineProject_idem {ι : Type*} [Fintype ι]
    (r s : ℕ) (α : ι → M) (ρ : ι → M → ℝ)
    (hsupp : ∀ z x, ρ z x ≠ 0 → x ∈ (chartAt H (α z)).source)
    (hsum : ∀ x, ∑ z : ι, ρ z x = 1)
    (u : FineCompArray (E := E) ι r s) :
    fineProject (I := I) (M := M) r s α ρ
        (fineProject (I := I) (M := M) r s α ρ u) =
      fineProject (I := I) (M := M) r s α ρ u := by
  have h := congrArg
    (fineExtract (I := I) (M := M) r s α)
    (fineReconstruct_project (E := E) (I := I) (M := M)
      r s α ρ hsupp hsum u)
  simpa only [fineProject] using h

end Tensor
end Sobolev
end Analysis
end DifferentialGeometry
