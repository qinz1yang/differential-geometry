module

public import DifferentialGeometry.Geometry.Coordinates.TensorRegularity
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.InverseGram
public import DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
public import DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism
public import DifferentialGeometry.Geometry.Connection.ConnectionDifference.Basic
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.CoefficientFields
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.ChristoffelCoefficients
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JointSmoothness
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.ProductSection
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.TameEnvelope
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.KernelJetGrid
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.Pairing
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.FiberOperators
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.SMul
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Bounds




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

section JointSmoothness

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem jointField_add {d : ℕ} {S : Set ℝ}
    (A B : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (A p)) ((Set.univ : Set M) ×ˢ S))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (B p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (A p + B p))
      ((Set.univ : Set M) ×ˢ S) := by
  let _ := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) d
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z)).mp (hA p₀ hp₀)
  have hB' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z)).mp (hB p₀ hp₀)
  refine (hA'.2.add hB'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact ((e.linear ℝ hx).map_add (A p) (B p)).symm
  · exact ((e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_add
      (A p₀) (B p₀)).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem jointField_sub {d : ℕ} {S : Set ℝ}
    (A B : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (A p)) ((Set.univ : Set M) ×ˢ S))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (B p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (A p - B p))
      ((Set.univ : Set M) ×ˢ S) := by
  let _ := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) d
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z)).mp (hA p₀ hp₀)
  have hB' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z)).mp (hB p₀ hp₀)
  refine (hA'.2.sub hB'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact ((e.linear ℝ hx).map_sub (A p) (B p)).symm
  · exact ((e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_sub
      (A p₀) (B p₀)).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem jointField_smul {d : ℕ} {S : Set ℝ} (a : ℝ)
    (A : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (A p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (a • A p))
      ((Set.univ : Set M) ×ˢ S) := by
  let _ := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) d
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z)).mp (hA p₀ hp₀)
  refine ((contMDiffWithinAt_const (c := a)).smul (I := 𝓘(ℝ, ℝ))
    hA'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact ((e.linear ℝ hx).map_smul a (A p)).symm
  · exact ((e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_smul
      a (A p₀)).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem jointField_neg {d : ℕ} {S : Set ℝ}
    (A : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (A p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (-A p))
      ((Set.univ : Set M) ×ˢ S) := by
  have h := jointField_smul (I := I) (M := M) (d := d) (S := S) (-1 : ℝ) A hA
  refine h.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 t) ?_
  rw [neg_one_smul]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem slotPermField_jointContMDiffOn {d : ℕ} (ρ : Equiv.Perm (Fin d)) {S : Set ℝ}
    (Z : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I p.1)
    (hZ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (Z p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1
        (slotPermCLM (I := I) ρ p.1 (Z p)))
      ((Set.univ : Set M) ×ˢ S) := by
  have h := domDomCongrField_jointContMDiffOn (I := I) ρ (S := S) Z hZ
  refine h.congr (fun p _ => ?_)
  exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 t)
    (slotPermCLM_apply (I := I) ρ p.1 (Z p))

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem tensorProdField_jointContMDiffOn (m k : ℕ) {S : Set ℝ}
    (P : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace m I p.1)
    (Q : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace k I p.1)
    (hP : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel m ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel m ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace m I z) p.1 (P p))
      ((Set.univ : Set M) ×ˢ S))
    (hQ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel k ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel k ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace k I z) p.1 (Q p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + k) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + k) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + k) I z) p.1
        (tensorProdWithCLM (I := I) m k p.1 (P p) (Q p)))
      ((Set.univ : Set M) ×ˢ S) := by
  simpa only [tensorProdWithCLM_apply] using
    DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.contMDiffOn_tensor0SProduct_section
      (I := I) (IP := I.prod 𝓘(ℝ, ℝ)) (b := Prod.fst) contMDiff_fst P Q hP hQ

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem connContrField_jointContMDiffOn (m k : ℕ) {S : Set ℝ}
    (Bf : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (k + 1) I p.1)
    (hBf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 (k + 1) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 (k + 1) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (k + 1) I z) p.1 (Bf p))
      ((Set.univ : Set M) ×ˢ S))
    (Df : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1) I p.1)
    (hDf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + 1) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + 1) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1) I z) p.1 (Df p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + 1 + k) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + 1 + k) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1 + k) I z) p.1
        (connContrCLM (I := I) m k p.1 (Bf p) (Df p)))
      ((Set.univ : Set M) ×ˢ S) := by
  have hΨ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 (m + 1 + k + 1) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 (m + 1 + k + 1) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (m + 1 + k + 1) I z) p.1
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (m + 1 + k + 1) I p.1 from
          (tensorProdWithCLM (I := I) (m + 1) (k + 1) p.1 (Df p)).comp
            (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I p.1 →L[ℝ]
                DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I p.1 from Bf p)))
      ((Set.univ : Set M) ×ˢ S) := by
    apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
      (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
      (V₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z)
      (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + 1 + k + 1) ℝ E)
      (V₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1 + k + 1) I z)
      (φ := fun p : M × ℝ =>
        (tensorProdWithCLM (I := I) (m + 1) (k + 1) p.1 (Df p)).comp
          (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I p.1 →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I p.1 from Bf p))
      (S := S)
    intro om
    have homj : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z) p.1 (om p.1))
        ((Set.univ : Set M) ×ˢ S) :=
      om.contMDiff.comp_contMDiffOn contMDiffOn_fst
    have hBom : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel (k + 1) ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (k + 1) ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I z) p.1
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I p.1 →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I p.1 from Bf p) (om p.1)))
        ((Set.univ : Set M) ×ˢ S) :=
      ContMDiffOn.clm_bundle_apply (b := Prod.fst) hBf homj
    have hprod := tensorProdField_jointContMDiffOn (I := I) (M := M) (m + 1) (k + 1) (S := S)
      (fun p => Df p)
      (fun p => (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I p.1 →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I p.1 from Bf p) (om p.1))
      hDf hBom
    refine hprod.congr (fun p _ => ?_)
    exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + 1 + k + 1) ℝ E)
      (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1 + k + 1) I z) p.1 t) rfl
  have hTr := contractTraceField_jointContMDiffOn (I := I) 0 (m + 1 + k) (S := S)
    (fun p : M × ℝ =>
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 (m + 1 + k + 1) I p.1 from
        (tensorProdWithCLM (I := I) (m + 1) (k + 1) p.1 (Df p)).comp
          (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I p.1 →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (k + 1) I p.1 from Bf p)))
    hΨ
  have hunit : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I z) p.1
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) p.1))
      ((Set.univ : Set M) ×ˢ S) :=
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I)
      (M := M)).contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hEval := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hTr hunit
  refine hEval.congr (fun p _ => ?_)
  exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (m + 1 + k) ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (m + 1 + k) I z) p.1 t) rfl

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem connectionDifferenceSection_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I z) p.1
        ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  let φ : ∀ p : M × ℝ,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I p.1 →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I p.1 :=
    fun p =>
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I p.1 →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I p.1 from
        Tensor.CovGrad.ConnectionDifference.raisedKoszulFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1).comp
          ((DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ p.1).comp
            (inverseMetricSharpFib (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1))
  have happly : ∀ om : Cₛ^∞⟮I; DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E,
      (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z)⟯,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 (φ p (om p.1)))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    intro om
    have homj : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z) p.1 (om p.1))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
      om.contMDiff.comp_contMDiffOn contMDiffOn_fst
    have hsharpom := ContMDiffOn.clm_bundle_apply (b := Prod.fst)
      (inverseMetricSharpField_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ') homj
    have hflatj : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, E →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
          (E := fun z : M => TangentSpace I z →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z) p.1
          (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ p.1))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
      (Tensor.CovGrad.ConnectionDifference.g0FlatField_contMDiff (I := I) g₀).comp_contMDiffOn contMDiffOn_fst
    have hflatom := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hflatj hsharpom
    have hkosom := ContMDiffOn.clm_bundle_apply (b := Prod.fst)
      (CovariantJetDecomposition.CorrectionFields.correctionField_raisedKoszulFib_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ') hflatom
    refine hkosom.congr (fun p _ => ?_)
    rfl
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
    (V₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (V₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z)
    (φ := φ)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    happly
  refine hCLM.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I z) p.1 t) ?_
  dsimp only [φ]
  rw [Tensor.CovGrad.ConnectionDifference.connectionDifferenceSection_eq_operatorFieldComposition_raisedKoszul_sharpFlatEndoCc (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)]
  rw [DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_toSection, Tensor.CovGrad.ConnectionDifference.raisedKoszul_toSection, Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc_toSection]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem connIns_joint
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 4 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 4 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 4 I z) p.1
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 4 I p.1 from
          connContrCLM (I := I) 2 1 p.1
            ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
    (V₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
    (V₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
  intro D
  have hD : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1 (D p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    D.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have h := connContrField_jointContMDiffOn (I := I) 2 1
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p => (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1)
    (connectionDifferenceSection_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ')
    (fun p => D p.1) hD
  refine h.congr (fun p _ => ?_)
  exact congrArg (fun z => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
    (E := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x) p.1 z) rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem covGradConnectionDifference_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I z) p.1
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀)).toSection p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have h := Tensor.CovGrad.Parametric.covGrad_step_jointContMDiffOn (I := I) (M := M) g₀ 1 2
    (fun s => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)
    (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (connectionDifferenceSection_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ')
  exact h

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem order1CLM_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (Z : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I p.1)
    (hZ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1 (Z p))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ'))) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) p.1
        (linearizedRicciConnectionDifferenceOrder1CLM (I := I) p.1
          ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1)
          (Z p)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  set S := metricPerturbationPathDomain (δ := δ) (δ' := δ') with hS
  set Af : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I p.1 :=
    fun p => (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1
    with hAf
  have hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I z) p.1 (Af p))
      ((Set.univ : Set M) ×ˢ S) :=
    connectionDifferenceSection_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
  have hpre102 := slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne (S := S) Z hZ
  have hpre120 := slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs (S := S) Z hZ
  have h₁ := slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.kernelOutputSlotCycleOneThreeTwo (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne p.1 (Z p)) hpre102)
  have h₂ := slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.kernelOutputSlotSwapOneTwo (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs p.1 (Z p)) hpre120)
  have h₃ := slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA (fun p => Z p) hZ)
  have h₄ := slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneThreeTwo (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne p.1 (Z p)) hpre102)
  have h₅ := slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneTwo (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs p.1 (Z p)) hpre120)
  have hsum := jointField_neg (I := I) (M := M) (d := 4) (S := S) _
    (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _
      (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _
        (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _
          (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _ h₁ h₂) h₃) h₄) h₅)
  refine hsum.congr (fun p _ => ?_)
  exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) p.1 t) rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem order0CLM_apply_eq (x : M)
    (A : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I x)
    (DA : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x)
    (Z : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x) :
    linearizedRicciConnectionDifferenceOrder0CLM (I := I) x A DA Z =
      slotPermCLM (I := I) Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo x (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne x (connContrCLM (I := I) 1 1 x A (Z))))
      + slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks x (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne x (connContrCLM (I := I) 1 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm x (Z)))))
      + slotPermCLM (I := I) Spectral.ricciQuadraticPermutationCycleZeroThreeTwo x (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs x (connContrCLM (I := I) 1 1 x A (Z))))
      + slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneThreeTwo x (connContrCLM (I := I) 2 1 x A (connContrCLM (I := I) 1 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm x (Z))))
      + slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneTwo x (connContrCLM (I := I) 2 1 x A (connContrCLM (I := I) 1 1 x A (Z)))
      + slotPermCLM (I := I) Spectral.ricciQuadraticPermutationSwapZeroTwo x (connContrCLM (I := I) 2 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs x (connContrCLM (I := I) 1 1 x A (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm x (Z)))))
      - slotPermCLM (I := I) permutationFinFourCycleZeroThreeTwoOne x (connContrCLM (I := I) 1 2 x DA (Z))
      - slotPermCLM (I := I) Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne x (connContrCLM (I := I) 1 2 x DA (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm x (Z))) := by
  rfl

omit [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
private theorem order0CLM_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (Z : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I p.1)
    (hZ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 (Z p))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ'))) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) p.1
        (linearizedRicciConnectionDifferenceOrder0CLM (I := I) p.1
          ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1)
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀)).toSection p.1)
          (Z p)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  set S := metricPerturbationPathDomain (δ := δ) (δ' := δ') with hS
  set Af : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I p.1 :=
    fun p => (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1
    with hAf
  set DAf : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I p.1 :=
    fun p => (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀)).toSection p.1
    with hDAf
  have hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I z) p.1 (Af p))
      ((Set.univ : Set M) ×ˢ S) :=
    connectionDifferenceSection_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
  have hDA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I z) p.1 (DAf p))
      ((Set.univ : Set M) ×ˢ S) :=
    covGradConnectionDifference_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
  have hZswap := slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm (S := S) Z hZ
  have hinnJ := connContrField_jointContMDiffOn (I := I) 1 1 (S := S) Af hA (fun p => Z p) hZ
  have hinnJ' := connContrField_jointContMDiffOn (I := I) 1 1 (S := S) Af hA
    (fun p => slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm p.1 (Z p)) hZswap
  have hu₃ := slotPermField_jointContMDiffOn (I := I) Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne p.1
        (connContrCLM (I := I) 1 1 p.1 (Af p) (Z p)))
      (slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne (S := S) _ hinnJ))
  have hu₄ := slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne p.1
        (connContrCLM (I := I) 1 1 p.1 (Af p) (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm p.1 (Z p))))
      (slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapZeroOne (S := S) _ hinnJ'))
  have hu₅ := slotPermField_jointContMDiffOn (I := I) Spectral.ricciQuadraticPermutationCycleZeroThreeTwo (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs p.1
        (connContrCLM (I := I) 1 1 p.1 (Af p) (Z p)))
      (slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs (S := S) _ hinnJ))
  have hu₆ := slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneThreeTwo (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => connContrCLM (I := I) 1 1 p.1 (Af p) (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm p.1 (Z p)))
      hinnJ')
  have hu₇ := slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneTwo (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => connContrCLM (I := I) 1 1 p.1 (Af p) (Z p))
      hinnJ)
  have hu₈ := slotPermField_jointContMDiffOn (I := I) Spectral.ricciQuadraticPermutationSwapZeroTwo (S := S) _
    (connContrField_jointContMDiffOn (I := I) 2 1 (S := S) Af hA
      (fun p => slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs p.1
        (connContrCLM (I := I) 1 1 p.1 (Af p) (slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm p.1 (Z p))))
      (slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs (S := S) _ hinnJ'))
  have hu₁ := slotPermField_jointContMDiffOn (I := I) permutationFinFourCycleZeroThreeTwoOne (S := S) _
    (connContrField_jointContMDiffOn (I := I) 1 2 (S := S) DAf hDA (fun p => Z p) hZ)
  have hu₂ := slotPermField_jointContMDiffOn (I := I) Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne (S := S) _
    (connContrField_jointContMDiffOn (I := I) 1 2 (S := S) DAf hDA
      (fun p => slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderZero.innerContractionSwapPerm p.1 (Z p)) hZswap)
  have hsum := jointField_sub (I := I) (M := M) (d := 4) (S := S) _ _
    (jointField_sub (I := I) (M := M) (d := 4) (S := S) _ _
      (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _
        (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _
          (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _
            (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _
              (jointField_add (I := I) (M := M) (d := 4) (S := S) _ _ hu₃ hu₄) hu₅) hu₆) hu₇)
        hu₈) hu₁) hu₂
  refine hsum.congr (fun p _ => ?_)
  apply TotalSpace.mk_inj.mpr
  simpa only [Af, DAf] using
    (order0CLM_apply_eq (E := E) (H := H) (I := I) (M := M)
      p.1 (Af p) (DAf p) (Z p))

set_option backward.isDefEq.respectTransparency false in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem fourTrace_joint
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (Z : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I p.1)
    (hZ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) p.1 (Z p))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ'))) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1
        (ricciCometricFourTraceCLM (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 (Z p)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  set S := metricPerturbationPathDomain (δ := δ) (δ' := δ') with hS
  have ha := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2) g₀ T T' hδ hδ'
    (fun p => slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123 p.1 (Z p))
    (slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123 (S := S) Z hZ)
  have hb := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2) g₀ T T' hδ hδ'
    (fun p => slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm p.1 (Z p))
    (slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm (S := S) Z hZ)
  have hc := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2) g₀ T T' hδ hδ'
    (fun p => Z p) hZ
  have hd := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2) g₀ T T' hδ hδ'
    (fun p => slotPermCLM (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks p.1 (Z p))
    (slotPermField_jointContMDiffOn (I := I) RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks (S := S) Z hZ)
  have hcomb := jointField_smul (I := I) (M := M) (d := 2) (S := S) ((1 : ℝ) / 2) _
    (jointField_sub (I := I) (M := M) (d := 2) (S := S) _ _
      (jointField_sub (I := I) (M := M) (d := 2) (S := S) _ _
        (jointField_add (I := I) (M := M) (d := 2) (S := S) _ _ ha hb) hc) hd)
  refine hcomb.congr (fun p _ => ?_)
  exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 t) rfl

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrder1Fib_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I z) p.1
        (linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
    (V₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (V₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z)
    (φ := fun p : M × ℝ => linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
  intro Y
  have hYj : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  let Z : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I p.1 := fun p =>
    linearizedRicciConnectionDifferenceOrder1CLM (I := I) p.1
      ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1)
      (Y p.1)
  have hE1 : ContMDiffOn
      (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk'
        (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) p.1 (Z p))
      ((Set.univ : Set M) ×ˢ
        metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    exact order1CLM_metricPerturbationPath_jointContMDiffOn
      (I := I) g₀ T T' hδ hδ' (fun p => Y p.1) hYj
  have hvalue (p : M × ℝ) :
      ricciCometricFourTraceCLM (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 (Z p) =
        linearizedRicciConnectionDifferenceOrder1CometricTracedCLM
          (I := I) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
          (Y p.1) := by
    dsimp only [Z]
    rw [linearizedRicciConnectionDifferenceOrder1CometricTracedCLM,
      ContinuousLinearMap.comp_apply]
  have hCK := fourTrace_joint (I := I) g₀ T T' hδ hδ' Z hE1
  refine hCK.congr (fun p _ => ?_)
  refine TotalSpace.ext rfl ?_
  rw [hvalue p]

omit [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
theorem linearizedRicciConnectionDifferenceOrder0Fib_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 2 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 2 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 2 2 I z) p.1
        (linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (V₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (V₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z)
    (φ := fun p : M × ℝ => linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
  intro Y
  have hYj : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hE0 := order0CLM_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
    (fun p => Y p.1) hYj
  have hCK := fourTrace_joint (I := I) g₀ T T' hδ hδ'
    (fun p => linearizedRicciConnectionDifferenceOrder0CLM (I := I) p.1
      ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀).toSection p.1)
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀)).toSection p.1)
      (Y p.1))
    hE0
  refine hCK.congr (fun p _ => ?_)
  apply TotalSpace.mk_inj.mpr
  rw [linearizedRicciConnectionDifferenceOrder0CometricTracedCLM]
  rw [ContinuousLinearMap.comp_apply]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem linearizedRicciConnectionDifferenceOrder0Coeff_jointContMDiffOn_smallPerturbationSet
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ') (δ := δ) (δ' := δ') := by
  have h := linearizedRicciConnectionDifferenceOrder0Fib_metricPerturbationPath_jointContMDiffOn
    (I := I) g₀ T T' hδ hδ'
  refine h.congr (fun p _ => ?_)
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrder1Coeff_jointContMDiffOn_smallPerturbationSet
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 3
      (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ') (δ := δ) (δ' := δ') := by
  have h := linearizedRicciConnectionDifferenceOrder1Fib_metricPerturbationPath_jointContMDiffOn
    (I := I) g₀ T T' hδ hδ'
  refine h.congr (fun p _ => ?_)
  rfl

end JointSmoothness




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Bounds
