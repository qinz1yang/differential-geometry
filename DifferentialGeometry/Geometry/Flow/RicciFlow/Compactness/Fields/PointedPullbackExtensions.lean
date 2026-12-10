module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.MetricExtension
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Compactness.Fields

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

local instance pullbackExtensionTopology
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : TopologicalSpace P.M := P.topology
local instance pullbackExtensionCharted
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : ChartedSpace H P.M := P.charted
local instance pullbackExtensionSmooth
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I ∞ P.M := P.smooth
private local instance pullbackExtensionT2
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : T2Space P.M := P.t2
private local instance pullbackExtensionSigma
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : SigmaCompactSpace P.M := P.sigmaCompact

local instance pullbackExtensionFlowTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance pullbackExtensionFlowCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance pullbackExtensionFlowSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
private local instance pullbackExtensionFlowSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact

theorem pointed_srcMetric_inner_eq_pullback
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X P phi)
    (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi)
    (i : ℕ) (t : ℝ) (x : P.M) (hx : x ∈ Phi.source i)
    (v w : TangentSpace I x) :
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Phi i t).inner ⟨x, hx⟩ v w =
      ((X.term (phi i)).S.metric t).inner (Phi.map i x)
        (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w) := by
  let : TopologicalSpace (SourceDomain Phi i) := sourceDomTop Phi i
  let : ChartedSpace H (SourceDomain Phi i) := sourceDomCharted Phi i
  let : IsManifold I ∞ (SourceDomain Phi i) := sourceDomSmooth Phi i
  let : T2Space (SourceDomain Phi i) := sourceDomT2 Phi i
  let : SigmaCompactSpace (SourceDomain Phi i) := sourceDomSigmaOf Phi i (hsrc i)
  let d := SourceDomainMetricData.ofRestrictPullback (I := I) (Φ := Phi) (k := i)
    (hsrc i) (fun _ => DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Phi P.metric i) (fun _ => P.metric)
  have hmetric : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Phi i t = d.pullbackMetric t :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.sourceFlow_metric_eq Phi i (hsrc i)
      (fun _ => DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetricRestriction Phi P.metric i) (fun _ => P.metric) t
  have hval : MDifferentiableAt I I
      (fun y : SourceDomain Phi i => (y : P.M)) ⟨x, hx⟩ :=
    ((contMDiff_subtype_val (I := I) (U := sourceOpen Phi i)
      (n := ∞)).contMDiffAt).mdifferentiableAt (by simp)
  have hPhi : MDifferentiableAt I I (Phi.map i) x :=
    (Phi.partialDiffeomorph i).mdifferentiableAt (by simp) hx
  have hderiv (z : TangentSpace I x) :
      mfderiv I I (fun y : SourceDomain Phi i => Phi.map i (y : P.M)) ⟨x, hx⟩ z =
        mfderiv I I (Phi.map i) x z := by
    have hcomp := mfderiv_comp_apply (⟨x, hx⟩ : SourceDomain Phi i) hPhi hval z
    have hincl :
        mfderiv I I (fun y : SourceDomain Phi i => (y : P.M)) ⟨x, hx⟩ z = z :=
      mfderiv_subtype_val_apply (I := I) (sourceOpen Phi i) ⟨x, hx⟩ z
    exact hcomp.trans (congrArg (mfderiv I I (Phi.map i) x) hincl)
  rw [hmetric]
  exact (d.pullback_inner t ⟨x, hx⟩ v w).trans
    (congrArg₂ (fun v' w' => ((X.term (phi i)).S.metric t).inner
      (Phi.map i x) v' w') (hderiv v) (hderiv w))

theorem exists_pointed_pullback_metric_extensions
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X P phi) :
    ∃ G : ℕ → ℝ → SmoothRiemannianMetric I P.M,
      ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
        ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
          ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
            (G i t).inner x v w =
              ((X.term (phi i)).S.metric t).inner (Phi.map i x)
                (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w) := by
  classical
  have hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (Phi.source_open i)
  have htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (Phi.target_open i)
  obtain ⟨bf⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.nonempty_bumpFamily Phi
  refine ⟨DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Phi P.metric bf hsrc, ?_⟩
  intro K hK
  obtain ⟨N, hN⟩ := bf.grow_cover K hK
  filter_upwards [Filter.eventually_ge_atTop N] with i hi
  obtain ⟨W, hW, hgrow, hchi⟩ := bf.chi_one i
  refine ⟨W ∩ Phi.source i, hW.inter (Phi.source_open i),
    fun x hx => ⟨hgrow (hN i hi hx), bf.grow_subset i (hN i hi hx)⟩,
    inter_subset_right, ?_⟩
  intro t x hx v w
  have heq := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt_inner_of_mem Phi P.metric bf hsrc i t x hx.2 v w
  rw [hchi x hx.1, one_smul, sub_self, zero_smul, add_zero] at heq
  exact heq.trans (pointed_srcMetric_inner_eq_pullback Phi hsrc i t x hx.2 v w)

end DifferentialGeometry.RicciFlow.Compactness.Fields

end

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Compactness.Fields

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [local instance] DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact

theorem eventually_gSeqExt_eq_pullback
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X P phi)
    (R : SmoothRiemannianMetric I P.M)
    (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi) (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi) :
    ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Phi R bf hsrc i t).inner x v w =
            ((X.term (phi i)).S.metric t).inner (Phi.map i x)
              (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w) := by
  intro K hK
  obtain ⟨N, hN⟩ := bf.grow_cover K hK
  filter_upwards [Filter.eventually_ge_atTop N] with i hi
  obtain ⟨W, hW, hgrow, hchi⟩ := bf.chi_one i
  refine ⟨W ∩ Phi.source i, hW.inter (Phi.source_open i),
    fun x hx => ⟨hgrow (hN i hi hx), bf.grow_subset i (hN i hi hx)⟩,
    inter_subset_right, ?_⟩
  intro t x hx v w
  have heq := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt_inner_of_mem Phi R bf hsrc i t x hx.2 v w
  rw [hchi x hx.1, one_smul, sub_self, zero_smul, add_zero] at heq
  exact heq.trans (pointed_srcMetric_inner_eq_pullback Phi hsrc i t x hx.2 v w)

end DifferentialGeometry.RicciFlow.Compactness.Fields

end
