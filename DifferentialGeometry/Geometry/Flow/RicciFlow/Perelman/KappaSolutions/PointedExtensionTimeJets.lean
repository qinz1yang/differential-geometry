module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedPullbackExtensions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TimeJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowMetricFields
public import DifferentialGeometry.Geometry.Metric.Construction.BumpTimeJets
public import DifferentialGeometry.Geometry.Metric.Construction.TensorBumpTimeJets
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section

open _root_.Bundle _root_.Manifold Filter Set
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem exists_bump_metric_time_jets
    (R : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := U)) (hS : IsSolutionOn S D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hsupp : tsupport χ ⊆ (U : Set M)) :
    ∃ B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2,
      (∀ t, B 0 t = metricTensorField
        (R.bumpExtendOpen U (S.metric t) χ hχ hχ01 hsupp)) ∧
      ∀ q t, t ≤ b → ∀ x : M,
        HasDerivWithinAt (fun s => B q s x) (B (q + 1) t x) (Iic b) t := by
  classical
  obtain ⟨A, hzero, hA⟩ := Evolution.Metric.exists_ancient_ordinary_metric_time_jets S hS hcarrier hregular
  obtain ⟨C, hCvalue, hCout, hCderiv⟩ := Geometry.Metric.exists_tensor_bump_time_tower U 2 A χ hχ hsupp (Iic b)
    (fun q t ht x => (hA q t ht x).2)
  let G : ℝ → SmoothRiemannianMetric I M :=
    fun t => R.bumpExtendOpen U (S.metric t) χ hχ hχ01 hsupp
  have hmetric (t : ℝ) (x : M) : metricTensorField (G t) x =
      C 0 t x + (1 - χ x) • metricTensorField R x := by
    apply DifferentialGeometry.Geometry.TensorField.tensor0SSpace_ext 2 x
    intro v
    simp only [metricTensorField_apply, add_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ U
    · rw [bumpExtendOpen_inner_of_mem R U (S.metric t) χ hχ hχ01 hsupp x hx,
        hCvalue 0 t x hx v, hzero t]
      erw [metricTensorField_apply (I := I) (M := U) (S.metric t) ⟨x, hx⟩ v]
      rfl
    · have hxSupp : x ∉ tsupport χ := fun h => hx (hsupp h)
      have hχzero : χ x = 0 := image_eq_zero_of_notMem_tsupport hxSupp
      rw [bumpExtendOpen_inner_of_notMem_tsupport R U (S.metric t) χ hχ hχ01 hsupp x hxSupp,
        hCout 0 t x hx]
      simp only [hχzero, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.zero_apply, sub_zero, one_mul, zero_add]
  let B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2 := fun q t =>
    match q with
    | 0 => metricTensorField (G t)
    | q + 1 => C (q + 1) t
  refine ⟨B, fun _ => rfl, ?_⟩
  intro q t ht x
  cases q with
  | zero =>
    have hd := (hCderiv 0 t ht x).add_const ((1 - χ x) • metricTensorField R x)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hmetric s x) (hmetric t x)
  | succ q => exact hCderiv (q + 1) t ht x

end

section

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance pointedJetTopology
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : TopologicalSpace P.M := P.topology
local instance pointedJetCharted
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : ChartedSpace H P.M := P.charted
local instance pointedJetSmooth
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I ∞ P.M := P.smooth
local instance pointedJetC1
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I 1 P.M :=
  IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
private local instance pointedJetT2
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : T2Space P.M := P.t2
private local instance pointedJetSigma
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : SigmaCompactSpace P.M := P.sigmaCompact

local instance pointedJetFlowTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance pointedJetFlowCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance pointedJetFlowSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
private local instance pointedJetFlowSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_pointed_extension_time_jets
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X P phi)
    {b : ℝ} (hcarrier : X.D.carrier = Iic b) (hregular : X.D.regular = Iio b) :
    ∃ G : ℕ → ℝ → SmoothRiemannianMetric I P.M,
    ∃ B : ℕ → ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := P.M) (n := ∞) 2,
      (∀ i t, B i 0 t = metricTensorField (G i t)) ∧
      (∀ i q t, t ≤ b → ∀ x : P.M,
        HasDerivWithinAt (fun s => B i q s x) (B i (q + 1) t x) (Iic b) t) ∧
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
  let G : ℕ → ℝ → SmoothRiemannianMetric I P.M := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Phi P.metric bf hsrc
  have hBi (i : ℕ) :
      ∃ B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := P.M) (n := ∞) 2,
        (∀ t, B 0 t = metricTensorField (G i t)) ∧
        ∀ q t, t ≤ b → ∀ x : P.M,
          HasDerivWithinAt (fun s => B q s x) (B (q + 1) t x) (Iic b) t := by
    let : TopologicalSpace (SourceDomain Phi i) := sourceDomTop Phi i
    let : ChartedSpace H (SourceDomain Phi i) := sourceDomCharted Phi i
    let : IsManifold I ∞ (SourceDomain Phi i) := sourceDomSmooth Phi i
    let : T2Space (SourceDomain Phi i) := sourceDomT2 Phi i
    let : SigmaCompactSpace (SourceDomain Phi i) := sourceDomSigmaOf Phi i (hsrc i)
    exact exists_bump_metric_time_jets P.metric (sourceOpen Phi i)
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.sourceFlow Phi i)
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_sourceFlow Phi i (hsrc i) (htgt i)) hcarrier hregular
      (bf.chi i) (bf.chi_smooth i) (bf.chi_mem_Icc i) (bf.chi_support i)
  choose B hBzero hBderiv using hBi
  refine ⟨G, B, hBzero, hBderiv, ?_⟩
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
  exact heq.trans (Compactness.Fields.pointed_srcMetric_inner_eq_pullback Phi hsrc i t x hx.2 v w)

theorem exists_pointed_extension_time_jets_on_closed_window
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X P phi)
    (R : SmoothRiemannianMetric I P.M)
    (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi) (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ X.D.carrier) (hreg : Ioo a b ⊆ X.D.regular) :
    ∃ B : ℕ → ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := P.M) (n := ∞) 2,
      (∀ i t, B i 0 t = metricTensorField (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Phi R bf hsrc i t)) ∧
      ∀ i q t, t ∈ Icc c b → ∀ x : P.M,
        HasDerivWithinAt (fun s => B i q s x) (B i (q + 1) t x) (Icc c b) t := by
  classical
  have hBi (i : ℕ) :
      ∃ B : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := P.M) (n := ∞) 2,
        (∀ t, B 0 t = metricTensorField (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Phi R bf hsrc i t)) ∧
        ∀ q t, t ∈ Icc c b → ∀ x : P.M,
          HasDerivWithinAt (fun s => B q s x) (B (q + 1) t x) (Icc c b) t := by
    let : TopologicalSpace (SourceDomain Phi i) := sourceDomTop Phi i
    let : ChartedSpace H (SourceDomain Phi i) := sourceDomCharted Phi i
    let : IsManifold I ∞ (SourceDomain Phi i) := sourceDomSmooth Phi i
    let : T2Space (SourceDomain Phi i) := sourceDomT2 Phi i
    let : SigmaCompactSpace (SourceDomain Phi i) := sourceDomSigmaOf Phi i (hsrc i)
    obtain ⟨A, hA0, hA⟩ :=
      CanonicalNeighborhood.exists_closedWindow_metric_time_fields
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.sourceFlow Phi i) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_sourceFlow Phi i (hsrc i) (htgt i))
        hac hcb hslab hreg
    exact Geometry.Metric.exists_bump_metric_time_jets_of_tower R (sourceOpen Phi i)
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.sourceMetric Phi i) A hA0 (Icc c b) (fun q t ht x => (hA q t ht x).2)
      (bf.chi i) (bf.chi_smooth i) (bf.chi_mem_Icc i) (bf.chi_support i)
  choose B hB0 hB using hBi
  exact ⟨B, hB0, hB⟩

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section x_descaf_design_111_17

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_pointed_metric_error_time_jets
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {c : ℝ} (hcarrier : X.D.carrier = Iic c) (hregular : X.D.regular = Iio c) :
    ∃ G : ℕ → ℝ → SmoothRiemannianMetric I L.M,
    ∃ J : ℕ → ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := L.M) (n := ∞) 2,
      (∀ i t, J i 0 t = metricTensorField (G i t) - metricTensorField (L.S.metric t)) ∧
      (∀ i q t, t ≤ c → ∀ x : L.M,
        HasDerivWithinAt (fun s => J i q s x) (J i (q + 1) t x) (Iic c) t) ∧
      ∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop,
        ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
          ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
            (G i t).inner x v w =
              ((X.term (phi i)).S.metric t).inner (Phi.map i x)
                (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w) := by
  obtain ⟨G, B, hBzero, hBderiv, hG⟩ := exists_pointed_extension_time_jets Phi hcarrier hregular
  obtain ⟨C, hCzero, hCderiv⟩ := Evolution.Metric.exists_ancient_ordinary_metric_time_jets
    L.S L.isSolution hcarrier hregular
  let B' : ℕ → ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := L.M) (n := ∞) 2 := B
  let C' : ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := L.M) (n := ∞) 2 := C
  let J : ℕ → ℕ → ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := L.M) (n := ∞) 2 :=
    fun i q t => B' i q t - C' q t
  refine ⟨G, J, ?_, ?_, hG⟩
  · intro i t
    change B' i 0 t - C' 0 t = _
    exact congrArg₂ (fun A C : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := I) (M := L.M) (n := ∞) 2 => A - C)
      (hBzero i t) (hCzero t)
  · intro i q t ht x
    change HasDerivWithinAt (fun s => B' i q s x - C' q s x)
      (B' i (q + 1) t x - C' (q + 1) t x) (Iic c) t
    exact (hBderiv i q t ht x).sub (hCderiv q t ht x).2

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
