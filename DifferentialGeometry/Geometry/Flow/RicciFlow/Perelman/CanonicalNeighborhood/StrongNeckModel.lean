module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Neck.CylinderReferenceModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StrongNeck
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StrongNeckRecognition
public import DifferentialGeometry.Geometry.Metric.Construction.TensorOpenExtension
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Locality
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.OpenTensorJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness.Basic

public section

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open CanonicalNeighborhood CanonicalNeighborhood KappaSolutions
open DifferentialGeometry.Topology.Homotopy.LoopModel

private theorem strongNeckBackgroundMetric_eq_reference (epsilon s : ℝ) (hs : s ≤ 0) :
    strongNeckBackgroundMetric epsilon s =
      (Geometry.Neck.cylinderReferenceMetric s).restrictOpen (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) := by
  rw [strongNeckBackgroundMetric_of_nonpos epsilon s hs]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  change (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric s (hs.trans_lt (by norm_num))).inner x.val v w =
    (Geometry.Neck.cylinderReferenceMetric s).inner x.val v w
  exact (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner s (hs.trans_lt (by norm_num))
    x.val.1 x.val.2 v.1 w.1 v.2 w.2).trans
      (Geometry.Neck.cylinderReferenceMetric_inner s hs x.val v w).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere} {p : M} {t epsilon : ℝ}

private theorem strongNeckTensorNorm_bound
    (W : StrongNeckWitness S D yStar p t epsilon)
    (hKU : (univ ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹ : Set Geometry.Neck.Cylinder) ⊆
      DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)
    (jet : ℕ → ℝ → Tensor0SField (I := Geometry.Neck.CylinderModel) (M := Geometry.Neck.Cylinder) (n := ∞) 2)
    (hjet : ∀ (b : ℕ) (s : ℝ), s ∈ Icc (-1 : ℝ) 0 →
      ∀ (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon),
        x.val ∈ (univ ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹ : Set Geometry.Neck.Cylinder) →
        ∀ (v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel x), jet b s x.val v = W.jet b s x v)
    (a b : ℕ) (hab : a + 2 * b ≤ Nat.ceil epsilon⁻¹)
    (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) (y : Geometry.Neck.Cylinder)
    (hy : y ∈ (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ : Set Geometry.Neck.Cylinder)) :
    tensor02CovDerivNormWith a (jet b s)
      (Geometry.Neck.cylinderReferenceMetric s) (Geometry.Neck.cylinderReferenceMetric s) y ≤ epsilon := by
  classical
  let K : Set Geometry.Neck.Cylinder := univ ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹
  let U : Set Geometry.Neck.Cylinder := univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹
  have hUK : U ⊆ K := fun _ hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩
  let x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon := ⟨y, hKU (hUK hy)⟩
  have hnear : {z : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon | z.val ∈ U} ∈ 𝓝 x :=
    ((isOpen_univ.prod isOpen_Ioo).preimage continuous_subtype_val).mem_nhds hy
  have heq : ∀ᶠ z : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon in 𝓝 x,
      restrictOpen0S (I := Geometry.Neck.CylinderModel) 2 (V := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (jet b s) z =
        W.jet b s z := by
    filter_upwards [hnear] with z hz
    ext v
    exact hjet b s hs z (hUK hz) v
  obtain ⟨delta, _, hdelta, hc⟩ := W.closeness
  calc
    tensor02CovDerivNormWith a (jet b s)
        (Geometry.Neck.cylinderReferenceMetric s) (Geometry.Neck.cylinderReferenceMetric s) y =
      tensor02CovDerivNormWith a
        (restrictOpen0S (I := Geometry.Neck.CylinderModel) 2 (V := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (jet b s))
        (strongNeckBackgroundMetric epsilon s) (strongNeckBackgroundMetric epsilon s) x := by
          rw [strongNeckBackgroundMetric_eq_reference epsilon s hs.2,
            Geometry.Metric.Convergence.tensor02CovDerivNormWith_restrictOpen0S]
    _ = tensor02CovDerivNormWith a (W.jet b s)
        (strongNeckBackgroundMetric epsilon s) (strongNeckBackgroundMetric epsilon s) x :=
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.tensor02CovDerivNormWith_eq_of_eventuallyEq _ _ _ _ a x heq
    _ ≤ delta := hc a b hab s hs x ⟨hy.2.1.le, hy.2.2.le⟩
    _ ≤ epsilon := hdelta.le

theorem KappaSolutions.StrongNeckWitness.exists_strongNeck
    (W : StrongNeckWitness S D yStar p t epsilon) (hsmall : epsilon < 1 / 11) :
    ∃ N : StrongNeck S D epsilon p t,
      N.map.source = DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon ∧
      N.map.target = range W.embedding ∧
      N.center = yStar ∧
      (∀ z : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon, N.map z.val = W.embedding z) ∧
      N.map '' (univ ×ˢ ({0} : Set ℝ)) = W.embedding '' DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckCentralDomain epsilon := by
  classical
  obtain ⟨F, hsource, htarget, hmap, hcentral⟩ := W.exists_partialDiffeomorph
  let K : Set Geometry.Neck.Cylinder := univ ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹
  let U : Set Geometry.Neck.Cylinder := univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hKU : K ⊆ DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon := by
    intro x hx
    change -epsilon⁻¹ - 1 < x.2 ∧ x.2 < epsilon⁻¹ + 1
    exact ⟨(sub_lt_self (-epsilon⁻¹) zero_lt_one).trans_le hx.2.1,
      hx.2.2.trans_lt (lt_add_one epsilon⁻¹)⟩
  have hUK : U ⊆ K := fun _ hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩
  let P : ℝ → Tensor0SField (I := Geometry.Neck.CylinderModel) (M := Geometry.Neck.Cylinder) (n := ∞) 2 := fun s =>
    (exists_tensor0SField_eqOn_openSubtype 2 (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) hK hKU
      (DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (strongNeckNormalizedMetric S p t W.scalar_pos W.smooth_embedding s))).choose
  have hP (s : ℝ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (hx : x.val ∈ K)
      (v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel x) :
      P s x.val v =
        (strongNeckNormalizedMetric S p t W.scalar_pos W.smooth_embedding s).inner x (v 0) (v 1) :=
    (exists_tensor0SField_eqOn_openSubtype 2 (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) hK hKU
      (DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (strongNeckNormalizedMetric S p t W.scalar_pos W.smooth_embedding s))).choose_spec
        x hx v
  let J : ℕ → ℝ → Tensor0SField (I := Geometry.Neck.CylinderModel) (M := Geometry.Neck.Cylinder) (n := ∞) 2 := fun b s =>
    (exists_tensor0SField_eqOn_openSubtype 2 (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) hK hKU (W.jet b s)).choose
  have hJ (b : ℕ) (s : ℝ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (hx : x.val ∈ K)
      (v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel x) : J b s x.val v = W.jet b s x v :=
    (exists_tensor0SField_eqOn_openSubtype 2 (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) hK hKU
      (W.jet b s)).choose_spec x hx v
  let jet : ℕ → ℝ → Tensor0SField (I := Geometry.Neck.CylinderModel) (M := Geometry.Neck.Cylinder) (n := ∞) 2
    | 0, s => P s - DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (Geometry.Neck.cylinderReferenceMetric s)
    | b + 1, s => J (b + 1) s
  have hjet (b : ℕ) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0)
      (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (hx : x.val ∈ K)
      (v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel x) : jet b s x.val v = W.jet b s x v := by
    cases b with
    | zero =>
      change P s x.val v - (Geometry.Neck.cylinderReferenceMetric s).inner x.val (v 0) (v 1) = _
      refine (congrArg (fun r : ℝ => r -
        (Geometry.Neck.cylinderReferenceMetric s).inner x.val (v 0) (v 1)) (hP s x hx v)).trans ?_
      rw [W.jet_zero s hs x v,
        strongNeckBackgroundMetric_eq_reference epsilon s hs.2,
        SmoothRiemannianMetric.restrictOpen_inner]
    | succ b => exact hJ (b + 1) s x hx v
  have hderiv (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (v : TangentSpace Geometry.Neck.CylinderModel x) :
      mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding x v = mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F x.val v := by
    have hfun : (F ∘ (Subtype.val : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon → Geometry.Neck.Cylinder)) =
        W.embedding := funext hmap
    have hF := F.mdifferentiableAt (by decide)
      (by rw [hsource]; exact x.property)
    have hval : MDifferentiableAt Geometry.Neck.CylinderModel Geometry.Neck.CylinderModel
        (Subtype.val : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon → Geometry.Neck.Cylinder) x :=
      (contMDiff_subtype_val (I := Geometry.Neck.CylinderModel) (U := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)
        (n := ∞)).mdifferentiableAt (by decide)
    have h := mfderiv_comp x hF hval
    rw [hfun, mfderiv_subtype_val] at h
    exact DFunLike.congr_fun h v
  have hclose (a b : ℕ) (hab : a + 2 * b ≤ Nat.ceil epsilon⁻¹)
      (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) (y : Geometry.Neck.Cylinder) (hy : y ∈ U) :
      tensor02CovDerivNormWith a (jet b s)
        (Geometry.Neck.cylinderReferenceMetric s) (Geometry.Neck.cylinderReferenceMetric s) y ≤ epsilon := by
    exact strongNeckTensorNorm_bound W hKU jet hjet a b hab s hs y hy
  let cmp : DifferentialGeometry.Geometry.Neck.MetricComparisonOn Geometry.Neck.cylinderReference.metric
      (rescaledMetric S t (S.scalar t p) W.scalar_pos) F U (Icc (-1 : ℝ) 0)
      (Nat.ceil epsilon⁻¹) epsilon :=
    { pullback := P
      pullback_eq := by
        intro s y hy v
        let x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon := ⟨y, hKU (hUK hy)⟩
        refine (hP s x (hUK hy) v).trans ?_
        erw [strongNeckNormalizedMetric_inner, ← hmap x,
          hderiv x (v 0), hderiv x (v 1)]
        rfl
      jet := jet
      jet_zero := fun _ _ _ => rfl
      jet_succ := by
        intro b s hs y hy v
        let x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon := ⟨y, hKU (hUK hy)⟩
        refine (hjet (b + 1) s hs x (hUK hy) v).trans ?_
        apply ((W.jet_succ b s hs x v).derivWithin
          (uniqueDiffOn_Icc (neg_lt_zero.mpr zero_lt_one : (-1 : ℝ) < 0) s hs)).symm.trans
        exact derivWithin_congr (fun r hr => (hjet b r hr x (hUK hy) v).symm)
          (hjet b s hs x (hUK hy) v).symm
      equivalence := by
        intro s hs y hy v
        apply DifferentialGeometry.Geometry.Metric.Convergence.tensor_apply_bounds_of_metricTensorErrorNorm_le (P s) (Geometry.Neck.cylinderReferenceMetric s) _ v
        exact hclose 0 0 (Nat.zero_le _) s hs y hy
      close := hclose }
  refine ⟨{
    eps_pos := W.epsilon_pos
    eps_small := hsmall
    Q_pos := W.scalar_pos
    cylinder := Geometry.Neck.cylinderReference
    map := F
    center := yStar
    center_eq := (hmap (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckCentralPoint epsilon W.epsilon_pos yStar)).trans W.marked
    domain := fun y hy => hsource.symm ▸ hKU (hUK hy)
    time_domain := W.time_window
    comparison := cmp }, hsource, htarget, rfl, hmap, hcentral⟩

end DifferentialGeometry.RicciFlow.Perelman
