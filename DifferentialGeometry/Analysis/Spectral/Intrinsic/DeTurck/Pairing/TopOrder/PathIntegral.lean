module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.Polarization
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.PathIntegral

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (
  tensorInnerPointwise)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory intervalIntegral
open scoped BigOperators Manifold Topology ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder



open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace Real E

abbrev JointRS
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : Set Real)
    (A : Real → SmoothCcTensor g r s) : Prop :=
  ContMDiffOn (I.prod 𝓘(Real, Real))
    (I.prod 𝓘(Real, TensorRSModel r s Real E)) ∞
    (fun p : M × Real => TotalSpace.mk' (TensorRSModel r s Real E)
      (E := fun x : M => TensorRSSpace r s I x) p.1
      ((A p.2).toSection p.1))
    ((Set.univ : Set M) ×ˢ S)

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem joint_const
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {S : Set Real}
    (A : SmoothCcTensor g r s) :
    JointRS (I := I) g r s S (fun _ => A) := by
  exact (A.toSection.contMDiff.comp_contMDiffOn contMDiffOn_fst).mono
    (Set.subset_univ _)

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem joint_add
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {S : Set Real}
    (A B : Real → SmoothCcTensor g r s)
    (hA : JointRS (I := I) g r s S A)
    (hB : JointRS (I := I) g r s S B) :
    JointRS (I := I) g r s S (fun t => A t + B t) := by
  have h := joint_rs_add (I := I) (r := r) (s := s) (S := S)
    (fun p : M × Real => (A p.2).toSection p.1)
    (fun p : M × Real => (B p.2).toSection p.1) hA hB
  refine h.congr (fun p _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (TensorRSModel r s Real E)
    (E := fun x : M => TensorRSSpace r s I x) p.1 z) ?_
  rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem joint_sub
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {S : Set Real}
    (A B : Real → SmoothCcTensor g r s)
    (hA : JointRS (I := I) g r s S A)
    (hB : JointRS (I := I) g r s S B) :
    JointRS (I := I) g r s S (fun t => A t - B t) := by
  have h := joint_rs_sub (I := I) (r := r) (s := s) (S := S)
    (fun p : M × Real => (A p.2).toSection p.1)
    (fun p : M × Real => (B p.2).toSection p.1) hA hB
  refine h.congr (fun p _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (TensorRSModel r s Real E)
    (E := fun x : M => TensorRSSpace r s I x) p.1 z) ?_
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem joint_smul
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {S : Set Real}
    (c : Real) (A : Real → SmoothCcTensor g r s)
    (hA : JointRS (I := I) g r s S A) :
    JointRS (I := I) g r s S (fun t => c • A t) := by
  intro p hp
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x := p.1 with hx
  set e := trivializationAt (TensorRSModel r s Real E)
    (fun z : M => TensorRSSpace r s I z) x with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace_iff
    (F := TensorRSModel r s Real E)
    (E := fun z : M => TensorRSSpace r s I z)).mp (hA p hp)
  have hc : ContMDiffWithinAt (I.prod 𝓘(Real, Real)) 𝓘(Real, Real) ∞
      (fun _ : M × Real => c) ((Set.univ : Set M) ×ˢ S) p :=
    contMDiffWithinAt_const
  refine (hc.smul hA'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ q : M × Real in nhdsWithin p ((Set.univ : Set M) ×ˢ S),
        q.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p))
        (e.open_baseSet.mem_nhds (by
          rw [he]
          exact mem_baseSet_trivializationAt _ _ x))
    filter_upwards [hbase] with q hq
    exact (e.linear Real hq).map_smul c ((A q.2).toSection q.1)
  · exact (e.linear Real (by
      rw [he, ← hx]
      exact mem_baseSet_trivializationAt _ _ x)).map_smul
        c ((A p.2).toSection p.1)

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem joint_param_smul
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {S : Set Real}
    (A : Real → SmoothCcTensor g r s)
    (hA : JointRS (I := I) g r s S A) :
    JointRS (I := I) g r s S (fun t => t • A t) := by
  intro p hp
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x := p.1 with hx
  set e := trivializationAt (TensorRSModel r s Real E)
    (fun z : M => TensorRSSpace r s I z) x with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace_iff
    (F := TensorRSModel r s Real E)
    (E := fun z : M => TensorRSSpace r s I z)).mp (hA p hp)
  refine (contMDiffWithinAt_snd.smul hA'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ q : M × Real in nhdsWithin p ((Set.univ : Set M) ×ˢ S),
        q.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p))
        (e.open_baseSet.mem_nhds (by
          rw [he]
          exact mem_baseSet_trivializationAt _ _ x))
    filter_upwards [hbase] with q hq
    exact (e.linear Real hq).map_smul q.2 ((A q.2).toSection q.1)
  · exact (e.linear Real (by
      rw [he, ← hx]
      exact mem_baseSet_trivializationAt _ _ x)).map_smul
        p.2 ((A p.2).toSection p.1)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem joint_app
    (g : SmoothRiemannianMetric I M) {a b c : ℕ} {S : Set Real}
    (A : Real → SmoothCcTensor g b c) (B : Real → SmoothCcTensor g a b)
    (hA : JointRS (I := I) g b c S A)
    (hB : JointRS (I := I) g a b S B) :
    JointRS (I := I) g a c S
      (fun t => OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c (A t) (B t)) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel a Real E) (V₁ := fun x : M => Tensor0SSpace a I x)
    (F₂ := Tensor0SModel c Real E) (V₂ := fun x : M => Tensor0SSpace c I x)
    (φ := fun p : M × Real =>
      (show Tensor0SSpace a I p.1 →L[Real] Tensor0SSpace c I p.1 from
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g a b c (A p.2) (B p.2)).toSection p.1))
    (S := S)
  intro Y
  have hY : ContMDiffOn (I.prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Tensor0SModel a Real E)) ∞
      (fun p : M × Real => TotalSpace.mk' (Tensor0SModel a Real E)
        (E := fun x : M => Tensor0SSpace a I x) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ S) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hBY := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hB hY
  have hABY := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hA hBY
  refine hABY.congr (fun p _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel c Real E)
    (E := fun x : M => Tensor0SSpace c I x) p.1 z) ?_
  rw [OperatorField.operatorFieldComposition_toSection]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ccOperatorFieldComp_permCoeff_eq_domDomCongrSection
    (g : SmoothRiemannianMetric I M) {d : ℕ}
    (rho : Equiv.Perm (Fin d)) (A : SmoothCcTensor g 0 d) :
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 d d
        (permCoeff (I := I) (M := M) g rho) A =
      Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g rho A := by
  refine Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel]
  rw [Tensor.CovGrad.UnitModel.unitModel, OperatorField.operatorFieldComposition_toSection, ContinuousLinearMap.comp_apply]
  change Tensor0SSpace.toModel
      (Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) rho x
        ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace d I x from
          A.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))) = _
  rw [Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM_apply, Tensor0SSpace.toModel_ofModel]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem joint_perm
    (g : SmoothRiemannianMetric I M) {d : ℕ} {S : Set Real}
    (rho : Equiv.Perm (Fin d)) (A : Real → SmoothCcTensor g 0 d)
    (hA : JointRS (I := I) g 0 d S A) :
    JointRS (I := I) g 0 d S
      (fun t => Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g rho (A t)) := by
  have hP := joint_const (I := I) (M := M) (S := S) g
    (permCoeff (I := I) (M := M) g rho)
  have h := joint_app (I := I) (M := M)
    (a := 0) (b := d) (c := d) g
    (fun _ => permCoeff (I := I) (M := M) g rho) A hP hA
  simpa only [ccOperatorFieldComp_permCoeff_eq_domDomCongrSection (I := I) (M := M)] using h

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem fullRaised_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) :
    ContMDiffOn (I.prod 𝓘(Real, Real)) (I.prod 𝓘(Real, E →L[Real] E)) ∞
      (fun p : M × Real => TotalSpace.mk' (E →L[Real] E)
        (E := fun x : M => TangentSpace I x →L[Real] TangentSpace I x) p.1
        (metricComparisonEndomorphismField (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ p.2) p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := delta) (δ' := delta)) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := E) (V₁ := fun x : M => TangentSpace I x)
    (F₂ := E) (V₂ := fun x : M => TangentSpace I x)
    (φ := fun p : M × Real =>
      metricComparisonEndomorphismField (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ p.2) p.1)
    (S := metricPerturbationPathDomain (δ := delta) (δ' := delta))
  intro Y
  have hY : ContMDiffOn (I.prod 𝓘(Real, Real)) (I.prod 𝓘(Real, E)) ∞
      (fun p : M × Real => TotalSpace.mk' E
        (E := fun x : M => TangentSpace I x) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := delta) (δ' := delta)) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hflat : ContMDiffOn (I.prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, E →L[Real] Tensor0SModel 1 Real E)) ∞
      (fun p : M × Real => TotalSpace.mk' (E →L[Real] Tensor0SModel 1 Real E)
        (E := fun x : M => TangentSpace I x →L[Real] Tensor0SSpace 1 I x) p.1
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := delta) (δ' := delta)) :=
    (Tensor.CovGrad.ConnectionDifference.g0FlatField_contMDiff (I := I) g).comp_contMDiffOn contMDiffOn_fst
  have hflatY := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hflat hY
  have hsharp := inverseMetricSharpField_metricPerturbationPath_jointContMDiffOn
    (I := I) (M := M) g T 0 hdelta hdeltaZ
  have hout := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hsharp hflatY
  refine hout.congr (fun p _ => ?_)
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem slotInsert_joint
    (g : SmoothRiemannianMetric I M) (d : ℕ)
    (T : SmoothCcTensor g 0 2) {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) :
    JointRS (I := I) g (d + 1) (d + 1)
      (metricPerturbationPathDomain (δ := delta) (δ' := delta))
      (fun t => Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g d
        (metricComparisonEndomorphismField (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t))) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel (d + 1) Real E)
    (V₁ := fun x : M => Tensor0SSpace (d + 1) I x)
    (F₂ := Tensor0SModel (d + 1) Real E)
    (V₂ := fun x : M => Tensor0SSpace (d + 1) I x)
    (φ := fun p : M × Real =>
      (show Tensor0SSpace (d + 1) I p.1 →L[Real]
          Tensor0SSpace (d + 1) I p.1 from
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g d
          (metricComparisonEndomorphismField (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ p.2))).toSection p.1))
    (S := metricPerturbationPathDomain (δ := delta) (δ' := delta))
  intro Y
  have hY : ContMDiffOn (I.prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Tensor0SModel (d + 1) Real E)) ∞
      (fun p : M × Real => TotalSpace.mk' (Tensor0SModel (d + 1) Real E)
        (E := fun x : M => Tensor0SSpace (d + 1) I x) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := delta) (δ' := delta)) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hout := slotInsertEndo0Field_apply_jointContMDiffOn
    (I := I) (M := M) (d := d)
    (fun p : M × Real => metricComparisonEndomorphismField (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ p.2) p.1)
    (fullRaised_joint (I := I) (M := M) g T hdelta hdeltaZ)
    (fun p : M × Real => Y p.1) hY
  refine hout.congr (fun p _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel (d + 1) Real E)
    (E := fun x : M => Tensor0SSpace (d + 1) I x) p.1 z) ?_
  rw [Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem edgeSlot_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (j : Fin 2) (A : Real → SmoothCcTensor g 0 2)
    (hA : JointRS (I := I) g 0 2
      (metricPerturbationPathDomain (δ := delta) (δ' := delta)) A) :
    JointRS (I := I) g 0 2
      (metricPerturbationPathDomain (δ := delta) (δ' := delta))
      (fun t => secondSlotInsertionCoefficient (I := I) (M := M) g
        (metricComparisonEndomorphismField (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t)) j (A t)) := by
  let rho : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) j
  have hAperm := joint_perm (I := I) (M := M) g rho A hA
  have hOp := slotInsert_joint (I := I) (M := M) g 1 T hdelta hdeltaZ
  have hApp := joint_app (I := I) (M := M)
    (a := 0) (b := 2) (c := 2) g _ _ hOp hAperm
  have hOut := joint_perm (I := I) (M := M) g rho _ hApp
  simpa only [secondSlotInsertionCoefficient, rho, OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply] using hOut

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem edgeRaise_joint
    (g : SmoothRiemannianMetric I M) (T P : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) :
    JointRS (I := I) g 0 2
      (metricPerturbationPathDomain (δ := delta) (δ' := delta))
      (fun t => secondSlotMetricComparisonCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) P) := by
  have hP := joint_const (I := I) (M := M)
    (S := metricPerturbationPathDomain (δ := delta) (δ' := delta)) g P
  have h0 := edgeSlot_joint (I := I) (M := M)
    g T hdelta hdeltaZ 0 (fun _ => P) hP
  have h1 := edgeSlot_joint (I := I) (M := M)
    g T hdelta hdeltaZ 1 _ h0
  simpa only [secondSlotMetricComparisonCoefficient] using h1

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem edgeProd_joint
    (g : SmoothRiemannianMetric I M) {S : Set Real}
    (A : Real → SmoothCcTensor g 0 2) (V : SmoothCcTensor g 0 2)
    (hA : JointRS (I := I) g 0 2 S A) :
    JointRS (I := I) g 0 4 S
      (fun t => Analysis.Spectral.pairProd4 (I := I) (M := M) g (A t) V) := by
  have hC := joint_const (I := I) (M := M) (S := S) g
    (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 2 V)
  have h := joint_app (I := I) (M := M)
    (a := 0) (b := 2) (c := 4) g _ A hC hA
  simpa only [Analysis.Spectral.pairProd4, OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply] using h

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem edgePartner_joint
    (g : SmoothRiemannianMetric I M) (T P V : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (sigma : Equiv.Perm (Fin 4)) :
    JointRS (I := I) g 0 4
      (metricPerturbationPathDomain (δ := delta) (δ' := delta))
      (fun t => topOrderBilinearPairingAdjointCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) P V sigma) := by
  have hRaise := edgeRaise_joint (I := I) (M := M)
    g T P hdelta hdeltaZ
  have hProd := edgeProd_joint (I := I) (M := M) g _ V hRaise
  have hPerm := joint_perm (I := I) (M := M) g sigma.symm _ hProd
  simpa only [topOrderBilinearPairingAdjointCoefficient] using hPerm

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem ricciDeTurckTopOrderPairingCoefficient_joint_contDiff
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real) :
    JointRS (I := I) g 2 2
      (metricPerturbationPathDomain (δ := delta) (δ' := delta))
      (ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
        qA qB q epsilon) := by
  let G := CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 U
  have hmono : ∀ sigma : Equiv.Perm (Fin 4),
      JointRS (I := I) g 2 2
        (metricPerturbationPathDomain (δ := delta) (δ' := delta))
        (fun t => topOrderPairingCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G sigma) :=
    fun sigma => RHS.Decomposition.edgePairMono_joint (I := I) (M := M)
      g T hdelta hdeltaZ G sigma
  have hkernel : ∀ qs : Fin 4 → Equiv.Perm (Fin 4),
      JointRS (I := I) g 2 2
        (metricPerturbationPathDomain (δ := delta) (δ' := delta))
        (fun t => riemannTopOrderPairingCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G qs) := by
    intro qs
    have hsum := joint_sub (I := I) (M := M) g _ _
      (joint_sub (I := I) (M := M) g _ _
        (joint_add (I := I) (M := M) g _ _ (hmono (qs 0)) (hmono (qs 1)))
        (hmono (qs 2)))
      (hmono (qs 3))
    simpa only [riemannTopOrderPairingCoefficient] using
      joint_smul (I := I) (M := M) g (1 / 2 : Real) _ hsum
  have hR0 := joint_add (I := I) (M := M) g _ _ (hkernel qA) (hkernel qB)
  have hR1 := joint_smul (I := I) (M := M) g (1 / 2 : Real) _ hR0
  have hR2 := joint_param_smul (I := I) (M := M) g _ hR1
  have hR := joint_smul (I := I) (M := M) g (2 : Real) _ hR2
  have hterm : ∀ i : Fin 3,
      JointRS (I := I) g 2 2
        (metricPerturbationPathDomain (δ := delta) (δ' := delta))
        (fun t => epsilon i • ((1 / 2 : Real) •
          (topOrderPairingCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G (q i) +
            topOrderPairingCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G
              ((q i).trans (Equiv.swap (0 : Fin 4) 1))))) := by
    intro i
    exact joint_smul (I := I) (M := M) g (epsilon i) _
      (joint_smul (I := I) (M := M) g (1 / 2 : Real) _
        (joint_add (I := I) (M := M) g _ _
          (hmono (q i))
          (hmono ((q i).trans (Equiv.swap (0 : Fin 4) 1)))))
  have hL0 := joint_add (I := I) (M := M) g _ _
    (joint_add (I := I) (M := M) g _ _ (hterm 0) (hterm 1)) (hterm 2)
  have hL := joint_param_smul (I := I) (M := M) g _ hL0
  have hall := joint_add (I := I) (M := M) g _ _ hR hL
  change JointRS (I := I) g 2 2
    (metricPerturbationPathDomain (δ := delta) (δ' := delta))
    (fun t =>
      (2 : Real) • (t • ((1 / 2 : Real) •
        (riemannTopOrderPairingCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G qA +
          riemannTopOrderPairingCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G qB))) +
      t • ∑ i : Fin 3, epsilon i • ((1 / 2 : Real) •
        (topOrderPairingCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G (q i) +
          topOrderPairingCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G
            ((q i).trans (Equiv.swap (0 : Fin 4) 1)))))
  simpa only [Fin.sum_univ_three] using hall

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem edgeTopPartner_combination_joint
    (g : SmoothRiemannianMetric I M) (S : Set Real)
    (C : Equiv.Perm (Fin 4) → Real → SmoothCcTensor g 0 4)
    (hC : ∀ sigma, JointRS (I := I) g 0 4 S (C sigma))
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real) :
    JointRS (I := I) g 0 4 S
      (fun t => (2 : Real) • (t • ((1 / 2 : Real) •
        ((1 / 2 : Real) •
            (C (qA 0) t + C (qA 1) t - C (qA 2) t - C (qA 3) t) +
          (1 / 2 : Real) •
            (C (qB 0) t + C (qB 1) t - C (qB 2) t - C (qB 3) t)))) +
        t • ∑ i : Fin 3, epsilon i • ((1 / 2 : Real) •
          (C (q i) t + C ((q i).trans (Equiv.swap (0 : Fin 4) 1)) t))) := by
  let K : (Fin 4 → Equiv.Perm (Fin 4)) → Real → SmoothCcTensor g 0 4 := fun qs t =>
    (1 / 2 : Real) • (C (qs 0) t + C (qs 1) t - C (qs 2) t - C (qs 3) t)
  let L : Fin 3 → Real → SmoothCcTensor g 0 4 := fun i t =>
    epsilon i • ((1 / 2 : Real) •
      (C (q i) t + C ((q i).trans (Equiv.swap (0 : Fin 4) 1)) t))
  have hmono := hC
  have hkernel : ∀ qs : Fin 4 → Equiv.Perm (Fin 4),
      JointRS (I := I) g 0 4 S (K qs) := by
    intro qs
    have hsum := joint_sub (I := I) (M := M) g _ _
      (joint_sub (I := I) (M := M) g _ _
        (joint_add (I := I) (M := M) g _ _ (hmono (qs 0)) (hmono (qs 1)))
        (hmono (qs 2)))
      (hmono (qs 3))
    exact joint_smul (I := I) (M := M) g (1 / 2 : Real) _ hsum
  have hR0 := joint_add (I := I) (M := M) g _ _ (hkernel qA) (hkernel qB)
  have hR1 := joint_smul (I := I) (M := M) g (1 / 2 : Real) _ hR0
  have hR2 := joint_param_smul (I := I) (M := M) g _ hR1
  have hR := joint_smul (I := I) (M := M) g (2 : Real) _ hR2
  have hterm : ∀ i : Fin 3, JointRS (I := I) g 0 4 S (L i) := by
    intro i
    exact joint_smul (I := I) (M := M) g (epsilon i) _
      (joint_smul (I := I) (M := M) g (1 / 2 : Real) _
        (joint_add (I := I) (M := M) g _ _
          (hmono (q i))
          (hmono ((q i).trans (Equiv.swap (0 : Fin 4) 1)))))
  have hL0 := joint_add (I := I) (M := M) g _ _
    (joint_add (I := I) (M := M) g _ _ (hterm 0) (hterm 1)) (hterm 2)
  have hL := joint_param_smul (I := I) (M := M) g _ hL0
  have hall := joint_add (I := I) (M := M) g _ _ hR hL
  refine hall.congr (fun p _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (TensorRSModel 0 4 Real E)
    (E := fun x : M => TensorRSSpace 0 4 I x) p.1 z) ?_
  simp only [K, L, Fin.sum_univ_three]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem edgeTopPartner_joint
    (g : SmoothRiemannianMetric I M) (T P V : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real) :
    JointRS (I := I) g 0 4
      (metricPerturbationPathDomain (δ := delta) (δ' := delta))
      (ricciDeTurckTopOrderBilinearPairingAdjoint (I := I) (M := M) g T P V hdelta hdeltaZ
        qA qB q epsilon) := by
  let C : Equiv.Perm (Fin 4) → Real → SmoothCcTensor g 0 4 := fun sigma t =>
    topOrderBilinearPairingAdjointCoefficient (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) P V sigma
  have hC : ∀ sigma, JointRS (I := I) g 0 4
      (metricPerturbationPathDomain (δ := delta) (δ' := delta)) (C sigma) :=
    fun sigma => edgePartner_joint (I := I) (M := M)
      g T P V hdelta hdeltaZ sigma
  have h := edgeTopPartner_combination_joint (I := I) (M := M) g
    (metricPerturbationPathDomain (δ := delta) (δ' := delta)) C hC qA qB q epsilon
  refine h.congr (fun p _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (TensorRSModel 0 4 Real E)
    (E := fun x : M => TensorRSSpace 0 4 I x) p.1 z) ?_
  simp only [ricciDeTurckTopOrderBilinearPairingAdjoint, C]

def ricciDeTurckTopOrderPathIntegralCoefficient
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real) :
    SmoothCcTensor g 2 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 2 2
    (ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
      qA qB q epsilon)
    (metricPerturbationPathDomain (δ := delta) (δ' := delta)) metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt)
    (ricciDeTurckTopOrderPairingCoefficient_joint_contDiff (I := I) (M := M)
      g T U hdelta hdeltaZ qA qB q epsilon)

def ricciDeTurckTopOrderPathIntegralAdjoint
    (g : SmoothRiemannianMetric I M) (T P V : SmoothCcTensor g 0 2)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real) :
    SmoothCcTensor g 0 4 :=
  pathIntegralCoeffField (I := I) (M := M) g 0 4
    (ricciDeTurckTopOrderBilinearPairingAdjoint (I := I) (M := M) g T P V hdelta hdeltaZ
      qA qB q epsilon)
    (metricPerturbationPathDomain (δ := delta) (δ' := delta)) metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt)
    (edgeTopPartner_joint (I := I) (M := M)
      g T P V hdelta hdeltaZ qA qB q epsilon)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem path_app_zero
    (g : SmoothRiemannianMetric I M) {b c : ℕ}
    (A : Real → SmoothCcTensor g b c) (W : SmoothCcTensor g 0 b)
    (S : Set Real) (hS : IsOpen S) (hSI : Set.uIcc (0 : Real) 1 ⊆ S)
    (hA : JointRS (I := I) g b c S A)
    (hApp : JointRS (I := I) g 0 c S
      (fun t => OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 b c (A t) W)) :
    pathIntegralCoeffField (I := I) (M := M) g 0 c
        (fun t => OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 b c (A t) W)
        S hS hSI hApp =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c
        (pathIntegralCoeffField (I := I) (M := M) g b c
          A S hS hSI hA) W := by
  classical
  apply Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  have hcontA : ∀ y : M, ContinuousOn
      (fun t : Real => TensorRSSpace.toModel ((A t).toSection y)) S :=
    fun y => jointContMDiff_toModel_continuous_slice
      (I := I) g b c A S hA y
  rw [pathIntegralCoeffField_operatorFieldApplication_eq
    (I := I) (M := M) g b c A W S hS hSI hA hcontA x v]
  let Psi : Real → SmoothCcTensor g 0 c :=
    fun t => OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 b c (A t) W
  let u : Tensor0SModel 0 Real E :=
    Tensor0SSpace.toModel (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)
  have hcontPsi : ContinuousOn
      (fun t : Real => TensorRSSpace.toModel ((Psi t).toSection x)) S :=
    jointContMDiff_toModel_continuous_slice
      (I := I) g 0 c Psi S hApp x
  have hPsiInt : IntervalIntegrable
      (fun t : Real => TensorRSSpace.toModel ((Psi t).toSection x))
      volume 0 1 :=
    (hcontPsi.mono hSI).intervalIntegrable
  have hcontApp : ContinuousOn
      (fun t : Real => (TensorRSSpace.toModel ((Psi t).toSection x)) u) S :=
    (ContinuousLinearMap.apply Real (Tensor0SModel c Real E) u).continuous.comp_continuousOn
      hcontPsi
  have hPsiAppInt : IntervalIntegrable
      (fun t : Real => (TensorRSSpace.toModel ((Psi t).toSection x)) u)
      volume 0 1 :=
    (hcontApp.mono hSI).intervalIntegrable
  let L : Tensor0SModel c Real E →L[Real] Real :=
    ContinuousMultilinearMap.apply Real (fun _ : Fin c => E) Real v
  rw [Tensor.CovGrad.UnitModel.unitModel, toModel_tensorRS_apply (I := I) 0 c x]
  change L (TensorRSSpace.toModel
    ((pathIntegralCoeffField (I := I) (M := M) g 0 c Psi
      S hS hSI hApp).toSection x) u) = _
  rw [pathIntegralCoeffField_toModel]
  rw [ContinuousLinearMap.intervalIntegral_apply hPsiInt u]
  change L (∫ t in (0 : Real)..1,
    (TensorRSSpace.toModel ((Psi t).toSection x)) u) = _
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm L hPsiAppInt]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g c (Psi t) x v =
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g c
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c (A t) W) x v
  simp only [Psi, OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem ricciDeTurckTopOrderPathIntegralCoefficient_apply
    (g : SmoothRiemannianMetric I M) (T U P : SmoothCcTensor g 0 2)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (ricciDeTurckTopOrderPathIntegralCoefficient (I := I) (M := M) g T U hdelta_lt
          hdelta hdeltaZ qA qB q epsilon) P =
      pathIntegralCoeffField (I := I) (M := M) g 0 2
        (fun t => OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 2 2
          (ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
            qA qB q epsilon t) P)
        (metricPerturbationPathDomain (δ := delta) (δ' := delta)) metricPerturbationPathDomain_isOpen
        (by
          rw [Set.uIcc_of_le zero_le_one]
          exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt)
        (by
          have hA := ricciDeTurckTopOrderPairingCoefficient_joint_contDiff (I := I) (M := M)
            g T U hdelta hdeltaZ qA qB q epsilon
          have hP := joint_const (I := I) (M := M)
            (S := metricPerturbationPathDomain (δ := delta) (δ' := delta)) g P
          simpa only using joint_app (I := I) (M := M)
            (a := 0) (b := 2) (c := 2) g
            (ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
              qA qB q epsilon) (fun _ => P) hA hP) := by
  classical
  let S : Set Real := metricPerturbationPathDomain (δ := delta) (δ' := delta)
  have hS : IsOpen S := metricPerturbationPathDomain_isOpen
  have hSI : Set.uIcc (0 : Real) 1 ⊆ S := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt
  let A : Real → SmoothCcTensor g 2 2 :=
    ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
      qA qB q epsilon
  let AP : Real → SmoothCcTensor g 0 2 := fun t =>
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 2 2 (A t) P
  have hA : JointRS (I := I) g 2 2 S A := by
    simpa only [S, A] using ricciDeTurckTopOrderPairingCoefficient_joint_contDiff (I := I) (M := M)
      g T U hdelta hdeltaZ qA qB q epsilon
  have hP := joint_const (I := I) (M := M) (S := S) g P
  have hAP : JointRS (I := I) g 0 2 S AP := by
    simpa only [AP] using joint_app (I := I) (M := M)
      (a := 0) (b := 2) (c := 2) g A (fun _ => P) hA hP
  have happ := path_app_zero (I := I) (M := M)
    g A P S hS hSI hA hAP
  simpa only [S, A, AP, ricciDeTurckTopOrderPathIntegralCoefficient] using happ.symm

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem path_inner_point
    (g : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g 0 2) (G : SmoothCcTensor g 0 4)
    (A : Real → SmoothCcTensor g 0 2)
    (Z : Real → SmoothCcTensor g 0 4)
    (S : Set Real) (hS : IsOpen S) (hSI : Set.uIcc (0 : Real) 1 ⊆ S)
    (hA : JointRS (I := I) g 0 2 S A)
    (hZ : JointRS (I := I) g 0 4 S Z)
    (hpoint : ∀ t : Real, ∀ x : M,
      tensorInnerPointwise (I := I) (M := M) g 0 2 x
          (V.toFun x) ((A t).toFun x) =
        tensorInnerPointwise (I := I) (M := M) g 0 4 x
          ((Z t).toFun x) (G.toFun x)) :
    Inner.inner Real V
        (pathIntegralCoeffField (I := I) (M := M) g 0 2
          A S hS hSI hA) =
      Inner.inner Real
        (pathIntegralCoeffField (I := I) (M := M) g 0 4
          Z S hS hSI hZ) G := by
  rw [SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  unfold Integration.L2.Pairing.tensorL2Inner
  refine MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x => ?_)
  have hcontA := jointContMDiff_toModel_continuous_slice
    (I := I) g 0 2 A S hA x
  have hcontZ := jointContMDiff_toModel_continuous_slice
    (I := I) g 0 4 Z S hZ x
  have hAInt : IntervalIntegrable
      (fun t : Real => TensorRSSpace.toModel ((A t).toSection x))
      volume 0 1 := (hcontA.mono hSI).intervalIntegrable
  have hZInt : IntervalIntegrable
      (fun t : Real => TensorRSSpace.toModel ((Z t).toSection x))
      volume 0 1 := (hcontZ.mono hSI).intervalIntegrable
  let LV : TensorRSModel 0 2 Real E →L[Real] Real :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorInnerModelContinuousLinearMap
      (I := I) (M := M) g 0 2 x (V.toFun x)
  let LG : TensorRSModel 0 4 Real E →L[Real] Real :=
    (ContinuousLinearMap.apply Real Real (G.toFun x)).comp
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorInnerModelContinuousLinearMap
        (I := I) (M := M) g 0 4 x)
  change LV (TensorRSSpace.toModel
      ((pathIntegralCoeffField (I := I) (M := M) g 0 2
        A S hS hSI hA).toSection x)) =
    LG (TensorRSSpace.toModel
      ((pathIntegralCoeffField (I := I) (M := M) g 0 4
        Z S hS hSI hZ).toSection x))
  rw [pathIntegralCoeffField_toModel, pathIntegralCoeffField_toModel]
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm LV hAInt]
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm LG hZInt]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  change tensorInnerPointwise (I := I) (M := M) g 0 2 x
      (V.toFun x) ((A t).toFun x) =
    tensorInnerPointwise (I := I) (M := M) g 0 4 x
      ((Z t).toFun x) (G.toFun x)
  exact hpoint t x

omit [BoundarylessManifold I M] in
theorem ricciDeTurckTopOrderPathIntegral_inner
    (g : SmoothRiemannianMetric I M) (T P U V : SmoothCcTensor g 0 2)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real) :
    Inner.inner Real V
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
          (ricciDeTurckTopOrderPathIntegralCoefficient (I := I) (M := M) g T U hdelta_lt
            hdelta hdeltaZ qA qB q epsilon) P) =
      Inner.inner Real
        (ricciDeTurckTopOrderPathIntegralAdjoint (I := I) (M := M) g T P V hdelta_lt
          hdelta hdeltaZ qA qB q epsilon)
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 U) := by
  let S : Set Real := metricPerturbationPathDomain (δ := delta) (δ' := delta)
  have hS : IsOpen S := metricPerturbationPathDomain_isOpen
  have hSI : Set.uIcc (0 : Real) 1 ⊆ S := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt
  let A : Real → SmoothCcTensor g 2 2 :=
    ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
      qA qB q epsilon
  let Z : Real → SmoothCcTensor g 0 4 :=
    ricciDeTurckTopOrderBilinearPairingAdjoint (I := I) (M := M) g T P V hdelta hdeltaZ
      qA qB q epsilon
  let AP : Real → SmoothCcTensor g 0 2 := fun t =>
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 2 2 (A t) P
  have hA : JointRS (I := I) g 2 2 S A := by
    simpa only [S, A] using ricciDeTurckTopOrderPairingCoefficient_joint_contDiff (I := I) (M := M)
      g T U hdelta hdeltaZ qA qB q epsilon
  have hZ : JointRS (I := I) g 0 4 S Z := by
    simpa only [S, Z] using edgeTopPartner_joint (I := I) (M := M)
      g T P V hdelta hdeltaZ qA qB q epsilon
  have hP := joint_const (I := I) (M := M) (S := S) g P
  have hAP : JointRS (I := I) g 0 2 S AP := by
    simpa only [AP] using joint_app (I := I) (M := M)
      (a := 0) (b := 2) (c := 2) g A (fun _ => P) hA hP
  have hpath := path_inner_point (I := I) (M := M) g V
    (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 U) AP Z S hS hSI hAP hZ
    (fun t x => by
      simpa only [AP, A, Z, OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply] using
        ricciDeTurckTopOrderBilinearPairing_pointwise (I := I) (M := M) g T P U V
          hdelta hdeltaZ qA qB q epsilon t x)
  have happ := path_app_zero (I := I) (M := M)
    g A P S hS hSI hA hAP
  rw [ricciDeTurckTopOrderPathIntegralCoefficient, ricciDeTurckTopOrderPathIntegralAdjoint]
  rw [← happ]
  exact hpath



end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder
