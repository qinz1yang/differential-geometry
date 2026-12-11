module

public import DifferentialGeometry.Geometry.TensorField.Algebra.Contraction
public import DifferentialGeometry.Geometry.Bundle.Section

@[expose] public section

noncomputable section

open Set Function Bundle
open scoped Topology Manifold BigOperators ContDiff Matrix

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE_keystone : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem interiorProductField_jointContMDiffOn_vecJoint (s : ℕ) {S : Set ℝ}
    (X : ∀ p : M × ℝ, TangentSpace I p.1)
    (hX : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 (X p))
      ((Set.univ : Set M) ×ˢ S))
    (α : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (s + 1) I p.1)
    (hα : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel (s + 1) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (s + 1) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (s + 1) I z) p.1 (α p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel s ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace s I z) p.1
        (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) s p.1 (X p) (α p)))
      ((Set.univ : Set M) ×ˢ S) := by
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (s + 1)
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  have hα' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel (s + 1) ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (s + 1) I z)).mp (hα p₀ hp₀)
  have hX' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := E) (E := TangentSpace I)).mp (hX p₀ hp₀)
  have h_combine :
      ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel s ℝ E) ∞
        (fun p : M × ℝ => DifferentialGeometry.Geometry.TensorField.Algebra.modelInteriorBilinear ℝ E s
          ((trivializationAt E (TangentSpace I) x₀ ⟨p.1, X p⟩).2)
          ((trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (s + 1) ℝ E)
            (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (s + 1) I z) x₀ ⟨p.1, α p⟩).2))
        ((Set.univ : Set M) ×ˢ S) p₀ :=
    ((contMDiffWithinAt_const (c := DifferentialGeometry.Geometry.TensorField.Algebra.modelInteriorBilinear ℝ E s)).clm_apply
      hX'.2).clm_apply hα'.2
  refine h_combine.congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S),
        p.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    apply ContinuousMultilinearMap.ext
    intro v
    set symmL := (trivializationAt E (TangentSpace I) x₀).symmL ℝ p.1 with hsymmL
    set gtilde : E := (trivializationAt E (TangentSpace I) x₀ ⟨p.1, X p⟩).2 with hgtilde
    change (α p) (@Fin.cons s (fun _ => E) ((X p : TangentSpace I p.1) : E) (fun i => symmL (v i)))
      =
      (α p) (fun i => symmL (@Fin.cons s (fun _ => E) gtilde v i))
    congr 1
    funext i
    refine Fin.cases ?_ ?_ i
    · change ((X p : TangentSpace I p.1) : E) = symmL gtilde
      have h := (trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt
        (R := ℝ) hx (X p)
      have hcl : (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ p.1 (X p) =
          gtilde := by
        change (trivializationAt E (TangentSpace I) x₀).linearMapAt ℝ p.1 (X p) = _
        rw [(trivializationAt E (TangentSpace I) x₀).coe_linearMapAt_of_mem (R := ℝ) hx]
      rw [hcl] at h
      exact h.symm
    · intro j
      rfl
  · have hx : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      mem_baseSet_trivializationAt _ _ x₀
    apply ContinuousMultilinearMap.ext
    intro v
    set symmL := (trivializationAt E (TangentSpace I) x₀).symmL ℝ p₀.1 with hsymmL
    set gtilde : E := (trivializationAt E (TangentSpace I) x₀ ⟨p₀.1, X p₀⟩).2 with hgtilde
    change (α p₀) (@Fin.cons s (fun _ => E) ((X p₀ : TangentSpace I p₀.1) : E)
        (fun i => symmL (v i))) =
      (α p₀) (fun i => symmL (@Fin.cons s (fun _ => E) gtilde v i))
    congr 1
    funext i
    refine Fin.cases ?_ ?_ i
    · change ((X p₀ : TangentSpace I p₀.1) : E) = symmL gtilde
      have hx0 : p₀.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by rw [← hx₀]; exact hx
      have h := (trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt
        (R := ℝ) hx0 (X p₀)
      have hcl : (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ p₀.1 (X p₀) =
          gtilde := by
        change (trivializationAt E (TangentSpace I) x₀).linearMapAt ℝ p₀.1 (X p₀) = _
        rw [(trivializationAt E (TangentSpace I) x₀).coe_linearMapAt_of_mem (R := ℝ) hx0]
      rw [hcl] at h
      exact h.symm
    · intro j
      rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem contractTraceField_joint_pointwise (r s : ℕ) (x₀ : M) (z : M)
    (Tz : DifferentialGeometry.Geometry.TensorField.TensorRSSpace (1 + r) (s + 1) I z)
    (hx : z ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    (trivializationAt (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I y) x₀
        ⟨z, DifferentialGeometry.Geometry.TensorField.Algebra.contractTrace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r s z Tz⟩).2
          =
      DifferentialGeometry.Geometry.TensorField.Algebra.modelContractTrace (𝕜 := ℝ) (E := E) r s
        ((trivializationAt (DifferentialGeometry.Geometry.TensorField.TensorRSModel (1 + r) (s + 1) ℝ E)
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace (1 + r) (s + 1) I y) x₀ ⟨z, Tz⟩).2)  := by
  exact DifferentialGeometry.Geometry.TensorField.Algebra.contract_trace_trivialization_eq (𝕜 := ℝ) (E := E) (H := H)
    (I := I) (M := M) (r := r) (s := s) (x₀ := x₀) (x := z) hx Tz

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem contractTraceField_jointContMDiffOn (r s : ℕ) {S : Set ℝ}
    (T : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSSpace (1 + r) (s + 1) I p.1)
    (hT : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel (1 + r) (s + 1) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel (1 + r) (s + 1) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace (1 + r) (s + 1) I z) p.1 (T p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) p.1
        (DifferentialGeometry.Geometry.TensorField.Algebra.contractTrace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r s p.1 (T p)))
      ((Set.univ : Set M) ×ˢ S) := by
  let := DifferentialGeometry.Geometry.TensorField.tensorRSBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (1 + r) (s + 1)
  let := DifferentialGeometry.Geometry.TensorField.tensorRSBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r s
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (s + 1)
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (1 + r)
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  have hT' := (Bundle.contMDiffWithinAt_totalSpace_iff
    (F := DifferentialGeometry.Geometry.TensorField.TensorRSModel (1 + r) (s + 1) ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace (1 + r) (s + 1) I z)).mp (hT p₀ hp₀)
  have hTrace : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E) ∞
      (fun p : M × ℝ => DifferentialGeometry.Geometry.TensorField.Algebra.modelContractTrace (𝕜 := ℝ) (E := E) r s
        ((trivializationAt (DifferentialGeometry.Geometry.TensorField.TensorRSModel (1 + r) (s + 1) ℝ E)
          (fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace (1 + r) (s + 1) I z) x₀ ⟨p.1, T p⟩).2))
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    (DifferentialGeometry.Geometry.TensorField.Algebra.modelContractTrace (𝕜 := ℝ) (E := E) r
      s).contMDiff.contMDiffAt.comp_contMDiffWithinAt
      p₀ hT'.2
  refine hTrace.congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S),
        p.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact contractTraceField_joint_pointwise (I := I) r s x₀ p.1 (T p) hx
  · have hx : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      mem_baseSet_trivializationAt _ _ x₀
    have hx0 : p₀.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by rw [← hx₀]; exact hx
    exact contractTraceField_joint_pointwise (I := I) r s x₀ p₀.1 (T p₀) hx0

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem domDomCongrField_joint_pointwise {d : ℕ} (ρ : Equiv.Perm (Fin d)) (x₀ : M) (z : M)
    (Zz : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z)
    (hx : z ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    (trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I y) x₀
        ⟨z, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := z)
          (ContinuousMultilinearMap.domDomCongr ρ
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Zz))⟩).2 =
      ContinuousMultilinearMap.domDomCongr ρ
        ((trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
          (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I y) x₀ ⟨z, Zz⟩).2) := by
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) d
  set L : E →L[ℝ] E := (trivializationAt E (TangentSpace I) x₀).symmL ℝ z with hLdef
  have h_cLMAt : ∀ (U : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) (v : Fin d → E),
      (trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I y) x₀).continuousLinearMapAt ℝ z U v =
      U (fun i => L (v i)) := by
    intro U v
    rw [Trivialization.continuousLinearMapAt_apply,
      show ⇑((trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I y) x₀).linearMapAt ℝ z) =
        fun y => (trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
          (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I y) x₀ ⟨z, y⟩).2 from
      (trivializationAt _ _ x₀).coe_linearMapAt_of_mem (R := ℝ) hx]
    rfl
  have h_coord : ∀ (U : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) (v : Fin d → E),
      (trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I y) x₀ ⟨z, U⟩).2 v =
      U (fun i => L (v i)) := by
    intro U v
    rw [← h_cLMAt U v, Trivialization.continuousLinearMapAt_apply,
      show ⇑((trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I y) x₀).linearMapAt ℝ z) =
        fun y => (trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
          (fun y : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I y) x₀ ⟨z, y⟩).2 from
      (trivializationAt _ _ x₀).coe_linearMapAt_of_mem (R := ℝ) hx]
  refine ContinuousMultilinearMap.ext fun v => ?_
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [h_coord, h_coord]
  have hof : ∀ (m : Fin d → E),
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := z)
        (ContinuousMultilinearMap.domDomCongr ρ (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Zz))) m =
      (ContinuousMultilinearMap.domDomCongr ρ (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Zz)) m := by
    intro m
    have h := DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel (𝕜 := ℝ) (I := I) (x := z)
      (ContinuousMultilinearMap.domDomCongr ρ (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Zz))
    calc (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := z)
            (ContinuousMultilinearMap.domDomCongr ρ (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Zz))) m
        = DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := z)
              (ContinuousMultilinearMap.domDomCongr ρ (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Zz))) m
                := rfl
      _ = (ContinuousMultilinearMap.domDomCongr ρ (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Zz)) m := by
            rw [h]
  rw [hof, ContinuousMultilinearMap.domDomCongr_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem domDomCongrField_jointContMDiffOn {d : ℕ} (ρ : Equiv.Perm (Fin d)) {S : Set ℝ}
    (Z : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I p.1)
    (hZ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (Z p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := p.1)
          (ContinuousMultilinearMap.domDomCongr ρ
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Z p)))))
      ((Set.univ : Set M) ×ˢ S) := by
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) d
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  have hZ' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z)).mp (hZ p₀ hp₀)
  have hcongr : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E) ∞
      (fun p : M × ℝ => ContinuousMultilinearMap.domDomCongr ρ
        ((trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
          (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x₀ ⟨p.1, Z p⟩).2))
      ((Set.univ : Set M) ×ˢ S) p₀ := by
    have hop : ContMDiff 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E) ∞
        (fun U : DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E => ContinuousMultilinearMap.domDomCongr ρ U) :=
      (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
        ρ).toContinuousLinearEquiv.toContinuousLinearMap.contMDiff
    exact hop.contMDiffAt.comp_contMDiffWithinAt p₀ hZ'.2
  refine hcongr.congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S),
        p.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact (domDomCongrField_joint_pointwise (I := I) ρ x₀ p.1 (Z p) hx).symm
  · have hx : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
      mem_baseSet_trivializationAt _ _ x₀
    have hx0 : p₀.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by rw [← hx₀]; exact hx
    exact (domDomCongrField_joint_pointwise (I := I) ρ x₀ p₀.1 (Z p₀) hx0).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem jointTotalSpace_add {d : ℕ} {S : Set ℝ}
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
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) d
  exact ContMDiffOn.add_bundle hA hB

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem jointTotalSpace_sub {d : ℕ} {S : Set ℝ}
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
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) d
  simpa only [neg_smul, one_smul, sub_eq_add_neg] using
    ContMDiffOn.add_bundle hA ((ContMDiffOn.smul_bundle (contMDiffOn_const (c := (-1 : ℝ))) hB))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem jointTotalSpace_smul {d : ℕ} {S : Set ℝ} (a : ℝ)
    (A : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (A p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (a • A p))
      ((Set.univ : Set M) ×ˢ S) := by
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) d
  simpa only using ContMDiffOn.smul_bundle (contMDiffOn_const (c := a)) hA

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem jointTotalSpaceRS_add {r s : ℕ} {S : Set ℝ}
    (A B : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) p.1 (A p))
          ((Set.univ : Set M) ×ˢ S))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) p.1 (B p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) p.1 (A p + B p))
      ((Set.univ : Set M) ×ˢ S) := by
  let := DifferentialGeometry.Geometry.TensorField.tensorRSBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r s
  exact ContMDiffOn.add_bundle hA hB

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem jointTotalSpaceRS_const_smul {r s : ℕ} {S : Set ℝ} (a : ℝ)
    (A : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) p.1 (A p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) p.1 (a • A p))
      ((Set.univ : Set M) ×ˢ S) := by
  let := DifferentialGeometry.Geometry.TensorField.tensorRSBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r s
  simpa only using ContMDiffOn.smul_bundle (contMDiffOn_const (c := a)) hA

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem jointTotalSpaceRS_sub {r s : ℕ} {S : Set ℝ}
    (A B : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) p.1 (A p))
          ((Set.univ : Set M) ×ˢ S))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) p.1 (B p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r s ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I z) p.1 (A p - B p))
      ((Set.univ : Set M) ×ˢ S) := by
  let := DifferentialGeometry.Geometry.TensorField.tensorRSBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r s
  simpa only [neg_smul, one_smul, sub_eq_add_neg] using
    ContMDiffOn.add_bundle hA ((ContMDiffOn.smul_bundle (contMDiffOn_const (c := (-1 : ℝ))) hB))

end DifferentialGeometry
