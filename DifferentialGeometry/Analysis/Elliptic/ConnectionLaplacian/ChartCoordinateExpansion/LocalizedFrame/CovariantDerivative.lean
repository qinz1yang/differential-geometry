module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Coordinates.ChartFrameCoordinates
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
public import DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter NormedSpace
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private noncomputable def chartModelBasisProj (k : Fin (Module.finrank ℝ E)) :
    E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (((LinearMap.proj k).comp ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).equivFun.toLinearMap)) :
      E →ₗ[ℝ] ℝ)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma chartModelBasisProj_apply (k : Fin (Module.finrank ℝ E))
    (v : E) :
    chartModelBasisProj (E := E) k v =
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) k := by
  classical
  unfold chartModelBasisProj
  change ((LinearMap.proj k).comp ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).equivFun.toLinearMap)) v = _
  rw [LinearMap.comp_apply]
  simp [Module.Basis.equivFun]

omit [I.Boundaryless] [BoundarylessManifold I M] in
private lemma chartFrameNormGlobalSmoothCoordMatrix_eq_clmAt_proj
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E))
    {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b =
      chartModelBasisProj (E := E) k
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)) := by
  classical
  unfold DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix
  rw [dite_eq_left hb]
  unfold DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily
  rw [Module.Basis.map_repr]
  simp only [LinearEquiv.trans_apply]
  rw [chartModelBasisProj_apply]
  congr 2
  have h := Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
    (e := trivializationAt E (TangentSpace I) α) (b := b) hb
  exact congrArg (fun (f : TangentSpace I b → E) => f
      ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)) h

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
lemma chartFrameNormGlobalSmoothCoordMatrix_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun b : M =>
        DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  have hB_smooth :
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E (E := TangentSpace I) b
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)) :=
    (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).contMDiff
  have h_triv :
      ContMDiffOn I 𝓘(ℝ, E) ∞
        (fun b : M =>
          ((trivializationAt E (TangentSpace I) α)
            ⟨b, (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b⟩).2)
        (trivializationAt E (TangentSpace I) α).baseSet := by
    have hiff := (trivializationAt E (TangentSpace I) α).contMDiffOn_section_baseSet_iff
      (IB := I) (n := ∞)
      (s := fun b : M =>
        (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)
    exact hiff.mp hB_smooth.contMDiffOn
  have h_eq_baseSet :
      Set.EqOn (fun b : M =>
          ((trivializationAt E (TangentSpace I) α)
            ⟨b, (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b⟩).2)
        (fun b : M => (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))
        (trivializationAt E (TangentSpace I) α).baseSet := by
    intro b hb
    change ((trivializationAt E (TangentSpace I) α) ⟨b,
        (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b⟩).2 =
      (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)
    have h₁ : ((trivializationAt E (TangentSpace I) α) ⟨b,
        (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b⟩).2 =
        ((trivializationAt E (TangentSpace I) α).continuousLinearEquivAt ℝ b hb)
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b) := by
      have hp := Trivialization.apply_eq_prod_continuousLinearEquivAt
        (R := ℝ) (e := trivializationAt E (TangentSpace I) α) (b := b) hb
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)
      have hsnd := congrArg Prod.snd hp
      simp only at hsnd
      exact hsnd
    rw [h₁]
    have hclm := Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
      (e := trivializationAt E (TangentSpace I) α) (b := b) hb
    exact congrArg (fun (f : TangentSpace I b → E) => f
      ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)) hclm
  have h_triv' :
      ContMDiffOn I 𝓘(ℝ, E) ∞
        (fun b : M => (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))
        (trivializationAt E (TangentSpace I) α).baseSet := by
    refine h_triv.congr ?_
    intro y hy
    exact (h_eq_baseSet hy).symm
  have h_clm_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (chartModelBasisProj (E := E) k : E → ℝ) :=
    (chartModelBasisProj (E := E) k).contMDiff
  have h_comp :
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        ((chartModelBasisProj (E := E) k : E → ℝ) ∘
          (fun b : M => (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
            ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)))
        (trivializationAt E (TangentSpace I) α).baseSet :=
    h_clm_smooth.contMDiffOn.comp (t := Set.univ) h_triv' (Set.subset_preimage_univ)
  refine h_comp.congr ?_
  intro b hb
  exact chartFrameNormGlobalSmoothCoordMatrix_eq_clmAt_proj
    (I := I) (M := M) g α i k hb

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
private lemma chartFrameNormGlobalSmoothCoordMatrix_mdiffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E))
    {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun b : M =>
        DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b) b := by
  classical
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have h_open : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  have h_contMDiffOn :=
    chartFrameNormGlobalSmoothCoordMatrix_contMDiffOn (I := I) (M := M) g α i k
  have h_contMDiffAt : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun b : M =>
        DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b) b :=
    (h_contMDiffOn b hb_base).contMDiffAt (h_open.mem_nhds hb_base)
  exact h_contMDiffAt.mdifferentiableAt (by simp)

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
private lemma covApply_frameVec_eq_coord_sum_on_goodSet
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (i : Fin (Module.finrank ℝ E))
    {y : M}
    (hy : y ∈ chartLeviCivitaGoodSet (I := I) α) :
    covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g))
        (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
        (fun z : M => T₀.toSection z) y =
      ∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k y •
          covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
            (leviCivitaConnection (I := I) g))
            (fun z : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k z)
            (fun z : M => T₀.toSection z) y := by
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  classical
  change (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g)).toFun (fun z : M => T₀.toSection z) y
      ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun y) =
    ∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k y •
        (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g)).toFun (fun z : M => T₀.toSection z) y
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k y)
  have hExpand :
      (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun y =
        ∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k y •
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k y := by
    have h := DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmooth_eq_coordMatrix_sum
      (I := I) (M := M) g α i (b := y) hy
    have hcoerce : ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i :
          Π b : M, TangentSpace I b) y)
        = (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun y := rfl
    rw [hcoerce] at h
    exact h
  rw [hExpand]
  set L : TangentSpace I y →L[ℝ] TensorRSSpace r s I y :=
    (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g)).toFun (fun z : M => T₀.toSection z) y
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [L.map_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma chartBasisVecFiber_mdiffAt
    (α : M) (k : Fin (Module.finrank ℝ E))
    {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun z : M => TotalSpace.mk' E (E := TangentSpace I) z
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k z)) b := by
  classical
  have h_contMDiffOn := DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec_contMDiffOn (I := I) α k
  have h_open : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  have h_contMDiffAt : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec (I := I) α k) b :=
    (h_contMDiffOn b hb).contMDiffAt (h_open.mem_nhds hb)
  exact h_contMDiffAt.mdifferentiableAt (by simp)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
lemma mdifferentiableAt_covApply_chartBasisVecFiber_of_mem_trivialization_baseSet
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (k : Fin (Module.finrank ℝ E))
    {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
      (fun z : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun w : M => TensorRSSpace r s I w) z
        (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g))
          (fun w : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k w)
          (fun w : M => T₀.toSection w) z)) b := by
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  classical
  have hcov_RS_smooth :
      CovariantDerivative.ContMDiffCovariantDerivative
        (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g)) ∞ := inferInstance
  have hT₀_smooth :
      ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun z : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun w : M => TensorRSSpace r s I w) z (T₀.toSection z)) :=
    T₀.toSection.contMDiff
  have hX_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun z : M => TotalSpace.mk' E (E := TangentSpace I) z
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k z)) b :=
    chartBasisVecFiber_mdiffAt (I := I) (M := M) α k (b := b) hb
  have hHomSec_on :
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r s ℝ E)) ∞
        (fun z : M => TotalSpace.mk' (E →L[ℝ] TensorRSModel r s ℝ E)
          (E := fun w : M => TangentSpace I w →L[ℝ] TensorRSSpace r s I w) z
          ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g)).toFun (fun w : M => T₀.toSection w) z))
        Set.univ :=
    hcov_RS_smooth.contMDiff.contMDiff hT₀_smooth.contMDiffOn
  have hHomSec_at :
      MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r s ℝ E))
        (fun z : M => TotalSpace.mk' (E →L[ℝ] TensorRSModel r s ℝ E)
          (E := fun w : M => TangentSpace I w →L[ℝ] TensorRSSpace r s I w) z
          ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g)).toFun (fun w : M => T₀.toSection w) z)) b :=
    ((hHomSec_on.contMDiffAt (Filter.univ_mem))).mdifferentiableAt (by simp)
  exact MDifferentiableAt.clm_bundle_apply (b := id) hHomSec_at hX_at

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma mdifferentiableAt_finset_sum_smul_section
    {ι : Type*} (s_finset : Finset ι)
    (r s : ℕ) (f : ι → M → ℝ)
    (σ : ι → Π z : M, TensorRSSpace r s I z)
    {b : M}
    (hf : ∀ i ∈ s_finset, MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) b)
    (hσ : ∀ i ∈ s_finset, MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
      (fun z : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun w : M => TensorRSSpace r s I w) z (σ i z)) b) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
      (fun z : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun w : M => TensorRSSpace r s I w) z
        (∑ i ∈ s_finset, f i z • σ i z)) b := by
  classical
  induction s_finset using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mdifferentiableAt_zeroSection (𝕜 := ℝ)
      (E := fun z : M => TensorRSSpace r s I z) (F := TensorRSModel r s ℝ E)
  | @insert k t hkt ih =>
    have hterm : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
        (fun z : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun w : M => TensorRSSpace r s I w) z (f k z • σ k z)) b :=
      MDifferentiableAt.smul_section (𝕜 := ℝ)
        (E := fun z : M => TensorRSSpace r s I z) (F := TensorRSModel r s ℝ E)
        (f := f k) (s := σ k) (x₀ := b)
        (hf k (Finset.mem_insert_self k t)) (hσ k (Finset.mem_insert_self k t))
    have hrest := ih
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hσ i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert hkt, Pi.add_apply, Pi.smul_apply] using
      (mdifferentiableAt_add_section hterm hrest)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
lemma tensorRSCovariantDerivative_finset_sum_smul_section_apply
    {ι : Type*} (s_finset : Finset ι)
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (f : ι → M → ℝ) (σ : ι → Π z : M, TensorRSSpace r s I z)
    {b : M}
    (hf : ∀ i ∈ s_finset, MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) b)
    (hσ : ∀ i ∈ s_finset, MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
      (fun z : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun w : M => TensorRSSpace r s I w) z (σ i z)) b)
    (v : TangentSpace I b) :
    (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g)).toFun
        (fun z : M => ∑ i ∈ s_finset, f i z • σ i z) b v =
      ∑ i ∈ s_finset,
        (f i b • (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
            (leviCivitaConnection (I := I) g)).toFun (σ i) b v +
          mvfderiv I (f i) b v • σ i b) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  classical
  let cov_RS := TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
    (leviCivitaConnection (I := I) g)
  let ev := fun L : TangentSpace I b →L[ℝ] TensorRSSpace r s I b => L v
  let A : ι → TensorRSSpace r s I b := fun i =>
    f i b • cov_RS.toFun (σ i) b v + mvfderiv I (f i) b v • σ i b
  change cov_RS.toFun (fun z : M => ∑ i ∈ s_finset, f i z • σ i z) b v =
    ∑ i ∈ s_finset, A i
  induction s_finset using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hZero : cov_RS.toFun (fun _ : M => (0 : TensorRSSpace r s I _)) b = 0 :=
      cov_RS.isCovariantDerivativeOn.zero (hx := Set.mem_univ b)
    simpa only [ev, zero_apply] using
      (congrArg ev hZero)
  | @insert k t hkt ih =>
    have hf_k := hf k (Finset.mem_insert_self k t)
    have hσ_k := hσ k (Finset.mem_insert_self k t)
    have hf_rest := fun i (hi : i ∈ t) => hf i (Finset.mem_insert_of_mem hi)
    have hσ_rest := fun i (hi : i ∈ t) => hσ i (Finset.mem_insert_of_mem hi)
    have hterm := MDifferentiableAt.smul_section (𝕜 := ℝ)
      (E := fun z : M => TensorRSSpace r s I z) (F := TensorRSModel r s ℝ E)
      (f := f k) (s := σ k) (x₀ := b) hf_k hσ_k
    have hrest := mdifferentiableAt_finset_sum_smul_section (I := I) (M := M)
      (s_finset := t) r s f σ (b := b) hf_rest hσ_rest
    have hfun : (fun z : M => ∑ i ∈ insert k t, f i z • σ i z) =
        ((fun z : M => f k z • σ k z) + (fun z : M => ∑ i ∈ t, f i z • σ i z)) := by
      funext z
      exact Finset.sum_insert hkt
    have hAdd := cov_RS.isCovariantDerivativeOn.add (hx := Set.mem_univ _)
      (σ := fun z : M => f k z • σ k z)
      (σ' := fun z : M => ∑ i ∈ t, f i z • σ i z) (x := b) hterm hrest
    have hFirst : cov_RS.toFun (fun z : M => f k z • σ k z) b v =
        A k := by
      have hsmul : (fun z : M => f k z • σ k z) =
          (f k • σ k : Π z : M, TensorRSSpace r s I z) := rfl
      rw [hsmul]
      simpa only [A, ev, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply] using
        (congrArg ev (cov_RS.isCovariantDerivativeOn.leibniz (hx := Set.mem_univ _)
          (σ := σ k) (g := f k) (x := b) hσ_k hf_k))
    calc
      cov_RS.toFun (fun z : M => ∑ i ∈ insert k t, f i z • σ i z) b v =
          cov_RS.toFun (fun z : M => f k z • σ k z) b v +
            cov_RS.toFun (fun z : M => ∑ i ∈ t, f i z • σ i z) b v :=
        (congrArg (fun η : Π z : M, TensorRSSpace r s I z => cov_RS.toFun η b v)
          hfun).trans (congrArg ev hAdd)
      _ = A k + ∑ i ∈ t, A i :=
        congrArg₂ (· + ·) hFirst (ih hf_rest hσ_rest)
      _ = ∑ i ∈ insert k t, A i :=
        (Finset.sum_insert (f := A) hkt).symm

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
theorem cov_RS_covApply_frameVec_eq_coord_expansion
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (i : Fin (Module.finrank ℝ E))
    {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    ∀ l : Fin (Module.finrank ℝ E),
      (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g)).toFun
          (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
            (leviCivitaConnection (I := I) g))
            (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
            (fun z : M => T₀.toSection z)) b
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b) =
        (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b •
            (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                (leviCivitaConnection (I := I) g)).toFun
                (covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
                  (leviCivitaConnection (I := I) g))
                  (fun z : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k z)
                  (fun z : M => T₀.toSection z)) b
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b)) +
        (∑ k : Fin (Module.finrank ℝ E),
          mvfderiv I (fun z : M =>
              DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k z)
              b (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b) •
            covApply (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
              (leviCivitaConnection (I := I) g))
              (fun z : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k z)
              (fun z : M => T₀.toSection z) b) := by
  classical
  generalize hcov : TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
    (leviCivitaConnection (I := I) g) = cov_RS
  let C : Fin (Module.finrank ℝ E) → M → ℝ :=
    fun k z => DifferentialGeometry.Geometry.Coordinates.chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k z
  let σ : Fin (Module.finrank ℝ E) → Π z : M, TensorRSSpace r s I z :=
    fun k => covApply cov_RS
      (fun z : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k z)
      (fun z : M => T₀.toSection z)
  let τ : Π z : M, TensorRSSpace r s I z :=
    covApply cov_RS (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
      (fun z : M => T₀.toSection z)
  let S : Π z : M, TensorRSSpace r s I z := fun z => ∑ k, C k z • σ k z
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have hC : ∀ k, MDifferentiableAt I 𝓘(ℝ, ℝ) (C k) b :=
    fun k => chartFrameNormGlobalSmoothCoordMatrix_mdiffAt
      (I := I) (M := M) g α i k (b := b) hb
  have hσ : ∀ k, MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
      (fun z : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun w : M => TensorRSSpace r s I w) z (σ k z)) b := by
    subst cov_RS
    exact fun k => mdifferentiableAt_covApply_chartBasisVecFiber_of_mem_trivialization_baseSet
      (I := I) (M := M) g r s α T₀ k (b := b) hb_base
  have hS : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
      (fun z : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun w : M => TensorRSSpace r s I w) z (S z)) b :=
    mdifferentiableAt_finset_sum_smul_section (I := I) (M := M)
      (s_finset := Finset.univ) r s C σ (b := b)
      (fun k _ => hC k) (fun k _ => hσ k)
  have hτS : ∀ᶠ z in 𝓝 b, τ z = S z := by
    subst cov_RS
    filter_upwards [(chartLeviCivitaGoodSet_isOpen (I := I) α).mem_nhds hb] with z hz
    exact covApply_frameVec_eq_coord_sum_on_goodSet
      (I := I) (M := M) g r s α T₀ i (y := z) hz
  have hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
      (fun z : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun w : M => TensorRSSpace r s I w) z (τ z)) b :=
    hS.congr_of_eventuallyEq (hτS.mono fun z hz =>
      congrArg (fun v : TensorRSSpace r s I z =>
        TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun w : M => TensorRSSpace r s I w) z v) hz)
  have hReplace : cov_RS.toFun τ b = cov_RS.toFun S b :=
    cov_RS.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hτ hS (Filter.univ_mem) hτS
  intro l
  let v : TangentSpace I b :=
    DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b
  change cov_RS.toFun τ b v =
    (∑ k, C k b • cov_RS.toFun (σ k) b v) +
      (∑ k, mvfderiv I (C k) b v • σ k b)
  have hLeibniz : cov_RS.toFun S b v =
      ∑ k, (C k b • cov_RS.toFun (σ k) b v +
        mvfderiv I (C k) b v • σ k b) := by
    subst cov_RS
    exact tensorRSCovariantDerivative_finset_sum_smul_section_apply
      (ι := Fin (Module.finrank ℝ E)) (s_finset := Finset.univ)
      (g := g) (r := r) (s := s) (f := C) (σ := σ) (b := b)
      (hf := fun k _ => hC k) (hσ := fun k _ => hσ k) (v := v)
  exact (congrArg (fun L : TangentSpace I b →L[ℝ] TensorRSSpace r s I b => L v)
    hReplace).trans (hLeibniz.trans (Finset.sum_add_distrib))

end Elliptic
end Analysis
end DifferentialGeometry

end
