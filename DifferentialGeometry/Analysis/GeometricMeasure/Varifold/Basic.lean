/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Linear
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensityFinite

@[expose] public section

open Filter Function MeasureTheory Module Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace DifferentialGeometry.Analysis.GeometricMeasure.Varifold

noncomputable section

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

@[ext]
structure Grassmannian (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  toSubmodule : Submodule ℝ E
  finrank_eq : Module.finrank ℝ toSubmodule = n

namespace Grassmannian

def starProjection (P : Grassmannian n E) : E →L[ℝ] E :=
  P.toSubmodule.starProjection

theorem starProjection_injective :
    Injective (starProjection (n := n) (E := E)) := by
  intro P Q hPQ
  ext x
  have hx : P.toSubmodule.starProjection x = Q.toSubmodule.starProjection x :=
    DFunLike.congr_fun hPQ x
  rw [← Submodule.starProjection_eq_self_iff (K := P.toSubmodule),
    ← Submodule.starProjection_eq_self_iff (K := Q.toSubmodule), hx]

instance : MetricSpace (Grassmannian n E) :=
  MetricSpace.induced starProjection starProjection_injective inferInstance

instance : MeasurableSpace (Grassmannian n E) :=
  borel (Grassmannian n E)

instance : BorelSpace (Grassmannian n E) :=
  ⟨rfl⟩

theorem isEmbedding_starProjection :
    Topology.IsEmbedding (starProjection (n := n) (E := E)) :=
  { eq_induced := rfl
    injective := starProjection_injective }

instance : SecondCountableTopology (Grassmannian n E) :=
  isEmbedding_starProjection.secondCountableTopology

theorem continuous_starProjection :
    Continuous (starProjection (n := n) (E := E)) :=
  isEmbedding_starProjection.continuous

theorem measurable_starProjection :
    Measurable (starProjection (n := n) (E := E)) :=
  continuous_starProjection.measurable

private theorem trace_starProjection (U : Submodule ℝ E) :
    LinearMap.trace ℝ E U.starProjection.toLinearMap =
      (Module.finrank ℝ U : ℝ) := by
  have hmem : ∀ x : E, U.starProjection x ∈ U := fun x ↦ by
    have h : U.starProjection x ∈ U.starProjection.range := ⟨x, rfl⟩
    rwa [U.range_starProjection] at h
  have hproj : LinearMap.IsProj U U.starProjection.toLinearMap :=
    ⟨hmem, fun _ hx ↦ U.starProjection_eq_self_iff.mpr hx⟩
  exact hproj.trace

instance : CompactSpace (Grassmannian n E) := by
  let traceLin : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    { toFun := fun T ↦ LinearMap.trace ℝ E T.toLinearMap
      map_add' := fun T S ↦ by
        simp [ContinuousLinearMap.toLinearMap_add, map_add]
      map_smul' := fun c T ↦ by
        simp [ContinuousLinearMap.toLinearMap_smul, map_smul] }
  have hrange :
      range (starProjection (n := n) (E := E)) =
        {p : E →L[ℝ] E | p * p = p ∧ star p = p ∧ traceLin p = (n : ℝ)} := by
    ext p
    constructor
    · rintro ⟨P, rfl⟩
      refine ⟨P.toSubmodule.isIdempotentElem_starProjection.eq,
        isSelfAdjoint_starProjection P.toSubmodule, ?_⟩
      change LinearMap.trace ℝ E P.toSubmodule.starProjection.toLinearMap = (n : ℝ)
      rw [trace_starProjection P.toSubmodule, P.finrank_eq]
    · rintro ⟨hp1, hp2, htr⟩
      have hsp : IsStarProjection p := ⟨hp1, hp2⟩
      obtain ⟨K, _, rfl⟩ := isStarProjection_iff_eq_starProjection.mp hsp
      have htr' : LinearMap.trace ℝ E K.starProjection.toLinearMap = (n : ℝ) := htr
      rw [trace_starProjection K] at htr'
      exact ⟨⟨K, Nat.cast_injective htr'⟩, rfl⟩
  have hclosed : IsClosed (range (starProjection (n := n) (E := E))) := by
    rw [hrange]
    refine (isClosed_eq (f := fun p : E →L[ℝ] E ↦ p * p) (continuous_id.mul continuous_id)
      continuous_id).inter (s₂ := {p | star p = p ∧ traceLin p = (n : ℝ)}) ?_
    refine (isClosed_eq (f := fun p : E →L[ℝ] E ↦ star p) continuous_star continuous_id).inter
      (s₂ := {p | traceLin p = (n : ℝ)}) ?_
    exact isClosed_eq traceLin.continuous_of_finiteDimensional continuous_const
  have hbounded : Bornology.IsBounded (range (starProjection (n := n) (E := E))) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa only [one_mul, Grassmannian.starProjection] using
        P.toSubmodule.norm_starProjection_apply_le v
  have hcompact : IsCompact (range (starProjection (n := n) (E := E))) :=
    Metric.isCompact_of_isClosed_isBounded hclosed hbounded
  rw [← isCompact_univ_iff, isEmbedding_starProjection.isCompact_iff, image_univ]
  exact hcompact

end Grassmannian

end

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def gramProjOperator
    (L : E →L[ℝ] E) (π : E →L[ℝ] E) : E →L[ℝ] E :=
  π.comp (L.adjoint.comp (L.comp π)) + (ContinuousLinearMap.id ℝ E - π)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_gramProjOperator :
    Continuous (fun p : (E →L[ℝ] E) × Grassmannian n E ↦
      gramProjOperator p.1 p.2.starProjection) := by
  have hπ : Continuous (fun p : (E →L[ℝ] E) × Grassmannian n E ↦
      p.2.starProjection) :=
    Grassmannian.continuous_starProjection.comp continuous_snd
  have hadj : Continuous (fun p : (E →L[ℝ] E) × Grassmannian n E ↦
      p.1.adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp continuous_fst
  have hLp : Continuous (fun p : (E →L[ℝ] E) × Grassmannian n E ↦
      p.1 * p.2.starProjection) :=
    continuous_fst.mul hπ
  have hcomp : Continuous (fun p : (E →L[ℝ] E) × Grassmannian n E ↦
      p.2.starProjection * (p.1.adjoint * (p.1 * p.2.starProjection))) :=
    hπ.mul (hadj.mul hLp)
  exact hcomp.add (continuous_const.sub hπ)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem normDet_comp_subtype_sq_eq_det
    (L : E →L[ℝ] E) (S : Submodule ℝ E) :
    ((L.toLinearMap.comp S.subtype).normDet) ^ 2 =
      (gramProjOperator L S.starProjection).toLinearMap.det := by
  let e := Submodule.prodEquivOfIsCompl S Sᗮ S.isCompl_orthogonal
  let L_S : S →ₗ[ℝ] E := L.toLinearMap.comp S.subtype
  let A : S →ₗ[ℝ] S := L_S.adjoint.comp L_S
  have he :
      e.symm.toLinearMap.comp
          ((gramProjOperator L S.starProjection).toLinearMap.comp e.toLinearMap) =
        LinearMap.prodMap A LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    have hx : S.starProjection (x : E) = (x : E) :=
      S.starProjection_eq_self_iff.mpr x.property
    have hy : S.starProjection (y : E) = 0 :=
      S.starProjection_apply_eq_zero_iff.mpr y.property
    have hxy : S.starProjection ((x : E) + y) = x := by
      simp [map_add, hx, hy]
    have hsub : ((x : E) + y) - S.starProjection ((x : E) + y) = y := by
      rw [hxy, add_sub_cancel_left]
    have hproj : S.starProjection (L.adjoint (L (x : E))) = ((A x : S) : E) := by
      have hmem : ((A x : S) : E) ∈ S := (A x).property
      refine S.eq_starProjection_of_mem_of_inner_eq_zero (u := L.adjoint (L (x : E)))
        hmem fun z hz ↦ ?_
      rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
      have hzz :
          ⟪((A x : S) : E), z⟫_ℝ = ⟪L (x : E), L z⟫_ℝ := by
        change ⟪(A x : S), (⟨z, hz⟩ : S)⟫_ℝ = ⟪L_S x, L_S ⟨z, hz⟩⟫_ℝ
        dsimp only [A, LinearMap.comp_apply]
        rw [LinearMap.adjoint_inner_left]
      rw [hzz, sub_self]
    have heval :
        gramProjOperator L S.starProjection ((x : E) + y) = ((A x : S) : E) + y := by
      simp only [gramProjOperator, add_apply,
        sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, hxy, hproj, add_sub_cancel_left]
    change e.symm (gramProjOperator L S.starProjection (e (x, y))) = (A x, y)
    rw [LinearEquiv.symm_apply_eq]
    exact heval
  have hconj :
      (e.symm.toLinearMap.comp
        ((gramProjOperator L S.starProjection).toLinearMap.comp e.toLinearMap)).det =
        (gramProjOperator L S.starProjection).toLinearMap.det :=
    LinearMap.det_conj (gramProjOperator L S.starProjection).toLinearMap e.symm
  rw [← hconj, he, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  exact L_S.normDet_sq

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_normDet_comp_subtype :
    Continuous (fun p : (E →L[ℝ] E) × Grassmannian n E ↦
      ((p.1.toLinearMap.comp p.2.toSubmodule.subtype).normDet)) := by
  let b := Module.Free.chooseBasis ℝ E
  let toMat : (E →L[ℝ] E) →ₗ[ℝ] Matrix (Module.Free.ChooseBasisIndex ℝ E)
      (Module.Free.ChooseBasisIndex ℝ E) ℝ :=
    { toFun := fun T ↦ LinearMap.toMatrix b b T.toLinearMap
      map_add' := fun T S ↦ by
        simp [ContinuousLinearMap.toLinearMap_add, map_add]
      map_smul' := fun c T ↦ by
        simp [ContinuousLinearMap.toLinearMap_smul, map_smul] }
  have hdetCont : Continuous (fun T : E →L[ℝ] E ↦ T.toLinearMap.det) := by
    have heq : (fun T : E →L[ℝ] E ↦ T.toLinearMap.det) =
        fun T ↦ (toMat T).det := by
      funext T
      exact (LinearMap.det_toMatrix b T.toLinearMap).symm
    rw [heq]
    exact Continuous.matrix_det toMat.continuous_of_finiteDimensional
  have hsqrt :
      (fun p : (E →L[ℝ] E) × Grassmannian n E ↦
        ((p.1.toLinearMap.comp p.2.toSubmodule.subtype).normDet)) =
        fun p ↦ Real.sqrt (gramProjOperator p.1 p.2.starProjection).toLinearMap.det := by
    funext p
    change (p.1.toLinearMap.comp p.2.toSubmodule.subtype).normDet =
      Real.sqrt (gramProjOperator p.1 p.2.toSubmodule.starProjection).toLinearMap.det
    rw [← normDet_comp_subtype_sq_eq_det p.1 p.2.toSubmodule]
    exact (Real.sqrt_sq (p.1.toLinearMap.comp p.2.toSubmodule.subtype).normDet_nonneg).symm
  rw [hsqrt]
  exact Real.continuous_sqrt.comp (hdetCont.comp continuous_gramProjOperator)

def tangentialJacobian (f : E → E) (p : E × Grassmannian n E) : ℝ :=
  ((fderiv ℝ f p.1).toLinearMap.comp p.2.toSubmodule.subtype).normDet

theorem measurable_tangentialJacobian (f : E → E) :
    Measurable (tangentialJacobian (n := n) f) := by
  have hmap : Measurable (fun p : E × Grassmannian n E ↦ (fderiv ℝ f p.1, p.2)) :=
    ((measurable_fderiv ℝ f).comp measurable_fst).prodMk measurable_snd
  exact continuous_normDet_comp_subtype.measurable.comp hmap

def pushforwardPlane (f : E → E) (p : E × Grassmannian n E) : Grassmannian n E :=
  if h : Module.finrank ℝ (p.2.toSubmodule.map (fderiv ℝ f p.1).toLinearMap) = n then
    ⟨p.2.toSubmodule.map (fderiv ℝ f p.1).toLinearMap, h⟩
  else p.2

private def linearPushforwardPlane
    (p : (E →L[ℝ] E) × Grassmannian n E) : Grassmannian n E :=
  if h : Module.finrank ℝ (p.2.toSubmodule.map p.1.toLinearMap) = n then
    ⟨p.2.toSubmodule.map p.1.toLinearMap, h⟩
  else p.2

private def regularLinearPair (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Set ((E →L[ℝ] E) × Grassmannian n E) :=
  {p | ((p.1.toLinearMap.comp p.2.toSubmodule.subtype).normDet) ≠ 0}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuousOn_linearPushforwardPlane :
    ContinuousOn (linearPushforwardPlane (n := n) (E := E))
      (regularLinearPair n E) := by
  classical
  intro p hp
  apply tendsto_nhds_of_unique_mapClusterPt
  intro Q hQ
  let g : ((E →L[ℝ] E) × Grassmannian n E) × Grassmannian n E → E →L[ℝ] E :=
    fun r ↦ (ContinuousLinearMap.id ℝ E - r.2.starProjection).comp
      (r.1.1.comp r.1.2.starProjection)
  have hgcont : Continuous g := by
    have h1 : Continuous (fun r : ((E →L[ℝ] E) × Grassmannian n E) × Grassmannian n E ↦
        ContinuousLinearMap.id ℝ E - r.2.starProjection) :=
      continuous_const.sub (Grassmannian.continuous_starProjection.comp continuous_snd)
    have h2 : Continuous (fun r : ((E →L[ℝ] E) × Grassmannian n E) × Grassmannian n E ↦
        r.1.1 * r.1.2.starProjection) :=
      (continuous_fst.comp continuous_fst).mul
        (Grassmannian.continuous_starProjection.comp (continuous_snd.comp continuous_fst))
    exact h1.mul h2
  have hfinrank (q : (E →L[ℝ] E) × Grassmannian n E) (hq : q ∈ regularLinearPair n E) :
      Module.finrank ℝ (q.2.toSubmodule.map q.1.toLinearMap) = n := by
    have hinj : Injective (q.1.toLinearMap.comp q.2.toSubmodule.subtype) :=
      ((q.1.toLinearMap.comp q.2.toSubmodule.subtype).normDet_ne_zero_tfae.out 1 5).mp hq
    have heq : q.2.toSubmodule.map q.1.toLinearMap =
        LinearMap.range (q.1.toLinearMap.comp q.2.toSubmodule.subtype) := by
      ext y
      simp [Submodule.mem_map, LinearMap.mem_range]
    rw [heq, LinearMap.finrank_range_of_inj hinj, q.2.finrank_eq]
  have hzero (q : (E →L[ℝ] E) × Grassmannian n E) (hq : q ∈ regularLinearPair n E) :
      g (q, linearPushforwardPlane q) = 0 := by
    have hfq : Module.finrank ℝ (q.2.toSubmodule.map q.1.toLinearMap) = n :=
      hfinrank q hq
    have hsub : (linearPushforwardPlane q).toSubmodule =
        q.2.toSubmodule.map q.1.toLinearMap := by
      rw [linearPushforwardPlane, dite_eq_left hfq]
    ext v
    have hmem : q.1 (q.2.starProjection v) ∈ (linearPushforwardPlane q).toSubmodule := by
      rw [hsub]
      have hqv : q.2.starProjection v ∈ q.2.toSubmodule := by
        rw [← q.2.toSubmodule.range_starProjection]
        exact ⟨v, rfl⟩
      exact ⟨q.2.starProjection v, hqv, rfl⟩
    have hfix := Submodule.starProjection_eq_self_iff.mpr hmem
    change q.1 (q.2.starProjection v) -
        (linearPushforwardPlane q).toSubmodule.starProjection (q.1 (q.2.starProjection v)) = 0
    rw [hfix, sub_self]
  have hglim : g (p, Q) = 0 := by
    by_contra hne
    have hopen : IsOpen {r : ((E →L[ℝ] E) × Grassmannian n E) × Grassmannian n E | g r ≠ 0} :=
      isOpen_ne_fun hgcont continuous_const
    have hnhds : {r | g r ≠ 0} ∈ 𝓝 (p, Q) := hopen.mem_nhds hne
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨V₁, hV₁, V₂, hV₂, hsub⟩ := hnhds
    have hfreq : ∃ᶠ q in 𝓝[regularLinearPair n E] p, linearPushforwardPlane q ∈ V₂ :=
      hQ.frequently hV₂
    have hV₁w : ∀ᶠ q in 𝓝[regularLinearPair n E] p, q ∈ V₁ := nhdsWithin_le_nhds hV₁
    have hUw : ∀ᶠ q in 𝓝[regularLinearPair n E] p, q ∈ regularLinearPair n E :=
      self_mem_nhdsWithin
    have hev : ∀ᶠ q in 𝓝[regularLinearPair n E] p, q ∈ V₁ ∩ regularLinearPair n E :=
      hV₁w.and hUw
    obtain ⟨q, hqV₂, hqV₁, hqU⟩ := (hfreq.and_eventually hev).exists
    exact hsub (Set.mk_mem_prod hqV₁ hqV₂) (hzero q hqU)
  have hle : p.2.toSubmodule.map p.1.toLinearMap ≤ Q.toSubmodule := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : p.2.toSubmodule.starProjection v = v :=
      Submodule.starProjection_eq_self_iff.mpr hv
    have happ := DFunLike.congr_fun hglim v
    have hsub0 : p.1 v - Q.toSubmodule.starProjection (p.1 v) = 0 := by
      simpa only [g, Grassmannian.starProjection, ContinuousLinearMap.coe_comp,
        sub_apply, ContinuousLinearMap.id_apply,
        Function.comp_apply, hv', zero_apply] using happ
    exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hsub0).symm
  have hfp : Module.finrank ℝ (p.2.toSubmodule.map p.1.toLinearMap) = n :=
    hfinrank p hp
  have heqSub : p.2.toSubmodule.map p.1.toLinearMap = Q.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hfp, Q.finrank_eq])
  ext x
  have hlin : (linearPushforwardPlane p).toSubmodule =
      p.2.toSubmodule.map p.1.toLinearMap := by
    rw [linearPushforwardPlane, dite_eq_left hfp]
  rw [hlin, heqSub]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem measurable_linearPushforwardPlane :
    Measurable (linearPushforwardPlane (n := n) (E := E)) := by
  have hUopen : IsOpen (regularLinearPair n E) :=
    isOpen_ne_fun continuous_normDet_comp_subtype continuous_const
  have hcompl_eq : ∀ p, p ∉ regularLinearPair n E →
      linearPushforwardPlane (n := n) (E := E) p = p.2 := by
    intro p hp
    have hnot : Module.finrank ℝ (p.2.toSubmodule.map p.1.toLinearMap) ≠ n := by
      intro heq
      have heq' : LinearMap.range (p.1.toLinearMap.comp p.2.toSubmodule.subtype) =
          p.2.toSubmodule.map p.1.toLinearMap := by
        ext y
        simp [Submodule.mem_map, LinearMap.mem_range]
      have hker := LinearMap.finrank_range_add_finrank_ker
        (p.1.toLinearMap.comp p.2.toSubmodule.subtype)
      rw [heq', heq, p.2.finrank_eq] at hker
      have hkz :
          Module.finrank ℝ
            (LinearMap.ker (p.1.toLinearMap.comp p.2.toSubmodule.subtype)) = 0 := by
        omega
      have hinj : Injective (p.1.toLinearMap.comp p.2.toSubmodule.subtype) :=
        LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hkz)
      have hnz : ((p.1.toLinearMap.comp p.2.toSubmodule.subtype).normDet) ≠ 0 :=
        ((p.1.toLinearMap.comp p.2.toSubmodule.subtype).normDet_ne_zero_tfae.out 1 5).mpr
          hinj
      exact hp hnz
    rw [linearPushforwardPlane, dite_eq_right hnot]
  refine measurable_of_isOpen fun W hW ↦ ?_
  obtain ⟨V, hVopen, hVeq⟩ :=
    continuousOn_iff'.mp (continuousOn_linearPushforwardPlane (n := n) (E := E)) W hW
  have hcompl :
      (linearPushforwardPlane (n := n) (E := E)) ⁻¹' W ∩ (regularLinearPair n E)ᶜ =
        Prod.snd ⁻¹' W ∩ (regularLinearPair n E)ᶜ := by
    ext p
    constructor
    · rintro ⟨hpW, hp⟩
      exact ⟨by simpa [hcompl_eq p hp] using hpW, hp⟩
    · rintro ⟨hpW, hp⟩
      exact ⟨by simpa [hcompl_eq p hp] using hpW, hp⟩
  have hpre :
      (linearPushforwardPlane (n := n) (E := E)) ⁻¹' W =
        (V ∩ regularLinearPair n E) ∪ (Prod.snd ⁻¹' W ∩ (regularLinearPair n E)ᶜ) := by
    rw [← hVeq, ← hcompl]
    exact (Set.inter_union_compl
      ((linearPushforwardPlane (n := n) (E := E)) ⁻¹' W) (regularLinearPair n E)).symm
  rw [hpre]
  exact (hVopen.measurableSet.inter hUopen.measurableSet).union
    ((hW.preimage continuous_snd).measurableSet.inter hUopen.measurableSet.compl)

theorem measurable_pushforwardPlane (f : E → E) :
    Measurable (pushforwardPlane (n := n) f) := by
  have heq :
      pushforwardPlane (n := n) f =
        (linearPushforwardPlane (n := n) (E := E)) ∘
          (fun p : E × Grassmannian n E ↦ (fderiv ℝ f p.1, p.2)) := by
    funext p
    dsimp only [pushforwardPlane, linearPushforwardPlane, Function.comp_apply]
  rw [heq]
  have hmap : Measurable (fun p : E × Grassmannian n E ↦ (fderiv ℝ f p.1, p.2)) :=
    ((measurable_fderiv ℝ f).comp measurable_fst).prodMk measurable_snd
  exact (measurable_linearPushforwardPlane (n := n) (E := E)).comp hmap

def imageMap (f : E → E) (p : E × Grassmannian n E) : E × Grassmannian n E :=
  (f p.1, pushforwardPlane f p)

theorem measurable_imageMap {f : E → E} (hf : Measurable f) :
    Measurable (imageMap (n := n) f) :=
  (hf.comp measurable_fst).prodMk (measurable_pushforwardPlane f)

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def IsRectifiableMeasure (n : ℕ) (μ : Measure (E × Grassmannian n E)) : Prop :=
  ∃ (M : Set E) (θ : E → ℝ) (P : E → Grassmannian n E),
    Rectifiable.CountablyRectifiable n M ∧
    Rectifiable.IsLocallyIntegrableMultiplicity n M θ ∧
    AEMeasurable P
      ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))) ∧
    (∀ᵐ x ∂(μHE[n].restrict M),
      Rectifiable.HasApproximateTangentSpaceAt n M x (P x).toSubmodule) ∧
    μ = ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))).map
      (fun x ↦ (x, P x))

@[ext]
structure RectifiableVarifold (n : ℕ) where
  toMeasure : Measure (E × Grassmannian n E)
  isLocallyFinite : IsLocallyFiniteMeasure toMeasure
  isRectifiable : IsRectifiableMeasure n toMeasure

attribute [instance] RectifiableVarifold.isLocallyFinite

namespace RectifiableVarifold

variable {n : ℕ} (V : RectifiableVarifold (E := E) n)

def weight : Measure E :=
  V.toMeasure.map Prod.fst

instance weight.instIsLocallyFiniteMeasure : IsLocallyFiniteMeasure V.weight := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
  refine ⟨K, hKx, ?_⟩
  rw [weight, Measure.map_apply measurable_fst hKc.measurableSet]
  have hprod : Prod.fst ⁻¹' K = K ×ˢ (univ : Set (Grassmannian n E)) := by
    ext p
    simp
  rw [hprod]
  exact (hKc.prod isCompact_univ).measure_lt_top

def mass : ℝ≥0∞ :=
  V.weight univ

theorem mass_eq_toMeasure_univ :
    V.mass = V.toMeasure univ := by
  rw [mass, weight, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]

def support : Set E :=
  V.weight.support

def restrictMeasure (A : Set E) : Measure (E × Grassmannian n E) :=
  V.toMeasure.restrict (Prod.fst ⁻¹' A)

def restrictedWeight (A : Set E) : Measure E :=
  V.weight.restrict A

theorem restrictedWeight_apply {A B : Set E} (hB : MeasurableSet B) :
    V.restrictedWeight A B = V.weight (B ∩ A) := by
  rw [restrictedWeight, Measure.restrict_apply hB]

theorem restrictMeasure_map_fst {A : Set E} (hA : MeasurableSet A) :
    (V.restrictMeasure A).map Prod.fst = V.restrictedWeight A := by
  ext B hB
  rw [restrictMeasure, Measure.map_apply measurable_fst hB,
    Measure.restrict_apply (measurable_fst hB),
    restrictedWeight_apply V hB, weight,
    Measure.map_apply measurable_fst (hB.inter hA)]
  rfl

def restrict (A : Set E)
    (hrect : IsRectifiableMeasure n (V.restrictMeasure A)) :
    RectifiableVarifold (E := E) n :=
  ⟨V.restrictMeasure A, show IsLocallyFiniteMeasure (V.toMeasure.restrict _) from inferInstance,
    hrect⟩

theorem weight_restrict {A : Set E} (hA : MeasurableSet A)
    (hrect : IsRectifiableMeasure n (V.restrictMeasure A)) :
    (V.restrict A hrect).weight = V.restrictedWeight A := by
  exact V.restrictMeasure_map_fst hA

def HasAETangentPlane (M : Set E) (P : E → Grassmannian n E) : Prop :=
  AEMeasurable P V.weight ∧
    V.toMeasure = V.weight.map (fun x ↦ (x, P x)) ∧
      ∀ᵐ x ∂V.weight,
        Rectifiable.HasApproximateTangentSpaceAt n M x (P x).toSubmodule

theorem ae_eq_of_hasAETangentPlane {V₁ V₂ : RectifiableVarifold (E := E) n}
    (hw : V₁.weight = V₂.weight) {M : Set E} {P₁ P₂ : E → Grassmannian n E}
    (h₁ : V₁.HasAETangentPlane M P₁) (h₂ : V₂.HasAETangentPlane M P₂) :
    P₁ =ᵐ[V₁.weight] P₂ := by
  have h₂' : ∀ᵐ x ∂V₁.weight,
      Rectifiable.HasApproximateTangentSpaceAt n M x (P₂ x).toSubmodule := by
    rw [hw]
    exact h₂.2.2
  filter_upwards [h₁.2.2, h₂'] with x hx₁ hx₂
  exact Grassmannian.ext (hx₁.unique hx₂)

theorem HasAETangentPlane.ae_eq {V : RectifiableVarifold (E := E) n}
    {M : Set E} {P₁ P₂ : E → Grassmannian n E}
    (h₁ : V.HasAETangentPlane M P₁) (h₂ : V.HasAETangentPlane M P₂) :
    P₁ =ᵐ[V.weight] P₂ :=
  ae_eq_of_hasAETangentPlane rfl h₁ h₂

def ofTangentField {M : Set E} {θ : E → ℝ}
    (hM : Rectifiable.CountablyRectifiable n M)
    (hθ : Rectifiable.IsLocallyIntegrableMultiplicity n M θ)
    {P : E → Grassmannian n E}
    (hPm : AEMeasurable P
      ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      Rectifiable.HasApproximateTangentSpaceAt n M x (P x).toSubmodule) :
    RectifiableVarifold (E := E) n :=
  { toMeasure := ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))).map
      (fun x ↦ (x, P x))
    isLocallyFinite := by
      let μ := (μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))
      have hμloc : IsLocallyFiniteMeasure μ := by
        refine ⟨fun x ↦ ?_⟩
        obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
        refine ⟨K, hKx, ?_⟩
        dsimp only [μ]
        rw [withDensity_apply _ hKc.measurableSet,
          Measure.restrict_restrict hKc.measurableSet, inter_comm]
        have hint : IntegrableOn θ (M ∩ K) μHE[n] :=
          hθ.integrableOn_inter_compact hKc
        calc
          ∫⁻ a in M ∩ K, ENNReal.ofReal (θ a) ∂μHE[n]
            ≤ ∫⁻ a in M ∩ K, ENNReal.ofReal |θ a| ∂μHE[n] :=
              lintegral_mono fun a ↦ ENNReal.ofReal_le_ofReal (le_abs_self _)
          _ = ∫⁻ a in M ∩ K, ‖θ a‖ₑ ∂μHE[n] := by
              simp_rw [Real.eNorm_eq_ofReal_abs]
          _ < ∞ := hint.hasFiniteIntegral
      refine ⟨fun p ↦ ?_⟩
      obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds p
      refine ⟨K, hKx, ?_⟩
      let K₁ : Set E := Prod.fst '' K
      have hK₁c : IsCompact K₁ := hKc.image continuous_fst
      have hm : AEMeasurable (fun x ↦ (x, P x)) μ :=
        measurable_id.aemeasurable.prodMk hPm
      rw [Measure.map_apply_of_aemeasurable hm hKc.measurableSet]
      calc
        μ ((fun x ↦ (x, P x)) ⁻¹' K) ≤ μ K₁ := by
          apply measure_mono
          intro x hx
          exact ⟨(x, P x), hx, rfl⟩
        _ < ∞ := hK₁c.measure_lt_top
    isRectifiable := ⟨M, θ, P, hM, hθ, hPm, hPt, rfl⟩ }

theorem ofTangentField_weight {M : Set E} {θ : E → ℝ}
    (hM : Rectifiable.CountablyRectifiable n M)
    (hθ : Rectifiable.IsLocallyIntegrableMultiplicity n M θ)
    {P : E → Grassmannian n E}
    (hPm : AEMeasurable P
      ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      Rectifiable.HasApproximateTangentSpaceAt n M x (P x).toSubmodule) :
    (ofTangentField hM hθ hPm hPt).weight =
      (μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x)) := by
  let μ := (μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))
  have hm : AEMeasurable (fun x ↦ (x, P x)) μ :=
    measurable_id.aemeasurable.prodMk hPm
  rw [weight, ofTangentField,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm,
    show (Prod.fst ∘ fun x ↦ (x, P x)) = id from rfl, Measure.map_id]

theorem ofTangentField_hasAETangentPlane {M : Set E} {θ : E → ℝ}
    (hM : Rectifiable.CountablyRectifiable n M)
    (hθ : Rectifiable.IsLocallyIntegrableMultiplicity n M θ)
    {P : E → Grassmannian n E}
    (hPm : AEMeasurable P
      ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      Rectifiable.HasApproximateTangentSpaceAt n M x (P x).toSubmodule) :
    (ofTangentField hM hθ hPm hPt).HasAETangentPlane M P := by
  have hw := ofTangentField_weight hM hθ hPm hPt
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hw] using hPm
  · rw [hw]
    rfl
  · rw [hw]
    change ∀ᵐ x ∂((μHE[n].restrict M).withDensity (ENNReal.ofReal ∘ θ)),
      Rectifiable.HasApproximateTangentSpaceAt n M x (P x).toSubmodule
    rw [ae_withDensity_iff' (ENNReal.measurable_ofReal.comp_aemeasurable hθ.aemeasurable)]
    filter_upwards [hPt] with x hx _
    exact hx

theorem exists_hasAETangentPlane :
    ∃ M P, Rectifiable.CountablyRectifiable n M ∧ V.HasAETangentPlane M P := by
  obtain ⟨M, θ, P, hM, hθ, hPm, hPt, hV⟩ := V.isRectifiable
  have hEq : V = ofTangentField hM hθ hPm hPt := RectifiableVarifold.ext hV
  refine ⟨M, P, hM, ?_⟩
  rw [hEq]
  exact ofTangentField_hasAETangentPlane hM hθ hPm hPt

theorem ofTangentField_eq_of_ae {M : Set E} {θ : E → ℝ}
    (hM : Rectifiable.CountablyRectifiable n M)
    (hθ : Rectifiable.IsLocallyIntegrableMultiplicity n M θ)
    {P₁ P₂ : E → Grassmannian n E}
    (hPm₁ : AEMeasurable P₁
      ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPm₂ : AEMeasurable P₂
      ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt₁ : ∀ᵐ x ∂(μHE[n].restrict M),
      Rectifiable.HasApproximateTangentSpaceAt n M x (P₁ x).toSubmodule)
    (hPt₂ : ∀ᵐ x ∂(μHE[n].restrict M),
      Rectifiable.HasApproximateTangentSpaceAt n M x (P₂ x).toSubmodule) :
    ofTangentField hM hθ hPm₁ hPt₁ = ofTangentField hM hθ hPm₂ hPt₂ := by
  have hT₁ := ofTangentField_hasAETangentPlane hM hθ hPm₁ hPt₁
  have hT₂ := ofTangentField_hasAETangentPlane hM hθ hPm₂ hPt₂
  have hw : (ofTangentField hM hθ hPm₁ hPt₁).weight =
      (ofTangentField hM hθ hPm₂ hPt₂).weight := by
    rw [ofTangentField_weight hM hθ hPm₁ hPt₁, ofTangentField_weight hM hθ hPm₂ hPt₂]
  have heqG : P₁ =ᵐ[(ofTangentField hM hθ hPm₁ hPt₁).weight] P₂ :=
    ae_eq_of_hasAETangentPlane hw hT₁ hT₂
  have heqMap :
      (fun x ↦ (x, P₁ x)) =ᵐ[(ofTangentField hM hθ hPm₁ hPt₁).weight]
        (fun x ↦ (x, P₂ x)) := by
    filter_upwards [heqG] with x hx
    exact congrArg (Prod.mk x) hx
  ext s hs
  rw [hT₁.2.1, hT₂.2.1, ← hw]
  exact congrArg (fun ν : Measure (E × Grassmannian n E) ↦ ν s)
    (Measure.map_congr heqMap)

def imageMeasure (f : E → E) : Measure (E × Grassmannian n E) :=
  (V.toMeasure.withDensity
    (fun p ↦ ENNReal.ofReal (tangentialJacobian f p))).map (imageMap f)

theorem imageMeasure_apply (f : E → E) (hf : Measurable f)
    {A : Set (E × Grassmannian n E)} (hA : MeasurableSet A) :
    V.imageMeasure f A =
      ∫⁻ p in imageMap f ⁻¹' A, ENNReal.ofReal (tangentialJacobian f p)
        ∂V.toMeasure := by
  rw [imageMeasure, Measure.map_apply (measurable_imageMap hf) hA,
    withDensity_apply _ (hA.preimage (measurable_imageMap hf))]

theorem imageMeasure_mass (f : E → E) (hf : Measurable f) :
    V.imageMeasure f univ =
      ∫⁻ p, ENNReal.ofReal (tangentialJacobian f p) ∂V.toMeasure := by
  rw [imageMeasure_apply V f hf MeasurableSet.univ, preimage_univ,
    setLIntegral_univ]

def image (f : E → E) (hfin : IsLocallyFiniteMeasure (V.imageMeasure f))
    (hrect : IsRectifiableMeasure n (V.imageMeasure f)) :
    RectifiableVarifold (E := E) n :=
  ⟨V.imageMeasure f, hfin, hrect⟩

theorem image_mass (f : E → E) (hf : Measurable f)
    (hfin : IsLocallyFiniteMeasure (V.imageMeasure f))
    (hrect : IsRectifiableMeasure n (V.imageMeasure f)) :
    (V.image f hfin hrect).mass =
      ∫⁻ p, ENNReal.ofReal (tangentialJacobian f p) ∂V.toMeasure := by
  rw [mass_eq_toMeasure_univ, image, imageMeasure_mass V f hf]

end RectifiableVarifold

end

end

end DifferentialGeometry.Analysis.GeometricMeasure.Varifold
