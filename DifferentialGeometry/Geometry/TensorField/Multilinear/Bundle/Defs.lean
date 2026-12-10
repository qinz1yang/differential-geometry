/-
Authors: Jack McCarthy
Modified by: Ziyang Qin
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Data.Bundle
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import DifferentialGeometry.Analysis.Multilinear.Composition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

open Bundle Set

section defs
variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (s : ℕ)
variable {B : Type*}

@[reducible]
protected def Bundle.continuousMultilinearMap (_F : Type*) (E : B → Type*)
    [Π x, AddCommMonoid (E x)] [Π x, Module 𝕜 (E x)] [Π x, TopologicalSpace (E x)]
    (x : B) : Type _ :=
  let _ := _F
  ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜

variable (F : Type*) (E : B → Type*) [Π x, AddCommMonoid (E x)] [Π x, Module 𝕜 (E x)]
variable [Π x, TopologicalSpace (E x)]

instance Bundle.continuousMultilinearMap.instAddCommMonoid (x : B) :
    AddCommMonoid (Bundle.continuousMultilinearMap 𝕜 s F E x) := by
  dsimp [Bundle.continuousMultilinearMap]; infer_instance

instance Bundle.continuousMultilinearMap.instModule (x : B) :
    Module 𝕜 (Bundle.continuousMultilinearMap 𝕜 s F E x) :=
  inferInstanceAs (Module 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜))

end defs

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (s : ℕ)
variable {B : Type*} [TopologicalSpace B]
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (E : B → Type*) [Π x, AddCommMonoid (E x)] [Π x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]

local notation "MLF" => ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜

variable {F E}
variable (e e' : Trivialization F (π F E))

namespace Pretrivialization

variable [e.IsLinear 𝕜] [e'.IsLinear 𝕜]

def continuousMultilinearMapCoordChange (b : B) : MLF →L[𝕜] MLF :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin s => e'.coordChangeL 𝕜 e b)

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E]

theorem continuousOn_continuousMultilinearMapCoordChange
    [VectorBundle 𝕜 F E] [MemTrivializationAtlas e] [MemTrivializationAtlas e'] :
    ContinuousOn (continuousMultilinearMapCoordChange 𝕜 s e e')
      (e.baseSet ∩ e'.baseSet) := by
  have hg : ContinuousOn (fun b => (e'.coordChangeL 𝕜 e b : F →L[𝕜] F))
      (e.baseSet ∩ e'.baseSet) := by
    rw [inter_comm]
    exact continuousOn_coordChange 𝕜 e' e
  have hcomp : Continuous (fun (L : F →L[𝕜] F) =>
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin s => L) : MLF →L[𝕜] MLF)) := by
    have h_bound := (ContinuousMultilinearMap.compContinuousLinearMapMultilinear 𝕜
      (fun _ : Fin s => F) (fun _ : Fin s => F) 𝕜 :
      MultilinearMap (RingHom.id 𝕜) (fun _ : Fin s => F →L[𝕜] F)
        (MLF →L[𝕜] MLF)).continuous_of_bound 1
      (fun f => by simp only [one_mul]; exact
        ContinuousMultilinearMap.norm_compContinuousLinearMapL_le (G := 𝕜) f)
    exact h_bound.comp (continuous_pi fun _ => continuous_id)
  exact hcomp.comp_continuousOn hg

def continuousMultilinearMap : Pretrivialization MLF
    (π MLF (Bundle.continuousMultilinearMap 𝕜 s F E)) where
  toFun p := ⟨p.1, p.2.compContinuousLinearMap (fun _ => e.symmL 𝕜 p.1)⟩
  invFun p := ⟨p.1, p.2.compContinuousLinearMap (fun _ => e.continuousLinearMapAt 𝕜 p.1)⟩
  source := (Bundle.TotalSpace.proj) ⁻¹' e.baseSet
  target := e.baseSet ×ˢ Set.univ
  map_source' _ h := ⟨h, Set.mem_univ _⟩
  map_target' _ h := h.1
  left_inv' := fun ⟨x, L⟩ h ↦ by
    rw [TotalSpace.mk_inj]
    dsimp [Bundle.continuousMultilinearMap]
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact e.symmₗ_linearMapAt h (v i)
  right_inv' := fun ⟨x, f⟩ ⟨hx, _⟩ ↦ by
    ext v
    · rfl
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact e.linearMapAt_symmₗ hx (v i)
  open_target := e.open_baseSet.prod isOpen_univ
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

instance continuousMultilinearMap.isLinear :
    (Pretrivialization.continuousMultilinearMap 𝕜 s e).IsLinear 𝕜 where
  linear _ _ :=
  { map_add := fun _ _ ↦ rfl
    map_smul := fun _ _ ↦ by ext; rfl }

theorem continuousMultilinearMap_apply
    (p : TotalSpace MLF (Bundle.continuousMultilinearMap 𝕜 s F E)) :
    (continuousMultilinearMap 𝕜 s e) p =
    ⟨p.1, p.2.compContinuousLinearMap (fun _ => e.symmL 𝕜 p.1)⟩ :=
  rfl

theorem continuousMultilinearMap_symm_apply (p : B × MLF) :
    (continuousMultilinearMap 𝕜 s e).toPartialEquiv.symm p =
    ⟨p.1, p.2.compContinuousLinearMap (fun _ => e.continuousLinearMapAt 𝕜 p.1)⟩ :=
  rfl

@[simp] theorem baseSet_continuousMultilinearMap :
    (Pretrivialization.continuousMultilinearMap 𝕜 s e).baseSet = e.baseSet :=
  rfl

theorem continuousMultilinearMap_symm_apply_of_mem {b : B} (hb : b ∈ e.baseSet) (L : MLF) :
    (continuousMultilinearMap 𝕜 s e).symm b L =
    L.compContinuousLinearMap (fun _ => e.continuousLinearMapAt 𝕜 b) := by
  rw [Bundle.Pretrivialization.symm_apply]
  · rfl
  exact hb

theorem continuousMultilinearMapCoordChange_apply (b : B)
    (hb : b ∈ e.baseSet ∩ e'.baseSet) (L : MLF) :
    continuousMultilinearMapCoordChange 𝕜 s e e' b L =
    (continuousMultilinearMap 𝕜 s e'
      (TotalSpace.mk b ((continuousMultilinearMap 𝕜 s e).symm b L))).2 := by
  ext v
  simp only [continuousMultilinearMapCoordChange,
    ContinuousMultilinearMap.compContinuousLinearMapL_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    continuousMultilinearMap_apply, continuousMultilinearMap_symm_apply_of_mem _ _ _ hb.1]
  congr 1; funext i
  erw [Trivialization.coordChangeL_apply (R := 𝕜) e' e ⟨hb.2, hb.1⟩]
  have hs : e'.symmL 𝕜 b (v i) = e'.symm b (v i) := by
    simp [Trivialization.symmL, hb.2]
  rw [hs]
  exact (e.continuousLinearMapAt_apply_of_mem (R := 𝕜) hb.1 _).symm

end Pretrivialization

open Pretrivialization
variable (F E)
variable [Π x : B, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

instance (x : B) : TopologicalSpace (Bundle.continuousMultilinearMap 𝕜 s F E x) :=
  TopologicalSpace.induced
    ((Pretrivialization.continuousMultilinearMap 𝕜 s
      (trivializationAt F E x)) ∘ TotalSpace.mk' MLF x)
    inferInstance

def _root_.Bundle.continuousMultilinearMap.vectorPrebundle :
    VectorPrebundle 𝕜 MLF (Bundle.continuousMultilinearMap 𝕜 s F E) where
  pretrivializationAtlas :=
    {e' | ∃ (e : Trivialization F (π F E)) (_ : MemTrivializationAtlas e),
      e' = Pretrivialization.continuousMultilinearMap 𝕜 s e}
  pretrivialization_linear' := by
    rintro _ ⟨e, he, rfl⟩
    have := he
    exact Pretrivialization.continuousMultilinearMap.isLinear 𝕜 s e
  pretrivializationAt x := Pretrivialization.continuousMultilinearMap 𝕜 s
    (trivializationAt F E x)
  mem_base_pretrivializationAt x := mem_baseSet_trivializationAt F E x
  pretrivialization_mem_atlas x :=
    ⟨trivializationAt F E x, inferInstance, rfl⟩
  exists_coordChange := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    have := he; have := he'
    exact ⟨continuousMultilinearMapCoordChange 𝕜 s e e',
      continuousOn_continuousMultilinearMapCoordChange 𝕜 s e e',
      continuousMultilinearMapCoordChange_apply 𝕜 s e e'⟩
  totalSpaceMk_isInducing x := ⟨rfl⟩

instance Bundle.continuousMultilinearMap.topologicalSpaceTotalSpace :
    TopologicalSpace (TotalSpace MLF (Bundle.continuousMultilinearMap 𝕜 s F E)) :=
  (Bundle.continuousMultilinearMap.vectorPrebundle 𝕜 s F E).totalSpaceTopology

instance _root_.Bundle.continuousMultilinearMap.fiberBundle :
    FiberBundle MLF (Bundle.continuousMultilinearMap 𝕜 s F E) :=
  (Bundle.continuousMultilinearMap.vectorPrebundle 𝕜 s F E).toFiberBundle

instance _root_.Bundle.continuousMultilinearMap.vectorBundle :
    VectorBundle 𝕜 MLF (Bundle.continuousMultilinearMap 𝕜 s F E) :=
  (Bundle.continuousMultilinearMap.vectorPrebundle 𝕜 s F E).toVectorBundle

variable [he : MemTrivializationAtlas e] {F E}

def Bundle.Trivialization.continuousMultilinearMap :
    Trivialization MLF (π MLF (Bundle.continuousMultilinearMap 𝕜 s F E)) :=
  VectorPrebundle.trivializationOfMemPretrivializationAtlas _ ⟨e, he, rfl⟩

instance _root_.Bundle.continuousMultilinearMap.memTrivializationAtlas :
    MemTrivializationAtlas (e.continuousMultilinearMap 𝕜 s :
    Trivialization MLF (π MLF (Bundle.continuousMultilinearMap 𝕜 s F E))) where
  out := ⟨_, ⟨e, inferInstance, rfl⟩, rfl⟩

@[simp] theorem Bundle.Trivialization.baseSet_continuousMultilinearMap :
    (e.continuousMultilinearMap 𝕜 s).baseSet = e.baseSet :=
  rfl

theorem Bundle.Trivialization.continuousMultilinearMap_apply
    (p : TotalSpace MLF (Bundle.continuousMultilinearMap 𝕜 s F E)) :
    e.continuousMultilinearMap 𝕜 s p =
    ⟨p.1, p.2.compContinuousLinearMap (fun _ => e.symmL 𝕜 p.1)⟩ :=
  rfl

end

section smooth

open scoped Bundle Manifold

open Bundle Set Pretrivialization

variable {𝕜 B F : Type*} {E : B → Type*} (s : ℕ)
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB]
  (IB : ModelWithCorners 𝕜 EB HB)
  [TopologicalSpace B] [ChartedSpace HB B]
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (Bundle.TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  {e e' : Trivialization F (π F E)}
  [FiniteDimensional 𝕜 F]
  (n : WithTop ℕ∞)

local notation "MLF" => ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem contMDiffOn_continuousMultilinearMapCoordChange
    [ContMDiffVectorBundle n F E IB]
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] :
    ContMDiffOn IB 𝓘(𝕜, MLF →L[𝕜] MLF) n
      (continuousMultilinearMapCoordChange 𝕜 s e e')
      (e.baseSet ∩ e'.baseSet) := by
  have h_coord : ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n (fun b => (e'.coordChangeL 𝕜 e b : F →L[𝕜] F))
      (e'.baseSet ∩ e.baseSet) :=
    contMDiffOn_coordChangeL (IB := IB) e' e
  have h_diag : ContMDiff 𝓘(𝕜, F →L[𝕜] F) 𝓘(𝕜, MLF →L[𝕜] MLF) n
      (fun L : F →L[𝕜] F =>
        (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin s => L) :
          MLF →L[𝕜] MLF)) := by
    rw [contMDiff_iff_contDiff]
    exact ContinuousMultilinearMap.compContinuousLinearMapL_diag_contDiff.of_le le_top
  exact h_diag.comp_contMDiffOn (h_coord.mono (by rw [Set.inter_comm]))

variable [ContMDiffVectorBundle n F E IB]

instance Bundle.continuousMultilinearMap.vectorPrebundle.isSmooth :
    (Bundle.continuousMultilinearMap.vectorPrebundle 𝕜 s F E).IsContMDiff IB n where
  exists_contMDiffCoordChange := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    have := he; have := he'
    refine ⟨continuousMultilinearMapCoordChange 𝕜 s e e',
      contMDiffOn_continuousMultilinearMapCoordChange s IB n, ?_⟩
    rintro b hb v
    exact continuousMultilinearMapCoordChange_apply 𝕜 s e e' b hb v

instance SmoothVectorBundle.continuousMultilinearMap :
    ContMDiffVectorBundle n MLF (Bundle.continuousMultilinearMap 𝕜 s F E) IB :=
  (Bundle.continuousMultilinearMap.vectorPrebundle 𝕜 s F E).contMDiffVectorBundle IB

end smooth

namespace DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle

noncomputable section

open _root_.Bundle Set

open scoped Manifold Topology _root_.Bundle ContDiff BigOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

local notation "MLF" s => ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜

noncomputable instance multilinearMap_finiteDimensional (s : ℕ) :
    FiniteDimensional 𝕜 (MultilinearMap (RingHom.id 𝕜) (fun _ : Fin s => F) 𝕜) := by
  have : Module.Finite 𝕜 F := inferInstance
  have : Module.Free 𝕜 F := inferInstance
  have : Module.Finite 𝕜 𝕜 := inferInstance
  have : Module.Free 𝕜 𝕜 := inferInstance
  infer_instance

noncomputable instance continuousMultilinearMap_finiteDimensional (s : ℕ) :
    FiniteDimensional 𝕜 (MLF s) := by
  have : FiniteDimensional 𝕜 (MultilinearMap (RingHom.id 𝕜) (fun _ : Fin s => F) 𝕜) :=
    multilinearMap_finiteDimensional s
  exact FiniteDimensional.of_injective
    ContinuousMultilinearMap.toMultilinearMapLinear
    ContinuousMultilinearMap.toMultilinearMap_injective

theorem finrank_continuousMultilinearMap (s : ℕ) :
    Module.finrank 𝕜 (MLF s) = (Module.finrank 𝕜 F) ^ s := by
  induction s with
  | zero =>
    have e := continuousMultilinearCurryFin0 𝕜 F 𝕜
    rw [e.toLinearEquiv.finrank_eq]
    simp [pow_zero, Module.finrank_self]
  | succ s ih =>
    have e := continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (s + 1) => F) 𝕜
    rw [e.toLinearEquiv.finrank_eq]
    have : FiniteDimensional 𝕜 (MLF s) := continuousMultilinearMap_finiteDimensional s
    have : Module.Free 𝕜 F := inferInstance
    have : Module.Free 𝕜 (MLF s) := inferInstance
    have e2 : (F →L[𝕜] MLF s) ≃ₗ[𝕜] (F →ₗ[𝕜] MLF s) := LinearMap.toContinuousLinearMap.symm
    rw [e2.finrank_eq, Module.finrank_linearMap 𝕜 𝕜, ih]
    ring

noncomputable def continuousMultilinearMapBasisElem {d : ℕ} (b : Module.Basis (Fin d) 𝕜 F)
    (s : ℕ) (σ : Fin s → Fin d) : MLF s :=
  (ContinuousMultilinearMap.mkPiRing 𝕜 (Fin s) (1 : 𝕜)).compContinuousLinearMap
    (fun j => LinearMap.toContinuousLinearMap (b.coord (σ j)))

theorem continuousMultilinearMap_basisElem_apply {d : ℕ} (b : Module.Basis (Fin d) 𝕜 F) (s : ℕ)
    (σ σ' : Fin s → Fin d) :
    continuousMultilinearMapBasisElem b s σ (fun j => b (σ' j)) =
    if σ = σ' then 1 else 0 := by
  simp_rw [continuousMultilinearMapBasisElem,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : σ = σ'
  · subst h; simp
  · simp only [h, ite_false]
    have ⟨j, hj⟩ : ∃ j, σ j ≠ σ' j := by contrapose! h; exact funext h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right (Ne.symm hj))

theorem continuousMultilinearMap_basisElem_linearIndependent {d : ℕ}
    (b : Module.Basis (Fin d) 𝕜 F) (s : ℕ) :
    LinearIndependent 𝕜 (continuousMultilinearMapBasisElem b s) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc σ'
  have h1 : (∑ σ : Fin s → Fin d, c σ • continuousMultilinearMapBasisElem b s σ)
      (fun j => b (σ' j)) = 0 := by rw [hc]; rfl
  simp only [sum_apply, smul_apply,
    continuousMultilinearMap_basisElem_apply] at h1
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  rwa [smul_eq_mul, mul_one] at h1

noncomputable def continuousMultilinearMapBasis {d : ℕ} (b : Module.Basis (Fin d) 𝕜 F)
    (s : ℕ) : Module.Basis (Fin s → Fin d) 𝕜 (MLF s) :=
  Module.Basis.mk (continuousMultilinearMap_basisElem_linearIndependent b s)
    ((continuousMultilinearMap_basisElem_linearIndependent b s).span_eq_top_of_card_eq_finrank'
      (by
        have hd : Module.finrank 𝕜 F = d := by
          rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          finrank_continuousMultilinearMap, hd])).ge

theorem continuousMultilinearMap_basis_repr {d : ℕ} (b : Module.Basis (Fin d) 𝕜 F)
    (s : ℕ) (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) (σ : Fin s → Fin d) :
    (continuousMultilinearMapBasis b s).repr f σ = f (fun j => b (σ j)) := by
  have hbasis : ∀ ρ, (continuousMultilinearMapBasis b s) ρ =
      continuousMultilinearMapBasisElem b s ρ :=
    fun ρ => congr_fun (Module.Basis.coe_mk
      (continuousMultilinearMap_basisElem_linearIndependent b s) _) ρ
  conv_rhs => rw [← (continuousMultilinearMapBasis b s).sum_repr f]
  simp only [sum_apply, smul_apply,
    smul_eq_mul, hbasis, continuousMultilinearMap_basisElem_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

section smooth

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  (E : B → Type*) [Π x, AddCommMonoid (E x)] [Π x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [Π x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  (n : WithTop ℕ∞) [ContMDiffVectorBundle n F E IB]

omit [ContMDiffVectorBundle n F E IB] in
theorem contMDiff_multilinearSection_iff_coord {d : ℕ}
    (b : Module.Basis (Fin d) 𝕜 F) {s : ℕ}
    (f : ∀ x : B, _root_.Bundle.continuousMultilinearMap 𝕜 s F E x) :
    ContMDiff IB (IB.prod 𝓘(𝕜, MLF s)) n
      (fun x => TotalSpace.mk' (MLF s) x (f x)) ↔
    ∀ σ : Fin s → Fin d, ∀ x₀ : B,
      ContMDiffAt IB 𝓘(𝕜, 𝕜) n
        (fun x => (continuousMultilinearMapBasis b s).repr
          (trivializationAt (MLF s)
            (_root_.Bundle.continuousMultilinearMap 𝕜 s F E) x₀ ⟨x, f x⟩).2 σ) x₀ := by
  set Bb := continuousMultilinearMapBasis b s
  constructor
  · intro hf σ x₀
    have hsec := (contMDiffAt_section_iff x₀).mp hf.contMDiffAt
    exact (LinearMap.toContinuousLinearMap (Bb.coord σ)).contMDiffAt.comp x₀ hsec
  · intro hcoord x₀
    rw [contMDiffAt_section_iff]
    let g := fun x => (trivializationAt (MLF s)
        (_root_.Bundle.continuousMultilinearMap 𝕜 s F E) x₀ ⟨x, f x⟩).2
    change ContMDiffAt IB 𝓘(𝕜, MLF s) n g x₀
    rw [show g = fun x => Bb.equivFun.symm (Bb.equivFun (g x)) from
        funext fun x => (Bb.equivFun.symm_apply_apply (g x)).symm]
    exact (Bb.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt).comp x₀
      (contMDiffAt_pi_module_iff.mpr fun σ => hcoord σ x₀)

end smooth

end

end DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle


noncomputable section

open Bundle Set

open scoped Manifold Topology Bundle ContDiff BigOperators

namespace Bundle.continuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {B : Type*} [TopologicalSpace B]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
variable [TopologicalSpace (TotalSpace F E)]
variable [FiberBundle F E] [VectorBundle 𝕜 F E]
variable {s : ℕ}

instance instFunLike (s : ℕ) (x : B) :
    FunLike (Bundle.continuousMultilinearMap 𝕜 s F E x) (Fin s → E x) 𝕜 :=
  ContinuousMultilinearMap.funLike

theorem topology_eq (s : ℕ) (x : B) :
    (inferInstance : TopologicalSpace (Bundle.continuousMultilinearMap 𝕜 s F E x)) =
    (inferInstanceAs (TopologicalSpace
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜))) := by
  change instTopologicalSpaceContinuousMultilinearMap 𝕜 s F E x = _
  simp only [instTopologicalSpaceContinuousMultilinearMap]
  set e := trivializationAt F E x
  set g : ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜 →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜 :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => e.symmL 𝕜 x) with hg_def
  have hfactor : (↑(Pretrivialization.continuousMultilinearMap 𝕜 s e) ∘
      TotalSpace.mk' _ x) = Prod.mk x ∘ g := by funext; rfl
  rw [hfactor, ← induced_compose, (isInducing_prodMkRight x).eq_induced.symm]
  set g' := ContinuousMultilinearMap.compContinuousLinearMapL (F := 𝕜)
    (E₁ := fun _ : Fin s => F) (E := fun _ : Fin s => E x)
    (fun _ => e.continuousLinearMapAt 𝕜 x) with hg'_def
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F E x
  have hleft : Function.LeftInverse g' g := by
    intro L
    apply ContinuousMultilinearMap.ext
    intro v
    dsimp [g, g']
    apply congrArg L
    funext i
    exact e.symmₗ_linearMapAt hx (v i)
  have hright : Function.RightInverse g' g := by
    intro M
    apply ContinuousMultilinearMap.ext
    intro v
    dsimp [g, g']
    apply congrArg M
    funext i
    exact e.linearMapAt_symmₗ hx (v i)
  exact (Homeomorph.mk ⟨g, g', hleft, hright⟩
    g.continuous g'.continuous).isInducing.eq_induced.symm

instance instNormedAddCommGroup (s : ℕ) (x : B) :
    NormedAddCommGroup (Bundle.continuousMultilinearMap 𝕜 s F E x) := by
  delta Bundle.continuousMultilinearMap; infer_instance

instance instNormedSpace (s : ℕ) (x : B) :
    NormedSpace 𝕜 (Bundle.continuousMultilinearMap 𝕜 s F E x) := by
  delta Bundle.continuousMultilinearMap; exact ContinuousMultilinearMap.normedSpace

instance instT2Space (s : ℕ) (x : B) :
    @T2Space (Bundle.continuousMultilinearMap 𝕜 s F E x) inferInstance :=
  (topology_eq (𝕜 := 𝕜) (F := F) (E := E) s x).symm ▸
    inferInstanceAs (@T2Space (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜) _)

instance instIsTopologicalAddGroup (s : ℕ) (x : B) :
    @IsTopologicalAddGroup (Bundle.continuousMultilinearMap 𝕜 s F E x) inferInstance _ :=
  (topology_eq (𝕜 := 𝕜) (F := F) (E := E) s x).symm ▸
    inferInstanceAs (@IsTopologicalAddGroup
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜) _ _)

instance instContinuousSMul (s : ℕ) (x : B) :
    @ContinuousSMul 𝕜 (Bundle.continuousMultilinearMap 𝕜 s F E x) _ _ inferInstance :=
  (topology_eq (𝕜 := 𝕜) (F := F) (E := E) s x).symm ▸
    inferInstanceAs (@ContinuousSMul 𝕜
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜) _ _ _)

def continuousLinearEquivAt (s : ℕ) (x : B) :
    Bundle.continuousMultilinearMap 𝕜 s F E x ≃L[𝕜]
    ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜 where
  toFun := ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ => (trivializationAt F E x).symmL 𝕜 x)
  invFun := ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ => (trivializationAt F E x).continuousLinearMapAt 𝕜 x)
  left_inv L := ContinuousMultilinearMap.ext fun v => by
    dsimp [ContinuousMultilinearMap.compContinuousLinearMapL]
    congr 1; funext i
    exact (trivializationAt F E x).symmₗ_linearMapAt
      (mem_baseSet_trivializationAt F E x) (v i)
  right_inv M := ContinuousMultilinearMap.ext fun v => by
    dsimp [ContinuousMultilinearMap.compContinuousLinearMapL]
    congr 1; funext i
    exact (trivializationAt F E x).linearMapAt_symmₗ
      (mem_baseSet_trivializationAt F E x) (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by
    change @Continuous (Bundle.continuousMultilinearMap 𝕜 s F E x)
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (instTopologicalSpaceContinuousMultilinearMap 𝕜 s F E x)
      ContinuousMultilinearMap.instTopologicalSpace _
    rw [show instTopologicalSpaceContinuousMultilinearMap 𝕜 s F E x =
      ContinuousMultilinearMap.instTopologicalSpace from topology_eq s x]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ => (trivializationAt F E x).symmL 𝕜 x)).continuous
  continuous_invFun := by
    change @Continuous (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
      (Bundle.continuousMultilinearMap 𝕜 s F E x)
      ContinuousMultilinearMap.instTopologicalSpace
      (instTopologicalSpaceContinuousMultilinearMap 𝕜 s F E x) _
    rw [show instTopologicalSpaceContinuousMultilinearMap 𝕜 s F E x =
      ContinuousMultilinearMap.instTopologicalSpace from topology_eq s x]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ => (trivializationAt F E x).continuousLinearMapAt 𝕜 x)).continuous

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E] in
@[ext]
theorem ext {s : ℕ} {x : B}
    {T₁ T₂ : Bundle.continuousMultilinearMap 𝕜 s F E x}
    (h : ∀ m, T₁ m = T₂ m) : T₁ = T₂ :=
  ContinuousMultilinearMap.ext h

theorem triv_zero_apply_eq (x₀ x : B)
    (T : Bundle.continuousMultilinearMap 𝕜 0 F E x)
    (w : Fin 0 → F) :
    (trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin 0 => F) 𝕜)
      (Bundle.continuousMultilinearMap 𝕜 0 F E) x₀ ⟨x, T⟩).2 w = T Fin.elim0 := by
  change T (fun i : Fin 0 => (trivializationAt F E x₀).symmL 𝕜 x (w i)) = T Fin.elim0
  exact congrArg T (Subsingleton.elim _ _)

theorem triv_zero_symmL_apply_elim0 (x₀ x : B)
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (ω₀ : ContinuousMultilinearMap 𝕜 (fun _ : Fin 0 => F) 𝕜) :
    ((trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin 0 => F) 𝕜)
        (Bundle.continuousMultilinearMap 𝕜 0 F E) x₀).symmL 𝕜 x ω₀ :
        Bundle.continuousMultilinearMap 𝕜 0 F E x) Fin.elim0 = ω₀ 0 := by
  set e := trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin 0 => F) 𝕜)
    (Bundle.continuousMultilinearMap 𝕜 0 F E) x₀ with he_def
  have hbase : x ∈ e.baseSet := hx
  have hsymmL : (e.symmL 𝕜 x ω₀ : Bundle.continuousMultilinearMap 𝕜 0 F E x) =
      e.symm x ω₀ := by
    exact e.symmL_apply hbase ω₀
  rw [hsymmL]
  have h1 := triv_zero_apply_eq (F := F) (E := E) x₀ x (e.symm x ω₀) 0
  have h2 : (e ⟨x, e.symm x ω₀⟩ : B × _) = (x, ω₀) :=
    e.apply_mk_symm hbase ω₀
  rw [show (e ⟨x, e.symm x ω₀⟩ : B × _).2 = ω₀ from congrArg Prod.snd h2] at h1
  exact h1.symm

theorem triv_symmL_eq_compContinuousLinearMap {s : ℕ} (x₀ x : B)
    (hx : x ∈ (trivializationAt F E x₀).baseSet)
    (T : ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :
    ((trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
        (Bundle.continuousMultilinearMap 𝕜 s F E) x₀).symmL 𝕜 x T :
        Bundle.continuousMultilinearMap 𝕜 s F E x) =
      T.compContinuousLinearMap
        (fun _ : Fin s => (trivializationAt F E x₀).continuousLinearMapAt 𝕜 x) := by
  set e := trivializationAt (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    (Bundle.continuousMultilinearMap 𝕜 s F E) x₀ with he_def
  have hbase : x ∈ e.baseSet := hx
  have hsymmL : (e.symmL 𝕜 x T : Bundle.continuousMultilinearMap 𝕜 s F E x) =
      e.symm x T := by
    exact e.symmL_apply hbase T
  rw [hsymmL]
  apply Bundle.continuousMultilinearMap.ext
  intro v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h_fwd : ∀ (M : Bundle.continuousMultilinearMap 𝕜 s F E x)
      (w : Fin s → F),
      (e ⟨x, M⟩).2 w = M (fun i => (trivializationAt F E x₀).symmL 𝕜 x (w i)) := by
    intro M w; rfl
  have h_rt : (e ⟨x, e.symm x T⟩ : B × _) = (x, T) :=
    e.apply_mk_symm hbase T
  have h_snd : (e ⟨x, e.symm x T⟩ : B × _).2 = T := congrArg Prod.snd h_rt
  have h_apply := h_fwd (e.symm x T)
    (fun i => (trivializationAt F E x₀).continuousLinearMapAt 𝕜 x (v i))
  rw [h_snd] at h_apply
  conv_rhs at h_apply =>
    arg 2; ext i
    rw [(trivializationAt F E x₀).symmL_continuousLinearMapAt hx (v i)]
  exact h_apply.symm

def toModel {s : ℕ} {x : B}
    (T : Bundle.continuousMultilinearMap 𝕜 s F E x) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜 :=
  continuousLinearEquivAt (F := F) (E := E) s x T

def toModelL (s : ℕ) (x : B) :
    Bundle.continuousMultilinearMap 𝕜 s F E x →L[𝕜]
    ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜 :=
  (continuousLinearEquivAt (F := F) (E := E) s x).toContinuousLinearMap

def ofModel {s : ℕ} {x : B}
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :
    Bundle.continuousMultilinearMap 𝕜 s F E x :=
  (continuousLinearEquivAt (F := F) (E := E) s x).symm f

@[simp]
theorem toModelL_apply {s : ℕ} {x : B}
    (T : Bundle.continuousMultilinearMap 𝕜 s F E x) :
    toModelL (F := F) (E := E) s x T = toModel T := rfl

@[simp]
theorem toModel_smul {s : ℕ} {x : B}
    (c : 𝕜) (T : Bundle.continuousMultilinearMap 𝕜 s F E x) :
    toModel (F := F) (E := E) (c • T) = c • toModel T :=
  map_smul (continuousLinearEquivAt (F := F) (E := E) s x) c T

@[simp]
theorem toModel_zero {s : ℕ} {x : B} :
    toModel (F := F) (E := E)
      (0 : Bundle.continuousMultilinearMap 𝕜 s F E x) = 0 :=
  map_zero (continuousLinearEquivAt (F := F) (E := E) s x)

@[simp]
theorem toModel_neg {s : ℕ} {x : B}
    (T : Bundle.continuousMultilinearMap 𝕜 s F E x) :
    toModel (F := F) (E := E) (-T) = -toModel T :=
  map_neg (continuousLinearEquivAt (F := F) (E := E) s x) T

@[simp]
theorem ofModel_toModel {s : ℕ} {x : B}
    (T : Bundle.continuousMultilinearMap 𝕜 s F E x) :
    ofModel (F := F) (E := E) (toModel T) = T :=
  (continuousLinearEquivAt (F := F) (E := E) s x).symm_apply_apply T

@[simp]
theorem toModel_ofModel {s : ℕ} {x : B}
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :
    toModel (F := F) (E := E) (ofModel (x := x) f) = f :=
  (continuousLinearEquivAt (F := F) (E := E) s x).apply_symm_apply f

theorem toModel_continuous {s : ℕ} {x : B} :
    Continuous
      (fun T : Bundle.continuousMultilinearMap 𝕜 s F E x =>
        toModel (F := F) (E := E) T) :=
  (continuousLinearEquivAt (F := F) (E := E) s x).continuous_toFun

theorem toModel_injective {s : ℕ} {x : B} :
    Function.Injective
      (fun T : Bundle.continuousMultilinearMap 𝕜 s F E x =>
        toModel (F := F) (E := E) T) :=
  (continuousLinearEquivAt (F := F) (E := E) s x).injective

theorem toModel_surjective {s : ℕ} {x : B} :
    Function.Surjective
      (fun T : Bundle.continuousMultilinearMap 𝕜 s F E x =>
        toModel (F := F) (E := E) T) :=
  (continuousLinearEquivAt (F := F) (E := E) s x).surjective

theorem toModel_bijective {s : ℕ} {x : B} :
    Function.Bijective
      (fun T : Bundle.continuousMultilinearMap 𝕜 s F E x =>
        toModel (F := F) (E := E) T) :=
  (continuousLinearEquivAt (F := F) (E := E) s x).bijective

def fiberContinuousLinearEquiv (s : ℕ) (x : B) :
    Bundle.continuousMultilinearMap 𝕜 s F E x ≃L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜 where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by
    change @Continuous (Bundle.continuousMultilinearMap 𝕜 s F E x)
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜)
      (instTopologicalSpaceContinuousMultilinearMap 𝕜 s F E x)
      ContinuousMultilinearMap.instTopologicalSpace id
    rw [show instTopologicalSpaceContinuousMultilinearMap 𝕜 s F E x =
      ContinuousMultilinearMap.instTopologicalSpace from
        topology_eq (𝕜 := 𝕜) (F := F) (E := E) s x]
    exact @continuous_id _ ContinuousMultilinearMap.instTopologicalSpace
  continuous_invFun := by
    change @Continuous (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E x) 𝕜)
      (Bundle.continuousMultilinearMap 𝕜 s F E x)
      ContinuousMultilinearMap.instTopologicalSpace
      (instTopologicalSpaceContinuousMultilinearMap 𝕜 s F E x) id
    rw [show instTopologicalSpaceContinuousMultilinearMap 𝕜 s F E x =
      ContinuousMultilinearMap.instTopologicalSpace from
        topology_eq (𝕜 := 𝕜) (F := F) (E := E) s x]
    exact @continuous_id _ ContinuousMultilinearMap.instTopologicalSpace

def curryFin0Equiv (x : B) :
    Bundle.continuousMultilinearMap 𝕜 0 F E x ≃L[𝕜] 𝕜 :=
  (fiberContinuousLinearEquiv (F := F) 0 x).trans
    (continuousMultilinearCurryFin0 𝕜 (E x) 𝕜)

@[simp] theorem curryFin0Equiv_apply (x : B)
    (T : Bundle.continuousMultilinearMap 𝕜 0 F E x) :
    curryFin0Equiv (𝕜 := 𝕜) (F := F) (E := E) x T = T Fin.elim0 := by
  change T 0 = T Fin.elim0
  exact congrArg T (Subsingleton.elim _ _)

@[simp] theorem curryFin0Equiv_symm_apply (x : B) (c : 𝕜) (v : Fin 0 → E x) :
    (curryFin0Equiv (𝕜 := 𝕜) (F := F) (E := E) x).symm c v = c := rfl

def curryLeftEquiv (s : ℕ) (x : B) :
    Bundle.continuousMultilinearMap 𝕜 (s + 1) F E x ≃L[𝕜]
      (E x →L[𝕜] Bundle.continuousMultilinearMap 𝕜 s F E x) :=
  (fiberContinuousLinearEquiv (F := F) (s + 1) x).trans
    ((continuousMultilinearCurryLeftEquiv 𝕜
      (fun _ : Fin (s + 1) => E x) 𝕜).toContinuousLinearEquiv.trans
      ((ContinuousLinearEquiv.refl 𝕜 (E x)).arrowCongr
        (fiberContinuousLinearEquiv (F := F) s x).symm))

@[simp] theorem curryLeftEquiv_apply (s : ℕ) (x : B)
    (T : Bundle.continuousMultilinearMap 𝕜 (s + 1) F E x)
    (v : E x) (w : Fin s → E x) :
    curryLeftEquiv (𝕜 := 𝕜) (F := F) (E := E) s x T v w = T (Fin.cons v w) := rfl

@[simp] theorem curryLeftEquiv_symm_apply (s : ℕ) (x : B)
    (A : E x →L[𝕜] Bundle.continuousMultilinearMap 𝕜 s F E x)
    (v : Fin (s + 1) → E x) :
    (curryLeftEquiv (𝕜 := 𝕜) (F := F) (E := E) s x).symm A v = A (v 0) (Fin.tail v) := rfl

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

noncomputable instance instFiniteDimensional (s : ℕ) (x : B) :
    FiniteDimensional 𝕜 (Bundle.continuousMultilinearMap 𝕜 s F E x) := by
  have : FiniteDimensional 𝕜 (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜) :=
    DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.continuousMultilinearMap_finiteDimensional s
  exact (continuousLinearEquivAt (F := F) (E := E) s x).symm.toLinearEquiv.finiteDimensional

@[simp]
theorem finrank_eq (s : ℕ) (x : B) :
    Module.finrank 𝕜 (Bundle.continuousMultilinearMap 𝕜 s F E x) =
    (Module.finrank 𝕜 F) ^ s := by
  rw [(continuousLinearEquivAt (F := F) (E := E) s x).toLinearEquiv.finrank_eq,
      DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.finrank_continuousMultilinearMap s]

end Bundle.continuousMultilinearMap

end


noncomputable section
namespace DifferentialGeometry

open Bundle Set

open scoped Manifold Topology Bundle ContDiff BigOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
variable {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
variable {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

local notation "MLF" s => ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜

abbrev MultilinearSection
    (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners 𝕜 EB HB)
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle 𝕜 F E]
    (n : WithTop ℕ∞) (s : ℕ) :=
  ContMDiffSection IB
    (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
    n
    (fun x => Bundle.continuousMultilinearMap 𝕜 s F E x)

namespace MultilinearSection

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
variable (n : WithTop ℕ∞) [ContMDiffVectorBundle n F E IB]

def smulByFun {s : ℕ}
    (φ : B → 𝕜) (hφ : ContMDiff IB 𝓘(𝕜) n φ)
    (α : MultilinearSection 𝕜 F IB E n s) :
    MultilinearSection 𝕜 F IB E n s :=
  ⟨fun x => φ x • α x, hφ.smul_section α.contMDiff⟩

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle n F E IB] in
@[simp]
theorem smulByFun_apply {s : ℕ}
    (φ : B → 𝕜) (hφ : ContMDiff IB 𝓘(𝕜) n φ)
    (α : MultilinearSection 𝕜 F IB E n s) (x : B) :
    smulByFun n φ hφ α x = φ x • α x :=
  rfl

noncomputable def fromScalarField
    (f : B → 𝕜) (hf : ContMDiff IB 𝓘(𝕜) n f) :
    MultilinearSection 𝕜 F IB E n 0 :=
  ⟨fun x => ContinuousMultilinearMap.constOfIsEmpty 𝕜
      (fun _ : Fin 0 => E x) (f x), by
    let d := Module.finrank 𝕜 F
    let b : Module.Basis (Fin d) 𝕜 F := Module.finBasis 𝕜 F
    refine (DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.contMDiff_multilinearSection_iff_coord E n b _).mpr fun σ x₀ => ?_
    have hcoord : ∀ x, (DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.continuousMultilinearMapBasis b 0).repr
        (trivializationAt (MLF 0)
          (fun x => Bundle.continuousMultilinearMap 𝕜 0 F E x) x₀
          ⟨x, ContinuousMultilinearMap.constOfIsEmpty 𝕜
            (fun _ : Fin 0 => E x) (f x)⟩).2 σ = f x := by
      intro x
      simp_rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.continuousMultilinearMap_basis_repr]
      rfl
    simp_rw [hcoord]
    exact hf.contMDiffAt⟩

omit [ContMDiffVectorBundle n F E IB] in
@[simp]
theorem fromScalarField_apply
    (f : B → 𝕜) (hf : ContMDiff IB 𝓘(𝕜) n f) (x : B)
    (v : Fin 0 → E x) :
    ((fromScalarField n f hf : MultilinearSection 𝕜 F IB E n 0).toFun x) v = f x :=
  ContinuousMultilinearMap.constOfIsEmpty_apply _ _ _ _

noncomputable def toScalarField
    (α : MultilinearSection 𝕜 F IB E n 0) : B → 𝕜 :=
  fun x => α.toFun x Fin.elim0

omit [ContMDiffVectorBundle n F E IB] in
theorem toScalarField_contMDiff
    (α : MultilinearSection 𝕜 F IB E n 0) :
    ContMDiff IB 𝓘(𝕜) n α.toScalarField := by
  let d := Module.finrank 𝕜 F
  let b : Module.Basis (Fin d) 𝕜 F := Module.finBasis 𝕜 F
  have hα := ((DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.contMDiff_multilinearSection_iff_coord E n b
    (fun x => (α.toFun x : Bundle.continuousMultilinearMap 𝕜 0 F E x))).mp α.contMDiff)
  intro x₀
  refine (hα Fin.elim0 x₀).congr_of_eventuallyEq ?_
  have hbase := (trivializationAt (MLF 0)
    (fun x => Bundle.continuousMultilinearMap 𝕜 0 F E x) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt _ _ x₀)
  filter_upwards [hbase] with x _
  simp only [toScalarField]
  simp_rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.continuousMultilinearMap_basis_repr]
  exact congrArg (α.toFun x) (Subsingleton.elim _ _)

omit [ContMDiffVectorBundle n F E IB] in
@[simp]
theorem toScalarField_fromScalarField
    (f : B → 𝕜) (hf : ContMDiff IB 𝓘(𝕜) n f) :
    toScalarField n (fromScalarField (F := F) (E := E) n f hf) = f := by
  ext x
  exact fromScalarField_apply n f hf x Fin.elim0

omit [ContMDiffVectorBundle n F E IB] in
@[simp]
theorem fromScalarField_toScalarField
    (α : MultilinearSection 𝕜 F IB E n 0) :
    fromScalarField n (toScalarField n α) (toScalarField_contMDiff n α) = α := by
  apply ContMDiffSection.ext; intro x
  simp only [fromScalarField]
  apply Bundle.continuousMultilinearMap.ext; intro v
  change (ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 => E x)
    (α.toFun x Fin.elim0)) v = α.toFun x v
  rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
  exact congrArg (α.toFun x) (Subsingleton.elim Fin.elim0 v)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle n F E IB] in
@[simp]
theorem toScalarField_add
    (α β : MultilinearSection 𝕜 F IB E n 0) :
    (α + β).toScalarField n = α.toScalarField n + β.toScalarField n := by
  ext x
  simp only [toScalarField, Pi.add_apply]
  show (α + β).toFun x Fin.elim0 = α.toFun x Fin.elim0 + β.toFun x Fin.elim0
  rw [show (α + β).toFun x = α.toFun x + β.toFun x from rfl]
  exact add_apply _ _ _

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle n F E IB] in
@[simp]
theorem toScalarField_smulByFun
    (φ : B → 𝕜) (hφ : ContMDiff IB 𝓘(𝕜) n φ)
    (α : MultilinearSection 𝕜 F IB E n 0) :
    (smulByFun n φ hφ α).toScalarField n = φ * α.toScalarField n := by
  ext x
  simp only [toScalarField, Pi.mul_apply]
  change (φ x • α.toFun x) Fin.elim0 = φ x * α.toFun x Fin.elim0
  rw [smul_apply, smul_eq_mul]

end MultilinearSection

end DifferentialGeometry
end
