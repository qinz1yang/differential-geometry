module

public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Subbundle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

attribute [local instance] DifferentialGeometry.seminormedAddCommGroupTangentSpace
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
attribute [local instance] DifferentialGeometry.normedSpaceTangentSpace

local instance unitSphereBundleTangentT2Space (x : M) : T2Space (TangentSpace I x) :=
  FiberBundle.t2Space E (TangentSpace I) x

local instance unitSphereBundleTangentFiberBundle :
    FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

local instance unitSphereBundleTangentVectorBundle :
    VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

local instance unitSphereBundleTangentSmoothVectorBundle :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)


abbrev unitSphereBundle
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (∞ : WithTop ℕ∞))) :=
  {p : TangentBundle I M // (p.2 ∈ S.fiber p.1) ∧ g.inner p.1 p.2 p.2 = 1}

def unitSphereBundleProj
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (∞ : WithTop ℕ∞))) :
    unitSphereBundle g S → M := fun p => p.1.1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem unitSphereBundle_eq_or_eq_neg
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1) {U : Set M}
    (s : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hsmem : ∀ y ∈ U, s y ∈ S.fiber y)
    (hsunit : ∀ y ∈ U, g.inner y (s y) (s y) = 1)
    (p : unitSphereBundle g S) (hpU : unitSphereBundleProj g S p ∈ U) :
    p.1.2 = s p.1.1 ∨ p.1.2 = -s p.1.1 := by
  have hsne : s p.1.1 ≠ 0 := by
    intro hs
    have h := hsunit p.1.1 hpU
    rw [hs] at h
    simp at h
  have hfin : Module.finrank ℝ (S.fiber p.1.1) = 1 := by
    rw [S.finrank_fiber, hSrank]
  have hspan : S.fiber p.1.1 = ℝ ∙ s p.1.1 :=
    eq_span_singleton_of_mem_of_finrank_eq_one hfin (hsmem p.1.1 hpU) hsne
  have hp_mem := p.2.1
  rw [hspan, Submodule.mem_span_singleton] at hp_mem
  obtain ⟨c, hc⟩ := hp_mem
  have hc_sq : c ^ 2 = 1 := by
    have hpunit := p.2.2
    rw [← hc] at hpunit
    simp only [map_smul, smul_apply, smul_eq_mul, hsunit p.1.1 hpU] at hpunit
    nlinarith
  rcases sq_eq_one_iff.mp hc_sq with hc1 | hc1
  · exact Or.inl (by simpa [hc1] using hc.symm)
  · exact Or.inr (by simpa [hc1] using hc.symm)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem continuous_unitSphereBundleProj
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (∞ : WithTop ℕ∞))) :
    Continuous (unitSphereBundleProj g S) :=
  (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp continuous_subtype_val

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem continuous_unitSphereBundlePairing
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (∞ : WithTop ℕ∞)))
    (s : Cₛ^∞⟮I; E, TangentSpace I⟯) :
    Continuous (fun p : unitSphereBundle g S => g.inner p.1.1 p.1.2 (s p.1.1)) := by
  have hg : Continuous (fun p : unitSphereBundle g S =>
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.1.1 (g.inner p.1.1)) :=
    g.contMDiff.continuous.comp (continuous_unitSphereBundleProj g S)
  have hv : Continuous (fun p : unitSphereBundle g S =>
      TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) p.1.1 p.1.2) := by
    exact (continuous_subtype_val : Continuous (fun p : unitSphereBundle g S => p.1))
  have hs : Continuous (fun p : unitSphereBundle g S =>
      TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) p.1.1 (s p.1.1)) :=
    s.contMDiff.continuous.comp (continuous_unitSphereBundleProj g S)
  have htotal := Continuous.clm_bundle_apply₂
    (𝕜 := ℝ) (B := M) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₃ := fun _ : M => ℝ) (b := unitSphereBundleProj g S) hg hv hs
  have hproj : Continuous (fun p : TotalSpace ℝ (fun _ : M => ℝ) => p.2) :=
    continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous)
  exact hproj.comp htotal

private theorem unitSphereBundle_isEvenlyCovered
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1)
    (hS : IsParallelSubmoduleFamily g S.fiber)
    (x : M) :
    IsEvenlyCovered (unitSphereBundleProj g S) x Bool := by
  obtain ⟨U, s, hUopen, hxU, hsmem, hsunit, hsparallel⟩ :=
    ContMDiffVectorSubbundle.exists_local_parallel_unit_section_of_rank_eq_one
      g S hSrank hS x
  let a : unitSphereBundle g S → ℝ := fun p => g.inner p.1.1 p.1.2 (s p.1.1)
  let sign : unitSphereBundle g S → Bool := fun p => if 0 < a p then true else false
  have ha : Continuous a := continuous_unitSphereBundlePairing g S s
  have hsign : Continuous (fun p : (unitSphereBundleProj g S) ⁻¹' U => sign p.1) := by
    rw [continuous_bool_rng true]
    have hpre : (fun p : (unitSphereBundleProj g S) ⁻¹' U => sign p.1) ⁻¹' {true} =
        (fun p : (unitSphereBundleProj g S) ⁻¹' U => a p.1) ⁻¹' {1} := by
      ext p
      obtain hp | hp := unitSphereBundle_eq_or_eq_neg g S hSrank s hsmem hsunit p.1 p.2
      · have haeq : a p.1 = 1 := by
          simp [a, hp, hsunit p.1.1.1 p.2]
        change ((if 0 < a p.1 then true else false) = true ↔ a p.1 = 1)
        rw [haeq]
        norm_num
      · have haeq : a p.1 = -1 := by
          simp [a, hp, hsunit p.1.1.1 p.2]
        change ((if 0 < a p.1 then true else false) = true ↔ a p.1 = 1)
        rw [haeq]
        norm_num
    rw [hpre]
    have haU : Continuous (fun p : (unitSphereBundleProj g S) ⁻¹' U => a p.1) :=
      ha.comp continuous_subtype_val
    have hsame :
        (fun p : (unitSphereBundleProj g S) ⁻¹' U => a p.1) ⁻¹' {1} =
          (fun p : (unitSphereBundleProj g S) ⁻¹' U => a p.1) ⁻¹' Set.Ioi 0 := by
      ext p
      obtain hp | hp := unitSphereBundle_eq_or_eq_neg g S hSrank s hsmem hsunit p.1 p.2
      · have haeq : a p.1 = 1 := by
          simp [a, hp, hsunit p.1.1.1 p.2]
        change (a p.1 = 1 ↔ 0 < a p.1)
        rw [haeq]
        norm_num
      · have haeq : a p.1 = -1 := by
          simp [a, hp, hsunit p.1.1.1 p.2]
        change (a p.1 = 1 ↔ 0 < a p.1)
        rw [haeq]
        norm_num
    refine ⟨isClosed_singleton.preimage haU, ?_⟩
    rw [hsame]
    exact isOpen_Ioi.preimage haU
  let inv : U × Bool → (unitSphereBundleProj g S) ⁻¹' U := fun p =>
      ⟨⟨⟨p.1.1, match p.2 with
          | false => -s p.1.1
          | true => s p.1.1⟩, by
          constructor
          · cases p.2
            · exact (S.fiber p.1.1).neg_mem (hsmem p.1.1 p.1.2)
            · exact hsmem p.1.1 p.1.2
          · cases p.2
            · simpa using hsunit p.1.1 p.1.2
            · exact hsunit p.1.1 p.1.2⟩,
        p.1.2⟩
  have hinv : Continuous inv := by
    rw [continuous_prod_of_discrete_right]
    intro b
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    cases b with
    | false =>
        change Continuous (fun y : U =>
          (⟨y.1, -s y.1⟩ : TangentBundle I M))
        exact (-s).contMDiff.continuous.comp
          (continuous_subtype_val : Continuous (fun p : U => p.1))
    | true =>
        change Continuous (fun y : U =>
          (⟨y.1, s y.1⟩ : TangentBundle I M))
        exact s.contMDiff.continuous.comp
          (continuous_subtype_val : Continuous (fun p : U => p.1))
  let e : (unitSphereBundleProj g S) ⁻¹' U ≃ₜ U × Bool :=
    { toFun := fun p => (⟨unitSphereBundleProj g S p.1, p.2⟩, sign p.1)
      invFun := inv
      left_inv := by
        intro p
        apply Subtype.ext
        apply Subtype.ext
        apply TotalSpace.ext
        · rfl
        · obtain hp | hp := unitSphereBundle_eq_or_eq_neg g S hSrank s hsmem hsunit p.1 p.2
          · have hpos : 0 < a p.1 := by simp [a, hp, hsunit p.1.1.1 p.2]
            have hsignp : sign p.1 = true := by
              dsimp only [sign]
              rw [ite_eq_left hpos]
            change (match sign p.1 with
              | false => -s (unitSphereBundleProj g S p.1)
              | true => s (unitSphereBundleProj g S p.1)) ≍ p.1.1.2
            rw [hsignp]
            exact heq_of_eq hp.symm
          · have hneg : ¬ 0 < a p.1 := by simp [a, hp, hsunit p.1.1.1 p.2]
            have hsignp : sign p.1 = false := by
              dsimp only [sign]
              rw [ite_eq_right hneg]
            change (match sign p.1 with
              | false => -s (unitSphereBundleProj g S p.1)
              | true => s (unitSphereBundleProj g S p.1)) ≍ p.1.1.2
            rw [hsignp]
            exact heq_of_eq hp.symm
      right_inv := by
        rintro ⟨y, b⟩
        apply Prod.ext
        · rfl
        · cases b <;> simp [inv, sign, a, hsunit y.1 y.2]
      continuous_toFun :=
        ((continuous_unitSphereBundleProj g S).comp continuous_subtype_val).subtype_mk
          (fun p => p.2) |>.prodMk hsign
      continuous_invFun := hinv }
  refine ⟨inferInstance, U, hxU, hUopen, ?_, e, ?_⟩
  · exact hUopen.preimage (continuous_unitSphereBundleProj g S)
  · intro p
    rfl

private theorem unitSphereBundle_isCoveringMap
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1)
    (hS : IsParallelSubmoduleFamily g S.fiber) :
    IsCoveringMap (unitSphereBundleProj g S) := by
  intro x
  exact (unitSphereBundle_isEvenlyCovered g S hSrank hS x).to_isEvenlyCovered_preimage

theorem ContMDiffVectorSubbundle.isCoveringMap_unitSphereBundle
    {g : SmoothRiemannianMetric I M}
    {S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (∞ : WithTop ℕ∞))}
    (hSrank : S.rank = 1)
    (hS : IsParallelSubmoduleFamily g S.fiber) :
    IsCoveringMap (unitSphereBundleProj g S) := by
  intro x
  exact (unitSphereBundle_isEvenlyCovered g S hSrank hS x).to_isEvenlyCovered_preimage

end DifferentialGeometry.Geometry.Connection
