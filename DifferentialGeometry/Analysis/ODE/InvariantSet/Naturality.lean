module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import DifferentialGeometry.Analysis.ODE.InvariantSet.Basic
public import DifferentialGeometry.Geometry.Metric.Associated

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis.ODE

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def pushForwardVectorField (e : E ≃L[ℝ] F) (f : ℝ → E → E) : ℝ → F → F :=
  fun t y ↦ e (f t (e.symm y))

@[simp]
theorem pushForwardVectorField_apply (e : E ≃L[ℝ] F) (f : ℝ → E → E) (t : ℝ) (y : F) :
    pushForwardVectorField e f t y = e (f t (e.symm y)) :=
  rfl

@[simp]
theorem pushForwardVectorField_refl (f : ℝ → E → E) :
    pushForwardVectorField (ContinuousLinearEquiv.refl ℝ E) f = f := by
  ext t x
  simp [pushForwardVectorField]

@[simp]
theorem pushForwardVectorField_trans (e : E ≃L[ℝ] F) (e' : F ≃L[ℝ] G)
    (f : ℝ → E → E) :
    pushForwardVectorField (e.trans e') f =
      pushForwardVectorField e' (pushForwardVectorField e f) := by
  ext t x
  simp [pushForwardVectorField]

@[simp]
theorem pushForwardVectorField_symm (e : E ≃L[ℝ] F) (f : ℝ → E → E) :
    pushForwardVectorField e.symm (pushForwardVectorField e f) = f := by
  rw [← pushForwardVectorField_trans]
  simp

theorem ContinuousLinearEquiv.mapsTo_posTangentConeAt
    (e : E ≃L[ℝ] F) {C : Set E} {x : E} :
    MapsTo e (posTangentConeAt C x) (posTangentConeAt (e '' C) (e x)) := by
  intro v hv
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨ι, l, hl, c, d, hd₀, hdC, hcd⟩
  refine mem_tangentConeAt_of_seq l c (fun n ↦ e (d n)) ?_ ?_ ?_
  · change Tendsto (e ∘ d) l (𝓝 0)
    simpa only [map_zero] using e.continuous.continuousAt.tendsto.comp hd₀
  · filter_upwards [hdC] with n hn
    refine ⟨x + d n, hn, ?_⟩
    simp
  · apply Tendsto.congr' _ (e.continuous.continuousAt.tendsto.comp hcd)
    filter_upwards with n
    simp [NNReal.smul_def]

theorem ContinuousLinearEquiv.image_posTangentConeAt
    (e : E ≃L[ℝ] F) (C : Set E) (x : E) :
    e '' posTangentConeAt C x = posTangentConeAt (e '' C) (e x) := by
  apply Set.Subset.antisymm
  · exact (ContinuousLinearEquiv.mapsTo_posTangentConeAt e).image_subset
  intro v hv
  have hmap := ContinuousLinearEquiv.mapsTo_posTangentConeAt e.symm hv
  refine ⟨e.symm v, ?_, by simp⟩
  simpa using hmap

theorem VectorFieldTangentTo.pushForwardVectorField
    {f : ℝ → E → E} {C : Set E} (h : VectorFieldTangentTo f C) (e : E ≃L[ℝ] F) :
    VectorFieldTangentTo (ODE.pushForwardVectorField e f) (e '' C) := by
  intro t y hy
  obtain ⟨x, hx, rfl⟩ := hy
  simpa using ContinuousLinearEquiv.mapsTo_posTangentConeAt e (h t x hx)

theorem IsIntegralCurveOn.pushForwardVectorField
    {f : ℝ → E → E} {s : Set ℝ} {gamma : ℝ → E}
    (h : IsIntegralCurveOn gamma f s) (e : E ≃L[ℝ] F) :
    IsIntegralCurveOn (fun t ↦ e (gamma t)) (ODE.pushForwardVectorField e f) s := by
  intro t ht
  simpa [Function.comp_def] using
    (e.toContinuousLinearMap.hasFDerivAt (x := gamma t)).comp_hasDerivWithinAt t (h t ht)

theorem IsIntegralCurve.pushForwardVectorField
    {f : ℝ → E → E} {gamma : ℝ → E}
    (h : IsIntegralCurve gamma f) (e : E ≃L[ℝ] F) :
    IsIntegralCurve (fun t ↦ e (gamma t)) (ODE.pushForwardVectorField e f) := by
  intro t
  simpa [Function.comp_def] using
    (e.toContinuousLinearMap.hasFDerivAt (x := gamma t)).comp_hasDerivAt t (h t)

theorem IsIntegralCurveAt.pushForwardVectorField
    {f : ℝ → E → E} {gamma : ℝ → E} {t₀ : ℝ}
    (h : IsIntegralCurveAt gamma f t₀) (e : E ≃L[ℝ] F) :
    IsIntegralCurveAt (fun t ↦ e (gamma t)) (ODE.pushForwardVectorField e f) t₀ := by
  filter_upwards [h] with t ht
  simpa [Function.comp_def] using
    (e.toContinuousLinearMap.hasFDerivAt (x := gamma t)).comp_hasDerivAt t ht

theorem isIntegralCurveOn_pushForwardVectorField_iff
    {f : ℝ → E → E} {s : Set ℝ} {gamma : ℝ → E} (e : E ≃L[ℝ] F) :
    IsIntegralCurveOn (fun t ↦ e (gamma t)) (pushForwardVectorField e f) s ↔
      IsIntegralCurveOn gamma f s := by
  constructor
  · intro h
    have hback := IsIntegralCurveOn.pushForwardVectorField h e.symm
    simpa using hback
  · exact fun h ↦ IsIntegralCurveOn.pushForwardVectorField h e

theorem isIntegralCurve_pushForwardVectorField_iff
    {f : ℝ → E → E} {gamma : ℝ → E} (e : E ≃L[ℝ] F) :
    IsIntegralCurve (fun t ↦ e (gamma t)) (pushForwardVectorField e f) ↔
      IsIntegralCurve gamma f := by
  constructor
  · intro h
    have hback := IsIntegralCurve.pushForwardVectorField h e.symm
    simpa using hback
  · exact fun h ↦ IsIntegralCurve.pushForwardVectorField h e

theorem isIntegralCurveAt_pushForwardVectorField_iff
    {f : ℝ → E → E} {gamma : ℝ → E} {t₀ : ℝ} (e : E ≃L[ℝ] F) :
    IsIntegralCurveAt (fun t ↦ e (gamma t)) (pushForwardVectorField e f) t₀ ↔
      IsIntegralCurveAt gamma f t₀ := by
  constructor
  · intro h
    have hback := IsIntegralCurveAt.pushForwardVectorField h e.symm
    simpa using hback
  · exact fun h ↦ IsIntegralCurveAt.pushForwardVectorField h e

theorem vectorFieldTangentTo_pushForwardVectorField_iff
    {f : ℝ → E → E} {C : Set E} (e : E ≃L[ℝ] F) :
    VectorFieldTangentTo (pushForwardVectorField e f) (e '' C) ↔
      VectorFieldTangentTo f C := by
  constructor
  · intro h
    have hback := VectorFieldTangentTo.pushForwardVectorField h e.symm
    simpa using hback
  · exact fun h ↦ VectorFieldTangentTo.pushForwardVectorField h e

theorem IsForwardInvariantForODEOn.pushForwardVectorField
    {f : ℝ → E → E} {C : Set E} {J : Set ℝ}
    (h : IsForwardInvariantForODEOn f C J) (e : E ≃L[ℝ] F) :
    IsForwardInvariantForODEOn (ODE.pushForwardVectorField e f) (e '' C) J := by
  intro a b hab hJ gamma hgamma hgammaa
  have hback : IsIntegralCurveOn (fun t ↦ e.symm (gamma t)) f (Icc a b) := by
    simpa using IsIntegralCurveOn.pushForwardVectorField hgamma e.symm
  have ha : e.symm (gamma a) ∈ C := by
    obtain ⟨x, hx, hxeq⟩ := hgammaa
    simpa [← hxeq] using hx
  have hmap := h a b hab hJ (fun t ↦ e.symm (gamma t)) hback ha
  intro t ht
  exact ⟨e.symm (gamma t), hmap ht, by simp⟩

theorem isForwardInvariantForODEOn_pushForwardVectorField_iff
    {f : ℝ → E → E} {C : Set E} {J : Set ℝ} (e : E ≃L[ℝ] F) :
    IsForwardInvariantForODEOn (pushForwardVectorField e f) (e '' C) J ↔
      IsForwardInvariantForODEOn f C J := by
  constructor
  · intro h
    have hback := IsForwardInvariantForODEOn.pushForwardVectorField h e.symm
    simpa using hback
  · exact fun h ↦ IsForwardInvariantForODEOn.pushForwardVectorField h e

theorem IsForwardInvariantForODE.pushForwardVectorField
    {f : ℝ → E → E} {C : Set E} (h : IsForwardInvariantForODE f C) (e : E ≃L[ℝ] F) :
    IsForwardInvariantForODE (ODE.pushForwardVectorField e f) (e '' C) :=
  isForwardInvariantForODEOn_univ.mp
    ((isForwardInvariantForODEOn_univ.mpr h).pushForwardVectorField e)

theorem isForwardInvariantForODE_pushForwardVectorField_iff
    {f : ℝ → E → E} {C : Set E} (e : E ≃L[ℝ] F) :
    IsForwardInvariantForODE (pushForwardVectorField e f) (e '' C) ↔
      IsForwardInvariantForODE f C := by
  simpa only [isForwardInvariantForODEOn_univ] using
    isForwardInvariantForODEOn_pushForwardVectorField_iff (J := univ) (f := f) (C := C) e

theorem IsForwardInvariantForODEOn.preimage
    {f : ℝ → F → F} {g : ℝ → E → E} {C : Set F} {J : Set ℝ}
    (h : IsForwardInvariantForODEOn f C J) (L : E →L[ℝ] F)
    (hL : ∀ t ∈ J, ∀ x, L (g t x) = f t (L x)) :
    IsForwardInvariantForODEOn g (L ⁻¹' C) J := by
  intro a b hab hJ γ hγ hinit
  have hcurve : IsIntegralCurveOn (fun t => L (γ t)) f (Icc a b) := by
    intro t ht
    have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
    simpa only [Function.comp_def, hL t (hJ ht)] using hd
  exact h a b hab hJ (fun t => L (γ t)) hcurve hinit

end DifferentialGeometry.Analysis.ODE

open Set

noncomputable section

open Bundle

namespace Representation

variable {G B W : Type*} [Group G] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem isForwardInvariantForODEOn_associatedSet
    (ρ : Representation ℝ G W)
    (horth : ∀ g v w, inner ℝ (ρ g v) (ρ g w) = inner ℝ v w)
    (P : B → Type*) [∀ x, Torsor G (P x)]
    {J : Set ℝ} {C : Set W} (hC : ∀ g, MapsTo (ρ g) C C)
    (f : ℝ → W → W)
    (F : ℝ → ∀ x, (P x →ₑ[ρ] W) → (P x →ₑ[ρ] W))
    (hF : ∀ t ∈ J, ∀ x (v : P x →ₑ[ρ] W) (p : P x), F t x v p = f t (v p))
    (hinv : DifferentialGeometry.Analysis.ODE.IsForwardInvariantForODEOn f C J) :
    let metric := ρ.associatedRiemannianMetric horth P
    letI : ∀ x, NormedAddCommGroup (P x →ₑ[ρ] W) := fun x =>
      (metric.toCore x).toNormedAddCommGroupOfTopology
        (metric.continuousAt x) (metric.isVonNBounded x)
    letI : ∀ x, InnerProductSpace ℝ (P x →ₑ[ρ] W) := fun x =>
      InnerProductSpace.ofCoreOfTopology (metric.toCore x)
        (metric.continuousAt x) (metric.isVonNBounded x)
    ∀ x, DifferentialGeometry.Analysis.ODE.IsForwardInvariantForODEOn (fun t v => F t x v)
      (ρ.associatedSet (P x) C) J := by
  let metric := ρ.associatedRiemannianMetric horth P
  dsimp only
  intro x
  let : NormedAddCommGroup (P x →ₑ[ρ] W) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (P x →ₑ[ρ] W) :=
    InnerProductSpace.ofCoreOfTopology (metric.toCore x)
      (metric.continuousAt x) (metric.isVonNBounded x)
  let p := Classical.arbitrary (P x)
  let L := (ρ.evalLinearIsometryEquiv horth P x p).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ∀ t ∈ J, ∀ v, L (F t x v) = f t (L v) := fun t ht v => hF t ht x v p
  have heq : ρ.associatedSet (P x) C = L ⁻¹' C := ρ.associatedSet_eq_preimage hC p
  rw [heq]
  exact hinv.preimage L hL

end Representation

open scoped Manifold ContDiff

namespace ContRepresentation

variable {G B W : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : B → Type*} [∀ x, Torsor G (P x)] [∀ x, TopologicalSpace (P x)]
  [TopologicalSpace (TotalSpace G P)] [FiberBundle G P] [IsPrincipalBundle P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG) [ChartedSpace HG G]

theorem exists_contMDiffOn_associatedMap_of_isForwardInvariantForODEOn {n : ℕ∞ω}
    (ρ : ContRepresentation ℝ G W)
    (hρ : ContMDiff IG 𝓘(ℝ, W →L[ℝ] W) n (fun g => ρ g))
    (horth : ∀ g v w, inner ℝ (ρ g v) (ρ g w) = inner ℝ v w)
    (A : Set (Trivialization G (π G P))) (hA : ∀ e ∈ A, MemTrivializationAtlas e)
    (e₀ : B → Trivialization G (π G P)) (he₀ : ∀ x, e₀ x ∈ A)
    (hx₀ : ∀ x, x ∈ (e₀ x).baseSet)
    (hP : ∀ e ∈ A, ∀ e' ∈ A,
      ContMDiffOn I IG n (fun x => e'.principalSection x /ₛ e.principalSection x)
        (e.baseSet ∩ e'.baseSet))
    {J : Set ℝ} {C : Set W} (hC : ∀ g, MapsTo (ρ g) C C)
    (f : ℝ × W → W)
    (hf : ∀ t ∈ J, ∀ g w, f (t, ρ g w) = ρ g (f (t, w)))
    (hfc : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, W)) 𝓘(ℝ, W) n f (J ×ˢ univ))
    (hinv : DifferentialGeometry.Analysis.ODE.IsForwardInvariantForODEOn
      (fun t w => f (t, w)) C J) :
    let := (ρ.associatedVectorPrebundle (P := P) hρ.continuous).totalSpaceTopology
    let := ρ.associatedFiberBundleOfAtlas hρ.continuous A hA e₀ he₀ hx₀
    let := ρ.associated_vector_bundle_of_atlas hρ.continuous A hA e₀ he₀ hx₀
    let metric := ρ.toRepresentation.associatedRiemannianMetric horth P
    letI : ∀ x, NormedAddCommGroup (P x →ₑ[ρ.toRepresentation] W) := fun x =>
      (metric.toCore x).toNormedAddCommGroupOfTopology
        (metric.continuousAt x) (metric.isVonNBounded x)
    letI : ∀ x, InnerProductSpace ℝ (P x →ₑ[ρ.toRepresentation] W) := fun x =>
      InnerProductSpace.ofCoreOfTopology (metric.toCore x)
        (metric.continuousAt x) (metric.isVonNBounded x)
    ∃ F : ℝ → ∀ x, (P x →ₑ[ρ.toRepresentation] W) → (P x →ₑ[ρ.toRepresentation] W),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, W))) (I.prod 𝓘(ℝ, W)) n
        (fun z : ℝ × TotalSpace W (fun x => P x →ₑ[ρ.toRepresentation] W) =>
          (⟨z.2.proj, F z.1 z.2.proj z.2.snd⟩ :
            TotalSpace W (fun x => P x →ₑ[ρ.toRepresentation] W))) (J ×ˢ univ) ∧
      (∀ t ∈ J, ∀ x (v : P x →ₑ[ρ.toRepresentation] W) (p : P x), F t x v p = f (t, v p)) ∧
      ∀ x, DifferentialGeometry.Analysis.ODE.IsForwardInvariantForODEOn (fun t v => F t x v)
        (ρ.toRepresentation.associatedSet (P x) C) J := by
  let := (ρ.associatedVectorPrebundle (P := P) hρ.continuous).totalSpaceTopology
  let := ρ.associatedFiberBundleOfAtlas hρ.continuous A hA e₀ he₀ hx₀
  let := ρ.associated_vector_bundle_of_atlas hρ.continuous A hA e₀ he₀ hx₀
  let metric := ρ.toRepresentation.associatedRiemannianMetric horth P
  let : ∀ x, NormedAddCommGroup (P x →ₑ[ρ.toRepresentation] W) := fun x =>
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : ∀ x, InnerProductSpace ℝ (P x →ₑ[ρ.toRepresentation] W) := fun x =>
    InnerProductSpace.ofCoreOfTopology (metric.toCore x)
      (metric.continuousAt x) (metric.isVonNBounded x)
  dsimp only
  obtain ⟨F, hFs, hFe⟩ := ρ.exists_contMDiffOn_associatedMap_of_equivariantOn I IG n 𝓘(ℝ, ℝ)
    ρ hρ hρ A hA e₀ he₀ hx₀ hP f hf hfc
  exact ⟨F, hFs, hFe, ρ.toRepresentation.isForwardInvariantForODEOn_associatedSet horth P hC
    (fun t w => f (t, w)) F hFe hinv⟩

end ContRepresentation
end
