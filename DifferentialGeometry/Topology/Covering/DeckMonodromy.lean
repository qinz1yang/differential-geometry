module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Product
public import DifferentialGeometry.Topology.Covering.DeckGroup

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Topology
open scoped Pointwise unitInterval

namespace DifferentialGeometry.Topology

namespace IsCoveringMap

theorem smul_connectedComponentIn {E X : Type*} [TopologicalSpace E] {p : E → X}
    (g : coveringDeckGroup p) (W : Set X) (e : E) :
    g • connectedComponentIn (p ⁻¹' W) e = connectedComponentIn (p ⁻¹' W) (g • e) := by
  change (coveringDeckGroupHomeomorph g) '' connectedComponentIn (p ⁻¹' W) e =
    connectedComponentIn (p ⁻¹' W) ((coveringDeckGroupHomeomorph g) e)
  have hHmap : ∀ x : E, p ((coveringDeckGroupHomeomorph g) x) = p x :=
    fun x => coveringDeckGroup_map (p := p) g x
  have hHmap_symm : ∀ x : E, p ((coveringDeckGroupHomeomorph g).symm x) = p x := by
    intro x
    simpa only [(coveringDeckGroupHomeomorph g).apply_symm_apply] using
      (hHmap ((coveringDeckGroupHomeomorph g).symm x)).symm
  by_cases he : e ∈ p ⁻¹' W
  · have hpre : (coveringDeckGroupHomeomorph g) '' (p ⁻¹' W) = p ⁻¹' W := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa only [Set.mem_preimage, hHmap] using hz
      · intro hy
        refine ⟨(coveringDeckGroupHomeomorph g).symm y, ?_,
          (coveringDeckGroupHomeomorph g).apply_symm_apply y⟩
        simpa only [Set.mem_preimage, hHmap_symm] using hy
    simpa only [hpre] using (coveringDeckGroupHomeomorph g).image_connectedComponentIn he
  · have he' : (coveringDeckGroupHomeomorph g) e ∉ p ⁻¹' W := by
      simpa only [Set.mem_preimage, hHmap] using he
    rw [connectedComponentIn_eq_empty he, connectedComponentIn_eq_empty he', Set.image_empty]

theorem smul_connectedComponentIn_eq_self_iff {E X : Type*} [TopologicalSpace E] {p : E → X}
    (g : coveringDeckGroup p) (W : Set X) {e : E} (he : e ∈ p ⁻¹' W) :
    g • connectedComponentIn (p ⁻¹' W) e = connectedComponentIn (p ⁻¹' W) e ↔
      g • e ∈ connectedComponentIn (p ⁻¹' W) e := by
  rw [smul_connectedComponentIn]
  constructor
  · intro h
    rw [← h]
    exact mem_connectedComponentIn (by
      change p (g • e) ∈ W
      rw [coveringDeckGroup_map (p := p)]
      exact he)
  · intro h
    exact (connectedComponentIn_eq h).symm

theorem liftPath_mem_connectedComponentIn {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) {x y : X} (γ : Path x y) {W : Set X}
    (hγ : ∀ t, γ t ∈ W) (e : E) (he : γ 0 = p e) (t : I) :
    hp.liftPath γ e he t ∈ connectedComponentIn (p ⁻¹' W) e := by
  have hsub : range (hp.liftPath γ e he) ⊆ p ⁻¹' W := by
    rintro _ ⟨s, rfl⟩
    change (p ∘ hp.liftPath γ e he) s ∈ W
    rw [hp.liftPath_lifts]
    exact hγ s
  have h0 : e ∈ range (hp.liftPath γ e he) := ⟨0, hp.liftPath_zero _ _ _⟩
  exact (isPreconnected_range (hp.liftPath γ e he).continuous).subset_connectedComponentIn h0
    hsub ⟨t, rfl⟩

theorem monodromy_val_of_lift {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) {x y : X} (γ : Path x y) (e : p ⁻¹' {x})
    (δ : C(I, E)) (hδ : p ∘ δ = γ) (hδ0 : δ 0 = e) :
    (hp.monodromy (Path.Homotopic.Quotient.mk γ) e : E) = δ 1 := by
  have h := (hp.eq_liftPath_iff' (γ := (γ : C(I, X))) (e := (e : E))
    (γ_0 := γ.source.trans e.2.symm)).mpr ⟨hδ, hδ0⟩
  rw [h]
  rfl

theorem monodromy_naturality {P S T W : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [TopologicalSpace T] [TopologicalSpace W] {r : P → T} {p : S → W}
    (hr : IsCoveringMap r) (hp : IsCoveringMap p) (f : C(T, W))
    (L : C(P, S)) (hL : ∀ z, p (L z) = f (r z)) {t : T} (c : Path.Homotopic.Quotient t t)
    (z : r ⁻¹' {t}) :
    hp.monodromy (c.map f) ⟨L z, (hL z).trans (congrArg f z.2)⟩ =
      ⟨L (hr.monodromy c z), (hL _).trans (congrArg f (hr.monodromy c z).2)⟩ := by
  induction c using Quotient.ind with
  | _ c =>
  refine hp.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk
    { toFun := fun s => L (hr.liftPath c z (c.source.trans z.2.symm) s)
      continuous_toFun := by fun_prop
      source' := by simp only [hr.liftPath_zero]
      target' := rfl }) ?_
  refine congrArg Path.Homotopic.Quotient.mk ?_
  ext s
  change p (L (hr.liftPath c z (c.source.trans z.2.symm) s)) = f (c s)
  rw [hL]
  exact congrArg f (congrFun (hr.liftPath_lifts _ _ _) s)

private theorem contractibleSpace_ioo : ContractibleSpace (Ioo (0 : ℝ) 1) :=
  (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num, by norm_num⟩

section Collar

variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → X}

noncomputable def collarMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : Y × Ioo (0 : ℝ) 1 → X} (hφ : IsOpenEmbedding φ) (s₀ : Ioo (0 : ℝ) 1) : C(Y, X) :=
  ⟨fun y => φ (y, s₀), hφ.continuous.comp (continuous_id.prodMk continuous_const)⟩

noncomputable def fundamentalGroupEquivDeck (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) {x : X} (e : p ⁻¹' {x}) :
    FundamentalGroup X x ≃* coveringDeckGroup p :=
  ((isQuotientCoveringMap_coveringDeckGroup hp hsurj).fundamentalGroupEquiv e).trans
    (MulEquiv.inv' (coveringDeckGroup p)).symm

private theorem fundamentalGroupEquivDeck_inv_smul (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) {x : X} (e : p ⁻¹' {x})
    (γ : FundamentalGroup X x) :
    (fundamentalGroupEquivDeck hp hsurj e γ)⁻¹ • (e : E) = hp.monodromy γ e := by
  have h := (isQuotientCoveringMap_coveringDeckGroup hp hsurj).unop_fundamentalGroupToMulOpposite_smul
    (e := e) (γ := γ)
  simp only [fundamentalGroupEquivDeck, MulEquiv.trans_apply, MulEquiv.inv'_symm_apply]
  exact h

noncomputable def collarDeckHom (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    {φ : Y × Ioo (0 : ℝ) 1 → X} (hφ : IsOpenEmbedding φ) (s₀ : Ioo (0 : ℝ) 1)
    (y₀ : Y) (e : p ⁻¹' {φ (y₀, s₀)}) :
    FundamentalGroup Y y₀ →* coveringDeckGroup p :=
  (fundamentalGroupEquivDeck hp hsurj e).toMonoidHom.comp
    (FundamentalGroup.map (collarMap hφ s₀) y₀)

theorem collarDeckHom_inv_smul (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    {φ : Y × Ioo (0 : ℝ) 1 → X} (hφ : IsOpenEmbedding φ) (s₀ : Ioo (0 : ℝ) 1)
    (y₀ : Y) (e : p ⁻¹' {φ (y₀, s₀)}) (a : FundamentalGroup Y y₀) :
    (collarDeckHom hp hsurj hφ s₀ y₀ e a)⁻¹ • (e : E) =
      hp.monodromy (FundamentalGroup.map (collarMap hφ s₀) y₀ a) e :=
  fundamentalGroupEquivDeck_inv_smul hp hsurj e _

theorem collarDeckHom_mem_stabilizer (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) {φ : Y × Ioo (0 : ℝ) 1 → X} (hφ : IsOpenEmbedding φ)
    (s₀ : Ioo (0 : ℝ) 1) (y₀ : Y) (e : p ⁻¹' {φ (y₀, s₀)})
    (a : FundamentalGroup Y y₀) :
    collarDeckHom hp hsurj hφ s₀ y₀ e a ∈
      MulAction.stabilizer (coveringDeckGroup p)
        (connectedComponentIn (p ⁻¹' range φ) e) := by
  apply inv_mem_iff.mp
  rw [MulAction.mem_stabilizer_iff,
    smul_connectedComponentIn_eq_self_iff _ _ (show (e : E) ∈ p ⁻¹' range φ from by
      change p e ∈ range φ
      rw [e.2]
      exact ⟨_, rfl⟩),
    collarDeckHom_inv_smul]
  induction a using Path.Homotopic.Quotient.ind with
  | mk α =>
    change (hp.monodromy (Path.Homotopic.Quotient.mk (α.map (collarMap hφ s₀).continuous))
      e : E) ∈ _
    exact liftPath_mem_connectedComponentIn hp _ (W := range φ) (fun t => ⟨(α t, s₀), rfl⟩) _ _ 1

theorem mem_range_collarDeckHom (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) {φ : Y × Ioo (0 : ℝ) 1 → X} (hφ : IsOpenEmbedding φ)
    (s₀ : Ioo (0 : ℝ) 1) (y₀ : Y) (e : p ⁻¹' {φ (y₀, s₀)})
    (g : coveringDeckGroup p)
    (hg : g ∈ MulAction.stabilizer (coveringDeckGroup p)
      (connectedComponentIn (p ⁻¹' range φ) e)) :
    g ∈ (collarDeckHom hp hsurj hφ s₀ y₀ e).range := by
  let e' : E := g⁻¹ • (e : E)
  have := contractibleSpace_ioo
  have he : (e : E) ∈ p ⁻¹' range φ := by
    change p e ∈ range φ
    rw [e.2]
    exact ⟨_, rfl⟩
  have hg' : e' ∈ connectedComponentIn (p ⁻¹' range φ) e := by
    rw [← smul_connectedComponentIn_eq_self_iff _ _ he]
    exact (MulAction.mem_stabilizer_iff.mp (inv_mem hg))
  have hopen : IsOpen (connectedComponentIn (p ⁻¹' range φ) (e : E)) :=
    (hφ.isOpen_range.preimage hp.continuous).connectedComponentIn
  have hpc : IsPathConnected (connectedComponentIn (p ⁻¹' range φ) (e : E)) :=
    hopen.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr he)
  obtain ⟨δ, hδ⟩ := hpc.joinedIn _ (mem_connectedComponentIn he) _ hg'
  have hδW : ∀ t, p (δ t) ∈ range φ := fun t =>
    connectedComponentIn_subset (p ⁻¹' range φ) (e : E) (hδ t)
  let β : Path (φ (y₀, s₀)) (φ (y₀, s₀)) :=
    { toFun := fun t => p (δ t)
      continuous_toFun := hp.continuous.comp δ.continuous
      source' := by
        simp only [Path.source]
        exact e.2
      target' := by
        simp only [Path.target]
        rw [coveringDeckGroup_map (p := p)]
        exact e.2 }
  let H := hφ.isEmbedding.toHomeomorph
  have hH : ∀ q : Y × Ioo (0 : ℝ) 1, H.symm ⟨φ q, ⟨q, rfl⟩⟩ = q :=
    hφ.isEmbedding.toHomeomorph_symm_apply
  let γ' : Path (y₀, s₀) (y₀, s₀) :=
    { toFun := fun t => H.symm ⟨β t, hδW t⟩
      continuous_toFun := H.symm.continuous.comp (β.continuous.subtype_mk hδW)
      source' := by
        exact (congrArg H.symm (Subtype.ext β.source)).trans (hH (y₀, s₀))
      target' := by
        exact (congrArg H.symm (Subtype.ext β.target)).trans (hH (y₀, s₀)) }
  have hφγ : ∀ t, φ (γ' t) = β t := fun t => by
    change φ (H.symm ⟨β t, hδW t⟩) = β t
    have h := congrArg Subtype.val (H.apply_symm_apply ⟨β t, hδW t⟩)
    exact h
  let a : FundamentalGroup Y y₀ :=
    Path.Homotopic.Quotient.mk (γ'.map continuous_fst)
  refine ⟨a, ?_⟩
  have hβ : (Path.Homotopic.Quotient.mk β : Path.Homotopic.Quotient _ _) =
      FundamentalGroup.map (collarMap hφ s₀) y₀ a := by
    have h1 : (Path.Homotopic.Quotient.mk β : Path.Homotopic.Quotient _ _) =
        (Path.Homotopic.Quotient.mk γ').map ⟨φ, hφ.continuous⟩ := by
      apply congrArg Path.Homotopic.Quotient.mk
      ext t
      exact (hφγ t).symm
    rw [h1, ← Path.Homotopic.prod_projLeft_projRight (Path.Homotopic.Quotient.mk γ')]
    have h2 : Path.Homotopic.projRight (Path.Homotopic.Quotient.mk γ') =
        Path.Homotopic.Quotient.mk (Path.refl s₀) := Subsingleton.elim _ _
    rw [h2]
    rfl
  have hmono : (hp.monodromy (FundamentalGroup.map (collarMap hφ s₀) y₀ a) e : E) =
      e' := by
    change (hp.monodromy (FundamentalGroup.toPath
      (FundamentalGroup.map (collarMap hφ s₀) y₀ a)) e : E) = _
    rw [← hβ]
    exact monodromy_val_of_lift hp β e δ rfl δ.source ▸ δ.target
  rw [← collarDeckHom_inv_smul hp hsurj hφ s₀ y₀ e a] at hmono
  have hfix : (g * (collarDeckHom hp hsurj hφ s₀ y₀ e a)⁻¹) • (e : E) = e := by
    rw [mul_smul, hmono, smul_inv_smul]
  have h1 := coveringDeckGroup_eq_one_of_apply_eq hp _ _ hfix
  rw [mul_inv_eq_one] at h1
  exact h1.symm

theorem range_collarDeckHom (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) {φ : Y × Ioo (0 : ℝ) 1 → X} (hφ : IsOpenEmbedding φ)
    (s₀ : Ioo (0 : ℝ) 1) (y₀ : Y) (e : p ⁻¹' {φ (y₀, s₀)}) :
    (collarDeckHom hp hsurj hφ s₀ y₀ e).range =
      MulAction.stabilizer (coveringDeckGroup p)
        (connectedComponentIn (p ⁻¹' range φ) e) := by
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    exact collarDeckHom_mem_stabilizer hp hsurj hφ s₀ y₀ e a
  · exact mem_range_collarDeckHom hp hsurj hφ s₀ y₀ e g

end Collar

end IsCoveringMap

end DifferentialGeometry.Topology
