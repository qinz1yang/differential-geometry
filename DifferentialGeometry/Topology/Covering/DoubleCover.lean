module

public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import DifferentialGeometry.Topology.PiecewiseLinear.DoubleCoverComplex

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Bundle Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology.Covering

universe u

section PullbackCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] (ε : SimplicialBoolCocycle K)
  {B : Type u} [TopologicalSpace B] (g : C(B, K.space))

private instance fiberNonempty (b : K.space) :
    Nonempty (ε.toBoolCocycle.toFiberBundleCore.Fiber b) :=
  inferInstanceAs (Nonempty Bool)

private abbrev PullbackCoverSpace : Type u :=
  Bundle.TotalSpace Bool ((g : B → K.space) *ᵖ ε.toBoolCocycle.toFiberBundleCore.Fiber)

private theorem isCoveringMap_pullbackCover :
    IsCoveringMap (Bundle.TotalSpace.proj : PullbackCoverSpace ε g → B) :=
  FiberBundle.isCoveringMap

private def pullbackDeck (y : PullbackCoverSpace ε g) : PullbackCoverSpace ε g :=
  ⟨y.1, !y.2⟩

private theorem continuous_pullbackDeck : Continuous (pullbackDeck ε g) := by
  rw [(inducing_pullbackTotalSpaceEmbedding Bool ε.toBoolCocycle.toFiberBundleCore.Fiber
    (g : B → K.space)).continuous_iff]
  exact (Pullback.continuous_proj Bool _ _).prodMk
    (ε.deck_continuous.comp (Pullback.continuous_lift Bool _ _))

private theorem pullbackDeck_deck (y : PullbackCoverSpace ε g) :
    pullbackDeck ε g (pullbackDeck ε g y) = y := by
  obtain ⟨x, b⟩ := y
  cases b <;> rfl

private theorem pullbackDeck_ne (y : PullbackCoverSpace ε g) :
    pullbackDeck ε g y ≠ y := by
  obtain ⟨x, b⟩ := y
  intro h
  have h2 : (!b) = b := congrArg (fun w : PullbackCoverSpace ε g => (w.2 : Bool)) h
  cases b <;> simp at h2

private theorem pullbackCover_fiber_cases (y y' : PullbackCoverSpace ε g)
    (h : y.proj = y'.proj) : y' = y ∨ y' = pullbackDeck ε g y := by
  obtain ⟨x, b⟩ := y
  obtain ⟨x', b'⟩ := y'
  change x = x' at h
  subst h
  cases b <;> cases b' <;> simp [pullbackDeck]

private theorem t2Space_pullbackCover [T2Space B] : T2Space (PullbackCoverSpace ε g) := by
  refine ⟨fun y₁ y₂ hne => ?_⟩
  by_cases h : y₁.proj = y₂.proj
  · exact (isCoveringMap_pullbackCover ε g).isSeparatedMap y₁ y₂ h hne
  · obtain ⟨u, v, hu, hv, hy₁, hy₂, huv⟩ := t2_separation h
    exact ⟨_, _, hu.preimage (Pullback.continuous_proj Bool _ _),
      hv.preimage (Pullback.continuous_proj Bool _ _), hy₁, hy₂, huv.preimage _⟩

private def pbMk (x : B) (b : Bool) : PullbackCoverSpace ε g := ⟨x, b⟩

end PullbackCover

section Core

variable {M : Type u} [TopologicalSpace M] [T2Space M]

theorem exists_connected_double_cover_of_not_is_coboundary
    {D : Type*} [TopologicalSpace D] [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [ConnectedSpace K.space]
    (ε : SimplicialBoolCocycle K) (hε : ¬ ε.IsCoboundary)
    {Nb : Set M} (e : K.space ≃ₜ Nb)
    {f : C(D, M)} (hLN : range f ⊆ Nb) {R : M → M} (hRmaps : MapsTo R Nb (range f))
    {H : unitInterval × M → M} (hHc : ContinuousOn H (univ ×ˢ Nb))
    (hH0 : ∀ x ∈ Nb, H (0, x) = x) (hH1 : ∀ x ∈ Nb, H (1, x) = R x)
    (hHfix : ∀ t, ∀ x ∈ range f, H (t, x) = x) (hHmaps : ∀ t, MapsTo (fun x => H (t, x)) Nb Nb)
    {O : Set M} (hO : IsOpen O) (hNO : Nb ⊆ O) {G : unitInterval × M → M}
    (hGc : ContinuousOn G (univ ×ˢ O)) (hG0 : ∀ x ∈ O, G (0, x) = x)
    (hG1 : ∀ x ∈ O, G (1, x) ∈ Nb) (hGfix : ∀ t, ∀ x ∈ Nb, G (t, x) = x)
    (hGmaps : ∀ t, MapsTo (fun x => G (t, x)) O O) :
    ∃ (X' : Type u) (_ : TopologicalSpace X') (p : X' → M) (τ : X' → X') (f' : C(D, X')),
      T2Space X' ∧ Continuous p ∧ range p = O ∧ IsCoveringMapOn p O ∧ ConnectedSpace X' ∧
      IsConnected O ∧ Continuous τ ∧ (∀ x, p (τ x) = p x) ∧ (∀ x, τ (τ x) = x) ∧
      (∀ x, τ x ≠ x) ∧ (∀ x y, p x = p y → y = x ∨ y = τ x) ∧
      IsConnected (p ⁻¹' range f) ∧ (∀ z, p (f' z) = f z) := by
  classical
  have hc1 : Continuous (fun x : O => G (1, (x : M))) :=
    hGc.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun x => ⟨mem_univ _, x.2⟩)
  let r : C(O, Nb) := ⟨fun x => ⟨G (1, (x : M)), hG1 x x.2⟩, hc1.subtype_mk _⟩
  let g : C(O, K.space) := (⟨e.symm, e.symm.continuous⟩ : C(Nb, K.space)).comp r
  have hg : ∀ (x : O) (hx : (x : M) ∈ Nb), g x = e.symm ⟨x, hx⟩ := fun x hx => by
    change e.symm ⟨G (1, (x : M)), hG1 x x.2⟩ = e.symm ⟨x, hx⟩
    exact congrArg e.symm (Subtype.ext (hGfix 1 x hx))
  have hcov := isCoveringMap_pullbackCover ε g
  let X' := PullbackCoverSpace ε g
  let pO : X' → O := Bundle.TotalSpace.proj
  have hπc : Continuous pO := Pullback.continuous_proj Bool _ _
  let p : X' → M := fun y => (pO y : M)
  have hpc : Continuous p := continuous_subtype_val.comp hπc
  have hrange : range p = O := by
    ext x
    refine ⟨fun ⟨y, hy⟩ => hy ▸ (pO y).2, fun hx => ⟨pbMk ε g ⟨x, hx⟩ false, rfl⟩⟩
  have hcovOn : IsCoveringMapOn p O :=
    IsCoveringMapOn.of_isCoveringMap_subtype hO (fun y => (pO y).2) hcov
  let Z := ε.toBoolCocycle.toFiberBundleCore
  have hAconn : ConnectedSpace Z.TotalSpace := (ε.connectedSpace_iff).mpr hε
  have hprojc : Continuous Z.proj := (FiberBundle.isCoveringMap
      (F := Bool) (E := ε.toBoolCocycle.toFiberBundleCore.Fiber)).continuous
  let ι₀ : Z.TotalSpace → O := fun z => ⟨(e (Z.proj z) : M), hNO (e (Z.proj z)).2⟩
  have hι₀ : Continuous ι₀ :=
    (continuous_subtype_val.comp (e.continuous.comp hprojc)).subtype_mk _
  have hgι : ∀ z : Z.TotalSpace, g (ι₀ z) = Z.proj z := fun z => by
    rw [hg (ι₀ z) (e (Z.proj z)).2]
    exact e.symm_apply_apply _
  let j : Z.TotalSpace → X' := fun z => pbMk ε g (ι₀ z) z.2
  have hlift : ∀ z : Z.TotalSpace, Pullback.lift (g : O → K.space) (j z) = z := by
    intro z
    obtain ⟨a, b⟩ := z
    change (⟨g (ι₀ ⟨a, b⟩), b⟩ : Z.TotalSpace) = ⟨a, b⟩
    rw [hgι]
  have hjc : Continuous j := by
    rw [(inducing_pullbackTotalSpaceEmbedding Bool Z.Fiber (g : O → K.space)).continuous_iff]
    have : (pullbackTotalSpaceEmbedding (F := Bool) (E := Z.Fiber) (g : O → K.space)) ∘ j =
        fun z => (ι₀ z, z) := by
      funext z
      exact Prod.ext rfl (hlift z)
    rw [this]
    exact hι₀.prodMk continuous_id
  have hQ : ∀ y : X', (pO y : M) ∈ Nb → ∃ z : Z.TotalSpace, j z = y := by
    intro y hy
    obtain ⟨x, b⟩ := y
    refine ⟨⟨e.symm ⟨x, hy⟩, b⟩, ?_⟩
    have hx : ι₀ ⟨e.symm ⟨(x : M), hy⟩, b⟩ = x := Subtype.ext (by simp [ι₀])
    change pbMk ε g (ι₀ ⟨e.symm ⟨(x : M), hy⟩, b⟩) b = pbMk ε g x b
    rw [hx]
  have hHc' : Continuous fun w : unitInterval × Z.TotalSpace => H (w.1, (e (Z.proj w.2) : M)) :=
    hHc.comp_continuous (continuous_fst.prodMk
      (continuous_subtype_val.comp (e.continuous.comp (hprojc.comp continuous_snd))))
      (fun w => ⟨mem_univ _, (e (Z.proj w.2)).2⟩)
  let Hh : C(unitInterval × Z.TotalSpace, O) :=
    ⟨fun w => ⟨H (w.1, (e (Z.proj w.2) : M)), hNO (hHmaps w.1 (e (Z.proj w.2)).2)⟩,
      hHc'.subtype_mk _⟩
  let j' : C(Z.TotalSpace, X') := ⟨j, hjc⟩
  have hH_0 : ∀ z, Hh (0, z) = Bundle.TotalSpace.proj (j' z) := fun z =>
    Subtype.ext (hH0 _ (e (Z.proj z)).2)
  let Λ := hcov.liftHomotopy Hh j' hH_0
  have hΛlift : ∀ t z, Bundle.TotalSpace.proj (Λ (t, z)) = Hh (t, z) := fun t z =>
    congr_fun (hcov.liftHomotopy_lifts Hh j' hH_0) (t, z)
  have hΛzero : ∀ z, Λ (0, z) = j z := fun z => hcov.liftHomotopy_zero Hh j' hH_0 z
  have hKc : Continuous fun z => Λ (1, z) :=
    Λ.continuous.comp (continuous_const.prodMk continuous_id)
  have hKrange : ∀ z, p (Λ (1, z)) ∈ range f := fun z => by
    have h1 : p (Λ (1, z)) = H (1, (e (Z.proj z) : M)) := congrArg Subtype.val (hΛlift 1 z)
    rw [h1, hH1 _ (e (Z.proj z)).2]
    exact hRmaps (e (Z.proj z)).2
  have hKfix : ∀ z, (e (Z.proj z) : M) ∈ range f → Λ (1, z) = j z := fun z hz => by
    have key : (fun t : unitInterval => Λ (t, z)) = fun _ => j z := by
      refine hcov.eq_of_comp_eq (A := unitInterval)
        (Λ.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const ?_ 0
        (hΛzero z)
      funext t
      exact Subtype.ext ((congrArg Subtype.val (hΛlift t z)).trans (hHfix t _ hz))
    exact congr_fun key 1
  have hpre : p ⁻¹' range f = range fun z => Λ (1, z) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, rfl⟩ := hQ y (hLN hy)
      exact ⟨z, hKfix z hy⟩
    · rintro ⟨z, rfl⟩
      exact hKrange z
  have hconnL : IsConnected (p ⁻¹' range f) := by
    rw [hpre]
    exact isConnected_range hKc
  have hconnX : ConnectedSpace X' := by
    obtain ⟨z₀⟩ := (inferInstance : Nonempty Z.TotalSpace)
    refine connectedSpace_iff_univ.mpr ⟨⟨j z₀, mem_univ _⟩, ?_⟩
    refine isPreconnected_of_forall (j z₀) fun y _ => ?_
    have hγc : Continuous fun t : unitInterval => G (t, (pO y : M)) :=
      hGc.comp_continuous (continuous_id.prodMk continuous_const) (fun t => ⟨mem_univ _, (pO y).2⟩)
    let γ : C(unitInterval, O) := ⟨fun t => ⟨G (t, (pO y : M)), hGmaps t (pO y).2⟩,
      hγc.subtype_mk _⟩
    have hγ0 : γ 0 = Bundle.TotalSpace.proj y := Subtype.ext (hG0 _ (pO y).2)
    let Γ := hcov.liftPath γ y hγ0
    have hΓ1 : (pO (Γ 1) : M) ∈ Nb := by
      have h1 : Bundle.TotalSpace.proj (Γ 1) = γ 1 := congr_fun (hcov.liftPath_lifts γ y hγ0) 1
      rw [show (pO (Γ 1) : M) = (γ 1 : M) from congrArg Subtype.val h1]
      exact hG1 _ (pO y).2
    obtain ⟨z₁, hz₁⟩ := hQ (Γ 1) hΓ1
    refine ⟨range Γ ∪ range j, subset_univ _, Or.inr ⟨z₀, rfl⟩,
      Or.inl ⟨0, hcov.liftPath_zero γ y hγ0⟩, ?_⟩
    exact IsPreconnected.union (Γ 1) ⟨1, rfl⟩ ⟨z₁, hz₁⟩
      (isConnected_range Γ.continuous).isPreconnected
      (isConnected_range hjc).isPreconnected
  have hconnO : IsConnected O := hrange ▸ isConnected_range hpc
  let fO : C(D, O) := ⟨fun z => ⟨f z, hNO (hLN ⟨z, rfl⟩)⟩, f.continuous.subtype_mk _⟩
  let a₀ : D := Classical.ofNonempty
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts fO a₀
    (pbMk ε g (fO a₀) false) rfl
  refine ⟨X', inferInstance, p, pullbackDeck ε g, F, t2Space_pullbackCover ε g,
    hpc, hrange, hcovOn, hconnX, hconnO, continuous_pullbackDeck ε g, fun _ => rfl,
    pullbackDeck_deck ε g, pullbackDeck_ne ε g, fun x y h => ?_, hconnL, fun z => ?_⟩
  · exact pullbackCover_fiber_cases ε g x y (Subtype.ext h)
  · exact congrArg Subtype.val (congr_fun hF z)
end Core

end DifferentialGeometry.Topology.Covering
