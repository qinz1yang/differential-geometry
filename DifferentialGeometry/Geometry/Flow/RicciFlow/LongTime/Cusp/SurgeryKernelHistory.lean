module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.StageTransportRaw
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryKernelParent
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MultiSeamInjective
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ChildCoreNeighborhood
public import DifferentialGeometry.Topology.ClosedBall.OpenAnnulus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapChildGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildSimplicityFrontierReduction
public import DifferentialGeometry.Topology.VanKampen.ConnectedSumNeckHomotopy
public import DifferentialGeometry.Topology.FundamentalGroup.StageTransportBasic

@[expose] public section

section

set_option autoImplicit false

noncomputable section
open Set Manifold DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Child

variable {P Q D N : ThreeManifold.EventData.OrientedThreeStage.{u}} (E : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)

def childCoreToQ (c : ConnectedComponents Q.Carrier) : C(E.ChildCore c, Q.Carrier) :=
  ⟨fun y => (E.childCoreInclusion c y).1,
    continuous_subtype_val.comp (E.childCoreInclusion c).continuous⟩

theorem injective_childCoreInclusion (c : ConnectedComponents Q.Carrier)
    (x : E.ChildCore c) :
    Function.Injective (FundamentalGroup.map (E.childCoreInclusion c) x) := by
  classical
  let r : ℝ := 1 / 2
  have hr : 0 ≤ r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  let H := E.childCoreNeighborhoodHomotopyEquiv c hr hr1
  let : PathConnectedSpace (E.ChildCore c) := ThreeManifold.Surgery.SmoothCutCapTransition.pathConnectedSpace_childCore E c
  let : PathConnectedSpace (E.childCoreNeighborhood c r) :=
    VanKampen.pathConnectedSpace_of_homotopyEquiv H
  have hsc : ∀ b : E.ChildCapBoundary c,
      SimplyConnectedSpace ↥(E.childCoreNeighborhood c r ∩ E.childCapInterior c b) :=
    fun b => E.simplyConnectedSpace_childCoreNeighborhood_inter_childCapInterior c b hr1
  let j : C(E.ChildCore c, E.childCoreNeighborhood c r) :=
    E.childCoreInclusionRestrict c (E.range_childCoreInclusion_subset_childCoreNeighborhood c hr1)
  have hU : Function.Injective (FundamentalGroup.map
      (subsetToAmbient (E.childCoreNeighborhood c r)) (j x)) :=
    injective_of_thin_overlap (E.childCoreNeighborhood c r)
      (⋃ b : E.ChildCapBoundary c, E.childCapInterior c b)
      (E.isOpen_childCoreNeighborhood c r)
      (isOpen_iUnion fun b => E.isOpen_childCapInterior c b)
      (E.childCoreNeighborhood_union_iUnion_childCapInterior c hr1)
      (fun b : E.ChildCapBoundary c => E.childCoreNeighborhood c r ∩ E.childCapInterior c b)
      (fun b => (E.isOpen_childCoreNeighborhood c r).inter (E.isOpen_childCapInterior c b))
      (fun b b' hbb => (E.pairwise_disjoint_childCapInterior c hbb).mono inter_subset_right
        inter_subset_right)
      hsc (by rw [inter_iUnion]) (j x)
  have hH : Function.Injective (FundamentalGroup.map j x) :=
    injective_fundamentalGroup_map_of_leftInverse _
      (E.childCoreNeighborhoodRetraction c hr hr1)
      (fun y => E.childCoreNeighborhoodRetraction_childCoreInclusion c hr hr1 y) x
  exact fundamentalGroup_map_comp_injective j (subsetToAmbient (E.childCoreNeighborhood c r)) x hH hU

theorem injective_childCoreToQ (c : ConnectedComponents Q.Carrier) (x : E.ChildCore c) :
    Function.Injective (FundamentalGroup.map (childCoreToQ E c) x) := by
  have h1 := injective_childCoreInclusion E c x
  have hcl : IsClopen {y : Q.Carrier | ConnectedComponents.mk y = c} := by
    have : LocallyConnectedSpace Q.Carrier :=
      ChartedSpace.locallyConnectedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q.Carrier
    obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe c
    have h : {y : Q.Carrier | ConnectedComponents.mk y = ConnectedComponents.mk x₀} =
        connectedComponent x₀ := by
      ext y
      rw [Set.mem_ofPred_eq, ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
    rw [h]
    exact isClopen_connectedComponent
  have h2 := injective_fundamentalGroup_map_subsetToAmbient_of_isClopen
    {y : Q.Carrier | ConnectedComponents.mk y = c} hcl (E.childCoreInclusion c x)
  exact fundamentalGroup_map_comp_injective (E.childCoreInclusion c)
    (subsetToAmbient {y : Q.Carrier | ConnectedComponents.mk y = c}) x h1 h2

end Child

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section
open Set Manifold DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

theorem kernel_eq_of_regularCrossing {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : EventData.MetricCutCapEvent P Q a s) {X : Type v} [TopologicalSpace X] [PreconnectedSpace X]
    (u : C(X, P.Carrier)) (v : C(X, Q.Carrier))
    (hcross : ∀ y, E.RegularCrossing (u y) (v y)) (x : X) :
    (FundamentalGroup.map u x).ker = (FundamentalGroup.map v x).ker := by
  classical
  let Etr := E.transition
  have hz : ∀ y, ∃ w : E.old, (w.1.1 : P.Carrier) = u y ∧ E.oldOutput w = v y := by
    intro y
    obtain ⟨w, -, hw1, hw2⟩ := hcross y
    exact ⟨w, hw1, hw2⟩
  choose z hzu hzv using hz
  have hacont : Continuous fun y => (z y).1 := by
    apply continuous_induced_rng.2
    exact u.continuous.congr fun y => (hzu y).symm
  let a₀ : C(X, Etr.trace.tubes.core) := ⟨fun y => (z y).1, hacont⟩
  let c : ConnectedComponents Q.Carrier := ConnectedComponents.mk (v x)
  have hpres : ∀ y, Etr.trace.presentation (Etr.trace.capping.coreInclusion (a₀ y)) =
      Sum.inl (v y) := fun y => (E.oldOutput_eq (z y)).trans (congrArg Sum.inl (hzv y))
  have hc : Etr.childCoreComponent c = ConnectedComponents.mk (a₀ x) := by
    unfold ThreeManifold.Surgery.SmoothCutCapTransition.childCoreComponent ThreeManifold.CutCapTopology.childCore
    rw [Equiv.symm_apply_eq]
    change ConnectedComponents.mk _ = _
    simp only [ThreeManifold.Capping.componentEquiv]
    congr 1
    exact (Etr.trace.presentation.symm_apply_eq).mpr (hpres x).symm
  have hmem : ∀ y, ConnectedComponents.mk (a₀ y) = Etr.childCoreComponent c := by
    intro y
    rw [hc]
    have hpc : IsPreconnected (Set.range a₀) := isPreconnected_range a₀.continuous
    have := hpc.subset_connectedComponent (x := a₀ x) ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ConnectedComponents.coe_eq_coe'.mpr this
  let a' : C(X, Etr.ChildCore c) := ⟨fun y => ⟨a₀ y, hmem y⟩, a₀.continuous.subtype_mk _⟩
  have hm := injective_coreComponentToParent Etr (Etr.childCoreComponent c) (a' x)
  have hp := injective_childCoreToQ Etr c (a' x)
  obtain ⟨h1, h2⟩ := kernel_common_core a' (coreComponentToParent Etr
    (Etr.childCoreComponent c)) (childCoreToQ Etr c) x hm hp
  have eu : (coreComponentToParent Etr (Etr.childCoreComponent c)).comp a' = u := by
    ext y; exact hzu y
  have ev : (childCoreToQ Etr c).comp a' = v := by
    ext y
    have h := Etr.childCoreInclusionFun_eq c (a' y)
    have h' := hpres y
    change Etr.trace.presentation (Etr.trace.capping.coreInclusion (a₀ y)) = _ at h
    rw [h'] at h
    exact (Sum.inl.inj h).symm
  rw [← eu, ← ev]
  exact h1.trans h2

end DifferentialGeometry.RicciFlow.LongTime

end
end

set_option autoImplicit false

noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.Surgery DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

section Survivor

variable (H : EventData.ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {X : Type v} [TopologicalSpace X] [PreconnectedSpace X]
  (q : C(X, H.backwardSurvivorDomain first last hle)) (x : X)

theorem kernel_survivor_step (i : Fin H.eventCount) (hf : first ≤ i.castSucc)
    (hl : i.succ ≤ last) :
    (FundamentalGroup.map ((backwardSurvivorContinuousMap H first last hle i.castSucc hf
        (i.castSucc_lt_succ.le.trans hl)).comp q) x).ker =
    (FundamentalGroup.map ((backwardSurvivorContinuousMap H first last hle i.succ
        (hf.trans i.castSucc_lt_succ.le) hl).comp q) x).ker := by
  apply kernel_eq_of_regularCrossing (H.event i)
  intro y
  exact H.backwardSurvivorMap_crossing first last hle i hf hl (q y)

theorem kernel_survivor_indep (j j' : Fin (H.eventCount + 1)) (hj : first ≤ j) (hjl : j ≤ last)
    (hj' : first ≤ j') (hjl' : j' ≤ last) :
    (FundamentalGroup.map ((backwardSurvivorContinuousMap H first last hle j hj hjl).comp q) x).ker =
    (FundamentalGroup.map ((backwardSurvivorContinuousMap H first last hle j' hj' hjl').comp q) x).ker := by
  have key : ∀ (j j' : Fin (H.eventCount + 1)) (hj : first ≤ j) (hjl : j ≤ last)
      (hj' : first ≤ j') (hjl' : j' ≤ last), j ≤ j' →
      (FundamentalGroup.map ((backwardSurvivorContinuousMap H first last hle j hj hjl).comp q) x).ker =
      (FundamentalGroup.map ((backwardSurvivorContinuousMap H first last hle j' hj' hjl').comp q) x).ker := by
    intro j j'
    induction j' using Fin.induction with
    | zero =>
      intro hj hjl hj' hjl' hjj'
      have : j = 0 := le_antisymm hjj' (Fin.zero_le _)
      subst this
      rfl
    | succ i ih =>
      intro hj hjl hj' hjl' hjj'
      rcases eq_or_lt_of_le hjj' with h | h
      · subst h; rfl
      · have hji : j ≤ i.castSucc := by
          rw [Fin.le_iff_val_le_val]
          have : j.val < i.succ.val := h
          simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢
          omega
        have h1 := ih hj hjl (hj.trans hji) (i.castSucc_lt_succ.le.trans hjl') hji
        have h2 := kernel_survivor_step H first last hle q x i (hj.trans hji) hjl'
        exact h1.trans h2
  rcases le_total j j' with h | h
  · exact key j j' hj hjl hj' hjl' h
  · exact (key j' j hj' hjl' hj hjl h).symm

end Survivor

section StageSlice

def carrierHomeo {A B : ThreeManifold.EventData.OrientedThreeStage.{u}} (h : A = B) : A.Carrier ≃ₜ B.Carrier := by
  subst h
  exact Homeomorph.refl _

theorem carrierHomeo_heq {A B : ThreeManifold.EventData.OrientedThreeStage.{u}} (h : A = B) (a : A.Carrier) :
    HEq (carrierHomeo h a) a := by
  subst h
  rfl

theorem carrierHomeo_eq_of_heq {A B : ThreeManifold.EventData.OrientedThreeStage.{u}} (h : A = B) (a : A.Carrier)
    (b : B.Carrier) (hab : HEq a b) : carrierHomeo h a = b :=
  eq_of_heq ((carrierHomeo_heq h a).trans hab)

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem observe_stage_last_eq (T : ObservationTower P g) (n : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hbn : b ≤ (n : ℝ)) :
    (T.observe b hb).stage (Fin.last (T.observe b hb).eventCount) =
      (T.history n).stage ((T.history n).activeStage
        ⟨b, hb, by rw [T.horizon_eq]; exact hbn⟩) := by
  have R := (T.observe_eq_atIndex n b hb hbn).stage_eq (Fin.last (T.observe b hb).eventCount)
  refine R.trans ?_
  exact congrArg (T.history n).stage (Fin.ext (T.observe_eq_atIndex n b hb hbn).count_eq)

theorem postStage_eq_stage_active (T : ObservationTower P g) (n : ℕ)
    (t : Icc (0 : ℝ) (T.history n).horizon) :
    postStage T (t : ℝ) = (T.history n).stage ((T.history n).activeStage t) := by
  have hmax : max (t : ℝ) 0 = t := max_eq_left t.2.1
  have hbn : (t : ℝ) ≤ (n : ℝ) := le_of_le_of_eq t.2.2 (T.horizon_eq n)
  have hbn' : max (t : ℝ) 0 ≤ (n : ℝ) := by rw [hmax]; exact hbn
  have h := observe_stage_last_eq T n (max (t : ℝ) 0) (le_max_right _ _) hbn'
  have hsub : (⟨max (t : ℝ) 0, le_max_right _ _, le_of_le_of_eq hbn' (T.horizon_eq n).symm⟩ :
      Icc (0 : ℝ) (T.history n).horizon) = t := Subtype.ext hmax
  rw [hsub] at h
  exact h

end StageSlice

section Patch

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {H : FiniteVolumeHyperbolicModel.{u}} {T₀ : ℝ} {α : ℝ → ℝ}
  {domain : ℝ → TopologicalSpace.Opens H.Carrier}
  {f : (t : ℝ) → T₀ ≤ t → H.Carrier → (postStage F.observation t).Carrier}
  {t₀ : ℝ} {x₀ : H.Carrier} {X : Type v} [TopologicalSpace X]

def patchTime (p : PersistentModelPatch F H T₀ α domain f t₀ x₀) {τ : ℝ}
    (hτ : τ ∈ Ioo p.a p.b) : Icc (0 : ℝ) (F.tower.history p.n).horizon :=
  ⟨τ, p.a_nonneg.trans hτ.1.le, hτ.2.le.trans p.horizon⟩

theorem patch_map_eq (p : PersistentModelPatch F H T₀ α domain f t₀ x₀)
    (ι : C(X, H.Carrier)) (hι : ∀ y, ι y ∈ p.neighborhood)
    (m : ∀ t : ℝ, T₀ ≤ t → C(X, (postStage F.observation t).Carrier))
    (hm : ∀ t (hT : T₀ ≤ t) y, m t hT y = f t hT (ι y))
    {τ : ℝ} (hτ : τ ∈ Ioo p.a p.b) (hT : T₀ ≤ τ) :
    m τ hT = ((carrierHomeo
        (postStage_eq_stage_active F.observation p.n (patchTime p hτ)).symm :
          (((F.tower.history p.n).toHistory.stage
            ((F.tower.history p.n).toHistory.activeStage (patchTime p hτ))).Carrier ≃ₜ
            (postStage F.observation τ).Carrier)) :
        C(((F.tower.history p.n).toHistory.stage
            ((F.tower.history p.n).toHistory.activeStage (patchTime p hτ))).Carrier,
          (postStage F.observation τ).Carrier)).comp
      ((backwardSurvivorContinuousMap (F.tower.history p.n).toHistory p.first p.last p.ordered
          ((F.tower.history p.n).toHistory.activeStage (patchTime p hτ))
          (p.stages (patchTime p hτ) hτ).1 (p.stages (patchTime p hτ) hτ).2).comp
        (patchTorusMap p ι hι τ)) := by
  ext y
  rw [hm τ hT y]
  symm
  apply carrierHomeo_eq_of_heq
  rw [ContinuousMap.comp_apply]
  rw [patchTorusMap_apply p ι hι hτ y]
  exact p.agrees (patchTime p hτ) hτ hT (ι y) (hι y)

theorem patch_kernel_const_across_events [PreconnectedSpace X]
    (p : PersistentModelPatch F H T₀ α domain f t₀ x₀)
    (ι : C(X, H.Carrier)) (hι : ∀ y, ι y ∈ p.neighborhood)
    (m : ∀ t : ℝ, T₀ ≤ t → C(X, (postStage F.observation t).Carrier))
    (hm : ∀ t (hT : T₀ ≤ t) y, m t hT y = f t hT (ι y))
    {s t : ℝ} (hs : s ∈ Ioo p.a p.b) (ht : t ∈ Ioo p.a p.b) (hTs : T₀ ≤ s) (hTt : T₀ ≤ t)
    (x : X) :
    (FundamentalGroup.map (m s hTs) x).ker = (FundamentalGroup.map (m t hTt) x).ker := by
  have hker : ∀ τ (hτ : τ ∈ Ioo p.a p.b) (hT : T₀ ≤ τ),
      (FundamentalGroup.map (m τ hT) x).ker =
      (FundamentalGroup.map ((backwardSurvivorContinuousMap (F.tower.history p.n).toHistory p.first p.last p.ordered
          ((F.tower.history p.n).toHistory.activeStage (patchTime p hτ))
          (p.stages (patchTime p hτ) hτ).1 (p.stages (patchTime p hτ) hτ).2).comp
        (patchTorusMap p ι hι τ)) x).ker := by
    intro τ hτ hT
    rw [patch_map_eq p ι hι m hm hτ hT]
    exact composite_kernel _ _ x (fundamentalGroup_map_homeomorph_injective _ _)
  rw [hker s hs hTs, hker t ht hTt]
  have h1 := patch_kernel_const p ι hι
    ((F.tower.history p.n).toHistory.activeStage (patchTime p hs))
    (p.stages (patchTime p hs) hs).1 (p.stages (patchTime p hs) hs).2 hs ht x
  refine h1.trans ?_
  exact kernel_survivor_indep (F.tower.history p.n).toHistory p.first p.last p.ordered
    (patchTorusMap p ι hι t) x _ _ (p.stages (patchTime p hs) hs).1
    (p.stages (patchTime p hs) hs).2 (p.stages (patchTime p ht) ht).1
    (p.stages (patchTime p ht) ht).2

theorem kernel_const_Ici [PreconnectedSpace X] (ι : C(X, H.Carrier))
    (m : ∀ t : ℝ, T₀ ≤ t → C(X, (postStage F.observation t).Carrier))
    (hm : ∀ t (hT : T₀ ≤ t) y, m t hT y = f t hT (ι y))
    (hpatch : ∀ τ : ℝ, T₀ ≤ τ → ∃ (x₀ : H.Carrier)
      (p : PersistentModelPatch F H T₀ α domain f τ x₀), ∀ y, ι y ∈ p.neighborhood)
    (x : X) {s t : ℝ} (hs : T₀ ≤ s) (ht : T₀ ≤ t) :
    (FundamentalGroup.map (m s hs) x).ker = (FundamentalGroup.map (m t ht) x).ker := by
  let K : Ici T₀ → Subgroup (FundamentalGroup X x) :=
    fun τ => (FundamentalGroup.map (m τ.1 τ.2) x).ker
  have hloc : IsLocallyConstant K := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro τ0
    obtain ⟨x₀, p, hp⟩ := hpatch τ0.1 τ0.2
    have hmem : τ0 ∈ (Subtype.val ⁻¹' Ioo p.a p.b : Set (Ici T₀)) := ⟨p.before, p.after⟩
    filter_upwards [(isOpen_Ioo.preimage continuous_subtype_val).mem_nhds hmem] with τ hτ
    exact patch_kernel_const_across_events p ι hp m hm hτ ⟨p.before, p.after⟩ τ.2 τ0.2 x
  have : PreconnectedSpace (Ici T₀) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  exact hloc.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩

end Patch

end DifferentialGeometry.RicciFlow.LongTime
