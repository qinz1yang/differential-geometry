module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.TubeSystemCoreRetraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryKernelParent

public section

section SurgeryExteriorParentInjSource

set_option autoImplicit false

noncomputable section
open Set Manifold DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem injective_coreComponent_exterior {P Q D N : EventData.OrientedThreeStage.{u}}
    (E : Surgery.SmoothCutCapTransition P Q D N) (O : Set P.Carrier) (hO : IsOpen O)
    (hOc : O ⊆ E.trace.tubes.core) [LocallyPathConnectedSpace ↥Oᶜ] (z : ↥Oᶜ)
    (hz : z.1 ∈ E.trace.tubes.core) :
    Function.Injective (FundamentalGroup.map
      (subsetToAmbient (connectedComponentIn {y : ↥Oᶜ | y.1 ∈ E.trace.tubes.core} z))
      ⟨z, mem_connectedComponentIn hz⟩) := by
  classical
  let T := E.trace.tubes
  have hopen : ∀ a, IsOpen (T.removedBand a) := E.removedBand_isOpen
  let : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
  have hsm : ∀ a : T.Index, IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a) :=
    E.tube_smooth
  let : SimplyConnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) := sphereTwoSimplyConnectedSpace
  let : Finite T.Index := T.finiteIndex.finite
  let cc := fun a => T.middleSphereCollar a (hopen a)
  have hnotcore : ∀ a, ∀ y ∈ T.removedBand a, y ∉ T.core := fun a y hy hc =>
    hc (mem_iUnion.mpr ⟨a, hy⟩)
  have hnotO : ∀ a, ∀ p : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ, (cc a).toFun p ∈ Oᶜ := by
    intro a p h
    have : (cc a).toFun p ∈ T.removedBand a := by
      rw [← T.middleSphereCollar_range a (hopen a)]; exact ⟨p, rfl⟩
    exact hnotcore a _ this (hOc h)
  let e' : T.Index → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → ↥Oᶜ := fun a y => ⟨(cc a).toFun (y, 0), hnotO a _⟩
  let c' : ∀ a, TwoSidedCollarSeparation.TwoSidedCollar (e' a) := fun a =>
    { toFun := fun p => ⟨(cc a).toFun p, hnotO a p⟩
      isOpenEmbedding_toFun := by
        refine ⟨(cc a).isOpenEmbedding_toFun.isEmbedding.codRestrict _ _, ?_⟩
        have : range (fun p : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × ℝ => (⟨(cc a).toFun p, hnotO a p⟩ : ↥Oᶜ)) =
            Subtype.val ⁻¹' (cc a).range := by
          ext y
          constructor
          · rintro ⟨p, rfl⟩; exact ⟨p, rfl⟩
          · rintro ⟨p, hp⟩; exact ⟨p, Subtype.ext hp⟩
        rw [this]
        exact (cc a).isOpenEmbedding_toFun.isOpen_range.preimage continuous_subtype_val
      zero_eq := fun s => rfl }
  have hrange : ∀ a, ∀ y ∈ (c' a).range, y.1 ∈ T.removedBand a := by
    rintro a y ⟨p, rfl⟩
    rw [← T.middleSphereCollar_range a (hopen a)]; exact ⟨p, rfl⟩
  have hdisj : Pairwise fun a b => Disjoint (c' a).range (c' b).range := by
    intro a b hab
    rw [Set.disjoint_left]
    intro y hya hyb
    exact Set.disjoint_left.mp (T.disjoint hab)
      (Set.image_subset_range (T.tube a) _ (hrange a y hya))
      (Set.image_subset_range (T.tube b) _ (hrange b y hyb))
  set A : Set ↥Oᶜ := (⋃ i, Set.range (e' i))ᶜ with hAdef
  set coreY : Set ↥Oᶜ := {y | y.1 ∈ T.core} with hcoreY
  have hcoreA : coreY ⊆ A := by
    intro y hy hyU
    obtain ⟨a, u, rfl⟩ := mem_iUnion.mp hyU
    have : (cc a).toFun (u, 0) ∈ T.removedBand a := by
      rw [← T.middleSphereCollar_range a (hopen a)]; exact ⟨_, rfl⟩
    exact hnotcore a _ this hy
  have hK := injective_component_compl_collars c' hdisj z (hcoreA hz)
  set K : Set ↥Oᶜ := connectedComponentIn A z with hKdef
  set C : Set ↥Oᶜ := connectedComponentIn coreY z with hCdef
  have hzK : z ∈ K := mem_connectedComponentIn (hcoreA hz)
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hCK : C ⊆ K :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hzC
      ((connectedComponentIn_subset _ _).trans hcoreA)
  have hKA : K ⊆ A := connectedComponentIn_subset A z
  have hCc : C ⊆ coreY := connectedComponentIn_subset _ _
  let ι : C(↥C, ↥K) := ⟨fun y => ⟨y.1, hCK y.2⟩,
    (continuous_subtype_val.subtype_mk _)⟩
  have : ConnectedSpace K :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponentIn_iff.mpr (hcoreA hz))
  have hpc : ∀ y : K, y.1.1 ∈ T.puncturedCore := by
    intro y hmem
    obtain ⟨a, w, hw, hwy⟩ := mem_iUnion.mp hmem
    apply hKA y.2
    refine mem_iUnion.mpr ⟨a, w.1, ?_⟩
    apply Subtype.ext
    have : (cc a).toFun (w.1, 0) = T.tube a (w.1, ⟨0, by norm_num⟩) :=
      T.middleSphereCollar_zero a (hopen a) w.1
    have hw2 : w = (w.1, ⟨0, by norm_num⟩) := Prod.ext rfl (Subtype.ext hw)
    change (cc a).toFun (w.1, 0) = _
    rw [this, ← hwy, ← hw2]
  have hcoreFun : Continuous fun y : K => T.coreFun ((1 : I), y.1.1) :=
    (T.continuous_coreFun hsm).comp
      ((continuous_const.prodMk ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hpc)) :
        Continuous fun y : K => ((1 : I), (⟨y.1.1, hpc y⟩ : T.puncturedCore)))
  have hwO : ∀ y : K, T.coreFun ((1 : I), y.1.1) ∈ Oᶜ := fun y =>
    DifferentialGeometry.Topology.ThreeManifold.TubeSystem.coreFun_one_not_mem T hO hOc (hpc y) y.1.2
  have hwcore : ∀ y : K, T.coreFun ((1 : I), y.1.1) ∈ T.core := fun y =>
    T.coreFun_mem_core (p := ((1 : I), y.1.1)) (hpc y)
  let g : C(↥K, ↥Oᶜ) := ⟨fun y => ⟨T.coreFun ((1 : I), y.1.1), hwO y⟩,
    hcoreFun.subtype_mk _⟩
  have hgz : g ⟨z, hzK⟩ = z :=
    Subtype.ext (T.coreFun_eq_self_of_mem_core hz 1)
  have hgrange : ∀ y : K, g y ∈ C := by
    intro y
    have hpcon : IsPreconnected (Set.range g) := isPreconnected_range g.continuous
    have := hpcon.subset_connectedComponentIn (x := g ⟨z, hzK⟩) ⟨_, rfl⟩
      (show Set.range g ⊆ coreY by rintro _ ⟨w, rfl⟩; exact hwcore w) ⟨y, rfl⟩
    rw [hgz] at this
    exact this
  let r : C(↥K, ↥C) := ⟨fun y => ⟨g y, hgrange y⟩, g.continuous.subtype_mk _⟩
  have hri : Function.LeftInverse r ι := by
    intro y
    apply Subtype.ext
    apply Subtype.ext
    exact T.coreFun_eq_self_of_mem_core (hCc y.2) 1
  have h1 : Function.Injective (FundamentalGroup.map ι ⟨z, hzC⟩) :=
    injective_fundamentalGroup_map_of_leftInverse ι r hri _
  have h2 : Function.Injective (FundamentalGroup.map (subsetToAmbient K) (ι ⟨z, hzC⟩)) := hK
  exact fundamentalGroup_map_comp_injective ι (subsetToAmbient K) _ h1 h2

end DifferentialGeometry.RicciFlow.LongTime

end
end SurgeryExteriorParentInjSource

set_option autoImplicit false

noncomputable section
open Set Manifold DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

theorem kernel_le_exterior_of_regularCrossing {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : EventData.MetricCutCapEvent P Q a s) (OP : Set P.Carrier) (OQ : Set Q.Carrier)
    (hOP : IsOpen OP) [LocallyPathConnectedSpace ↥OPᶜ]
    (hP : ∀ p ∈ OP, ∃ q, E.RegularCrossing p q)
    (hQ : ∀ q ∈ OQ, ∃ p, E.RegularCrossing p q)
    (hQP : ∀ q ∈ OQ, ∀ p, E.RegularCrossing p q → p ∈ OP)
    {X : Type v} [TopologicalSpace X] [PreconnectedSpace X]
    (u : C(X, ↥OPᶜ)) (v : C(X, ↥OQᶜ))
    (hcross : ∀ y, E.RegularCrossing (u y).1 (v y).1) (x : X) :
    (FundamentalGroup.map u x).ker ≤ (FundamentalGroup.map v x).ker := by
  classical
  let Etr := E.transition
  let T := Etr.trace.tubes
  have hcr : ∀ {p : P.Carrier} {q : Q.Carrier}, E.RegularCrossing p q →
      ∃ w : E.old, w.1.1 = p ∧ E.oldOutput w = q := by
    intro p q h
    obtain ⟨w, -, h1, h2⟩ := h
    exact ⟨w, h1, h2⟩
  have hOc : OP ⊆ T.core := by
    intro p hp
    obtain ⟨q, hq⟩ := hP p hp
    obtain ⟨w, hw, -⟩ := hcr hq
    rw [← hw]; exact w.1.2
  let pc : C(T.core, Q.Carrier ⊕ E.discarded.Carrier) :=
    ⟨fun c => Etr.trace.presentation (Etr.trace.capping.coreInclusion c),
      Etr.trace.presentation.continuous.comp Etr.trace.capping.coreInclusion.continuous⟩
  have hpcinj : Function.Injective pc := fun c c' h =>
    Etr.trace.capping.coreEmbedding.injective (Etr.trace.presentation.injective h)
  have hpcw : ∀ w : E.old, pc w.1 = Sum.inl (E.oldOutput w) := fun w => E.oldOutput_eq w
  let R : Set T.core := pc ⁻¹' range Sum.inl
  have hR : IsClopen R := ⟨isClosed_range_inl.preimage pc.continuous,
    isOpen_range_inl.preimage pc.continuous⟩
  have hu1 : ∀ y, ∃ w : E.old, w.1.1 = (u y).1 ∧ E.oldOutput w = (v y).1 := fun y => hcr (hcross y)
  have hucore : ∀ y, (u y).1 ∈ T.core := fun y => by
    obtain ⟨w, hw, -⟩ := hu1 y; rw [← hw]; exact w.1.2
  set Y := ↥OPᶜ
  let coreY : Set Y := {y | y.1 ∈ T.core}
  have hxc : u x ∈ coreY := hucore x
  let C : Set Y := connectedComponentIn coreY (u x)
  have hxC : u x ∈ C := mem_connectedComponentIn hxc
  have huC : ∀ y, u y ∈ C := by
    intro y
    have hpc : IsPreconnected (range u) := isPreconnected_range u.continuous
    have := hpc.subset_connectedComponentIn (x := u x) ⟨x, rfl⟩
      (show range u ⊆ coreY by rintro _ ⟨y, rfl⟩; exact hucore y) ⟨y, rfl⟩
    exact this
  let a' : C(X, ↥C) := ⟨fun y => ⟨u y, huC y⟩, u.continuous.subtype_mk _⟩
  have hinj : Function.Injective (FundamentalGroup.map (subsetToAmbient C) (a' x)) :=
    injective_coreComponent_exterior Etr (OP) hOP hOc (u x) hxc
  let jA : C(↥C, Y) := subsetToAmbient C
  have hCc : ∀ c : ↥C, c.1.1 ∈ T.core := fun c => connectedComponentIn_subset coreY (u x) c.2
  let tc : C(↥C, T.core) := ⟨fun c => ⟨c.1.1, hCc c⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hret : ∀ c : ↥C, tc c ∈ R := by
    have : ConnectedSpace ↥C :=
      isConnected_iff_connectedSpace.mp (isConnected_connectedComponentIn_iff.mpr hxc)
    have hpc : IsPreconnected (range tc) := isPreconnected_range tc.continuous
    obtain ⟨w, hw, hwo⟩ := hu1 x
    have h0 : tc (a' x) ∈ R := by
      have : tc (a' x) = w.1 := Subtype.ext hw.symm
      rw [this]
      exact ⟨_, (hpcw w).symm⟩
    have := hpc.subset_isClopen hR ⟨tc (a' x), ⟨a' x, rfl⟩, h0⟩
    intro c
    exact this ⟨c, rfl⟩
  choose q hq using fun c : ↥C => hret c
  have hqc : Continuous q := by
    rw [(Topology.IsEmbedding.inl (X := Q.Carrier) (Y := E.discarded.Carrier)).continuous_iff]
    have : (Sum.inl ∘ q : ↥C → Q.Carrier ⊕ E.discarded.Carrier) = fun c => pc (tc c) := by
      funext c; exact (hq c)
    rw [this]
    exact pc.continuous.comp tc.continuous
  have hqO : ∀ c : ↥C, q c ∈ OQᶜ := by
    intro c hc
    obtain ⟨p, hp⟩ := hQ _ hc
    obtain ⟨w, hw, hwo⟩ := hcr hp
    have h1 : pc w.1 = Sum.inl (q c) := by rw [hpcw, hwo]
    have h2 : w.1 = tc c := hpcinj (h1.trans (hq c))
    have h3 : p = c.1.1 := by rw [← hw, h2]; rfl
    exact c.1.2 (h3 ▸ hQP _ hc p hp)
  let jB : C(↥C, ↥OQᶜ) := ⟨fun c => ⟨q c, hqO c⟩, hqc.subtype_mk _⟩
  have hv : v = jB.comp a' := by
    ext y
    obtain ⟨w, hw, hwo⟩ := hu1 y
    have h1 : pc w.1 = Sum.inl (v y).1 := by rw [hpcw, hwo]
    have h2 : tc (a' y) = w.1 := Subtype.ext hw.symm
    have h3 : Sum.inl (q (a' y)) = (Sum.inl (v y).1 : Q.Carrier ⊕ E.discarded.Carrier) := by
      rw [← h1, ← h2]; exact hq _
    exact (Sum.inl.inj h3).symm
  have hu : u = jA.comp a' := rfl
  intro g hg
  have hg' : g ∈ (FundamentalGroup.map (jA.comp a') x).ker := by rw [← hu]; exact hg
  have hker := composite_kernel a' jA x hinj
  rw [hker] at hg'
  rw [hv]
  have := (composite_kernel a' jB x)
  rw [fundamentalGroup_map_comp, MonoidHom.mem_ker, MonoidHom.comp_apply]
  rw [MonoidHom.mem_ker] at hg'
  rw [hg', map_one]

end DifferentialGeometry.RicciFlow.LongTime
