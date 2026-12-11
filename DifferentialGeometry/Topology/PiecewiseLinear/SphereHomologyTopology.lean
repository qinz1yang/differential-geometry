module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereTopHomology
public import DifferentialGeometry.Topology.Homology.FirstHomologyProduct
public import DifferentialGeometry.Topology.Manifold.Boundary.InteriorHomology
public import DifferentialGeometry.Topology.PiecewiseLinear.NontrivialKernelInSolidTorus
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import DifferentialGeometry.Topology.Simplex.NormedBall
public import DifferentialGeometry.Topology.ThreeManifold.TorusCurve

public section

section PLSphereHomology

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLSphere.nonempty_integralSingularHomology_one_equiv_int
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set E} (hJ : IsPLSphere 1 J) :
    Nonempty (integralSingularHomology 1 J ≃ₗ[ℤ] ℤ) := by
  obtain ⟨f, hf⟩ := hJ
  let β : stdSimplexBoundary 2 ≃ₜ DifferentialGeometry.Simplex.boundary (Fin 3) :=
    { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let e : J ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (hf.homeomorph.symm.trans β).trans
      (DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin 2) ℝ).symm)
  exact ⟨(integralSingularHomologyHomotopyEquiv 1 e.toHomotopyEquiv).trans
    (integralSphereTopHomologyEquiv 0 (EuclideanSpace ℝ (Fin 2)) (by simp))⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end PLSphereHomology

section NonseparatingPolygonHomologySummand

open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem exists_homeomorph_pinned_product {T G J Q : Set E3}
    {f : E3 × E3 → E3} (hf : IsPLHomeomorphOn f (J ×ˢ Q) T)
    {q : E3} (hq : q ∈ Q) (hfib : f '' (J ×ˢ {q}) = G) (hGT : G ⊆ T) :
    ∃ e : T ≃ₜ G × Q, ∀ x : G, e (inclusion hGT x) = (x, ⟨q, hq⟩) := by
  let e₀ : J × Q ≃ₜ T := (Homeomorph.Set.prod J Q).symm.trans hf.homeomorph
  let q₀ : Q := ⟨q, hq⟩
  let i : C(G, T) := ⟨inclusion hGT, continuous_inclusion hGT⟩
  have hmem (x : J) : (e₀ (x, q₀) : E3) ∈ G := by
    rw [← hfib]
    exact ⟨(x, q), ⟨x.2, rfl⟩, rfl⟩
  have hsnd (x : G) : (e₀.symm (i x)).2 = q₀ := by
    obtain ⟨z, hz, hez⟩ := hfib.symm.subset x.2
    have hzq : z.2 = q := hz.2
    have he : e₀ (⟨z.1, hz.1⟩, q₀) = i x := by
      apply Subtype.ext
      change f (z.1, q) = x
      rw [← hzq]
      exact hez
    rw [← he, e₀.symm_apply_apply]
  let k : J ≃ₜ G :=
    { toFun := fun x => ⟨e₀ (x, q₀), hmem x⟩
      invFun := fun x => (e₀.symm (i x)).1
      left_inv := fun x => by
        change (e₀.symm (e₀ (x, q₀))).1 = x
        rw [e₀.symm_apply_apply]
      right_inv := fun x => by
        apply Subtype.ext
        change (e₀ ((e₀.symm (i x)).1, q₀) : E3) = x
        rw [← hsnd x, Prod.mk.eta, e₀.apply_symm_apply]
        rfl
      continuous_toFun := ((continuous_subtype_val.comp e₀.continuous).comp
        (continuous_id.prodMk continuous_const)).subtype_mk _
      continuous_invFun := (e₀.symm.continuous.comp i.continuous).fst }
  let e : T ≃ₜ G × Q := e₀.symm.trans (k.prodCongr (Homeomorph.refl Q))
  refine ⟨e, fun x => ?_⟩
  apply Prod.ext
  · change k ((e₀.symm (i x)).1) = x
    exact k.apply_symm_apply x
  · exact hsnd x

theorem IsPLTorus.exists_firstHomology_equiv_prod_of_nonseparating {T G : Set E3}
    (hT : IsPLTorus T) (hG : IsPLSphere 1 G) (hGT : G ⊆ T)
    (hnonsep : IsPreconnected (T \ G)) :
    ∃ e : integralSingularHomology 1 T ≃ₗ[ℤ] integralSingularHomology 1 G × ℤ,
      ∀ a : integralSingularHomology 1 G,
        e (integralSingularHomologyMap 1
          (⟨inclusion hGT, continuous_inclusion hGT⟩ : C(G, T)) a) = (a, 0) := by
  obtain ⟨J, Q, f, q, -, hQ, hf, hq, hfib⟩ :=
    ThreeManifold.exists_product_chart_nonseparating hT hG hGT hnonsep
  obtain ⟨e, he⟩ := exists_homeomorph_pinned_product hf hq hfib hGT
  obtain ⟨eQ⟩ := hQ.nonempty_integralSingularHomology_one_equiv_int
  let _ : PathConnectedSpace G := isPathConnected_iff_pathConnectedSpace.mp hG.isPathConnected_one
  let _ : PathConnectedSpace Q := isPathConnected_iff_pathConnectedSpace.mp hQ.isPathConnected_one
  let i : C(G, T) := ⟨inclusion hGT, continuous_inclusion hGT⟩
  let j : C(G, G × Q) := ⟨fun x => (x, ⟨q, hq⟩), continuous_id.prodMk continuous_const⟩
  have hei : (e : C(T, G × Q)).comp i = j := ContinuousMap.ext he
  let eP := ((AddEquiv.refl (integralSingularHomology 1 G)).prodCongr eQ.toAddEquiv)
  let eH := (integralSingularHomologyHomotopyEquiv 1 e.toHomotopyEquiv).trans
    integralSingularHomologyOneProdEquiv
  refine ⟨(eH.toAddEquiv.trans eP).toIntLinearEquiv, ?_⟩
  intro a
  change eP
    (integralSingularHomologyOneProdEquiv
      (integralSingularHomologyMap 1 (e : C(T, G × Q))
        (integralSingularHomologyMap 1 i a))) = (a, 0)
  rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hei,
    integralSingularHomologyOneProdEquiv_apply]
  have hfst : ContinuousMap.fst.comp j = ContinuousMap.id G := rfl
  have hsnd : ContinuousMap.snd.comp j = ContinuousMap.const G (⟨q, hq⟩ : Q) := rfl
  rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hfst,
    integralSingularHomologyMap_id, LinearMap.id_apply,
    ← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hsnd,
    integralSingularHomologyMap_const 1 one_ne_zero, LinearMap.zero_apply]
  exact Prod.ext rfl (map_zero eQ)

theorem IsPLTorus.exists_homotopic_inclusion_in_complement {T G : Set E3}
    (hT : IsPLTorus T) (hG : IsPLSphere 1 G) (hGT : G ⊆ T)
    (hnonsep : IsPreconnected (T \ G)) :
    ∃ j : C(G, ↥(T \ G)),
      ContinuousMap.Homotopic
        ((⟨inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩ : C(↥(T \ G), T)).comp j)
        (⟨inclusion hGT, continuous_inclusion hGT⟩ : C(G, T)) := by
  obtain ⟨J, Q, f, q, -, hQ, hf, hq, hfib⟩ :=
    ThreeManifold.exists_product_chart_nonseparating hT hG hGT hnonsep
  obtain ⟨e, he⟩ := exists_homeomorph_pinned_product hf hq hfib hGT
  obtain ⟨a, ha, b, hb, hab⟩ := exists_ne_mem_of_isPLSphere_one hQ
  have hne : ∃ q' : Q, q' ≠ (⟨q, hq⟩ : Q) := by
    by_cases haq : a = q
    · exact ⟨⟨b, hb⟩, fun h => hab (haq.trans (congrArg Subtype.val h).symm)⟩
    · exact ⟨⟨a, ha⟩, fun h => haq (congrArg Subtype.val h)⟩
  obtain ⟨q', hq'⟩ := hne
  let _ : PathConnectedSpace Q := isPathConnected_iff_pathConnectedSpace.mp hQ.isPathConnected_one
  obtain ⟨p⟩ := PathConnectedSpace.joined q' (⟨q, hq⟩ : Q)
  have hoff (x : G) : (e.symm (x, q') : E3) ∉ G := by
    intro hx
    have hei := he (⟨e.symm (x, q'), hx⟩ : G)
    have hval : inclusion hGT (⟨e.symm (x, q'), hx⟩ : G) = e.symm (x, q') := rfl
    rw [hval, e.apply_symm_apply] at hei
    exact hq' (congrArg Prod.snd hei)
  let j : C(G, ↥(T \ G)) :=
    ⟨fun x => ⟨e.symm (x, q'), (e.symm (x, q')).2, hoff x⟩,
      ((continuous_subtype_val.comp e.symm.continuous).comp
        (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  refine ⟨j, ⟨{
    toFun := fun z => e.symm (z.2, p z.1)
    continuous_toFun := e.symm.continuous.comp
      (continuous_snd.prodMk (p.continuous.comp continuous_fst))
    map_zero_left := fun x => by change e.symm (x, p 0) = _; rw [p.source]; rfl
    map_one_left := fun x => by
      change e.symm (x, p 1) = inclusion hGT x
      rw [p.target, ← he x, e.symm_apply_apply] }⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end NonseparatingPolygonHomologySummand

section SolidTorusInteriorHomology

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem IsTopologicalSolidTorus.integralSingularHomologyMap_interior_injective
    {S : Set E3} (hS : IsTopologicalSolidTorus S) :
    Function.Injective (integralSingularHomologyMap 1
      (⟨Set.inclusion (interior_subset : interior S ⊆ S),
        continuous_inclusion interior_subset⟩ : C(interior S, S))) := by
  obtain ⟨φ⟩ := hS
  let i : C(interior S, S) :=
    ⟨Set.inclusion interior_subset, continuous_inclusion interior_subset⟩
  let qS : C(S, Metric.sphere (0 : E2) 1) :=
    ⟨fun x => (φ x).2, continuous_snd.comp φ.continuous⟩
  let q : C(interior S, Metric.sphere (0 : E2) 1) := qS.comp i
  have h0 : (0 : E2) ∈ Metric.closedBall (0 : E2) 1 :=
    Metric.mem_closedBall_self zero_le_one
  let j : C(Metric.sphere (0 : E2) 1, interior S) :=
    ⟨fun θ => ⟨φ.symm (⟨0, h0⟩, θ),
      mem_interior_of_homeomorph_closedBall_prod_sphere φ _ θ (by simp)⟩,
      (continuous_subtype_val.comp (φ.symm.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hball (t : unitInterval) (x : interior S) :
      (1 - (t : ℝ)) • ((φ (i x)).1 : E2) ∈ Metric.closedBall (0 : E2) 1 := by
    have h1 := mem_closedBall_zero_iff.mp (φ (i x)).1.2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
    nlinarith [t.2.1, t.2.2, norm_nonneg ((φ (i x)).1 : E2)]
  have hint (t : unitInterval) (x : interior S) :
      (φ.symm (⟨_, hball t x⟩, (φ (i x)).2) : E3) ∈ interior S := by
    rcases eq_or_lt_of_le t.2.1 with ht | ht
    · have hv : (⟨(1 - (t : ℝ)) • ((φ (i x)).1 : E2), hball t x⟩ :
          Metric.closedBall (0 : E2) 1) = (φ (i x)).1 :=
        Subtype.ext (by simp [← ht])
      rw [hv, Prod.mk.eta, φ.symm_apply_apply]
      exact x.2
    · apply mem_interior_of_homeomorph_closedBall_prod_sphere
      have h1 := mem_closedBall_zero_iff.mp (φ (i x)).1.2
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
      nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr h1)]
  let F : ContinuousMap.Homotopy (ContinuousMap.id (interior S)) (j.comp q) :=
    { toFun := fun p => ⟨φ.symm (⟨_, hball p.1 p.2⟩, (φ (i p.2)).2), hint p.1 p.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (φ.symm.continuous.comp
          (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_))) _
        · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (continuous_fst.comp
              (φ.continuous.comp (i.continuous.comp continuous_snd))))
        · exact continuous_snd.comp (φ.continuous.comp (i.continuous.comp continuous_snd))
      map_zero_left := fun x => by
        apply Subtype.ext
        have hv : (⟨(1 - ((0 : unitInterval) : ℝ)) • ((φ (i x)).1 : E2),
            hball 0 x⟩ : Metric.closedBall (0 : E2) 1) = (φ (i x)).1 :=
          Subtype.ext (by simp)
        change (φ.symm (⟨_, hball 0 x⟩, (φ (i x)).2) : E3) = x
        rw [hv, Prod.mk.eta, φ.symm_apply_apply]
        rfl
      map_one_left := fun x => by
        apply Subtype.ext
        have hv : (⟨(1 - ((1 : unitInterval) : ℝ)) • ((φ (i x)).1 : E2),
            hball 1 x⟩ : Metric.closedBall (0 : E2) 1) = ⟨0, h0⟩ :=
          Subtype.ext (by simp)
        change (φ.symm (⟨_, hball 1 x⟩, (φ (i x)).2) : E3) =
          φ.symm (⟨0, h0⟩, (φ (i x)).2)
        rw [hv] }
  exact DifferentialGeometry.Topology.injective_integralSingularHomologyMap_of_homotopy_leftInverse
    i qS j 1 ⟨F⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end SolidTorusInteriorHomology
