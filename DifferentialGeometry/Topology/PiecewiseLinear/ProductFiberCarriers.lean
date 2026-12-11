module

public import DifferentialGeometry.Topology.PiecewiseLinear.AnnularFillingInTubeModel
public import DifferentialGeometry.Topology.PiecewiseLinear.FillingLongitudes

public section

public section

open Set DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem _root_.DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto.not_nullhomotopic_inclusion_in_solid_torus
    {X : Type*} [TopologicalSpace X] {J S : Set X}
    (hcarry : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto J S) (hJ : J.Nonempty)
    (hS : IsTopologicalSolidTorus S) (hJS : J ⊆ S) :
    ¬ (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic := by
  intro hn
  obtain ⟨x, hx⟩ := hJ
  let i : C(J, S) := ⟨inclusion hJS, continuous_inclusion hJS⟩
  let e := hS.fundamentalGroupEquivInt (i ⟨x, hx⟩)
  obtain ⟨a, ha⟩ := hcarry.2 hJS ⟨x, hx⟩ (e.symm (Multiplicative.ofAdd (1 : ℤ)))
  have hone := fundamentalGroup_map_eq_one_of_nullhomotopic i hn ⟨x, hx⟩ a
  have hbad := congrArg (fun z => (e z).toAdd) (ha.symm.trans hone)
  rw [MulEquiv.apply_symm_apply, e.map_one] at hbad
  exact (one_ne_zero : (1 : ℤ) ≠ 0) hbad

theorem IsPLHomeomorphInto.not_nullhomotopic_model_longitude_of_carrying_image
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P C J : Set (EuclideanSpace ℝ (Fin 3))} {S : Set M}
    {u : EuclideanSpace ℝ (Fin 3) → M} (hu : IsPLHomeomorphInto 3 u P)
    (hC : IsCombinatorialSolidTorus C) (hCP : C ⊆ P) (hJ : J.Nonempty) (hJC : J ⊆ C)
    (hS : IsTopologicalSolidTorus S) (hCS : u '' C ⊆ S)
    (hcarry : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto (u '' J) S) :
    ¬ (⟨inclusion hJC, continuous_inclusion hJC⟩ : C(J, C)).Nullhomotopic := by
  have huC := (hu.isPLOn.mono_of_isPolyhedron hC.isPolyhedron hCP).isPLHomeomorphInto_model
    hC.isPolyhedron.isCompact (hu.injOn.mono hCP)
  have himage : IsTopologicalSolidTorus (u '' C) :=
    hC.1.image_of_continuousOn_injOn huC.continuousOn huC.injOn
  have hcarry' := hcarry.of_intermediate_solid_torus himage hS (image_mono hJC) hCS
  have hmodel := huC.carriesFundamentalGroupOnto_of_image_of_subset hC.isPolyhedron.isCompact hJC hcarry'
  exact hmodel.not_nullhomotopic_inclusion_in_solid_torus hJ hC.1 hJC

end DifferentialGeometry.Topology.PiecewiseLinear

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem carriesFundamentalGroupOnto_prod_fiber_of_isPathConnected
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] {J : Set X} {Q : Set Y} {S : Set Z}
    (hJ : IsCompact J) (hQ : IsPathConnected Q) {f : X × Y → Z}
    (hf : ContinuousOn f (J ×ˢ Q)) (hfS : MapsTo f (J ×ˢ Q) S)
    {q₀ : Y} (hq₀ : q₀ ∈ Q) (hinj : InjOn (fun x => f (x, q₀)) J)
    (hgen : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto (f '' (J ×ˢ {q₀})) S)
    {q : Y} (hq : q ∈ Q) : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto (f '' (J ×ˢ {q})) S := by
  obtain ⟨γ, hγ⟩ := hQ.joinedIn q hq q₀ hq₀
  let F : X × ℝ → Z := fun p => f (p.1, γ (projIcc 0 1 zero_le_one p.2))
  have hF : ContinuousOn F (J ×ˢ Icc 0 1) := by
    apply hf.comp
      (continuous_fst.prodMk
        (γ.continuous.comp (continuous_projIcc.comp continuous_snd))).continuousOn
    exact fun p hp => ⟨hp.1, hγ _⟩
  have hFS : MapsTo F (J ×ˢ Icc 0 1) S := fun p hp => hfS ⟨hp.1, hγ _⟩
  have hzero : (fun x => F (x, (0 : ℝ))) = fun x => f (x, q) := by
    funext x
    change f (x, γ (projIcc 0 1 zero_le_one 0)) = f (x, q)
    rw [projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]
    exact congrArg (fun y => f (x, y)) γ.source
  have hone : (fun x => F (x, (1 : ℝ))) = fun x => f (x, q₀) := by
    funext x
    change f (x, γ (projIcc 0 1 zero_le_one 1)) = f (x, q₀)
    rw [projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩]
    exact congrArg (fun y => f (x, y)) γ.target
  have h := carriesFundamentalGroupOnto_image_zero_of_image_one hJ hF hFS
    (hone.symm ▸ hinj) (by simpa only [hone, prod_singleton, image_image] using hgen)
  simpa only [hzero, prod_singleton, image_image] using h

theorem IsPLHomeomorphInto.carriesFundamentalGroupOnto_all_product_fibers
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P B J Q : Set (EuclideanSpace ℝ (Fin 3))} {S : Set M}
    {u : EuclideanSpace ℝ (Fin 3) → M} (hu : IsPLHomeomorphInto 3 u P)
    (hBP : B ⊆ P) (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    {f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3)} (hf : IsPLHomeomorphOn f (J ×ˢ Q) B)
    (hBS : u '' B ⊆ S) {q₀ : EuclideanSpace ℝ (Fin 3)} (hq₀ : q₀ ∈ Q)
    (hgen : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto ((u ∘ f) '' (J ×ˢ {q₀})) S)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Q) :
    DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto ((u ∘ f) '' (J ×ˢ {q})) S := by
  apply carriesFundamentalGroupOnto_prod_fiber_of_isPathConnected hJ.isPolyhedron.isCompact
    hQ.isPathConnected_one
    (hu.continuousOn.comp hf.isPiecewiseAffineOn.continuousOn
      fun x hx => hBP (hf.bijOn.mapsTo hx))
    (fun x hx => hBS ⟨f x, hf.bijOn.mapsTo hx, rfl⟩) hq₀ ?_ hgen hq
  intro x hx y hy hxy
  exact congrArg Prod.fst (hf.bijOn.injOn ⟨hx, hq₀⟩ ⟨hy, hq₀⟩
    (hu.injOn (hBP (hf.bijOn.mapsTo ⟨hx, hq₀⟩))
      (hBP (hf.bijOn.mapsTo ⟨hy, hq₀⟩)) hxy))

theorem IsPLHomeomorphInto.not_nullhomotopic_all_model_product_fibers
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P C J Q : Set (EuclideanSpace ℝ (Fin 3))} {S : Set M}
    {u : EuclideanSpace ℝ (Fin 3) → M} (hu : IsPLHomeomorphInto 3 u P)
    (hC : IsCombinatorialSolidTorus C) (hCP : C ⊆ P)
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    {f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3)} (hf : IsPLHomeomorphOn f (J ×ˢ Q) (frontier C))
    (hS : IsTopologicalSolidTorus S) (hCS : u '' C ⊆ S)
    {q₀ : EuclideanSpace ℝ (Fin 3)} (hq₀ : q₀ ∈ Q)
    (hgen : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto ((u ∘ f) '' (J ×ˢ {q₀})) S)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Q) :
    IsPLSphere 1 (f '' (J ×ˢ {q})) ∧ f '' (J ×ˢ {q}) ⊆ C ∧
      ∀ hLC : f '' (J ×ˢ {q}) ⊆ C,
        ¬ (⟨inclusion hLC, continuous_inclusion hLC⟩ : C(f '' (J ×ˢ {q}), C)).Nullhomotopic := by
  have hfront : frontier C ⊆ C := hC.isPolyhedron.isClosed.frontier_subset
  have hsub : J ×ˢ {q} ⊆ J ×ˢ Q := prod_mono_right (singleton_subset_iff.mpr hq)
  have hprod : IsPLHomeomorphOn (fun x => (x, q)) J (J ×ˢ {q}) := by
    let ι := (AffineMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod
      (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) q)
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hJ.isPolyhedron
      ((isPiecewiseAffineOn_of_affine ι isOpen_univ).mono_of_isPolyhedron
        hJ.isPolyhedron (subset_univ _))
    exact ⟨fun _ hx => ⟨hx, rfl⟩, fun _ _ _ _ heq => congrArg Prod.fst heq,
      fun y hy => ⟨y.1, hy.1, Prod.ext rfl hy.2.symm⟩⟩
  have hL : IsPLSphere 1 (f '' (J ×ˢ {q})) :=
    (hJ.of_isPLHomeomorphOn hprod).of_isPLHomeomorphOn
      (hf.restrict (hJ.isPolyhedron.prod (isHPolytope_singleton q).isPolyhedron) hsub)
  have hLC : f '' (J ×ˢ {q}) ⊆ C :=
    (image_mono hsub).trans (hf.image_eq ▸ hfront)
  have hcarry := hu.carriesFundamentalGroupOnto_all_product_fibers
    (hfront.trans hCP) hJ hQ hf ((image_mono hfront).trans hCS) hq₀ hgen hq
  rw [image_comp] at hcarry
  exact ⟨hL, hLC, fun hLC' =>
    hu.not_nullhomotopic_model_longitude_of_carrying_image hC hCP hL.nonempty hLC' hS hCS
      hcarry⟩

end DifferentialGeometry.Topology.PiecewiseLinear
