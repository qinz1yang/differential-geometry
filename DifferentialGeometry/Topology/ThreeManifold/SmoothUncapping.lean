module

public import DifferentialGeometry.Topology.Manifold.ClosedBall.Diffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.CapBoundaryExtension
public import DifferentialGeometry.Topology.ThreeManifold.CapCollarMatching
public import DifferentialGeometry.Topology.ThreeManifold.UncappingReparametrization
public import DifferentialGeometry.Topology.Quotient.Relation
public import DifferentialGeometry.Topology.ThreeManifold.UncappingLocalMap
public import DifferentialGeometry.Topology.ThreeManifold.UncappingInteriorCover

@[expose] public section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "Half" => Ico (0 : ℝ) (1 / 2)

local instance CapNormalization.capClosedCellCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
private local instance capClosedCellSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) := Handle.closedCellIsManifold 2

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T) (b : T.Boundary)

private theorem radialPartialDiffeomorph_eq_cap
    (d : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (C.cap b ∘ sphereToClosedCell)) (v : S2)
    (hdin : ∀ (p : S2 × symmetricOpenInterval d.radius), 0 ≤ p.2.val →
      ∃ x : ClosedCell 3, x.val = (1 - p.2.val) • p.1.val ∧ d.toFun p = C.cap b x)
    (x : ClosedCell 3) (hx : x.val ∈ (d.radialPartialDiffeomorph v).source) :
    d.radialPartialDiffeomorph v x.val = C.cap b x := by
  obtain ⟨hxne, ht⟩ := (d.mem_radialPartialDiffeomorph_source_iff v x.val).mp hx
  let z := Manifold.sphereDirection v x.val
  have h := d.radialPartialDiffeomorph_apply v z ‖x.val‖ (norm_pos_iff.mpr hxne) ht
  rw [Manifold.norm_smul_sphereDirection v hxne] at h
  obtain ⟨y, hy, hd⟩ := hdin (z, ⟨1 - ‖x.val‖, ht⟩) (sub_nonneg.mpr x.property)
  have hyx : y = x := by
    apply Subtype.ext
    rw [hy]
    dsimp only
    rw [sub_sub_cancel]
    exact Manifold.norm_smul_sphereDirection v hxne
  exact h.trans (hyx ▸ hd)

theorem exists_cap_normalization (v : S2) :
    ∃ (B : ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
      (e : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (C.cap b ∘ sphereToClosedCell)),
      (∀ x : ClosedCell 3, ‖x.val‖ ≤ 1 / 2 → B x = x) ∧
      (∀ z : S2, B (sphereToClosedCell z) = sphereToClosedCell z) ∧
      (∃ he : e.radius ≤ 1 / 2, ∀ (p : S2 × symmetricOpenInterval e.radius) (hp : 0 ≤ p.2.val),
        e.toFun p = C.coreInclusionHalfCollar b
          (p.1, ⟨p.2.val, hp, p.2.property.2.trans_le he⟩)) ∧
      ∃ V : Set E3, IsOpen V ∧ sphere (0 : E3) 1 ⊆ V ∧
        (∀ x : ClosedCell 3, x.val ∈ V → x.val ∈ (e.reverse.radialPartialDiffeomorph v).source ∧
          C.cap b (B x) = e.reverse.radialPartialDiffeomorph v x.val) ∧
        (∀ x : ClosedCell 3, x.val ∈ V → C.coreBoundaryExtension b e v (C.cap b (B x)) =
          T.radialTube b.1 (C.attaching b) b.2 v x.val) ∧
        ∀ z : S2, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (C.coreBoundaryExtension b e v)
          (C.cap b (sphereToClosedCell z)) := by
  obtain ⟨d, e, _, he, hdin, heq, D, V, hV, hSV, hdom, hmatch, hfixS, hball, hfix, _⟩ :=
    C.exists_cap_core_collar_matching b v
  let B := Manifold.closedCellDiffeomorph D hball
  have hcap (x : ClosedCell 3) (hx : x.val ∈ V) :
      C.cap b (B x) = e.reverse.radialPartialDiffeomorph v x.val := by
    have hd : d.radialPartialDiffeomorph v (B x).val = C.cap b (B x) :=
      radialPartialDiffeomorph_eq_cap C b d v hdin (B x) (hdom x.val hx).2
    exact hd.symm.trans (hmatch x.val hx)
  refine ⟨B, e, ?_, ?_, ⟨he, heq⟩, V, hV, hSV, ?_, ?_,
    C.isLocalDiffeomorphAt_coreBoundaryExtension b e v⟩
  · intro x hx
    apply Subtype.ext
    exact (hfix x.val hx).1
  · intro z
    apply Subtype.ext
    exact hfixS z.property
  · intro x hx
    exact ⟨(hdom x.val hx).1, hcap x hx⟩
  · intro x hx
    rw [hcap x hx]
    exact C.coreBoundaryExtension_radial b e v x.val (hdom x.val hx).1

end DifferentialGeometry.Topology.SphericalCapping

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "Annulus" => S2 × Icc (1 / 4 : ℝ) 1
local notation "CI" => ModelWithCorners.prod (𝓡 2) (𝓡∂ 1)
local notation "Cylinder" => S2 × unitInterval

local instance NormalizedUncapping.capClosedCellCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
private local instance normalizedCapClosedCellSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) := Handle.closedCellIsManifold 2

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

theorem exists_normalized_uncapping_homeomorph (v : S2) :
    ∃ (B : T.Boundary → ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3)
      (hsmall : ∀ b (x : ClosedCell 3), ‖x.val‖ ≤ 1 / 4 → B b x = x)
      (hboundary : ∀ b z, B b (sphereToClosedCell z) = sphereToClosedCell z),
      (∀ b (x : ClosedCell 3), ‖x.val‖ ≤ 1 / 2 → B b x = x) ∧
      (∀ b, ∃ e : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (C.cap b ∘ sphereToClosedCell),
        (∃ he : e.radius ≤ 1 / 2, ∀ (p : S2 × symmetricOpenInterval e.radius) (hp : 0 ≤ p.2.val),
          e.toFun p = C.coreInclusionHalfCollar b
            (p.1, ⟨p.2.val, hp, p.2.property.2.trans_le he⟩)) ∧
        ∃ V : Set E3, IsOpen V ∧ sphere (0 : E3) 1 ⊆ V ∧
          (∀ x : ClosedCell 3, x.val ∈ V → x.val ∈ (e.reverse.radialPartialDiffeomorph v).source ∧
            C.cap b (B b x) = e.reverse.radialPartialDiffeomorph v x.val) ∧
          (∀ x : ClosedCell 3, x.val ∈ V →
            C.coreBoundaryExtension b e v (C.cap b (B b x)) =
              T.radialTube b.1 (C.attaching b) b.2 v x.val) ∧
          ∀ z : S2, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (C.coreBoundaryExtension b e v)
            (C.cap b (sphereToClosedCell z))) ∧
      ∃ (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder) (ρ : ℝ ≃ₘ[ℝ] ℝ)
        (hρ : MapsTo ρ (Icc (1 / 4 : ℝ) 1) (Icc (0 : ℝ) 1)),
        ρ (1 / 4) = 0 ∧ ρ 1 = 1 ∧ (∀ r, 0 < deriv ρ r) ∧
        (∃ ε₀ ε₁ : ℝ, 0 < ε₀ ∧ 0 < ε₁ ∧
          (∀ r, |r - 1 / 4| ≤ ε₀ → ρ r = r - 1 / 4) ∧
          ∀ r, 1 - ε₁ ≤ r → ρ r = r) ∧
        (∀ a p, (Ψ a p).2 = p.2) ∧
        (∀ a (t : unitInterval), t.val ≤ 1 / 3 → ∀ z, Ψ a (z,t) = (C.attaching (a,false) z,t)) ∧
        (∀ a (t : unitInterval), 2 / 3 ≤ t.val → ∀ z, Ψ a (z,t) = (C.attaching (a,true) z,t)) ∧
        ∃ H : C.UncappingQuotient ≃ₜ M.Carrier,
          (∀ x : T.core, H (Quot.mk C.innerCapRelation
            (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
              (C.coreImageHomeomorph x))) = x.val) ∧
          ∀ q : Σ _b : T.Boundary, Annulus,
            H (Quot.mk C.innerCapRelation
              (C.puncturedCappingReparametrization (fun b => (B b).toHomeomorph) hsmall hboundary
                (adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap q))) =
              T.cylinderMap q.1.1 (Ψ q.1.1 (q.2.1,
                ⟨(1 + (if q.1.2 then ρ q.2.2.val else -ρ q.2.2.val)) / 2, by
                  have h := hρ q.2.2.property
                  cases q.1.2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
                    constructor <;> linarith [h.1,h.2]⟩)) := by
  choose B e hhalf hbd he V hVo hSV hcap hrad hlocal using fun b => C.exists_cap_normalization b v
  have hsmall (b : T.Boundary) (x : ClosedCell 3) (hx : ‖x.val‖ ≤ 1 / 4) : B b x = x :=
    hhalf b x (hx.trans (by norm_num))
  refine ⟨B, hsmall, hbd, hhalf, ?_, ?_⟩
  · intro b
    exact ⟨e b, he b, V b, hVo b, hSV b, hcap b, hrad b, hlocal b⟩
  · obtain ⟨Ψ,ρ,hρ,hzero,hone,hpos,hgerm,hp,hlo,hhi,F,_,hcore,hann,_,H,hH⟩ :=
      C.exists_uncapping_homeomorph
    let R := C.uncappingQuotientReparametrization (fun b => (B b).toHomeomorph) hsmall hbd
    refine ⟨Ψ,ρ,hρ,hzero,hone,hpos,hgerm,hp,hlo,hhi,R.symm.trans H,?_,?_⟩
    · intro x
      change H (R.symm (Quot.mk C.innerCapRelation
        (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
          (C.coreImageHomeomorph x)))) = _
      erw [C.uncappingQuotientReparametrization_symm_core, hH, hcore]
    · intro q
      change H (R.symm (Quot.mk C.innerCapRelation
        (C.puncturedCappingReparametrization (fun b => (B b).toHomeomorph) hsmall hbd
          (adjunctionCell (capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap q)))) = _
      erw [← C.uncappingQuotientReparametrization_mk]
      change H (R.symm (R _)) = _
      rw [R.symm_apply_apply, hH, hann]

end DifferentialGeometry.Topology.SphericalCapping

noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere" => Metric.sphere (0 : E3) 1

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

private theorem interior_preimage_ne_innerCapBoundary (x : C.uncappingInterior)
    (a : T.Index) (side : Bool) (z : Sphere) :
    C.puncturedCappingHomeomorph.symm (C.uncappingInteriorInclusion x) ≠
      C.innerCapBoundary a side z := by
  intro h
  have hv := congrArg (fun q : C.PuncturedCapping => (C.puncturedCappingHomeomorph q).val) h
  rw [Homeomorph.apply_symm_apply] at hv
  change x.val = C.capAnnulusMap (a, side) (z, ⟨1 / 4, by norm_num⟩) at hv
  rw [C.capAnnulusMap_inner] at hv
  apply x.property
  refine mem_iUnion.mpr ⟨(a, side), (if side then z else -z).val, ?_, hv.symm⟩
  rw [mem_closedBall_zero_iff, norm_eq_of_mem_sphere]

private theorem interior_preimage_not_related (x : C.uncappingInterior) (y : C.PuncturedCapping) :
    ¬ C.innerCapRelation
      (C.puncturedCappingHomeomorph.symm (C.uncappingInteriorInclusion x)) y := by
  rintro ⟨a, z, h | h⟩
  · exact C.interior_preimage_ne_innerCapBoundary x a false z h.1
  · exact C.interior_preimage_ne_innerCapBoundary x a true z h.2

private theorem not_related_interior_preimage (x : C.uncappingInterior) (y : C.PuncturedCapping) :
    ¬ C.innerCapRelation y
      (C.puncturedCappingHomeomorph.symm (C.uncappingInteriorInclusion x)) := by
  rintro ⟨a, z, h | h⟩
  · exact C.interior_preimage_ne_innerCapBoundary x a true z h.2
  · exact C.interior_preimage_ne_innerCapBoundary x a false z h.1

theorem uncappingProjection_injective_on_interior :
    Function.Injective (fun y : C.uncappingInterior =>
      C.uncappingProjection (C.uncappingInteriorInclusion y)) := by
  intro x y h
  have hq : C.puncturedCappingHomeomorph.symm (C.uncappingInteriorInclusion x) =
      C.puncturedCappingHomeomorph.symm (C.uncappingInteriorInclusion y) :=
    eq_of_eqvGen_of_no_relation (C.interior_preimage_not_related x)
      (C.not_related_interior_preimage x) (Quot.eqvGen_exact h)
  have hi : C.uncappingInteriorInclusion x = C.uncappingInteriorInclusion y :=
    C.puncturedCappingHomeomorph.symm.injective hq
  exact Subtype.ext (congrArg (fun p :
    ((⋃ b, (C.capBallChart b).chart '' ball (0 : E3) 1)ᶜ : Set N.Carrier) => p.val) hi)

end DifferentialGeometry.Topology.SphericalCapping

noncomputable section

open Set Metric Manifold Filter Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

private local instance smoothCellCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
private local instance smoothCellSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) := Handle.closedCellIsManifold 2

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

theorem exists_uncapping_homeomorph_localDiffeomorph :
    ∃ H : C.UncappingQuotient ≃ₜ M.Carrier,
      (∀ x : T.core, H (Quot.mk C.innerCapRelation
        (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
          (C.coreImageHomeomorph x))) = x.val) ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (C.uncappingInteriorMap H) ∧
      ∀ (a : T.Index) (z : S2),
        IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ,ℝ)) (𝓡 3) ∞
          (H ∘ C.uncappingSeam a)
          (z,(⟨0,by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)) := by
  let v : S2 := ⟨EuclideanSpace.single 0 1,by simp⟩
  obtain ⟨B,hsmall,hboundary,hhalf,hcollar,Ψ,ρ,hρ,hzero,hone,hpos,hgerm,_,hlo,hhi,H,hcore,hann⟩ :=
    C.exists_normalized_uncapping_homeomorph v
  obtain ⟨ε₀,ε₁,hε₀,hε₁,hloρ,hhiρ⟩ := hgerm
  have hmono : StrictMono (ρ : ℝ → ℝ) := strictMono_of_deriv_pos hpos
  have hρgerm : (ρ : ℝ → ℝ) =ᶠ[𝓝 (1 / 4 : ℝ)] (fun r => r - 1 / 4) := by
    filter_upwards [Metric.ball_mem_nhds (1 / 4 : ℝ) hε₀] with r hr
    exact hloρ r (by
      have h : |r - 1 / 4| < ε₀ := by simpa only [mem_ball,Real.dist_eq] using hr
      exact h.le)
  refine ⟨H,hcore,?_,?_⟩
  · intro y
    let _ := C.coreCharts
    let _ := C.coreSmooth
    rcases C.uncappingInterior_cover B hsmall hboundary v y with ⟨x,hx,hy⟩ | ⟨b,z,hy⟩ | ⟨b,q,hq,hy⟩
    · have heq : y = ⟨C.coreInclusion x,C.coreInclusion_mem_uncappingInterior x⟩ := Subtype.ext hy
      rw [heq]
      exact C.isLocalDiffeomorphAt_uncappingInteriorMap_core H hcore x hx
    · obtain ⟨e,⟨he,heq⟩,V,hV,hSV,hcap,_,_⟩ := hcollar b
      exact C.isLocalDiffeomorphAt_uncappingInteriorMap_outer H hcore
        (fun b => (B b).toHomeomorph) hsmall hboundary Ψ hlo hhi ρ hρ hann ε₁ hε₁ hhiρ b v e he heq V hV hSV
        (fun x hx => (hcap x hx).2) z y hy
    · have heq : y = ⟨C.capAnnulusInteriorChart b (B b) v q,
          C.capAnnulusInteriorChart_notMem_iUnion_capBallChart_closedBall b (B b) (hsmall b) v q hq⟩ :=
        Subtype.ext hy
      rw [heq]
      exact C.isLocalDiffeomorphAt_uncappingInteriorMap_annulus H B hsmall hboundary Ψ ρ hρ
        hmono hzero hone hann b v q hq
  · intro a z
    exact C.isLocalDiffeomorphAt_homeomorph_uncappingSeam H (fun b => (B b).toHomeomorph)
      hsmall hboundary hhalf Ψ ρ hρ hmono hzero hone hann hρgerm a z

theorem exists_core_neighborhood_partialDiffeomorph
    (x₀ : T.core) :
    ∃ F : PartialDiffeomorph (𝓡 3) (𝓡 3) M.Carrier N.Carrier ∞,
      T.core ⊆ F.source ∧ range C.coreInclusion ⊆ F.target ∧
      (∀ x : T.core, F x.val = C.coreInclusion x) ∧
      ∀ x : T.core, F.symm (C.coreInclusion x) = x.val := by
  obtain ⟨H,hcore,hlocal,_⟩ := C.exists_uncapping_homeomorph_localDiffeomorph
  let f := C.uncappingInteriorMap H
  have hf : Injective f := by
    intro x y h
    apply C.uncappingProjection_injective_on_interior
    exact H.injective h
  let hU : Nonempty C.uncappingInterior :=
    ⟨⟨C.coreInclusion x₀,C.coreInclusion_mem_uncappingInterior x₀⟩⟩
  obtain ⟨A,hAs,hAt,hAf⟩ :=
    DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
      (hlocal.isLocalDiffeomorphOn univ) isOpen_univ
      ⟨Classical.choice hU,mem_univ _⟩ hf.injOn
  let B := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 3)
    C.uncappingInterior hU
  let F := A.symm.trans B
  have hA (x : C.uncappingInterior) : A x = f x := congrFun hAf x
  have heq (x : T.core) : f ⟨C.coreInclusion x,C.coreInclusion_mem_uncappingInterior x⟩ = x.val :=
    C.uncappingInteriorMap_core H hcore x
  have hAeq (x : T.core) : A ⟨C.coreInclusion x,C.coreInclusion_mem_uncappingInterior x⟩ = x.val :=
    (hA _).trans (heq x)
  have hAtx (x : T.core) : x.val ∈ A.target := by
    rw [hAt]
    exact ⟨⟨C.coreInclusion x,C.coreInclusion_mem_uncappingInterior x⟩,mem_univ _,heq x⟩
  have hAi (x : T.core) : A.symm x.val = ⟨C.coreInclusion x,C.coreInclusion_mem_uncappingInterior x⟩ := by
    rw [← hAeq x]
    exact A.left_inv (by rw [hAs]; exact mem_univ _)
  have hsrc : T.core ⊆ F.source := by
    intro x hx
    exact ⟨hAtx ⟨x,hx⟩,mem_univ _⟩
  have hFx (x : T.core) : F x.val = C.coreInclusion x := by
    change (A.symm x.val).val = _
    rw [hAi]
  refine ⟨F,hsrc,?_,hFx,?_⟩
  · rintro _ ⟨x,rfl⟩
    rw [← hFx x]
    exact F.map_source (hsrc x.property)
  · intro x
    rw [← hFx x]
    exact F.left_inv (hsrc x.property)

end DifferentialGeometry.Topology.SphericalCapping
