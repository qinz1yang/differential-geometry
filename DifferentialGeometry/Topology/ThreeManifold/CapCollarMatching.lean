module

public import DifferentialGeometry.Topology.Diffeomorph.SphereGerm
public import DifferentialGeometry.Topology.Manifold.ClosedBall.Collar
public import DifferentialGeometry.Topology.Manifold.CollarReparametrization
public import DifferentialGeometry.Topology.Manifold.SphereCollarCoordinates
public import DifferentialGeometry.Topology.ThreeManifold.CapAnnulusInterior
public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Topology.Manifold.HalfCollarExtension
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.CapBoundaryExtension

@[expose] public section

section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "CI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

def capShellMap (b : T.Boundary) (q : S2 × ℝ) : N.Carrier :=
  (C.capBallChart b).chart (q.2 • (q.1 : E3))

private theorem radial_mem_capBallChart_source (b : T.Boundary) (q : S2 × ℝ)
    (hq : q.2 ∈ Ioo (0 : ℝ) 4) : q.2 • (q.1 : E3) ∈ (C.capBallChart b).chart.source := by
  rw [C.capBallChart_source, mem_ball_zero_iff, norm_smul_sphere_of_pos q hq.1]
  exact hq.2

theorem isLocalDiffeomorphAt_capShellMap (b : T.Boundary) (q : S2 × ℝ)
    (hq : q.2 ∈ Ioo (0 : ℝ) 4) :
    IsLocalDiffeomorphAt CI (𝓡 3) ∞ (C.capShellMap b) q :=
  Manifold.isLocalDiffeomorphAt_chart_sphere_smul (C.capBallChart b).chart q hq.1
    (C.radial_mem_capBallChart_source b q hq)

theorem capShellMap_injOn (b : T.Boundary) :
    InjOn (C.capShellMap b) (univ ×ˢ Ioo (0 : ℝ) 4) := by
  intro p hp q hq h
  have heq := (C.capBallChart b).chart.injOn
    (C.radial_mem_capBallChart_source b p hp.2) (C.radial_mem_capBallChart_source b q hq.2) h
  have hrad : p.2 = q.2 := by
    have hn := congrArg norm heq
    rwa [norm_smul_sphere_of_pos p hp.2.1, norm_smul_sphere_of_pos q hq.2.1] at hn
  apply Prod.ext
  · apply Subtype.ext
    apply (smul_right_injective E3 (ne_of_gt hp.2.1))
    rwa [← hrad] at heq
  · exact hrad

theorem norm_cap_radial_lt_one (b : T.Boundary) (q : S2 × ℝ)
    (hq : q.2 ∈ Ioo (0 : ℝ) 4) :
    ‖(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • (q.2 • (q.1 : E3))‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, norm_smul_sphere_of_pos q hq.1]
  have h : |if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)| = 1 / 4 := by cases b.2 <;> norm_num
  rw [h]
  linarith [hq.2]

theorem capShellMap_eq_cap (b : T.Boundary) (q : S2 × ℝ) (hq : q.2 ∈ Ioo (0 : ℝ) 4) :
    C.capShellMap b q = C.cap b
      ⟨(if b.2 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) • (q.2 • (q.1 : E3)),
        (norm_cap_radial_lt_one b q hq).le⟩ :=
  C.capBallChart_apply b _ (norm_cap_radial_lt_one b q hq)

@[simp] theorem capShellMap_one (b : T.Boundary) (z : S2) :
    C.capShellMap b (z, 1) = ((C.capBallChart b).toBallChart.boundaryMap z).val := by
  simp only [capShellMap, one_smul]
  rfl

theorem exists_capShell_partialDiffeomorph (b : T.Boundary) :
    ∃ e : PartialDiffeomorph CI (𝓡 3) (S2 × ℝ) N.Carrier ∞,
      e.source = univ ×ˢ Ioo (0 : ℝ) 4 ∧
      e.target = C.capShellMap b '' (univ ×ˢ Ioo (0 : ℝ) 4) ∧
      (e : S2 × ℝ → N.Carrier) = C.capShellMap b := by
  let _ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact Manifold.exists_partialDiffeomorph_of_injOn (isOpen_univ.prod isOpen_Ioo)
    (fun q => C.isLocalDiffeomorphAt_capShellMap b q.val q.property.2) (C.capShellMap_injOn b)

theorem capShellMap_image_subset_cap_interior (b : T.Boundary) :
    C.capShellMap b '' (univ ×ˢ Ioo (0 : ℝ) 4) ⊆
      C.cap b '' {x : ClosedCell 3 | ‖x.val‖ < 1} := by
  rintro y ⟨q, hq, rfl⟩
  rw [← C.capBallChart_target]
  exact (C.capBallChart b).chart.map_source (C.radial_mem_capBallChart_source b q hq.2)

theorem disjoint_capShellMap_image_core (b : T.Boundary) :
    Disjoint (C.capShellMap b '' (univ ×ˢ Ioo (0 : ℝ) 4)) (range C.coreInclusion) := by
  let _ : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
  apply Set.disjoint_left.mpr
  intro y hy hcore
  obtain ⟨p, hp, rfl⟩ := C.capShellMap_image_subset_cap_interior b hy
  have hboth : C.cap b p ∈ range C.coreInclusion ∩ range (C.cap b) := ⟨hcore, ⟨p, rfl⟩⟩
  rw [C.core_cap_intersection b] at hboth
  obtain ⟨z, hz⟩ := hboth
  have hcap : C.cap b (sphereToClosedCell ((C.attaching b).symm z)) = C.cap b p := by
    rw [C.boundary_eq b ((C.attaching b).symm z), Diffeomorph.apply_symm_apply]
    exact hz
  have heq := congrArg (fun q : ClosedCell 3 => ‖q.val‖) ((C.cap_embedding b).isEmbedding.injective hcap)
  have hz1 : ‖(sphereToClosedCell ((C.attaching b).symm z)).val‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((C.attaching b).symm z).property
  rw [hz1] at heq
  exact (ne_of_lt hp) heq.symm

theorem exists_capShell_reparametrization (b : T.Boundary) (r₀ r₁ : ℝ)
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 4) (hr₁ : r₁ ∈ Ioo (0 : ℝ) 4) :
    ∃ (φ : ℝ ≃ₘ[ℝ] ℝ) (F : N.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier),
      φ r₀ = r₁ ∧ (∀ r, 0 < deriv φ r) ∧
      (∀ z r, r ∈ Ioo (0 : ℝ) 4 → F (C.capShellMap b (z, r)) = C.capShellMap b (z, φ r)) ∧
      (∀ z r, r ∈ Ioo (0 : ℝ) 4 → F.symm (C.capShellMap b (z, r)) =
        C.capShellMap b (z, φ.symm r)) ∧
      (∀ x : T.core, F (C.coreInclusion x) = C.coreInclusion x ∧
        F.symm (C.coreInclusion x) = C.coreInclusion x) ∧
      (∀ b' : T.Boundary, b' ≠ b → ∀ x : ClosedCell 3,
        F (C.cap b' x) = C.cap b' x ∧ F.symm (C.cap b' x) = C.cap b' x) ∧
      ∃ K : Set N.Carrier, IsCompact K ∧ K ⊆ C.capShellMap b '' (univ ×ˢ Ioo (0 : ℝ) 4) ∧
        ∀ x, x ∉ K → F x = x ∧ F.symm x = x := by
  obtain ⟨e, hs, ht, he⟩ := C.exists_capShell_partialDiffeomorph b
  obtain ⟨φ, _, _, _, hmove, hpos, _, F, _, _, _, hF, hFi, K, hK, hKe, hfix⟩ :=
    e.exists_collar_reparametrization_isotopy hr₀ hr₁ (by rw [hs])
  have hKsub : K ⊆ C.capShellMap b '' (univ ×ˢ Ioo (0 : ℝ) 4) := by
    simpa only [he] using hKe
  have hfix' (x : N.Carrier) (hx : x ∉ K) : F 1 x = x ∧ (F 1).symm x = x :=
    ⟨(hfix 1).1 hx, (hfix 1).2 hx⟩
  refine ⟨φ 1, F 1, ?_, hpos 1, ?_, ?_, ?_, ?_, K, hK, hKsub, hfix'⟩
  · have h := hmove 1 ⟨zero_le_one, le_rfl⟩
    simpa using h
  · intro z r hr
    have h := hF 1 (z, r) (hs ▸ ⟨mem_univ _, hr⟩)
    simpa only [he] using h
  · intro z r hr
    have h := hFi 1 (z, r) (hs ▸ ⟨mem_univ _, hr⟩)
    simpa only [he] using h
  · intro x
    apply hfix'
    intro hx
    exact Set.disjoint_left.mp (C.disjoint_capShellMap_image_core b) (hKsub hx) ⟨x, rfl⟩
  · intro b' hne x
    apply hfix'
    intro hx
    obtain ⟨y, _, hy⟩ := C.capShellMap_image_subset_cap_interior b (hKsub hx)
    exact Set.disjoint_left.mp (C.cap_disjoint hne.symm) ⟨y, hy⟩ ⟨x, rfl⟩

end DifferentialGeometry.Topology.SphericalCapping

end
end

section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

private local instance capClosedCellCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
private local instance capClosedCellSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) := Handle.closedCellIsManifold 2

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

theorem exists_capCollar (b : T.Boundary) :
    ∃ d : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) ((C.cap b) ∘ sphereToClosedCell),
      ∃ hwidth : d.radius ≤ 1 / 2,
        (∀ p : S2 × symmetricOpenInterval d.radius, ∀ hp : 0 ≤ p.2.val,
          d.toFun p = C.cap b ⟨(1 - p.2.val) • p.1.val, by
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_pos (by linarith [p.2.property.2] : 0 < 1 - p.2.val),
              norm_eq_of_mem_sphere, mul_one]
            linarith⟩) ∧
        (∀ z, d.toFun (z, ⟨0, neg_lt_zero.mpr d.radius_pos, d.radius_pos⟩) =
          C.coreInclusion (T.coreBoundarySphere b (C.attaching b z))) ∧
        (∀ p : S2 × symmetricOpenInterval d.radius, 0 < p.2.val →
          d.toFun p = C.capShellMap b
            ((if b.2 then p.1 else -p.1), 4 * (1 - p.2.val))) ∧
        ∀ (x : T.core) (hx : C.coreInclusion x ∈ d.neighborhood),
          ((d.toDiffeomorph.symm ⟨C.coreInclusion x, hx⟩).2 : ℝ) ≤ 0 := by
  obtain ⟨d, hwidth, hd⟩ :=
    Manifold.exists_smoothTwoSidedCollar_of_closedCell_embedding (C.cap b) (C.cap_embedding b)
  refine ⟨d, hwidth, hd, ?_, ?_, ?_⟩
  · intro z
    exact (d.toFun_zero z).trans (C.boundary_eq b z)
  · intro p hp
    have hr : 4 * (1 - p.2.val) ∈ Ioo (0 : ℝ) 4 := by
      constructor <;> nlinarith [p.2.property.2]
    erw [hd p hp.le, C.capShellMap_eq_cap b _ hr]
    apply congrArg (C.cap b)
    apply Subtype.ext
    dsimp only
    cases b.2 with
    | true =>
      change (1 - p.2.val) • p.1.val = (1 / 4 : ℝ) • ((4 * (1 - p.2.val)) • p.1.val)
      rw [smul_smul]
      congr 1
      ring
    | false =>
      change (1 - p.2.val) • p.1.val = (-(1 / 4 : ℝ)) • ((4 * (1 - p.2.val)) • (-p.1.val))
      simp only [smul_neg, neg_smul, neg_neg]
      rw [smul_smul]
      congr 1
      ring
  · intro x hx
    let q := d.toDiffeomorph.symm ⟨C.coreInclusion x, hx⟩
    have hq : d.toFun q = C.coreInclusion x :=
      congrArg Subtype.val (d.toDiffeomorph.apply_symm_apply ⟨C.coreInclusion x, hx⟩)
    by_contra hnot
    have hpos : 0 < q.2.val := lt_of_not_ge hnot
    have heq := (hd q hpos.le).symm.trans hq
    let y : ClosedCell 3 := ⟨(1 - q.2.val) • q.1.val, by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith [q.2.property.2] : 0 < 1 - q.2.val),
        norm_eq_of_mem_sphere, mul_one]
      linarith⟩
    have hy : ‖y.val‖ < 1 := by
      change ‖(1 - q.2.val) • q.1.val‖ < 1
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith [q.2.property.2] : 0 < 1 - q.2.val),
        norm_eq_of_mem_sphere, mul_one]
      linarith
    have hboth : C.cap b y ∈ range C.coreInclusion ∩ range (C.cap b) :=
      ⟨⟨x, heq.symm⟩, ⟨y, rfl⟩⟩
    rw [C.core_cap_intersection b] at hboth
    obtain ⟨z, hz⟩ := hboth
    have hcap : C.cap b (sphereToClosedCell ((C.attaching b).symm z)) = C.cap b y := by
      rw [C.boundary_eq b ((C.attaching b).symm z), Diffeomorph.apply_symm_apply]
      exact hz
    have hn := congrArg (fun y : ClosedCell 3 => ‖y.val‖)
      ((C.cap_embedding b).isEmbedding.injective hcap)
    have hz1 : ‖(sphereToClosedCell ((C.attaching b).symm z)).val‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ((C.attaching b).symm z).property
    rw [hz1] at hn
    exact (ne_of_lt hy) hn.symm

end DifferentialGeometry.Topology.SphericalCapping

end
end

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T) (b : T.Boundary)

private def collarTransition
    (d e : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (C.cap b ∘ sphereToClosedCell)) (v : S2) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ :=
  (e.reverse.radialPartialDiffeomorph v).trans (d.radialPartialDiffeomorph v).symm

private theorem collarTransition_sphere_source
    (d e : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (C.cap b ∘ sphereToClosedCell)) (v : S2) :
    sphere (0 : E3) 1 ⊆ (collarTransition C b d e v).source := by
  intro x hx
  refine ⟨e.reverse.sphere_subset_radialPartialDiffeomorph_source v hx, ?_⟩
  change e.reverse.radialPartialDiffeomorph v x ∈ (d.radialPartialDiffeomorph v).target
  rw [e.reverse.radialPartialDiffeomorph_sphere v ⟨x, hx⟩]
  rw [← d.radialPartialDiffeomorph_sphere v ⟨x, hx⟩]
  exact (d.radialPartialDiffeomorph v).map_source (d.sphere_subset_radialPartialDiffeomorph_source v hx)

private theorem collarTransition_sphere
    (d e : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (C.cap b ∘ sphereToClosedCell)) (v : S2) :
    EqOn (collarTransition C b d e v) id (sphere (0 : E3) 1) := by
  intro x hx
  change (d.radialPartialDiffeomorph v).symm (e.reverse.radialPartialDiffeomorph v x) = x
  rw [e.reverse.radialPartialDiffeomorph_sphere v ⟨x, hx⟩,
    ← d.radialPartialDiffeomorph_sphere v ⟨x, hx⟩]
  exact (d.radialPartialDiffeomorph v).left_inv (d.sphere_subset_radialPartialDiffeomorph_source v hx)

private theorem collarTransition_mapsTo_compl_ball
    (d e : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (C.cap b ∘ sphereToClosedCell)) (v : S2)
    (hd : d.radius ≤ 1 / 2) (he : e.radius ≤ 1 / 2)
    (hcore : ∀ (x : T.core) (hx : C.coreInclusion x ∈ d.neighborhood),
      ((d.toDiffeomorph.symm ⟨C.coreInclusion x, hx⟩).2 : ℝ) ≤ 0)
    (heq : ∀ (p : S2 × symmetricOpenInterval e.radius) (hp : 0 ≤ p.2.val),
      e.toFun p = C.coreInclusionHalfCollar b
        (p.1, ⟨p.2.val, hp, p.2.property.2.trans_le he⟩)) :
    MapsTo (collarTransition C b d e v)
      ((ball (0 : E3) 1)ᶜ ∩ (collarTransition C b d e v).source) (ball (0 : E3) 1)ᶜ := by
  let _ : Nonempty S2 := ⟨v⟩
  intro x hx
  have hnorm : 1 ≤ ‖x‖ := by simpa only [mem_compl_iff, mem_ball_zero_iff, not_lt] using hx.1
  have hsrc : x ∈ (e.reverse.radialPartialDiffeomorph v).source := hx.2.1
  have hxne := ((e.reverse.mem_radialPartialDiffeomorph_source_iff v x).mp hsrc).1
  have ht := ((e.reverse.mem_radialPartialDiffeomorph_source_iff v x).mp hsrc).2
  have ht' : ‖x‖ - 1 ∈ Ioo (-e.radius) e.radius := by
    change -e.radius < 1 - ‖x‖ ∧ 1 - ‖x‖ < e.radius at ht
    constructor <;> linarith [ht.1, ht.2]
  let z := Manifold.sphereDirection v x
  let q : S2 × symmetricOpenInterval e.radius := (z, ⟨‖x‖ - 1, ht'⟩)
  have hq : e.reverse.radialPartialDiffeomorph v x = e.toFun q := by
    have h := e.reverse.radialPartialDiffeomorph_apply v z ‖x‖ (norm_pos_iff.mpr hxne) ht
    rw [Manifold.norm_smul_sphereDirection v hxne] at h
    rw [h]
    erw [e.reverse_toFun]
    apply congrArg e.toFun
    apply Prod.ext
    · rfl
    apply Subtype.ext
    dsimp [q]
    ring
  have hp : 0 ≤ q.2.val := sub_nonneg.mpr hnorm
  rw [heq q hp] at hq
  let qcore := C.coreBoundaryHalfCollar b (q.1, ⟨q.2.val, hp, q.2.property.2.trans_le he⟩)
  have hqcore : e.reverse.radialPartialDiffeomorph v x = C.coreInclusion qcore := hq
  have htarget : e.reverse.radialPartialDiffeomorph v x ∈ (d.radialPartialDiffeomorph v).target := hx.2.2
  have hN : C.coreInclusion qcore ∈ d.neighborhood := by
    have h := htarget.1
    rw [hqcore] at h
    change C.coreInclusion qcore ∈ d.toPartialDiffeomorph.target at h
    rwa [d.toPartialDiffeomorph_target] at h
  rw [mem_compl_iff, mem_ball_zero_iff]
  change ¬ ‖(d.radialPartialDiffeomorph v).symm (e.reverse.radialPartialDiffeomorph v x)‖ < 1
  rw [hqcore, d.norm_radialPartialDiffeomorph_symm v (by linarith) ⟨C.coreInclusion qcore, hN⟩]
  linarith [hcore qcore hN]

theorem exists_cap_core_collar_matching (v : S2) :
    ∃ d e : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (C.cap b ∘ sphereToClosedCell),
      d.radius ≤ 1 / 2 ∧ ∃ he : e.radius ≤ 1 / 2,
      (∀ (p : S2 × symmetricOpenInterval d.radius), 0 ≤ p.2.val →
        ∃ x : ClosedCell 3, x.val = (1 - p.2.val) • p.1.val ∧ d.toFun p = C.cap b x) ∧
      (∀ (p : S2 × symmetricOpenInterval e.radius) (hp : 0 ≤ p.2.val),
        e.toFun p = C.coreInclusionHalfCollar b
          (p.1, ⟨p.2.val, hp, p.2.property.2.trans_le he⟩)) ∧
      ∃ (D : E3 ≃ₘ[ℝ] E3) (V : Set E3), IsOpen V ∧ sphere (0 : E3) 1 ⊆ V ∧
        (∀ x ∈ V, x ∈ (e.reverse.radialPartialDiffeomorph v).source ∧
          D x ∈ (d.radialPartialDiffeomorph v).source) ∧
        (∀ x ∈ V, d.radialPartialDiffeomorph v (D x) = e.reverse.radialPartialDiffeomorph v x) ∧
        EqOn D id (sphere (0 : E3) 1) ∧
        D '' closedBall (0 : E3) 1 = closedBall (0 : E3) 1 ∧
        (∀ x : E3, ‖x‖ ≤ 1 / 2 → D x = x ∧ D.symm x = x) ∧
        ∃ K : Set E3, IsCompact K ∧ K ⊆ {x : E3 | 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 2} ∧
          ∀ x, x ∉ K → D x = x ∧ D.symm x = x := by
  obtain ⟨d, hd, hdin, _, _, hcore⟩ := C.exists_capCollar b
  obtain ⟨e, he, heq⟩ := C.exists_coreBoundaryCollar b
  let A := collarTransition C b d e v
  let O : Set E3 := {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 2}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hSO : sphere (0 : E3) 1 ⊆ O := by
    intro x hx
    have hn := mem_sphere_zero_iff_norm.mp hx
    change 1 / 2 < ‖x‖ ∧ ‖x‖ < 3 / 2
    rw [hn]
    norm_num
  obtain ⟨V, hV, hSV, hVA, Φ, _, _, _, hΦ, hfixS, hball, K, hK, hKO, hfix⟩ :=
    A.exists_contDiff_compact_isotopy_eqOn_sphere_neighborhood_of_mapsTo_compl_ball zero_lt_one
      (collarTransition_sphere_source C b d e v) (collarTransition_sphere C b d e v)
      (collarTransition_mapsTo_compl_ball C b d e v hd he hcore heq) hO hSO
  refine ⟨d, e, hd, he, ?_, heq, Φ 1, V, hV, hSV, ?_, ?_, (hfixS 1).1, hball 1 ⟨zero_le_one, le_rfl⟩, ?_, K, hK, hKO, ?_⟩
  · intro p hp
    exact ⟨_, rfl, hdin p hp⟩
  · intro x hx
    refine ⟨(hVA hx).1, ?_⟩
    rw [hΦ hx]
    exact (d.radialPartialDiffeomorph v).symm.map_source (hVA hx).2
  · intro x hx
    rw [hΦ hx]
    exact (d.radialPartialDiffeomorph v).right_inv (hVA hx).2
  · intro x hx
    have hnot : x ∉ K := fun h => (not_lt_of_ge hx) (hKO h).1
    exact ⟨(hfix 1).1 hnot, (hfix 1).2 hnot⟩
  · intro x hx
    exact ⟨(hfix 1).1 hx, (hfix 1).2 hx⟩

end DifferentialGeometry.Topology.SphericalCapping
