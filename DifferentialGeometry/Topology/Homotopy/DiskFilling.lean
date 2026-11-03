module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Contractible
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
public import DifferentialGeometry.Topology.Homotopy.SphereFilling

@[expose] public section

noncomputable section

open Set Metric ContinuousMap

namespace DifferentialGeometry.Topology

private noncomputable def loopCircleSphereHomeomorph :
    loopCircle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
      change z ∈ sphere (0 : ℂ) 1 ↔ Complex.orthonormalBasisOneI.repr z ∈ sphere 0 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
        Complex.orthonormalBasisOneI.repr.norm_map])

theorem exists_continuousMap_mapsTo_of_forall_isNullHomotopic {Y : Type*}
    [TopologicalSpace Y] {B X : Set Y} (hBX : B ⊆ X)
    (hinj : ∀ γ : freeLoop B, Nullhomotopic
      ((⟨Set.inclusion hBX, continuous_inclusion hBX⟩ : C(B, X)).comp γ) →
      Nullhomotopic γ)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsCompact P) (hc : Convex ℝ P)
    (hi : (interior P).Nonempty) {G : EuclideanSpace ℝ (Fin 2) → Y}
    (hG : ContinuousOn G P) (hGX : MapsTo G P X) (hGB : MapsTo G (frontier P) B) :
    ∃ G' : EuclideanSpace ℝ (Fin 2) → Y, ContinuousOn G' P ∧ MapsTo G' P B ∧
      EqOn G' G (frontier P) := by
  classical
  have hclosure : closure P = P := hP.isClosed.closure_eq
  obtain ⟨h, -, hClos, hFront⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hP.isBounded
  have hPimage : h '' P = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [← hClos, hclosure]
  have hpreS' : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 = h.symm ⁻¹' frontier P := by
    rw [← hFront]
    exact h.image_eq_preimage_symm (frontier P)
  let eS : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ frontier P :=
    h.symm.sets hpreS'
  let e : loopCircle ≃ₜ frontier P := loopCircleSphereHomeomorph.trans eS
  let aint : C(loopCircle, frontier P) := (e : C(loopCircle, frontier P))
  let a : C(loopCircle, P) :=
    (ContinuousMap.inclusion (frontier_subset_closure.trans hclosure.le)).comp aint
  have ha : a.Nullhomotopic := by
    simpa using (@id_nullhomotopic P inferInstance
      (hc.contractibleSpace (hi.mono interior_subset))).comp_left a
  let GX : C(P, X) :=
    ⟨fun p => ⟨G p, hGX p.2⟩, hG.domRestrict.subtype_mk fun p => hGX p.2⟩
  let bB : C(loopCircle, B) :=
    ⟨fun θ => ⟨G (a θ), hGB (aint θ).2⟩,
      (hG.comp_continuous (continuous_subtype_val.comp a.continuous)
        fun θ => (a θ).2).subtype_mk fun θ => hGB (aint θ).2⟩
  have heq : (⟨Set.inclusion hBX, continuous_inclusion hBX⟩ : C(B, X)).comp bB =
      GX.comp a := by
    ext θ
    rfl
  have hγX : ((⟨Set.inclusion hBX, continuous_inclusion hBX⟩ : C(B, X)).comp bB).Nullhomotopic := by
    rw [heq]
    exact ha.comp_right GX
  have hbB : bB.Nullhomotopic := hinj bB hγX
  let f : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, B) :=
    bB.comp (loopCircleSphereHomeomorph.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, loopCircle))
  have hf : f.Nullhomotopic := hbB.comp_left (loopCircleSphereHomeomorph.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, loopCircle))
  obtain ⟨u, hu⟩ := exists_continuous_closedBall_of_nullhomotopic
    (c := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1) (f := f) hf
  have hmem : ∀ q ∈ P, h q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro q hq
    rw [← hPimage]
    exact ⟨q, hq, rfl⟩
  let hball : P → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun q => ⟨h q, hmem q q.2⟩
  have hball_cont : Continuous hball :=
    (h.continuous.comp continuous_subtype_val).subtype_mk fun q => hmem q q.2
  let gP : P → Y := fun q => (u (hball q) : Y)
  have hgP : Continuous gP := (continuous_subtype_val.comp u.continuous).comp hball_cont
  let G' : EuclideanSpace ℝ (Fin 2) → Y :=
    fun q => if hq : q ∈ P then gP ⟨q, hq⟩ else G q
  have hG'c : ContinuousOn G' P := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : P.domRestrict G' = gP := by
      funext q
      simp [G']
    rw [hEq]
    exact hgP
  have hG'B : MapsTo G' P B := by
    intro q hq
    change (if h : q ∈ P then gP ⟨q, h⟩ else G q) ∈ B
    rw [dite_eq_left hq]
    exact (u (hball ⟨q, hq⟩)).2
  have hG'eq : EqOn G' G (frontier P) := by
    intro q hq
    have hqP : q ∈ P := frontier_subset_closure.trans hclosure.le hq
    change (if h : q ∈ P then gP ⟨q, h⟩ else G q) = G q
    rw [dite_eq_left hqP]
    have hqsphere : h q ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [← hFront]
      exact ⟨q, hq, rfl⟩
    have huapply : u ⟨h q, sphere_subset_closedBall hqsphere⟩ =
        f ⟨h q, hqsphere⟩ := congrArg (fun g => g ⟨h q, hqsphere⟩) hu
    change (u (hball ⟨q, hqP⟩) : Y) = G q
    have hball_eq : hball ⟨q, hqP⟩ =
        ⟨h q, sphere_subset_closedBall hqsphere⟩ := Subtype.ext rfl
    rw [hball_eq, huapply]
    change (bB (loopCircleSphereHomeomorph.symm ⟨h q, hqsphere⟩) : B) = G q
    have hb : bB (loopCircleSphereHomeomorph.symm ⟨h q, hqsphere⟩) = ⟨G q, hGB hq⟩ := by
      apply Subtype.ext
      change G (a (loopCircleSphereHomeomorph.symm ⟨h q, hqsphere⟩)) = G q
      congr 1
      change (eS (loopCircleSphereHomeomorph
        (loopCircleSphereHomeomorph.symm ⟨h q, hqsphere⟩)) : EuclideanSpace ℝ (Fin 2)) = q
      rw [Homeomorph.apply_symm_apply]
      change (h.symm (h q) : EuclideanSpace ℝ (Fin 2)) = q
      exact h.symm_apply_apply q
    rw [hb]
  exact ⟨G', hG'c, hG'B, hG'eq⟩

end DifferentialGeometry.Topology
