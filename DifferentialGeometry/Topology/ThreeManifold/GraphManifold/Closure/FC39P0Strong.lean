import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyFC42FinalTheorem
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyCycleIncidence
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyCyclePartitionBallFace
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.Inhabitants.SphereCertificate

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

abbrev StrongCertificate (W : CompactCarrier.{u}) {n : ℕ} (E : BoundaryTori W n) :=
  { D : DecompositionCertificate W E // D.RimProduct }

abbrev StrongClosedCertificate (W : CompactCarrier.{u}) :=
  Σ E : BoundaryTori W 0, { D : DecompositionCertificate W E // D.RimProduct }

variable {W : CompactCarrier.{u}}

def StrongCertificate.toClosed {E : BoundaryTori W 0} (D : StrongCertificate W E) :
    StrongClosedCertificate W :=
  ⟨E, D⟩

def StrongClosedCertificate.toClosedCertificate (D : StrongClosedCertificate W) :
    ClosedDecompositionCertificate W :=
  ⟨D.1, D.2.1⟩

theorem StrongClosedCertificate.rimProduct (D : StrongClosedCertificate W) :
    D.toClosedCertificate.cert.RimProduct :=
  D.2.2

theorem StrongCertificate.raw_or_aux_nonneg (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    {n : ℕ} {E : BoundaryTori W n} (D : StrongCertificate W E) :
    Nonempty (RawGraphPresentation W) ∨
      (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
        DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow g' 0) :=
  exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct W D.1 D.2

theorem image_subset_interior_of_boundaryImage {v : Vertex W}
    (h : v.boundaryImage ⊆ (W.interior : Set W.Carrier)) :
    v.image ⊆ (W.interior : Set W.Carrier) := by
  intro z hz
  rw [Vertex.image_eq_range_piece] at hz
  obtain ⟨m, rfl⟩ := hz
  by_cases hm : (𝓡∂ 3).IsBoundaryPoint m
  · exact h ⟨m, hm, rfl⟩
  · have hm' : (𝓡∂ 3).IsInteriorPoint m := by
      rw [(𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint]
      exact hm
    exact (v.piece.smooth.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (v.piece.mfderiv_bijective m).2 hm'

theorem StrongCertificate.hint {n : ℕ} {E : BoundaryTori W n} (D : StrongCertificate W E) :
    ∀ k, (D.1.vertex k).IsBall → (D.1.vertex k).image ⊆ (W.interior : Set W.Carrier) := by
  intro k hk
  obtain ⟨x, hx⟩ := hk.boundaryImage_nonempty
  rw [← D.1.face_exhausted k] at hx
  obtain ⟨f, hx⟩ := mem_iUnion.mp hx
  obtain ⟨hfo, -⟩ := mem_iUnion.mp hx
  have hfeq := D.1.face_eq_boundaryImage_of_isBall hk hfo
  cases hkind : D.1.faceKind f with
  | partitioned => exact D.1.ball_image_subset_interior hk ⟨f, hfo, hkind⟩
  | external i =>
      exact (hk.false_of_homeomorph_torus ((D.1.face_external f i hkind).1.symm.trans hfeq)
        (E.torusMap_isEmbedding i).toHomeomorph.symm).elim
  | torusSeam c b =>
      refine image_subset_interior_of_boundaryImage ?_
      rw [← hfeq, (D.1.face_torusSeam f c b hkind).1]
      rintro _ ⟨t, rfl⟩
      have hz : (t, (0 : ℝ)) ∈ (D.1.torusSeam c).collar.source := by
        rw [(D.1.torusSeam c).source_eq]
        exact ⟨by norm_num, by norm_num⟩
      exact (D.1.torusSeam c).target_interior ((D.1.torusSeam c).collar.map_source hz)
  | sphereSeam c b =>
      refine image_subset_interior_of_boundaryImage ?_
      rw [← hfeq, (D.1.face_sphereSeam f c b hkind).1]
      rintro _ ⟨z, rfl⟩
      have hz : (z, (0 : ℝ)) ∈ (D.1.sphereSeam c).collar.source := by
        rw [(D.1.sphereSeam c).source_eq]
        exact ⟨by norm_num, by norm_num⟩
      exact (D.1.sphereSeam c).target_interior ((D.1.sphereSeam c).collar.map_source hz)

def standardStrongSphereCertificate :
    StrongCertificate (NoCuts.carrier standardThreeSphereLift.{u})
      (BoundaryTori.empty (NoCuts.carrier standardThreeSphereLift.{u})) :=
  ⟨standardSphereCertificate, fun h => h.elim0⟩

structure UpperLeafBound (Req : Type*) (Input : Req → Type*)
    (Hyp Out : (r : Req) → Input r → ℝ → Prop) where
  bound : Req → ℝ
  positive : ∀ r, 0 < bound r
  sound : ∀ r (x : Input r) q, 0 < q → q < bound r → Hyp r x q → Out r x q

structure LowerLeafBound (Req : Type*) (Input : Req → Type*)
    (Hyp Out : (r : Req) → Input r → ℝ → Prop) where
  bound : Req → ℝ
  sound : ∀ r (x : Input r) q, bound r ≤ q → Hyp r x q → Out r x q

structure TailLeafBound (Req : Type*) (Input : Req → Type*)
    (Hyp Out : (r : Req) → Input r → ℕ → Prop) where
  tail : Req → ℕ
  sound : ∀ r (x : Input r) m, tail r ≤ m → Hyp r x m → Out r x m

def unitUpperLeaf :
    UpperLeafBound Unit (fun _ => ℝ) (fun _ x q => |x| < q) (fun _ x _ => |x| < 1) where
  bound _ := 1
  positive _ := one_pos
  sound _ _ _ _ hq hx := hx.trans hq

def unitLowerLeaf :
    LowerLeafBound Unit (fun _ => ℝ) (fun _ x q => q ≤ |x|) (fun _ x _ => 1 ≤ |x|) where
  bound _ := 1
  sound _ _ _ hq hx := hq.trans hx

def natTailLeaf :
    TailLeafBound Unit (fun _ => ℕ) (fun _ k m => k ≤ m) (fun _ k m => k < m + 1) where
  tail _ := 0
  sound _ _ _ _ h := Nat.lt_succ_of_le h

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
