import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormRP3Pieces
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusIntervalPiece74
import DifferentialGeometry.Topology.Connected.Products

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

section Sphere

local instance closureSphereConnected_JN74 : ConnectedSpace ClosureSphere.{u} :=
  have hS : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere (by
      rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)
  Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous

variable {W : CompactCarrier.{u}} (F : ClosureSphere.{u} × Icc (0 : ℝ) 1 → W.Carrier)
  (hF : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) W.model ∞ F)
  (hFb : ∀ p, Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) W.model F p)) (hFi : Injective F)

def sphereEndSet74 (b : Bool) : Set (ClosureSphere.{u} × Icc (0 : ℝ) 1) :=
  range fun z => (z, iccEnd b)

theorem mem_sphereEndSet74 {b : Bool} {p : ClosureSphere.{u} × Icc (0 : ℝ) 1} :
    p ∈ sphereEndSet74 b ↔ p.2 = iccEnd b := by
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro h
    exact ⟨p.1, Prod.ext rfl h.symm⟩

theorem sphereInterval_boundary_eq74 :
    (𝓡∂ 3).boundary (sphereIntervalPiece F hF hFb hFi).Piece =
      sphereEndSet74 false ∪ sphereEndSet74 true := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h1 := DifferentialGeometry.Manifold.euclideanHalfSpaceProd_boundary
    (ClosureSphere.{u} × Icc (0 : ℝ) 1)
  have h2 : ((𝓡 2).prod (𝓡∂ 1)).boundary (ClosureSphere.{u} × Icc (0 : ℝ) 1) =
      Set.prod univ ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) :=
    ModelWithCorners.boundary_of_boundaryless_left
  refine h1.trans (h2.trans ?_)
  rw [boundary_Icc]
  ext p
  rw [mem_union, mem_sphereEndSet74, mem_sphereEndSet74]
  have hbot : (⊥ : Icc (0 : ℝ) 1) = iccEnd false := Subtype.ext (by simp [iccEnd])
  have htop : (⊤ : Icc (0 : ℝ) 1) = iccEnd true := Subtype.ext (by simp [iccEnd])
  constructor
  · rintro ⟨-, hp | hp⟩
    · exact Or.inl (hp.trans hbot)
    · exact Or.inr (hp.trans htop)
  · rintro (hp | hp)
    · exact ⟨mem_univ _, Or.inl (hp.trans hbot.symm)⟩
    · exact ⟨mem_univ _, Or.inr (hp.trans htop.symm)⟩

theorem connectedComponentIn_sphereEnd74 (b : Bool) {x : ClosureSphere.{u} × Icc (0 : ℝ) 1}
    (hx : x ∈ sphereEndSet74 b) :
    connectedComponentIn (sphereEndSet74 false ∪ sphereEndSet74 true) x = sphereEndSet74 b := by
  have hx2 : x.2 = iccEnd b := mem_sphereEndSet74.mp hx
  have hxeq : x = (x.1, iccEnd b) := Prod.ext rfl hx2
  have hset : sphereEndSet74 false ∪ sphereEndSet74 true =
      (Set.univ : Set ClosureSphere.{u}) ×ˢ ({iccEnd false, iccEnd true} : Set (Icc (0 : ℝ) 1)) := by
    ext p
    constructor
    · rintro (hp | hp)
      · rcases hp with ⟨z, rfl⟩
        exact Set.mk_mem_prod (mem_univ z) (by simp)
      · rcases hp with ⟨z, rfl⟩
        exact Set.mk_mem_prod (mem_univ z) (by simp)
    · rintro ⟨-, hp⟩
      rcases hp with hp | hp
      · left
        exact ⟨p.1, Prod.ext rfl hp.symm⟩
      · right
        exact ⟨p.1, Prod.ext rfl hp.symm⟩
  rw [hxeq, hset]
  rw [DifferentialGeometry.Topology.connectedComponentIn_prod_of_preconnected
    (A := ClosureSphere.{u}) (B := Icc (0 : ℝ) 1)
    (s := ({iccEnd false, iccEnd true} : Set (Icc (0 : ℝ) 1)))
    (a := x.1) (b := iccEnd b) isPreconnected_univ (by cases b <;> simp)]
  ext p
  constructor
  · rintro ⟨-, hp⟩
    rw [Set.mem_singleton_iff] at hp
    exact ⟨p.1, Prod.ext rfl hp.symm⟩
  · rintro ⟨z, hz⟩
    rw [← hz]
    exact Set.mk_mem_prod (mem_univ z) (by simp)

def sphereBasePoint74 : ClosureSphere.{u} :=
  ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩

theorem sphereEnd_mem_boundary74 (b : Bool) :
    (sphereBasePoint74, iccEnd b) ∈ (𝓡∂ 3).boundary (sphereIntervalPiece F hF hFb hFi).Piece := by
  rw [sphereInterval_boundary_eq74]
  cases b
  exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩]

def sphereIntervalFace74 (b : Bool) : ModelBoundaryFace (sphereIntervalPiece F hF hFb hFi) :=
  ⟨sphereEndSet74 b, (sphereBasePoint74, iccEnd b), sphereEnd_mem_boundary74 F hF hFb hFi b, by
    rw [sphereInterval_boundary_eq74]
    exact (connectedComponentIn_sphereEnd74 b ⟨_, rfl⟩).symm⟩

theorem sphereIntervalFace74_val (b : Bool) :
    (sphereIntervalFace74 F hF hFb hFi b).1 =
      slimModelEnd (SlimModel.sphereInterval (sphereIntervalPieceDiffeo F hF hFb hFi)) b :=
  rfl

theorem sphereIntervalFace74_exhausted (Fc : ModelBoundaryFace (sphereIntervalPiece F hF hFb hFi)) :
    ∃ b, sphereIntervalFace74 F hF hFb hFi b = Fc := by
  obtain ⟨C, x, hx, rfl⟩ := Fc
  have hx' : x ∈ sphereEndSet74 false ∪ sphereEndSet74 true := by
    rw [← sphereInterval_boundary_eq74 F hF hFb hFi]
    exact hx
  have key : ∀ b, x ∈ sphereEndSet74 b → ∃ b', sphereIntervalFace74 F hF hFb hFi b' =
      ⟨connectedComponentIn ((𝓡∂ 3).boundary (sphereIntervalPiece F hF hFb hFi).Piece) x, x, hx,
        rfl⟩ := by
    intro b hb
    refine ⟨b, Subtype.ext ?_⟩
    change sphereEndSet74 b = connectedComponentIn
      ((𝓡∂ 3).boundary (sphereIntervalPiece F hF hFb hFi).Piece) x
    rw [sphereInterval_boundary_eq74]
    exact (connectedComponentIn_sphereEnd74 b hb).symm
  rcases hx' with h | h
  exacts [key false h, key true h]

theorem image_sphereInterval_end74 (b : Bool) :
    (sphereIntervalPiece F hF hFb hFi).map ''
        slimModelEnd (SlimModel.sphereInterval (sphereIntervalPieceDiffeo F hF hFb hFi)) b =
      range fun z => F (z, iccEnd b) := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, rfl⟩

end Sphere

section Torus

variable {W : CompactCarrier.{0}} (F : Torus × Icc (0 : ℝ) 1 → W.Carrier)
  (hF : ContMDiff (torusModel.prod (𝓡∂ 1)) W.model ∞ F)
  (hFb : ∀ p, Bijective (mfderiv (torusModel.prod (𝓡∂ 1)) W.model F p)) (hFi : Injective F)

def torusEndSet74 (b : Bool) : Set (Torus × Icc (0 : ℝ) 1) :=
  range fun z => (z, iccEnd b)

theorem mem_torusEndSet74 {b : Bool} {p : Torus × Icc (0 : ℝ) 1} :
    p ∈ torusEndSet74 b ↔ p.2 = iccEnd b := by
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro h
    exact ⟨p.1, Prod.ext rfl h.symm⟩

theorem torusInterval_boundary_eq74 :
    (𝓡∂ 3).boundary (torusIntervalPiece F hF hFb hFi).Piece =
      torusEndSet74 false ∪ torusEndSet74 true := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h1 : letI := torusIccChartedSpace74
      (𝓡∂ 3).boundary (Torus × Icc (0 : ℝ) 1) =
        (torusModel.prod (𝓡∂ 1)).boundary (Torus × Icc (0 : ℝ) 1) :=
    boundary_transHomeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) torusIccHomeomorph74
      torusIccCoordinates74 torusIccHomeomorph74_compat
  have h2 : (torusModel.prod (𝓡∂ 1)).boundary (Torus × Icc (0 : ℝ) 1) =
      Set.prod univ ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) :=
    ModelWithCorners.boundary_of_boundaryless_left
  refine h1.trans (h2.trans ?_)
  rw [boundary_Icc]
  ext p
  rw [mem_union, mem_torusEndSet74, mem_torusEndSet74]
  have hbot : (⊥ : Icc (0 : ℝ) 1) = iccEnd false := Subtype.ext (by simp [iccEnd])
  have htop : (⊤ : Icc (0 : ℝ) 1) = iccEnd true := Subtype.ext (by simp [iccEnd])
  constructor
  · rintro ⟨-, hp | hp⟩
    · exact Or.inl (hp.trans hbot)
    · exact Or.inr (hp.trans htop)
  · rintro (hp | hp)
    · exact ⟨mem_univ _, Or.inl (hp.trans hbot.symm)⟩
    · exact ⟨mem_univ _, Or.inr (hp.trans htop.symm)⟩

theorem connectedComponentIn_torusEnd74 (b : Bool) {x : Torus × Icc (0 : ℝ) 1}
    (hx : x ∈ torusEndSet74 b) :
    connectedComponentIn (torusEndSet74 false ∪ torusEndSet74 true) x = torusEndSet74 b := by
  have hx2 : x.2 = iccEnd b := mem_torusEndSet74.mp hx
  have hxeq : x = (x.1, iccEnd b) := Prod.ext rfl hx2
  have hset : torusEndSet74 false ∪ torusEndSet74 true =
      (Set.univ : Set Torus) ×ˢ ({iccEnd false, iccEnd true} : Set (Icc (0 : ℝ) 1)) := by
    ext p
    constructor
    · rintro (hp | hp)
      · rcases hp with ⟨z, rfl⟩
        exact Set.mk_mem_prod (mem_univ z) (by simp)
      · rcases hp with ⟨z, rfl⟩
        exact Set.mk_mem_prod (mem_univ z) (by simp)
    · rintro ⟨-, hp⟩
      rcases hp with hp | hp
      · left
        exact ⟨p.1, Prod.ext rfl hp.symm⟩
      · right
        exact ⟨p.1, Prod.ext rfl hp.symm⟩
  rw [hxeq, hset]
  rw [DifferentialGeometry.Topology.connectedComponentIn_prod_of_preconnected
    (A := Torus) (B := Icc (0 : ℝ) 1)
    (s := ({iccEnd false, iccEnd true} : Set (Icc (0 : ℝ) 1)))
    (a := x.1) (b := iccEnd b) isPreconnected_univ (by cases b <;> simp)]
  ext p
  constructor
  · rintro ⟨-, hp⟩
    rw [Set.mem_singleton_iff] at hp
    exact ⟨p.1, Prod.ext rfl hp.symm⟩
  · rintro ⟨z, hz⟩
    rw [← hz]
    exact Set.mk_mem_prod (mem_univ z) (by simp)

theorem torusEnd_mem_boundary74 (b : Bool) :
    ((1 : Torus), iccEnd b) ∈ (𝓡∂ 3).boundary (torusIntervalPiece F hF hFb hFi).Piece := by
  rw [torusInterval_boundary_eq74]
  cases b
  exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩]

def torusIntervalFace74 (b : Bool) : ModelBoundaryFace (torusIntervalPiece F hF hFb hFi) :=
  ⟨torusEndSet74 b, ((1 : Torus), iccEnd b), torusEnd_mem_boundary74 F hF hFb hFi b, by
    rw [torusInterval_boundary_eq74]
    exact (connectedComponentIn_torusEnd74 b ⟨_, rfl⟩).symm⟩

theorem torusIntervalFace74_val (b : Bool) :
    (torusIntervalFace74 F hF hFb hFi b).1 =
      slimModelEnd (SlimModel.torusInterval (torusIntervalPieceDiffeo F hF hFb hFi)) b :=
  rfl

theorem torusIntervalFace74_exhausted (Fc : ModelBoundaryFace (torusIntervalPiece F hF hFb hFi)) :
    ∃ b, torusIntervalFace74 F hF hFb hFi b = Fc := by
  obtain ⟨C, x, hx, rfl⟩ := Fc
  have hx' : x ∈ torusEndSet74 false ∪ torusEndSet74 true := by
    rw [← torusInterval_boundary_eq74 F hF hFb hFi]
    exact hx
  have key : ∀ b, x ∈ torusEndSet74 b → ∃ b', torusIntervalFace74 F hF hFb hFi b' =
      ⟨connectedComponentIn ((𝓡∂ 3).boundary (torusIntervalPiece F hF hFb hFi).Piece) x, x, hx,
        rfl⟩ := by
    intro b hb
    refine ⟨b, Subtype.ext ?_⟩
    change torusEndSet74 b = connectedComponentIn
      ((𝓡∂ 3).boundary (torusIntervalPiece F hF hFb hFi).Piece) x
    rw [torusInterval_boundary_eq74]
    exact (connectedComponentIn_torusEnd74 b hb).symm
  rcases hx' with h | h
  exacts [key false h, key true h]

theorem image_torusInterval_end74 (b : Bool) :
    (torusIntervalPiece F hF hFb hFi).map ''
        slimModelEnd (SlimModel.torusInterval (torusIntervalPieceDiffeo F hF hFb hFi)) b =
      range fun z => F (z, iccEnd b) := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, rfl⟩

end Torus

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
