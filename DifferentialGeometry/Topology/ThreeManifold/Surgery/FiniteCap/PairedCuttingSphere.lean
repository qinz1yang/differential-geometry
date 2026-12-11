module

public import DifferentialGeometry.Topology.Manifold.OneManifold.UnitCircleCompactDomain
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.SphericalCutCore
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallSeam

@[expose] public section

section CuttingSphereAttachment

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace
open DifferentialGeometry.Geometry.Neck
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev FiniteCap.PairedCuttingSphere.E3 := EuclideanSpace ℝ (Fin 3)
abbrev FiniteCap.PairedCuttingSphere.S2 := Metric.sphere (0 : PairedCuttingSphere.E3) 1

theorem cuttingSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by cases b <;> norm_num [boolSign]

abbrev CuttingSpheres (ι : Type*) := Σ _b : ι × Bool, FiniteCap.PairedCuttingSphere.S2

variable {ι M : Type*} {precision : ι → ℝ}

def cuttingSphereMap (hδ : ∀ i, 0 < precision i)
    (f : ∀ i : ι, bufferedCylinder (precision i) → M) : CuttingSpheres ι → M :=
  fun p => f p.1.1 ⟨(p.2, boolSign p.1.2),
    offset_mem_bufferedCylinder (hδ p.1.1) (cuttingSign_sq p.1.2) p.2⟩

theorem range_cuttingSphereMap (hδ : ∀ i, 0 < precision i)
    (f : ∀ i : ι, bufferedCylinder (precision i) → M) :
    range (cuttingSphereMap hδ f) = ⋃ i, cutFaces (hδ i) (f i) := by
  ext x
  constructor
  · rintro ⟨⟨⟨i, b⟩, y⟩, rfl⟩
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    cases b
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rcases hi with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨⟨(i, false), y⟩, hy⟩
    · exact ⟨⟨(i, true), y⟩, hy⟩

theorem injective_cuttingSphereMap (hδ : ∀ i, 0 < precision i)
    (f : ∀ i : ι, bufferedCylinder (precision i) → M) (hf : ∀ i, Injective (f i))
    (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j)))) :
    Injective (cuttingSphereMap hδ f) := by
  rintro ⟨⟨i, b⟩, y⟩ ⟨⟨j, c⟩, z⟩ he
  have hij : i = j := by
    by_contra hne
    exact disjoint_left.mp (hdisj hne) ⟨_, rfl⟩ ⟨_, he.symm⟩
  subst j
  have hp := hf i he
  have hy : y = z := congrArg (fun q : bufferedCylinder (precision i) => q.val.1) hp
  have hs : boolSign b = boolSign c := congrArg (fun q : bufferedCylinder (precision i) => q.val.2) hp
  have hbc : b = c := by
    cases b <;> cases c
    · rfl
    · have hh : (-1 : ℝ) = 1 := hs
      norm_num at hh
    · have hh : (1 : ℝ) = -1 := hs
      norm_num at hh
    · rfl
  subst c
  subst z
  rfl

theorem cuttingSphereMap_mem_cutCore (hδ : ∀ i, 0 < precision i)
    (f : ∀ i : ι, bufferedCylinder (precision i) → M) (hf : ∀ i, Injective (f i))
    (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j)))) (p : CuttingSpheres ι) :
    cuttingSphereMap hδ f p ∈ cutCore f := by
  rintro hn
  obtain ⟨j, q, hq, he⟩ := mem_iUnion.mp hn
  by_cases hij : p.1.1 = j
  · subst j
    have hp := hf p.1.1 he
    have hs := congrArg (fun q : bufferedCylinder (precision p.1.1) => q.val.2) hp
    change q.val.2 = boolSign p.1.2 at hs
    have hh : -1 < q.val.2 ∧ q.val.2 < 1 := hq
    cases h : p.1.2 <;> simp [h, boolSign] at hs <;> linarith [hh.1, hh.2]
  · exact disjoint_left.mp (hdisj hij) ⟨_, rfl⟩ ⟨q, he⟩

def cuttingSphereAttachment (hδ : ∀ i, 0 < precision i)
    (f : ∀ i : ι, bufferedCylinder (precision i) → M) (hf : ∀ i, Injective (f i))
    (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j)))) :
    CuttingSpheres ι → cutCore f :=
  fun p => ⟨cuttingSphereMap hδ f p, cuttingSphereMap_mem_cutCore hδ f hf hdisj p⟩

variable [TopologicalSpace M]

theorem continuous_cuttingSphereMap (hδ : ∀ i, 0 < precision i)
    (f : ∀ i : ι, bufferedCylinder (precision i) → M) (hf : ∀ i, Continuous (f i)) :
    Continuous (cuttingSphereMap hδ f) := by
  apply continuous_sigma
  intro b
  change Continuous (fun y : FiniteCap.PairedCuttingSphere.S2 => f b.1
    ⟨(y, boolSign b.2), offset_mem_bufferedCylinder (hδ b.1) (cuttingSign_sq b.2) y⟩)
  apply (hf b.1).comp
  apply Continuous.subtype_mk
  exact continuous_id.prodMk continuous_const

theorem isClosedEmbedding_cuttingSphereAttachment [Finite ι] [T2Space M]
    (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
    (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j)))) :
    _root_.Topology.IsClosedEmbedding (cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj) := by
  have hc : Continuous (cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj) :=
    (continuous_cuttingSphereMap hδ f (fun i => (hf i).continuous)).subtype_mk _
  apply hc.isClosedEmbedding
  intro p q he
  exact injective_cuttingSphereMap hδ f (fun i => (hf i).injective) hdisj (congrArg Subtype.val he)

theorem range_cuttingSphereAttachment [Finite ι] [T2Space M]
    (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
    (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
    (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j)))) :
    range (cuttingSphereAttachment hδ f (fun i => (hf i).injective) hdisj) =
      {x : cutCore f | x.val ∈ frontier (cutCore f)} := by
  ext x
  rw [frontier_cutCore hδ f hf hdisj, ← range_cuttingSphereMap hδ f]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, Subtype.ext hp⟩
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end CuttingSphereAttachment

section PairedBallAllSeam

set_option autoImplicit false
noncomputable section
open Set Function Metric

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap

universe u v w
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2))
  (a : E → BoundaryAttachment)

def allCore [Finite E] : TopologicalSpace.Opens (Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v) :=
  ⟨(⋃ (e : E) (b : Bool), range (fun z =>
      (⟨endpoint e b, boundaryPoint N endpoint chart hdisj e b z⟩ :
        Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v)))ᶜ,
    (isClosed_iUnion_of_finite fun e => isClosed_iUnion_of_finite fun b =>
      (isCompact_range (continuous_sigmaMk.comp
        (continuous_boundaryPoint N endpoint chart hdisj e b))).isClosed).isOpen_compl⟩

def allCoreInclusion [Finite E] : allCore N endpoint chart hdisj →
    Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e (a e) x y) :=
  fun x => Quot.mk _ x.val

def allSeamChart (e : E) : SelfAttachment.directSeamDomain →
    Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e (a e) x y) :=
  Quot.map id (fun {_ _} h => ⟨e, h⟩) ∘ seamChart N endpoint chart hdisj e (a e)

theorem allSeamChart_nonneg (e : E) (p : SelfAttachment.directSeamDomain)
    (ht : 0 ≤ p.val.2) :
    allSeamChart N endpoint chart hdisj a e p =
      Quot.mk _ ⟨endpoint e false,
        radialPoint N endpoint chart hdisj e false p.val.1 (1 + p.val.2)
          ⟨by linarith, by linarith [p.property.2.2]⟩⟩ := by
  simp only [allSeamChart, comp_apply, seamChart, dite_eq_left ht]
  rfl

theorem allSeamChart_neg (e : E) (p : SelfAttachment.directSeamDomain)
    (ht : p.val.2 < 0) :
    allSeamChart N endpoint chart hdisj a e p =
      Quot.mk _ ⟨endpoint e true,
        radialPoint N endpoint chart hdisj e true ((a e).val p.val.1) (1 - p.val.2)
          ⟨by linarith, by linarith [p.property.2.1]⟩⟩ := by
  simp only [allSeamChart, comp_apply, seamChart, dite_eq_right (not_le.mpr ht)]
  rfl

theorem allSeamChart_zero (e : E) (z : SelfAttachment.Defs.Sphere (n := 3)) :
    allSeamChart N endpoint chart hdisj a e
      ⟨(z, 0), mem_univ _, by norm_num [SelfAttachment.directSeamDomain]⟩ =
      Quot.mk _ ⟨endpoint e false, boundaryPoint N endpoint chart hdisj e false z⟩ := by
  change Quot.map id (fun {_ _} h => ⟨e, h⟩)
    (seamChart N endpoint chart hdisj e (a e) _) = _
  rw [seamChart_zero]
  rfl

theorem all_local_maps_cover [Finite E]
    (q : Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e (a e) x y)) :
    (∃ x, allCoreInclusion N endpoint chart hdisj a x = q) ∨
      ∃ e z, allSeamChart N endpoint chart hdisj a e
        ⟨(z, 0), mem_univ _, by norm_num [SelfAttachment.directSeamDomain]⟩ = q := by
  classical
  induction q using Quot.inductionOn with
  | h x =>
    by_cases hx : x ∈ allCore N endpoint chart hdisj
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    · right
      have hx' : x ∈ ⋃ (e : E) (b : Bool), range (fun z =>
          (⟨endpoint e b, boundaryPoint N endpoint chart hdisj e b z⟩ :
            Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v)) := not_not.mp hx
      obtain ⟨e, hx'⟩ := mem_iUnion.mp hx'
      obtain ⟨b, z, rfl⟩ := mem_iUnion.mp hx'
      cases b with
      | false => exact ⟨e, z, allSeamChart_zero N endpoint chart hdisj a e z⟩
      | true =>
        refine ⟨e, (a e).val.symm z, ?_⟩
        rw [allSeamChart_zero]
        apply Quot.sound
        refine ⟨e, (a e).val.symm z, Or.inl ⟨rfl, ?_⟩⟩
        rw [(a e).val.apply_symm_apply]

theorem range_allCoreInclusion_union_iUnion_range_allSeamChart [Finite E] :
    range (allCoreInclusion N endpoint chart hdisj a) ∪
      (⋃ e, range (allSeamChart N endpoint chart hdisj a e)) = univ := by
  apply eq_univ_of_forall
  intro q
  rcases all_local_maps_cover N endpoint chart hdisj a q with h | ⟨e, z, hz⟩
  · exact Or.inl h
  · exact Or.inr (mem_iUnion.mpr ⟨e, _, hz⟩)

end DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap
end
end PairedBallAllSeam
