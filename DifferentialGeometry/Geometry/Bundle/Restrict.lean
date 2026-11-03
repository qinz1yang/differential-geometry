module

public import DifferentialGeometry.Topology.Manifold.OpenTarget

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

universe uE uB uF u v w

variable {VE : Type uE} [NormedAddCommGroup VE] [NormedSpace ℝ VE]
  {HE : Type uE} [TopologicalSpace HE]
  {VB : Type uB} [NormedAddCommGroup VB] [NormedSpace ℝ VB]
  {HB : Type uB} [TopologicalSpace HB]
  {VF : Type uF} [NormedAddCommGroup VF] [NormedSpace ℝ VF]
  {HF : Type uF} [TopologicalSpace HF]

structure SmoothFiberBundle (IE : ModelWithCorners ℝ VE HE)
    (IB : ModelWithCorners ℝ VB HB) (IF : ModelWithCorners ℝ VF HF)
    (F : Type u) (E : Type v) (B : Type w)
    [TopologicalSpace F] [TopologicalSpace E] [TopologicalSpace B]
    [ChartedSpace HE E] [ChartedSpace HB B] [ChartedSpace HF F] where
  domain : TopologicalSpace.Opens E
  proj : C(domain, B)
  proj_smooth : ContMDiff IE IB ∞ proj
  proj_submersion : ∀ x, Surjective (mfderiv IE IB proj x)
  neighborhood : B → TopologicalSpace.Opens B
  mem_neighborhood : ∀ b, b ∈ neighborhood b
  trivialization : (b : B) →
    (TopologicalSpace.Opens.comap proj (neighborhood b))
      ≃ₘ⟮IE, IB.prod IF⟯ ((neighborhood b) × F)
  projection_trivialization : ∀ b x, ((trivialization b x).1).val = proj x.val

namespace SmoothFiberBundle

variable {IE : ModelWithCorners ℝ VE HE} {IB : ModelWithCorners ℝ VB HB}
  {IF : ModelWithCorners ℝ VF HF} {F : Type u} {E : Type v} {B : Type w}
  [TopologicalSpace F] [TopologicalSpace E] [TopologicalSpace B]
  [ChartedSpace HE E] [ChartedSpace HB B] [ChartedSpace HF F]
  (p : SmoothFiberBundle IE IB IF F E B)

def restrictDomain (O : TopologicalSpace.Opens B) : TopologicalSpace.Opens E :=
  ⟨{x | ∃ h : x ∈ p.domain, p.proj ⟨x, h⟩ ∈ O}, by
    have hset : {x | ∃ h : x ∈ p.domain, p.proj ⟨x, h⟩ ∈ O} =
        Subtype.val '' (p.proj ⁻¹' (O : Set B)) := by
      ext x
      constructor
      · rintro ⟨h, hx⟩
        exact ⟨⟨x, h⟩, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
    rw [hset]
    exact p.domain.isOpen.isOpenMap_subtype_val _ (O.isOpen.preimage p.proj.continuous)⟩

variable {p}

theorem mem_restrictDomain {O : TopologicalSpace.Opens B} {x : E} :
    x ∈ p.restrictDomain O ↔ ∃ h : x ∈ p.domain, p.proj ⟨x, h⟩ ∈ O :=
  Iff.rfl

variable (p)

theorem restrictDomain_le (O : TopologicalSpace.Opens B) :
    p.restrictDomain O ≤ p.domain :=
  fun _ hx => hx.fst

theorem restrictDomain_eq_preimage (O : TopologicalSpace.Opens B) :
    (p.restrictDomain O : Set E) = Subtype.val '' (p.proj ⁻¹' (O : Set B)) := by
  ext x
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩

theorem isOpenEmbedding_restrictDomain_subtypeVal (O : TopologicalSpace.Opens B) :
    Topology.IsOpenEmbedding (Subtype.val : p.restrictDomain O → E) :=
  (p.restrictDomain O).isOpen.isOpenEmbedding_subtypeVal

def restrictProj (O : TopologicalSpace.Opens B) : C(p.restrictDomain O, O) where
  toFun x :=
    ⟨p.proj (TopologicalSpace.Opens.inclusion (p.restrictDomain_le O) x), x.2.snd⟩
  continuous_toFun :=
    (p.proj.continuous.comp (continuous_inclusion (p.restrictDomain_le O))).subtype_mk _

theorem restrictProj_val (O : TopologicalSpace.Opens B) (x : p.restrictDomain O) :
    (p.restrictProj O x : B) =
      p.proj (TopologicalSpace.Opens.inclusion (p.restrictDomain_le O) x) :=
  rfl

theorem contMDiff_restrictProj (O : TopologicalSpace.Opens B) :
    ContMDiff IE IB ∞ (p.restrictProj O) :=
  (ContMDiff.subtypeVal_comp_iff O _).mp
    (p.proj_smooth.comp (contMDiff_inclusion (p.restrictDomain_le O)))

theorem mfderiv_restrictProj (O : TopologicalSpace.Opens B) (x : p.restrictDomain O) :
    mfderiv IE IB (p.restrictProj O) x =
      mfderiv IE IB p.proj
        (TopologicalSpace.Opens.inclusion (p.restrictDomain_le O) x) := by
  rw [← DifferentialGeometry.Topology.mfderiv_subtypeVal_comp O (p.restrictProj O) x]
  change mfderiv IE IB
    (p.proj ∘ TopologicalSpace.Opens.inclusion (p.restrictDomain_le O)) x = _
  rw [mfderiv_comp x (p.proj_smooth.mdifferentiableAt (by simp))
    ((contMDiff_inclusion (p.restrictDomain_le O)).mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)),
    DifferentialGeometry.mfderiv_opens_incl]
  rfl

theorem restrictProj_submersion (O : TopologicalSpace.Opens B)
    (x : p.restrictDomain O) :
    Surjective (mfderiv IE IB (p.restrictProj O) x) := by
  rw [p.mfderiv_restrictProj O x]
  exact p.proj_submersion _

def restrictNeighborhood (O : TopologicalSpace.Opens B) (b : O) :
    TopologicalSpace.Opens O :=
  TopologicalSpace.Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ (p.neighborhood b.val)

theorem mem_restrictNeighborhood (O : TopologicalSpace.Opens B) (b : O) :
    b ∈ p.restrictNeighborhood O b :=
  p.mem_neighborhood b.val

section Triv

variable (O : TopologicalSpace.Opens B) (b : O)

def restrictTrivIn
    (x : TopologicalSpace.Opens.comap (p.restrictProj O) (p.restrictNeighborhood O b)) :
    TopologicalSpace.Opens.comap p.proj (p.neighborhood b.val) :=
  ⟨TopologicalSpace.Opens.inclusion (p.restrictDomain_le O) x.val, x.2⟩

private theorem trivialization_fst_val (b : B)
    (a : TopologicalSpace.Opens.comap p.proj (p.neighborhood b)) :
    ((p.trivialization b a).1).val = p.proj a.val :=
  p.projection_trivialization b a

def restrictTrivFun
    (x : TopologicalSpace.Opens.comap (p.restrictProj O) (p.restrictNeighborhood O b)) :
    p.restrictNeighborhood O b × F :=
  (⟨⟨((p.trivialization b.val (p.restrictTrivIn O b x)).1).val, by
      rw [p.trivialization_fst_val]
      exact x.val.2.snd⟩, ((p.trivialization b.val (p.restrictTrivIn O b x)).1).2⟩,
    (p.trivialization b.val (p.restrictTrivIn O b x)).2)

def restrictTrivInv (y : p.restrictNeighborhood O b × F) :
    TopologicalSpace.Opens.comap (p.restrictProj O) (p.restrictNeighborhood O b) :=
  let a := (p.trivialization b.val).symm (⟨y.1.val.val, y.1.2⟩, y.2)
  have ha : p.proj a.val = y.1.val.val := by
    rw [← p.trivialization_fst_val, Diffeomorph.apply_symm_apply]
  ⟨⟨a.val.val, a.val.2, by
      change p.proj a.val ∈ O
      rw [ha]
      exact y.1.val.2⟩, by
    change p.proj a.val ∈ p.neighborhood b.val
    rw [ha]
    exact y.1.2⟩

private theorem restrictTrivInv_in (y : p.restrictNeighborhood O b × F) :
    p.restrictTrivIn O b (p.restrictTrivInv O b y) =
      (p.trivialization b.val).symm (⟨y.1.val.val, y.1.2⟩, y.2) :=
  rfl

private theorem restrictTrivFun_in
    (x : TopologicalSpace.Opens.comap (p.restrictProj O) (p.restrictNeighborhood O b)) :
    (p.trivialization b.val).symm
        (⟨(p.restrictTrivFun O b x).1.val.val, (p.restrictTrivFun O b x).1.2⟩,
          (p.restrictTrivFun O b x).2) = p.restrictTrivIn O b x := by
  rw [show (⟨(p.restrictTrivFun O b x).1.val.val, (p.restrictTrivFun O b x).1.2⟩,
      (p.restrictTrivFun O b x).2) = p.trivialization b.val (p.restrictTrivIn O b x)
      from rfl,
    Diffeomorph.symm_apply_apply]

private theorem contMDiff_restrictTrivIn :
    ContMDiff IE IE ∞ (p.restrictTrivIn O b) := by
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  have h : ContMDiff IE IE ∞
      (fun x : TopologicalSpace.Opens.comap (p.restrictProj O)
          (p.restrictNeighborhood O b) => (x.val.val : E)) :=
    contMDiff_subtype_val.comp contMDiff_subtype_val
  exact h

theorem contMDiff_restrictTrivFun :
    ContMDiff IE (IB.prod IF) ∞ (p.restrictTrivFun O b) := by
  have hT : ContMDiff IE (IB.prod IF) ∞
      (fun x => p.trivialization b.val (p.restrictTrivIn O b x)) :=
    (p.trivialization b.val).contMDiff.comp (p.contMDiff_restrictTrivIn O b)
  refine ContMDiff.prodMk ?_ (contMDiff_snd.comp hT)
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  have h : ContMDiff IE IB ∞
      (fun x => ((p.trivialization b.val (p.restrictTrivIn O b x)).1 : B)) :=
    contMDiff_subtype_val.comp (contMDiff_fst.comp hT)
  exact h

theorem contMDiff_restrictTrivInv :
    ContMDiff (IB.prod IF) IE ∞ (p.restrictTrivInv O b) := by
  have hin : ContMDiff (IB.prod IF) (IB.prod IF) ∞
      (fun y : p.restrictNeighborhood O b × F =>
        ((⟨y.1.val.val, y.1.2⟩ : p.neighborhood b.val), y.2)) := by
    refine ContMDiff.prodMk ?_ contMDiff_snd
    refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
    exact (contMDiff_subtype_val.comp contMDiff_subtype_val).comp contMDiff_fst
  have hT : ContMDiff (IB.prod IF) IE ∞
      (fun y : p.restrictNeighborhood O b × F =>
        (p.trivialization b.val).symm (⟨y.1.val.val, y.1.2⟩, y.2)) :=
    (p.trivialization b.val).symm.contMDiff.comp hin
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
  have h : ContMDiff (IB.prod IF) IE ∞
      (fun y : p.restrictNeighborhood O b × F =>
        (((p.trivialization b.val).symm (⟨y.1.val.val, y.1.2⟩, y.2)).val.val : E)) :=
    (contMDiff_subtype_val.comp contMDiff_subtype_val).comp hT
  exact h

def restrictTrivialization :
    TopologicalSpace.Opens.comap (p.restrictProj O) (p.restrictNeighborhood O b)
      ≃ₘ⟮IE, IB.prod IF⟯ (p.restrictNeighborhood O b × F) where
  toFun := p.restrictTrivFun O b
  invFun := p.restrictTrivInv O b
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    have h := congrArg (fun a : TopologicalSpace.Opens.comap p.proj (p.neighborhood b.val) =>
      a.val.val) (p.restrictTrivFun_in O b x)
    exact h
  right_inv y := by
    have h := Diffeomorph.apply_symm_apply (p.trivialization b.val) (⟨y.1.val.val, y.1.2⟩, y.2)
    rw [← p.restrictTrivInv_in O b y] at h
    rcases y with ⟨⟨⟨c, hcO⟩, hc⟩, θ⟩
    simp only [Prod.ext_iff] at h
    refine Prod.ext ?_ h.2
    apply Subtype.ext
    apply Subtype.ext
    have h3 := congrArg Subtype.val h.1
    exact h3
  contMDiff_toFun := p.contMDiff_restrictTrivFun O b
  contMDiff_invFun := p.contMDiff_restrictTrivInv O b

theorem restrictProjection_trivialization
    (x : TopologicalSpace.Opens.comap (p.restrictProj O) (p.restrictNeighborhood O b)) :
    ((p.restrictTrivialization O b x).1).val = p.restrictProj O x.val := by
  apply Subtype.ext
  change ((p.trivialization b.val (p.restrictTrivIn O b x)).1).val = _
  rw [p.trivialization_fst_val]
  rfl

end Triv

theorem restrictDomain_eq (O : TopologicalSpace.Opens B) :
    (p.restrictDomain O : Set E) =
      Subtype.val '' {x : p.domain | p.proj x ∈ range (Subtype.val : O → B)} := by
  ext x
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, ⟨⟨_, hx⟩, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨c, hc⟩, rfl⟩
    refine ⟨y.2, ?_⟩
    rw [← hc]
    exact c.2

theorem restrictProj_eq (O : TopologicalSpace.Opens B) (x : p.restrictDomain O) :
    ∃ hx : (x : E) ∈ p.domain,
      p.proj ⟨x, hx⟩ = ((p.restrictProj O x : O) : B) :=
  ⟨x.2.fst, rfl⟩

theorem val_image_restrictProj_preimage (O : TopologicalSpace.Opens B) {A : Set B}
    (hA : A ⊆ O) :
    Subtype.val '' ((p.restrictProj O) ⁻¹' (Subtype.val ⁻¹' A : Set O)) =
      Subtype.val '' (p.proj ⁻¹' A) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y.val, p.restrictDomain_le O y.2⟩, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y.val, y.2, hA hy⟩, hy, rfl⟩

theorem restrict_link (O : TopologicalSpace.Opens B) {A : Set B} (hA : A ⊆ O) :
    Subtype.val '' ((p.restrictProj O) ⁻¹' (Subtype.val ⁻¹' A : Set O)) =
        Subtype.val '' (p.proj ⁻¹' A) ∧
      (p.restrictDomain O : Set E) =
        Subtype.val '' {x : p.domain | p.proj x ∈ range (Subtype.val : O → B)} ∧
      Topology.IsOpenEmbedding (Subtype.val : O → B) ∧
      ∀ c : O, Bijective (mfderiv IB IB (Subtype.val : O → B) c) :=
  ⟨p.val_image_restrictProj_preimage O hA, p.restrictDomain_eq O,
    O.isOpen.isOpenEmbedding_subtypeVal,
    fun c => by rw [DifferentialGeometry.mfderiv_subtype_val O c]; exact bijective_id⟩

def restrict (O : TopologicalSpace.Opens B) :
    SmoothFiberBundle IE IB IF F E O where
  domain := p.restrictDomain O
  proj := p.restrictProj O
  proj_smooth := p.contMDiff_restrictProj O
  proj_submersion := p.restrictProj_submersion O
  neighborhood := p.restrictNeighborhood O
  mem_neighborhood := p.mem_restrictNeighborhood O
  trivialization := p.restrictTrivialization O
  projection_trivialization := p.restrictProjection_trivialization O

end SmoothFiberBundle

end DifferentialGeometry
