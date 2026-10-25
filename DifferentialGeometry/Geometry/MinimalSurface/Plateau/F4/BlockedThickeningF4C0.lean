import DifferentialGeometry.Geometry.MinimalSurface.Plateau.F4.OutputF4D
import DifferentialGeometry.Topology.PiecewiseLinear.Approximation.PiecewiseApproximation

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Geometry

universe u

section Engine

variable {M : Type u} [TopologicalSpace M]

theorem IsTwoSidedFace.subset_frontier {Nb : Set M} {R : M → M} {O : Set M}
    {sd : Bool → Set M} (h : IsTwoSidedFace Nb R O sd) (b : Bool) :
    sd b ⊆ frontier Nb ∩ R ⁻¹' O := by
  obtain ⟨-, hunion, -⟩ := h
  rw [← hunion]
  cases b
  · exact subset_union_right
  · exact subset_union_left

theorem isTwoSidedFace_of_sections {Nb : Set M} {R : M → M} {O : Set M}
    (sec : Bool → M → M) (hO : IsPreconnected O) (hcont : ∀ b, ContinuousOn (sec b) O)
    (hfr : ∀ b, ∀ y ∈ O, sec b y ∈ frontier Nb) (hR : ∀ b, ∀ y ∈ O, R (sec b y) = y)
    (hdisj : ∀ y ∈ O, ∀ y' ∈ O, sec true y ≠ sec false y')
    (hcover : frontier Nb ∩ R ⁻¹' O ⊆ sec true '' O ∪ sec false '' O) :
    IsTwoSidedFace Nb R O (fun b => sec b '' O) := by
  refine ⟨?_, ?_, fun b => ⟨hO.image _ (hcont b), ?_, ?_, sec b, hcont b,
    fun y hy => ⟨⟨y, hy, rfl⟩, hR b y hy⟩⟩⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', hyy⟩
    exact hdisj y hy y' hy' hyy.symm
  · refine Subset.antisymm ?_ hcover
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · refine ⟨hfr true y hy, ?_⟩
      change R (sec true y) ∈ O
      rw [hR true y hy]
      exact hy
    · refine ⟨hfr false y hy, ?_⟩
      change R (sec false y) ∈ O
      rw [hR false y hy]
      exact hy
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hyy
    rw [hR b y hy, hR b y' hy'] at hyy
    rw [hyy]
  · ext y
    constructor
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
      rw [hR b y' hy']
      exact hy'
    · intro hy
      exact ⟨sec b y, ⟨y, hy, rfl⟩, hR b y hy⟩

theorem isTwoSidedFace_congr {Nb : Set M} {R R' : M → M} {O : Set M} {sd : Bool → Set M}
    (hpre : frontier Nb ∩ R ⁻¹' O = frontier Nb ∩ R' ⁻¹' O)
    (hRR : EqOn R R' (frontier Nb ∩ R ⁻¹' O)) (h : IsTwoSidedFace Nb R O sd) :
    IsTwoSidedFace Nb R' O sd := by
  have hsub : ∀ b, sd b ⊆ frontier Nb ∩ R ⁻¹' O := h.subset_frontier
  obtain ⟨hdisj, hunion, hb⟩ := h
  refine ⟨hdisj, hunion.trans hpre, fun b => ?_⟩
  obtain ⟨hpc, hinj, himg, sec, hsc, hsec⟩ := hb b
  refine ⟨hpc, hinj.congr (hRR.mono (hsub b)), ?_, sec, hsc, fun y hy => ?_⟩
  · rw [← (hRR.mono (hsub b)).image_eq]
    exact himg
  · obtain ⟨h1, h2⟩ := hsec y hy
    refine ⟨h1, ?_⟩
    rw [← hRR (hsub b h1)]
    exact h2

theorem isTwoSidedFace_congr_frontier {Nb : Set M} {R R' : M → M} {O : Set M}
    {sd : Bool → Set M} (hRR : EqOn R R' (frontier Nb)) (h : IsTwoSidedFace Nb R O sd) :
    IsTwoSidedFace Nb R' O sd := by
  refine isTwoSidedFace_congr ?_ (hRR.mono inter_subset_left) h
  ext x
  constructor
  · rintro ⟨hx, hxO⟩
    refine ⟨hx, ?_⟩
    rw [mem_preimage, ← hRR hx]
    exact hxO
  · rintro ⟨hx, hxO⟩
    refine ⟨hx, ?_⟩
    rw [mem_preimage, hRR hx]
    exact hxO

end Engine

section Slab

def slab (g τ : ℂ → ℝ) : Set (ℂ × ℝ) := {q | |q.2 - g q.1| ≤ τ q.1}

def sheetGraph (g : ℂ → ℝ) (V : Set ℂ) : Set (ℂ × ℝ) := (fun u => (u, g u)) '' V

theorem isClosed_slab {g τ : ℂ → ℝ} (hg : Continuous g) (hτ : Continuous τ) :
    IsClosed (slab g τ) :=
  isClosed_le (continuous_snd.sub (hg.comp continuous_fst)).abs (hτ.comp continuous_fst)

def thicknessRule {ι : Type*} (g τ : ι → ℂ → ℝ) (W : Set ℂ) : Prop :=
  ∀ u ∈ W, (∀ j, 0 < τ j u) ∧ ∀ j k, j ≠ k → τ j u + τ k u < |g j u - g k u|

theorem thicknessRule_of_powerBound {ι : Type*} {g τ : ι → ℂ → ℝ} {W : Set ℂ}
    {r : ℂ → ℝ} {m : ℕ} {c : ℝ}
    (hsep : ∀ u ∈ W, ∀ j k, j ≠ k → c * r u ^ m ≤ |g j u - g k u|)
    (hτ : ∀ u ∈ W, ∀ j, 0 < τ j u ∧ 2 * τ j u < c * r u ^ m) :
    thicknessRule g τ W := by
  intro u hu
  refine ⟨fun j => (hτ u hu j).1, fun j k hjk => ?_⟩
  have h1 := (hτ u hu j).2
  have h2 := (hτ u hu k).2
  have h3 := hsep u hu j k hjk
  linarith

def crossRule (a κ τ₀ : ℝ) : Prop := 0 < a ∧ 0 < τ₀ ∧ 2 * τ₀ ≤ a * κ

def crossSheet (a : ℝ) (b : Bool) (u : ℂ) : ℝ := if b then a * u.re else 0

theorem crossSheet_false (a : ℝ) (u : ℂ) : crossSheet a false u = 0 := rfl

theorem crossSheet_true (a : ℝ) (u : ℂ) : crossSheet a true u = a * u.re := rfl

theorem continuous_crossSheet (a : ℝ) (b : Bool) : Continuous (crossSheet a b) := by
  cases b
  · rw [show crossSheet a false = fun _ => 0 from funext (crossSheet_false a)]
    exact continuous_const
  · rw [show crossSheet a true = fun u => a * u.re from funext (crossSheet_true a)]
    exact continuous_const.mul Complex.continuous_re

def crossFace (κ : ℝ) : Set ℂ := {u | κ < |u.re|}

theorem isOpen_crossFace (κ : ℝ) : IsOpen (crossFace κ) :=
  isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_re)

theorem thicknessRule_of_crossRule {a κ τ₀ : ℝ} (h : crossRule a κ τ₀) :
    thicknessRule (crossSheet a) (fun _ _ => τ₀) (crossFace κ) := by
  obtain ⟨ha, hτ, hrule⟩ := h
  intro u hu
  refine ⟨fun _ => hτ, fun j k hjk => ?_⟩
  have hu' : κ < |u.re| := hu
  have hlt : 2 * τ₀ < a * |u.re| := lt_of_le_of_lt hrule (mul_lt_mul_of_pos_left hu' ha)
  have habs : |a * u.re| = a * |u.re| := by rw [abs_mul, abs_of_pos ha]
  cases j <;> cases k
  · exact absurd rfl hjk
  · rw [crossSheet_false, crossSheet_true, zero_sub, abs_neg, habs]
    linarith
  · rw [crossSheet_false, crossSheet_true, sub_zero, habs]
    linarith
  · exact absurd rfl hjk

structure IsSlabBlockModel {ι : Type*} (g τ : ι → ℂ → ℝ) (W : Set ℂ)
    (Nb : Set (ℂ × ℝ)) (R : ℂ × ℝ → ℂ × ℝ) : Prop where
  finite : Finite ι
  W_open : IsOpen W
  g_cont : ∀ j, Continuous (g j)
  tau_cont : ∀ j, Continuous (τ j)
  rule : thicknessRule g τ W
  Nb_closed : IsClosed Nb
  Nb_face : Nb ∩ (W ×ˢ univ) = (⋃ j, slab (g j) (τ j)) ∩ (W ×ˢ univ)
  R_face : ∀ j, ∀ q ∈ slab (g j) (τ j), q.1 ∈ W → R q = (q.1, g j q.1)
  R_base : ∀ q ∈ frontier Nb, (R q).1 ∈ W → q.1 ∈ W

def crossNb (a τ₀ : ℝ) : Set (ℂ × ℝ) :=
  ⋃ b, slab (crossSheet a b) (fun _ => τ₀)

def crossProj (a : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (q.1, if |q.2| ≤ |q.2 - a * q.1.re| then 0 else a * q.1.re)

theorem crossBlock_slabModel {a κ τ₀ : ℝ} (h : crossRule a κ τ₀) :
    IsSlabBlockModel (crossSheet a) (fun _ _ => τ₀) (crossFace κ)
      (crossNb a τ₀) (crossProj a) where
  finite := inferInstance
  W_open := isOpen_crossFace κ
  g_cont := continuous_crossSheet a
  tau_cont := fun _ => continuous_const
  rule := thicknessRule_of_crossRule h
  Nb_closed := isClosed_iUnion_of_finite fun b =>
    isClosed_slab (continuous_crossSheet a b) continuous_const
  Nb_face := rfl
  R_face := by
    obtain ⟨ha, -, hrule⟩ := h
    intro b q hq hW
    have hW' : κ < |q.1.re| := hW
    have hlt : 2 * τ₀ < a * |q.1.re| := lt_of_le_of_lt hrule (mul_lt_mul_of_pos_left hW' ha)
    have habs : |a * q.1.re| = a * |q.1.re| := by rw [abs_mul, abs_of_pos ha]
    have htri := abs_sub_abs_le_abs_sub (a * q.1.re) q.2
    rw [abs_sub_comm (a * q.1.re) q.2, habs] at htri
    have hq' : |q.2 - crossSheet a b q.1| ≤ τ₀ := hq
    cases b
    · rw [crossSheet_false, sub_zero] at hq'
      have hle : |q.2| ≤ |q.2 - a * q.1.re| := by linarith
      change (q.1, if |q.2| ≤ |q.2 - a * q.1.re| then 0 else a * q.1.re) = (q.1, 0)
      simp [hle]
    · rw [crossSheet_true] at hq'
      have hnle : ¬ |q.2| ≤ |q.2 - a * q.1.re| := by
        intro hle
        linarith
      change (q.1, if |q.2| ≤ |q.2 - a * q.1.re| then 0 else a * q.1.re) = (q.1, a * q.1.re)
      simp [hnle]
  R_base := fun _ _ hq => hq

def lensModel : Set (ℂ × ℝ) := {p | ‖p.1‖ + |p.2| ≤ 1}

theorem slab_flat :
    (⋃ _ : Fin 1, slab (fun _ => 0) (fun u => 1 - ‖u‖)) = lensModel := by
  rw [iUnion_const]
  ext p
  change |p.2 - 0| ≤ 1 - ‖p.1‖ ↔ ‖p.1‖ + |p.2| ≤ 1
  rw [sub_zero]
  constructor <;> intro hp <;> linarith

theorem flatLens_slabModel :
    IsSlabBlockModel (fun (_ : Fin 1) (_ : ℂ) => (0 : ℝ)) (fun _ u => 1 - ‖u‖)
      (Metric.ball (0 : ℂ) 1) lensModel (fun q => (q.1, 0)) where
  finite := inferInstance
  W_open := Metric.isOpen_ball
  g_cont := fun _ => continuous_const
  tau_cont := fun _ => continuous_const.sub continuous_norm
  rule := fun u hu => ⟨fun _ => by
      change 0 < 1 - ‖u‖
      rw [Metric.mem_ball, dist_zero_right] at hu
      linarith,
    fun j k hjk => absurd (Subsingleton.elim j k) hjk⟩
  Nb_closed := isClosed_le ((continuous_norm.comp continuous_fst).add
    (continuous_abs.comp continuous_snd)) continuous_const
  Nb_face := by rw [slab_flat]
  R_face := fun _ _ _ _ => rfl
  R_base := fun _ _ hq => hq

end Slab

inductive BlockKind where
  | facePrism
  | cross
  | vertex
  | traceCollar

structure SlabBlockData (M : Type u) [TopologicalSpace M] where
  kind : BlockKind
  carrier : Set M
  chart : OpenPartialHomeomorph M (ℂ × ℝ)
  nsh : ℕ
  g : Fin nsh → ℂ → ℝ
  τ : Fin nsh → ℂ → ℝ
  face : Set ℂ

section Blocked

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

structure IsBlockedThickening (f : C(closedDisk, M)) (F : ℂ → M)
    (T : _root_.Geometry.SimplicialComplex ℝ ℂ) (α : ℂ → ℂ) (N : ℕ)
    (A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
    (φ : ℂ → EuclideanSpace ℝ (Fin N)) (h : EuclideanSpace ℝ (Fin N) → M)
    {ι : Type*} (B : ι → SlabBlockData M) (τ : ℂ → ℝ) (R : M → M)
    (H : unitInterval × M → M) (side : Finset ℂ → Bool → Set M) : Prop where
  thick : IsThickeningOutput (E := E) f F T α N A φ h
  blocks_finite : Finite ι
  cover : h '' A.space = ⋃ i, (B i).carrier
  carrier_compact : ∀ i, IsCompact (B i).carrier
  interior_disjoint : Pairwise fun i j => Disjoint (interior (B i).carrier) (interior (B j).carrier)
  carrier_source : ∀ i, (B i).carrier ⊆ (B i).chart.source
  face_open : ∀ i, IsOpen (B i).face
  rule : ∀ i, thicknessRule (B i).g (B i).τ (B i).face
  face_slab : ∀ i, (B i).chart '' (B i).carrier ∩ ((B i).face ×ˢ univ) =
    (⋃ j, slab ((B i).g j) ((B i).τ j)) ∩ ((B i).face ×ˢ univ)
  face_R : ∀ i j, ∀ x ∈ (B i).carrier, (B i).chart x ∈ slab ((B i).g j) ((B i).τ j) →
    ((B i).chart x).1 ∈ (B i).face →
      (B i).chart (R x) = (((B i).chart x).1, (B i).g j ((B i).chart x).1)
  tau_cont : ContinuousOn τ (Metric.closedBall 0 1)
  tau_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < τ z
  tau_bdry : ∀ z : ℂ, ‖z‖ = 1 → τ z = 0
  tau_compat : ∀ i j, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, F z ∈ (B i).carrier →
    ((B i).chart (F z)).1 ∈ (B i).face → ((B i).chart (F z)).2 = (B i).g j ((B i).chart (F z)).1 →
      (B i).τ j ((B i).chart (F z)).1 = τ z
  R_cont : ContinuousOn R (h '' A.space)
  R_maps : MapsTo R (h '' A.space) (Set.range f)
  R_fix : ∀ x ∈ Set.range f, R x = x
  H_cont : ContinuousOn H (univ ×ˢ (h '' A.space))
  H_zero : ∀ x ∈ h '' A.space, H (0, x) = x
  H_one : ∀ x ∈ h '' A.space, H (1, x) = R x
  H_fix : ∀ t, ∀ x ∈ Set.range f, H (t, x) = x
  H_maps : ∀ t, MapsTo (fun x => H (t, x)) (h '' A.space) (h '' A.space)
  R_block : ∀ i, MapsTo R (B i).carrier (B i).carrier
  H_block : ∀ i t, MapsTo (fun x => H (t, x)) (B i).carrier (B i).carrier
  twoSided : ∀ σ ∈ T.faces, σ.card = 3 →
    IsTwoSidedFace (h '' A.space) R (openImageFace F α σ) (side σ)
  rotation : ∀ e ∈ T.faces, e.card = 2 → α '' openSimplex e ⊆ Metric.ball (0 : ℂ) 1 →
    HasRealizedRotationSystem (E := E) F T α (h '' A.space) R side e

variable {f : C(closedDisk, M)} {F : ℂ → M} {T : _root_.Geometry.SimplicialComplex ℝ ℂ}
  {α : ℂ → ℂ} {N : ℕ} {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
  {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M} {ι : Type*}
  {B : ι → SlabBlockData M} {τ : ℂ → ℝ} {R : M → M} {H : unitInterval × M → M}
  {side : Finset ℂ → Bool → Set M}

theorem IsBlockedThickening.localProduct
    (hB : IsBlockedThickening (E := E) f F T α N A φ h B τ R H side) :
    HasLocalProductCollapse (E := E) f F T α (h '' A.space) :=
  ⟨R, H, hB.R_cont, hB.R_maps, hB.R_fix, hB.H_cont, hB.H_zero, hB.H_one, hB.H_fix, hB.H_maps,
    side, hB.twoSided, hB.rotation⟩

theorem IsBlockedThickening.prepared
    (hB : IsBlockedThickening (E := E) f F T α N A φ h B τ R H side)
    (hext : SmoothDiskExtension (E := E) f F)
    (hrank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F z))
    (hcollar : ∃ μ : ℝ, μ < 1 ∧ ∀ z w : closedDisk, μ < ‖(z : ℂ)‖ → f z = f w → z = w)
    (hnodal : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, z ≠ w → F z = F w →
      IsCollisionNodal_FIX2 (E := E) F z w)
    (htri : IsAdaptedTriangulation T α (collisionSet F) (tangencySet (E := E) F)) :
    IsPreparedSheetComplex_FIX2 (E := E) f F T α N A φ h :=
  prepared_of_lane_outputs hext hrank hcollar hnodal htri hB.thick

end Blocked

def flatChartHomeo : Euclidean3 ≃ₜ ℂ × ℝ where
  toFun q := (proj12 q, pzCLM q)
  invFun p := flatCLM p.1 + p.2 • e3_R10
  left_inv q := decomp q
  right_inv p := by
    refine Prod.ext ?_ ?_
    · change proj12 (flatCLM p.1 + p.2 • e3_R10) = p.1
      rw [add_e3, flat]
    · change pzCLM (flatCLM p.1 + p.2 • e3_R10) = p.2
      rw [pz_add_e3, pz_flat, zero_add]
  continuous_toFun := continuous_proj12.prodMk pzCLM.continuous
  continuous_invFun :=
    (flatCLM.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)

def flatBlock : SlabBlockData Euclidean3 where
  kind := .facePrism
  carrier := realizationImage
  chart := flatChartHomeo.toOpenPartialHomeomorph
  nsh := 1
  g := fun _ _ => 0
  τ := fun _ u => 1 - ‖u‖
  face := Metric.ball 0 1

theorem flatBlock_chart (q : Euclidean3) :
    flatBlock.chart q = (proj12 q, pzCLM q) := rfl

theorem flatBlock_image :
    flatBlock.chart '' flatBlock.carrier = lensModel := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq
  · intro hp
    refine ⟨flatCLM p.1 + p.2 • e3_R10, ?_, ?_⟩
    · change ‖proj12 (flatCLM p.1 + p.2 • e3_R10)‖ +
        |pzCLM (flatCLM p.1 + p.2 • e3_R10)| ≤ 1
      rw [add_e3, flat, pz_add_e3, pz_flat, zero_add]
      exact hp
    · exact flatChartHomeo.right_inv p

theorem lensProj_mapsTo :
    MapsTo lensProj realizationImage realizationImage := by
  intro q hq
  have hq' : ‖proj12 q‖ + |pzCLM q| ≤ 1 := hq
  change ‖proj12 (flatCLM (proj12 q))‖ + |pzCLM (flatCLM (proj12 q))| ≤ 1
  rw [flat, pz_flat, abs_zero, add_zero]
  linarith [abs_nonneg (pzCLM q)]

theorem lensHom_mapsTo (t : unitInterval) :
    MapsTo (fun x => lensHom (t, x)) realizationImage realizationImage := by
  intro q hq
  have hq' : ‖proj12 q‖ + |pzCLM q| ≤ 1 := hq
  change ‖proj12 (lensHom (t, q))‖ + |pzCLM (lensHom (t, q))| ≤ 1
  rw [lensHom_proj12, lensHom_pz, abs_mul, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  have h1 : (1 - (t : ℝ)) * |pzCLM q| ≤ |pzCLM q| := by
    have := abs_nonneg (pzCLM q)
    nlinarith [t.2.1]
  change ‖proj12 q‖ + (1 - (t : ℝ)) * |pzCLM q| ≤ 1
  linarith

theorem flatDisk_blockedThickening :
    IsBlockedThickening (E := Euclidean3) flatDisk (⇑flatCLM) triComplex
      radialGrid 3 bipyramid (⇑flatAffine) bipyramidRealization
      (fun _ : Unit => flatBlock) (fun z => 1 - ‖z‖) lensProj lensHom
      (fun s b => lensSide (flatFace s) b) where
  thick := flatDisk_thickeningOutput
  blocks_finite := inferInstance
  cover := by
    rw [realization_image]
    exact (iUnion_const realizationImage).symm
  carrier_compact := fun _ => by
    change IsCompact realizationImage
    rw [← realization_image]
    exact (DifferentialGeometry.Topology.Engulfing.isCompact_space_of_finite_faces bipyramid
      flatDisk_thickeningOutput.A_finite).image_of_continuousOn
      flatDisk_thickeningOutput.h_cont
  interior_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
  carrier_source := fun _ => by
    change realizationImage ⊆ flatChartHomeo.toOpenPartialHomeomorph.source
    rw [Homeomorph.toOpenPartialHomeomorph_source]
    exact subset_univ _
  face_open := fun _ => Metric.isOpen_ball
  rule := fun _ => flatLens_slabModel.rule
  face_slab := fun _ => by
    rw [flatBlock_image, ← slab_flat]
    rfl
  face_R := by
    intro _ _ x _ _ _
    change (proj12 (flatCLM (proj12 x)), pzCLM (flatCLM (proj12 x))) =
      (proj12 x, 0)
    rw [flat, pz_flat]
  tau_cont := (continuous_const.sub continuous_norm).continuousOn
  tau_pos := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right] at hz
    linarith
  tau_bdry := fun z hz => by rw [hz, sub_self]
  tau_compat := by
    intro _ _ z _ _ _ _
    change 1 - ‖proj12 (flatCLM z)‖ = 1 - ‖z‖
    rw [flat]
  R_cont := continuous_lensProj.continuousOn
  R_maps := by
    rw [realization_image, range_flatDisk]
    intro q hq
    have hq' : ‖proj12 q‖ + |pzCLM q| ≤ 1 := hq
    refine ⟨proj12 q, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [abs_nonneg (pzCLM q)]
  R_fix := by
    rintro _ ⟨z, rfl⟩
    change flatCLM (proj12 (flatCLM z)) = flatCLM z
    rw [flat]
  H_cont := continuous_lensHom.continuousOn
  H_zero := fun x _ => by simp [lensHom]
  H_one := fun x _ => by
    have hx := decomp x
    change x + (-((1 : ℝ) * pzCLM x)) • e3_R10 = flatCLM (proj12 x)
    rw [one_mul, neg_smul, ← sub_eq_add_neg, sub_eq_iff_eq_add]
    exact hx.symm
  H_fix := by
    rintro t _ ⟨z, rfl⟩
    change flatCLM z + (-((t : ℝ) * pzCLM (flatCLM z))) • e3_R10 = flatCLM z
    rw [pz_flat, mul_zero, neg_zero, zero_smul, add_zero]
  H_maps := fun t => by
    rw [realization_image]
    exact lensHom_mapsTo t
  R_block := fun _ => lensProj_mapsTo
  H_block := fun _ t => lensHom_mapsTo t
  twoSided := fun σ hσ hc => by
    rw [realization_image]
    exact lens_isTwoSided (flatFace_preconnected σ) (flatFace_two_subset hσ hc)
  rotation := fun e he hc hball => by
    rw [realization_image]
    exact flat_rotation he hc hball

end DifferentialGeometry.Geometry
