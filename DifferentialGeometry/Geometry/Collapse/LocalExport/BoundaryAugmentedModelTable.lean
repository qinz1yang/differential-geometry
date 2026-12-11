module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockModel
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedOriginalMap

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Topology ContDiff

open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section CLM

variable {ι κ : Type*}

def augIntProjCLM :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => WithLp 2 (ℝ² × ℝ)).symm :
      (ι → WithLp 2 (ℝ² × ℝ)) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)).comp
    ((ContinuousLinearMap.pi fun i : ι =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ κ => WithLp 2 (ℝ² × ℝ))
          (Sum.inl i)).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ⊕ κ => WithLp 2 (ℝ² × ℝ) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] (ι ⊕ κ → WithLp 2 (ℝ² × ℝ))))

theorem augIntProjCLM_apply (x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) (i : ι) :
    augIntProjCLM x i = x (Sum.inl i) :=
  rfl

theorem augIntProjCLM_eq (x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) :
    augIntProjCLM x = augmentedInteriorProj x :=
  rfl

def augIntInclCLM :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ⊕ κ => WithLp 2 (ℝ² × ℝ)).symm :
      (ι ⊕ κ → WithLp 2 (ℝ² × ℝ)) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)).comp
    ((ContinuousLinearMap.pi (φ := fun _ : ι ⊕ κ => WithLp 2 (ℝ² × ℝ)) (Sum.elim
        (fun i : ι => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => WithLp 2 (ℝ² × ℝ)) i)
        (fun _ : κ => (0 : (ι → WithLp 2 (ℝ² × ℝ)) →L[ℝ] WithLp 2 (ℝ² × ℝ))))).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => WithLp 2 (ℝ² × ℝ) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] (ι → WithLp 2 (ℝ² × ℝ))))

theorem augIntInclCLM_apply_inl (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (i : ι) :
    (augIntInclCLM (κ := κ) y) (Sum.inl i) = y i :=
  rfl

theorem augIntInclCLM_apply_inr (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (b : κ) :
    (augIntInclCLM (κ := κ) y) (Sum.inr b) = 0 :=
  rfl

theorem augIntInclCLM_eq (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) :
    augIntInclCLM (κ := κ) y = augmentedInteriorIncl y :=
  PiLp.ext fun t => by rcases t with i | b <;> rfl

theorem augIntProj_incl (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) :
    augIntProjCLM (augIntInclCLM (κ := κ) y) = y :=
  rfl

theorem augIntInclCLM_injective :
    Function.Injective (augIntInclCLM (ι := ι) (κ := κ)) := fun y y' h => by
  have := congrArg augIntProjCLM h
  rwa [augIntProj_incl, augIntProj_incl] at this

variable [DecidableEq κ]

def augSlotCLM (b : κ) : ℝ × ℝ →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ⊕ κ => WithLp 2 (ℝ² × ℝ)).symm :
      (ι ⊕ κ → WithLp 2 (ℝ² × ℝ)) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)).comp
    (ContinuousLinearMap.pi (φ := fun _ : ι ⊕ κ => WithLp 2 (ℝ² × ℝ)) (Sum.elim
      (fun _ : ι => (0 : ℝ × ℝ →L[ℝ] WithLp 2 (ℝ² × ℝ)))
      (fun b' : κ => if b' = b then planeBlockEmbed else 0)))

theorem augSlotCLM_apply_inl (b : κ) (B : ℝ × ℝ) (i : ι) :
    augSlotCLM (ι := ι) b B (Sum.inl i) = 0 :=
  rfl

theorem augSlotCLM_apply_inr (b b' : κ) (B : ℝ × ℝ) :
    augSlotCLM (ι := ι) b B (Sum.inr b') =
      if b' = b then planeBlockEmbed B else 0 := by
  change (if b' = b then planeBlockEmbed else 0) B = _
  split_ifs <;> rfl

theorem augSlotCLM_apply_self (b : κ) (B : ℝ × ℝ) :
    augSlotCLM (ι := ι) b B (Sum.inr b) = planeBlockEmbed B := by
  rw [augSlotCLM_apply_inr, ite_eq_left rfl]

theorem augSlotCLM_apply_ne {b b' : κ} (h : b' ≠ b) (B : ℝ × ℝ) :
    augSlotCLM (ι := ι) b B (Sum.inr b') = 0 := by
  rw [augSlotCLM_apply_inr, ite_eq_right h]

theorem augIntProj_slot (b : κ) (B : ℝ × ℝ) :
    augIntProjCLM (augSlotCLM (ι := ι) b B) = 0 :=
  rfl

end CLM

section SumApply

variable {ι κ : Type*} {α : Type*}

end SumApply

section Norms

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem norm_planeBlockEmbed_le (B : ℝ × ℝ) : ‖planeBlockEmbed B‖ ≤ 2 * ‖B‖ := by
  have h1 : ‖planeBlockEmbed B‖ ^ 2 = |B.1| ^ 2 + |B.2| ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, planeBlockEmbed_fst, planeBlockEmbed_snd,
      norm_planeAxis, Real.norm_eq_abs]
  have h2 : |B.1| ≤ ‖B‖ := by
    have := norm_fst_le B
    rwa [Real.norm_eq_abs] at this
  have h3 : |B.2| ≤ ‖B‖ := by
    have := norm_snd_le B
    rwa [Real.norm_eq_abs] at this
  have h4 : ‖planeBlockEmbed B‖ ^ 2 ≤ (2 * ‖B‖) ^ 2 := by
    rw [h1]
    nlinarith [abs_nonneg B.1, abs_nonneg B.2, norm_nonneg B]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h4

theorem norm_augSlotCLM_apply_le (b : κ) (B : ℝ × ℝ) :
    ‖augSlotCLM (ι := ι) b B‖ ≤ 2 * ‖B‖ := by
  have hsingle : ∀ t, t ≠ Sum.inr b → augSlotCLM (ι := ι) b B t = 0 := by
    intro t ht
    rcases t with i | b'
    · rfl
    · exact augSlotCLM_apply_ne (fun hb => ht (by rw [hb])) B
  rw [PiLp.norm_eq_of_L2,
    Finset.sum_eq_single (Sum.inr b)
      (fun t _ ht => by rw [hsingle t ht, norm_zero]; ring)
      (fun h0 => absurd (Finset.mem_univ _) h0),
    augSlotCLM_apply_self, Real.sqrt_sq (norm_nonneg _)]
  exact norm_planeBlockEmbed_le B

omit [DecidableEq κ] in
theorem norm_sq_eq_proj_add_slots (x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) :
    ‖x‖ ^ 2 = ‖augIntProjCLM x‖ ^ 2 + ∑ b, ‖x (Sum.inr b)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  rfl

omit [DecidableEq κ] in
theorem norm_le_proj_add_slot (x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) (b₀ : κ)
    (h : ∀ b, b ≠ b₀ → x (Sum.inr b) = 0) :
    ‖x‖ ≤ ‖augIntProjCLM x‖ + ‖x (Sum.inr b₀)‖ := by
  have hs : ∑ b, ‖x (Sum.inr b)‖ ^ 2 = ‖x (Sum.inr b₀)‖ ^ 2 :=
    Finset.sum_eq_single b₀ (fun b _ hb => by rw [h b hb, norm_zero]; ring)
      (fun h0 => absurd (Finset.mem_univ b₀) h0)
  have hsq : ‖x‖ ^ 2 ≤ (‖augIntProjCLM x‖ + ‖x (Sum.inr b₀)‖) ^ 2 := by
    rw [norm_sq_eq_proj_add_slots, hs]
    nlinarith [norm_nonneg (augIntProjCLM x), norm_nonneg (x (Sum.inr b₀))]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

omit [DecidableEq κ] in
theorem norm_eq_proj_of_slots_zero (x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²))
    (h : ∀ b, x (Sum.inr b) = 0) : ‖x‖ = ‖augIntProjCLM x‖ := by
  have hsq : ‖x‖ ^ 2 = ‖augIntProjCLM x‖ ^ 2 := by
    rw [norm_sq_eq_proj_add_slots, Finset.sum_eq_zero fun b _ => by rw [h b, norm_zero]; ring,
      add_zero]
  rw [← Real.sqrt_sq (norm_nonneg x), hsq, Real.sqrt_sq (norm_nonneg _)]

omit [DecidableEq κ] in
theorem norm_augIntProj_le (x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) :
    ‖augIntProjCLM x‖ ≤ ‖x‖ := by
  have hsq : ‖augIntProjCLM x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_proj_add_slots]
    have : 0 ≤ ∑ b, ‖x (Sum.inr b)‖ ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

omit [DecidableEq κ] in
theorem norm_augIntIncl (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) :
    ‖augIntInclCLM (κ := κ) y‖ = ‖y‖ :=
  (norm_eq_proj_of_slots_zero _ fun b => augIntInclCLM_apply_inr y b).trans
    (by rw [augIntProj_incl])

end Norms

section Prune

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def augmentedPrune
    (Kint : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) :=
  augIntInclCLM.comp (Kint.comp augIntProjCLM) +
    (ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) -
      augIntInclCLM.comp augIntProjCLM)

variable (Kint : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))

theorem augmentedPrune_apply_inl (x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) (i : ι) :
    augmentedPrune Kint x (Sum.inl i) = Kint (augIntProjCLM x) i := by
  change Kint (augIntProjCLM x) i + (x (Sum.inl i) - x (Sum.inl i)) = _
  rw [sub_self, add_zero]

theorem augmentedPrune_apply_inr (x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) (b : κ) :
    augmentedPrune Kint x (Sum.inr b) = x (Sum.inr b) := by
  change (0 : WithLp 2 (ℝ² × ℝ)) + (x (Sum.inr b) - 0) = _
  rw [sub_zero, zero_add]

theorem augIntProj_augmentedPrune (x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) :
    augIntProjCLM (augmentedPrune Kint x) = Kint (augIntProjCLM x) :=
  PiLp.ext fun i => augmentedPrune_apply_inl Kint x i

theorem augmentedPrune_eq_self_of_proj_eq_zero {x : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)}
    (hx : augIntProjCLM x = 0) : augmentedPrune Kint x = x := by
  refine PiLp.ext fun t => ?_
  rcases t with i | b
  · rw [augmentedPrune_apply_inl, hx, map_zero]
    have := congrArg (fun y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) => y i) hx
    exact this.symm
  · exact augmentedPrune_apply_inr Kint x b

theorem augmentedPrune_incl (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) :
    augmentedPrune (κ := κ) Kint (augIntInclCLM y) =
      augIntInclCLM (Kint y) :=
  PiLp.ext fun t => by
    rcases t with i | b
    · rw [augmentedPrune_apply_inl, augIntProj_incl]
      rfl
    · rw [augmentedPrune_apply_inr]
      rfl

theorem augmentedPrune_slot [DecidableEq κ] (b : κ) (B : ℝ × ℝ) :
    augmentedPrune Kint (augSlotCLM (ι := ι) b B) = augSlotCLM b B :=
  augmentedPrune_eq_self_of_proj_eq_zero Kint (augIntProj_slot b B)

theorem augmentedPrune_boundaryAugmentedMap {M : Type*}
    (Fint : M → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (B : κ → M → ℝ × ℝ) (p : M) :
    augmentedPrune Kint (boundaryAugmentedMap Fint B p) =
      boundaryAugmentedMap (fun q => Kint (Fint q)) B p :=
  PiLp.ext fun t => by
    rcases t with i | b
    · rw [augmentedPrune_apply_inl]
      rfl
    · rw [augmentedPrune_apply_inr]
      rfl

end Prune

section Model

variable {ι κ E : Type*}

open Classical in
def augmentedBlocks (J : Set κ) (Φb : κ → E → ℝ × ℝ) (b : κ) (z : E) : ℝ × ℝ :=
  if b ∈ J then Φb b z else 0

theorem augmentedBlocks_of_mem {J : Set κ} (Φb : κ → E → ℝ × ℝ) {b : κ} (hb : b ∈ J) :
    augmentedBlocks J Φb b = Φb b :=
  funext fun _ => by rw [augmentedBlocks, ite_eq_left hb]

theorem augmentedBlocks_of_notMem {J : Set κ} (Φb : κ → E → ℝ × ℝ) {b : κ}
    (hb : b ∉ J) : augmentedBlocks J Φb b = 0 :=
  funext fun _ => by rw [augmentedBlocks, ite_eq_right hb]; rfl

def augmentedModel (Φint : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (J : Set κ)
    (Φb : κ → E → ℝ × ℝ) : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) :=
  boundaryAugmentedMap Φint (augmentedBlocks J Φb)

theorem augmentedModel_apply_inl (Φint : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (J : Set κ)
    (Φb : κ → E → ℝ × ℝ) (z : E) (i : ι) :
    augmentedModel Φint J Φb z (Sum.inl i) = Φint z i :=
  rfl

theorem augmentedModel_apply_inr (Φint : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (J : Set κ)
    (Φb : κ → E → ℝ × ℝ) (z : E) (b : κ) :
    augmentedModel Φint J Φb z (Sum.inr b) =
      planeBlockEmbed (augmentedBlocks J Φb b z) :=
  rfl

theorem augIntProj_augmentedModel (Φint : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (J : Set κ)
    (Φb : κ → E → ℝ × ℝ) (z : E) :
    augIntProjCLM (augmentedModel Φint J Φb z) = Φint z :=
  rfl

variable [Fintype ι] [Fintype κ]

theorem augmentedPrune_comp_model
    (Kint : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    (Φint : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (J : Set κ) (Φb : κ → E → ℝ × ℝ) :
    augmentedPrune Kint ∘ augmentedModel Φint J Φb =
      augmentedModel (Kint ∘ Φint) J Φb :=
  funext fun z => augmentedPrune_boundaryAugmentedMap Kint Φint _ z

variable [DecidableEq κ]

omit [Fintype ι] in
theorem augmentedModel_eq_sum (Φint : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (J : Set κ)
    (Φb : κ → E → ℝ × ℝ) (z : E) :
    augmentedModel Φint J Φb z = augIntInclCLM (Φint z) +
      ∑ b, augSlotCLM b (augmentedBlocks J Φb b z) := by
  let f : κ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) :=
    fun b => augSlotCLM b (augmentedBlocks J Φb b z)
  have hsum_inl (i : ι) : (∑ b, f b) (Sum.inl i) = 0 := by
    rw [show (∑ b, f b) (Sum.inl i) = ∑ b, f b (Sum.inl i) by simp [DifferentialGeometry.Geometry.Metric.BlockSpace]]
    exact Finset.sum_eq_zero fun b _ =>
      augSlotCLM_apply_inl b (augmentedBlocks J Φb b z) i
  have hsum_inr (b : κ) : (∑ b', f b') (Sum.inr b) =
      planeBlockEmbed (augmentedBlocks J Φb b z) := by
    have hs : (∑ b', f b' (Sum.inr b)) = f b (Sum.inr b) :=
      Finset.sum_eq_single b
        (fun b' _ hb' =>
          augSlotCLM_apply_ne (ι := ι) (Ne.symm hb')
            (augmentedBlocks J Φb b' z))
        (fun h0 => absurd (Finset.mem_univ b) h0)
    have hcoord : (∑ b', f b') (Sum.inr b) = ∑ b', f b' (Sum.inr b) := by
      simp [DifferentialGeometry.Geometry.Metric.BlockSpace]
    exact hcoord.trans (hs.trans (augSlotCLM_apply_self b (augmentedBlocks J Φb b z)))
  refine PiLp.ext fun t => ?_
  rcases t with i | b
  · change Φint z i = Φint z i + (∑ b, f b) (Sum.inl i)
    exact ((congrArg (fun v => Φint z i + v) (hsum_inl i)).trans (add_zero _)).symm
  · change planeBlockEmbed (augmentedBlocks J Φb b z) =
      (0 : WithLp 2 (ℝ² × ℝ)) + (∑ b', f b') (Sum.inr b)
    exact ((zero_add _).trans (hsum_inr b)).symm

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def bmBlocks (c : κ → ℝ) (R : ℝ) (A : κ → E →L[ℝ] ℝ) (z₀ : E) : κ → E → ℝ × ℝ :=
  fun b => boundaryModel (c b) R (A b) z₀

open Classical in
def augmentedBlockDeriv (J : Set κ) (Db : κ → E →L[ℝ] ℝ × ℝ) (b : κ) : E →L[ℝ] ℝ × ℝ :=
  if b ∈ J then Db b else 0

def augDeriv (Tint : E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (Tb : κ → E →L[ℝ] ℝ × ℝ) :
    E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²) :=
  augIntInclCLM (κ := κ).comp Tint + ∑ b, (augSlotCLM (ι := ι) b).comp (Tb b)

theorem augDeriv_apply_inl (Tint : E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (w : E) (i : ι) :
    augDeriv Tint Tb w (Sum.inl i) = Tint w i := by
  rw [augDeriv, add_apply, PiLp.add_apply, sum_apply]
  rw [show (∑ b, ((augSlotCLM (ι := ι) b).comp (Tb b)) w) (Sum.inl i) =
      ∑ b, (((augSlotCLM (ι := ι) b).comp (Tb b)) w) (Sum.inl i) from by
    simp [DifferentialGeometry.Geometry.Metric.BlockSpace]]
  rw [Finset.sum_eq_zero fun b _ => by
    rw [ContinuousLinearMap.comp_apply]; exact augSlotCLM_apply_inl b _ i, add_zero]
  rfl

theorem augDeriv_apply_inr (Tint : E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) (w : E) (b : κ) :
    augDeriv Tint Tb w (Sum.inr b) = planeBlockEmbed (Tb b w) := by
  rw [augDeriv, add_apply, PiLp.add_apply, sum_apply]
  rw [show (∑ b', ((augSlotCLM (ι := ι) b').comp (Tb b')) w) (Sum.inr b) =
      ∑ b', (((augSlotCLM (ι := ι) b').comp (Tb b')) w) (Sum.inr b) from by
    simp [DifferentialGeometry.Geometry.Metric.BlockSpace]]
  rw [Finset.sum_eq_single b (fun b' _ hb' => by
      rw [ContinuousLinearMap.comp_apply]; exact augSlotCLM_apply_ne (Ne.symm hb') _)
      (fun h0 => absurd (Finset.mem_univ b) h0)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [augSlotCLM_apply_self]
  change (0 : WithLp 2 (ℝ² × ℝ)) + _ = _
  rw [zero_add]

theorem augIntProj_comp_augDeriv (Tint : E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    (Tb : κ → E →L[ℝ] ℝ × ℝ) : augIntProjCLM.comp (augDeriv Tint Tb) = Tint :=
  ContinuousLinearMap.ext fun w => PiLp.ext fun i => augDeriv_apply_inl Tint Tb w i

theorem hasFDerivAt_augmentedModel {Φint : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)} {J : Set κ}
    {Φb : κ → E → ℝ × ℝ} {z : E} {Dint : E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)}
    (hint : HasFDerivAt Φint Dint z) {Db : κ → E →L[ℝ] ℝ × ℝ}
    (hb : ∀ b ∈ J, HasFDerivAt (Φb b) (Db b) z) :
    HasFDerivAt (augmentedModel Φint J Φb)
      (augDeriv Dint (augmentedBlockDeriv J Db)) z := by
  have hblock : ∀ b, HasFDerivAt (augmentedBlocks J Φb b)
      (augmentedBlockDeriv J Db b) z := by
    intro b
    by_cases hbJ : b ∈ J
    · rw [augmentedBlocks_of_mem Φb hbJ, augmentedBlockDeriv, ite_eq_left hbJ]
      exact hb b hbJ
    · rw [augmentedBlocks_of_notMem Φb hbJ, augmentedBlockDeriv, ite_eq_right hbJ]
      exact hasFDerivAt_const (0 : ℝ × ℝ) z
  have he : augmentedModel Φint J Φb = fun z => augIntInclCLM (Φint z) +
      ∑ b, augSlotCLM b (augmentedBlocks J Φb b z) :=
    funext (augmentedModel_eq_sum Φint J Φb)
  rw [he]
  exact (augIntInclCLM.hasFDerivAt.comp z hint).add
    (HasFDerivAt.fun_sum fun b _ => (augSlotCLM b).hasFDerivAt.comp z (hblock b))

theorem fderiv_augmented_pruned
    (Kint : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    {Φint : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)} {J : Set κ} {Φb : κ → E → ℝ × ℝ} {z : E}
    (hint : DifferentiableAt ℝ (Kint ∘ Φint) z) (hb : ∀ b ∈ J, DifferentiableAt ℝ (Φb b) z) :
    fderiv ℝ (augmentedPrune Kint ∘ augmentedModel Φint J Φb) z =
      augDeriv (fderiv ℝ (Kint ∘ Φint) z)
        (augmentedBlockDeriv J fun b => fderiv ℝ (Φb b) z) := by
  rw [augmentedPrune_comp_model]
  exact (hasFDerivAt_augmentedModel hint.hasFDerivAt
    fun b hbJ => (hb b hbJ).hasFDerivAt).fderiv

theorem norm_augDeriv_inr_le {P : ℝ} (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P)
    (Tint : E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) (J : Set κ) (c : κ → ℝ) {R : ℝ} (hR : R ≠ 0)
    {A : κ → E →L[ℝ] ℝ} (hA : ∀ b ∈ J, ‖A b‖ ≤ 1) (z₀ z w : E) (b : κ) :
    ‖augDeriv Tint (augmentedBlockDeriv J fun b =>
        fderiv ℝ (bmBlocks c R A z₀ b) z) w (Sum.inr b)‖ ≤ 2 * P * ‖w‖ := by
  rw [augDeriv_apply_inr]
  have hP0 := nonneg_of_boundaryBlock_bound hP
  by_cases hbJ : b ∈ J
  · rw [augmentedBlockDeriv, ite_eq_left hbJ]
    refine (norm_planeBlockEmbed_le _).trans ?_
    have h1 := (fderiv ℝ (bmBlocks c R A z₀ b) z).le_opNorm w
    have h2 : ‖fderiv ℝ (bmBlocks c R A z₀ b) z‖ ≤ P :=
      norm_fderiv_boundaryModel_le hP (c b) hR (hA b hbJ) z₀ z
    have h3 : ‖fderiv ℝ (bmBlocks c R A z₀ b) z‖ * ‖w‖ ≤ P * ‖w‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg w)
    linarith
  · rw [augmentedBlockDeriv, ite_eq_right hbJ, zero_apply, map_zero,
      norm_zero]
    positivity

omit [Fintype ι] [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem augmentedModel_empty (Φint : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    (Φb : κ → E → ℝ × ℝ) :
    augmentedModel Φint ∅ Φb = augIntInclCLM ∘ Φint :=
  funext fun z =>
    (boundaryAugmentedMap_eq_interior_of_block_eq_zero Φint (augmentedBlocks ∅ Φb)
      (fun b => congrFun (augmentedBlocks_of_notMem Φb (Set.notMem_empty b)) z)).trans
      (augIntInclCLM_eq (Φint z)).symm

theorem range_augDeriv_empty (Tint : E →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    (Db : κ → E →L[ℝ] ℝ × ℝ) :
    LinearMap.range (augDeriv Tint (augmentedBlockDeriv ∅ Db) :
        E →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) =
      (LinearMap.range (Tint : E →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))).map
        (augIntInclCLM (κ := κ)).toLinearMap := by
  have he : augDeriv Tint (augmentedBlockDeriv ∅ Db) =
      augIntInclCLM.comp Tint := by
    rw [augDeriv, Finset.sum_eq_zero fun b _ => by
      rw [augmentedBlockDeriv, ite_eq_right (Set.notMem_empty b)]
      exact ContinuousLinearMap.comp_zero _, add_zero]
  rw [he]
  exact LinearMap.range_comp (Tint : E →ₗ[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    (augIntInclCLM (κ := κ)).toLinearMap

omit [Fintype κ] [DecidableEq κ] in
theorem differentiableAt_bmBlocks (c : κ → ℝ) {R : ℝ} (hR : R ≠ 0) (A : κ → E →L[ℝ] ℝ)
    (z₀ z : E) (b : κ) : DifferentiableAt ℝ (bmBlocks c R A z₀ b) z :=
  (hasFDerivAt_boundaryModel (c b) hR (A b) z₀ z).differentiableAt

omit [DecidableEq κ] in
theorem bm_augmented_plane {P : ℝ} (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P)
    (Kint : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²))
    {Φint : E → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)} (J : Set κ) (c : κ → ℝ) {R : ℝ} (hR : 0 < R)
    {A : κ → E →L[ℝ] ℝ} (hA : ∀ b ∈ J, ‖A b‖ ≤ 1) (z₀ : E) {z : E}
    (hint : DifferentiableAt ℝ (Kint ∘ Φint) z) :
    augIntProjCLM.comp
        (fderiv ℝ (augmentedPrune Kint ∘ augmentedModel Φint J
          (bmBlocks c R A z₀)) z) = fderiv ℝ (Kint ∘ Φint) z ∧
      ∀ (b : κ) (w : E),
        ‖fderiv ℝ (augmentedPrune Kint ∘ augmentedModel Φint J
          (bmBlocks c R A z₀)) z w (Sum.inr b)‖ ≤ 2 * P * ‖w‖ ∧
        (b ∉ J → fderiv ℝ (augmentedPrune Kint ∘ augmentedModel Φint J
          (bmBlocks c R A z₀)) z w (Sum.inr b) = 0) := by
  classical
  rw [fderiv_augmented_pruned Kint hint fun b _ =>
    differentiableAt_bmBlocks c hR.ne' A z₀ z b]
  refine ⟨augIntProj_comp_augDeriv _ _, fun b w => ⟨norm_augDeriv_inr_le hP _ J c
    hR.ne' hA z₀ z w b, fun hb => ?_⟩⟩
  rw [augDeriv_apply_inr, augmentedBlockDeriv, ite_eq_right hb, zero_apply, map_zero]

end Model

end DifferentialGeometry.Geometry.Collapse
