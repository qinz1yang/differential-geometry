module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.BundleOverDisc
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.CircleFibration
public import DifferentialGeometry.Topology.Covering.CircleLift
public import DifferentialGeometry.Topology.UniformSpace.LebesgueNumber

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

section Cocycle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} (V : Fin n → TopologicalSpace.Opens M) (g : Fin n → Fin n → M → Circle)

private def CircleCocycleTrivialOn (S : Set M) : Prop :=
  ∃ h : Fin n → M → Circle, (∀ i, ContMDiffOn I (𝓡 1) ∞ (h i) (V i ∩ S)) ∧
    ∀ i j y, y ∈ V i → y ∈ V j → y ∈ S → g i j y = h i y * (h j y)⁻¹

variable {I V g}

private theorem CircleCocycleTrivialOn.mono {S T : Set M} (hS : CircleCocycleTrivialOn I V g S)
    (hTS : T ⊆ S) : CircleCocycleTrivialOn I V g T := by
  obtain ⟨h, hsm, hc⟩ := hS
  exact ⟨h, fun i => (hsm i).mono (inter_subset_inter_right _ hTS),
    fun i j y hi hj hy => hc i j y hi hj (hTS hy)⟩

private theorem circleCocycleTrivialOn_of_subset_empty {S : Set M} (hS : S ⊆ ∅) :
    CircleCocycleTrivialOn I V g S :=
  ⟨fun _ _ => 1, fun _ => contMDiffOn_const, fun _ _ _ _ _ hy => absurd (hS hy) (notMem_empty _)⟩

private theorem circleCocycleTrivialOn_of_subset
    (hcoc : ∀ i j k y, y ∈ V i → y ∈ V j → y ∈ V k → g i j y * g j k y = g i k y)
    (hsm : ∀ i j, ContMDiffOn I (𝓡 1) ∞ (g i j) (V i ∩ V j)) {S : Set M} (m : Fin n)
    (hS : S ⊆ V m) : CircleCocycleTrivialOn I V g S :=
  ⟨fun i => g i m, fun i => (hsm i m).mono (inter_subset_inter_right _ hS),
    fun i j y hi hj hy => by
      change g i j y = g i m y * (g j m y)⁻¹
      rw [← hcoc i j m y hi hj (hS hy), mul_inv_cancel_right]⟩

private theorem circle_div_comm {a b c d : Circle} (h : a * b⁻¹ = c * d⁻¹) :
    b * d⁻¹ = a * c⁻¹ := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul] at h ⊢
  rw [mul_comm b, ← h, mul_comm]

private theorem CircleCocycleTrivialOn.union (hcov : ∀ y, ∃ i, y ∈ V i) {S T : Set M} (hSo : IsOpen S)
    (hTo : IsOpen T) (hS : CircleCocycleTrivialOn I V g S) (hT : CircleCocycleTrivialOn I V g T)
    (hlift : ∀ φ : M → Circle, ContMDiffOn I (𝓡 1) ∞ φ (S ∩ T) →
      ∃ F : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F (S ∩ T) ∧ ∀ y ∈ S ∩ T, Circle.exp (F y) = φ y)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (hρS : ∀ y ∈ S, y ∉ T → ρ =ᶠ[𝓝 y] 0)
    (hρT : ∀ y ∈ T, y ∉ S → ρ =ᶠ[𝓝 y] 1) : CircleCocycleTrivialOn I V g (S ∪ T) := by
  classical
  obtain ⟨hs, hsm, hsc⟩ := hS
  obtain ⟨ht, htm, htc⟩ := hT
  let ι : M → Fin n := fun y => Classical.choose (hcov y)
  have hι : ∀ y, y ∈ V (ι y) := fun y => Classical.choose_spec (hcov y)
  let φ : M → Circle := fun y => hs (ι y) y * (ht (ι y) y)⁻¹
  have hφ : ∀ i y, y ∈ V i → y ∈ S → y ∈ T → φ y = hs i y * (ht i y)⁻¹ := by
    intro i y hi hyS hyT
    have h1 := hsc i (ι y) y hi (hι y) hyS
    rw [htc i (ι y) y hi (hι y) hyT] at h1
    exact circle_div_comm h1.symm
  have hsA : ∀ i y, y ∈ V i → y ∈ S → ContMDiffAt I (𝓡 1) ∞ (hs i) y := fun i y hi hy =>
    (hsm i y ⟨hi, hy⟩).contMDiffAt (((V i).isOpen.inter hSo).mem_nhds ⟨hi, hy⟩)
  have htA : ∀ i y, y ∈ V i → y ∈ T → ContMDiffAt I (𝓡 1) ∞ (ht i) y := fun i y hi hy =>
    (htm i y ⟨hi, hy⟩).contMDiffAt (((V i).isOpen.inter hTo).mem_nhds ⟨hi, hy⟩)
  have hφsm : ContMDiffOn I (𝓡 1) ∞ φ (S ∩ T) := by
    intro y hy
    have hU : (V (ι y) : Set M) ∩ S ∩ T ∈ 𝓝 y :=
      (((V (ι y)).isOpen.inter hSo).inter hTo).mem_nhds ⟨⟨hι y, hy.1⟩, hy.2⟩
    have h1 : ContMDiffAt I (𝓡 1) ∞ (fun y' => hs (ι y) y' * (ht (ι y) y')⁻¹) y :=
      (hsA _ y (hι y) hy.1).mul (htA _ y (hι y) hy.2).inv
    refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hU] with y' hy'
    exact hφ _ y' hy'.1.1 hy'.1.2 hy'.2
  obtain ⟨F, hFsm, hF⟩ := hlift φ hφsm
  let uS : M → Circle := fun y => Circle.exp (ρ y * F y)
  let uT : M → Circle := fun y => Circle.exp ((ρ y - 1) * F y)
  have hkey : ∀ i y, y ∈ V i → y ∈ S → y ∈ T →
      hs i y * (uS y)⁻¹ = ht i y * (uT y)⁻¹ := by
    intro i y hi hyS hyT
    have h1 : uS y = uT y * φ y := by
      change Circle.exp (ρ y * F y) = Circle.exp ((ρ y - 1) * F y) * φ y
      rw [← hF y ⟨hyS, hyT⟩, ← Circle.exp_add]
      exact congrArg Circle.exp (by ring)
    apply (circle_div_comm (a := hs i y) (b := ht i y) (c := uS y) (d := uT y) ?_).symm
    rw [h1, mul_comm (uT y), mul_inv_cancel_right, hφ i y hi hyS hyT]
  have hcancel (a b u : Circle) : (a * u⁻¹) * (b * u⁻¹)⁻¹ = a * b⁻¹ := by
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  refine ⟨fun i y => if y ∈ S then hs i y * (uS y)⁻¹ else ht i y * (uT y)⁻¹, fun i => ?_, ?_⟩
  · intro y hy
    obtain ⟨hi, hyST⟩ := hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hyS : y ∈ S
    · have huS : ContMDiffAt I (𝓡 1) ∞ uS y := by
        by_cases hyT : y ∈ T
        · have hFA : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ F y :=
            (hFsm y ⟨hyS, hyT⟩).contMDiffAt ((hSo.inter hTo).mem_nhds ⟨hyS, hyT⟩)
          exact contMDiff_circleExp.contMDiffAt.comp y ((hρ y).mul hFA)
        · refine (contMDiffAt_const (c := (1 : Circle))).congr_of_eventuallyEq ?_
          filter_upwards [hρS y hyS hyT] with y' hy'
          change Circle.exp (ρ y' * F y') = 1
          rw [hy', Pi.zero_apply, zero_mul, Circle.exp_zero]
      refine ((hsA i y hi hyS).mul huS.inv).congr_of_eventuallyEq ?_
      filter_upwards [hSo.mem_nhds hyS] with y' hy'
      exact ite_eq_left hy'
    · have hyT : y ∈ T := hyST.resolve_left hyS
      have huT : ContMDiffAt I (𝓡 1) ∞ uT y := by
        refine (contMDiffAt_const (c := (1 : Circle))).congr_of_eventuallyEq ?_
        filter_upwards [hρT y hyT hyS] with y' hy'
        change Circle.exp ((ρ y' - 1) * F y') = 1
        rw [hy', Pi.one_apply, sub_self, zero_mul, Circle.exp_zero]
      refine ((htA i y hi hyT).mul huT.inv).congr_of_eventuallyEq ?_
      filter_upwards [hTo.mem_nhds hyT, (V i).isOpen.mem_nhds hi] with y' hy' hi'
      by_cases hy'S : y' ∈ S
      · rw [ite_eq_left hy'S]
        exact hkey i y' hi' hy'S hy'
      · exact ite_eq_right hy'S
  · intro i j y hi hj hy
    by_cases hyS : y ∈ S
    · change g i j y = (if y ∈ S then _ else _) * (if y ∈ S then _ else _)⁻¹
      rw [ite_eq_left hyS, ite_eq_left hyS, hcancel]
      exact hsc i j y hi hj hyS
    · have hyT : y ∈ T := hy.resolve_left hyS
      change g i j y = (if y ∈ S then _ else _) * (if y ∈ S then _ else _)⁻¹
      rw [ite_eq_right hyS, ite_eq_right hyS, hcancel]
      exact htc i j y hi hj hyT

end Cocycle

section Sweep

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {V : Fin n → TopologicalSpace.Opens M} {g : Fin n → Fin n → M → Circle}

def discSweepSlab (ℓ : ℂ →L[ℝ] ℝ) (a b : ℝ) : Set ℂ := {z | a < ℓ z ∧ ℓ z < b}

theorem isOpen_discSweepSlab (ℓ : ℂ →L[ℝ] ℝ) (a b : ℝ) : IsOpen (discSweepSlab ℓ a b) :=
  (isOpen_lt continuous_const ℓ.continuous).inter (isOpen_lt ℓ.continuous continuous_const)

private theorem convex_discSweepSlab (ℓ : ℂ →L[ℝ] ℝ) (a b : ℝ) : Convex ℝ (discSweepSlab ℓ a b) :=
  (convex_halfSpace_gt ℓ.toLinearMap.isLinear a).inter
    (convex_halfSpace_lt ℓ.toLinearMap.isLinear b)

def discSweepCutoff (c s t : ℝ) : ℝ := Real.smoothTransition ((t - (c - 2 * s / 3)) * (3 / s))

theorem contDiff_discSweepCutoff (c s : ℝ) : ContDiff ℝ ∞ (discSweepCutoff c s) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_id.sub contDiff_const).mul contDiff_const)

theorem discSweepCutoff_eq_zero {c s t : ℝ} (hs : 0 < s) (ht : t ≤ c - 2 * s / 3) :
    discSweepCutoff c s t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem discSweepCutoff_eq_one {c s t : ℝ} (hs : 0 < s) (ht : c - s / 3 ≤ t) :
    discSweepCutoff c s t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h1 : s / 3 ≤ t - (c - 2 * s / 3) := by linarith
  calc (1 : ℝ) = s / 3 * (3 / s) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

variable [LocallyPathConnectedSpace M]

private theorem CircleCocycleTrivialOn.sweep_step (hcov : ∀ y, ∃ i, y ∈ V i) {ε : M → ℂ}
    (hε : _root_.Topology.IsEmbedding ε) (hεs : ContMDiff I 𝓘(ℝ, ℂ) ∞ ε)
    (hD : Convex ℝ (range ε)) (ℓ : ℂ →L[ℝ] ℝ) {Q : Set ℂ} (hQ : IsOpen Q) (hQc : Convex ℝ Q)
    {s : ℝ} (hs : 0 < s) (c : ℝ)
    (hS : CircleCocycleTrivialOn I V g (ε ⁻¹' (Q ∩ {z | ℓ z < c})))
    (hT : CircleCocycleTrivialOn I V g (ε ⁻¹' (Q ∩ discSweepSlab ℓ (c - s) (c + s)))) :
    CircleCocycleTrivialOn I V g (ε ⁻¹' (Q ∩ {z | ℓ z < c + s})) := by
  have hℓε : Continuous fun y => ℓ (ε y) := ℓ.continuous.comp hε.continuous
  have hSo : IsOpen (ε ⁻¹' (Q ∩ {z | ℓ z < c})) :=
    (hQ.inter (isOpen_lt ℓ.continuous continuous_const)).preimage hε.continuous
  have hTo : IsOpen (ε ⁻¹' (Q ∩ discSweepSlab ℓ (c - s) (c + s))) :=
    (hQ.inter (isOpen_discSweepSlab ℓ _ _)).preimage hε.continuous
  have hST : ε ⁻¹' (Q ∩ {z | ℓ z < c}) ∩ ε ⁻¹' (Q ∩ discSweepSlab ℓ (c - s) (c + s)) =
      ε ⁻¹' (Q ∩ discSweepSlab ℓ (c - s) c) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, discSweepSlab]
    constructor
    · rintro ⟨⟨hq, h1⟩, -, h2, -⟩
      exact ⟨hq, h2, h1⟩
    · rintro ⟨hq, h1, h2⟩
      exact ⟨⟨hq, h2⟩, hq, h1, by linarith⟩
  refine (hS.union hcov hSo hTo hT ?_ (fun y => discSweepCutoff c s (ℓ (ε y)))
    ((contDiff_discSweepCutoff c s).comp_contMDiff (ℓ.contDiff.comp_contMDiff hεs)) ?_ ?_).mono ?_
  · intro φ hφ
    rw [hST] at hφ ⊢
    exact exists_contMDiffOn_circleExp_lift_of_convex hε hD (hQ.inter (isOpen_discSweepSlab ℓ _ _))
      (hQc.inter (convex_discSweepSlab ℓ _ _)) hφ
  · intro y hyS hyT
    have hy : ℓ (ε y) ≤ c - s := by
      by_contra hlt
      exact hyT ⟨hyS.1, by linarith, by linarith [hyS.2.out]⟩
    filter_upwards [(isOpen_lt hℓε continuous_const).mem_nhds
      (show ℓ (ε y) < c - 2 * s / 3 by linarith)] with y' hy'
    exact discSweepCutoff_eq_zero hs (le_of_lt hy')
  · intro y hyT hyS
    have hy : c ≤ ℓ (ε y) := by
      by_contra hlt
      exact hyS ⟨hyT.1, not_le.mp hlt⟩
    filter_upwards [(isOpen_lt continuous_const hℓε).mem_nhds
      (show c - s / 3 < ℓ (ε y) by linarith)] with y' hy'
    exact discSweepCutoff_eq_one hs (le_of_lt hy')
  · intro y hy
    by_cases h : ℓ (ε y) < c
    · exact Or.inl ⟨hy.1, h⟩
    · exact Or.inr ⟨hy.1, by linarith [hs], hy.2.out⟩

private theorem CircleCocycleTrivialOn.sweep (hcov : ∀ y, ∃ i, y ∈ V i) {ε : M → ℂ}
    (hε : _root_.Topology.IsEmbedding ε) (hεs : ContMDiff I 𝓘(ℝ, ℂ) ∞ ε)
    (hD : Convex ℝ (range ε)) (ℓ : ℂ →L[ℝ] ℝ) {R : ℝ} (hR : ∀ y, |ℓ (ε y)| < R) {Q : Set ℂ}
    (hQ : IsOpen Q) (hQc : Convex ℝ Q) {s : ℝ} (hs : 0 < s)
    (hpiece : ∀ c, CircleCocycleTrivialOn I V g (ε ⁻¹' (Q ∩ discSweepSlab ℓ (c - s) (c + s)))) :
    CircleCocycleTrivialOn I V g (ε ⁻¹' Q) := by
  have hk : ∀ k : ℕ, CircleCocycleTrivialOn I V g (ε ⁻¹' (Q ∩ {z | ℓ z < -R + k * s})) := by
    intro k
    induction k with
    | zero =>
      refine circleCocycleTrivialOn_of_subset_empty fun y hy => ?_
      have h1 := hy.2.out
      have h2 := (abs_lt.mp (hR y)).1
      simp only [CharP.cast_eq_zero, zero_mul, add_zero] at h1
      linarith
    | succ k ih =>
      have h := ih.sweep_step hcov hε hεs hD ℓ hQ hQc hs _ (hpiece _)
      have hc : -R + (k : ℝ) * s + s = -R + ((k + 1 : ℕ) : ℝ) * s := by
        push_cast
        ring
      rwa [hc] at h
  obtain ⟨k, hk'⟩ := exists_nat_ge (2 * R / s)
  refine (hk k).mono fun y hy => ⟨hy, ?_⟩
  have h1 := (abs_lt.mp (hR y)).2
  have h2 : 2 * R ≤ k * s := (div_le_iff₀ hs).mp hk'
  change ℓ (ε y) < -R + k * s
  linarith

end Sweep

section Disc

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {V : Fin n → TopologicalSpace.Opens M} {g : Fin n → Fin n → M → Circle}

private theorem circleCocycleTrivialOn_of_diam_lt
    (hcoc : ∀ i j k y, y ∈ V i → y ∈ V j → y ∈ V k → g i j y * g j k y = g i k y)
    (hsm : ∀ i j, ContMDiffOn I (𝓡 1) ∞ (g i j) (V i ∩ V j)) {ε : M → ℂ} {δ : ℝ}
    (hδ : ∀ y, ∃ i, ε ⁻¹' Metric.ball (ε y) δ ⊆ V i) {A : Set ℂ}
    (hA : ∀ z ∈ A, ∀ w ∈ A, ‖z - w‖ < δ) : CircleCocycleTrivialOn I V g (ε ⁻¹' A) := by
  rcases (ε ⁻¹' A).eq_empty_or_nonempty with hK | ⟨y, hy⟩
  · exact circleCocycleTrivialOn_of_subset_empty hK.subset
  obtain ⟨i, hi⟩ := hδ y
  refine circleCocycleTrivialOn_of_subset hcoc hsm i fun y' hy' => hi ?_
  rw [mem_preimage, Metric.mem_ball, dist_eq_norm]
  exact hA _ hy' _ hy

private theorem circleCocycleTrivialOn_univ [CompactSpace M] [LocallyPathConnectedSpace M]
    (hcov : ∀ y, ∃ i, y ∈ V i)
    (hcoc : ∀ i j k y, y ∈ V i → y ∈ V j → y ∈ V k → g i j y * g j k y = g i k y)
    (hsm : ∀ i j, ContMDiffOn I (𝓡 1) ∞ (g i j) (V i ∩ V j)) {ε : M → ℂ}
    (hε : _root_.Topology.IsEmbedding ε) (hεs : ContMDiff I 𝓘(ℝ, ℂ) ∞ ε)
    (hD : Convex ℝ (range ε)) {R : ℝ} (hR : ∀ y, ‖ε y‖ < R) :
    CircleCocycleTrivialOn I V g univ := by
  obtain ⟨δ, hδ, hleb⟩ := exists_lebesgue_number_preimage_ball hε hcov
  have hs : 0 < δ / 4 := by positivity
  have hre : ∀ y, |Complex.reCLM (ε y)| < R := fun y =>
    lt_of_le_of_lt (Complex.abs_re_le_norm _) (hR y)
  have him : ∀ y, |Complex.imCLM (ε y)| < R := fun y =>
    lt_of_le_of_lt (Complex.abs_im_le_norm _) (hR y)
  have hrow : ∀ c, CircleCocycleTrivialOn I V g
      (ε ⁻¹' (univ ∩ discSweepSlab Complex.imCLM (c - δ / 4) (c + δ / 4))) := by
    intro c
    refine CircleCocycleTrivialOn.sweep hcov hε hεs hD Complex.reCLM hre
      (isOpen_univ.inter (isOpen_discSweepSlab _ _ _))
      (convex_univ.inter (convex_discSweepSlab _ _ _)) hs
      fun c' => circleCocycleTrivialOn_of_diam_lt hcoc hsm hleb ?_
    rintro z ⟨⟨-, hz1, hz2⟩, hz3, hz4⟩ w ⟨⟨-, hw1, hw2⟩, hw3, hw4⟩
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hz1 hz2 hz3 hz4 hw1 hw2 hw3 hw4
    calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
      _ < δ / 2 + δ / 2 := by
        rw [Complex.sub_re, Complex.sub_im]
        exact add_lt_add (abs_lt.mpr ⟨by linarith, by linarith⟩)
          (abs_lt.mpr ⟨by linarith, by linarith⟩)
      _ = δ := by ring
  have h := CircleCocycleTrivialOn.sweep hcov hε hεs hD Complex.imCLM him isOpen_univ convex_univ
    hs hrow
  rwa [preimage_univ] at h

end Disc

private theorem discCircleCocycleTrivial : DiscCircleCocycleTrivial.{u} := by
  intro B P ⟨e⟩ n V hcov g hsm hcoc
  have : LocallyPathConnectedSpace (Geometrization.GraphPresentation.SurfaceModel.Space B.kind) :=
    match B.kind with
    | .closed => inferInstanceAs (LocallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)))
    | .withBoundary => inferInstanceAs (LocallyPathConnectedSpace (EuclideanHalfSpace 2))
  have : LocallyPathConnectedSpace B.Carrier :=
    ChartedSpace.locallyPathConnectedSpace (Geometrization.GraphPresentation.SurfaceModel.Space B.kind) B.Carrier
  let ε : B.Carrier → ℂ := fun y => P.embedding (e y)
  have hε : _root_.Topology.IsEmbedding ε :=
    P.isSmoothEmbedding.isEmbedding.comp e.toHomeomorph.isEmbedding
  have hεs : ContMDiff (Geometrization.GraphPresentation.SurfaceModel.model B.kind) 𝓘(ℝ, ℂ) ∞ ε :=
    P.isSmoothEmbedding.contMDiff.comp e.contMDiff
  have hrange : range ε = Metric.closedBall 0 3 := by
    rw [← planarModel_one, ← P.range_embedding]
    exact e.surjective.range_comp P.embedding
  have hD : Convex ℝ (range ε) := hrange ▸ convex_closedBall 0 3
  have hR : ∀ y, ‖ε y‖ < 4 := fun y => by
    have h1 : ε y ∈ Metric.closedBall (0 : ℂ) 3 := hrange ▸ mem_range_self y
    rw [mem_closedBall_zero_iff] at h1
    linarith
  obtain ⟨h, hh, hc⟩ := circleCocycleTrivialOn_univ hcov hcoc hsm hε hεs hD hR
  exact ⟨h, fun i => by simpa only [inter_univ] using hh i,
    fun i j y hi hj => hc i j y hi hj trivial⟩

section DiscConsequences

variable {C : CompactCarrier.{u}} {U : TopologicalSpace.Opens C.Carrier}

theorem PrincipalAtlas.isGloballyTrivial_of_planarBase {F : Geometrization.GraphPresentation.CircleFibration C U}
    (PA : PrincipalAtlas F) (P : PlanarBase.{u} 1)
    (e : F.base.Carrier ≃ₘ⟮Geometrization.GraphPresentation.SurfaceModel.model F.base.kind,
      Geometrization.GraphPresentation.SurfaceModel.model P.surface.kind⟯ P.surface.Carrier) :
    Seifert.IsGloballyTrivial F :=
  PA.isGloballyTrivial discCircleCocycleTrivial P e

theorem circleBundlesOverDiscStandard_iff_nonempty_principalAtlas :
    CircleBundlesOverDiscStandard.{u} ↔
      ∀ (C : CompactCarrier.{u}) (U : TopologicalSpace.Opens C.Carrier)
        (F : Geometrization.GraphPresentation.CircleFibration C U) (P : PlanarBase.{u} 1),
        Nonempty (F.base.Carrier ≃ₘ⟮Geometrization.GraphPresentation.SurfaceModel.model F.base.kind,
          Geometrization.GraphPresentation.SurfaceModel.model P.surface.kind⟯ P.surface.Carrier) → Nonempty (PrincipalAtlas F) :=
  circleBundlesOverDiscStandard_iff_principalAtlas discCircleCocycleTrivial

end DiscConsequences

variable {C : CompactCarrier.{u}} {U : TopologicalSpace.Opens C.Carrier}

def totalAtlas (F : Geometrization.GraphPresentation.CircleFibration C U) {K : Set F.base.Carrier}
    (A : SmoothBoundaryAtlas (Geometrization.GraphPresentation.SurfaceModel.model F.base.kind) 2 K) :
    SmoothBoundaryAtlas C.model 3 (F.projection ⁻¹' K) where
  ambientChart x := Classical.choose (Geometrization.GraphPresentation.CircleFibration.exists_totalChart F A x)
  mem_source x := (Classical.choose_spec (Geometrization.GraphPresentation.CircleFibration.exists_totalChart F A x)).1
  mem_iff x := (Classical.choose_spec (Geometrization.GraphPresentation.CircleFibration.exists_totalChart F A x)).2

variable (F : Geometrization.GraphPresentation.CircleFibration C U) {K : Set F.base.Carrier}
  (A : SmoothBoundaryAtlas (Geometrization.GraphPresentation.SurfaceModel.model F.base.kind) 2 K) (hK : IsClosed K)

def restrictBase [ConnectedSpace K] : Geometrization.GraphPresentation.CompactSurface.{u} where
  kind := .withBoundary
  Carrier := K
  charts := A.toChartedSpace
  smooth := A.isManifold
  compact := isCompact_iff_compactSpace.mp hK.isCompact

def restrictTotal : CompactCarrier.{u} where
  kind := .withBoundary
  Carrier := F.projection ⁻¹' K
  charts := (Seifert.totalAtlas F A).toChartedSpace
  smooth := (Seifert.totalAtlas F A).isManifold
  compact := isCompact_iff_compactSpace.mp (Geometrization.GraphPresentation.CircleFibration.isCompact_preimage F hK)
  orientation := (Seifert.totalAtlas F A).orientation (C.orientation.restrictOpen U)

theorem contMDiff_restrictTotal_val :
    ContMDiff (Seifert.restrictTotal F A hK).model C.model ∞
      (fun z : (Seifert.restrictTotal F A hK).Carrier => z.val) :=
  (Seifert.totalAtlas F A).contMDiff_subtype_val

theorem contMDiff_restrictTotal_iff {E' H' X : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace X]
    [ChartedSpace H' X] (f : X → (Seifert.restrictTotal F A hK).Carrier) :
    ContMDiff J (Seifert.restrictTotal F A hK).model ∞ f ↔
      ContMDiff J C.model ∞ (fun x => (f x).val) :=
  (Seifert.totalAtlas F A).contMDiff_iff_subtype_val f

section Restrict

variable [ConnectedSpace K]

def restrictProjection :
    C(↥(⊤ : TopologicalSpace.Opens (Seifert.restrictTotal F A hK).Carrier),
      (Seifert.restrictBase F A hK).Carrier) :=
  ⟨fun z => ⟨F.projection z.val.val, z.val.2⟩,
    (F.projection.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
      _⟩

def restrictOpen (N : TopologicalSpace.Opens F.base.Carrier) :
    TopologicalSpace.Opens (Seifert.restrictBase F A hK).Carrier :=
  ⟨Subtype.val ⁻¹' (N : Set F.base.Carrier), N.isOpen.preimage continuous_subtype_val⟩

theorem contMDiff_restrictBase_val :
    ContMDiff (Geometrization.GraphPresentation.SurfaceModel.model (Seifert.restrictBase F A hK).kind)
      (Geometrization.GraphPresentation.SurfaceModel.model F.base.kind) ∞
      (fun z : (Seifert.restrictBase F A hK).Carrier => z.val) :=
  A.contMDiff_subtype_val

theorem contMDiff_restrictBase_iff {E' H' X : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace X]
    [ChartedSpace H' X] (f : X → (Seifert.restrictBase F A hK).Carrier) :
    ContMDiff J (Geometrization.GraphPresentation.SurfaceModel.model (Seifert.restrictBase F A hK).kind) ∞ f ↔
      ContMDiff J (Geometrization.GraphPresentation.SurfaceModel.model F.base.kind) ∞ (fun x => (f x).val) :=
  A.contMDiff_iff_subtype_val f

def restrictLocalChart (N : TopologicalSpace.Opens F.base.Carrier)
    (τ : TopologicalSpace.Opens.comap F.projection N ≃ₘ⟮C.model,
      (Geometrization.GraphPresentation.SurfaceModel.model F.base.kind).prod (𝓡 1)⟯ (N × Circle))
    (hτ : ∀ x, ((τ x).1 : F.base.Carrier) = F.projection x.val) :
    TopologicalSpace.Opens.comap (Seifert.restrictProjection F A hK)
        (Seifert.restrictOpen F A hK N) ≃ₘ⟮(Seifert.restrictTotal F A hK).model,
      (Geometrization.GraphPresentation.SurfaceModel.model (Seifert.restrictBase F A hK).kind).prod (𝓡 1)⟯
      (Seifert.restrictOpen F A hK N × Circle) where
  toFun z := (⟨⟨F.projection z.val.val.val, z.val.val.2⟩, z.2⟩, (τ ⟨z.val.val.val, z.2⟩).2)
  invFun q := ⟨⟨⟨(τ.symm (⟨q.1.val.val, q.1.2⟩, q.2)).val, by
      change F.projection _ ∈ K
      rw [← hτ, Diffeomorph.apply_symm_apply]
      exact q.1.val.2⟩, trivial⟩, by
    change F.projection _ ∈ N
    rw [← hτ, Diffeomorph.apply_symm_apply]
    exact q.1.2⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have h : ((⟨F.projection z.val.val.val, z.2⟩ : N), (τ ⟨z.val.val.val, z.2⟩).2) =
        τ ⟨z.val.val.val, z.2⟩ :=
      Prod.ext (Subtype.ext (hτ ⟨z.val.val.val, z.2⟩).symm) rfl
    change (τ.symm (_, _)).val = _
    rw [h, Diffeomorph.symm_apply_apply]
  right_inv q := by
    have h : (⟨(τ.symm (⟨q.1.val.val, q.1.2⟩, q.2)).val, by
        change F.projection _ ∈ N
        rw [← hτ, Diffeomorph.apply_symm_apply]
        exact q.1.2⟩ : TopologicalSpace.Opens.comap F.projection N) =
        τ.symm (⟨q.1.val.val, q.1.2⟩, q.2) := rfl
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
    · change F.projection (τ.symm _).val = _
      rw [← hτ, Diffeomorph.apply_symm_apply]
    · change (τ _).2 = q.2
      rw [h, Diffeomorph.apply_symm_apply]
  contMDiff_toFun := by
    have hval : ContMDiff (Seifert.restrictTotal F A hK).model C.model ∞
        (fun z : TopologicalSpace.Opens.comap (Seifert.restrictProjection F A hK)
          (Seifert.restrictOpen F A hK N) => z.val.val.val) :=
      (Seifert.contMDiff_restrictTotal_val F A hK).comp
        (contMDiff_subtype_val.comp contMDiff_subtype_val)
    refine ContMDiff.prodMk ?_ ?_
    · apply (ContMDiff.subtypeVal_comp_iff _ _).mp
      exact (Seifert.contMDiff_restrictBase_iff F A hK _).mpr (F.smooth.comp hval)
    · have hι : ContMDiff (Seifert.restrictTotal F A hK).model C.model ∞
          (fun z : TopologicalSpace.Opens.comap (Seifert.restrictProjection F A hK)
            (Seifert.restrictOpen F A hK N) =>
            (⟨z.val.val.val, z.2⟩ : TopologicalSpace.Opens.comap F.projection N)) :=
        (ContMDiff.subtypeVal_comp_iff _ _).mp hval
      exact contMDiff_snd.comp (τ.contMDiff.comp hι)
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    apply (Seifert.contMDiff_restrictTotal_iff F A hK _).mpr
    have h1 : ContMDiff ((Geometrization.GraphPresentation.SurfaceModel.model (Seifert.restrictBase F A hK).kind).prod
        (𝓡 1)) (Geometrization.GraphPresentation.SurfaceModel.model F.base.kind) ∞
        (fun q : Seifert.restrictOpen F A hK N × Circle => q.1.val.val) :=
      (Seifert.contMDiff_restrictBase_val F A hK).comp
        (contMDiff_subtype_val.comp contMDiff_fst)
    have h2 : ContMDiff ((Geometrization.GraphPresentation.SurfaceModel.model (Seifert.restrictBase F A hK).kind).prod
        (𝓡 1)) (Geometrization.GraphPresentation.SurfaceModel.model F.base.kind) ∞
        (fun q : Seifert.restrictOpen F A hK N × Circle =>
          (⟨q.1.val.val, q.1.2⟩ : N)) :=
      (ContMDiff.subtypeVal_comp_iff _ _).mp h1
    exact contMDiff_subtype_val.comp (τ.symm.contMDiff.comp (h2.prodMk contMDiff_snd))


def restrict : Geometrization.GraphPresentation.CircleFibration (Seifert.restrictTotal F A hK) ⊤ where
  base := Seifert.restrictBase F A hK
  projection := Seifert.restrictProjection F A hK
  surjective k := by
    obtain ⟨x, hx⟩ := F.surjective k.val
    have hxK : x ∈ F.projection ⁻¹' K := by
      change F.projection x ∈ K
      rw [hx]
      exact k.2
    exact ⟨⟨⟨x, hxK⟩, trivial⟩, Subtype.ext hx⟩
  smooth := (Seifert.contMDiff_restrictBase_iff F A hK _).mpr
    (F.smooth.comp ((Seifert.contMDiff_restrictTotal_val F A hK).comp
      contMDiff_subtype_val))
  neighborhood k := Seifert.restrictOpen F A hK (F.neighborhood k.val)
  mem_neighborhood k := F.mem_neighborhood k.val
  trivialization k := Seifert.restrictLocalChart F A hK (F.neighborhood k.val)
    (F.trivialization k.val) (F.projection_trivialization k.val)
  projection_trivialization _ _ := rfl



private def PrincipalAtlas.restrict (PA : PrincipalAtlas F) :
    PrincipalAtlas (Seifert.restrict F A hK) where
  count := PA.count
  domain i := Seifert.restrictOpen F A hK (PA.domain i)
  covers y := PA.covers y.val
  chart i := Seifert.restrictLocalChart F A hK (PA.domain i) (PA.chart i) (PA.chart_fst i)
  chart_fst _ _ := rfl
  transition i j y := PA.transition i j y.val
  chart_snd i j x hi hj := PA.chart_snd i j x.val.val hi hj



end Restrict

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
