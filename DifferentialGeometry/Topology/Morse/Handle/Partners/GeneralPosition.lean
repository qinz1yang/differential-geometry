import DifferentialGeometry.Topology.Morse.Cancellation.Setup.Isolate
import DifferentialGeometry.Topology.Morse.Handle.Partners.PartnerDefs
import DifferentialGeometry.Analysis.Calculus.SmoothApproximation.Relative
import DifferentialGeometry.Topology.Connected.ThinComplement
import DifferentialGeometry.Topology.GroupAction.PeriodicOpen
import DifferentialGeometry.Topology.MetricSpace.CompactCover
import DifferentialGeometry.Topology.Morse.Level.Retraction
import DifferentialGeometry.Topology.Morse.Level.EmbeddedSlices
import DifferentialGeometry.Topology.Morse.StableManifold.Capture
import DifferentialGeometry.Topology.Morse.StableManifold.Dimension

set_option autoImplicit false

open Set Filter Function

namespace DifferentialGeometry.Topology

open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart)

namespace IndexOnePartner

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

section Engines

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem exists_small_cells {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {F : E → X} (hF : Continuous F)
    (G : X → Set X) (hG : ∀ x, IsOpen (G x) ∧ x ∈ G x) {K W : Set E} (hK : IsCompact K)
    (hW : IsOpen W) (hKW : K ⊆ W) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (C N : Fin m → Set E) (x : Fin m → X), (∀ j, IsCompact (C j)) ∧
      (∀ j, IsOpen (N j)) ∧ (∀ j, C j ⊆ N j) ∧ (∀ j, IsCompact (closure (N j))) ∧
      (∀ j, closure (N j) ⊆ W) ∧ (∀ j, F '' closure (N j) ⊆ G (x j)) ∧
      (∀ j, ∀ z ∈ closure (N j), ∀ z' ∈ closure (N j), ‖z - z'‖ < δ) ∧
      (∀ j, x j ∈ F '' (K ∩ C j)) ∧ K ⊆ ⋃ j, interior (C j) :=
  IsCompact.exists_finite_cover_compact_closure_subset hK hF G hG hW hKW hδ

theorem exists_smooth_rel_euclid {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} (hg : Continuous g) {U : Set E} (hU : IsOpen U) (hgU : ContDiffOn ℝ ∞ g U)
    {P C N : Set E} (hP : IsClosed P) (hPU : P ⊆ U) (hC : IsCompact C) (hN : IsOpen N)
    (hCN : C ⊆ N) {η : ℝ} (hη : 0 < η) :
    ∃ g' : E → F, Continuous g' ∧
      (∃ W : Set E, IsOpen W ∧ C ⊆ W ∧ ContDiffOn ℝ ∞ g' (U ∪ W)) ∧
      (∀ z ∈ P, g' z = g z) ∧ (∀ z, z ∉ N → g' z = g z) ∧ ∀ z, ‖g' z - g z‖ < η :=
  DifferentialGeometry.Analysis.exists_contDiff_approx_eqOn_of_isClosed_of_isCompact hg hU hgU hP hPU hC hN hCN hη

theorem exists_openPartialHomeomorph_of_inverse {Ψ : (Fin n → ℝ) → M} {Φ : M → (Fin n → ℝ)}
    {S : Set (Fin n → ℝ)} {T : Set M} (hS : IsOpen S) (hT : IsOpen T) (hΨS : MapsTo Ψ S T)
    (hΦT : MapsTo Φ T S) (hΦΨ : ∀ y ∈ S, Φ (Ψ y) = y) (hΨΦ : ∀ x ∈ T, Ψ (Φ x) = x)
    (hΨ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ Ψ S) (hΦ : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ Φ T) :
    ∃ e : OpenPartialHomeomorph (Fin n → ℝ) M, e.source = S ∧ e.target = T ∧
      (∀ y ∈ S, e y = Ψ y) ∧ (∀ x ∈ T, e.symm x = Φ x) ∧
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ e e.source ∧
      ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ e.symm e.target := by
  let e : OpenPartialHomeomorph (Fin n → ℝ) M :=
    { toFun := Ψ
      invFun := Φ
      source := S
      target := T
      map_source' := hΨS
      map_target' := hΦT
      left_inv' := hΦΨ
      right_inv' := hΨΦ
      open_source := hS
      open_target := hT
      continuousOn_toFun := hΨ.continuousOn
      continuousOn_invFun := hΦ.continuousOn }
  have _hman : IsManifold I ∞ M := inferInstance
  have _hT2 : T2Space M := inferInstance
  have _hbd : I.Boundaryless := inferInstance
  exact ⟨e, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, hΨ, hΦ⟩

theorem exists_shrinkAll_factor (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (D : GradientLikeStrip I f a b crit) {ρ : ℝ} (hρ : 0 < ρ)
    (hle : ∀ p hp, ρ ≤ (D.chart p hp).r₀) :
    ∃ E : GradientLikeStrip I f a b crit,
      (∀ p hp, (E.chart p hp).χ = (D.chart p hp).χ ∧ (E.chart p hp).k = (D.chart p hp).k ∧
        (E.chart p hp).R = (D.chart p hp).R ∧ (E.chart p hp).R' = (D.chart p hp).R') ∧
      (∀ p hp, (E.chart p hp).r₀ = ρ / 2) ∧ (∀ p hp, E.rm p hp = D.rm p hp) ∧
      (∀ x, (∀ p hp, x ∉ (D.chart p hp).χ '' {y | morseNorm n y ≤ (D.chart p hp).r₀ / 2}) →
        E.V x = D.V x) ∧
      ∃ φ : M → ℝ, Continuous φ ∧ (∃ m M₀, 0 < m ∧ ∀ x, m ≤ φ x ∧ φ x ≤ M₀) ∧
        ∀ x, E.V x = φ x • D.V x := by
  classical
  have _hB : I.Boundaryless := inferInstance
  obtain ⟨E, hE1, hE2, hE3, hE4⟩ := GradientLikeStrip.exists_shrinkAll hf D hρ hle
  have hρ2 : (0 : ℝ) < ρ / 2 := by positivity
  set g : ∀ p ∈ crit, (Fin n → ℝ) → ℝ := fun p hp y =>
    ModelField.theta (ρ / 2) y / ModelField.theta (D.chart p hp).r₀ y - 1 with hg
  have hg_smooth : ∀ p hp, ContDiff ℝ ∞ (g p hp) := fun p hp =>
    ((ModelField.contDiff_theta hρ2).div (ModelField.contDiff_theta (D.chart p hp).hr₀)
      (fun y => (ModelField.theta_pos (D.chart p hp).hr₀ y).ne')).sub contDiff_const
  have hg_zero : ∀ p hp y, ¬ morseNorm n y ≤ (D.chart p hp).r₀ / 2 → g p hp y = 0 := by
    intro p hp y hy
    replace hy := not_le.1 hy
    have h1 := hle p hp
    have h2 := (D.chart p hp).hr₀
    simp only [hg]
    rw [ModelField.theta_eq hρ2 (by linarith), ModelField.theta_eq (D.chart p hp).hr₀ hy.le]
    have h3 : 0 < morseNorm n y := by linarith
    have h4 : (morseNorm n y ^ 2)⁻¹ ≠ 0 := by positivity
    rw [div_self h4, sub_self]
  have hKb : ∀ p hp, {y : Fin n → ℝ | morseNorm n y ≤ (D.chart p hp).r₀ / 2} ⊆
      Metric.ball 0 (D.chart p hp).R' := fun p hp y hy =>
    mem_ball_of_morseNorm_lt (lt_of_le_of_lt hy (by
      linarith [D.r₀_lt_rm p hp, D.rm_lt_R' p hp, (D.chart p hp).hr₀]))
  set φ : M → ℝ := fun x => ∏ p ∈ crit.attach, (1 + (D.chart p.1 p.2).pushFun (g p.1 p.2) x)
    with hφ
  have hφc : Continuous φ := continuous_finsetProd _ fun p _ =>
    continuous_const.add ((D.chart p.1 p.2).contMDiff_pushFun (hg_smooth _ _)
      (isCompact_morseNorm_le _) (hKb _ _) (fun y hy => hg_zero _ _ y hy)).continuous
  have hfac_pos : ∀ p hp x, 0 < 1 + (D.chart p hp).pushFun (g p hp) x := by
    intro p hp x
    by_cases hx : x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [MorseNormalChart.pushFun_apply_chart _ hy]
      simp only [hg, add_sub_cancel]
      exact div_pos (ModelField.theta_pos hρ2 y) (ModelField.theta_pos (D.chart p hp).hr₀ y)
    · rw [MorseNormalChart.pushFun_apply_of_notMem _ hx]
      norm_num
  have hφpos : ∀ x, 0 < φ x := fun x => Finset.prod_pos fun p _ => hfac_pos p.1 p.2 x
  have hφone : ∀ x, (∀ p hp, x ∉ (D.chart p hp).χ '' {y | morseNorm n y ≤ (D.chart p hp).r₀ / 2}) →
      φ x = 1 := by
    intro x h
    refine Finset.prod_eq_one fun p _ => ?_
    rw [MorseNormalChart.pushFun_eq_zero_of_notMem_image (fun y hy => hg_zero _ _ y hy) (h p.1 p.2),
      add_zero]
  have hφhalf : ∀ p hp y, morseNorm n y ≤ (D.chart p hp).r₀ / 2 →
      φ ((D.chart p hp).χ y) = 1 + g p hp y := by
    intro p hp y hy
    have hyb := hKb p hp hy
    simp only [hφ]
    rw [Finset.prod_eq_single (⟨p, hp⟩ : {x // x ∈ crit})]
    · exact congrArg _ (MorseNormalChart.pushFun_apply_chart _ hyb)
    · intro q _ hqp
      have hne : p ≠ q.1 := fun h => hqp (Subtype.ext h.symm)
      rw [MorseNormalChart.pushFun_apply_of_notMem _
        (Set.disjoint_left.1 (D.disjoint p hp q.1 q.2 hne) (mem_image_of_mem _ hyb)), add_zero]
    · intro h
      exact absurd (Finset.mem_attach _ _) h
  refine ⟨E, hE1, hE2, hE3, hE4, φ, hφc, ?_, ?_⟩
  · set K : Set M := ⋃ p : {x // x ∈ crit},
      (D.chart p.1 p.2).χ '' {y | morseNorm n y ≤ (D.chart p.1 p.2).r₀ / 2} with hKdef
    have hK : IsCompact K := isCompact_iUnion fun p => D.isCompact_halfBall p.1 p.2
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφc.continuousOn
    obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn
      (hφc.inv₀ fun x => (hφpos x).ne').continuousOn
    refine ⟨(max C' 1)⁻¹, max C 1, by positivity, fun x => ?_⟩
    by_cases hx : x ∈ K
    · have h1 := hC x hx
      have h2 := hC' x hx
      rw [Real.norm_eq_abs] at h1 h2
      have h3 : (φ x)⁻¹ ≤ max C' 1 := (le_abs_self _).trans (h2.trans (le_max_left _ _))
      refine ⟨?_, (le_abs_self _).trans (h1.trans (le_max_left _ _))⟩
      exact inv_le_of_inv_le₀ (hφpos x) h3
    · have hx' : ∀ p hp, x ∉ (D.chart p hp).χ '' {y | morseNorm n y ≤ (D.chart p hp).r₀ / 2} :=
        fun p hp hxp => hx (mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩)
      rw [hφone x hx']
      exact ⟨inv_le_one_of_one_le₀ (le_max_right _ _), le_max_right _ _⟩
  · intro x
    by_cases h : ∀ p hp, x ∉ (D.chart p hp).χ '' {y | morseNorm n y ≤ (D.chart p hp).r₀ / 2}
    · rw [hφone x h, one_smul]
      exact hE4 x h
    · simp only [not_forall, not_not] at h
      obtain ⟨p, hp, y, hy, rfl⟩ := h
      rw [hφhalf p hp y hy]
      have hy' : morseNorm n y ≤ (D.chart p hp).r₀ / 2 := hy
      have hymr : morseNorm n y < D.rm p hp := by
        linarith [D.r₀_lt_rm p hp, (D.chart p hp).hr₀]
      set d := D.chart p hp with hd
      have hyb : y ∈ Metric.ball (0 : Fin n → ℝ) d.R' := hKb p hp hy
      have hxb : d.χ y ∈ d.χ '' Metric.ball 0 d.R' := mem_image_of_mem _ hyb
      have hinv : ∀ v : TangentSpace I (d.χ y),
          mfderiv 𝓘(ℝ, Fin n → ℝ) I d.χ (d.χ.symm (d.χ y))
            (mfderiv I 𝓘(ℝ, Fin n → ℝ) d.χ.symm (d.χ y) v) = v := by
        intro v
        have hcomp := mfderiv_comp (I' := 𝓘(ℝ, Fin n → ℝ)) (d.χ y)
          (d.mdifferentiableAt_chart (d.symm_mem_ball hxb)) (d.mdifferentiableAt_symm hxb)
        have hev : (d.χ ∘ d.χ.symm) =ᶠ[𝓝 (d.χ y)] id :=
          eventuallyEq_of_mem (d.isOpen_image_ball.mem_nhds hxb) fun x hx => d.symm_image_eq hx
        have h1 := hev.mfderiv_eq (I := I) (I' := I)
        rw [mfderiv_id] at h1
        exact DFunLike.congr_fun (hcomp.symm.trans h1) v
      have hDm := D.model p hp y hymr
      have hEm := E.model p hp y (by rw [hE3 p hp]; exact hymr)
      rw [(hE1 p hp).1, (hE1 p hp).2.1, hE2 p hp] at hEm
      have key : ModelField.modelField d.k (ρ / 2) y =
          (1 + g p hp y) • ModelField.modelField d.k d.r₀ y := by
        rw [ModelField.modelField, ModelField.modelField, smul_smul]
        congr 1
        have := ModelField.theta_pos d.hr₀ y
        simp only [hg]
        rw [add_sub_cancel]
        exact (div_mul_cancel₀ _ this.ne').symm
      refine (hinv _).symm.trans (Eq.trans ?_ (hinv _))
      congr 1
      rw [map_smul, hEm, hDm]
      exact key

theorem exists_shrink_free (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {Kdn Kup : Set M} (hKdn : IsCompact Kdn) (hKup : IsCompact Kup) {Tdn Tup : ℝ}
    (hTdn : 0 ≤ Tdn) (hTup : 0 ≤ Tup)
    (hdn : ∀ x ∈ Kdn, a ≤ f x - Tdn ∧ f x ≤ b ∧ ∃ t, 0 ≤ t ∧ f (D.flow t x) < f x - Tdn)
    (hup : ∀ x ∈ Kup, a ≤ f x ∧ f x + Tup ≤ b ∧ ∃ t, t ≤ 0 ∧ f x + Tup < f (D.flow t x))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D' : GradientLikeStrip I f a b crit,
      (∀ p hp, (D'.chart p hp).χ = (D.chart p hp).χ ∧ (D'.chart p hp).k = (D.chart p hp).k ∧
        (D'.chart p hp).R = (D.chart p hp).R ∧ (D'.chart p hp).R' = (D.chart p hp).R' ∧
        (D'.chart p hp).r₀ ≤ (D.chart p hp).r₀ ∧ (D'.chart p hp).r₀ ≤ ρ) ∧
      (∀ p hp, D'.rm p hp = D.rm p hp) ∧
      (∀ x, (∀ p hp, x ∉ D.closedSmallBall p hp) → D'.V x = D.V x) ∧
      (∃ φ : M → ℝ, Continuous φ ∧ (∃ m M₀, 0 < m ∧ ∀ x, m ≤ φ x ∧ φ x ≤ M₀) ∧
        ∀ x, D'.V x = φ x • D.V x) ∧
      (∀ x ∈ Kdn, descendsFreely D' Tdn x) ∧ ∀ x ∈ Kup, ascendsFreely D' Tup x := by
  classical
  have hfc : Continuous f := hf.continuous
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Kdn ⊆ {x | f (D.flow N x) < f x - Tdn} := by
    refine hKdn.elim_directed_cover (fun N : ℕ => {x | f (D.flow N x) < f x - Tdn})
      (fun N => ?_) ?_ ?_
    · exact isOpen_lt (hfc.comp (D.continuous_flow _)) (hfc.sub continuous_const)
    · intro x hx
      obtain ⟨-, -, t, -, ht⟩ := hdn x hx
      obtain ⟨N, hN⟩ := exists_nat_ge t
      exact mem_iUnion.2 ⟨N, show f (D.flow N x) < f x - Tdn from
        lt_of_le_of_lt (GradientLikeStrip.f_flow_antitone (D := D) hf x hN) ht⟩
    · refine Monotone.directed_le fun N N' hNN' x hx => ?_
      exact show f (D.flow N' x) < f x - Tdn from lt_of_le_of_lt
        (GradientLikeStrip.f_flow_antitone (D := D) hf x (Nat.cast_le.2 hNN')) hx
  obtain ⟨N', hN'⟩ : ∃ N : ℕ, Kup ⊆ {x | f x + Tup < f (D.flow (-(N : ℝ)) x)} := by
    refine hKup.elim_directed_cover (fun N : ℕ => {x | f x + Tup < f (D.flow (-(N : ℝ)) x)})
      (fun N => ?_) ?_ ?_
    · exact isOpen_lt (hfc.add continuous_const) (hfc.comp (D.continuous_flow _))
    · intro x hx
      obtain ⟨-, -, t, -, ht⟩ := hup x hx
      obtain ⟨N, hN⟩ := exists_nat_ge (-t)
      exact mem_iUnion.2 ⟨N, show f x + Tup < f (D.flow (-(N : ℝ)) x) from
        lt_of_lt_of_le ht (GradientLikeStrip.f_flow_antitone (D := D) hf x (by linarith))⟩
    · refine Monotone.directed_le fun N N' hNN' x hx => ?_
      have hc : ((N : ℕ) : ℝ) ≤ N' := Nat.cast_le.2 hNN'
      exact show f x + Tup < f (D.flow (-(N' : ℝ)) x) from lt_of_lt_of_le hx
        (GradientLikeStrip.f_flow_antitone (D := D) hf x (by linarith))
  set S : Set M := (fun q : ℝ × M => D.flow q.1 q.2) ''
    (Icc (0 : ℝ) N ×ˢ Kdn ∪ Icc (-(N' : ℝ)) 0 ×ˢ Kup) with hSdef
  have hS : IsCompact S :=
    ((isCompact_Icc.prod hKdn).union (isCompact_Icc.prod hKup)).image D.continuous_flow_joint
  have hScrit : ∀ p ∈ crit, p ∉ S := by
    rintro p hp ⟨⟨s, x⟩, hq, hfl⟩
    simp only at hfl
    have hxp : p = x := by
      have := D.flow_neg_flow x s
      rwa [hfl, D.flow_crit hp] at this
    subst hxp
    rcases hq with ⟨-, hx⟩ | ⟨-, hx⟩
    · have := hN hx
      simp only [mem_ofPred_eq, D.flow_crit hp] at this
      linarith
    · have := hN' hx
      simp only [mem_ofPred_eq, D.flow_crit hp] at this
      linarith
  have hloc : ∀ p (hp : p ∈ crit), ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ ρ ∧ δ ≤ (D.chart p hp).r₀ ∧
      ∀ y, morseNorm n y ≤ δ / 2 → (D.chart p hp).χ y ∉ S := by
    intro p hp
    have hR : 0 < (D.chart p hp).R := by linarith [(D.chart p hp).hr₀R, (D.chart p hp).hr₀]
    have h0src : (0 : Fin n → ℝ) ∈ (D.chart p hp).χ.source :=
      (D.chart p hp).hsrc 0 (by rw [morseNorm_zero]; exact hR.le)
    have hmem : (D.chart p hp).χ ⁻¹' Sᶜ ∈ 𝓝 (0 : Fin n → ℝ) := by
      refine ((D.chart p hp).χ.continuousAt h0src).preimage_mem_nhds
        (hS.isClosed.isOpen_compl.mem_nhds ?_)
      rw [(D.chart p hp).hχ0]
      exact hScrit p hp
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
    have hpos : 0 < min ε (min ρ (D.chart p hp).r₀) :=
      lt_min hε (lt_min hρ (D.chart p hp).hr₀)
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hpos) fun δ hδ => ⟨?_, ?_, ?_⟩
    · exact hδ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact hδ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    · intro y hy
      have hδε : δ < ε := hδ.2.trans_le (min_le_left _ _)
      have hy' : morseNorm n y < ε := by linarith [hδ.1]
      exact hball (mem_ball_of_morseNorm_lt hy')
  have hall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ crit, ∀ hp : p ∈ crit, δ ≤ ρ ∧
      δ ≤ (D.chart p hp).r₀ ∧ ∀ y, morseNorm n y ≤ δ / 2 → (D.chart p hp).χ y ∉ S :=
    (Filter.eventually_all_finset crit).2 fun p hp => (hloc p hp).mono fun δ hδ _ => hδ
  obtain ⟨ρ', hρ'all, hρ'pos⟩ := (hall.and self_mem_nhdsWithin).exists
  have hρ'0 : (0 : ℝ) < ρ' := hρ'pos
  obtain ⟨E, hEch, hEr₀, hErm, hEV, φ, hφc, ⟨m, M₀, hm, hφb⟩, hEφ⟩ :=
    exists_shrinkAll_factor hf D hρ'0 fun p hp => (hρ'all p hp hp).2.1
  have hnotS : ∀ z ∈ S, ∀ p (hp : p ∈ crit), z ∉ E.closedSmallBall p hp := by
    intro z hz p hp hmem
    obtain ⟨y, hy, hyeq⟩ := hmem
    have hy' : morseNorm n y ≤ ρ' / 2 := by rw [← hEr₀ p hp]; exact hy
    rw [(hEch p hp).1] at hyeq
    exact (hρ'all p hp hp).2.2 y hy' (hyeq ▸ hz)
  refine ⟨E, fun p hp => ⟨(hEch p hp).1, (hEch p hp).2.1, (hEch p hp).2.2.1,
    (hEch p hp).2.2.2, ?_, ?_⟩, hErm, ?_, ⟨φ, hφc, ⟨m, M₀, hm, hφb⟩, hEφ⟩, ?_, ?_⟩
  · rw [hEr₀ p hp]; linarith [(hρ'all p hp hp).2.1]
  · rw [hEr₀ p hp]; linarith [(hρ'all p hp hp).1]
  · intro x hx
    refine hEV x fun p hp hmem => hx p hp ?_
    obtain ⟨y, hy, rfl⟩ := hmem
    exact ⟨y, le_trans (show morseNorm n y ≤ (D.chart p hp).r₀ / 2 from hy)
      (by linarith [(D.chart p hp).hr₀]), rfl⟩
  · intro x hx s hs p hp
    obtain ⟨σ, hσmono, hσ0, -, hσ⟩ := GradientLikeStrip.exists_reparam D E hφc hm hφb hEφ x
    have h0 : 0 ≤ σ s := hσ0 ▸ hσmono.monotone hs.1
    have hle : σ s ≤ N := by
      by_contra hlt
      rw [not_le] at hlt
      have h1 := GradientLikeStrip.f_flow_antitone (D := D) hf x hlt.le
      have h2 := GradientLikeStrip.sub_le_f_flow (D := E) hf x hs.1
      have h3 : f (D.flow N x) < f x - Tdn := hN hx
      rw [hσ] at h2
      simp only at h1
      linarith [hs.2]
    refine hnotS _ ?_ p hp
    rw [hσ]
    exact ⟨(σ s, x), Or.inl ⟨⟨h0, hle⟩, hx⟩, rfl⟩
  · intro x hx s hs p hp
    obtain ⟨σ, hσmono, hσ0, -, hσ⟩ := GradientLikeStrip.exists_reparam D E hφc hm hφb hEφ x
    have h0 : σ s ≤ 0 := hσ0 ▸ hσmono.monotone hs.2
    have hle : -(N' : ℝ) ≤ σ s := by
      by_contra hlt
      rw [not_le] at hlt
      have h1 := GradientLikeStrip.f_flow_antitone (D := D) hf x hlt.le
      have h2 := GradientLikeStrip.f_flow_le_sub_of_nonpos (D := E) hf x hs.2
      have h3 : f x + Tup < f (D.flow (-(N' : ℝ)) x) := hN' hx
      rw [hσ] at h2
      simp only at h1
      linarith [hs.1]
    refine hnotS _ ?_ p hp
    rw [hσ]
    exact ⟨(σ s, x), Or.inr ⟨⟨hle, h0⟩, hx⟩, rfl⟩

theorem exists_levelRetraction (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    {c : ℝ} (hc : c ∈ Ioo a b) (hcU : ∀ x hx, ∀ y ∈ D.closedSmallBall x hx, f y ≠ c) :
    (∃ U : Set M, IsOpen U ∧
      {x | f x ∈ Icc a b ∧ ∃ t, f (D.flow t x) = c} = U ∩ f ⁻¹' Icc a b) ∧
    ∃ r : M → M, ContinuousOn r {x | f x ∈ Icc a b ∧ ∃ t, f (D.flow t x) = c} ∧
      (∀ x, f x ∈ Icc a b → (∃ t, f (D.flow t x) = c) →
        f (r x) = c ∧ ∃ t, r x = D.flow t x) ∧
      ∀ x, f x = c → r x = x :=
  DifferentialGeometry.Topology.Morse.exists_level_retraction hf D hc hcU

theorem isThin_nonReaching_below (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {c : ℝ} (hc : c ∈ Ioo a b)
    (hcU : ∀ x hx, ∀ y ∈ D.closedSmallBall x hx, f y ≠ c)
    {kdn : ℕ} (hdn : ∀ x hx, f x < c → (D.chart x hx).k ≤ kdn) :
    isThin I kdn {x | f x ∈ Icc a c ∧ ∀ t, f (D.flow t x) ≠ c} :=
  DifferentialGeometry.Topology.Morse.isThin_forall_flow_ne_level hf D hcrit hc hcU hdn

theorem isThin_nonReaching_above (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {c : ℝ} (hc : c ∈ Ioo a b)
    (hcU : ∀ x hx, ∀ y ∈ D.closedSmallBall x hx, f y ≠ c)
    {kup : ℕ} (hup : ∀ x hx, c < f x → kup ≤ (D.chart x hx).k) :
    isThin I (n - kup) {x | f x ∈ Icc c b ∧ ∀ t, f (D.flow t x) ≠ c} :=
  DifferentialGeometry.Topology.Morse.isThin_forall_flow_ne_level_of_index_ge hf D hcrit hc hcU hup
omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
theorem isThin_union_of_le {d₁ d₂ d : ℕ} (h₁ : d₁ ≤ d) (h₂ : d₂ ≤ d) {T₁ T₂ : Set M}
    (hT₁ : isThin I d₁ T₁) (hT₂ : isThin I d₂ T₂) : isThin I d (T₁ ∪ T₂) := by
  have mono : ∀ (e : ℕ), e ≤ d → ∀ (T : Set M), isThin I e T → isThin I d T := by
    intro e he T hT
    obtain ⟨ι, hι, U, g, hU, hg, hTU⟩ := hT
    let p : (Fin d → ℝ) →L[ℝ] (Fin e → ℝ) :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castLE he i)
    have hp : ∀ v : Fin d → ℝ, p v = fun i => v (Fin.castLE he i) := fun v => rfl
    refine ⟨ι, hι, fun i => p ⁻¹' U i, fun i => g i ∘ p, fun i => (hU i).preimage p.continuous,
      fun i => ?_, ?_⟩
    · exact (hg i).comp p.contDiff.contMDiff.contMDiffOn (fun v hv => hv)
    · intro x hx
      obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.mp (hTU hx)
      refine mem_iUnion.mpr ⟨i, ?_⟩
      let v : Fin d → ℝ := fun j => if h : (j : ℕ) < e then u ⟨j, h⟩ else 0
      have hv : p v = u := by
        rw [hp]
        funext k
        simp [v, Fin.castLE]
      exact ⟨v, by simpa [hv] using hu, by simp [hv]⟩
  obtain ⟨ι₁, hι₁, U₁, g₁, hU₁, hg₁, hT₁U⟩ := mono d₁ h₁ T₁ hT₁
  obtain ⟨ι₂, hι₂, U₂, g₂, hU₂, hg₂, hT₂U⟩ := mono d₂ h₂ T₂ hT₂
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim U₁ U₂, Sum.elim g₁ g₂, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact hU₁ i
    · exact hU₂ i
  · rintro (i | i)
    · exact hg₁ i
    · exact hg₂ i
  · rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hT₁U hx)
      exact mem_iUnion.mpr ⟨Sum.inl i, hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hT₂U hx)
      exact mem_iUnion.mpr ⟨Sum.inr i, hi⟩

theorem exists_levelChart (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x₀ : M}
    (hx₀ : ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x₀) :
    ∃ (ψ : OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin n) (r : ℝ), 0 < r ∧
      Metric.ball 0 r ⊆ ψ.source ∧ ψ 0 = x₀ ∧
      ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ ψ.source ∧
      ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm ψ.target ∧
      ∀ y ∈ ψ.source, f (ψ y) = f x₀ + y i₀ := by
  classical
  set φ := extChartAt I x₀ with hφ
  set g : (Fin n → ℝ) → ℝ := f ∘ φ.symm with hg
  set z₀ := φ x₀ with hz₀
  have hφt : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hz₀t : z₀ ∈ φ.target := mem_extChartAt_target x₀
  have hφz₀ : φ.symm z₀ = x₀ := extChartAt_to_inv x₀
  have hgs : ContDiffOn ℝ ∞ g φ.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  have hL : fderiv ℝ g z₀ ≠ 0 := by
    intro h0
    apply hx₀
    have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x₀ :=
      (hf x₀).mdifferentiableAt (by simp)
    unfold DifferentialGeometry.Topology.Morse.IsCriticalPointAt mfderiv
    simp only [hmd, ↓reduceIte, writtenInExtChartAt, extChartAt_model_space_eq_id,
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    exact h0
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, fderiv ℝ g z₀ (Pi.single i₀ 1) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hL
    have hlin : (fderiv ℝ g z₀ : (Fin n → ℝ) →ₗ[ℝ] ℝ) = 0 := by
      refine LinearMap.pi_ext fun i x => ?_
      have hx : (Pi.single i x : Fin n → ℝ) = x • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [hx]
      simp [hall i]
    ext v
    exact congrArg (fun T : (Fin n → ℝ) →ₗ[ℝ] ℝ => T v) hlin
  set e₀ : Fin n → ℝ := Pi.single i₀ 1 with he₀
  set F : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun z => (z - z₀) + (g z - g z₀ - (z i₀ - z₀ i₀)) • e₀ with hF
  have hFs : ContDiffOn ℝ ∞ F φ.target := by
    refine (contDiffOn_id.sub contDiffOn_const).add ?_
    exact ((hgs.sub contDiffOn_const).sub
      (((contDiff_apply ℝ ℝ i₀).contDiffOn).sub contDiffOn_const)).smul contDiffOn_const
  have hFi₀ : ∀ z, F z i₀ = g z - g z₀ := by
    intro z
    simp [hF, he₀]
  have hFz₀ : F z₀ = 0 := by simp [hF]
  set D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.id ℝ _ +
      (fderiv ℝ g z₀ - ContinuousLinearMap.proj i₀).smulRight e₀ with hD
  have hFD : HasFDerivAt F D z₀ := by
    have hgd : HasFDerivAt g (fderiv ℝ g z₀) z₀ :=
      ((hgs.contDiffAt (hφt.mem_nhds hz₀t)).differentiableAt (by simp)).hasFDerivAt
    exact ((hasFDerivAt_id (𝕜 := ℝ) z₀).sub_const z₀).add
      (((hgd.sub_const (g z₀)).sub ((hasFDerivAt_apply i₀ z₀).sub_const (z₀ i₀))).smul_const e₀)
  have hDinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).mpr ?_
    intro v hv
    have hv' : v + (fderiv ℝ g z₀ v - v i₀) • e₀ = 0 := by simpa [hD] using hv
    have hoff : ∀ j, j ≠ i₀ → v j = 0 := by
      intro j hj
      have := congrFun hv' j
      simpa [he₀, hj] using this
    have hvi : fderiv ℝ g z₀ v = 0 := by
      have := congrFun hv' i₀
      simpa [he₀] using this
    have hveq : v = v i₀ • e₀ := by
      funext j
      by_cases hj : j = i₀
      · subst hj; simp [he₀]
      · simp [he₀, hj, hoff j hj]
    have : v i₀ * fderiv ℝ g z₀ e₀ = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← hveq, hvi]
    have hvi0 : v i₀ = 0 := (mul_eq_zero.mp this).resolve_right hi₀
    rw [hveq, hvi0, zero_smul]
  have hDsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := (D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))).mp hDinj
  set E₀ : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofBijective (D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      ⟨hDinj, hDsurj⟩).toContinuousLinearEquiv with hE₀
  have hE₀D : (E₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = D := by
    ext v; rfl
  have hstrict : HasStrictFDerivAt F (E₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) z₀ := by
    have h1 := (hFs.contDiffAt (hφt.mem_nhds hz₀t)).hasStrictFDerivAt (by simp)
    rwa [hFD.fderiv, ← hE₀D] at h1
  set U : Set (Fin n → ℝ) := φ.target ∩ (fderiv ℝ F) ⁻¹'
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap :
      ((Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) with hU
  have hUo : IsOpen U :=
    (hFs.continuousOn_fderiv_of_isOpen hφt (by simp)).isOpen_inter_preimage hφt
      ContinuousLinearEquiv.isOpen
  have hz₀U : z₀ ∈ U := ⟨hz₀t, E₀, by rw [hFD.fderiv, ← hE₀D]⟩
  set F₀ := hstrict.toOpenPartialHomeomorph F with hF₀
  set F' := F₀.restrOpen U hUo with hF'
  have hF'coe : (F' : (Fin n → ℝ) → (Fin n → ℝ)) = F := by
    rw [hF', OpenPartialHomeomorph.coe_restrOpen, hF₀,
      HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  have hF'src : F'.source = F₀.source ∩ U := OpenPartialHomeomorph.restrOpen_source _ _ _
  have hF'U : F'.source ⊆ U := by rw [hF'src]; exact inter_subset_right
  have hz₀F' : z₀ ∈ F'.source := by
    rw [hF'src]; exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, hz₀U⟩
  have hF'z : ∀ z, F' z = F z := fun z => by rw [hF'coe]
  have h0T : (0 : Fin n → ℝ) ∈ F'.target := by
    rw [← hFz₀, ← hF'z]; exact F'.map_source hz₀F'
  have hF'symm0 : F'.symm 0 = z₀ := by
    rw [← hFz₀, ← hF'z]; exact F'.left_inv hz₀F'
  have hF'symm : ContDiffOn ℝ ∞ F'.symm F'.target := by
    intro y hy
    have hzs : F'.symm y ∈ F'.source := F'.map_target hy
    obtain ⟨Ez, hEz⟩ := (hF'U hzs).2
    have hzt : F'.symm y ∈ φ.target := (hF'U hzs).1
    have hcd : ContDiffAt ℝ ∞ F (F'.symm y) := hFs.contDiffAt (hφt.mem_nhds hzt)
    have hder : HasFDerivAt F (Ez : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (F'.symm y) := by
      rw [hEz]; exact (hcd.differentiableAt (by simp)).hasFDerivAt
    rw [← hF'coe] at hder hcd
    exact (F'.contDiffAt_symm hy hder hcd).contDiffWithinAt
  set Ψ : (Fin n → ℝ) → M := φ.symm ∘ F'.symm with hΨ
  set Φ : M → (Fin n → ℝ) := F ∘ φ with hΦ
  set T : Set M := φ.source ∩ φ ⁻¹' F'.source with hT
  have hTo : IsOpen T := isOpen_extChartAt_preimage' x₀ F'.open_source
  have hΨS : MapsTo Ψ F'.target T := by
    intro y hy
    have hzs : F'.symm y ∈ F'.source := F'.map_target hy
    have hzt : F'.symm y ∈ φ.target := (hF'U hzs).1
    refine ⟨φ.map_target hzt, ?_⟩
    change φ (φ.symm (F'.symm y)) ∈ F'.source
    rw [φ.right_inv hzt]; exact hzs
  have hΦT : MapsTo Φ T F'.target := by
    intro x hx
    change F (φ x) ∈ F'.target
    rw [← hF'z]; exact F'.map_source hx.2
  have hΦΨ : ∀ y ∈ F'.target, Φ (Ψ y) = y := by
    intro y hy
    have hzs : F'.symm y ∈ F'.source := F'.map_target hy
    have hzt : F'.symm y ∈ φ.target := (hF'U hzs).1
    change F (φ (φ.symm (F'.symm y))) = y
    rw [φ.right_inv hzt, ← hF'z]; exact F'.right_inv hy
  have hΨΦ : ∀ x ∈ T, Ψ (Φ x) = x := by
    intro x hx
    change φ.symm (F'.symm (F (φ x))) = x
    rw [← hF'z, F'.left_inv hx.2]; exact φ.left_inv hx.1
  have hΨs : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ Ψ F'.target := by
    refine (contMDiffOn_extChartAt_symm x₀).comp
      (contMDiffOn_iff_contDiffOn.mpr hF'symm) ?_
    intro y hy
    exact (hF'U (F'.map_target hy)).1
  have hΦs : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ Φ T := by
    refine (contMDiffOn_iff_contDiffOn.mpr hFs).comp
      (contMDiffOn_extChartAt.mono ?_) ?_
    · intro x hx; rw [← extChartAt_source I]; exact hx.1
    · intro x hx; exact (hF'U hx.2).1
  obtain ⟨ψ, hψS, hψT, hψ, hψsymm, hψs, hψss⟩ :=
    exists_openPartialHomeomorph_of_inverse F'.open_target hTo hΨS hΦT hΦΨ hΨΦ hΨs hΦs
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp F'.open_target 0 h0T
  refine ⟨ψ, i₀, r, hr, hψS ▸ hrb, ?_, hψs, hψss, ?_⟩
  · rw [hψ 0 h0T]
    change φ.symm (F'.symm 0) = x₀
    rw [hF'symm0, hφz₀]
  · intro y hy
    rw [hψS] at hy
    rw [hψ y hy]
    have hzs : F'.symm y ∈ F'.source := F'.map_target hy
    have hy' : F (F'.symm y) = y := by rw [← hF'z]; exact F'.right_inv hy
    have h1 := hFi₀ (F'.symm y)
    rw [hy'] at h1
    change f (φ.symm (F'.symm y)) = f x₀ + y i₀
    have h2 : g (F'.symm y) = f (φ.symm (F'.symm y)) := rfl
    have h3 : g z₀ = f x₀ := by
      change f (φ.symm z₀) = f x₀
      rw [hφz₀]
    linarith

theorem isPathConnected_level_diff_thin (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    (hreg : ∀ x, f x = c → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) (hconn : IsConnected (f ⁻¹' {c}))
    {Z : Set M} (hZc : IsClosed Z) {d : ℕ} (hZ : isThin I d Z) (hd : d + 3 ≤ n) :
    IsPathConnected (f ⁻¹' {c} \ Z) := by
  have _hZc : IsClosed Z := hZc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdm : d + 2 ≤ m := by omega
  obtain ⟨ι, hι, U, g, hUo, hg, hZU⟩ := hZ
  have loc : ∀ x, f x = c → ∀ N ∈ 𝓝 x, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ N ∧
      IsPathConnected ((f ⁻¹' {c} ∩ O) \ Z) := by
    intro x hx N hN
    obtain ⟨ψ, i₀, r, hr, hball, hψ0, -, hsymm, hlev⟩ := exists_levelChart hf (hreg x hx)
    have h0src : (0 : Fin (m + 1) → ℝ) ∈ ψ.source := hball (Metric.mem_ball_self hr)
    have hNψ : ψ ⁻¹' N ∈ 𝓝 (0 : Fin (m + 1) → ℝ) := by
      apply ψ.continuousAt h0src
      rw [hψ0]; exact hN
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hNψ
    set δ := min ε r with hδdef
    have hδ : 0 < δ := lt_min hε hr
    have hδball : Metric.ball (0 : Fin (m + 1) → ℝ) δ ⊆ ψ.source :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans hball
    have hδN : Metric.ball (0 : Fin (m + 1) → ℝ) δ ⊆ ψ ⁻¹' N :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hεN
    let e : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun y => i₀.insertNth (0 : ℝ) y
    let pr : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun w => i₀.removeNth w
    have he_cont : Continuous e := Continuous.finInsertNth i₀ continuous_const continuous_id
    have hpr_cd : ContDiff ℝ 1 pr := by
      apply contDiff_pi.2
      intro j
      exact contDiff_apply ℝ ℝ (i₀.succAbove j)
    have hpr_e : ∀ y, pr (e y) = y := fun y => Fin.removeNth_insertNth (α := fun _ => ℝ) i₀ (0 : ℝ) y
    have he_ball : ∀ y ∈ Metric.ball (0 : Fin m → ℝ) δ, e y ∈ Metric.ball (0 : Fin (m + 1) → ℝ) δ := by
      intro y hy
      rw [mem_ball_zero_iff] at hy ⊢
      rw [pi_norm_lt_iff hδ]
      intro j
      rcases Fin.eq_self_or_eq_succAbove i₀ j with rfl | ⟨k, rfl⟩
      · simp only [e, Fin.insertNth_apply_same, norm_zero]; exact hδ
      · simp only [e, Fin.insertNth_apply_succAbove]
        exact lt_of_le_of_lt (norm_le_pi_norm y k) hy
    let Z' : Set (Fin m → ℝ) := {y | e y ∈ ψ.source ∧ ψ (e y) ∈ Z}
    have hZ' : ∃ (ι : Type) (_ : Countable ι) (U : ι → Set (Fin d → ℝ))
        (g : ι → (Fin d → ℝ) → (Fin m → ℝ)),
        (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (g i) (U i)) ∧ Z' ⊆ ⋃ i, g i '' U i := by
      refine ⟨ι, hι, fun i => U i ∩ g i ⁻¹' ψ.target, fun i => pr ∘ ψ.symm ∘ g i, ?_, ?_, ?_⟩
      · intro i
        exact (hg i).continuousOn.isOpen_inter_preimage (hUo i) ψ.open_target
      · intro i
        have h1 : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin (m + 1) → ℝ) 1 (ψ.symm ∘ g i)
            (U i ∩ g i ⁻¹' ψ.target) :=
          (hsymm.of_le (by exact_mod_cast le_top)).comp ((hg i).mono inter_subset_left)
            (fun u hu => hu.2)
        have h2 : ContDiffOn ℝ 1 (ψ.symm ∘ g i) (U i ∩ g i ⁻¹' ψ.target) :=
          contMDiffOn_iff_contDiffOn.1 h1
        exact hpr_cd.comp_contDiffOn h2
      · intro y hy
        obtain ⟨hysrc, hyZ⟩ := hy
        obtain ⟨i, u, hu, hgu⟩ : ∃ i, ∃ u ∈ U i, g i u = ψ (e y) := by
          simpa only [mem_iUnion, mem_image] using hZU hyZ
        refine mem_iUnion.2 ⟨i, u, ⟨hu, ?_⟩, ?_⟩
        · change g i u ∈ ψ.target
          rw [hgu]; exact ψ.map_source hysrc
        · simp only [Function.comp_apply, hgu, ψ.left_inv hysrc, hpr_e]
    have hG7 :=
  isPathConnected_ball_sdiff_of_thin hdm hZ' 0 hδ
    refine ⟨ψ '' Metric.ball 0 δ, ψ.isOpen_image_of_subset_source Metric.isOpen_ball hδball,
      ⟨0, Metric.mem_ball_self hδ, hψ0⟩, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hδN hw
    · have hcont : ContinuousOn (fun y => ψ (e y)) (Metric.ball 0 δ \ Z') :=
        ψ.continuousOn.comp he_cont.continuousOn (fun y hy => hδball (he_ball y hy.1))
      have heq : (f ⁻¹' {c} ∩ ψ '' Metric.ball 0 δ) \ Z =
          (fun y => ψ (e y)) '' (Metric.ball 0 δ \ Z') := by
        ext z
        constructor
        · rintro ⟨⟨hzc, w, hw, rfl⟩, hzZ⟩
          have hwi : w i₀ = 0 := by
            have := hlev w (hδball hw)
            rw [mem_preimage, mem_singleton_iff] at hzc
            linarith
          have hew : e (pr w) = w := by
            simp only [e, pr]
            rw [← hwi]
            exact Fin.insertNth_self_removeNth i₀ w
          refine ⟨pr w, ⟨?_, ?_⟩, by simp only [hew]⟩
          · rw [mem_ball_zero_iff, pi_norm_lt_iff hδ]
            intro j
            exact lt_of_le_of_lt (norm_le_pi_norm w _) (mem_ball_zero_iff.1 hw)
          · rintro ⟨-, h⟩
            rw [hew] at h
            exact hzZ h
        · rintro ⟨y, ⟨hy, hyZ'⟩, rfl⟩
          have hsrc := hδball (he_ball y hy)
          refine ⟨⟨?_, e y, he_ball y hy, rfl⟩, fun h => hyZ' ⟨hsrc, h⟩⟩
          rw [mem_preimage, mem_singleton_iff, hlev _ hsrc, hx]
          simp [e]
      rw [heq]
      exact hG7.image' hcont
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨O₀, -, -, -, hP₀⟩ := loc x₀ hx₀ univ univ_mem
  obtain ⟨p, hp⟩ := hP₀.nonempty
  have hPsub : ∀ O : Set M, (f ⁻¹' {c} ∩ O) \ Z ⊆ f ⁻¹' {c} \ Z := fun O =>
    sdiff_subset_sdiff_left inter_subset_left
  let J : Set M := {x | ∃ O, IsOpen O ∧ x ∈ O ∧
    ∀ q ∈ (f ⁻¹' {c} ∩ O) \ Z, JoinedIn (f ⁻¹' {c} \ Z) p q}
  let K : Set M := {x | ∃ O, IsOpen O ∧ x ∈ O ∧
    ∀ q ∈ (f ⁻¹' {c} ∩ O) \ Z, ¬ JoinedIn (f ⁻¹' {c} \ Z) p q}
  have hJo : IsOpen J := isOpen_iff_forall_mem_open.2 fun x ⟨O, hO, hxO, hq⟩ =>
    ⟨O, fun y hy => ⟨O, hO, hy, hq⟩, hO, hxO⟩
  have hKo : IsOpen K := isOpen_iff_forall_mem_open.2 fun x ⟨O, hO, hxO, hq⟩ =>
    ⟨O, fun y hy => ⟨O, hO, hy, hq⟩, hO, hxO⟩
  have hsub : f ⁻¹' {c} ⊆ J ∪ K := by
    intro x hx
    obtain ⟨O, hO, hxO, -, hP⟩ := loc x hx univ univ_mem
    obtain ⟨q₀, hq₀⟩ := hP.nonempty
    by_cases hj : JoinedIn (f ⁻¹' {c} \ Z) p q₀
    · exact Or.inl ⟨O, hO, hxO, fun q hq => hj.trans ((hP.joinedIn q₀ hq₀ q hq).mono (hPsub O))⟩
    · exact Or.inr ⟨O, hO, hxO, fun q hq hjq =>
        hj (hjq.trans ((hP.joinedIn q hq q₀ hq₀).mono (hPsub O)))⟩
  have hdisj : ∀ x, f x = c → x ∈ J → x ∈ K → False := by
    rintro x hx ⟨O₁, hO₁, hx₁, h₁⟩ ⟨O₂, hO₂, hx₂, h₂⟩
    obtain ⟨O, -, -, hOsub, hP⟩ := loc x hx (O₁ ∩ O₂) ((hO₁.inter hO₂).mem_nhds ⟨hx₁, hx₂⟩)
    obtain ⟨q, ⟨hqc, hqO⟩, hqZ⟩ := hP.nonempty
    exact h₂ q ⟨⟨hqc, (hOsub hqO).2⟩, hqZ⟩ (h₁ q ⟨⟨hqc, (hOsub hqO).1⟩, hqZ⟩)
  have hpJ : p ∈ J := by
    obtain ⟨O, hO, hpO, -, hP⟩ := loc p hp.1.1 univ univ_mem
    exact ⟨O, hO, hpO, fun q hq => (hP.joinedIn p ⟨⟨hp.1.1, hpO⟩, hp.2⟩ q hq).mono (hPsub O)⟩
  have hKempty : ∀ x, f x = c → x ∉ K := by
    intro x hx hxK
    obtain ⟨y, hy, hyJ, hyK⟩ :=
      hconn.isPreconnected J K hJo hKo hsub ⟨p, hp.1.1, hpJ⟩ ⟨x, hx, hxK⟩
    exact hdisj y hy hyJ hyK
  refine ⟨p, ⟨hp.1.1, hp.2⟩, fun {q} hq => ?_⟩
  rcases hsub hq.1 with ⟨O, -, hqO, hJ⟩ | hqK
  · exact hJ q ⟨⟨hq.1, hqO⟩, hq.2⟩
  · exact absurd hqK (hKempty q hq.1)

omit [T2Space M] in
theorem exists_smooth_cell_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {τ : E} {F : E → M} (hF : Continuous F)
    (hper : ∀ z, F (z + τ) = F z) {U : Set E} (hU : IsOpen U) (hUper : ∀ z, z ∈ U ↔ z + τ ∈ U)
    (hFU : ContMDiffOn 𝓘(ℝ, E) I ∞ F U) {P : Set E} (hP : IsClosed P)
    (hPper : ∀ z, z ∈ P ↔ z + τ ∈ P) (hPU : P ⊆ U) {C N : Set E} (hC : IsCompact C)
    (hN : IsOpen N) (hCN : C ⊆ N) (hNc : IsCompact (closure N))
    (hdisj : ∀ k : ℤ, k ≠ 0 → ∀ z ∈ closure N, z + (k : ℝ) • τ ∉ closure N)
    {x₀ : M} (hNx₀ : F '' closure N ⊆ (chartAt H x₀).source)
    {𝒪 : Set (E × M)} (h𝒪 : IsOpen 𝒪) (h𝒪per : ∀ z y, (z, y) ∈ 𝒪 ↔ (z + τ, y) ∈ 𝒪)
    (hgraph : ∀ z, (z, F z) ∈ 𝒪) :
    ∃ F' : E → M, Continuous F' ∧ (∀ z, F' (z + τ) = F' z) ∧
      (∃ W : Set E, IsOpen W ∧ (∀ z, z ∈ W ↔ z + τ ∈ W) ∧ U ⊆ W ∧ C ⊆ W ∧
        ContMDiffOn 𝓘(ℝ, E) I ∞ F' W) ∧
      (∀ z ∈ P, F' z = F z) ∧ (∀ z, (∀ k : ℤ, z + (k : ℝ) • τ ∉ N) → F' z = F z) ∧
      ∀ z, (z, F' z) ∈ 𝒪 := by
  classical
  have hZ : ∀ p : E → Prop, (∀ z, p z ↔ p (z + τ)) →
      ∀ z (k : ℤ), p z ↔ p (z + (k : ℝ) • τ) := by
    intro p hp z k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have he : z + ((i : ℤ) : ℝ) • τ + τ = z + (((i : ℤ) + 1 : ℤ) : ℝ) • τ := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [ih, hp (z + ((i : ℤ) : ℝ) • τ), he]
    | pred i ih =>
      have he : z + ((-(i : ℤ) - 1 : ℤ) : ℝ) • τ + τ = z + ((-(i : ℤ) : ℤ) : ℝ) • τ := by
        push_cast; rw [sub_smul, one_smul]; abel
      rw [ih, hp (z + ((-(i : ℤ) - 1 : ℤ) : ℝ) • τ), he]
  rcases eq_or_ne τ 0 with hτ | hτ
  · subst hτ
    have hNe : ∀ z, z ∉ closure N := by
      intro z hz
      exact hdisj 1 one_ne_zero z hz (by simpa using hz)
    refine ⟨F, hF, hper, ⟨U, hU, hUper, subset_rfl, fun z hz => ?_, hFU⟩, fun _ _ => rfl,
      fun _ _ => rfl, hgraph⟩
    exact absurd (subset_closure (hCN hz)) (hNe z)
  set φ := extChartAt I x₀ with hφ
  have hTo : IsOpen φ.target := isOpen_extChartAt_target x₀
  set V : Set E := F ⁻¹' (chartAt H x₀).source with hV
  have hVo : IsOpen V := (chartAt H x₀).open_source.preimage hF
  have hNV : closure N ⊆ V := fun z hz => hNx₀ ⟨z, hz, rfl⟩
  have hsrc : ∀ z ∈ V, F z ∈ φ.source := fun z hz => by rw [hφ, extChartAt_source]; exact hz
  obtain ⟨N₂, hN₂o, hNN₂, hN₂V, -⟩ := exists_open_between_and_isCompact_closure hNc hVo hNV
  obtain ⟨ψ, hψs, -, hψsupp, hψ1⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, E) (n := ⊤) hN₂o isClosed_closure hNN₂
  have hψc : ContDiff ℝ ∞ ψ := contMDiff_iff_contDiff.mp hψs
  have htsV : tsupport ψ ⊆ V := by
    change closure (support ψ) ⊆ V
    rw [hψsupp]; exact hN₂V
  set g : E → (Fin n → ℝ) := fun z => ψ z • φ (F z) with hg
  have hgzero : ∀ z, z ∉ V → g =ᶠ[𝓝 z] 0 := by
    intro z hz
    have : z ∉ tsupport ψ := fun h => hz (htsV h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp this] with w hw
    simp [hg, hw]
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hz : z ∈ V
    · exact hψc.continuous.continuousAt.smul
        ((continuousAt_extChartAt' (hsrc z hz)).comp hF.continuousAt)
    · exact continuousAt_const.congr (hgzero z hz).symm
  have hgU : ContDiffOn ℝ ∞ g U := by
    intro z hzU
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hz : z ∈ V
    · have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) ∞ (φ ∘ F) z :=
        (contMDiffAt_extChartAt' hz).comp z (hFU.contMDiffAt (hU.mem_nhds hzU))
      exact hψc.contDiffAt.smul (contMDiffAt_iff_contDiffAt.mp h1)
    · exact contDiffAt_const.congr_of_eventuallyEq (hgzero z hz)
  have hgN : ∀ z ∈ closure N, g z = φ (F z) := fun z hz => by
    simp [hg, (hψ1 z).mp hz]
  set Ω : Set (E × (Fin n → ℝ)) :=
    (univ ×ˢ φ.target) ∩ (fun p => (p.1, φ.symm p.2)) ⁻¹' 𝒪 with hΩdef
  have hΩ : IsOpen Ω := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_univ.prod hTo) h𝒪
    exact continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt_symm x₀).comp continuous_snd.continuousOn fun p hp => hp.2)
  have hK₀ : IsCompact ((fun z => (z, g z)) '' closure N) :=
    hNc.image (continuous_id.prodMk hgc)
  have hK₀Ω : (fun z => (z, g z)) '' closure N ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · change g z ∈ φ.target
      rw [hgN z hz]; exact φ.map_source (hsrc z (hNV hz))
    · change (z, φ.symm (g z)) ∈ 𝒪
      rw [hgN z hz, φ.left_inv (hsrc z (hNV hz))]; exact hgraph z
  obtain ⟨δ, hδ, hδΩ⟩ := hK₀.exists_thickening_subset_open hΩ hK₀Ω
  obtain ⟨N₁, hN₁o, hCN₁, hN₁N, hN₁c⟩ := exists_open_between_and_isCompact_closure hC hN hCN
  obtain ⟨g', hg'c, ⟨W₀, hW₀o, hCW₀, hg'W⟩, hg'P, hg'N, hg'η⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_approx_eqOn_of_isClosed_of_isCompact hgc hU hgU hP hPU hC hN₁o hCN₁ hδ
  have f1 : ∀ w ∈ closure N, g' w ∈ φ.target ∧ (w, φ.symm (g' w)) ∈ 𝒪 := by
    intro w hw
    have h : (w, g' w) ∈ Ω := hδΩ (Metric.mem_thickening_iff.mpr
      ⟨(w, g w), ⟨w, hw, rfl⟩, by rw [Prod.dist_eq, dist_self, dist_eq_norm]; exact max_lt hδ (hg'η w)⟩)
    exact ⟨h.1.2, h.2⟩
  have f2 : ∀ w ∈ closure N, w ∉ N₁ → φ.symm (g' w) = F w := by
    intro w hw hw'
    rw [hg'N w hw', hgN w hw, φ.left_inv (hsrc w (hNV hw))]
  have f3 : ∀ w ∈ closure N, w ∈ P → φ.symm (g' w) = F w := by
    intro w hw hw'
    rw [hg'P w hw', hgN w hw, φ.left_inv (hsrc w (hNV hw))]
  have huniq : ∀ z (k k' : ℤ), z + (k : ℝ) • τ ∈ closure N → z + (k' : ℝ) • τ ∈ closure N →
      k = k' := by
    intro z k k' hk hk'
    by_contra hne
    have he : z + (k : ℝ) • τ + ((k' - k : ℤ) : ℝ) • τ = z + (k' : ℝ) • τ := by
      push_cast; rw [sub_smul]; abel
    exact hdisj (k' - k) (sub_ne_zero.mpr (Ne.symm hne)) _ hk (he ▸ hk')
  let F' : E → M := fun z =>
    if h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N then φ.symm (g' (z + (h.choose : ℝ) • τ))
    else F z
  have hF'eq : ∀ z (k : ℤ), z + (k : ℝ) • τ ∈ closure N →
      F' z = φ.symm (g' (z + (k : ℝ) • τ)) := by
    intro z k hk
    change (if h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N then
      φ.symm (g' (z + (h.choose : ℝ) • τ)) else F z) = _
    split_ifs with h
    · rw [huniq z _ _ h.choose_spec hk]
    · exact absurd ⟨k, hk⟩ h
  have hF'else : ∀ z, (¬ ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N) → F' z = F z := by
    intro z h
    change (if h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N then
      φ.symm (g' (z + (h.choose : ℝ) • τ)) else F z) = _
    split_ifs
    rfl
  have hFk : ∀ z (k : ℤ), F (z + (k : ℝ) • τ) = F z := fun z k =>
    ((hZ (fun w => F w = F z) (fun w => by simp only [hper]) z k).mp rfl)
  have L1 : ∀ z (k : ℤ), z + (k : ℝ) • τ ∈ N →
      F' =ᶠ[𝓝 z] fun w => φ.symm (g' (w + (k : ℝ) • τ)) := by
    intro z k hk
    have ho : IsOpen ((fun w => w + (k : ℝ) • τ) ⁻¹' N) := hN.preimage (continuous_add_const _)
    filter_upwards [ho.mem_nhds hk] with w hw
    exact hF'eq w k (subset_closure hw)
  have hO₁ : IsOpen {z : E | ¬ ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N₁} := by
    have h := isOpen_setOf_forall_periodic_translate_mem (X := E) hτ hN₁c isOpen_empty
    have h2 := h.preimage (continuous_id.prodMk continuous_id)
    convert h2 using 1
    ext z; simp
  have L2 : ∀ z, (∀ k : ℤ, z + (k : ℝ) • τ ∉ N) → F' =ᶠ[𝓝 z] F := by
    intro z hz
    have hz1 : z ∈ {z : E | ¬ ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N₁} :=
      fun ⟨k, hk⟩ => hz k (hN₁N hk)
    filter_upwards [hO₁.mem_nhds hz1] with w hw
    by_cases h : ∃ k : ℤ, w + (k : ℝ) • τ ∈ closure N
    · obtain ⟨k, hk⟩ := h
      rw [hF'eq w k hk, f2 _ hk (fun h' => hw ⟨k, subset_closure h'⟩), hFk]
    · exact hF'else w h
  refine ⟨F', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ N
    · obtain ⟨k, hk⟩ := h
      refine ContinuousAt.congr ?_ (L1 z k hk).symm
      exact ContinuousAt.comp (g := φ.symm) (f := fun w => g' (w + (k : ℝ) • τ))
        (continuousAt_extChartAt_symm'' (f1 _ (subset_closure hk)).1)
        (hg'c.comp (continuous_add_const ((k : ℝ) • τ))).continuousAt
    · replace h := not_exists.mp h
      exact hF.continuousAt.congr (L2 z h).symm
  · intro z
    by_cases h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N
    · obtain ⟨k, hk⟩ := h
      have he : z + τ + ((k - 1 : ℤ) : ℝ) • τ = z + (k : ℝ) • τ := by
        push_cast; rw [sub_smul, one_smul]; abel
      rw [hF'eq z k hk, hF'eq (z + τ) (k - 1) (he ▸ hk), he]
    · have h' : ¬ ∃ k : ℤ, z + τ + (k : ℝ) • τ ∈ closure N := by
        rintro ⟨k, hk⟩
        have he : z + τ + (k : ℝ) • τ = z + ((k + 1 : ℤ) : ℝ) • τ := by
          push_cast; rw [add_smul, one_smul]; abel
        exact h ⟨k + 1, he ▸ hk⟩
      rw [hF'else z h, hF'else _ h', hper]
  · refine ⟨U ∪ ⋃ k : ℤ, (fun z => z + (k : ℝ) • τ) ⁻¹' (W₀ ∩ N), ?_, ?_,
      subset_union_left, ?_, ?_⟩
    · exact hU.union (isOpen_iUnion fun k => (hW₀o.inter hN).preimage (continuous_add_const _))
    · intro z
      simp only [mem_union, mem_iUnion, mem_preimage]
      refine or_congr (hUper z) ⟨fun ⟨k, hk⟩ => ⟨k - 1, ?_⟩, fun ⟨k, hk⟩ => ⟨k + 1, ?_⟩⟩
      · have he : z + τ + ((k - 1 : ℤ) : ℝ) • τ = z + (k : ℝ) • τ := by
          push_cast; rw [sub_smul, one_smul]; abel
        rwa [he]
      · have he : z + ((k + 1 : ℤ) : ℝ) • τ = z + τ + (k : ℝ) • τ := by
          push_cast; rw [add_smul, one_smul]; abel
        rwa [he]
    · intro z hz
      refine Or.inr (mem_iUnion.mpr ⟨0, ?_⟩)
      simp only [mem_preimage, Int.cast_zero, zero_smul, add_zero]
      exact ⟨hCW₀ hz, hCN hz⟩
    · intro z hz
      refine ContMDiffAt.contMDiffWithinAt ?_
      by_cases h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ N
      · obtain ⟨k, hk⟩ := h
        have hkUW : z + (k : ℝ) • τ ∈ U ∪ W₀ := by
          rcases hz with hzU | hz
          · exact Or.inl ((hZ (· ∈ U) hUper z k).mp hzU)
          · obtain ⟨k', hk'⟩ := mem_iUnion.mp hz
            have : k' = k := huniq z k' k (subset_closure hk'.2) (subset_closure hk)
            subst this
            exact Or.inr hk'.1
        have hgd : ContDiffAt ℝ ∞ (fun w => g' (w + (k : ℝ) • τ)) z :=
          (hg'W.contDiffAt ((hU.union hW₀o).mem_nhds hkUW)).comp z
            (contDiffAt_id.add contDiffAt_const)
        have hsym : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ φ.symm (g' (z + (k : ℝ) • τ)) :=
          (contMDiffOn_extChartAt_symm x₀).contMDiffAt
            (hTo.mem_nhds (f1 _ (subset_closure hk)).1)
        exact (hsym.comp z hgd.contMDiffAt).congr_of_eventuallyEq (L1 z k hk)
      · replace h := not_exists.mp h
        have hzU : z ∈ U := by
          rcases hz with hzU | hz
          · exact hzU
          · obtain ⟨k', hk'⟩ := mem_iUnion.mp hz
            exact absurd hk'.2 (h k')
        exact (hFU.contMDiffAt (hU.mem_nhds hzU)).congr_of_eventuallyEq (L2 z h)
  · intro z hz
    by_cases h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N
    · obtain ⟨k, hk⟩ := h
      rw [hF'eq z k hk, f3 _ hk ((hZ (· ∈ P) hPper z k).mp hz), hFk]
    · exact hF'else z h
  · intro z hz
    exact (L2 z hz).eq_of_nhds
  · intro z
    by_cases h : ∃ k : ℤ, z + (k : ℝ) • τ ∈ closure N
    · obtain ⟨k, hk⟩ := h
      rw [hF'eq z k hk]
      exact (hZ (fun w => (w, φ.symm (g' (z + (k : ℝ) • τ))) ∈ 𝒪)
        (fun w => h𝒪per w _) z k).mpr (f1 _ hk).2
    · rw [hF'else z h]; exact hgraph z

omit [T2Space M] in
theorem exists_smooth_loop_approx {γ₀ : ℝ → M} (hγ : Continuous γ₀) (hper : Periodic γ₀ 1)
    {U P : Set ℝ} (hU : IsOpen U) (hUper : ∀ t, t ∈ U ↔ t + 1 ∈ U)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ₀ U) (hP : IsClosed P) (hPper : ∀ t, t ∈ P ↔ t + 1 ∈ P)
    (hPU : P ⊆ U) {O : Set (M × M)} (hO : IsOpen O) (hdiag : ∀ x, (x, x) ∈ O) :
    ∃ γ₁ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ₁ ∧ Periodic γ₁ 1 ∧ (∀ t ∈ P, γ₁ t = γ₀ t) ∧
      ∀ t, (γ₀ t, γ₁ t) ∈ O := by
  have hZper : ∀ S : Set ℝ, (∀ z, z ∈ S ↔ z + 1 ∈ S) → ∀ (k : ℤ) (z : ℝ), z ∈ S ↔ z + k ∈ S := by
    intro S hS k
    induction k using Int.induction_on with
    | zero => intro z; simp
    | succ i ih =>
      intro z
      rw [ih z, hS (z + (i : ℤ))]
      push_cast; ring_nf
    | pred i ih =>
      intro z
      rw [ih z, hS (z + ((-(i : ℤ) - 1 : ℤ) : ℝ))]
      push_cast; ring_nf
  obtain ⟨m, C, N, x, hCc, hNo, hCN, hNc, -, hNG, hNdiam, -, hKcov⟩ :=
    IsCompact.exists_finite_cover_compact_closure_subset (K := Icc (0 : ℝ) 1 \ U)
      (isCompact_Icc.diff hU) hγ (fun y => (chartAt H y).source)
      (fun y => ⟨(chartAt H y).open_source, mem_chart_source H y⟩)
      isOpen_univ (subset_univ _) (by norm_num : (0 : ℝ) < 1 / 2)
  set 𝒪₀ : Set (ℝ × M) := {q | (γ₀ q.1, q.2) ∈ O} ∩
    ⋂ j : Fin m, {q : ℝ × M | (∃ k : ℤ, q.1 + (k : ℝ) • (1 : ℝ) ∈ closure (N j)) →
      q.2 ∈ (chartAt H (x j)).source} with h𝒪₀def
  have h𝒪₀ : IsOpen 𝒪₀ := by
    refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun j => ?_)
    · exact hO.preimage ((hγ.comp continuous_fst).prodMk continuous_snd)
    · exact isOpen_setOf_forall_periodic_translate_mem (E := ℝ) (X := M) (τ := (1 : ℝ)) one_ne_zero (hNc j)
        (chartAt H (x j)).open_source
  have h𝒪₀per : ∀ z y, (z, y) ∈ 𝒪₀ ↔ (z + 1, y) ∈ 𝒪₀ := by
    intro z y
    simp only [h𝒪₀def, mem_inter_iff, mem_ofPred_eq, mem_iInter, smul_eq_mul, mul_one]
    rw [hper z]
    refine and_congr Iff.rfl (forall_congr' fun j => imp_congr ?_ Iff.rfl)
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k - 1, by push_cast; convert hk using 1; ring⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by push_cast; convert hk using 1; ring⟩
  have hγ₀𝒪 : ∀ z, (z, γ₀ z) ∈ 𝒪₀ := by
    intro z
    refine ⟨hdiag _, ?_⟩
    simp only [mem_iInter, mem_ofPred_eq]
    rintro j ⟨k, hk⟩
    have h1 : γ₀ (z + (k : ℝ) • (1 : ℝ)) = γ₀ z := by
      simpa [smul_eq_mul, mul_one] using hper.int_mul k z
    rw [← h1]
    exact hNG j ⟨_, hk, rfl⟩
  have key : ∀ j : ℕ, j ≤ m → ∃ γ : ℝ → M, Continuous γ ∧ (∀ z, γ (z + 1) = γ z) ∧
      (∃ W : Set ℝ, IsOpen W ∧ (∀ z, z ∈ W ↔ z + 1 ∈ W) ∧ U ⊆ W ∧
        (∀ i : Fin m, (i : ℕ) < j → C i ⊆ W) ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ W) ∧
      (∀ z ∈ P, γ z = γ₀ z) ∧ ∀ z, (z, γ z) ∈ 𝒪₀ := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨γ₀, hγ, hper, ⟨U, hU, hUper, subset_rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
        hsm⟩, fun z _ => rfl, hγ₀𝒪⟩
    | succ j ih =>
      intro hj
      obtain ⟨γ, hγc, hγper, ⟨W, hWo, hWper, hUW, hCW, hγW⟩, hγP, hγ𝒪⟩ := ih (by omega)
      set j' : Fin m := ⟨j, by omega⟩ with hj'
      have hdisj : ∀ k : ℤ, k ≠ 0 → ∀ z ∈ closure (N j'),
          z + (k : ℝ) • (1 : ℝ) ∉ closure (N j') := by
        intro k hk z hz hz'
        have h1 := hNdiam j' z hz _ hz'
        have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by
          have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
          exact_mod_cast this
        rw [smul_eq_mul, mul_one, sub_add_cancel_left, Real.norm_eq_abs, abs_neg] at h1
        linarith
      have hNx : γ '' closure (N j') ⊆ (chartAt H (x j')).source := by
        rintro _ ⟨z, hz, rfl⟩
        have := (hγ𝒪 z).2
        simp only [mem_iInter, mem_ofPred_eq] at this
        exact this j' ⟨0, by simpa using hz⟩
      obtain ⟨γ', hγ'c, hγ'per, ⟨W', hW'o, hW'per, hWW', hCW', hγ'W'⟩, hγ'P, -, hγ'𝒪⟩ :=
        exists_smooth_cell_step (I := I) (τ := (1 : ℝ)) hγc hγper hWo hWper hγW hP hPper
          (hPU.trans hUW) (hCc j') (hNo j') (hCN j') (hNc j') hdisj hNx h𝒪₀ h𝒪₀per hγ𝒪
      refine ⟨γ', hγ'c, hγ'per, ⟨W', hW'o, hW'per, hUW.trans hWW', fun i hi => ?_, hγ'W'⟩,
        fun z hz => (hγ'P z hz).trans (hγP z hz), hγ'𝒪⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact (hCW i hi).trans hWW'
      · have : i = j' := Fin.ext hi
        rw [this]; exact hCW'
  obtain ⟨γ₁, -, hγ₁per, ⟨W, -, hWper, hUW, hCW, hγ₁W⟩, hγ₁P, hγ₁𝒪⟩ := key m le_rfl
  have hWuniv : W = univ := by
    refine eq_univ_of_forall fun t => ?_
    have ht : t = Int.fract t + (⌊t⌋ : ℝ) := by rw [← Int.self_sub_floor]; ring
    rw [ht, ← hZper W hWper ⌊t⌋ (Int.fract t)]
    by_cases hfU : Int.fract t ∈ U
    · exact hUW hfU
    · have hK : Int.fract t ∈ Icc (0 : ℝ) 1 \ U :=
        ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hfU⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hKcov hK)
      exact hCW i i.isLt (interior_subset hi)
  refine ⟨γ₁, ?_, hγ₁per, hγ₁P, fun t => (hγ₁𝒪 t).1⟩
  rw [← contMDiffOn_univ, ← hWuniv]
  exact hγ₁W

omit [T2Space M] in
theorem exists_smooth_approx {F : ℝ → ℝ → M} (hF : Continuous (uncurry F))
    (hper : ∀ θ s, F (θ + 1) s = F θ s) {U P : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUper : ∀ θ s, (θ, s) ∈ U ↔ (θ + 1, s) ∈ U) (hFU : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry F) U)
    (hP : IsClosed P) (hPper : ∀ θ s, (θ, s) ∈ P ↔ (θ + 1, s) ∈ P) (hPU : P ⊆ U)
    (hPs : ∀ θ s, s ∉ Ioo (0 : ℝ) 1 → (θ, s) ∈ P)
    {O : Set (M × M)} (hO : IsOpen O) (hdiag : ∀ x, (x, x) ∈ O) :
    ∃ F' : ℝ → ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry F') ∧
      (∀ θ s, F' (θ + 1) s = F' θ s) ∧ (∀ θ s, (θ, s) ∈ P → F' θ s = F θ s) ∧
      ∀ θ s, (F θ s, F' θ s) ∈ O := by
  classical
  set τ : ℝ × ℝ := ((1 : ℝ), (0 : ℝ)) with hτdef
  have hτ : ∀ z : ℝ × ℝ, z + τ = (z.1 + 1, z.2) := by
    intro z; rw [hτdef]; ext <;> simp
  have hkτ : ∀ (z : ℝ × ℝ) (k : ℤ), z + (k : ℝ) • τ = (z.1 + k, z.2) := by
    intro z k; rw [hτdef]; ext <;> simp
  have hFper : ∀ z : ℝ × ℝ, uncurry F (z + τ) = uncurry F z := by
    intro z; rw [hτ z]; exact hper z.1 z.2
  have hsetZ : ∀ S : Set (ℝ × ℝ), (∀ z, z ∈ S ↔ z + τ ∈ S) →
      ∀ (z : ℝ × ℝ) (k : ℤ), z + (k : ℝ) • τ ∈ S ↔ z ∈ S := by
    intro S hS z k
    have hp : Function.Periodic (fun w : ℝ × ℝ => w ∈ S) τ :=
      fun w => propext (hS w).symm
    have := (hp.zsmul k) z
    rw [← Int.cast_smul_eq_zsmul ℝ] at this
    rw [this]
  have hfunZ : ∀ g : ℝ × ℝ → M, (∀ z, g (z + τ) = g z) →
      ∀ (z : ℝ × ℝ) (k : ℤ), g (z + (k : ℝ) • τ) = g z := by
    intro g hg z k
    have hp : Function.Periodic g τ := hg
    have := (hp.zsmul k) z
    rw [← Int.cast_smul_eq_zsmul ℝ] at this
    exact this
  obtain ⟨m, C, N, x, hCc, hNo, hCN, hNc, hNW, hNF, hNdiam, -, hKcov⟩ :=
    IsCompact.exists_finite_cover_compact_closure_subset (F := uncurry F)
      (K := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ U) (W := Pᶜ)
      ((isCompact_Icc.prod isCompact_Icc).diff hU) hF
      (fun y => (chartAt H y).source) (fun y => ⟨(chartAt H y).open_source, mem_chart_source H y⟩)
      hP.isOpen_compl (fun z hz => fun hzP => hz.2 (hPU hzP)) (δ := 1 / 2) (by norm_num)
  set 𝒪₀ : Set ((ℝ × ℝ) × M) := {q | (uncurry F q.1, q.2) ∈ O} ∩
    ⋂ j : Fin m, {q | (∃ k : ℤ, q.1 + (k : ℝ) • τ ∈ closure (N j)) →
      q.2 ∈ (chartAt H (x j)).source} with h𝒪₀def
  have h𝒪₀ : IsOpen 𝒪₀ := by
    refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun j => ?_)
    · exact hO.preimage ((hF.comp continuous_fst).prodMk continuous_snd)
    · exact isOpen_setOf_forall_periodic_translate_mem (by simp [hτdef]) (hNc j) (chartAt H (x j)).open_source
  have h𝒪₀per : ∀ z y, (z, y) ∈ 𝒪₀ ↔ (z + τ, y) ∈ 𝒪₀ := by
    intro z y
    simp only [h𝒪₀def, mem_inter_iff, mem_ofPred_eq, mem_iInter, hFper z]
    refine and_congr Iff.rfl (forall_congr' fun j => ?_)
    refine imp_congr_left ⟨fun ⟨k, hk⟩ => ⟨k - 1, ?_⟩, fun ⟨k, hk⟩ => ⟨k + 1, ?_⟩⟩
    · convert hk using 1; push_cast; rw [sub_smul, one_smul]; abel
    · convert hk using 1; push_cast; rw [add_smul, one_smul]; abel
  have hgraph₀ : ∀ z, (z, uncurry F z) ∈ 𝒪₀ := by
    intro z
    refine ⟨hdiag _, mem_iInter.2 fun j => ?_⟩
    rintro ⟨k, hk⟩
    have h1 := hNF j (mem_image_of_mem _ hk)
    rwa [hfunZ _ hFper z k] at h1
  have hind : ∀ j : ℕ, j ≤ m → ∃ G : ℝ × ℝ → M, Continuous G ∧ (∀ z, G (z + τ) = G z) ∧
      (∃ W : Set (ℝ × ℝ), IsOpen W ∧ (∀ z, z ∈ W ↔ z + τ ∈ W) ∧ U ⊆ W ∧
        (∀ i : Fin m, (i : ℕ) < j → C i ⊆ W) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G W) ∧
      (∀ z ∈ P, G z = uncurry F z) ∧ ∀ z, (z, G z) ∈ 𝒪₀ := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨uncurry F, hF, hFper, ⟨U, hU, fun z => ?_, subset_rfl, fun i hi => absurd hi
        (Nat.not_lt_zero _), hFU⟩, fun _ _ => rfl, hgraph₀⟩
      rw [hτ z]; exact hUper z.1 z.2
    | succ j ih =>
      intro hj
      obtain ⟨G, hGc, hGper, ⟨W, hWo, hWper, hUW, hCW, hGW⟩, hGP, hG𝒪⟩ := ih (by omega)
      set j' : Fin m := ⟨j, by omega⟩ with hj'
      have hdisj : ∀ k : ℤ, k ≠ 0 → ∀ z ∈ closure (N j'), z + (k : ℝ) • τ ∉ closure (N j') := by
        intro k hk z hz hz'
        have hd := hNdiam j' z hz _ hz'
        have h1 : ‖z - (z + (k : ℝ) • τ)‖ = ‖(k : ℝ) • τ‖ := by
          rw [sub_add_cancel_left, norm_neg]
        have h2 : (1 : ℝ) ≤ ‖(k : ℝ) • τ‖ := by
          refine le_trans ?_ (norm_fst_le _)
          have : ((k : ℝ) • τ).1 = (k : ℝ) := by simp [hτdef]
          rw [this, Real.norm_eq_abs, ← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hk
        linarith
      have hNx : G '' closure (N j') ⊆ (chartAt H (x j')).source := by
        rintro _ ⟨z, hz, rfl⟩
        have := mem_iInter.1 (hG𝒪 z).2 j'
        exact this ⟨0, by simpa using hz⟩
      obtain ⟨G', hG'c, hG'per, ⟨W', hW'o, hW'per, hWW', hCW', hG'W'⟩, hG'P, -, hG'𝒪⟩ :=
        exists_smooth_cell_step (I := I) hGc hGper hWo hWper hGW hP
          (fun z => by rw [hτ z]; exact hPper z.1 z.2) (hPU.trans hUW) (hCc j') (hNo j')
          (hCN j') (hNc j') hdisj hNx h𝒪₀ h𝒪₀per hG𝒪
      refine ⟨G', hG'c, hG'per, ⟨W', hW'o, hW'per, hUW.trans hWW', fun i hi => ?_, hG'W'⟩,
        fun z hz => (hG'P z hz).trans (hGP z hz), hG'𝒪⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact (hCW i hi).trans hWW'
      · have : i = j' := Fin.ext hi
        rw [this]; exact hCW'
  obtain ⟨G, hGc, hGper, ⟨W, hWo, hWper, hUW, hCW, hGW⟩, hGP, hG𝒪⟩ := hind m le_rfl
  have hWuniv : ∀ z, z ∈ W := by
    intro z
    by_cases hs : z.2 ∈ Ioo (0 : ℝ) 1
    · rw [← hsetZ W hWper z (-⌊z.1⌋)]
      set z' := z + ((-⌊z.1⌋ : ℤ) : ℝ) • τ with hz'
      have hz'1 : z' = (Int.fract z.1, z.2) := by
        rw [hz', hkτ]; simp [Int.fract, sub_eq_add_neg]
      by_cases hU' : z' ∈ U
      · exact hUW hU'
      · have hK : z' ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ U := by
          refine ⟨?_, hU'⟩
          rw [hz'1]
          exact ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨hs.1.le, hs.2.le⟩⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hKcov hK)
        exact hCW i i.2 (interior_subset hi)
    · exact hUW (hPU (hPs z.1 z.2 hs))
  refine ⟨curry G, ?_, fun θ s => ?_, fun θ s hθs => ?_, fun θ s => ?_⟩
  · rw [uncurry_curry]
    exact fun z => hGW.contMDiffAt (hWo.mem_nhds (hWuniv z))
  · have := hGper (θ, s)
    rw [hτ] at this
    exact this
  · exact hGP (θ, s) hθs
  · exact (hG𝒪 (θ, s)).1

theorem exists_smooth_level_loop (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    {c : ℝ} (hc : c ∈ Ioo a b) (hcU : ∀ x hx, ∀ y ∈ D.closedSmallBall x hx, f y ≠ c)
    {γ₀ : ℝ → M} (hγ : Continuous γ₀) (hper : Periodic γ₀ 1) (hlev : ∀ t, f (γ₀ t) = c)
    {U P : Set ℝ} (hU : IsOpen U) (hUper : ∀ t, t ∈ U ↔ t + 1 ∈ U)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ₀ U) (hP : IsClosed P) (hPper : ∀ t, t ∈ P ↔ t + 1 ∈ P)
    (hPU : P ⊆ U) {O : Set (M × M)} (hO : IsOpen O) (hdiag : ∀ x, (x, x) ∈ O) :
    ∃ γ₁ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ₁ ∧ Periodic γ₁ 1 ∧ (∀ t, f (γ₁ t) = c) ∧
      (∀ t ∈ P, γ₁ t = γ₀ t) ∧ ∀ t, (γ₀ t, γ₁ t) ∈ O := by
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  have hfc : Continuous f := hfs.continuous
  have hcI : c ∈ Icc a b := ⟨hc.1.le, hc.2.le⟩
  have hlevΩ : ∀ x, f x = c → x ∈ D.regularFlowDomain c := by
    intro x hx
    refine ⟨by rw [hx]; exact hc, fun s hs p hp hmem => ?_⟩
    rw [hx, sub_self, uIcc_self, mem_singleton_iff] at hs
    subst hs
    rw [GradientLikeStrip.flow_zero] at hmem
    exact hcU p hp x hmem hx
  set O' : Set (M × M) := {q | f q.1 ≠ c} ∪ {q | q.2 ∈ D.regularFlowDomain c ∧ (q.1, D.π c q.2) ∈ O} with hO'def
  have hO' : IsOpen O' := by
    refine IsOpen.union (isOpen_ne_fun (hfc.comp continuous_fst) continuous_const) ?_
    exact ((D.isOpen_regularFlowDomain hfc c).preimage continuous_snd).inter
      (hO.preimage (continuous_fst.prodMk ((D.continuous_π hfs c).comp continuous_snd)))
  have hdiag' : ∀ x, (x, x) ∈ O' := by
    intro x
    by_cases hx : f x = c
    · right
      exact ⟨hlevΩ x hx, by rw [GradientLikeStrip.π_eq_self_of_level hx]; exact hdiag x⟩
    · left
      exact hx
  obtain ⟨γ₁, hγ₁, hper₁, hP₁, hO₁⟩ :=
    exists_smooth_loop_approx (I := I) hγ hper hU hUper hsm hP hPper hPU hO' hdiag'
  have hmem : ∀ t, γ₁ t ∈ D.regularFlowDomain c ∧ (γ₀ t, D.π c (γ₁ t)) ∈ O := by
    intro t
    rcases hO₁ t with h | h
    · exact absurd (hlev t) h
    · exact h
  refine ⟨fun t => D.π c (γ₁ t), (D.contMDiff_π hfs c).comp hγ₁, fun t => ?_,
    fun t => GradientLikeStrip.f_π hfs hcI (hmem t).1, fun t ht => ?_, fun t => (hmem t).2⟩
  · simp only [hper₁ t]
  · simp only [hP₁ t ht, GradientLikeStrip.π_eq_self_of_level (hlev t)]

theorem exists_smooth_level_family (hf : MorseStrip I f a b)
    (D : GradientLikeStrip I f a b crit) {c : ℝ} (hc : c ∈ Ioo a b)
    (hcU : ∀ x hx, ∀ y ∈ D.closedSmallBall x hx, f y ≠ c) {F : ℝ → ℝ → M}
    (hF : Continuous (uncurry F)) (hper : ∀ θ s, F (θ + 1) s = F θ s)
    (hlev : ∀ θ s, f (F θ s) = c) {U P : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUper : ∀ θ s, (θ, s) ∈ U ↔ (θ + 1, s) ∈ U) (hFU : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry F) U)
    (hP : IsClosed P) (hPper : ∀ θ s, (θ, s) ∈ P ↔ (θ + 1, s) ∈ P) (hPU : P ⊆ U)
    (hPs : ∀ θ s, s ∉ Ioo (0 : ℝ) 1 → (θ, s) ∈ P)
    {O : Set (M × M)} (hO : IsOpen O) (hdiag : ∀ x, (x, x) ∈ O) :
    ∃ F' : ℝ → ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry F') ∧
      (∀ θ s, F' (θ + 1) s = F' θ s) ∧ (∀ θ s, f (F' θ s) = c) ∧
      (∀ θ s, (θ, s) ∈ P → F' θ s = F θ s) ∧ ∀ θ s, (F θ s, F' θ s) ∈ O := by
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  have hcI : c ∈ Icc a b := ⟨hc.1.le, hc.2.le⟩
  set O' : Set (M × M) :=
    {q | f q.1 ≠ c} ∪ {q | q.2 ∈ D.regularFlowDomain c ∧ (q.1, D.π c q.2) ∈ O} with hO'def
  have hO' : IsOpen O' := by
    refine IsOpen.union ?_ (IsOpen.inter ?_ ?_)
    · exact isOpen_ne_fun (hfs.continuous.comp continuous_fst) continuous_const
    · exact (D.isOpen_regularFlowDomain hfs.continuous c).preimage continuous_snd
    · exact hO.preimage (continuous_fst.prodMk ((D.continuous_π hfs c).comp continuous_snd))
  have hdiag' : ∀ x, (x, x) ∈ O' := by
    intro x
    by_cases hx : f x = c
    · right
      refine ⟨⟨by rw [hx]; exact hc, fun s hs p hp => ?_⟩, ?_⟩
      · rw [hx, sub_self, uIcc_self, mem_singleton_iff] at hs
        rw [hs, D.flow_zero]
        exact fun hmem => hcU p hp x hmem hx
      · change (x, D.π c x) ∈ O
        rw [GradientLikeStrip.π_eq_self_of_level hx]
        exact hdiag x
    · left
      exact hx
  obtain ⟨F', hF'sm, hF'per, hF'P, hF'O⟩ :=
    exists_smooth_approx hF hper hU hUper hFU hP hPper hPU hPs hO' hdiag'
  have hmem : ∀ θ s, F' θ s ∈ D.regularFlowDomain c ∧ (F θ s, D.π c (F' θ s)) ∈ O := by
    intro θ s
    rcases hF'O θ s with h | h
    · exact absurd (hlev θ s) h
    · exact h
  refine ⟨fun θ s => D.π c (F' θ s), ?_, ?_, ?_, ?_, ?_⟩
  · exact (D.contMDiff_π hfs c).comp hF'sm
  · intro θ s
    simp only [hF'per θ s]
  · intro θ s
    exact GradientLikeStrip.f_π hfs hcI (hmem θ s).1
  · intro θ s hθs
    simp only [hF'P θ s hθs]
    exact GradientLikeStrip.π_eq_self_of_level (hlev θ s)
  · intro θ s
    exact (hmem θ s).2

theorem exists_avoid_cell_step {G : ℝ × ℝ → M} (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G)
    (hper : ∀ z : ℝ × ℝ, G (z + ((1 : ℝ), (0 : ℝ))) = G z) {T : Set M} {d : ℕ}
    (hT : isThin I d T) (hd : d + 2 < n) {C N : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hN : IsOpen N) (hCN : C ⊆ N) (hNc : IsCompact (closure N))
    (hdisj : ∀ k : ℤ, k ≠ 0 → ∀ z ∈ closure N, z + ((k : ℝ), (0 : ℝ)) ∉ closure N)
    {x₀ : M} (hNx₀ : G '' closure N ⊆ (chartAt H x₀).source)
    {𝒪 : Set ((ℝ × ℝ) × M)} (h𝒪 : IsOpen 𝒪)
    (h𝒪per : ∀ z y, (z, y) ∈ 𝒪 ↔ (z + ((1 : ℝ), (0 : ℝ)), y) ∈ 𝒪)
    (hgraph : ∀ z, (z, G z) ∈ 𝒪) :
    ∃ G' : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G' ∧
      (∀ z, G' (z + ((1 : ℝ), (0 : ℝ))) = G' z) ∧
      (∀ z, (∀ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∉ N) → G' z = G z) ∧
      (∀ z, (z, G' z) ∈ 𝒪) ∧ ∀ z ∈ C, G' z ∉ T := by
  classical
  have _hT2 : T2Space M := inferInstance
  set φ := extChartAt I x₀ with hφ
  have hτk : ∀ k : ℤ, k • ((1 : ℝ), (0 : ℝ)) = ((k : ℝ), (0 : ℝ)) := by
    intro k; ext <;> simp
  have hGk : ∀ z (k : ℤ), G (z + ((k : ℝ), (0 : ℝ))) = G z := by
    intro z k
    have hP : Function.Periodic G ((1 : ℝ), (0 : ℝ)) := hper
    have := hP.zsmul k z
    rwa [hτk] at this
  have h𝒪k : ∀ z y (k : ℤ), (z + ((k : ℝ), (0 : ℝ)), y) ∈ 𝒪 ↔ (z, y) ∈ 𝒪 := by
    intro z y k
    have hP : Function.Periodic (fun z : ℝ × ℝ => {y : M | (z, y) ∈ 𝒪}) ((1 : ℝ), (0 : ℝ)) := by
      intro z; ext y; exact (h𝒪per z y).symm
    have := congrArg (fun s : Set M => y ∈ s) (hP.zsmul k z)
    simp only [hτk, Set.mem_ofPred_eq] at this
    exact Iff.of_eq this
  have hdisjN : ∀ z (j k : ℤ), z + ((j : ℝ), (0 : ℝ)) ∈ N → z + ((k : ℝ), (0 : ℝ)) ∈ N → j = k := by
    intro z j k hj hk
    by_contra hne
    have hne' : k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    apply hdisj (k - j) hne' (z + ((j : ℝ), (0 : ℝ))) (subset_closure hj)
    have : z + ((j : ℝ), (0 : ℝ)) + (((k - j : ℤ) : ℝ), (0 : ℝ)) = z + ((k : ℝ), (0 : ℝ)) := by
      ext <;> simp
    rw [this]; exact subset_closure hk
  have hsrc : ∀ z ∈ closure N, G z ∈ φ.source := by
    intro z hz; rw [hφ, extChartAt_source]; exact hNx₀ (mem_image_of_mem G hz)
  obtain ⟨V₁, hV₁o, hCV₁, hV₁N, -⟩ := exists_open_between_and_isCompact_closure hC hN hCN
  obtain ⟨b, hb0, hb1, hb01⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℝ × ℝ) (n := ⊤)
    hV₁o.isClosed_compl hC.isClosed (Set.disjoint_compl_left_iff_subset.mpr hCV₁)
  have hbsupp : tsupport b ⊆ N := by
    refine (closure_mono ?_).trans hV₁N
    intro z hz
    by_contra hzV
    exact hz (hb0 hzV)
  have hbK : IsCompact (tsupport b) :=
    hNc.of_isClosed_subset (isClosed_tsupport _) (hbsupp.trans subset_closure)
  have htube : ∀ᶠ w in 𝓝 (0 : Fin n → ℝ), ∀ z ∈ closure N,
      φ (G z) + w ∈ φ.target ∧ (z, φ.symm (φ (G z) + w)) ∈ 𝒪 := by
    refine hNc.eventually_forall_of_forall_eventually (fun z hz => ?_)
    have hs := hsrc z hz
    have hc1a : ContinuousAt (fun q : (Fin n → ℝ) × (ℝ × ℝ) => φ (G q.2)) (0, z) :=
      (continuousAt_extChartAt' hs).comp (f := fun q : (Fin n → ℝ) × (ℝ × ℝ) => G q.2)
        (hG.continuous.comp continuous_snd).continuousAt
    have hc1 : ContinuousAt (fun q : (Fin n → ℝ) × (ℝ × ℝ) => φ (G q.2) + q.1) (0, z) :=
      hc1a.add continuousAt_fst
    have hy : φ (G z) + 0 ∈ φ.target := by rw [add_zero]; exact φ.map_source hs
    have e1 : ∀ᶠ q in 𝓝 ((0 : Fin n → ℝ), z), φ (G q.2) + q.1 ∈ φ.target :=
      hc1.eventually_mem ((isOpen_extChartAt_target x₀).mem_nhds hy)
    have hc2 : ContinuousAt (fun q : (Fin n → ℝ) × (ℝ × ℝ) => (q.2, φ.symm (φ (G q.2) + q.1)))
        (0, z) :=
      continuousAt_snd.prodMk ((continuousAt_extChartAt_symm'' hy).comp
        (f := fun q : (Fin n → ℝ) × (ℝ × ℝ) => φ (G q.2) + q.1) hc1)
    have hval : ((z, φ.symm (φ (G z) + 0)) : (ℝ × ℝ) × M) ∈ 𝒪 := by
      rw [add_zero, φ.left_inv hs]; exact hgraph z
    have e2 := hc2.eventually_mem (h𝒪.mem_nhds hval)
    exact e1.and e2
  obtain ⟨ε, hε0, hε⟩ := Metric.eventually_nhds_iff.mp htube
  obtain ⟨ι, hι, U, g, hUo, hg, hTsub⟩ := hT
  have := hι
  let W : ι → Set ((Fin d → ℝ) × (ℝ × ℝ)) :=
    fun i => {p | p.1 ∈ U i ∧ g i p.1 ∈ φ.source ∧ G p.2 ∈ φ.source}
  let F : ι → (Fin d → ℝ) × (ℝ × ℝ) → (Fin n → ℝ) := fun i p => φ (g i p.1) - φ (G p.2)
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hFsm : ∀ i, ∀ p ∈ W i, ContDiffAt ℝ 1 (F i) p := by
    intro i p hp
    rw [← contMDiffAt_iff_contDiffAt]
    have h1 : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) I 1 (g i) p.1 :=
      (hg i).contMDiffAt ((hUo i).mem_nhds hp.1)
    have h2 : ContMDiffAt I 𝓘(ℝ, Fin n → ℝ) 1 φ (g i p.1) := by
      have := hp.2.1; rw [hφ, extChartAt_source] at this
      exact (contMDiffAt_extChartAt' (n := ∞) this).of_le h1le
    have h3 : ContMDiffAt I 𝓘(ℝ, Fin n → ℝ) 1 φ (G p.2) := by
      have := hp.2.2; rw [hφ, extChartAt_source] at this
      exact (contMDiffAt_extChartAt' (n := ∞) this).of_le h1le
    have hfst : ContMDiffAt 𝓘(ℝ, (Fin d → ℝ) × (ℝ × ℝ)) 𝓘(ℝ, Fin d → ℝ) 1
        (fun p : (Fin d → ℝ) × (ℝ × ℝ) => p.1) p := (contDiff_fst.contMDiff).contMDiffAt
    have hsnd : ContMDiffAt 𝓘(ℝ, (Fin d → ℝ) × (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) 1
        (fun p : (Fin d → ℝ) × (ℝ × ℝ) => p.2) p := (contDiff_snd.contMDiff).contMDiffAt
    have hGp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 G p.2 := (hG p.2).of_le h1le
    exact (h2.comp p (h1.comp p hfst)).sub (h3.comp p (hGp.comp p hsnd))
  have hFdim : ∀ i, dimH (F i '' W i) ≤ ((d + 2 : ℕ) : ENNReal) := by
    intro i
    calc dimH (F i '' W i) ≤ dimH (W i) := by
          refine dimH_image_le_of_locally_lipschitzOn (fun p hp => ?_)
          obtain ⟨K, t, ht, hL⟩ := (hFsm i p hp).exists_lipschitzOnWith
          exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
      _ ≤ dimH (univ : Set ((Fin d → ℝ) × (ℝ × ℝ))) := dimH_mono (subset_univ _)
      _ = ((d + 2 : ℕ) : ENNReal) := by
          rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, Module.finrank_fin_fun,
            Module.finrank_prod, Module.finrank_self]
  have hBlt : dimH (⋃ i, F i '' W i) < (Module.finrank ℝ (Fin n → ℝ) : ENNReal) := by
    rw [dimH_iUnion, Module.finrank_fin_fun]
    refine lt_of_le_of_lt (iSup_le hFdim) ?_
    exact_mod_cast hd
  obtain ⟨v, hvB, hv⟩ := (dense_compl_of_dimH_lt_finrank hBlt).exists_mem_open
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hε0⟩
  have hvε : ‖v‖ < ε := by simpa using hv
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ × ℝ → ℝ, β = fun z => ∑ᶠ k : ℤ, b (z + ((k : ℝ), (0 : ℝ))) :=
    ⟨_, rfl⟩
  have hβ : ∀ z (k : ℤ), z + ((k : ℝ), (0 : ℝ)) ∈ N → β z = b (z + ((k : ℝ), (0 : ℝ))) := by
    intro z k hk
    rw [hβdef]
    refine finsum_eq_single _ k (fun j hj => ?_)
    by_contra hne
    exact hj (hdisjN z j k (hbsupp (subset_tsupport _ hne)) hk)
  have hβnorm : ∀ z (k : ℤ), z + ((k : ℝ), (0 : ℝ)) ∈ N → ‖β z • v‖ < ε := by
    intro z k hk
    rw [norm_smul, hβ z k hk, Real.norm_eq_abs, abs_of_nonneg (hb01 _).1]
    calc b (z + ((k : ℝ), (0 : ℝ))) * ‖v‖ ≤ 1 * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hb01 _).2 (norm_nonneg _)
      _ < ε := by rw [one_mul]; exact hvε
  obtain ⟨G', hG'def⟩ : ∃ G' : ℝ × ℝ → M, G' = fun z =>
      if (∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ N) then φ.symm (φ (G z) + β z • v) else G z :=
    ⟨_, rfl⟩
  have hAo : IsOpen {w : ℝ × ℝ | ∀ k : ℤ, w + ((k : ℝ), (0 : ℝ)) ∉ tsupport b} := by
    have h := isOpen_setOf_forall_periodic_translate_mem (X := Unit) (τ := ((1 : ℝ), (0 : ℝ))) (by simp) hbK
      (isOpen_empty (X := Unit))
    have h2 := h.preimage (continuous_id.prodMk continuous_const :
      Continuous fun w : ℝ × ℝ => (w, ()))
    convert h2 using 1
    ext w
    simp [Prod.smul_mk]
  refine ⟨G', fun z => ?_, fun z => ?_, fun z hz => ?_, fun z => ?_, fun z hz => ?_⟩
  · by_cases h : ∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ N
    · obtain ⟨k, hk⟩ := h
      have hzs : G z ∈ φ.source := by rw [← hGk z k]; exact hsrc _ (subset_closure hk)
      have hy : φ (G z) + b (z + ((k : ℝ), (0 : ℝ))) • v ∈ φ.target := by
        have := (hε (by rw [dist_zero_right]; exact hβnorm z k hk) _ (subset_closure hk)).1
        rwa [hGk, hβ z k hk] at this
      have hev : G' =ᶠ[𝓝 z] fun w => φ.symm (φ (G w) + b (w + ((k : ℝ), (0 : ℝ))) • v) := by
        have hopen : IsOpen {w : ℝ × ℝ | w + ((k : ℝ), (0 : ℝ)) ∈ N} :=
          hN.preimage (continuous_id.add continuous_const)
        filter_upwards [hopen.mem_nhds hk] with w hw
        rw [hG'def]
        simp only
        rw [ite_eq_left ⟨k, hw⟩, hβ w k hw]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      have hin : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
          (fun w => φ (G w) + b (w + ((k : ℝ), (0 : ℝ))) • v) z := by
        have hφG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (fun w => φ (G w)) z := by
          have hz' := hzs; rw [hφ, extChartAt_source] at hz'
          exact (contMDiffAt_extChartAt' (n := ∞) hz').comp z (hG z)
        have hbt : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
            (fun w => b (w + ((k : ℝ), (0 : ℝ)))) z :=
          (b.contMDiff.comp ((contDiff_id.add contDiff_const).contMDiff)).contMDiffAt
        exact hφG.add (hbt.smul contMDiffAt_const)
      exact ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hy)).comp z hin
    · have hzA : z ∈ {w : ℝ × ℝ | ∀ k : ℤ, w + ((k : ℝ), (0 : ℝ)) ∉ tsupport b} :=
        fun k hk => h ⟨k, hbsupp hk⟩
      have hev : G' =ᶠ[𝓝 z] G := by
        filter_upwards [hAo.mem_nhds hzA] with w hw
        rw [hG'def]
        simp only
        split_ifs with hw'
        · obtain ⟨k, hk⟩ := hw'
          rw [hβ w k hk, image_eq_zero_of_notMem_tsupport (hw k), zero_smul, add_zero,
            φ.left_inv]
          rw [← hGk w k]; exact hsrc _ (subset_closure hk)
        · rfl
      exact (hG z).congr_of_eventuallyEq hev
  · rw [hG'def]
    simp only
    by_cases h : ∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ N
    · obtain ⟨k, hk⟩ := h
      have heq : z + ((1 : ℝ), (0 : ℝ)) + (((k - 1 : ℤ) : ℝ), (0 : ℝ)) =
          z + ((k : ℝ), (0 : ℝ)) := by
        ext <;> simp
      have hk' : z + ((1 : ℝ), (0 : ℝ)) + (((k - 1 : ℤ) : ℝ), (0 : ℝ)) ∈ N := by
        rw [heq]; exact hk
      rw [ite_eq_left ⟨_, hk'⟩, ite_eq_left ⟨k, hk⟩, hβ _ _ hk', hβ _ _ hk, heq, hper]
    · have h' : ¬ ∃ k : ℤ, z + ((1 : ℝ), (0 : ℝ)) + ((k : ℝ), (0 : ℝ)) ∈ N := by
        rintro ⟨k, hk⟩
        refine h ⟨k + 1, ?_⟩
        have heq : z + ((1 : ℝ), (0 : ℝ)) + ((k : ℝ), (0 : ℝ)) =
            z + ((((k + 1 : ℤ)) : ℝ), (0 : ℝ)) := by
          ext <;> simp; ring
        rwa [heq] at hk
      rw [ite_eq_right h, ite_eq_right h', hper]
  · rw [hG'def]
    simp only
    rw [ite_eq_right (fun ⟨k, hk⟩ => hz k hk)]
  · rw [hG'def]
    simp only
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      have := (hε (by rw [dist_zero_right]; exact hβnorm z k hk) _ (subset_closure hk)).2
      rw [hGk, h𝒪k] at this
      exact this
    · exact hgraph z
  · have hz0 : z + (((0 : ℤ) : ℝ), (0 : ℝ)) ∈ N := by
      rw [Int.cast_zero, Prod.mk_zero_zero, add_zero]; exact hCN hz
    rw [hG'def]
    simp only
    rw [ite_eq_left ⟨0, hz0⟩, hβ z 0 hz0]
    have hb1z : b (z + (((0 : ℤ) : ℝ), (0 : ℝ))) = 1 := by
      rw [Int.cast_zero, Prod.mk_zero_zero, add_zero]; exact hb1 hz
    rw [hb1z, one_smul]
    intro hmem
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hTsub hmem)
    obtain ⟨u, hu, hgu⟩ := hi
    have hzN : z ∈ closure N := subset_closure (hCN hz)
    have hy : φ (G z) + v ∈ φ.target :=
      (hε (by rw [dist_zero_right]; exact hvε) z hzN).1
    have hgus : g i u ∈ φ.source := by rw [hgu]; exact φ.map_target hy
    have hφg : φ (g i u) = φ (G z) + v := by rw [hgu]; exact φ.right_inv hy
    apply hvB
    refine mem_iUnion.mpr ⟨i, (u, z), ⟨hu, hgus, hsrc z hzN⟩, ?_⟩
    change φ (g i u) - φ (G z) = v
    rw [hφg]; abel

theorem exists_avoid_thin {G : ℝ → ℝ → M} (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry G))
    (hper : ∀ θ s, G (θ + 1) s = G θ s) {T : Set M} (hTc : IsClosed T) {d : ℕ}
    (hT : isThin I d T) (hd : d + 2 < n) {P : Set (ℝ × ℝ)} (hP : IsClosed P)
    (hPper : ∀ θ s, (θ, s) ∈ P ↔ (θ + 1, s) ∈ P) (hPs : ∀ θ s, s ∉ Ioo (0 : ℝ) 1 → (θ, s) ∈ P)
    (hPT : ∀ θ s, (θ, s) ∈ P → G θ s ∉ T)
    {O : Set (M × M)} (hO : IsOpen O) (hdiag : ∀ x, (x, x) ∈ O) :
    ∃ G' : ℝ → ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry G') ∧
      (∀ θ s, G' (θ + 1) s = G' θ s) ∧ (∀ θ s, (θ, s) ∈ P → G' θ s = G θ s) ∧
      (∀ θ s, G' θ s ∉ T) ∧ ∀ θ s, (G θ s, G' θ s) ∈ O := by
  have hadd : ∀ (z : ℝ × ℝ) (a b : ℝ), z + (a, (0 : ℝ)) + (b, (0 : ℝ)) = z + (a + b, (0 : ℝ)) := by
    intro z a b
    ext <;> simp [add_assoc]
  have hshift : ∀ (S : Set (ℝ × ℝ)) (z : ℝ × ℝ),
      (∃ k : ℤ, z + ((1 : ℝ), (0 : ℝ)) + ((k : ℝ), (0 : ℝ)) ∈ S) ↔
        (∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ S) := by
    intro S z
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [hadd] at hk
      convert hk using 3
      push_cast
      ring
    · rintro ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      rw [hadd]
      convert hk using 3
      push_cast
      ring
  have hperZ : ∀ (p : ℝ × ℝ → Prop), (∀ z, p (z + ((1 : ℝ), (0 : ℝ))) ↔ p z) →
      ∀ (k : ℤ) (z : ℝ × ℝ), p (z + ((k : ℝ), (0 : ℝ))) ↔ p z := by
    intro p hp k
    refine Int.induction_on (motive := fun k : ℤ => ∀ z, p (z + ((k : ℝ), (0 : ℝ))) ↔ p z)
      k ?_ ?_ ?_
    · intro z
      simp only [Int.cast_zero, Prod.mk_zero_zero, add_zero]
    · intro i ih z
      have h1 := hadd z (i : ℝ) 1
      have ih' := ih z
      push_cast at ih' ⊢
      rw [← h1, hp, ih']
    · intro i ih z
      have h1 := hadd z (((-(i : ℤ) - 1 : ℤ)) : ℝ) 1
      rw [← hp, h1]
      have h2 : ((((-(i : ℤ) - 1 : ℤ)) : ℝ) + 1) = (((-(i : ℤ) : ℤ)) : ℝ) := by
        push_cast
        ring
      rw [h2]
      exact ih z
  have hfunZ : ∀ (g : ℝ × ℝ → M), (∀ z, g (z + ((1 : ℝ), (0 : ℝ))) = g z) →
      ∀ (k : ℤ) (z : ℝ × ℝ), g (z + ((k : ℝ), (0 : ℝ))) = g z := by
    intro g hg k z
    exact (hperZ (fun w => g w = g z) (fun w => by simp only [hg]) k z).2 rfl
  have hGc : Continuous (uncurry G) := hG.continuous
  have hGper1 : ∀ z : ℝ × ℝ, uncurry G (z + ((1 : ℝ), (0 : ℝ))) = uncurry G z := by
    rintro ⟨θ, s⟩
    simp [hper]
  have hP1 : ∀ z : ℝ × ℝ, z + ((1 : ℝ), (0 : ℝ)) ∈ P ↔ z ∈ P := by
    rintro ⟨θ, s⟩
    simp only [Prod.mk_add_mk, add_zero]
    exact (hPper θ s).symm
  have hPZ := hperZ (fun z => z ∈ P) hP1
  have hτ : ((1 : ℝ), (0 : ℝ)) ≠ 0 := fun h => by simpa using congrArg Prod.fst h
  have hsm : ∀ k : ℤ, (k : ℝ) • ((1 : ℝ), (0 : ℝ)) = ((k : ℝ), (0 : ℝ)) := by
    intro k
    ext <;> simp
  have hG0b : ∀ (K : Set (ℝ × ℝ)) (V : Set M), IsCompact K → IsOpen V →
      IsOpen {q : (ℝ × ℝ) × M | (∃ k : ℤ, q.1 + ((k : ℝ), (0 : ℝ)) ∈ K) → q.2 ∈ V} := by
    intro K V hK hV
    have := isOpen_setOf_forall_periodic_translate_mem (X := M) hτ hK hV
    simpa only [hsm] using this
  set K : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ uncurry G ⁻¹' T with hKdef
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right (hTc.preimage hGc)
  have hKP : K ⊆ Pᶜ := by
    rintro ⟨θ, s⟩ ⟨-, hz⟩ hzP
    exact hPT θ s hzP hz
  obtain ⟨m, C, N, x, hCc, hNo, hCN, hNc, hNW, hNG, hNdiam, -, hKcov⟩ :=
    IsCompact.exists_finite_cover_compact_closure_subset (F := uncurry G)
      hKc hGc (fun y => (chartAt H y).source)
      (fun y => ⟨(chartAt H y).open_source, mem_chart_source H y⟩) hP.isOpen_compl hKP
      (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨S1, hS1o, hS1⟩ : ∃ S : Set ((ℝ × ℝ) × M), IsOpen S ∧
      ∀ z y, (z, y) ∈ S ↔ (uncurry G z, y) ∈ O :=
    ⟨{q | (uncurry G q.1, q.2) ∈ O},
      hO.preimage ((hGc.comp continuous_fst).prodMk continuous_snd), fun _ _ => Iff.rfl⟩
  obtain ⟨S2, hS2o, hS2⟩ : ∃ S : Set ((ℝ × ℝ) × M), IsOpen S ∧
      ∀ z y, (z, y) ∈ S ↔
        (y ∈ T → ∃ (i : Fin m) (k : ℤ), z + ((k : ℝ), (0 : ℝ)) ∈ interior (C i)) := by
    refine ⟨(Prod.snd ⁻¹' Tᶜ) ∪ (Prod.fst ⁻¹'
      (⋃ (i : Fin m), ⋃ (k : ℤ), (fun z : ℝ × ℝ => z + ((k : ℝ), (0 : ℝ))) ⁻¹' interior (C i))),
      ?_, ?_⟩
    · refine (hTc.isOpen_compl.preimage continuous_snd).union ((isOpen_iUnion fun i =>
        isOpen_iUnion fun k => ?_).preimage continuous_fst)
      exact isOpen_interior.preimage (continuous_id.add continuous_const)
    · intro z y
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion]
      tauto
  obtain ⟨S3, hS3o, hS3⟩ : ∃ S : Set ((ℝ × ℝ) × M), IsOpen S ∧
      ∀ z y, (z, y) ∈ S ↔ ∀ i : Fin m,
        (∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ closure (N i)) → y ∈ (chartAt H (x i)).source := by
    refine ⟨⋂ i : Fin m, {q : (ℝ × ℝ) × M |
      (∃ k : ℤ, q.1 + ((k : ℝ), (0 : ℝ)) ∈ closure (N i)) → q.2 ∈ (chartAt H (x i)).source},
      isOpen_iInter_of_finite fun i => hG0b _ _ (hNc i) (chartAt H (x i)).open_source, ?_⟩
    intro z y
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  obtain ⟨S4, hS4o, hS4⟩ : ∃ S : ℕ → Set ((ℝ × ℝ) × M), (∀ j, IsOpen (S j)) ∧
      ∀ j z y, (z, y) ∈ S j ↔ ∀ i : Fin m, i.val < j →
        (∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ C i) → y ∉ T := by
    refine ⟨fun j => ⋂ i : Fin m, {q : (ℝ × ℝ) × M | i.val < j →
      (∃ k : ℤ, q.1 + ((k : ℝ), (0 : ℝ)) ∈ C i) → q.2 ∈ Tᶜ}, fun j => ?_, ?_⟩
    · refine isOpen_iInter_of_finite fun i => ?_
      by_cases hij : i.val < j
      · simp only [hij, true_imp_iff]
        exact hG0b _ _ (hCc i) hTc.isOpen_compl
      · simp only [hij, false_imp_iff, Set.ofPred_true]
        exact isOpen_univ
    · intro j z y
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff]
  set 𝒪 : ℕ → Set ((ℝ × ℝ) × M) := fun j => S1 ∩ (S2 ∩ (S3 ∩ S4 j)) with h𝒪def
  have h𝒪 : ∀ j z y, (z, y) ∈ 𝒪 j ↔ ((uncurry G z, y) ∈ O ∧
      (y ∈ T → ∃ (i : Fin m) (k : ℤ), z + ((k : ℝ), (0 : ℝ)) ∈ interior (C i)) ∧
      (∀ i : Fin m,
        (∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ closure (N i)) → y ∈ (chartAt H (x i)).source) ∧
      ∀ i : Fin m, i.val < j → (∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ C i) → y ∉ T) := by
    intro j z y
    simp only [h𝒪def, Set.mem_inter_iff, hS1, hS2, hS3, hS4]
  have h𝒪open : ∀ j, IsOpen (𝒪 j) := fun j =>
    hS1o.inter (hS2o.inter (hS3o.inter (hS4o j)))
  have h𝒪per : ∀ j z y, (z, y) ∈ 𝒪 j ↔ (z + ((1 : ℝ), (0 : ℝ)), y) ∈ 𝒪 j := by
    intro j z y
    rw [h𝒪, h𝒪]
    simp only [hGper1, hshift]
  have key : ∀ j ≤ m, ∃ g : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g ∧
      (∀ z, g (z + ((1 : ℝ), (0 : ℝ))) = g z) ∧ (∀ z ∈ P, g z = uncurry G z) ∧
      ∀ z, (z, g z) ∈ 𝒪 j := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨uncurry G, hG, hGper1, fun _ _ => rfl, fun z => ?_⟩
      rw [h𝒪]
      refine ⟨hdiag _, ?_, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      · intro hzT
        obtain ⟨θ, s⟩ := z
        have hs : s ∈ Ioo (0 : ℝ) 1 := by
          by_contra hs
          exact hPT θ s (hPs θ s hs) hzT
        have hmem : (θ, s) + (((-⌊θ⌋ : ℤ) : ℝ), (0 : ℝ)) ∈ K := by
          have he : (θ, s) + (((-⌊θ⌋ : ℤ) : ℝ), (0 : ℝ)) = (Int.fract θ, s) := by
            rw [← Int.self_sub_floor]
            ext <;> simp [sub_eq_add_neg]
          refine ⟨?_, ?_⟩
          · rw [he]
            exact ⟨⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩, ⟨hs.1.le, hs.2.le⟩⟩
          · change uncurry G _ ∈ T
            rw [hfunZ _ hGper1]
            exact hzT
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hKcov hmem)
        exact ⟨i, -⌊θ⌋, hi⟩
      · rintro i ⟨k, hk⟩
        rw [← hfunZ _ hGper1 k z]
        exact hNG i ⟨_, hk, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨g, hgs, hgper, hgP, hg𝒪⟩ := ih (by omega)
      set i : Fin m := ⟨j, by omega⟩ with hidef
      have hdisj : ∀ k : ℤ, k ≠ 0 → ∀ z ∈ closure (N i),
          z + ((k : ℝ), (0 : ℝ)) ∉ closure (N i) := by
        intro k hk z hz hz'
        have h1 := hNdiam i z hz _ hz'
        have h2 : ‖z - (z + ((k : ℝ), (0 : ℝ)))‖ = |(k : ℝ)| := by
          rw [sub_add_cancel_left, norm_neg, Prod.norm_mk]
          simp
        have h3 : (1 : ℝ) ≤ |(k : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hk
        linarith
      have hNx : g '' closure (N i) ⊆ (chartAt H (x i)).source := by
        rintro _ ⟨w, hw, rfl⟩
        exact ((h𝒪 j w (g w)).1 (hg𝒪 w)).2.2.1 i ⟨0, by rw [Int.cast_zero, Prod.mk_zero_zero, add_zero]; exact hw⟩
      obtain ⟨g', hg's, hg'per, hg'fix, hg'𝒪, hg'C⟩ :=
        exists_avoid_cell_step hgs hgper hT hd (hCc i) (hNo i) (hCN i) (hNc i) hdisj hNx
          (h𝒪open j) (h𝒪per j) hg𝒪
      refine ⟨g', hg's, hg'per, ?_, ?_⟩
      · intro z hz
        rw [hg'fix z ?_]
        · exact hgP z hz
        · intro k hk
          exact hNW i (subset_closure hk) ((hPZ k z).2 hz)
      · intro z
        obtain ⟨h1, h2, h3, h4⟩ := (h𝒪 j z (g' z)).1 (hg'𝒪 z)
        rw [h𝒪]
        refine ⟨h1, h2, h3, fun i' hi' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | heq
        · exact h4 i' hlt
        · have hii : i' = i := Fin.ext heq
          rintro ⟨k, hk⟩
          rw [hii] at hk
          rw [← hfunZ _ hg'per k z]
          exact hg'C _ hk
  obtain ⟨g, hgs, hgper, hgP, hg𝒪⟩ := key m le_rfl
  refine ⟨fun θ s => g (θ, s), hgs, ?_, fun θ s h => hgP _ h, ?_, ?_⟩
  · intro θ s
    have := hgper (θ, s)
    simpa only [Prod.mk_add_mk, add_zero] using this
  · intro θ s hT'
    obtain ⟨-, h2, -, h4⟩ := (h𝒪 m (θ, s) (g (θ, s))).1 (hg𝒪 (θ, s))
    obtain ⟨i, k, hk⟩ := h2 hT'
    exact h4 i i.isLt ⟨k, interior_subset hk⟩ hT'
  · intro θ s
    exact ((h𝒪 m (θ, s) (g (θ, s))).1 (hg𝒪 (θ, s))).1

theorem dimH_bad_params_lt (h5 : 5 ≤ n) (i₀ : Fin n) {Y A : Set (ℝ × ℝ)} (hY : IsOpen Y)
    (hA : IsOpen A) (hAY : A ⊆ Y) {G₀ : ℝ × ℝ → (Fin n → ℝ)} (hG₀ : ContDiffOn ℝ ∞ G₀ Y)
    {β τ : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hτ : ContDiff ℝ ∞ τ) (hβA : EqOn β 1 A)
    (hτA : ∀ z ∈ A, deriv (fun θ => τ (θ, z.2)) z.1 ≠ 0)
    (hτinj : ∀ z ∈ A, ∀ z' ∈ Y, z'.2 = z.2 → β z' = 1 → τ z' = τ z →
      ∃ k : ℤ, z'.1 = z.1 + k) :
    dimH ({w : (Fin n → ℝ) × (Fin n → ℝ) | ∃ z ∈ A,
        deriv (fun θ => G₀ (θ, z.2) + β (θ, z.2) • ((w.1 - w.1 i₀ • Pi.single i₀ (1 : ℝ)) +
          τ (θ, z.2) • (w.2 - w.2 i₀ • Pi.single i₀ (1 : ℝ)))) z.1 = 0} ∪
      {w : (Fin n → ℝ) × (Fin n → ℝ) | ∃ z ∈ A, ∃ z' ∈ Y, z'.2 = z.2 ∧
        (∀ k : ℤ, z'.1 ≠ z.1 + k) ∧
        G₀ z + β z • ((w.1 - w.1 i₀ • Pi.single i₀ (1 : ℝ)) +
            τ z • (w.2 - w.2 i₀ • Pi.single i₀ (1 : ℝ))) =
          G₀ z' + β z' • ((w.1 - w.1 i₀ • Pi.single i₀ (1 : ℝ)) +
            τ z' • (w.2 - w.2 i₀ • Pi.single i₀ (1 : ℝ)))}) <
      Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
  DifferentialGeometry.Topology.Morse.dimH_bad_params_lt h5 i₀ hY hA hAY hG₀ hβ hτ hβA hτA hτinj

theorem exists_embedded_cell_step (h5 : 5 ≤ n) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {h : ℝ → ℝ → M} (hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry h))
    (hper : ∀ θ s, h (θ + 1) s = h θ s) (hlev : ∀ θ s, f (h θ s) = c)
    {Q : Set (ℝ × ℝ)} (hQ : IsClosed Q) (hQper : ∀ θ s, (θ, s) ∈ Q ↔ (θ + 1, s) ∈ Q)
    (hQb : IsCompact (Q ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hemb : isEmbeddedOn I h Q)
    (ψ : OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin n)
    (hψ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ ψ.source)
    (hψs : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm ψ.target)
    (hψf : ∀ y ∈ ψ.source, f (ψ y) = c + y i₀)
    {C N : Set (ℝ × ℝ)} (hC : IsCompact C) (hN : IsOpen N) (hCN : C ⊆ N)
    (hNc : IsCompact (closure N))
    (hNθ : ∀ z ∈ closure N, ∀ z' ∈ closure N, |z.1 - z'.1| < 1 / 2)
    (hNψ : ∀ z ∈ closure N, h z.1 z.2 ∈ ψ.target)
    {𝒪 : Set ((ℝ × ℝ) × M)} (h𝒪 : IsOpen 𝒪)
    (h𝒪per : ∀ z y, (z, y) ∈ 𝒪 ↔ (z + ((1 : ℝ), (0 : ℝ)), y) ∈ 𝒪)
    (hgraph : ∀ z : ℝ × ℝ, (z, h z.1 z.2) ∈ 𝒪) :
    ∃ h' : ℝ → ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry h') ∧
      (∀ θ s, h' (θ + 1) s = h' θ s) ∧ (∀ θ s, f (h' θ s) = c) ∧
      (∀ z : ℝ × ℝ, (∀ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∉ N) → h' z.1 z.2 = h z.1 z.2) ∧
      (∀ z : ℝ × ℝ, (z, h' z.1 z.2) ∈ 𝒪) ∧
      isEmbeddedOn I h' (Q ∪ {z | ∃ k : ℤ, z + ((k : ℝ), (0 : ℝ)) ∈ C}) :=
  DifferentialGeometry.Topology.Morse.exists_embedded_cell_step h5 hf hsm hper hlev hQ hQper hQb hemb ψ i₀ hψ hψs hψf hC hN hCN hNc hNθ hNψ h𝒪 h𝒪per hgraph

theorem exists_embedded_slices (h5 : 5 ≤ n) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    (hreg : ∀ x, f x = c → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {h : ℝ → ℝ → M}
    (hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry h)) (hper : ∀ θ s, h (θ + 1) s = h θ s)
    (hlev : ∀ θ s, f (h θ s) = c) {U P : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUper : ∀ θ s, (θ, s) ∈ U ↔ (θ + 1, s) ∈ U) (hP : IsClosed P)
    (hPper : ∀ θ s, (θ, s) ∈ P ↔ (θ + 1, s) ∈ P) (hPU : P ⊆ U)
    (himm : ∀ z ∈ U, mfderiv 𝓘(ℝ, ℝ) I (fun θ => h θ z.2) z.1 (1 : ℝ) ≠ 0)
    (hinj : ∀ θ θ' s, (θ, s) ∈ U → (θ', s) ∈ U → h θ s = h θ' s → ∃ k : ℤ, θ' = θ + k)
    {O : Set (M × M)} (hO : IsOpen O) (hdiag : ∀ x, (x, x) ∈ O) :
    ∃ h' : ℝ → ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry h') ∧
      (∀ θ s, h' (θ + 1) s = h' θ s) ∧ (∀ θ s, f (h' θ s) = c) ∧
      (∀ θ s, (θ, s) ∈ P → h' θ s = h θ s) ∧ (∀ θ s, (h θ s, h' θ s) ∈ O) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, isEmbeddedSlice I h' s :=
  DifferentialGeometry.Topology.Morse.exists_embedded_level_slices h5 hf hreg hsm hper hlev hU hUper hP hPper hPU himm hinj hO hdiag

end Engines

end

end IndexOnePartner

end DifferentialGeometry.Topology
