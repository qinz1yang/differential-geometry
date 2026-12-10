module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import DifferentialGeometry.Topology.Morse.Attachment.ModelCell
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

set_option autoImplicit false

open Set Filter
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

def frameExtends {k N : ℕ} (F : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N)) :
    Prop :=
  ∃ G : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N),
    ContinuousOn G (Metric.closedBall 0 1) ∧
    (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, LinearIndependent ℝ (G z)) ∧
    ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, G z = F z

theorem frameExtends_of_homotopy {k N : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N))
    (hH : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => H p.1 p.2)
      (Icc 0 1 ×ˢ Metric.sphere 0 1))
    (hind : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      LinearIndependent ℝ (H t z))
    (h0 : frameExtends (H 0)) (F : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N))
    (h1 : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, H 1 z = F z) : frameExtends F := by
  obtain ⟨G₀, hG₀c, hG₀i, hG₀b⟩ := h0
  refine ⟨fun z => if ‖z‖ ≤ 1 / 2 then G₀ ((2 : ℝ) • z) else H (2 * ‖z‖ - 1) (‖z‖⁻¹ • z),
    ?_, ?_, ?_⟩
  · have hfr : frontier {a : EuclideanSpace ℝ (Fin 2) | ‖a‖ ≤ 1 / 2} ⊆
        {a | ‖a‖ = 1 / 2} :=
      frontier_le_subset_eq continuous_norm continuous_const
    have hcl1 : closure {a : EuclideanSpace ℝ (Fin 2) | ‖a‖ ≤ 1 / 2} ⊆
        {a | ‖a‖ ≤ 1 / 2} :=
      (isClosed_le continuous_norm continuous_const).closure_subset
    have hcl2 : closure {a : EuclideanSpace ℝ (Fin 2) | ¬ ‖a‖ ≤ 1 / 2} ⊆
        {a | 1 / 2 ≤ ‖a‖} := by
      have : {a : EuclideanSpace ℝ (Fin 2) | ¬ ‖a‖ ≤ 1 / 2} = {a | 1 / 2 < ‖a‖} := by
        ext a; simp [not_le]
      rw [this]
      exact closure_lt_subset_le continuous_const continuous_norm
    apply ContinuousOn.if
    · intro a ha
      have hn : ‖a‖ = 1 / 2 := hfr ha.2
      have hs : (2 : ℝ) • a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, hn]; norm_num
      rw [hG₀b _ hs, hn]
      have : (1 / 2 : ℝ)⁻¹ • a = (2 : ℝ) • a := by norm_num
      rw [this]
      norm_num
    · have h2 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) => (2 : ℝ) • z)
          (Metric.closedBall 0 1 ∩ closure {a | ‖a‖ ≤ 1 / 2}) :=
        (continuous_id.const_smul (2 : ℝ)).continuousOn
      refine hG₀c.comp h2 ?_
      intro a ha
      have hn : ‖a‖ ≤ 1 / 2 := hcl1 ha.2
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
      norm_num
      linarith
    · have hmaps : MapsTo
          (fun z : EuclideanSpace ℝ (Fin 2) => ((2 * ‖z‖ - 1 : ℝ), ‖z‖⁻¹ • z))
          (Metric.closedBall 0 1 ∩ closure {a | ¬ ‖a‖ ≤ 1 / 2})
          (Icc 0 1 ×ˢ Metric.sphere 0 1) := by
        intro a ha
        have hn : 1 / 2 ≤ ‖a‖ := hcl2 ha.2
        have hn1 : ‖a‖ ≤ 1 := by
          have := ha.1
          rwa [Metric.mem_closedBall, dist_zero_right] at this
        have ha0 : a ≠ 0 := by
          intro h; rw [h, norm_zero] at hn; norm_num at hn
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0)]
      have hφ : ContinuousOn
          (fun z : EuclideanSpace ℝ (Fin 2) => ((2 * ‖z‖ - 1 : ℝ), ‖z‖⁻¹ • z))
          (Metric.closedBall 0 1 ∩ closure {a | ¬ ‖a‖ ≤ 1 / 2}) := by
        intro a ha
        have hn : 1 / 2 ≤ ‖a‖ := hcl2 ha.2
        have hne : ‖a‖ ≠ 0 := by linarith
        apply ContinuousAt.continuousWithinAt
        refine ContinuousAt.prodMk ?_ ?_
        · exact ((continuous_const.mul continuous_norm).sub continuous_const).continuousAt
        · exact (continuous_norm.continuousAt.inv₀ hne).smul continuousAt_id
      exact hH.comp hφ hmaps
  · intro z hz
    have hz1 : ‖z‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
    by_cases hn : ‖z‖ ≤ 1 / 2
    · dsimp only
      simp only [hn, ↓reduceIte]
      apply hG₀i
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
      norm_num
      linarith
    · dsimp only
      simp only [hn, ↓reduceIte]
      have hn' : 1 / 2 < ‖z‖ := lt_of_not_ge hn
      have hz0 : z ≠ 0 := by
        intro h; rw [h, norm_zero] at hn'; norm_num at hn'
      apply hind
      · constructor <;> linarith
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  · intro z hz
    have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hn' : ¬ ‖z‖ ≤ 1 / 2 := by rw [hn]; norm_num
    dsimp only
    simp only [hn', ↓reduceIte]
    rw [hn]
    norm_num
    exact h1 z hz

theorem exists_smooth_frame_near {k N : ℕ}
    (F : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N))
    (hF : ContinuousOn F (Metric.sphere 0 1))
    (hind : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, LinearIndependent ℝ (F z)) :
    ∃ F' : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 F' ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        LinearIndependent ℝ ((1 - t) • F' z + t • F z) := by
  obtain ⟨δ, hδ, hδO⟩ := ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).image_of_continuousOn
    hF).exists_thickening_subset_open
    (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N)) (ι := Fin k))
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact hind z hz)
  let tS : EuclideanSpace ℝ (Fin 2) → Set (Fin k → EuclideanSpace ℝ (Fin N)) :=
    fun z => {v | z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → dist v (F z) < δ}
  have htS : ∀ z, Convex ℝ (tS z) := fun z => (convex_ball (F z) δ).setOfPred_const_imp
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := 1) htS (by
      intro x
      refine ⟨F x, ?_⟩
      by_cases hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
      · have hc := hF x hx
        have hev : ∀ᶠ y in nhdsWithin x (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
            dist (F y) (F x) < δ := hc (Metric.ball_mem_nhds (F x) hδ)
        rw [eventually_nhdsWithin_iff] at hev
        filter_upwards [hev] with y hy hys
        rw [dist_comm]
        exact hy hys
      · filter_upwards [(Metric.isClosed_sphere).isOpen_compl.mem_nhds hx] with y hy hys
        exact absurd hys hy)
  refine ⟨g, contMDiff_iff_contDiff.mp g.contMDiff, ?_⟩
  intro t ht z hz
  have hmem : (1 - t) • g z + t • F z ∈ Metric.ball (F z) δ :=
    convex_ball (F z) δ (hg z hz) (Metric.mem_ball_self hδ) (by linarith [ht.2]) ht.1
      (by ring)
  exact hδO (Metric.mem_thickening_iff.mpr ⟨F z, ⟨z, hz, rfl⟩, hmem⟩)

theorem exists_vector_notMem_span {k N : ℕ} (hkN : k + 2 ≤ N)
    (F : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N)) (hF : ContDiff ℝ 1 F) :
    ∃ e : EuclideanSpace ℝ (Fin N), ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      e ∉ Submodule.span ℝ (Set.range (F z)) := by
  classical
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun θ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ] with hγdef
  have hγ : Differentiable ℝ γ := by
    have h1 : Differentiable ℝ (fun θ : ℝ => (![Real.cos θ, Real.sin θ] : Fin 2 → ℝ)) := by
      refine differentiable_pi.2 fun i => ?_
      fin_cases i
      · simp
      · simp
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.differentiable.comp h1
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  set g : ℝ × (Fin k → ℝ) → EuclideanSpace ℝ (Fin N) :=
    fun p => ∑ i, p.2 i • F (γ p.1) i with hgdef
  have hg : Differentiable ℝ g := by
    refine Differentiable.fun_sum fun i _ => ?_
    have h1 : Differentiable ℝ (fun p : ℝ × (Fin k → ℝ) => p.2 i) :=
      by fun_prop
    have h2 : Differentiable ℝ (fun p : ℝ × (Fin k → ℝ) => F (γ p.1) i) :=
      by
        have hFi : Differentiable ℝ (fun x => F x i) := differentiable_pi.1 hFd i
        exact hFi.comp (hγ.comp differentiable_fst)
    exact h1.smul h2
  have hdim : Module.finrank ℝ (ℝ × (Fin k → ℝ)) <
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, finrank_euclideanSpace_fin,
      Module.finrank_self]
    omega
  obtain ⟨e, he⟩ := (hg.dense_compl_range_of_finrank_lt_finrank hdim).nonempty
  refine ⟨e, fun z hz => ?_⟩
  intro hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  have hz1 : ‖z‖ = 1 := by simpa using hz
  set w : ℂ := ⟨z 0, z 1⟩ with hwdef
  have hw : ‖w‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hz1
    simpa [hwdef, Real.norm_eq_abs, sq_abs] using hz1
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff w).1 hw
  have hzθ : z = γ θ := by
    have hre := Complex.exp_ofReal_mul_I_re θ
    have him := Complex.exp_ofReal_mul_I_im θ
    rw [hθ] at hre him
    ext i
    fin_cases i
    · simp [hγdef, ← hre, hwdef]
    · simp [hγdef, ← him, hwdef]
  apply he
  refine ⟨(θ, c), ?_⟩
  simp only [hgdef]
  rw [← hzθ]
  exact hc

theorem frameExtends_cons {k N : ℕ}
    (hind : ∀ G : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N),
      ContinuousOn G (Metric.sphere 0 1) →
      (∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, LinearIndependent ℝ (G z)) →
      frameExtends G)
    {e : EuclideanSpace ℝ (Fin (N + 1))} (he : e ≠ 0)
    (F : EuclideanSpace ℝ (Fin 2) → Fin (k + 1) → EuclideanSpace ℝ (Fin (N + 1)))
    (hF : ContinuousOn F (Metric.sphere 0 1))
    (hFi : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, LinearIndependent ℝ (F z))
    (he0 : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, F z 0 = e) : frameExtends F := by
  classical
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1))) := (ℝ ∙ e)ᗮ with hKdef
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) = N + 1) := ⟨by simp⟩
  have hKrank : Module.finrank ℝ K = N := Submodule.finrank_orthogonal_span_singleton he
  let ψ : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    ((stdOrthonormalBasis ℝ K).reindex (finCongr hKrank)).repr
  let L : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin N) :=
    fun v => ψ (K.orthogonalProjectionOnto v)
  let ι : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun w => ((ψ.symm w : K) : EuclideanSpace ℝ (Fin (N + 1)))
  have hKK : Kᗮ = ℝ ∙ e := by
    rw [hKdef]; exact Submodule.orthogonal_orthogonal _
  have hLcont : Continuous L := ψ.continuous.comp K.orthogonalProjectionOnto.continuous
  have hιcont : Continuous ι := continuous_subtype_val.comp ψ.symm.continuous
  have hLsum : ∀ (g : Fin k → ℝ) (v : Fin k → EuclideanSpace ℝ (Fin (N + 1))),
      L (∑ i, g i • v i) = ∑ i, g i • L (v i) := by
    intro g v
    simp [L, map_sum, map_smul]
  have hιsum : ∀ (g : Fin k → ℝ) (v : Fin k → EuclideanSpace ℝ (Fin N)),
      ι (∑ i, g i • v i) = ∑ i, g i • ι (v i) := by
    intro g v
    simp [ι, map_sum, map_smul]
  have hLker : ∀ v, L v = 0 → ∃ a : ℝ, a • e = v := by
    intro v hv
    have h1 : K.orthogonalProjectionOnto v = 0 := by
      simpa [L] using hv
    have h2 : v ∈ Kᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp h1
    rw [hKK] at h2
    exact Submodule.mem_span_singleton.mp h2
  have hdec : ∀ v, ∃ a : ℝ, v = ι (L v) + a • e := by
    intro v
    have h1 : v - K.starProjection v ∈ Kᗮ := K.sub_starProjection_mem_orthogonal v
    rw [hKK] at h1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h1
    refine ⟨a, ?_⟩
    have : ι (L v) = K.starProjection v := by
      simp only [ι, L, LinearIsometryEquiv.symm_apply_apply, Submodule.starProjection_apply]
    rw [this, ha]
    abel
  have hperp : ∀ w, inner ℝ e (ι w) = 0 := by
    intro w
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (ψ.symm w).2
  have hιinj : ∀ w, ι w = 0 → w = 0 := by
    intro w hw
    have : ψ.symm w = 0 := Subtype.ext hw
    simpa using this
  have hee : inner ℝ e e ≠ 0 := by
    simpa using he
  let G₀ : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N) :=
    fun z i => L (F z i.succ)
  have hG₀c : ContinuousOn G₀ (Metric.sphere 0 1) := by
    refine continuousOn_pi.2 fun i => ?_
    exact hLcont.comp_continuousOn (continuousOn_pi.1 hF i.succ)
  have hG₀i : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      LinearIndependent ℝ (G₀ z) := by
    intro z hz
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hL0 : L (∑ i, g i • F z i.succ) = 0 := by
      rw [hLsum]; exact hg
    obtain ⟨a, ha⟩ := hLker _ hL0
    have hsum : ∑ j, (Fin.cons (-a) g : Fin (k + 1) → ℝ) j • F z j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [he0 z hz, ← ha]
      simp
    have h0 := (Fintype.linearIndependent_iff.mp (hFi z hz)) _ hsum
    intro i
    simpa using h0 i.succ
  obtain ⟨G', hG'c, hG'i, hG'eq⟩ := hind G₀ hG₀c hG₀i
  let H : ℝ → EuclideanSpace ℝ (Fin 2) → Fin (k + 1) → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun t z => Fin.cons e (fun i => (1 - t) • ι (L (F z i.succ)) + t • F z i.succ)
  have hHc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => H p.1 p.2)
      (Icc 0 1 ×ˢ Metric.sphere 0 1) := by
    refine continuousOn_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [H, Fin.cons_zero]
      exact continuousOn_const
    · simp only [H, Fin.cons_succ]
      have hFs : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => F p.2 i.succ)
          (Icc 0 1 ×ˢ Metric.sphere 0 1) :=
        (continuousOn_pi.1 hF i.succ).comp continuousOn_snd (fun p hp => hp.2)
      refine ContinuousOn.add ?_ ?_
      · exact (continuousOn_const.sub continuousOn_fst).smul
          ((hιcont.comp hLcont).comp_continuousOn hFs)
      · exact continuousOn_fst.smul hFs
  have hHi : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      LinearIndependent ℝ (H t z) := by
    intro t _ z hz
    choose a ha using fun i : Fin k => hdec (F z i.succ)
    have hHs : ∀ i, H t z i.succ = F z i.succ - ((1 - t) * a i) • e := by
      intro i
      simp only [H, Fin.cons_succ]
      have hai := ha i
      generalize ι (L (F z i.succ)) = u at hai ⊢
      rw [hai]
      module
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ] at hg
    simp only [hHs] at hg
    have hH0 : H t z 0 = e := by simp [H]
    rw [hH0] at hg
    let g' : Fin (k + 1) → ℝ :=
      Fin.cons (g 0 - ∑ i, g i.succ * ((1 - t) * a i)) (fun i => g i.succ)
    have hsum : ∑ j, g' j • F z j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [g', Fin.cons_zero, Fin.cons_succ]
      rw [he0 z hz, ← hg]
      simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, Finset.sum_smul, smul_smul]
      abel
    have h0 := (Fintype.linearIndependent_iff.mp (hFi z hz)) _ hsum
    have hs : ∀ i : Fin k, g i.succ = 0 := fun i => by simpa [g'] using h0 i.succ
    intro j
    refine Fin.cases ?_ (fun i => hs i) j
    have := h0 0
    simpa [g', hs] using this
  let Gext : EuclideanSpace ℝ (Fin 2) → Fin (k + 1) → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun z => Fin.cons e (fun i => ι (G' z i))
  have hH0 : frameExtends (H 0) := by
    refine ⟨Gext, ?_, ?_, ?_⟩
    · refine continuousOn_pi.2 fun j => ?_
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Gext, Fin.cons_zero]
        exact continuousOn_const
      · simp only [Gext, Fin.cons_succ]
        exact hιcont.comp_continuousOn (continuousOn_pi.1 hG'c i)
    · intro z hz
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_succ] at hg
      simp only [Gext, Fin.cons_zero, Fin.cons_succ] at hg
      rw [← hιsum] at hg
      have hin : inner ℝ e (g 0 • e + ι (∑ i, g i.succ • G' z i)) = 0 := by
        rw [hg]; simp
      rw [inner_add_right, hperp, inner_smul_right, add_zero] at hin
      have hg0 : g 0 = 0 := by
        rcases mul_eq_zero.mp hin with h | h
        · exact h
        · exact absurd h hee
      rw [hg0, zero_smul, zero_add] at hg
      have h1 := (Fintype.linearIndependent_iff.mp (hG'i z hz)) _ (hιinj _ hg)
      intro j
      exact Fin.cases hg0 (fun i => h1 i) j
    · intro z hz
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [Gext, H]
      · simp only [Gext, H, Fin.cons_succ]
        rw [hG'eq z hz]
        simp [G₀]
  refine frameExtends_of_homotopy H hHc hHi hH0 F ?_
  intro z hz
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [H, he0 z hz]
  · simp [H]

theorem exists_frame_extension {k N : ℕ} (hkN : k + 2 ≤ N)
    (F : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N))
    (hF : ContinuousOn F (Metric.sphere 0 1))
    (hind : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, LinearIndependent ℝ (F z)) :
    ∃ G : EuclideanSpace ℝ (Fin 2) → Fin k → EuclideanSpace ℝ (Fin N),
      ContinuousOn G (Metric.closedBall 0 1) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, LinearIndependent ℝ (G z)) ∧
      ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, G z = F z := by
  induction k generalizing N with
  | zero =>
    refine ⟨F, ?_, fun z _ => linearIndependent_empty_type, fun z _ => rfl⟩
    have : F = fun _ => (fun i => Fin.elim0 i) := by
      funext z i; exact Fin.elim0 i
    rw [this]
    exact continuousOn_const
  | succ k ih =>
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have hk' : k + 2 ≤ N' := by omega
    obtain ⟨F', hF'C, hF'ind⟩ := exists_smooth_frame_near F hF hind
    have hF'c : Continuous F' := hF'C.continuous
    have hF'lin : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        LinearIndependent ℝ (F' z) := by
      intro z hz
      have h := hF'ind 0 ⟨le_refl _, zero_le_one⟩ z hz
      simpa using h
    obtain ⟨e, he⟩ := exists_vector_notMem_span hkN F' hF'C
    obtain ⟨z₀, hz₀⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    have he0 : e ≠ 0 := by
      rintro rfl
      exact he z₀ hz₀ (Submodule.zero_mem _)
    let H2 : ℝ → EuclideanSpace ℝ (Fin 2) → Fin (k + 1) → EuclideanSpace ℝ (Fin (N' + 1)) :=
      fun s z => Fin.cons ((1 - s) • F' z 0 + s • e) (Fin.tail (F' z))
    have hH2c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => H2 p.1 p.2) := by
      refine Continuous.finCons ?_ ?_
      · exact ((continuous_const.sub continuous_fst).smul
          ((continuous_apply 0).comp (hF'c.comp continuous_snd))).add
          (continuous_fst.smul continuous_const)
      · exact continuous_pi fun i => (continuous_apply i.succ).comp (hF'c.comp continuous_snd)
    have hH2ind : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        LinearIndependent ℝ (H2 s z) := by
      intro s hs z hz
      have hlin := hF'lin z hz
      rw [← Fin.cons_self_tail (F' z), linearIndependent_finCons] at hlin
      obtain ⟨htail, ha⟩ := hlin
      refine linearIndependent_finCons.mpr ⟨htail, ?_⟩
      intro hmem
      by_cases hs0 : s = 0
      · subst hs0
        apply ha
        simpa using hmem
      · apply he z hz
        have hsub : Submodule.span ℝ (Set.range (Fin.tail (F' z))) ≤
            Submodule.span ℝ (Set.range (F' z)) :=
          Submodule.span_mono (Set.range_comp_subset_range Fin.succ (F' z))
        have ha' : F' z 0 ∈ Submodule.span ℝ (Set.range (F' z)) :=
          Submodule.subset_span ⟨0, rfl⟩
        have hw := hsub hmem
        have hkey : e = s⁻¹ • (((1 - s) • F' z 0 + s • e) - (1 - s) • F' z 0) := by
          rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs0, one_smul]
        rw [hkey]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hw (Submodule.smul_mem _ _ ha'))
    have hext1 : frameExtends (H2 1) := by
      refine frameExtends_cons (fun G hG hGi => ih hk' G hG hGi) he0 (H2 1) ?_ ?_ ?_
      · exact (hH2c.comp (Continuous.prodMk_right (1 : ℝ))).continuousOn
      · exact hH2ind 1 ⟨zero_le_one, le_refl _⟩
      · intro z _
        simp [H2]
    have hextF' : frameExtends F' := by
      refine frameExtends_of_homotopy (fun t z => H2 (1 - t) z) ?_ ?_ ?_ F' ?_
      · exact ((hH2c.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))).continuousOn
      · intro t ht z hz
        exact hH2ind (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ z hz
      · simpa using hext1
      · intro z _
        simp [H2]
    have hextF : frameExtends F := by
      refine frameExtends_of_homotopy (fun t z => (1 - t) • F' z + t • F z) ?_ hF'ind ?_ F ?_
      · refine ContinuousOn.add ?_ ?_
        · exact ((continuous_const.sub continuous_fst).smul (hF'c.comp continuous_snd)).continuousOn
        · exact continuous_fst.continuousOn.smul
            (hF.comp continuous_snd.continuousOn (fun p hp => hp.2))
      · simpa using hextF'
      · intro z _
        simp
    exact hextF

end DifferentialGeometry.Topology
end
