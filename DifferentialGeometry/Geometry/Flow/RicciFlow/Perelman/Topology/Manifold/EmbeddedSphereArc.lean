module

public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.SphereArcs

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.Topology

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless]

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
theorem exists_contMDiff_arc_on_embedded_sphere_avoiding_finset {N : ℕ} (hN : 3 ≤ N)
    {Φ : EuclideanSpace ℝ (Fin N) → M} {G : M → EuclideanSpace ℝ (Fin N)}
    (hΦ : ∀ v, ‖v‖ = 1 → ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) I ∞ Φ v)
    (hG : ∀ z ∈ Φ '' Metric.sphere 0 1,
      ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ G z)
    (hGΦ : ∀ v, ‖v‖ = 1 → G (Φ v) = v)
    (hΦG : ∀ z ∈ Φ '' Metric.sphere 0 1, Φ (G z) = z)
    {F : Set M} (hF : F.Finite) {x y : M}
    (hx : x ∈ Φ '' Metric.sphere 0 1) (hy : y ∈ Φ '' Metric.sphere 0 1) (hxy : x ≠ y) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I γ t 1 ≠ 0) ∧
      InjOn γ (Icc (-1 : ℝ) 1) ∧ (∀ t, γ t ∈ Φ '' Metric.sphere 0 1) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, γ t ∉ F) ∧ γ (-1) = x ∧ γ 1 = y := by
  classical
  let S : Set M := Φ '' Metric.sphere 0 1
  have hFS : (F ∩ S ∩ {z | z ≠ x ∧ z ≠ y}).Finite :=
    hF.subset (fun z hz => hz.1.1)
  let S' : Finset (EuclideanSpace ℝ (Fin N)) := hFS.toFinset.image G
  have hGxnorm : ‖G x‖ = 1 := by
    obtain ⟨v, hv, rfl⟩ := hx
    have hvnorm : ‖v‖ = 1 := by
      rw [Metric.mem_sphere] at hv
      simpa using hv
    simpa [hGΦ v hvnorm]
  have hGynorm : ‖G y‖ = 1 := by
    obtain ⟨v, hv, rfl⟩ := hy
    have hvnorm : ‖v‖ = 1 := by
      rw [Metric.mem_sphere] at hv
      simpa using hv
    simpa [hGΦ v hvnorm]
  have hzxy : G x ≠ G y := fun h => hxy (by rw [← hΦG x hx, h, hΦG y hy])
  have hzS : ∀ z ∈ S, (z = x ∨ z = y) → G z ∉ S' := by
    intro z hz hzx hmem
    rw [show S' = hFS.toFinset.image G from rfl, Finset.mem_image] at hmem
    obtain ⟨w, hw, hwG⟩ := hmem
    rw [Set.Finite.mem_toFinset] at hw
    have hwz : w = z := by rw [← hΦG w hw.1.2, hwG, hΦG z hz]
    subst hwz
    rcases hzx with h | h
    · exact hw.2.1 h
    · exact hw.2.2 h
  obtain ⟨g, hg, hg1, hgm1, hgp1, hginj, hgd, hgS⟩ :=
    exists_sphere_arc hN S' hGxnorm hGynorm hzxy (hzS x hx (Or.inl rfl))
      (hzS y hy (Or.inr rfl))
  have hγS : ∀ t, Φ (g t) ∈ S := fun t => mem_image_of_mem Φ (by
    simpa [Metric.mem_sphere, dist_eq_norm] using hg1 t)
  have hGγ : ∀ t, G (Φ (g t)) = g t := fun t => hGΦ _ (hg1 t)
  have hγsm : ∀ t, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun t => Φ (g t)) t := fun t =>
    (hΦ (g t) (hg1 t)).comp t (contMDiff_iff_contDiff.2 hg).contMDiffAt
  have hIcc : Icc (-1 : ℝ) 1 ⊆ Icc (-2) 2 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  refine ⟨fun t => Φ (g t), fun t => hγsm t, ?_, ?_, hγS, ?_, ?_, ?_⟩
  · intro t _ h0
    have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) G (Φ (g t)) :=
      (hG _ (hγS t)).mdifferentiableAt (by simp)
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t => Φ (g t)) t :=
      (hγsm t).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp t hGd hγd
    have heq : G ∘ (fun t => Φ (g t)) = g := funext hGγ
    rw [heq, mfderiv_eq_fderiv] at hcomp
    have h1 : fderiv ℝ g t 1 =
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) G (Φ (g t))
          (mfderiv 𝓘(ℝ, ℝ) I (fun t => Φ (g t)) t 1) :=
      DFunLike.congr_fun hcomp 1
    have h2 : mfderiv 𝓘(ℝ, ℝ) I (fun t => Φ (g t)) t 1 = 0 := h0
    rw [h2, map_zero] at h1
    apply hgd t
    rw [← fderiv_apply_one_eq_deriv]
    exact h1
  · intro s hs t ht hst
    apply hginj (hIcc hs) (hIcc ht)
    have := congrArg G hst
    simpa only [Function.comp_apply, hGγ] using this
  · intro t ht hmem
    have htI : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hne1 : Φ (g t) ≠ x := by
      intro h
      have he : t = -1 := by
        apply hginj (hIcc htI) (by norm_num)
        rw [← hGγ t, h, hgm1]
      rw [he] at ht
      exact (lt_irrefl (-1)) ht.1
    have hne2 : Φ (g t) ≠ y := by
      intro h
      have he : t = 1 := by
        apply hginj (hIcc htI) (by norm_num)
        rw [← hGγ t, h, hgp1]
      rw [he] at ht
      exact (lt_irrefl 1) ht.2
    have hmemS' : g t ∈ S' := by
      rw [show S' = hFS.toFinset.image G from rfl, Finset.mem_image]
      exact ⟨Φ (g t), (Set.Finite.mem_toFinset _).2 ⟨⟨hmem, hγS t⟩, hne1, hne2⟩, hGγ t⟩
    exact hgS t (hIcc htI) hmemS'
  · change Φ (g (-1)) = x
    rw [hgm1, hΦG x hx]
  · change Φ (g 1) = y
    rw [hgp1, hΦG y hy]

end DifferentialGeometry.Topology
