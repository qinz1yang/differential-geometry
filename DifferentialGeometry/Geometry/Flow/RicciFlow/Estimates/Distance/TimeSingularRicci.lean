module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.TerminalRicci

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Extinction.Families
open scoped ENNReal Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

private theorem upperRightDiniLE_of_hasDerivAt {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) :
    UpperRightDiniLE f x d := by
  intro ε hε
  have ht : Tendsto (slope f x) (𝓝[≠] x) (𝓝 d) := hasDerivAt_iff_tendsto_slope.mp h
  have ht' : Tendsto (slope f x) (𝓝[>] x) (𝓝 d) :=
    ht.mono_left (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
  exact ht'.eventually (Iic_mem_nhds (by linarith : d < d + ε))

private theorem upperRightDiniLE_comp_add {g : ℝ → ℝ} {x c d : ℝ}
    (h : UpperRightDiniLE g (x + c) d) : UpperRightDiniLE (fun y => g (y + c)) x d := by
  intro ε hε
  have hmap : Tendsto (fun y => y + c) (𝓝[>] x) (𝓝[>] (x + c)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : Continuous fun y : ℝ => y + c := continuous_id.add continuous_const
      exact (hcont.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [mem_Ioi] at hy ⊢
      linarith
  filter_upwards [hmap.eventually (h ε hε)] with y hy
  have hs : slope (fun y => g (y + c)) x y = slope g (x + c) (y + c) := by
    simp only [slope_def_field]
    congr 1
    ring
  rw [hs]
  exact hy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {D : RealTimeInterval}

theorem dist_le_add_sqrt_of_ricci_le_inv_time [PreconnectedSpace M]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {a v0 v1 C : ℝ} (hC : 0 < C) (hav0 : a ≤ v0)
    (hv01 : v0 ≤ v1) (hreg : Ioc v0 v1 ⊆ D.regular)
    (hcomplete : ∀ v ∈ Ioc v0 v1, RiemannianMetricComplete (I := I) (S.base.metric v))
    (x y : M)
    (hcont : ContinuousOn
      (fun v => (riemannianEDistOf (I := I) (S.base.metric v) x y).toReal) (Icc v0 v1))
    (hRic : ∀ v ∈ Ioc v0 v1, ∀ z : M, ∀ w : TangentSpace I z,
      (riemannianEDistOf (I := I) (S.base.metric v) x z <
          ENNReal.ofReal (Real.sqrt (3 * (v - a) / C)) ∨
        riemannianEDistOf (I := I) (S.base.metric v) y z <
          ENNReal.ofReal (Real.sqrt (3 * (v - a) / C))) →
      ricciTensor (S.base.metric v) z w w ≤ C / (v - a) * (S.base.metric v).inner z w w) :
    (riemannianEDistOf (I := I) (S.base.metric v0) x y).toReal +
        16 * Real.sqrt (C / 3) * Real.sqrt (v0 - a) ≤
      (riemannianEDistOf (I := I) (S.base.metric v1) x y).toReal +
        16 * Real.sqrt (C / 3) * Real.sqrt (v1 - a) := by
  set c := Real.sqrt (C / 3) with hcdef
  have hC3 : 0 < C / 3 := by positivity
  have hc : 0 < c := Real.sqrt_pos.2 hC3
  have hcsq : c ^ 2 = C / 3 := Real.sq_sqrt hC3.le
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = v1 + 1 := ⟨_, rfl⟩
  let d : ℝ → ℝ := fun v => (riemannianEDistOf (I := I) (S.base.metric v) x y).toReal
  let F : ℝ → ℝ := fun s => d (T - s) + 16 * c * Real.sqrt (T - s - a)
  have hFc : ContinuousOn F (Icc 1 (T - v0)) := by
    have h1 : ContinuousOn (fun s : ℝ => d (T - s)) (Icc 1 (T - v0)) := by
      refine hcont.comp (f := fun s : ℝ => T - s) (continuous_const.sub continuous_id).continuousOn
        ?_
      intro s hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 : Continuous (fun s : ℝ => 16 * c * Real.sqrt (T - s - a)) := by fun_prop
    exact h1.add h2.continuousOn
  have hFd : ∀ s ∈ Ico 1 (T - v0), UpperRightDiniLE F s 0 := by
    intro s hs
    have hv : T - s ∈ Ioc v0 v1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hva : 0 < T - s - a := by linarith [hv.1]
    set t' := T - s - a with ht'
    have hTt : (T - s + t') - t' = T - s := by ring
    have hreg' : (T - s + t') - t' ∈ D.regular := by rw [hTt]; exact hreg hv
    have hcomp' : RiemannianMetricComplete (I := I) (S.base.metric ((T - s + t') - t')) := by
      rw [hTt]; exact hcomplete _ hv
    have hrad : Real.sqrt t' / c = Real.sqrt (3 * (T - s - a) / C) := by
      rw [hcdef, ← Real.sqrt_div' _ hC3.le]
      congr 1
      rw [ht']
      field_simp
    have hbd : 3 * c ^ 2 / t' = C / (T - s - a) := by
      rw [hcsq, ht']
      field_simp
    have hRic' : ∀ z : M, ∀ w : TangentSpace I z,
        (riemannianEDistOf (I := I) (S.base.metric ((T - s + t') - t'))
            ((fun _ : ℝ => x) t') z < ENNReal.ofReal (Real.sqrt t' / c) ∨
          riemannianEDistOf (I := I) (S.base.metric ((T - s + t') - t'))
            ((fun _ : ℝ => y) t') z < ENNReal.ofReal (Real.sqrt t' / c)) →
        ricciTensor (S.base.metric ((T - s + t') - t')) z w w ≤
          3 * c ^ 2 / t' * (S.base.metric ((T - s + t') - t')).inner z w w := by
      intro z w hz
      rw [hTt] at hz ⊢
      rw [hrad] at hz
      rw [hbd]
      exact hRic _ hv z w hz
    have hspeed : ∀ p : M, Real.sqrt ((S.base.metric ((T - s + t') - t')).inner
        ((fun _ : ℝ => p) t') (mfderiv 𝓘(ℝ, ℝ) I (fun _ : ℝ => p) t' 1)
        (mfderiv 𝓘(ℝ, ℝ) I (fun _ : ℝ => p) t' 1)) ≤ 0 := by
      intro p
      simp [mfderiv_const]
    have hD := upperRightDiniLE_moving_distance_of_endpoint_ricci_bounds S hS hdim hva hc
      hreg' hcomp' (fun _ : ℝ => x) (fun _ : ℝ => y) contMDiffAt_const contMDiffAt_const
      (hspeed x) (hspeed y) hRic'
    have hshift : UpperRightDiniLE (fun s'' => d (T - s'')) s (8 * c / Real.sqrt t' + 0 + 0) := by
      have h := upperRightDiniLE_comp_add (c := t' - s)
        (g := fun s' => (riemannianEDistOf (I := I) (S.base.metric ((T - s + t') - s'))
          ((fun _ : ℝ => x) s') ((fun _ : ℝ => y) s')).toReal)
        (x := s) (d := 8 * c / Real.sqrt t' + 0 + 0) (by
          rw [show s + (t' - s) = t' by ring]
          exact hD)
      have hfun : (fun s'' => d (T - s'')) = fun y' =>
          (fun s' => (riemannianEDistOf (I := I) (S.base.metric ((T - s + t') - s'))
            ((fun _ : ℝ => x) s') ((fun _ : ℝ => y) s')).toReal) (y' + (t' - s)) := by
        funext y'
        simp only [d]
        rw [show T - s + t' - (y' + (t' - s)) = T - y' by ring]
      rw [hfun]
      exact h
    have hin : HasDerivAt (fun s'' : ℝ => T - s'' - a) (-1) s := by
      simpa using ((hasDerivAt_id s).const_sub T).sub_const a
    have hsq := (hin.sqrt hva.ne').const_mul (16 * c)
    have hcorr := upperRightDiniLE_of_hasDerivAt hsq
    have hsum := upperRightDiniLE_add hshift hcorr
    have hzero : 8 * c / Real.sqrt t' + 0 + 0 + 16 * c * (-1 / (2 * Real.sqrt (T - s - a))) = 0 := by
      rw [← ht']
      have hst : 0 < Real.sqrt t' := Real.sqrt_pos.2 hva
      field_simp
      ring
    rw [hzero] at hsum
    exact hsum
  have hanti := antitoneOn_of_upperRightDiniLE hFc hFd
  have hmem1 : (1 : ℝ) ∈ Icc 1 (T - v0) := ⟨le_rfl, by linarith⟩
  have hmem2 : T - v0 ∈ Icc 1 (T - v0) := ⟨by linarith, le_rfl⟩
  have key := hanti hmem1 hmem2 (by linarith)
  simp only [F, d] at key
  rw [show T - (T - v0) = v0 by ring, show T - 1 = v1 by rw [hT]; ring] at key
  exact key

end DifferentialGeometry.PDE.RicciFlow
