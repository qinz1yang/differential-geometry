module

public import DifferentialGeometry.Geometry.Metric.InfinitesimalDistance

public section

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry.Exponential

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space (TangentBundle I M)]

theorem abs_mfderiv_le_of_lipschitz_riemannianEDist
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ x y, ENNReal.ofReal |u x - u y| ≤ ENNReal.ofReal L * riemannianEDistOf g x y)
    {x : M} (hux : MDifferentiableAt I 𝓘(ℝ, ℝ) u x) (v : TangentSpace I x) :
    |mvfderiv I u x v| ≤ L * Real.sqrt (g.inner x v v) := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · have hv : v = 0 := (finrank_zero_iff_forall_zero.mp hdim) v
    rw [hv]
    simp
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    let vE : E := v
    let c : E → M := fun w => expMap (I := I) g x (show TangentSpace I x from w)
    have hc0 : c 0 = x := by
      change expMap (I := I) g x (show TangentSpace I x from (0 : E)) = x
      exact expMap_zero (I := I) g x
    have hc : MDifferentiableAt 𝓘(ℝ, E) I c 0 := by
      change MDifferentiableAt 𝓘(ℝ, E) I
        (fun w : E => expMap (I := I) g x (show TangentSpace I x from w)) 0
      exact (Smoothness.AtZero.expMap_contMDiffAt_zero (I := I) g x).mdifferentiableAt one_ne_zero
    have hcd : mfderiv 𝓘(ℝ, E) I c 0 = ContinuousLinearMap.id ℝ E := by
      change mfderiv 𝓘(ℝ, E) I
        (fun w : E => expMap (I := I) g x (show TangentSpace I x from w)) 0 = _
      exact Smoothness.AtZero.mfderiv_expMap_at_zero (I := I) g x
    have hu_exp : HasMFDerivAt I 𝓘(ℝ, ℝ) u (c 0) (mfderiv I 𝓘(ℝ, ℝ) u x) := by
      rw [hc0]
      exact hux.hasMFDerivAt
    have hcomp : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (u ∘ c) 0
        (mfderiv I 𝓘(ℝ, ℝ) u x) := by
      have h := hu_exp.comp (0 : E) hc.hasMFDerivAt
      rw [hcd] at h
      convert! h using 1
    have hφ : HasFDerivAt (u ∘ c) (mvfderiv I u x) 0 := by
      have h := hcomp.hasFDerivAt
      convert! h using 1
    have hlim := hφ.lim_real vE
    have hlimabs : Tendsto
        (fun s : ℝ => ‖s • ((u ∘ c) (0 + s⁻¹ • vE) - (u ∘ c) 0)‖) atTop
        (𝓝 ‖mvfderiv I u x vE‖) := hlim.norm
    have hray0 := tendsto_riemannianEDistOf_ray (g := g) (u := c) (x := (0 : E)) hc vE
    have hray : Tendsto
        (fun s : ℝ => |s| * (riemannianEDistOf g (c 0) (c (0 + s⁻¹ • vE))).toReal)
        atTop (𝓝 (Real.sqrt (g.inner (c 0)
          ((mfderiv 𝓘(ℝ, E) I c 0) vE) ((mfderiv 𝓘(ℝ, E) I c 0) vE)))) := hray0
    rw [hc0] at hray
    have hlocal : ∀ᶠ s : ℝ in atTop,
        riemannianEDistOf g x (c (0 + s⁻¹ • vE)) ≠ ⊤ := by
      have hpath : Tendsto (fun s : ℝ => c (0 + s⁻¹ • vE)) atTop (𝓝 x) := by
        have hi : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
        have h0 : Tendsto (fun s : ℝ => 0 + s⁻¹ • vE) atTop (𝓝 0) := by
          simpa only [zero_add, zero_smul] using hi.smul (tendsto_const_nhds (x := vE))
        have hcx : Tendsto c (𝓝 0) (𝓝 x) := by
          rw [← hc0]
          exact hc.continuousAt
        exact hcx.comp h0
      exact (hpath.eventually (eventually_riemannianEDistOf_eq_normal_norm g x)).mono
        (fun s hs => by rw [hs]; exact ENNReal.ofReal_ne_top)
    have hbound : ∀ᶠ s : ℝ in atTop,
        ‖s • ((u ∘ c) (0 + s⁻¹ • vE) - (u ∘ c) 0)‖ ≤
          L * (|s| * (riemannianEDistOf g x (c (0 + s⁻¹ • vE))).toReal) := by
      filter_upwards [hlocal] with s hs
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hfin : ENNReal.ofReal L * riemannianEDistOf g x (c (0 + s⁻¹ • vE)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs
      have hb := ENNReal.toReal_mono hfin (hu x (c (0 + s⁻¹ • vE)))
      have hb' : |u (c (0 + s⁻¹ • vE)) - u x| ≤
          L * (riemannianEDistOf g x (c (0 + s⁻¹ • vE))).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL,
          ENNReal.toReal_ofReal (abs_nonneg _)] at hb
        exact (abs_sub_comm (u (c (0 + s⁻¹ • vE))) (u x)).trans_le hb
      have heq : |(u ∘ c) (0 + s⁻¹ • vE) - (u ∘ c) 0| =
          |u (c (0 + s⁻¹ • vE)) - u x| := by
        change |u (c (0 + s⁻¹ • vE)) - u (c 0)| =
          |u (c (0 + s⁻¹ • vE)) - u x|
        rw [hc0]
      rw [heq]
      calc
        |s| * |u (c (0 + s⁻¹ • vE)) - u x| ≤ |s| *
            (L * (riemannianEDistOf g x (c (0 + s⁻¹ • vE))).toReal) :=
          mul_le_mul_of_nonneg_left hb' (abs_nonneg s)
        _ = L * (|s| * (riemannianEDistOf g x (c (0 + s⁻¹ • vE))).toReal) := by ring
    have hR : Tendsto
        (fun s : ℝ => L * (|s| * (riemannianEDistOf g x (c (0 + s⁻¹ • vE))).toReal))
        atTop (𝓝 (L * Real.sqrt (g.inner x
          ((mfderiv 𝓘(ℝ, E) I c 0) vE) ((mfderiv 𝓘(ℝ, E) I c 0) vE)))) :=
      hray.const_mul L
    have hmain := le_of_tendsto_of_tendsto hlimabs hR hbound
    have hsq : Real.sqrt (g.inner x
        ((mfderiv 𝓘(ℝ, E) I c 0) vE) ((mfderiv 𝓘(ℝ, E) I c 0) vE)) =
        Real.sqrt (g.inner x v v) := by
      rw [hcd]
      rfl
    rw [hsq] at hmain
    rw [show vE = v from rfl] at hmain
    simpa only [Real.norm_eq_abs] using hmain

end DifferentialGeometry.Geometry
