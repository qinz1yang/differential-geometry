module

public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.LocalizedWeightedDisplacement
public import DifferentialGeometry.Geometry.Metric.LargeCloudSpectralJets
public import DifferentialGeometry.Topology.Manifold.SectionZeroSetManifold
public import DifferentialGeometry.Analysis.InnerProductSpace.BufferedSectionGraphFamily
public import DifferentialGeometry.Geometry.Metric.ZeroSetCloudProximity
public import DifferentialGeometry.Analysis.InnerProductSpace.NormalGraphRescaledCoverage
public import DifferentialGeometry.Topology.Manifold.BufferedNormalGraphSubmersion
public import DifferentialGeometry.Geometry.Metric.NearestPoint.NearestSubmersionGluing

public section

set_option autoImplicit false
noncomputable section
open Set Metric DifferentialGeometry.Analysis
open scoped BigOperators NNReal ContDiff Manifold
namespace DifferentialGeometry.Geometry.Metric
universe u

theorem exists_uniform_large_cloud_displacement_jets
    (k : ℕ) (b B : ℝ) (hb : 1 ≤ b) (hB : 1 ≤ B) :
    ∃ C E : ℕ → ℝ≥0,
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [FiniteDimensional ℝ H] (S T : Set H), S ⊆ T → TotallyBounded S →
        ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
        (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
        ∀ rmin R δ : ℝ, 0 < rmin →
        (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
        0 < δ → δ * ((80 * B + 31) * b + 2) < 1 →
        (∀ x ∈ S, ∀ y ∈ S, dist y x ≤ 128 * b * max (r y) (r x) →
          r x / B ≤ r y ∧ r y ≤ B * r x) →
        (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / δ))
          ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / δ)) ≤
            ENNReal.ofReal (δ * r x)) →
        ∃ (I : Set H) (hI : I.Finite), I ⊆ S ∧
          I.PairwiseDisjoint (fun i => ball i (r i)) ∧
          (∀ x ∈ S, ∃ i ∈ I, r x ≤ 2 * r i ∧ dist x i < 3 * r i) ∧
          ((⋃ x ∈ S, ball x (8 * b * r x)) ⊆ ⋃ i ∈ I, ball i (20 * b * r i)) ∧
          let w : H → H → ℝ := fun i y => ballCutoff i (40 * b * r i) (2 * (40 * b * r i)) y /
              (∑ a ∈ hI.toFinset, ballCutoff a (40 * b * r a) (2 * (40 * b * r a)) y)
          let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2), Module.End.eigenspace
              (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
          (∀ m, ∀ x ∈ S, ∀ j ≤ m, ∀ z ∈ ball x (8 * b * r x),
            (∑ i ∈ hI.toFinset, ‖iteratedFDeriv ℝ j (w i) z‖) ≤ (C m : ℝ) / (r x) ^ j) ∧
          (∀ m, ∀ i ∈ I, ∀ j ≤ m, ∀ z ∈ ball i (30 * b * r i),
            (∑ a ∈ hI.toFinset, ‖iteratedFDeriv ℝ j (w a) z‖) ≤ (C m : ℝ) / (r i) ^ j) ∧
          (∀ x ∈ S, ContDiffOn ℝ ∞ (fun y => (Q y).starProjection) (ball x (8 * b * r x)) ∧
              (∀ z ∈ ball x (8 * b * r x), Module.finrank ℝ (Q z) = Module.finrank ℝ H - k ∧
                ‖(Q z).starProjection - (P x)ᗮ.starProjection‖ ≤ 24 * (B + 1) * δ) ∧
              ∀ m : ℕ, ∀ j ≤ m, ∀ z ∈ ball x (8 * b * r x),
                ‖iteratedFDeriv ℝ j (fun y => (Q y).starProjection - (P x)ᗮ.starProjection) z‖ ≤
                  max 4 ((resolventDerivativeBound 4 (C m) j : ℝ) / 2) *
                    (6 * (B + 1)) * δ / (r x) ^ j) ∧
          (∀ i ∈ I, ContDiffOn ℝ ∞ (fun y => (Q y).starProjection) (ball i (30 * b * r i)) ∧
              (∀ z ∈ ball i (30 * b * r i), Module.finrank ℝ (Q z) = Module.finrank ℝ H - k ∧
                ‖(Q z).starProjection - (P i)ᗮ.starProjection‖ ≤ 24 * (B + 1) * δ) ∧
              ∀ m : ℕ, ∀ j ≤ m, ∀ z ∈ ball i (30 * b * r i),
                ‖iteratedFDeriv ℝ j (fun y => (Q y).starProjection - (P i)ᗮ.starProjection) z‖ ≤
                  max 4 ((resolventDerivativeBound 4 (C m) j : ℝ) / 2) *
                    (6 * (B + 1)) * δ / (r i) ^ j) ∧
          let η : H → H := fun y => (Q y).starProjection
            (y-∑ i ∈ hI.toFinset, w i y • i)
          let Ω : Set H := ⋃ i ∈ I, ball i (30*b*r i)
          ContDiffOn ℝ ∞ (fun y => (Q y).starProjection) Ω ∧
          (∀ z ∈ Ω, Module.finrank ℝ (Q z)=Module.finrank ℝ H-k) ∧
          ContDiffOn ℝ ∞ η Ω ∧
          (∀ m, ∀ x ∈ S, ∀ j ≤ m, ∀ z ∈ ball x (8*b*r x),
            ‖iteratedFDeriv ℝ j (fun y => η y-(P x)ᗮ.starProjection (y-x)) z‖ ≤
              (E m : ℝ)*δ*r x*((r x)⁻¹)^j) ∧
          (∀ m, ∀ i ∈ I, ∀ j ≤ m, ∀ z ∈ ball i (30*b*r i),
            ‖iteratedFDeriv ℝ j (fun y => η y-(P i)ᗮ.starProjection (y-i)) z‖ ≤
              (E m : ℝ)*δ*r i*((r i)⁻¹)^j) := by
  classical
  obtain ⟨C,hbound⟩ := exists_uniform_large_cloud_spectral_projection_jets.{u} k b B hb hB
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  let D : ℝ≥0 := ⟨(80*B+31)*b, by positivity⟩
  let R₀ : ℝ≥0 := ⟨30*b, by positivity⟩
  let F : ℕ → ℕ → ℝ≥0 := fun m j =>
    ⟨max 4 ((resolventDerivativeBound 4 (C m) j : ℝ)/2)*(6*(B+1)), by positivity⟩
  let M : ℕ → ℝ≥0 := fun m => ∑ j ∈ Finset.range (m+1), F m j
  let E : ℕ → ℝ≥0 := fun m => 2^m*M m*(max R₀ 1+D*C m)+C m
  refine ⟨C,E,?_⟩
  intro H _ _ _ S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ hinterior hscale hcloud
  obtain ⟨I,hI,hIS,hdisj,hcover,htube,hcore,hselected,hsc,hss⟩ :=
    hbound H S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ hinterior hscale hcloud
  refine ⟨I,hI,hIS,hdisj,hcover,htube,?_⟩
  dsimp only
  let w : H → H → ℝ := fun i y => ballCutoff i (40*b*r i) (2*(40*b*r i)) y /
    (∑ a ∈ hI.toFinset, ballCutoff a (40*b*r a) (2*(40*b*r a)) y)
  let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1/2), Module.End.eigenspace
    (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
  let η : H → H := fun y => (Q y).starProjection (y-∑ i ∈ hI.toFinset, w i y • i)
  let Ω : Set H := ⋃ i ∈ I, ball i (30*b*r i)
  have hr (i : H) (hi : i ∈ S) : 0 < r i := hrmin.trans_le (hlower i hi)
  have hρ (i : H) (hi : i ∈ hI.toFinset) : 0 < 40*b*r i := by
    have hp := hr i (hIS (hI.mem_toFinset.mp hi))
    positivity
  have hplateau (y : H) (hy : y ∈ Ω) : ∃ i ∈ hI.toFinset, dist y i ≤ 40*b*r i := by
    obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp hy
    refine ⟨i,hI.mem_toFinset.mpr hi,?_⟩
    have hh : dist y i < 30*b*r i := hyi
    have hp := mul_pos hbpos (hr i (hIS hi))
    nlinarith
  have hwglobal (i : H) : ContDiffOn ℝ ∞ (w i) Ω :=
    contDiffOn_normalized_ballCutoff_of_cover hI.toFinset (fun i => i)
      (fun i => 40*b*r i) hρ hplateau i
  have hw1 (y : H) (hy : y ∈ Ω) : ∑ i ∈ hI.toFinset, w i y=1 :=
    sum_normalized_ballCutoffs_eq_one_of_cover hI.toFinset (fun i => i)
      (fun i => 40*b*r i) hρ (hplateau y hy)
  have hQglobal : ContDiffOn ℝ ∞ (fun y => (Q y).starProjection) Ω := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hz
    exact ((hss i hi).1.contDiffAt (isOpen_ball.mem_nhds hzi)).contDiffWithinAt
  have hrankglobal (z : H) (hz : z ∈ Ω) : Module.finrank ℝ (Q z)=Module.finrank ℝ H-k := by
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hz
    exact ((hss i hi).2.1 z hzi).1
  have hηglobal : ContDiffOn ℝ ∞ η Ω :=
    hQglobal.clm_apply (contDiffOn_id.sub
      (ContDiffOn.sum (fun i _ => (hwglobal i).smul_const i)))
  have hgeometry := large_cloud_selected_center_geometry S T hST r (fun x : S => P x)
    k (fun x => hdim x x.property) I hIS hI hdisj hr b B δ hb hB hδ hinterior hscale
      (fun x => hcloud x x.property)
  have hlocal (x : H) (hx : x ∈ S) (U : Set H) (hU : IsOpen U)
      (hU30 : U ⊆ ball x (30*b*r x)) (hUΩ : U ⊆ Ω)
      (hjets : ∀ m, ∀ j ≤ m, ∀ z ∈ U,
        ‖iteratedFDeriv ℝ j (fun y => (Q y).starProjection-(P x)ᗮ.starProjection) z‖ ≤
          max 4 ((resolventDerivativeBound 4 (C m) j : ℝ)/2)*(6*(B+1))*δ/(r x)^j)
      (hweights : ∀ m, ∀ j ≤ m, ∀ z ∈ U,
        (∑ i ∈ hI.toFinset, ‖iteratedFDeriv ℝ j (w i) z‖) ≤ (C m : ℝ)/(r x)^j) :
      ∀ m, ∀ j ≤ m, ∀ z ∈ U,
        ‖iteratedFDeriv ℝ j (fun y => η y-(P x)ᗮ.starProjection (y-x)) z‖ ≤
          (E m : ℝ)*δ*r x*((r x)⁻¹)^j := by
    have hcenters (i : H) (hi : i ∈ hI.toFinset) (ha : ∃ y ∈ U, w i y ≠ 0) :
        ‖i-x‖ ≤ D*r x ∧ ‖(P x)ᗮ.starProjection (i-x)‖ ≤ δ*r x := by
      obtain ⟨y,hy,hne⟩ := ha
      have hin : y ∈ ball i (2*(40*b*r i)) := by
        by_contra hnot
        apply hne
        change ballCutoff i (40*b*r i) (2*(40*b*r i)) y / _ = 0
        rw [ballCutoff_eq_zero_of_not_mem_ball (hρ i hi).le (by linarith [hρ i hi]) hnot,zero_div]
      have hclosed : y ∈ closedBall i (80*b*r i) := by
        have heq : 2*(40*b*r i)=80*b*r i := by ring
        rw [← heq]
        exact ball_subset_closedBall hin
      have hg := (hgeometry ⟨x,hx⟩).2 i ⟨hI.mem_toFinset.mp hi,y,hclosed,hU30 hy⟩
      refine ⟨?_,hg.2.2.2.1⟩
      change ‖i-x‖ ≤ ((80*B+31)*b)*r x
      simpa only [dist_eq_norm] using hg.2.2.1.le
    intro m j hj z hz
    have hF (q : ℕ) (hq : q ≤ m) : F m q ≤ M m :=
      Finset.single_le_sum (fun a _ => (show 0 ≤ F m a from bot_le))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
    have hwjet (q : ℕ) (hq : q ≤ m) :
        (∑ i ∈ hI.toFinset, ‖iteratedFDeriv ℝ q (w i) z‖) ≤ C m*((r x)⁻¹)^q := by
      simpa only [div_eq_mul_inv,inv_pow] using hweights m q hq z hz
    have hQjet (q : ℕ) (hq : q ≤ m) :
        ‖iteratedFDeriv ℝ q (fun y => (Q y).starProjection-(P x)ᗮ.starProjection) z‖ ≤
          M m*δ*((r x)⁻¹)^q := by
      have hf : ‖iteratedFDeriv ℝ q (fun y => (Q y).starProjection-(P x)ᗮ.starProjection) z‖ ≤
          F m q*δ*((r x)⁻¹)^q := by
        change ‖iteratedFDeriv ℝ q (fun y => (Q y).starProjection-(P x)ᗮ.starProjection) z‖ ≤
          (max 4 ((resolventDerivativeBound 4 (C m) q : ℝ)/2)*(6*(B+1)))*δ*((r x)⁻¹)^q
        simpa only [div_eq_mul_inv,inv_pow,mul_assoc] using hjets m q hq z hz
      exact hf.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hF q hq)) hδ.le)
        (pow_nonneg (inv_nonneg.mpr (hr x hx).le) _))
    have hznorm : ‖z-x‖ ≤ R₀*r x := by
      change ‖z-x‖ ≤ (30*b)*r x
      simpa only [dist_eq_norm] using (show dist z x < 30*b*r x from hU30 hz).le
    have hd := norm_iteratedFDeriv_weighted_displacement_sub_translate_le_of_active_bounds
      hI.toFinset hU (fun i _ => ((hwglobal i).mono hUΩ).of_le (by simp))
      (fun y hy => hw1 y (hUΩ hy)) ((hQglobal.mono hUΩ).of_le (by simp))
      (P x)ᗮ.starProjection (fun i => i) x hz (hr x hx) hδ.le
      (M m) (C m) D R₀ 1 hwjet hQjet
      (fun i hi ha => (hcenters i hi ha).1)
      (fun i hi ha => by simpa using (hcenters i hi ha).2) hznorm j hj
    apply hd.trans
    have hpow : (2 : ℝ)^j ≤ 2^m := pow_le_pow_right₀ (by norm_num) hj
    have hcoef : (2 : ℝ)^j*M m*(max (R₀ : ℝ) 1+D*C m)+(1 : ℝ≥0)*C m ≤ E m := by
      simp only [E,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat,
        NNReal.coe_max,NNReal.coe_one,one_mul]
      gcongr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hδ.le) (hr x hx).le)
      (pow_nonneg (inv_nonneg.mpr (hr x hx).le) _)
  refine ⟨hcore,hselected,hsc,hss,hQglobal,hrankglobal,hηglobal,?_,?_⟩
  · intro m x hx j hj z hz
    apply hlocal x hx (ball x (8*b*r x)) isOpen_ball ?_ ?_
      (hsc x hx).2.2 (fun m j hj z hz => hcore m x hx j hj z hz) m j hj z hz
    · intro y hy
      have hh : dist y x < 8*b*r x := hy
      change dist y x < 30*b*r x
      nlinarith [mul_pos hbpos (hr x hx)]
    · intro y hy
      obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp (htube (mem_iUnion₂.mpr ⟨x,hx,hy⟩))
      refine mem_iUnion₂.mpr ⟨i,hi,?_⟩
      have hh : dist y i < 20*b*r i := hyi
      change dist y i < 30*b*r i
      nlinarith [mul_pos hbpos (hr i (hIS hi))]
  · intro m i hi j hj z hz
    exact hlocal i (hIS hi) (ball i (30*b*r i)) isOpen_ball Subset.rfl
      (fun y hy => mem_iUnion₂.mpr ⟨i,hi,hy⟩)
      (hss i hi).2.2 (fun m j hj z hz => hselected m i hi j hj z hz) m j hj z hz

theorem exists_uniform_large_cloud_zero_set_manifold
    (k : ℕ) (b B : ℝ) (hb : 1 ≤ b) (hB : 1 ≤ B) :
    ∃ C E : ℕ → ℝ≥0, ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [FiniteDimensional ℝ H] (S T : Set H), S ⊆ T → TotallyBounded S →
        ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
        (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
        ∀ rmin R δ : ℝ, 0 < rmin →
        (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
        0 < δ → δ ≤ δ₀ → δ * ((80 * B + 31) * b + 2) < 1 →
        (∀ x ∈ S, ∀ y ∈ S, dist y x ≤ 128 * b * max (r y) (r x) →
          r x / B ≤ r y ∧ r y ≤ B * r x) →
        (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / δ))
          ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / δ)) ≤
            ENNReal.ofReal (δ * r x)) →
        ∃ (I : Set H) (hI : I.Finite), I ⊆ S ∧
          I.PairwiseDisjoint (fun i => ball i (r i)) ∧
          (∀ x ∈ S, ∃ i ∈ I, r x ≤ 2 * r i ∧ dist x i < 3 * r i) ∧
          ((⋃ x ∈ S, ball x (8 * b * r x)) ⊆ ⋃ i ∈ I, ball i (20 * b * r i)) ∧
          let w : H → H → ℝ := fun i y => ballCutoff i (40 * b * r i) (2 * (40 * b * r i)) y /
              (∑ a ∈ hI.toFinset, ballCutoff a (40 * b * r a) (2 * (40 * b * r a)) y)
          let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2), Module.End.eigenspace
              (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
          (∀ m, ∀ x ∈ S, ∀ j ≤ m, ∀ z ∈ ball x (8 * b * r x),
            (∑ i ∈ hI.toFinset, ‖iteratedFDeriv ℝ j (w i) z‖) ≤ (C m : ℝ) / (r x) ^ j) ∧
          (∀ m, ∀ i ∈ I, ∀ j ≤ m, ∀ z ∈ ball i (30 * b * r i),
            (∑ a ∈ hI.toFinset, ‖iteratedFDeriv ℝ j (w a) z‖) ≤ (C m : ℝ) / (r i) ^ j) ∧
          (∀ x ∈ S, ContDiffOn ℝ ∞ (fun y => (Q y).starProjection) (ball x (8 * b * r x)) ∧
              (∀ z ∈ ball x (8 * b * r x), Module.finrank ℝ (Q z) = Module.finrank ℝ H - k ∧
                ‖(Q z).starProjection - (P x)ᗮ.starProjection‖ ≤ 24 * (B + 1) * δ) ∧
              ∀ m : ℕ, ∀ j ≤ m, ∀ z ∈ ball x (8 * b * r x),
                ‖iteratedFDeriv ℝ j (fun y => (Q y).starProjection - (P x)ᗮ.starProjection) z‖ ≤
                  max 4 ((resolventDerivativeBound 4 (C m) j : ℝ) / 2) *
                    (6 * (B + 1)) * δ / (r x) ^ j) ∧
          (∀ i ∈ I, ContDiffOn ℝ ∞ (fun y => (Q y).starProjection) (ball i (30 * b * r i)) ∧
              (∀ z ∈ ball i (30 * b * r i), Module.finrank ℝ (Q z) = Module.finrank ℝ H - k ∧
                ‖(Q z).starProjection - (P i)ᗮ.starProjection‖ ≤ 24 * (B + 1) * δ) ∧
              ∀ m : ℕ, ∀ j ≤ m, ∀ z ∈ ball i (30 * b * r i),
                ‖iteratedFDeriv ℝ j (fun y => (Q y).starProjection - (P i)ᗮ.starProjection) z‖ ≤
                  max 4 ((resolventDerivativeBound 4 (C m) j : ℝ) / 2) *
                    (6 * (B + 1)) * δ / (r i) ^ j) ∧
          let η : H → H := fun y => (Q y).starProjection
            (y-∑ i ∈ hI.toFinset, w i y • i)
          let Ω : Set H := ⋃ i ∈ I, ball i (30*b*r i)
          ContDiffOn ℝ ∞ (fun y => (Q y).starProjection) Ω ∧
          (∀ z ∈ Ω, Module.finrank ℝ (Q z)=Module.finrank ℝ H-k) ∧
          ContDiffOn ℝ ∞ η Ω ∧
          (∀ m, ∀ x ∈ S, ∀ j ≤ m, ∀ z ∈ ball x (8*b*r x),
            ‖iteratedFDeriv ℝ j (fun y => η y-(P x)ᗮ.starProjection (y-x)) z‖ ≤
              (E m : ℝ)*δ*r x*((r x)⁻¹)^j) ∧
          (∀ m, ∀ i ∈ I, ∀ j ≤ m, ∀ z ∈ ball i (30*b*r i),
            ‖iteratedFDeriv ℝ j (fun y => η y-(P i)ᗮ.starProjection (y-i)) z‖ ≤
              (E m : ℝ)*δ*r i*((r i)⁻¹)^j) ∧
          let U : Set H := ⋃ i ∈ I, ball i (20*b*r i)
          let Z : Set H := {z | z ∈ U ∧ η z = 0}
          IsProperMap (fun z : Z => (⟨z.1, z.2.1⟩ : U)) ∧
            ∃ cs : ChartedSpace (Fin k → ℝ) Z,
              let _ := cs
              IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z ∧
              _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞
                (Subtype.val : Z → H) := by
  classical
  obtain ⟨C, E, hproduce⟩ := exists_uniform_large_cloud_displacement_jets.{u} k b B hb hB
  let δ₀ : ℝ := 1 / ((E 1 : ℝ) + 1)
  have hden : 0 < (E 1 : ℝ) + 1 := by positivity
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; positivity
  refine ⟨C, E, δ₀, hδ₀, ?_⟩
  intro H _ _ _ S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ hδsmall
    hinterior hscale hcloud
  obtain ⟨I, hI, hIS, hdisj, hcover, htube, hrest⟩ :=
    hproduce H S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ
      hinterior hscale hcloud
  rcases hrest with ⟨hwc, hws, hsc, hss, hQ, hQr, hη, hec, hes⟩
  refine ⟨I, hI, hIS, hdisj, hcover, htube, hwc, hws, hsc, hss,
    hQ, hQr, hη, hec, hes, ?_⟩
  let w : H → H → ℝ := fun i y => ballCutoff i (40*b*r i) (2*(40*b*r i)) y /
    (∑ a ∈ hI.toFinset, ballCutoff a (40*b*r a) (2*(40*b*r a)) y)
  let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1/2), Module.End.eigenspace
    (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
  let η : H → H := fun y => (Q y).starProjection (y-∑ i ∈ hI.toFinset, w i y • i)
  let U : Set H := ⋃ i ∈ I, ball i (20*b*r i)
  let V : I → Set H := fun i => ball (i : H) (20*b*r i)
  have hr (i : I) : 0 < r i := hrmin.trans_le (hlower i (hIS i.property))
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hV30 (i : I) : V i ⊆ ball (i : H) (30*b*r i) := by
    intro z hz
    have hh : dist z (i : H) < 20*b*r i := hz
    change dist z (i : H) < 30*b*r i
    nlinarith [mul_pos hbpos (hr i)]
  have hVU : (⋃ i : I, V i) = U := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion₂.mpr ⟨i, i.property, hi⟩
    · intro hz
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  have hηV : ContDiffOn ℝ ∞ η (⋃ i : I, V i) := by
    apply hη.mono
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion₂.mpr ⟨i, i.property, hV30 i hi⟩
  have hEδ : (E 1 : ℝ)*δ < 1 := by
    calc
      (E 1 : ℝ)*δ ≤ (E 1 : ℝ)*δ₀ :=
        mul_le_mul_of_nonneg_left hδsmall (E 1).coe_nonneg
      _ < 1 := by
        have hh : (E 1 : ℝ) / ((E 1 : ℝ)+1) < 1 :=
          (div_lt_one hden).mpr (by linarith)
        simpa only [δ₀, div_eq_mul_inv, one_mul] using hh
  have hcoef : 24*(B+1) ≤ (80*B+31)*b+2 := by
    have hB0 : 0 ≤ B := le_trans (by norm_num) hB
    have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 80*B+31)
    nlinarith
  have hgapnum : 24*(B+1)*δ < 1 := by
    calc
      24*(B+1)*δ ≤ ((80*B+31)*b+2)*δ :=
        mul_le_mul_of_nonneg_right hcoef hδ.le
      _ < 1 := by simpa only [mul_comm] using hinterior
  have hgap (i : I) (z : H) (hz : z ∈ V i) :
      ‖(Q z).starProjection-(P i)ᗮ.starProjection‖ < 1 :=
    (((hss i i.property).2.1 z (hV30 i hz)).2).trans_lt hgapnum
  have herror (i : I) (z : H) (hz : z ∈ V i) :
      ‖fderiv ℝ (fun y => η y-(P i)ᗮ.starProjection (y-(i : H))) z‖ < 1 := by
    have hh := hes 1 i i.property 1 (le_refl 1) z (hV30 i hz)
    have hbound : ‖fderiv ℝ (fun y => η y-(P i)ᗮ.starProjection (y-(i : H))) z‖ ≤
        (E 1 : ℝ)*δ := by
      calc
        _ ≤ (E 1 : ℝ)*δ*r i*(r i)⁻¹ := by
          simpa only [norm_iteratedFDeriv_one, pow_one] using hh
        _ = _ := by rw [mul_assoc, mul_inv_cancel₀ (hr i).ne', mul_one]
    exact hbound.trans_lt hEδ
  have hman := DifferentialGeometry.Topology.Manifold.exists_section_zero_set_manifold_of_open_cover
    k V (fun _ => isOpen_ball) (fun i : I => P i)
    (fun i => hdim i (hIS i.property)) (fun i : I => (i : H)) η Q hηV
    (fun _ z _ => (Q z).starProjection_apply_mem _) hgap herror
  dsimp only at hman
  rw [hVU] at hman
  exact hman

theorem exists_uniform_large_cloud_buffered_graph_manifold_with_proximity
    (k : ℕ) (b B ε : ℝ) (hb : 1 ≤ b) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ F : ℕ → ℝ, (∀ m, 0 ≤ F m) ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [FiniteDimensional ℝ H] (S T : Set H), S ⊆ T → TotallyBounded S →
        ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
        (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
        ∀ rmin R δ : ℝ, 0 < rmin →
        (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
        0 < δ → δ ≤ δ₀ → δ * ((80 * B + 31) * b + 2) < 1 →
        (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * b * max (r y) (r x) →
          r x / B ≤ r y ∧ r y ≤ B * r x) →
        (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / δ))
          ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / δ)) ≤
            ENNReal.ofReal (δ * r x)) →
        ∃ (I : Set H) (hI : I.Finite), I ⊆ S ∧
          I.PairwiseDisjoint (fun i => ball i (r i)) ∧
          (∀ x ∈ S, ∃ i ∈ I, r x ≤ 2 * r i ∧ dist x i < 3 * r i) ∧
          ((⋃ x ∈ S, ball x (8 * b * r x)) ⊆ ⋃ i ∈ I, ball i (20 * b * r i)) ∧
          let w : H → H → ℝ := fun i y => ballCutoff i (40 * b * r i) (2 * (40 * b * r i)) y /
              (∑ a ∈ hI.toFinset, ballCutoff a (40 * b * r a) (2 * (40 * b * r a)) y)
          let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2), Module.End.eigenspace
              (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
          let η : H → H := fun y => (Q y).starProjection
            (y - ∑ i ∈ hI.toFinset, w i y • i)
          let U : Set H := ⋃ i ∈ I, ball i (20 * b * r i)
          let Z : Set H := {z | z ∈ U ∧ η z = 0}
          (IsProperMap (fun z : Z => (⟨z.1, z.2.1⟩ : U)) ∧
            ∃ cs : ChartedSpace (Fin k → ℝ) Z,
              let _ := cs
              IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z ∧
              _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞
                (Subtype.val : Z → H)) ∧
          (Z ⊆ ⋃ q ∈ T, ball q (ε * r q)) ∧
          ∃ g : ∀ x : S, P x → (P x)ᗮ, ∀ x : S,
            ContDiffOn ℝ ∞ (g x) (ball 0 (4 * b * r x)) ∧
            (∀ t ∈ ball (0 : P x) (4 * b * r x), ‖g x t‖ ≤ r x / 4 ∧
              (x : H) + orthogonalCoordinateSum (P x) (t, g x t) ∈ Z) ∧
            (∀ t ∈ ball (0 : P x) (4 * b * r x),
              ∀ n ∈ closedBall (0 : (P x)ᗮ) (r x),
              η ((x : H) + orthogonalCoordinateSum (P x) (t, n)) = 0 ↔ n = g x t) ∧
            (∀ m t, t ∈ ball (0 : P x) (4 * b * r x) → ∀ j, j ≤ m →
              ‖iteratedFDeriv ℝ j (g x) t‖ ≤ F m * δ * r x * ((r x)⁻¹) ^ j) ∧
            Z ∩ ball (x : H) (3 * b * r x) =
              {z : H | ∃ t ∈ ball (0 : P x) (4 * b * r x),
                z = (x : H) + orthogonalCoordinateSum (P x) (t, g x t)} ∩
                  ball (x : H) (3 * b * r x) := by
  classical
  obtain ⟨_C, E, δman, hδman, hproduce⟩ :=
    exists_uniform_large_cloud_zero_set_manifold.{u} k b B hb hB
  obtain ⟨δgraph, hδgraph, F, hF, hgraphs⟩ :=
    exists_uniform_buffered_section_graph_family.{u, u}
      (fun m => (E m : ℝ)) (fun m => (E m).coe_nonneg)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hden : 0 < 2 * B * ((E 0 : ℝ) + 2) := by positivity
  let δprox : ℝ := ε / (2 * B * ((E 0 : ℝ) + 2))
  have hδprox : 0 < δprox := div_pos hε hden
  refine ⟨F, hF, min δman (min δgraph δprox),
    lt_min hδman (lt_min hδgraph hδprox), ?_⟩
  intro H _ _ _ S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ hδsmall
    hinterior hscale hcloud
  obtain ⟨I, hI, hIS, hdisj, hcover, htube, hrest⟩ :=
    hproduce H S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ
      (hδsmall.trans (min_le_left _ _)) hinterior
      (fun x hx y hy hxy => hscale x (hST hx) y (hST hy) hxy) hcloud
  rcases hrest with ⟨_hwc, _hws, hsc, _hss, _hQ, _hQr, hη, hec, hes, hman⟩
  refine ⟨I, hI, hIS, hdisj, hcover, htube, hman, ?_⟩
  let w : H → H → ℝ := fun i y => ballCutoff i (40*b*r i) (2*(40*b*r i)) y /
    (∑ a ∈ hI.toFinset, ballCutoff a (40*b*r a) (2*(40*b*r a)) y)
  let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1/2), Module.End.eigenspace
    (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
  let η : H → H := fun y => (Q y).starProjection (y-∑ i ∈ hI.toFinset, w i y • i)
  let U : Set H := ⋃ i ∈ I, ball i (20*b*r i)
  have hr (x : S) : 0 < r x := hrmin.trans_le (hlower x x.property)
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hU30 : U ⊆ ⋃ i ∈ I, ball i (30*b*r i) := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
    refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
    have hri : 0 < r i := hrmin.trans_le (hlower i (hIS hi))
    have hh : dist z i < 20*b*r i := hzi
    change dist z i < 30*b*r i
    nlinarith [mul_pos hbpos hri]
  have hcore (x : S) : ball (x : H) (8*b*r x) ⊆ U := by
    intro z hz
    exact htube (mem_iUnion₂.mpr ⟨x, x.property, hz⟩)
  have hηcore (x : S) : ContDiffOn ℝ ∞ η (ball (x : H) (8*b*r x)) :=
    hη.mono ((hcore x).trans hU30)
  have hcoef : 24*(B+1) ≤ (80*B+31)*b+2 := by
    have hB0 : 0 ≤ B := le_trans (by norm_num) hB
    have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 80*B+31)
    nlinarith
  have hgapnum : 24*(B+1)*δ < 1 := by
    calc
      24*(B+1)*δ ≤ ((80*B+31)*b+2)*δ :=
        mul_le_mul_of_nonneg_right hcoef hδ.le
      _ < 1 := by simpa only [mul_comm] using hinterior
  have hgap (x : S) (z : H) (hz : z ∈ ball (x : H) (8*b*r x)) :
      ‖(Q z).starProjection - (P x)ᗮ.starProjection‖ < 1 :=
    (((hsc x x.property).2.1 z hz).2).trans_lt hgapnum
  constructor
  · have hδbound : δ ≤ δprox :=
      hδsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have haccuracy : B * ((E 0 : ℝ) + 2) * δ < ε := by
      have hh : δ * (2 * B * ((E 0 : ℝ) + 2)) ≤ ε :=
        (le_div_iff₀ hden).mp hδbound
      nlinarith
    have hcoef20 : 20 * b ≤ (80 * B + 31) * b + 2 := by
      have hh := mul_le_mul_of_nonneg_right hB hbpos.le
      nlinarith
    have hinside : (20 * b) * δ < 1 := by
      calc
        _ ≤ ((80 * B + 31) * b + 2) * δ :=
          mul_le_mul_of_nonneg_right hcoef20 hδ.le
        _ < 1 := by simpa only [mul_comm] using hinterior
    have hδlt : δ < 1 := by
      have hh := mul_le_mul_of_nonneg_right hb hδ.le
      nlinarith
    have hreach : 20 * b + 2 * δ ≤ 128 * b := by nlinarith
    have herror (i : I) (z : H) (hz : z ∈ ball (i : H) ((20 * b) * r i)) :
        ‖η z - (P i)ᗮ.starProjection (z - i)‖ ≤ (E 0 : ℝ) * δ * r i := by
      have hri : 0 < r i := hrmin.trans_le (hlower i (hIS i.property))
      have hz30 : z ∈ ball (i : H) (30 * b * r i) := by
        have hh : dist z i < 20 * b * r i := hz
        change dist z i < 30 * b * r i
        nlinarith [mul_pos hbpos hri]
      simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using
        hes 0 i i.property 0 (le_refl 0) z hz30
    have hprox := zero_set_subset_variable_ball_union_of_scale_control
      I T (hIS.trans hST) r (fun i : I => P i) η
      (20 * b) (128 * b) (E 0 : ℝ) δ B ε (by positivity) (E 0).coe_nonneg
      hδ hBpos (fun i => hrmin.trans_le (hlower i (hIS i.property)))
      hinside hreach haccuracy (fun i => hcloud i (hIS i.property)) herror
      (fun x hx y hy hxy => (hscale x hx y hy hxy).1)
    intro z hz
    apply hprox
    refine ⟨?_, hz.2⟩
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz.1
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  · exact hgraphs H S (fun x : S => P x) b (fun x : S => r x)
      (fun x : S => (x : H)) U η Q δ hb hr hδ
      (hδsmall.trans ((min_le_right _ _).trans (min_le_left _ _))) hcore hηcore
      (fun _ z _ => (Q z).starProjection_apply_mem _) hgap
      (fun x m j hj z hz => hec m x x.property j hj z hz)

private theorem isProperMap_relativeSubsetInclusion
    {X : Type*} [TopologicalSpace X] (U W V : Set X)
    (hWU : W ⊆ U) (hVU : V ⊆ U)
    (hproper : IsProperMap (fun w : W => (⟨w.1, hWU w.2⟩ : U))) :
    IsProperMap (Subtype.val : {v : V | (v : X) ∈ W} → V) := by
  let f : V → U := fun v => ⟨v.1, hVU v.2⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk (fun v => hVU v.2)
  have hset : f ⁻¹' Set.range (fun w : W => (⟨w.1, hWU w.2⟩ : U)) =
      {v : V | (v : X) ∈ W} := by
    ext v
    constructor
    · rintro ⟨w, hw⟩
      have hval : (w : X) = (v : X) := congrArg Subtype.val hw
      change (v : X) ∈ W
      rw [← hval]
      exact w.2
    · intro hv
      exact ⟨⟨(v : X), hv⟩, rfl⟩
  have hclosed := hproper.isClosed_range.preimage hf
  rw [hset] at hclosed
  exact hclosed.isProperMap_subtypeVal

theorem exists_uniform_large_cloud_buffered_graph_manifold_with_coverage
    (k : ℕ) (B ε : ℝ) (hB : 1 ≤ B) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 10) :
    ∃ F : ℕ → ℝ, (∀ m, 0 ≤ F m) ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [FiniteDimensional ℝ H] (S T : Set H), S ⊆ T → TotallyBounded S →
        ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
        (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
        ∀ rmin R δ : ℝ, 0 < rmin →
        (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
        0 < δ → δ ≤ δ₀ → δ * ((80 * B + 31) * ε⁻¹ + 2) < 1 →
        (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * ε⁻¹ * max (r y) (r x) →
          r x / B ≤ r y ∧ r y ≤ B * r x) →
        (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / δ))
          ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / δ)) ≤
            ENNReal.ofReal (δ * r x)) →
        ∃ (I : Set H) (hI : I.Finite), I ⊆ S ∧
          I.PairwiseDisjoint (fun i => ball i (r i)) ∧
          (∀ x ∈ S, ∃ i ∈ I, r x ≤ 2 * r i ∧ dist x i < 3 * r i) ∧
          ((⋃ x ∈ S, ball x (8 * ε⁻¹ * r x)) ⊆ ⋃ i ∈ I, ball i (20 * ε⁻¹ * r i)) ∧
          let w : H → H → ℝ := fun i y => ballCutoff i (40 * ε⁻¹ * r i) (2 * (40 * ε⁻¹ * r i)) y /
              (∑ a ∈ hI.toFinset, ballCutoff a (40 * ε⁻¹ * r a) (2 * (40 * ε⁻¹ * r a)) y)
          let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2), Module.End.eigenspace
              (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
          let η : H → H := fun y => (Q y).starProjection
            (y - ∑ i ∈ hI.toFinset, w i y • i)
          let U : Set H := ⋃ i ∈ I, ball i (20 * ε⁻¹ * r i)
          let Z : Set H := {z | z ∈ U ∧ η z = 0}
          (IsProperMap (fun z : Z => (⟨z.1, z.2.1⟩ : U)) ∧
            ∃ cs : ChartedSpace (Fin k → ℝ) Z,
              let _ := cs
              IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z ∧
              _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞
                (Subtype.val : Z → H)) ∧
          (let N : Set H := ⋃ x ∈ S, ball x (r x);
            IsProperMap (Subtype.val : {z : N | (z : H) ∈ Z} → N)) ∧
          (Z ⊆ ⋃ q ∈ T, ball q (ε * r q)) ∧
          (∀ x ∈ S,
            hausdorffEDist (((fun y => (r x)⁻¹ • (y - x)) '' T) ∩ closedBall 0 ε⁻¹)
                (((fun y => (r x)⁻¹ • (y - x)) '' Z) ∩ closedBall 0 ε⁻¹) ≤
                ENNReal.ofReal (7 * ε / 16) ∧
              hausdorffEDist (((fun y => (r x)⁻¹ • (y - x)) '' T) ∩ ball 0 ε⁻¹)
                (((fun y => (r x)⁻¹ • (y - x)) '' Z) ∩ ball 0 ε⁻¹) ≤
                ENNReal.ofReal (7 * ε / 16)) ∧
          ∃ g : ∀ x : S, P x → (P x)ᗮ, ∀ x : S,
            ContDiffOn ℝ ∞ (g x) (ball 0 (4 * ε⁻¹ * r x)) ∧
            (∀ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x), ‖g x t‖ ≤ r x / 4 ∧
              (x : H) + orthogonalCoordinateSum (P x) (t, g x t) ∈ Z) ∧
            (∀ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x),
              ∀ n ∈ closedBall (0 : (P x)ᗮ) (r x),
              η ((x : H) + orthogonalCoordinateSum (P x) (t, n)) = 0 ↔ n = g x t) ∧
            (∀ m t, t ∈ ball (0 : P x) (4 * ε⁻¹ * r x) → ∀ j, j ≤ m →
              ‖iteratedFDeriv ℝ j (g x) t‖ ≤ F m * δ * r x * ((r x)⁻¹) ^ j) ∧
            Z ∩ ball (x : H) (3 * ε⁻¹ * r x) =
              {z : H | ∃ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x),
                z = (x : H) + orthogonalCoordinateSum (P x) (t, g x t)} ∩
                  ball (x : H) (3 * ε⁻¹ * r x) := by
  classical
  have hb : 1 ≤ ε⁻¹ := le_of_lt ((one_lt_inv₀ hε).mpr (by linarith))
  obtain ⟨F, hF, δbase, hδbase, hproduce⟩ :=
    exists_uniform_large_cloud_buffered_graph_manifold_with_proximity.{u}
      k ε⁻¹ B ε hb hB hε
  let δheight : ℝ := ε / (8 * (F 0 + 1))
  have hden : 0 < 8 * (F 0 + 1) := by have h0 := hF 0; positivity
  have hδheight : 0 < δheight := div_pos hε hden
  refine ⟨F, hF, min δbase (min (ε / 16) δheight),
    lt_min hδbase (lt_min (by positivity) hδheight), ?_⟩
  intro H _ _ _ S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ hδsmall
    hinterior hscale hcloud
  obtain ⟨I, hI, hIS, hdisj, hcover, htube, hrest⟩ :=
    hproduce H S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ
      (hδsmall.trans (min_le_left _ _)) hinterior hscale hcloud
  rcases hrest with ⟨hman, hprox, g, hg⟩
  let w : H → H → ℝ := fun i y =>
    ballCutoff i (40 * ε⁻¹ * r i) (2 * (40 * ε⁻¹ * r i)) y /
      (∑ a ∈ hI.toFinset,
        ballCutoff a (40 * ε⁻¹ * r a) (2 * (40 * ε⁻¹ * r a)) y)
  let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2),
    Module.End.eigenspace
      (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
  let η : H → H := fun y => (Q y).starProjection
    (y - ∑ i ∈ hI.toFinset, w i y • i)
  let U : Set H := ⋃ i ∈ I, ball i (20 * ε⁻¹ * r i)
  let Z : Set H := {z | z ∈ U ∧ η z = 0}
  let N : Set H := ⋃ x ∈ S, ball x (r x)
  have hNU : N ⊆ U := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
    apply htube
    refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    have hr : 0 < r x := hrmin.trans_le (hlower x hx)
    have hle : r x ≤ ε⁻¹ * r x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb hr.le
    have hh : dist z x < r x := hzx
    change dist z x < 8 * ε⁻¹ * r x
    nlinarith
  have hproperCore : IsProperMap (Subtype.val : {z : N | (z : H) ∈ Z} → N) :=
    isProperMap_relativeSubsetInclusion U Z N (fun _ hz => hz.1) hNU hman.1
  refine ⟨I, hI, hIS, hdisj, hcover, htube, hman, hproperCore, hprox, ?_, g, hg⟩
  have hδε : δ ≤ ε / 16 :=
    hδsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδbound : δ ≤ δheight :=
    hδsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hheightbudget : F 0 * δ ≤ ε / 8 := by
    have hh : δ * (8 * (F 0 + 1)) ≤ ε := (le_div_iff₀ hden).mp hδbound
    nlinarith
  intro x hx
  let xS : S := ⟨x, hx⟩
  have hr : 0 < r x := hrmin.trans_le (hlower x hx)
  have hbr : 0 < ε⁻¹ * r x := mul_pos (inv_pos.mpr hε) hr
  have htbig (t : P x) (ht : ‖t‖ ≤ r x * ε⁻¹) :
      t ∈ ball (0 : P x) (4 * ε⁻¹ * r x) := by
    rw [mem_ball, dist_zero_right]
    nlinarith
  have hgraph (t : P x) (ht : ‖t‖ ≤ r x * ε⁻¹) :
      x + orthogonalCoordinateSum (P x) (t, g xS t) ∈ Z :=
    ((hg xS).2.1 t (htbig t ht)).2
  have hheight (t : P x) (ht : ‖t‖ ≤ r x * ε⁻¹) :
      ‖g xS t‖ ≤ (ε / 8) * r x := by
    have hh := (hg xS).2.2.2.1 0 t (htbig t ht) 0 (le_refl 0)
    simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hheightbudget hr.le)
  have hsheet (z : H) (hz : z ∈ Z ∩ closedBall x (r x * ε⁻¹)) :
      ∃ t : P x, z = x + orthogonalCoordinateSum (P x) (t, g xS t) := by
    have hz3 : z ∈ ball x (3 * ε⁻¹ * r x) := by
      have hh : dist z x ≤ r x * ε⁻¹ := hz.2
      change dist z x < 3 * ε⁻¹ * r x
      nlinarith
    obtain ⟨⟨t, _ht, heq⟩, _hz⟩ :=
      (Set.ext_iff.mp (hg xS).2.2.2.2 z).mp ⟨hz.1, hz3⟩
    exact ⟨t, heq⟩
  apply hausdorffEDist_rescaled_normal_graph_truncations_le_of_accuracy_bounds
    (P x) x (g xS) T Z (r x) ε (ε / 8) δ hr hε hεsmall
    (by positivity) (le_refl _) hδ hδε hgraph hheight hsheet
  simpa only [div_eq_mul_inv] using hcloud x hx

theorem exists_uniform_large_cloud_buffered_graph_manifold_with_local_nearest_submersions
    (k : ℕ) (B ε : ℝ) (hB : 1 ≤ B) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 10) :
    ∃ F : ℕ → ℝ, (∀ m, 0 ≤ F m) ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [FiniteDimensional ℝ H] (S T : Set H), S ⊆ T → TotallyBounded S →
        ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
        (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
        ∀ rmin R δ : ℝ, 0 < rmin →
        (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
        0 < δ → δ ≤ δ₀ → δ * ((80 * B + 31) * ε⁻¹ + 2) < 1 →
        (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * ε⁻¹ * max (r y) (r x) →
          r x / B ≤ r y ∧ r y ≤ B * r x) →
        (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / δ))
          ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / δ)) ≤
            ENNReal.ofReal (δ * r x)) →
        ∃ (I : Set H) (hI : I.Finite), I ⊆ S ∧
          I.PairwiseDisjoint (fun i => ball i (r i)) ∧
          (∀ x ∈ S, ∃ i ∈ I, r x ≤ 2 * r i ∧ dist x i < 3 * r i) ∧
          ((⋃ x ∈ S, ball x (8 * ε⁻¹ * r x)) ⊆ ⋃ i ∈ I, ball i (20 * ε⁻¹ * r i)) ∧
          let w : H → H → ℝ := fun i y => ballCutoff i (40 * ε⁻¹ * r i) (2 * (40 * ε⁻¹ * r i)) y /
              (∑ a ∈ hI.toFinset, ballCutoff a (40 * ε⁻¹ * r a) (2 * (40 * ε⁻¹ * r a)) y)
          let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2), Module.End.eigenspace
              (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
          let η : H → H := fun y => (Q y).starProjection
            (y - ∑ i ∈ hI.toFinset, w i y • i)
          let U : Set H := ⋃ i ∈ I, ball i (20 * ε⁻¹ * r i)
          let Z : Set H := {z | z ∈ U ∧ η z = 0}
          (IsProperMap (fun z : Z => (⟨z.1, z.2.1⟩ : U)) ∧
            ∃ cs : ChartedSpace (Fin k → ℝ) Z,
              let _ := cs
              IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z ∧
              _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞
                (Subtype.val : Z → H) ∧
              ∀ x : S,
                let V : TopologicalSpace.Opens H := ⟨ball (x : H) (r x), isOpen_ball⟩
                ∃ p : C^∞⟮𝓘(ℝ, H), V; 𝓘(ℝ, Fin k → ℝ), Z⟯,
                  _root_.Manifold.IsSubmersion 𝓘(ℝ, H) 𝓘(ℝ, Fin k → ℝ) ∞ p ∧
                  ∀ z : V, IsMinOn (fun y => dist (z : H) y) Z (p z : H) ∧
                    (∀ y ∈ Z, IsMinOn (fun w => dist (z : H) w) Z y → y = (p z : H)) ∧
                    ‖(p z : H) - ((x : H) + (P x).starProjection ((z : H) - x))‖ ≤ ε * r x ∧
                    (let D : H →L[ℝ] H :=
                      mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (fun y : V => (p y : H)) z
                    ‖D - (P x).starProjection‖ ≤ ε)) ∧
          (let N : Set H := ⋃ x ∈ S, ball x (r x);
            IsProperMap (Subtype.val : {z : N | (z : H) ∈ Z} → N)) ∧
          (Z ⊆ ⋃ q ∈ T, ball q (ε * r q)) ∧
          (∀ x ∈ S,
            hausdorffEDist (((fun y => (r x)⁻¹ • (y - x)) '' T) ∩ closedBall 0 ε⁻¹)
                (((fun y => (r x)⁻¹ • (y - x)) '' Z) ∩ closedBall 0 ε⁻¹) ≤
                ENNReal.ofReal (7 * ε / 16) ∧
              hausdorffEDist (((fun y => (r x)⁻¹ • (y - x)) '' T) ∩ ball 0 ε⁻¹)
                (((fun y => (r x)⁻¹ • (y - x)) '' Z) ∩ ball 0 ε⁻¹) ≤
                ENNReal.ofReal (7 * ε / 16)) ∧
          ∃ g : ∀ x : S, P x → (P x)ᗮ, ∀ x : S,
            ContDiffOn ℝ ∞ (g x) (ball 0 (4 * ε⁻¹ * r x)) ∧
            (∀ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x), ‖g x t‖ ≤ r x / 4 ∧
              (x : H) + orthogonalCoordinateSum (P x) (t, g x t) ∈ Z) ∧
            (∀ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x),
              ∀ n ∈ closedBall (0 : (P x)ᗮ) (r x),
              η ((x : H) + orthogonalCoordinateSum (P x) (t, n)) = 0 ↔ n = g x t) ∧
            (∀ m t, t ∈ ball (0 : P x) (4 * ε⁻¹ * r x) → ∀ j, j ≤ m →
              ‖iteratedFDeriv ℝ j (g x) t‖ ≤ F m * δ * r x * ((r x)⁻¹) ^ j) ∧
            Z ∩ ball (x : H) (3 * ε⁻¹ * r x) =
              {z : H | ∃ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x),
                z = (x : H) + orthogonalCoordinateSum (P x) (t, g x t)} ∩
                  ball (x : H) (3 * ε⁻¹ * r x) := by
  classical
  have hb : 1 ≤ ε⁻¹ := le_of_lt ((one_lt_inv₀ hε).mpr (by linarith))
  let a : ℝ := min (1 / 100) (ε / 8)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha100 : a ≤ 1 / 100 := min_le_left _ _
  have haε : a ≤ ε / 8 := min_le_right _ _
  obtain ⟨F, hF, δbase, hδbase, hproduce⟩ :=
    exists_uniform_large_cloud_buffered_graph_manifold_with_coverage.{u} k B ε hB hε hεsmall
  have hden : 0 < F 2 + 1 := by have h2 := hF 2; positivity
  refine ⟨F, hF, min δbase (a / (F 2 + 1)),
    lt_min hδbase (div_pos ha hden), ?_⟩
  intro H _ _ _ S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ hδsmall
    hinterior hscale hcloud
  have hδgraph : δ ≤ a / (F 2 + 1) := hδsmall.trans (min_le_right _ _)
  have hsmalljet : F 2 * δ ≤ a := by
    have hh : δ * (F 2 + 1) ≤ a := (le_div_iff₀ hden).mp hδgraph
    nlinarith
  obtain ⟨I, hI, hIS, hdisj, hcover, htube, hman, hproperCore, hprox, hcoverage, g, hg⟩ :=
    hproduce H S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ
      (hδsmall.trans (min_le_left _ _)) hinterior hscale hcloud
  let w : H → H → ℝ := fun i y =>
    ballCutoff i (40 * ε⁻¹ * r i) (2 * (40 * ε⁻¹ * r i)) y /
      (∑ j ∈ hI.toFinset,
        ballCutoff j (40 * ε⁻¹ * r j) (2 * (40 * ε⁻¹ * r j)) y)
  let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2),
    Module.End.eigenspace
      (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
  let η : H → H := fun y => (Q y).starProjection
    (y - ∑ i ∈ hI.toFinset, w i y • i)
  let U : Set H := ⋃ i ∈ I, ball i (20 * ε⁻¹ * r i)
  let Z : Set H := {z | z ∈ U ∧ η z = 0}
  rcases hman with ⟨hproper, cs, hcs, hemb⟩
  let : ChartedSpace (Fin k → ℝ) Z := cs
  let : IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z := hcs
  refine ⟨I, hI, hIS, hdisj, hcover, htube,
    ⟨hproper, cs, hcs, hemb, ?_⟩, hproperCore, hprox, hcoverage, g, hg⟩
  intro x
  have hr : 0 < r x := hrmin.trans_le (hlower x x.property)
  have hbr : r x ≤ ε⁻¹ * r x := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb hr.le
  have htbig (t : P x) (ht : t ∈ ball (0 : P x) (4 * r x)) :
      t ∈ ball (0 : P x) (4 * ε⁻¹ * r x) := by
    rw [mem_ball, dist_zero_right] at ht ⊢
    nlinarith
  have hjet (j : ℕ) (hj : j ≤ 2) (t : P x)
      (ht : t ∈ ball (0 : P x) (4 * r x)) :
      ‖iteratedFDeriv ℝ j (g x) t‖ ≤ a * r x * ((r x)⁻¹) ^ j := by
    have hh := (hg x).2.2.2.1 2 t (htbig t ht) j hj
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsmalljet hr.le) (pow_nonneg (inv_nonneg.mpr hr.le) j))
  have hsmooth : ContDiffOn ℝ ∞ (g x) (ball (0 : P x) (4 * r x)) :=
    (hg x).1.mono (fun t ht => htbig t ht)
  have hvalue (t : P x) (ht : t ∈ ball (0 : P x) (4 * r x)) : ‖g x t‖ ≤ a * r x := by
    simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hjet 0 (by omega) t ht
  have hfirst (t : P x) (ht : t ∈ ball (0 : P x) (4 * r x)) : ‖fderiv ℝ (g x) t‖ ≤ a := by
    simpa only [norm_iteratedFDeriv_one, pow_one, mul_assoc,
      mul_inv_cancel₀ hr.ne', mul_one] using hjet 1 (by omega) t ht
  have hsecond (t : P x) (ht : t ∈ ball (0 : P x) (4 * r x)) :
      ‖fderiv ℝ (fderiv ℝ (g x)) t‖ ≤ a / r x := by
    have hn : ‖fderiv ℝ (fderiv ℝ (g x)) t‖ = ‖iteratedFDeriv ℝ 2 (g x) t‖ := by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rw [hn]
    calc
      _ ≤ a * r x * ((r x)⁻¹) ^ 2 := hjet 2 (by omega) t ht
      _ = a / r x := by field_simp [hr.ne']
  have hgraph (t : P x) (ht : t ∈ ball (0 : P x) (4 * r x)) :
      (x : H) + orthogonalCoordinateSum (P x) (t, g x t) ∈ Z :=
    ((hg x).2.1 t (htbig t ht)).2
  have hsheet (y : H) (hy : y ∈ Z ∩ ball (x : H) (3 * r x)) :
      ∃ t ∈ ball (0 : P x) (4 * r x),
        y = (x : H) + orthogonalCoordinateSum (P x) (t, g x t) := by
    have hybig : y ∈ ball (x : H) (3 * ε⁻¹ * r x) := by
      have hh : dist y x < 3 * r x := hy.2
      change dist y x < 3 * ε⁻¹ * r x
      nlinarith
    obtain ⟨⟨t, _ht, heq⟩, _hy⟩ :=
      (Set.ext_iff.mp (hg x).2.2.2.2 y).mp ⟨hy.1, hybig⟩
    have htproj : (P x).orthogonalProjectionOnto (y - (x : H)) = t := by
      have hid : y - (x : H) = orthogonalCoordinateSum (P x) (t, g x t) := by
        rw [heq]
        abel
      rw [hid]
      change (P x).orthogonalProjectionOnto ((t : H) + (g x t : H)) = t
      rw [map_add, (P x).orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (g x t).property, add_zero]
    have htbound : ‖t‖ ≤ ‖y - (x : H)‖ := by
      rw [← htproj]
      exact (P x).norm_orthogonalProjectionOnto_apply_le (y - (x : H))
    have htcore : t ∈ ball (0 : P x) (4 * r x) := by
      rw [mem_ball, dist_zero_right]
      have hh : ‖y - (x : H)‖ < 3 * r x := by
        simpa only [mem_ball, dist_eq_norm] using hy.2
      nlinarith
    exact ⟨t, htcore, heq⟩
  have hdim' : Module.finrank ℝ (P x) = Module.finrank ℝ (Fin k → ℝ) := by
    simpa only [Module.finrank_fin_fun] using hdim x x.property
  obtain ⟨p, hp, hnearest⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_smooth_unique_nearest_submersion_buffered_normal_graph_with_bounds
      Z hemb (P x) hdim' x (g x) (r x) a hr ha100 hsmooth hvalue hfirst hsecond hgraph hsheet
  refine ⟨p, hp, ?_⟩
  intro z
  rcases hnearest z with ⟨hmin, huniq, hv, hd⟩
  refine ⟨hmin, huniq, hv.trans ?_, hd.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith : 3 * a ≤ ε) hr.le
  · linarith

theorem exists_uniform_large_cloud_buffered_graph_manifold_with_nearest_submersion
    (k : ℕ) (B ε : ℝ) (hB : 1 ≤ B) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 10) :
    ∃ F : ℕ → ℝ, (∀ m, 0 ≤ F m) ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [FiniteDimensional ℝ H] (S T : Set H), S ⊆ T → TotallyBounded S →
        ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
        (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
        ∀ rmin R δ : ℝ, 0 < rmin →
        (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
        0 < δ → δ ≤ δ₀ → δ * ((80 * B + 31) * ε⁻¹ + 2) < 1 →
        (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * ε⁻¹ * max (r y) (r x) →
          r x / B ≤ r y ∧ r y ≤ B * r x) →
        (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / δ))
          ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / δ)) ≤
            ENNReal.ofReal (δ * r x)) →
        ∃ (I : Set H) (hI : I.Finite), I ⊆ S ∧
          I.PairwiseDisjoint (fun i => ball i (r i)) ∧
          (∀ x ∈ S, ∃ i ∈ I, r x ≤ 2 * r i ∧ dist x i < 3 * r i) ∧
          ((⋃ x ∈ S, ball x (8 * ε⁻¹ * r x)) ⊆ ⋃ i ∈ I, ball i (20 * ε⁻¹ * r i)) ∧
          let w : H → H → ℝ := fun i y => ballCutoff i (40 * ε⁻¹ * r i) (2 * (40 * ε⁻¹ * r i)) y /
              (∑ a ∈ hI.toFinset, ballCutoff a (40 * ε⁻¹ * r a) (2 * (40 * ε⁻¹ * r a)) y)
          let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2), Module.End.eigenspace
              (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
          let η : H → H := fun y => (Q y).starProjection
            (y - ∑ i ∈ hI.toFinset, w i y • i)
          let U : Set H := ⋃ i ∈ I, ball i (20 * ε⁻¹ * r i)
          let Z : Set H := {z | z ∈ U ∧ η z = 0}
          (IsProperMap (fun z : Z => (⟨z.1, z.2.1⟩ : U)) ∧
            ∃ cs : ChartedSpace (Fin k → ℝ) Z,
              let _ := cs
              IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z ∧
              _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞
                (Subtype.val : Z → H) ∧
              let V : S → TopologicalSpace.Opens H := fun x => ⟨ball (x : H) (r x), isOpen_ball⟩
              let Ω : TopologicalSpace.Opens H :=
                ⟨⋃ x, (V x : Set H), isOpen_iUnion (fun x => (V x).isOpen)⟩
              ∃ p : C^∞⟮𝓘(ℝ, H), Ω; 𝓘(ℝ, Fin k → ℝ), Z⟯,
                _root_.Manifold.IsSubmersion 𝓘(ℝ, H) 𝓘(ℝ, Fin k → ℝ) ∞ p ∧
                (∀ z : Ω, IsMinOn (fun y => dist (z : H) y) Z (p z : H) ∧
                  (∀ y ∈ Z, IsMinOn (fun w => dist (z : H) w) Z y → y = (p z : H))) ∧
                ∀ x : S, ∀ z : V x,
                  ‖(p ⟨(z : H), mem_iUnion.mpr ⟨x, z.property⟩⟩ : H) -
                    ((x : H) + (P x).starProjection ((z : H) - x))‖ ≤ ε * r x ∧
                  (let D : H →L[ℝ] H :=
                    mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (fun y : Ω => (p y : H))
                      ⟨(z : H), mem_iUnion.mpr ⟨x, z.property⟩⟩
                  ‖D - (P x).starProjection‖ ≤ ε)) ∧
          (let N : Set H := ⋃ x ∈ S, ball x (r x);
            IsProperMap (Subtype.val : {z : N | (z : H) ∈ Z} → N)) ∧
          (Z ⊆ ⋃ q ∈ T, ball q (ε * r q)) ∧
          (∀ x ∈ S,
            hausdorffEDist (((fun y => (r x)⁻¹ • (y - x)) '' T) ∩ closedBall 0 ε⁻¹)
                (((fun y => (r x)⁻¹ • (y - x)) '' Z) ∩ closedBall 0 ε⁻¹) ≤
                ENNReal.ofReal (7 * ε / 16) ∧
              hausdorffEDist (((fun y => (r x)⁻¹ • (y - x)) '' T) ∩ ball 0 ε⁻¹)
                (((fun y => (r x)⁻¹ • (y - x)) '' Z) ∩ ball 0 ε⁻¹) ≤
                ENNReal.ofReal (7 * ε / 16)) ∧
          ∃ g : ∀ x : S, P x → (P x)ᗮ, ∀ x : S,
            ContDiffOn ℝ ∞ (g x) (ball 0 (4 * ε⁻¹ * r x)) ∧
            (∀ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x), ‖g x t‖ ≤ r x / 4 ∧
              (x : H) + orthogonalCoordinateSum (P x) (t, g x t) ∈ Z) ∧
            (∀ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x),
              ∀ n ∈ closedBall (0 : (P x)ᗮ) (r x),
              η ((x : H) + orthogonalCoordinateSum (P x) (t, n)) = 0 ↔ n = g x t) ∧
            (∀ m t, t ∈ ball (0 : P x) (4 * ε⁻¹ * r x) → ∀ j, j ≤ m →
              ‖iteratedFDeriv ℝ j (g x) t‖ ≤ F m * δ * r x * ((r x)⁻¹) ^ j) ∧
            Z ∩ ball (x : H) (3 * ε⁻¹ * r x) =
              {z : H | ∃ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x),
                z = (x : H) + orthogonalCoordinateSum (P x) (t, g x t)} ∩
                  ball (x : H) (3 * ε⁻¹ * r x) := by
  classical
  obtain ⟨F, hF, δ₀, hδ₀, hproduce⟩ :=
    exists_uniform_large_cloud_buffered_graph_manifold_with_local_nearest_submersions.{u}
      k B ε hB hε hεsmall
  refine ⟨F, hF, δ₀, hδ₀, ?_⟩
  intro H _ _ _ S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ hδsmall
    hinterior hscale hcloud
  obtain ⟨I, hI, hIS, hdisj, hcover, htube, hman, hproperCore, hprox, hcoverage, g, hg⟩ :=
    hproduce H S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ hδsmall
      hinterior hscale hcloud
  let w : H → H → ℝ := fun i y =>
    ballCutoff i (40 * ε⁻¹ * r i) (2 * (40 * ε⁻¹ * r i)) y /
      (∑ j ∈ hI.toFinset,
        ballCutoff j (40 * ε⁻¹ * r j) (2 * (40 * ε⁻¹ * r j)) y)
  let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2),
    Module.End.eigenspace
      (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
  let η : H → H := fun y => (Q y).starProjection
    (y - ∑ i ∈ hI.toFinset, w i y • i)
  let U : Set H := ⋃ i ∈ I, ball i (20 * ε⁻¹ * r i)
  let Z : Set H := {z | z ∈ U ∧ η z = 0}
  rcases hman with ⟨hproper, cs, hcs, hemb, hlocal⟩
  let : ChartedSpace (Fin k → ℝ) Z := cs
  let : IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z := hcs
  let V : S → TopologicalSpace.Opens H := fun x => ⟨ball (x : H) (r x), isOpen_ball⟩
  let Ω : TopologicalSpace.Opens H :=
    ⟨⋃ x, (V x : Set H), isOpen_iUnion (fun x => (V x).isOpen)⟩
  choose p hp hnearest using hlocal
  obtain ⟨q, hq, hqnearest, hagree⟩ :=
    DifferentialGeometry.Geometry.Metric.NearestPoint.exists_smooth_unique_nearest_submersion_iUnion_of_local
      V Z p hp (fun x z => ⟨(hnearest x z).1, (hnearest x z).2.1⟩)
  refine ⟨I, hI, hIS, hdisj, hcover, htube,
    ⟨hproper, cs, hcs, hemb, q, hq, hqnearest, ?_⟩, hproperCore, hprox, hcoverage, g, hg⟩
  intro x z
  have hincl : V x ≤ Ω := fun _ hz => mem_iUnion.mpr ⟨x, hz⟩
  have heq : ((fun y : Ω => (q y : H)) ∘ TopologicalSpace.Opens.inclusion hincl) =
      (fun y : V x => (p x y : H)) := by
    funext y
    exact congrArg Subtype.val (hagree x y)
  have hqsmooth : ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, H) ∞ (fun y : Ω => (q y : H)) :=
    hemb.contMDiff.comp q.contMDiff
  let Dlocal : H →L[ℝ] H :=
    mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (fun y : V x => (p x y : H)) z
  let Dglobal : H →L[ℝ] H :=
    mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (fun y : Ω => (q y : H))
      (TopologicalSpace.Opens.inclusion hincl z)
  have hd : Dlocal = Dglobal := by
    have hc := mfderiv_comp z (hqsmooth.mdifferentiableAt (by simp))
      ((contMDiff_inclusion (n := ∞) hincl).mdifferentiableAt (by simp))
    rw [heq, DifferentialGeometry.mfderiv_opens_incl] at hc
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun A => A v) hc
  constructor
  · rw [hagree x z]
    exact (hnearest x z).2.2.1
  · have hbound : ‖Dlocal - (P x).starProjection‖ ≤ ε := (hnearest x z).2.2.2
    have hnorm : ‖Dlocal - (P x).starProjection‖ = ‖Dglobal - (P x).starProjection‖ :=
      congrArg (fun A : H →L[ℝ] H => ‖A - (P x).starProjection‖) hd
    change ‖Dglobal - (P x).starProjection‖ ≤ ε
    exact hnorm ▸ hbound

end DifferentialGeometry.Geometry.Metric
