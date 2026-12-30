module

public import DelaunayDirect.WeakPrice.Equivalence.SimultaneousValueReduction
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Filter Metric Set Topology

variable {k : ℕ} {r : ℝ} {u : Fin k → ℂ}

def realCoords (k : ℕ) : (Fin k → ℂ) ≃L[ℝ] (Fin (k + k) → ℝ) where
  toFun z := Fin.append (fun i => (z i).re) (fun i => (z i).im)
  invFun x i := ⟨x (Fin.castAdd k i), x (Fin.natAdd k i)⟩
  left_inv z := by
    funext i
    simp only [Fin.append_left, Fin.append_right, Complex.eta]
  right_inv x := Fin.append_castAdd_natAdd
  map_add' z w := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [Pi.add_apply, Fin.append_left, Fin.append_right, Complex.add_re, Complex.add_im]
  map_smul' a z := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [Pi.smul_apply, Fin.append_left, Fin.append_right, Complex.smul_re,
        Complex.smul_im, RingHom.id_apply]
  continuous_toFun := by
    apply continuous_pi
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]
      exact Complex.continuous_re.comp (continuous_apply i)
    · simp only [Fin.append_right]
      exact Complex.continuous_im.comp (continuous_apply i)
  continuous_invFun := by
    apply continuous_pi
    intro i
    have h : Continuous (fun x : Fin (k + k) → ℝ => (x (Fin.castAdd k i), x (Fin.natAdd k i))) :=
      (continuous_apply _).prodMk (continuous_apply _)
    exact Complex.equivRealProdCLM.symm.continuous.comp h

@[simp] theorem realCoords_castAdd (u : Fin k → ℂ) (i : Fin k) :
    realCoords k u (Fin.castAdd k i) = (u i).re :=
  Fin.append_left (fun j => (u j).re) (fun j => (u j).im) i

@[simp] theorem realCoords_natAdd (u : Fin k → ℂ) (i : Fin k) :
    realCoords k u (Fin.natAdd k i) = (u i).im :=
  Fin.append_right (fun j => (u j).re) (fun j => (u j).im) i

def cube (k : ℕ) (r : ℝ) : Set (Fin k → ℂ) :=
  realCoords k ⁻¹' closedBall 0 r

theorem image_cube (k : ℕ) (hr : 0 ≤ r) :
    realCoords k '' cube k r = Icc (fun _ => -r) (fun _ => r) := by
  rw [cube, image_preimage_eq _ (realCoords k).surjective, closedBall_pi _ hr]
  simp only [Pi.zero_apply, Real.closedBall_zero_eq_Icc]
  exact pi_univ_Icc (fun _ => -r) (fun _ => r)

theorem mem_cube_iff (hr : 0 ≤ r) :
    u ∈ cube k r ↔ ∀ i, |(u i).re| ≤ r ∧ |(u i).im| ≤ r := by
  rw [cube, mem_preimage, mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs]
  constructor
  · intro h i
    simpa only [realCoords_castAdd, realCoords_natAdd] using
      And.intro (h (Fin.castAdd k i)) (h (Fin.natAdd k i))
  · intro h j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [realCoords_castAdd]
      exact (h i).1
    · rw [realCoords_natAdd]
      exact (h i).2

theorem norm_le_of_mem_cube (hr : 0 ≤ r) (hu : u ∈ cube k r) : ‖u‖ ≤ 2 * r := by
  rw [two_mul, pi_norm_le_iff_of_nonneg (add_nonneg hr hr)]
  intro i
  obtain ⟨hx, hy⟩ := (mem_cube_iff hr).mp hu i
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hx hy)

theorem isCompact_cube (k : ℕ) (r : ℝ) : IsCompact (cube k r) :=
  (realCoords k).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

theorem cube_mem_nhds (k : ℕ) (hr : 0 < r) : cube k r ∈ 𝓝 0 := by
  apply (realCoords k).continuous.continuousAt.preimage_mem_nhds
  rw [map_zero]
  exact closedBall_mem_nhds _ hr

theorem frontier_cube (k : ℕ) (hr : 0 < r) :
    frontier (cube k r) = realCoords k ⁻¹' sphere 0 r := by
  rw [← frontier_closedBall _ hr.ne']
  exact ((realCoords k).toHomeomorph.preimage_frontier _).symm

theorem mem_frontier_cube_iff (hr : 0 < r) :
    u ∈ frontier (cube k r) ↔ u ∈ cube k r ∧
      ∃ j, realCoords k u j = -r ∨ realCoords k u j = r := by
  rw [frontier_cube k hr, sphere_pi _ (.inl hr), inter_comm]
  simp only [cube, mem_preimage, mem_inter_iff, mem_iUnion, Pi.zero_apply,
    Real.sphere_eq_pair _ hr.le, zero_sub, zero_add, mem_insert_iff, mem_singleton_iff,
    Function.eval]

theorem frontier_cube_nonempty (hk : 1 ≤ k) (hr : 0 < r) :
    (frontier (cube k r)).Nonempty := by
  have : Nonempty (Fin (k + k)) := ⟨⟨0, hk.trans (Nat.le_add_right _ _)⟩⟩
  rw [frontier_cube k hr]
  exact (NormedSpace.sphere_nonempty.mpr hr.le).preimage (realCoords k).surjective

variable {F : (Fin k → ℂ) → Fin k → ℂ} {y : Fin k → ℂ}

structure IsolatingCube (F : (Fin k → ℂ) → Fin k → ℂ) (r : ℝ) : Prop where
  dim : 1 ≤ k
  pos : 0 < r
  analytic : AnalyticOnNhd ℂ F (cube k r)
  zero_iff : ∀ u ∈ cube k r, F u = 0 ↔ u = 0

theorem exists_isolatingCube (hk : 1 ≤ k) (ha : AnalyticAt ℂ F 0) (h0 : F 0 = 0)
    (hi : ∀ᶠ u in 𝓝[≠] 0, F u ≠ 0) {U : Set (Fin k → ℂ)} (hU : U ∈ 𝓝 0) :
    ∃ r, IsolatingCube F r ∧ cube k r ⊆ U := by
  have he : ∀ᶠ u in 𝓝 0, u ∈ U ∧ AnalyticAt ℂ F u ∧ (F u = 0 ↔ u = 0) := by
    filter_upwards [hU, ha.eventually_analyticAt, eventually_nhdsWithin_iff.mp hi] with u hu hA h
    exact ⟨hu, hA, fun hz => by_contra fun hn => h hn hz, fun e => (congrArg F e).trans h0⟩
  obtain ⟨s, hs, h⟩ := nhds_basis_closedBall.eventually_iff.mp he
  have hsub : cube k (s / 2) ⊆ closedBall 0 s := by
    intro u hu
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_of_mem_cube (half_pos hs).le hu).trans_eq (mul_div_cancel₀ _ two_ne_zero)
  exact ⟨s / 2, ⟨hk, half_pos hs, fun _ hu => (h (hsub hu)).2.1,
    fun _ hu => (h (hsub hu)).2.2⟩, fun _ hu => (h (hsub hu)).1⟩

def boundaryMin (F : (Fin k → ℂ) → Fin k → ℂ) (r : ℝ) : ℝ :=
  sInf ((fun u => ‖F u‖) '' frontier (cube k r))

namespace IsolatingCube

variable (C : IsolatingCube F r)

include C

theorem zero_mem : (0 : Fin k → ℂ) ∈ cube k r :=
  mem_of_mem_nhds (cube_mem_nhds k C.pos)

theorem map_zero : F 0 = 0 := (C.zero_iff _ C.zero_mem).mpr rfl

theorem isLeast_boundaryMin :
    IsLeast ((fun u => ‖F u‖) '' frontier (cube k r)) (boundaryMin F r) := by
  have hc := isCompact_cube k r
  have hf := hc.isClosed.frontier_subset
  have hb := hc.of_isClosed_subset isClosed_frontier hf
  exact (hb.image_of_continuousOn (C.analytic.continuousOn.mono hf).norm).isLeast_sInf
    ((frontier_cube_nonempty C.dim C.pos).image _)

theorem boundaryMin_le (hu : u ∈ frontier (cube k r)) : boundaryMin F r ≤ ‖F u‖ :=
  C.isLeast_boundaryMin.2 (mem_image_of_mem _ hu)

theorem boundaryMin_pos : 0 < boundaryMin F r := by
  obtain ⟨u, hu, he⟩ := C.isLeast_boundaryMin.1
  rw [← he, norm_pos_iff, Ne, C.zero_iff u ((isCompact_cube k r).isClosed.frontier_subset hu)]
  rintro rfl
  exact hu.2 (mem_interior_iff_mem_nhds.mpr (cube_mem_nhds k C.pos))

theorem exists_min_norm_sub_of_notMem (hy : y ∉ F '' cube k r) :
    ∃ u ∈ cube k r, 0 < ‖F u - y‖ ∧ IsMinOn (fun v => ‖F v - y‖) (cube k r) u := by
  obtain ⟨u, hu, hm⟩ := (isCompact_cube k r).exists_isMinOn ⟨0, C.zero_mem⟩
    (C.analytic.continuousOn.sub (continuousOn_const (c := y))).norm
  exact ⟨u, hu, norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hy ⟨u, hu, e⟩), hm⟩

theorem exists_radius_of_notMem (hy : y ∉ F '' cube k r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < boundaryMin F r / 2 ∧ ∀ u ∈ cube k r, ε < ‖F u - y‖ := by
  obtain ⟨u, _, hp, hm⟩ := C.exists_min_norm_sub_of_notMem hy
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min (half_pos C.boundaryMin_pos) hp)
  obtain ⟨hb, hu⟩ := lt_min_iff.mp hlt
  exact ⟨ε, hε, hb, fun _ hv => hu.trans_le (hm hv)⟩

end IsolatingCube

theorem hasLocalImage_of_cube_cover (hk : 1 ≤ k) (ha : AnalyticAt ℂ F 0) (h0 : F 0 = 0)
    (hi : ∀ᶠ u in 𝓝[≠] 0, F u ≠ 0)
    (hcover : ∀ r, IsolatingCube F r → ball 0 (boundaryMin F r / 4) ⊆ F '' cube k r) :
    HasLocalImage F := by
  intro U hU
  obtain ⟨r, C, hsub⟩ := exists_isolatingCube hk ha h0 hi hU
  exact Metric.mem_nhds_iff.mpr ⟨_, div_pos C.boundaryMin_pos (by norm_num),
    (hcover r C).trans (image_mono hsub)⟩

end DelaunayDirect.SaturatedPrice.SimultaneousValue
