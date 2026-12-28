module

public import DelaunayStretch.Criticality.CenterRotation
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Side Set
open scoped Real Topology

def Side.rotationSign : Side → ℝ
  | upper => -1
  | lower => 1

@[simp] theorem Side.rotationSign_upper : upper.rotationSign = -1 := rfl
@[simp] theorem Side.rotationSign_lower : lower.rotationSign = 1 := rfl

namespace Disk

variable (O : Disk) (s : Side)

theorem rotateAbout_center_arcPoint (t a : ℝ) :
    rotateAbout O.center t (O.arcPoint s a) = O.arcPoint s (a + s.rotationSign * t) := by
  rw [rotateAbout_apply]
  cases s <;> refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [arcPoint, quarterTurn, x, y, Real.sin_add, Real.cos_add] <;> ring

theorem coe_arcPos_sub_rotateAbout_center {e : Pt ≃ᵃⁱ[ℝ] Pt}
    (he : LinearEquiv.det e.linear = 1) {p q : Pt} (hp : p ∈ O.circle) (hq : q ∈ O.circle)
    (t : ℝ) :
    (↑((O.map e).arcPos s (e (rotateAbout O.center t q)) -
      (O.map e).arcPos s (e p)) : Real.Angle) =
      ↑(O.arcPos s q - O.arcPos s p + s.rotationSign * t) := by
  have hr : rotateAbout O.center t q = O.arcPoint s (O.arcPos s q + s.rotationSign * t) := by
    rw [← O.rotateAbout_center_arcPoint, O.arcPoint_arcPos s hq]
  rw [hr, O.coe_arcPos_sub_map s he hp (O.arcPoint_mem_circle s _), Real.Angle.coe_sub,
    O.angle_eq_of_arcPoint_eq s (O.arcPoint_arcPos s (O.arcPoint_mem_circle s _)),
    ← Real.Angle.coe_sub, add_sub_right_comm]

end Disk

theorem eventuallyEq_of_coe_angle {T : Type*} {l : Filter T} {f g : T → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 a))
    (he : ∀ᶠ t in l, (f t : Real.Angle) = ↑(g t)) : f =ᶠ[l] g := by
  have hI : Ico (a - π) (a - π + 2 * π) ∈ 𝓝 a :=
    mem_of_superset (Ioo_mem_nhds (sub_lt_self _ Real.pi_pos)
      (show a < a - π + 2 * π by linarith [Real.pi_pos])) Ioo_subset_Ico_self
  filter_upwards [hf hI, hg hI, he] with t hf' hg' he'
  exact AddCircle.injOn_coe_Ico (2 * π) (a - π) hf' hg' he'

namespace DiskChain

variable {n : ℕ}

namespace Motion

variable {T : Type*} [TopologicalSpace T] [Zero T] {C : DiskChain n}
  (M : C.Motion T) {i : Fin (n + 1)} {t : T}

def RotatesExit (t : T) (i : Fin (n + 1)) (θ : ℝ) : Prop :=
  ∃ e : Pt ≃ᵃⁱ[ℝ] Pt, LinearEquiv.det e.linear = 1 ∧ M.disk t i = (C.disk i).map e ∧
    M.MovesGate t i.castSucc e ∧
    M.MovesGate t i.succ ((rotateAbout (C.disk i).center θ).trans e)

variable {M} {θ : ℝ}

theorem RigidAt.rotatesExit {e : Pt ≃ᵃⁱ[ℝ] Pt} (h : M.RigidAt t i e) :
    M.RotatesExit t i 0 := by
  refine ⟨e, h.direct, h.disk, h.entrance, fun s => ?_⟩
  rw [h.exit s, AffineIsometryEquiv.coe_trans, Function.comp_apply, rotateAbout_zero]

theorem RotatesExit.radius (h : M.RotatesExit t i θ) :
    (M.disk t i).radius = (C.disk i).radius := by
  obtain ⟨_, _, hd, _⟩ := h
  rw [hd]
  rfl

theorem RotatesExit.coe_arcPos_sub (h : M.RotatesExit t i θ) (s : Side) :
    (↑(M.exitArcPos t i s - M.entranceArcPos t i s) : Real.Angle) =
      ↑((C.disk i).arcPos s (C.pos (tag i.succ s)) -
        (C.disk i).arcPos s (C.pos (tag i.castSucc s)) + s.rotationSign * θ) := by
  obtain ⟨e, he, hd, ha, hb⟩ := h
  have he' : LinearEquiv.det (e.trans (M.axis t)).linear = 1 := by
    change LinearEquiv.det (e.linear.trans (M.axis t).linear) = 1
    rw [LinearEquiv.det_trans, M.det_axis, he, one_mul]
  rw [exitArcPos, entranceArcPos, alignedDisk, alignedPos, alignedPos, hd, ha s, hb s]
  exact (C.disk i).coe_arcPos_sub_rotateAbout_center s he' (C.entrance_on i s) (C.exit_on i s) θ

variable (M)

theorem eventually_weight_rail_of_rotatesExit {φ : T → ℝ} (hφ : Tendsto φ (𝓝 0) (𝓝 0))
    (hr : ∀ᶠ t in 𝓝 0, M.RotatesExit t i (φ t)) :
    ∀ᶠ t in 𝓝 0, ∀ s, M.weight t (.rail i s) - C.rail i s =
      s.rotationSign * (C.disk i).radius * φ t := by
  rw [eventually_all]
  intro s
  let a := (C.disk i).arcPos s (C.pos (tag i.succ s)) -
    (C.disk i).arcPos s (C.pos (tag i.castSucc s))
  have hf := Tendsto.sub (M.continuousAt_exitArcPos i s) (M.continuousAt_entranceArcPos i s)
  simp only [exitArcPos_zero, entranceArcPos_zero] at hf
  have hg := (hφ.const_mul s.rotationSign).const_add a
  rw [mul_zero, add_zero] at hg
  have he := eventuallyEq_of_coe_angle hf hg (hr.mono fun _ h => h.coe_arcPos_sub s)
  filter_upwards [hr, he] with t ht heq
  change M.exitArcPos t i s - M.entranceArcPos t i s = a + s.rotationSign * φ t at heq
  rw [weight, ht.radius, heq]
  change _ - (C.disk i).radius * a = _
  ring

theorem eventually_weight_eq_of_rigidExcept (hr : ∀ᶠ t in 𝓝 0, M.RigidExcept t i) :
    ∀ᶠ t in 𝓝 0, ∀ f, (∀ s, f ≠ .rail i s) → M.weight t f = C.weight f := by
  rw [eventually_all]
  rintro (⟨j, s⟩ | ⟨j⟩)
  · rw [eventually_all]
    intro hf
    have hj : j ≠ i := fun he => hf s (by rw [he])
    have h₀ : ∀ᶠ t in 𝓝 0, M.RotatesExit t j 0 := by
      filter_upwards [hr] with t ht
      obtain ⟨_, h⟩ := ht j hj
      exact h.rotatesExit
    filter_upwards [M.eventually_weight_rail_of_rotatesExit tendsto_const_nhds h₀] with t ht
    exact sub_eq_zero.mp ((ht s).trans (mul_zero _))
  · filter_upwards [hr] with t ht _
    obtain ⟨_, hg⟩ := ht.movesGate j
    exact hg.weight_rung

end Motion

variable (C : DiskChain n) (i : Fin (n + 1))

theorem centerRotation_rotatesExit (t : ℝ) : (C.centerRotation i).RotatesExit t i t := by
  have h := C.centerRotation_rotatesSuffix i
  exact ⟨AffineIsometryEquiv.refl ℝ Pt, LinearEquiv.det_refl, C.centerRotation_disk_self i t,
    h.entrance t, h.exit t⟩

theorem eventually_centerRotation_rail :
    ∀ᶠ t in 𝓝 0, ∀ s, (C.centerRotation i).weight t (.rail i s) - C.rail i s =
      s.rotationSign * (C.disk i).radius * t :=
  (C.centerRotation i).eventually_weight_rail_of_rotatesExit tendsto_id
    (Eventually.of_forall (C.centerRotation_rotatesExit i))

theorem eventually_centerRotation_weight_eq :
    ∀ᶠ t in 𝓝 0, ∀ f, (∀ s, f ≠ .rail i s) → (C.centerRotation i).weight t f = C.weight f :=
  (C.centerRotation i).eventually_weight_eq_of_rigidExcept
    (Eventually.of_forall (C.centerRotation_rotatesSuffix i).rigidExcept)

theorem eventually_centerRotation_weights :
    ∀ᶠ t in 𝓝 0,
      (C.centerRotation i).weight t (.rail i upper) = C.rail i upper - (C.disk i).radius * t ∧
      (C.centerRotation i).weight t (.rail i lower) = C.rail i lower + (C.disk i).radius * t ∧
      ∀ f, (∀ s, f ≠ .rail i s) → (C.centerRotation i).weight t f = C.weight f := by
  filter_upwards [C.eventually_centerRotation_rail i, C.eventually_centerRotation_weight_eq i]
    with t ht he
  refine ⟨?_, ?_, he⟩
  · simpa only [rotationSign_upper, neg_mul, one_mul, sub_eq_add_neg] using
      sub_eq_iff_eq_add'.mp (ht upper)
  · simpa only [rotationSign_lower, one_mul] using sub_eq_iff_eq_add'.mp (ht lower)

theorem eventually_admissible_centerRotation_iff_upper (hz : C.rail i upper = 0) :
    ∀ᶠ t in 𝓝 0, (C.centerRotation i).Admissible t ↔ t ≤ 0 := by
  filter_upwards [C.eventually_admissible_centerRotation_iff_of_tie i hz,
    C.eventually_centerRotation_weights i] with t ha hw
  rw [ha, hw.1, hz, zero_sub, ← mul_neg, mul_nonneg_iff_of_pos_left (C.disk i).radius_pos,
    neg_nonneg]

theorem eventually_admissible_centerRotation_left (hz : C.rail i upper = 0) :
    ∀ᶠ t in 𝓝[≤] 0, (C.centerRotation i).Admissible t := by
  rw [eventually_nhdsWithin_iff]
  exact (C.eventually_admissible_centerRotation_iff_upper i hz).mono fun _ h => h.mpr

theorem eventually_centerRotation_pathIncrement :
    ∀ᶠ t in 𝓝 0, ∀ (q : TerminalPath n) (s : Side), Edge.rail i s ∈ usedEdges q.val →
      pathIncrement C.weight ((C.centerRotation i).weight t) q =
        s.rotationSign * (C.disk i).radius * t := by
  filter_upwards [C.eventually_centerRotation_rail i, C.eventually_centerRotation_weight_eq i]
    with t ht he q s hs
  exact (pathIncrement_eq_rail hs he).trans (ht s)

theorem eventually_centerRotation_active_increment {s : Side}
    (hn : ¬ Critical C.weight (.rail i s.opposite)) :
    ∀ᶠ t in 𝓝 0, ∀ q, Active C.weight q →
      pathIncrement C.weight ((C.centerRotation i).weight t) q =
        s.rotationSign * (C.disk i).radius * t := by
  filter_upwards [C.eventually_centerRotation_pathIncrement i] with t ht q hq
  exact ht q s (hq.rail_mem_of_not_critical hn)

theorem eventuallyEq_centerRotation_P_sub {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    (ha : ∀ᶠ t in l, (C.centerRotation i).Admissible t) {s : Side}
    (hn : ¬ Critical C.weight (.rail i s.opposite)) :
    (fun t => (C.centerRotation i).P t - C.P) =ᶠ[l]
      fun t => s.rotationSign * (C.disk i).radius * t :=
  (C.centerRotation i).eventuallyEq_P_sub hl ha
    ((C.eventually_centerRotation_active_increment i hn).filter_mono hl)

end DiskChain
end DelaunayStretch
