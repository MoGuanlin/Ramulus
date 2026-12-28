module

public import DelaunayStretch.Criticality.UnusedGate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Side
open scoped ContDiff Topology

def rotateVector (a : ℝ) (d : Pt) : Pt :=
  Real.cos a • d + Real.sin a • quarterTurn d

@[simp] theorem rotateVector_zero (d : Pt) : rotateVector 0 d = d := by
  simp [rotateVector]

theorem rotateVector_add (a b : ℝ) (d : Pt) :
    rotateVector (a + b) d = rotateVector a (rotateVector b d) := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [rotateVector, quarterTurn, x, y, Real.sin_add, Real.cos_add] <;> ring

theorem contDiff_rotateVector (d : Pt) : ContDiff ℝ ∞ (fun a => rotateVector a d) :=
  (Real.contDiff_cos.smul_const _).add (Real.contDiff_sin.smul_const _)

theorem rotateAbout_sub_rotateAbout (A : Pt) (a : ℝ) (P Q : Pt) :
    rotateAbout A a P - rotateAbout A a Q = rotateVector a (P - Q) := by
  rw [rotateAbout_apply, rotateAbout_apply]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [rotateVector, quarterTurn, x, y] <;> ring

theorem rotateAbout_pair_sub (A B : Pt) (a b : ℝ) (P : Pt) :
    rotateAbout A a (rotateAbout B b P) - rotateAbout A a B =
      rotateVector (a + b) (P - B) := by
  rw [rotateAbout_sub_rotateAbout, rotateAbout_sub, rotateVector_add]
  rfl

namespace DiskChain

variable {n : ℕ}

theorem Motion.RotatesExit.incident {T : Type*} [TopologicalSpace T] [Zero T]
    {C : DiskChain n} {M : C.Motion T} {t : T} {i : Fin (n + 1)} {θ : ℝ}
    (h : M.RotatesExit t i θ) (s : Side) :
    M.pos t (tag i.castSucc s) ∈ (M.disk t i).circle ∧
      M.pos t (tag i.succ s) ∈ (M.disk t i).circle := by
  obtain ⟨e, _, hd, ha, hb⟩ := h
  rw [hd, ha s, hb s, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    Disk.mem_circle_map, Disk.mem_circle_map]
  refine ⟨C.entrance_on i s, ?_⟩
  have he := (rotateAbout (C.disk i).center θ).dist_map (C.pos (tag i.succ s)) (C.disk i).center
  rw [rotateAbout_self] at he
  rw [Disk.mem_circle, he]
  exact ((C.disk i).mem_circle _).mp (C.exit_on i s)

variable (C : DiskChain n) (j : Fin n) (v₁ v₂ : ℝ)

def twoStumpFrame (k : Fin (n + 2)) (t : ℝ) : Pt ≃ᵃⁱ[ℝ] Pt :=
  let e₁ := rotateAbout (C.disk j.castSucc).center (v₁ * t)
  let e₂ := rotateAbout (C.disk j.succ).center (v₂ * t)
  if k < j.castSucc.succ then AffineIsometryEquiv.refl ℝ Pt
  else if k = j.castSucc.succ then e₁ else e₂.trans e₁

theorem twoStumpFrame_before {k : Fin (n + 2)} (hk : k < j.castSucc.succ) (t : ℝ) :
    C.twoStumpFrame j v₁ v₂ k t = AffineIsometryEquiv.refl ℝ Pt := ite_eq_left hk

@[simp] theorem twoStumpFrame_gate (t : ℝ) :
    C.twoStumpFrame j v₁ v₂ j.castSucc.succ t =
      rotateAbout (C.disk j.castSucc).center (v₁ * t) := by
  simp [twoStumpFrame]

theorem twoStumpFrame_after {k : Fin (n + 2)} (hk : j.castSucc.succ < k) (t : ℝ) :
    C.twoStumpFrame j v₁ v₂ k t =
      (rotateAbout (C.disk j.succ).center (v₂ * t)).trans
        (rotateAbout (C.disk j.castSucc).center (v₁ * t)) := by
  simp only [twoStumpFrame, ite_eq_right hk.not_gt, ite_eq_right hk.ne']

@[simp] theorem twoStumpFrame_zero (k : Fin (n + 2)) (P : Pt) :
    C.twoStumpFrame j v₁ v₂ k 0 P = P := by
  unfold twoStumpFrame
  split_ifs <;> simp

theorem det_twoStumpFrame (k : Fin (n + 2)) (t : ℝ) :
    LinearEquiv.det (C.twoStumpFrame j v₁ v₂ k t).linear = 1 := by
  rcases lt_trichotomy k j.castSucc.succ with hk | rfl | hk
  · rw [C.twoStumpFrame_before j v₁ v₂ hk]
    exact LinearEquiv.det_refl
  · rw [C.twoStumpFrame_gate, det_rotateAbout]
  · rw [C.twoStumpFrame_after j v₁ v₂ hk]
    change LinearEquiv.det ((rotateAbout _ _).linear.trans (rotateAbout _ _).linear) = 1
    rw [LinearEquiv.det_trans, det_rotateAbout, det_rotateAbout, one_mul]

theorem contDiff_twoStumpFrame (k : Fin (n + 2)) (P : Pt) :
    ContDiff ℝ ∞ (fun t => C.twoStumpFrame j v₁ v₂ k t P) := by
  have hs (v : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => v * t) := contDiff_const.mul contDiff_id
  rcases lt_trichotomy k j.castSucc.succ with hk | rfl | hk
  · simp only [C.twoStumpFrame_before j v₁ v₂ hk]
    exact contDiff_const
  · simp only [C.twoStumpFrame_gate]
    exact (contDiff_rotateAbout _ P).comp (hs v₁)
  · let A := (C.disk j.castSucc).center
    let B := (C.disk j.succ).center
    have he (t : ℝ) : C.twoStumpFrame j v₁ v₂ k t P =
        rotateVector ((v₁ + v₂) * t) (P - B) + rotateAbout A (v₁ * t) B := by
      rw [C.twoStumpFrame_after j v₁ v₂ hk, AffineIsometryEquiv.coe_trans, Function.comp_apply,
        add_mul, ← rotateAbout_pair_sub A B, sub_add_cancel]
    simp only [he]
    exact ((contDiff_rotateVector _).comp (hs _)).add ((contDiff_rotateAbout _ _).comp (hs _))

def twoStumpRotation : C.Motion ℝ where
  pos t a := C.twoStumpFrame j v₁ v₂ a.level t (C.pos a)
  disk t i := (C.disk i).map (C.twoStumpFrame j v₁ v₂ i.castSucc t)
  pos_zero _ := C.twoStumpFrame_zero j v₁ v₂ _ _
  disk_zero i := by simp [Disk.map]
  continuousAt_pos _ := (C.contDiff_twoStumpFrame j v₁ v₂ _ _).continuous.continuousAt
  continuousAt_center _ := (C.contDiff_twoStumpFrame j v₁ v₂ _ _).continuous.continuousAt

theorem twoStumpRotation_movesGate (t : ℝ) (k : Fin (n + 2)) :
    (C.twoStumpRotation j v₁ v₂).MovesGate t k (C.twoStumpFrame j v₁ v₂ k t) := by
  intro s
  simp only [twoStumpRotation, level_tag]

theorem twoStumpRotation_rigid (t : ℝ) (i : Fin (n + 1)) (h₁ : i ≠ j.castSucc)
    (h₂ : i ≠ j.succ) : ∃ e, (C.twoStumpRotation j v₁ v₂).RigidAt t i e := by
  refine ⟨_, C.det_twoStumpFrame j v₁ v₂ i.castSucc t, rfl,
    C.twoStumpRotation_movesGate j v₁ v₂ t _, ?_⟩
  have he : C.twoStumpFrame j v₁ v₂ i.castSucc t = C.twoStumpFrame j v₁ v₂ i.succ t := by
    rcases Fin.succ_le_or_le_castSucc i j with hi | hi
    · have hk : j.castSucc.succ < i.castSucc := by
        rw [← Fin.castSucc_succ, Fin.castSucc_lt_castSucc_iff]
        exact lt_of_le_of_ne hi h₂.symm
      rw [C.twoStumpFrame_after j v₁ v₂ hk,
        C.twoStumpFrame_after j v₁ v₂ (hk.trans i.castSucc_lt_succ)]
    · have hk := Fin.succ_lt_succ_iff.mpr (lt_of_le_of_ne hi h₁)
      rw [C.twoStumpFrame_before j v₁ v₂ (i.castSucc_lt_succ.trans hk),
        C.twoStumpFrame_before j v₁ v₂ hk]
  rw [he]
  exact C.twoStumpRotation_movesGate j v₁ v₂ t _

theorem twoStumpRotation_disk_left (t : ℝ) :
    (C.twoStumpRotation j v₁ v₂).disk t j.castSucc = C.disk j.castSucc := by
  simp only [twoStumpRotation, C.twoStumpFrame_before j v₁ v₂ j.castSucc.castSucc_lt_succ]
  rfl

theorem twoStumpRotation_disk_right (t : ℝ) :
    (C.twoStumpRotation j v₁ v₂).disk t j.succ =
      (C.disk j.succ).map (rotateAbout (C.disk j.castSucc).center (v₁ * t)) := by
  simp only [twoStumpRotation, Fin.castSucc_succ, twoStumpFrame_gate]

theorem twoStumpRotation_rotatesExit_left (t : ℝ) :
    (C.twoStumpRotation j v₁ v₂).RotatesExit t j.castSucc (v₁ * t) := by
  refine ⟨AffineIsometryEquiv.refl ℝ Pt, LinearEquiv.det_refl,
    C.twoStumpRotation_disk_left j v₁ v₂ t, ?_, ?_⟩
  · rw [← C.twoStumpFrame_before j v₁ v₂ j.castSucc.castSucc_lt_succ t]
    exact C.twoStumpRotation_movesGate j v₁ v₂ t _
  · have h := C.twoStumpRotation_movesGate j v₁ v₂ t j.castSucc.succ
    rw [C.twoStumpFrame_gate] at h
    exact h

theorem twoStumpRotation_rotatesExit_right (t : ℝ) :
    (C.twoStumpRotation j v₁ v₂).RotatesExit t j.succ (v₂ * t) := by
  refine ⟨_, det_rotateAbout (C.disk j.castSucc).center (v₁ * t),
    C.twoStumpRotation_disk_right j v₁ v₂ t, ?_, ?_⟩
  · rw [Fin.castSucc_succ, ← C.twoStumpFrame_gate j v₁ v₂ t]
    exact C.twoStumpRotation_movesGate j v₁ v₂ t _
  · rw [← C.twoStumpFrame_after j v₁ v₂ (Fin.succ_lt_succ_iff.mpr j.castSucc_lt_succ) t]
    exact C.twoStumpRotation_movesGate j v₁ v₂ t _

theorem twoStumpRotation_incident (t : ℝ) : (C.twoStumpRotation j v₁ v₂).Incident t := by
  intro i s
  by_cases h₁ : i = j.castSucc
  · subst i
    exact (C.twoStumpRotation_rotatesExit_left j v₁ v₂ t).incident s
  by_cases h₂ : i = j.succ
  · subst i
    exact (C.twoStumpRotation_rotatesExit_right j v₁ v₂ t).incident s
  obtain ⟨_, h⟩ := C.twoStumpRotation_rigid j v₁ v₂ t i h₁ h₂
  exact h.incident s

theorem eventually_admissible_twoStumpRotation (h₁ : C.IsStump j.castSucc)
    (h₂ : C.IsStump j.succ) : ∀ᶠ t in 𝓝 0, (C.twoStumpRotation j v₁ v₂).Admissible t := by
  filter_upwards [(C.twoStumpRotation j v₁ v₂).eventually_admissible] with t ht
  apply ht (C.twoStumpRotation_incident j v₁ v₂ t)
  intro i s hz
  obtain ⟨_, h⟩ := C.twoStumpRotation_rigid j v₁ v₂ t i
    (by rintro rfl; exact (h₁ s).ne' hz) (by rintro rfl; exact (h₂ s).ne' hz)
  exact Or.inl (h.preserves_tie s hz)

theorem eventually_twoStumpRotation_throughIncrement :
    ∀ᶠ t in 𝓝 0, ∀ s, (C.twoStumpRotation j v₁ v₂).throughIncrement t j s =
      s.rotationSign * ((C.disk j.castSucc).radius * v₁ + (C.disk j.succ).radius * v₂) * t := by
  let M := C.twoStumpRotation j v₁ v₂
  have hv (v : ℝ) : Tendsto (fun t => v * t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul v
  filter_upwards [M.eventually_weight_rail_of_rotatesExit (hv v₁)
    (Eventually.of_forall (C.twoStumpRotation_rotatesExit_left j v₁ v₂)),
    M.eventually_weight_rail_of_rotatesExit (hv v₂)
    (Eventually.of_forall (C.twoStumpRotation_rotatesExit_right j v₁ v₂))] with t hl hr s
  rw [Motion.throughIncrement_eq, hl s, hr s]
  ring

theorem eventually_twoStumpRotation_throughLength
    (hb : (C.disk j.castSucc).radius * v₁ + (C.disk j.succ).radius * v₂ = 0) :
    ∀ᶠ t in 𝓝 0, ∀ s, throughLength ((C.twoStumpRotation j v₁ v₂).weight t) j s =
      throughLength C.weight j s := by
  filter_upwards [C.eventually_twoStumpRotation_throughIncrement j v₁ v₂] with t ht s
  exact sub_eq_zero.mp (by simpa only [Motion.throughIncrement, hb, mul_zero, zero_mul] using ht s)

def twoStumpVector : Fin 3 → Pt :=
  ![(C.disk j.castSucc).center - C.pos .source,
    (C.disk j.succ).center - (C.disk j.castSucc).center,
    C.pos .sink - (C.disk j.succ).center]

def twoStumpRate : Fin 3 → ℝ := ![0, v₁, v₁ + v₂]

theorem twoStumpVector_x_pos (k : Fin 3) : 0 < x (C.twoStumpVector j k) := by
  cases k using Fin.cases with
  | zero => exact sub_pos.mpr (C.center_mem_query j.castSucc).1
  | succ k =>
    revert k
    exact Fin.forall_fin_two.mpr ⟨sub_pos.mpr (C.centers j.castSucc_lt_succ),
      sub_pos.mpr (C.center_mem_query j.succ).2⟩

theorem sum_twoStumpVector : ∑ k, C.twoStumpVector j k = C.pos .sink - C.pos .source := by
  rw [Fin.sum_univ_three]
  change (C.disk j.castSucc).center - C.pos .source +
    ((C.disk j.succ).center - (C.disk j.castSucc).center) +
    (C.pos .sink - (C.disk j.succ).center) = _
  rw [sub_add_sub_cancel', sub_add_sub_cancel']

theorem sum_x_twoStumpVector : ∑ k, x (C.twoStumpVector j k) = C.L := by
  rw [Fin.sum_univ_three, C.L_eq]
  have h := C.sum_twoStumpVector j
  rw [Fin.sum_univ_three] at h
  exact congrArg x h

theorem sum_y_twoStumpVector : ∑ k, y (C.twoStumpVector j k) = 0 := by
  have h := C.sum_twoStumpVector j
  rw [Fin.sum_univ_three] at h ⊢
  exact (congrArg y h).trans (sub_eq_zero.mpr (C.sink_axis.trans C.source_axis.symm))

theorem twoStumpRotation_source (t : ℝ) :
    (C.twoStumpRotation j v₁ v₂).pos t .source = C.pos .source := by
  change C.twoStumpFrame j v₁ v₂ 0 t _ = _
  rw [C.twoStumpFrame_before j v₁ v₂ (Fin.succ_pos _)]
  rfl

theorem twoStumpRotation_sink (t : ℝ) :
    (C.twoStumpRotation j v₁ v₂).pos t .sink =
      rotateAbout (C.disk j.castSucc).center (v₁ * t)
        (rotateAbout (C.disk j.succ).center (v₂ * t) (C.pos .sink)) := by
  have hk : j.castSucc.succ < Fin.last (n + 1) := by
    rw [← Fin.castSucc_succ]
    exact Fin.castSucc_lt_last _
  change C.twoStumpFrame j v₁ v₂ (Fin.last (n + 1)) t _ = _
  rw [C.twoStumpFrame_after j v₁ v₂ hk]
  rfl

theorem twoStumpRotation_vectors (t : ℝ) :
    let M := C.twoStumpRotation j v₁ v₂
    let A := (M.disk t j.castSucc).center
    let B := (M.disk t j.succ).center
    A - M.pos t .source = C.twoStumpVector j 0 ∧
      B - A = rotateVector (v₁ * t) (C.twoStumpVector j 1) ∧
      M.pos t .sink - B = rotateVector ((v₁ + v₂) * t) (C.twoStumpVector j 2) := by
  dsimp only
  rw [C.twoStumpRotation_source, C.twoStumpRotation_sink, C.twoStumpRotation_disk_left,
    C.twoStumpRotation_disk_right, add_mul]
  exact ⟨rfl, rotateAbout_sub _ _ _, rotateAbout_pair_sub _ _ _ _ _⟩

theorem twoStumpRotation_displacement (t : ℝ) :
    (C.twoStumpRotation j v₁ v₂).pos t .sink - (C.twoStumpRotation j v₁ v₂).pos t .source =
      ∑ k, rotateVector (twoStumpRate v₁ v₂ k * t) (C.twoStumpVector j k) := by
  obtain ⟨h₀, h₁, h₂⟩ := C.twoStumpRotation_vectors j v₁ v₂ t
  rw [Fin.sum_univ_three]
  change _ = rotateVector (0 * t) (C.twoStumpVector j 0) +
    rotateVector (v₁ * t) (C.twoStumpVector j 1) +
    rotateVector ((v₁ + v₂) * t) (C.twoStumpVector j 2)
  rw [zero_mul, rotateVector_zero, ← h₀, ← h₁, ← h₂, sub_add_sub_cancel', sub_add_sub_cancel']

theorem twoStumpRotation_span (t : ℝ) :
    (C.twoStumpRotation j v₁ v₂).span t =
      ‖∑ k, rotateVector (twoStumpRate v₁ v₂ k * t) (C.twoStumpVector j k)‖ := by
  rw [Motion.span, dist_eq_norm', C.twoStumpRotation_displacement]

end DiskChain
end DelaunayStretch
