import DelaunayDirect.SaturatedTrials.Variations
import DelaunayDirect.SaturatedTrials.GuardInverse

namespace DelaunayDirect.SaturatedTrials

open Real Filter Topology GuardInverse FaceData

noncomputable section

variable {m : ℕ}

namespace Pattern

def activeGuard (P : Pattern m) (q : Variables m) (f : Fin (m + 1)) :=
  q.A f - q.B f - P.ε f * q.p f

def extendFree (P : Pattern m) (δ : P.FreeTrial → ℝ) : Fin (m + 2) → ℝ :=
  withApices 0 (fun j : Fin m =>
    if hj : |P.z j.castSucc.succ| < 1 then δ ⟨j, hj⟩ else 0) 0

theorem extendFree_free (P : Pattern m) (δ : P.FreeTrial → ℝ) (j : P.FreeTrial) :
    P.extendFree δ j.val.castSucc.succ = δ j := by
  simp only [extendFree, withApices_trial, dite_eq_left j.property]

theorem extendFree_fixed (P : Pattern m) (δ : P.FreeTrial → ℝ) (j : Fin m)
    (hj : |P.z j.castSucc.succ| = 1) : P.extendFree δ j.castSucc.succ = 0 := by
  simp only [extendFree, withApices_trial, dite_eq_right (not_lt.mpr hj.ge)]

variable {P : Pattern m} {f : Fin (m + 1)}

theorem Strict.tight_internal (h : P.Strict) (ht : P.Tight f) :
    f ≠ 0 ∧ f ≠ Fin.last m := by
  constructor
  · rintro rfl
    exact h.outer_guards.1.ne ht
  · rintro rfl
    exact h.outer_guards.2.ne ht

theorem Strict.tight_angles (h : P.Strict) (ht : P.Tight f) :
    P.A f ∈ Set.Ioo 0 π ∧ P.B f ∈ Set.Ioo 0 π := by
  obtain ⟨hi, hj⟩ := h.tight_internal ht
  have ha := h.src_interior hi
  have hb := h.dst_interior hj
  exact ⟨⟨ha.2.2.1, ha.2.2.2.1⟩, hb.2.2.1, hb.2.2.2.1⟩

end Pattern

abbrev GuardChange (P : Pattern m) :=
  (Fin m → ℝ) × (Fin m → ℝ) × (Fin (m + 1) → ℝ) × (P.FreeTrial → ℝ) × ℝ

variable {P : Pattern m} {f : Fin (m + 1)}

namespace GuardChange

variable (u : GuardChange P)

def slot : Fin (m + 1) → ℝ := Fin.cons 0 u.1
def ΔB : Fin (m + 1) → ℝ := Fin.snoc u.2.1 0
def d := u.2.2.1

def Δz := P.extendFree u.2.2.2.1

def z (i : Fin (m + 2)) := P.z i + u.Δz i

@[simp] theorem z_entry : u.z 0 = 0 := by simp [z, Δz, Pattern.extendFree]

@[simp] theorem z_exit : u.z (Fin.last (m + 1)) = 0 := by simp [z, Δz, Pattern.extendFree]

theorem z_free (j : P.FreeTrial) :
    u.z j.val.castSucc.succ = P.z j.val.castSucc.succ + u.2.2.2.1 j := by
  rw [z, Δz, P.extendFree_free]

theorem z_fixed (j : Fin m) (hj : |P.z j.castSucc.succ| = 1) :
    u.z j.castSucc.succ = P.z j.castSucc.succ := by
  rw [z, Δz, P.extendFree_fixed _ j hj, add_zero]

def input (f : Fin (m + 1)) : FaceInput :=
  (u.slot f, u.d f, P.B f + u.ΔB f, u.z f.castSucc, u.z f.succ)

theorem shared (j : Fin m) :
    (u.input j.castSucc).zOut = (u.input j.succ).zIn := by
  change u.z j.castSucc.succ = u.z j.succ.castSucc
  rw [Fin.castSucc_succ]

def A (f : Fin (m + 1)) :=
  if P.Tight f then (u.input f).start (P.ε f) (P.A f) else P.A f + u.slot f

def recover : Variables m :=
  (fun j => u.A j.succ, fun j => (u.input j.castSucc).B,
    fun f => (u.input f).turn (u.A f), P.φ 0 + u.2.2.2.2)

theorem recover_p (f : Fin (m + 1)) : u.recover.p f = (u.input f).turn (u.A f) := rfl

def Admissible := ∀ f, P.Tight f → 0 ≤ u.slot f

structure Recovered : Prop where
  regular : u.recover.Regular (P 0).w
  labels : LabelBounds u.z
  residual : ∀ f, faceResidual u.recover.A u.recover.B u.recover.p u.z f = u.d f
  active : ∀ f, P.Tight f → P.activeGuard u.recover f = u.slot f
  guards : u.recover.Guards ↔ u.Admissible

@[simp] theorem zero_slot (P : Pattern m) (f : Fin (m + 1)) :
    (0 : GuardChange P).slot f = 0 := by
  cases f using Fin.cases <;> simp [slot]

@[simp] theorem zero_ΔB (P : Pattern m) (f : Fin (m + 1)) :
    (0 : GuardChange P).ΔB f = 0 := by
  cases f using Fin.lastCases <;> simp [ΔB]

@[simp] theorem zero_z (P : Pattern m) (i : Fin (m + 2)) :
    (0 : GuardChange P).z i = P.z i := by
  cases i using Fin.cases with
  | zero => simp
  | succ f =>
    cases f using Fin.lastCases with
    | last => simp
    | cast j => simp [z, Δz, Pattern.extendFree]

theorem zero_input (P : Pattern m) (f : Fin (m + 1)) :
    (0 : GuardChange P).input f = (0, 0, P.B f, P.z f.castSucc, P.z f.succ) := by
  simp [input, d]

theorem continuous_slot (P : Pattern m) (f : Fin (m + 1)) :
    Continuous (fun u : GuardChange P => u.slot f) := by
  cases f using Fin.cases <;> simp only [slot, Fin.cons_zero, Fin.cons_succ] <;> fun_prop

theorem continuous_ΔB (P : Pattern m) (f : Fin (m + 1)) :
    Continuous (fun u : GuardChange P => u.ΔB f) := by
  cases f using Fin.lastCases <;> simp only [ΔB, Fin.snoc_last, Fin.snoc_castSucc] <;> fun_prop

theorem continuous_z (P : Pattern m) (i : Fin (m + 2)) :
    Continuous (fun u : GuardChange P => u.z i) := by
  cases i using Fin.cases with
  | zero => simp only [z_entry]; exact continuous_const
  | succ f =>
    cases f using Fin.lastCases with
    | last => simp only [Fin.succ_last, z_exit]; exact continuous_const
    | cast j =>
      by_cases hj : |P.z j.castSucc.succ| < 1
      · simp only [z, Δz, Pattern.extendFree, withApices_trial, dite_eq_left hj]
        fun_prop
      · simp only [z, Δz, Pattern.extendFree, withApices_trial, dite_eq_right hj]
        exact continuous_const

theorem continuous_input (P : Pattern m) (f : Fin (m + 1)) :
    Continuous (fun u : GuardChange P => u.input f) := by
  have hd : Continuous (fun u : GuardChange P => u.d f) := by unfold d; fun_prop
  exact (continuous_slot P f).prodMk (hd.prodMk ((continuous_const.add (continuous_ΔB P f)).prodMk
    ((continuous_z P f.castSucc).prodMk (continuous_z P f.succ))))

theorem eventually_free (P : Pattern m) :
    ∀ᶠ u in 𝓝 (0 : GuardChange P), ∀ j : P.FreeTrial, |u.z j.val.castSucc.succ| < 1 := by
  refine eventually_all.mpr fun j =>
    (continuous_z P j.val.castSucc.succ).abs.continuousAt.eventually_lt continuousAt_const ?_
  rw [zero_z]
  exact j.property

end GuardChange

namespace Pattern.Strict

variable (h : P.Strict)
include h

theorem guard_base (ht : P.Tight f) :
    ((0 : GuardChange P).input f).AtBase (P.ε f) (P.A f) (P.p f) := by
  rw [GuardChange.zero_input]
  exact .of_tight (h.tight_angles ht).1 (P.abs_ε f) (h.z_bound _) ht.turn (h.residual_zero f)

theorem recover_A (u : GuardChange P) (f : Fin (m + 1)) : u.recover.A f = u.A f := by
  cases f using Fin.cases with
  | zero =>
    have hs : ¬P.Tight 0 := h.outer_guards.1.ne
    rw [Variables.A_zero, GuardChange.A, ite_eq_right hs, h.apex_angles.1]
    simp [GuardChange.slot]
  | succ j => rw [Variables.A_succ]; rfl

theorem recover_B (u : GuardChange P) (f : Fin (m + 1)) :
    u.recover.B f = (u.input f).B := by
  cases f using Fin.lastCases with
  | last =>
    rw [Variables.B_last]
    change 0 = P.B (Fin.last m) + u.ΔB (Fin.last m)
    simp [h.apex_angles.2, GuardChange.ΔB]
  | cast j => rw [Variables.B_castSucc]; rfl

theorem recover_residual (u : GuardChange P) (f : Fin (m + 1)) :
    faceResidual u.recover.A u.recover.B u.recover.p u.z f = u.d f := by
  rw [faceResidual, h.recover_A, h.recover_B]
  exact ((u.input f).turn_iff (u.A f) _).mp rfl

theorem zero_A (f : Fin (m + 1)) : (0 : GuardChange P).A f = P.A f := by
  unfold GuardChange.A
  split
  · rename_i ht
    exact (h.guard_base ht).start_eq
  · rw [GuardChange.zero_slot, add_zero]

theorem recover_zero : (0 : GuardChange P).recover = P.coords := by
  refine Prod.ext (funext fun j => h.zero_A j.succ)
    (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun f => ?_) (add_zero _)))
  · change ((0 : GuardChange P).input j.castSucc).B = P.B j.castSucc
    rw [GuardChange.zero_input]
    rfl
  · change (0 : GuardChange P).recover.p f = P.p f
    rw [GuardChange.recover_p, h.zero_A, GuardChange.zero_input, FaceInput.turn_iff]
    exact h.residual_zero f

theorem continuousAt_guard_A (f : Fin (m + 1)) :
    ContinuousAt (fun u : GuardChange P => u.A f) 0 := by
  by_cases ht : P.Tight f
  · simp only [GuardChange.A, ite_eq_left ht]
    exact (h.guard_base ht).smooth.continuousAt.fst.comp (f := fun u : GuardChange P => u.input f)
      (GuardChange.continuous_input P f).continuousAt
  · simp only [GuardChange.A, ite_eq_right ht]
    exact continuousAt_const.add (GuardChange.continuous_slot P f).continuousAt

theorem continuousAt_guard_p (f : Fin (m + 1)) :
    ContinuousAt (fun u : GuardChange P => u.recover.p f) 0 := by
  have hc := (GuardChange.continuous_input P f).continuousAt (x := 0)
  have hb := continuous_sin.continuousAt.comp hc.snd.snd.fst
  have ha := continuous_sin.continuousAt.comp (h.continuousAt_guard_A f)
  have hz := hc.snd.snd.snd
  exact (hc.snd.fst.sub (hz.snd.mul hb)).add (hz.fst.mul ha)

theorem continuousAt_recover : ContinuousAt (GuardChange.recover (P := P)) 0 := by
  unfold GuardChange.recover
  refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ ?_))
  · exact continuousAt_pi.mpr fun j => h.continuousAt_guard_A j.succ
  · exact continuousAt_pi.mpr fun j =>
      (GuardChange.continuous_input P j.castSucc).continuousAt.snd.snd.fst
  · exact continuousAt_pi.mpr h.continuousAt_guard_p
  · fun_prop

theorem tendsto_recover :
    Tendsto GuardChange.recover (𝓝 (0 : GuardChange P)) (𝓝 P.coords) := by
  rw [← h.recover_zero]
  exact h.continuousAt_recover

theorem eventually_guard_labels : ∀ᶠ u in 𝓝 (0 : GuardChange P), LabelBounds u.z := by
  filter_upwards [GuardChange.eventually_free P] with u hu
  refine ⟨u.z_entry, u.z_exit, fun j => ?_⟩
  rcases (h.z_bound j.castSucc.succ).lt_or_eq with hj | hj
  · exact (hu ⟨j, hj⟩).le
  · rw [u.z_fixed j hj, hj]

theorem eventually_tight_guard (ht : P.Tight f) :
    ∀ᶠ u in 𝓝 (0 : GuardChange P), P.activeGuard u.recover f = u.slot f ∧
      (|u.recover.p f| ≤ u.recover.A f - u.recover.B f ↔ 0 ≤ u.slot f) := by
  have hb := h.guard_base ht
  have hl : ((0 : GuardChange P).input f).B < P.A f := by
    rw [GuardChange.zero_input]
    exact h.decrease f
  have hg := hb.eventually_guard_iff (GuardChange.zero_slot P f) hl
  have hc := (GuardChange.continuous_input P f).tendsto 0
  filter_upwards [hc.eventually hb.eventually_recover, hc.eventually hg] with u hr hu
  rw [activeGuard, h.recover_A, h.recover_B, GuardChange.recover_p, GuardChange.A, ite_eq_left ht]
  exact ⟨hr.1, hu⟩

theorem eventually_slack_guard (hs : ¬P.Tight f) :
    ∀ᶠ u in 𝓝 (0 : GuardChange P), |u.recover.p f| < u.recover.A f - u.recover.B f := by
  apply h.tendsto_recover.eventually (p := fun q => |q.p f| < q.A f - q.B f)
  apply (Variables.continuous_p f).abs.continuousAt.eventually_lt
    ((Variables.continuous_A f).sub (Variables.continuous_B f)).continuousAt
  change |P.coords.p f| < P.coords.A f - P.coords.B f
  rw [h.coords_A, h.coords_B, coords_p]
  exact lt_of_le_of_ne (h.faces f).guard hs

theorem eventually_guard_coordinates : ∀ᶠ u in 𝓝 (0 : GuardChange P), u.Recovered := by
  have hf : ∀ᶠ u in 𝓝 (0 : GuardChange P), ∀ f,
      (P.Tight f → P.activeGuard u.recover f = u.slot f) ∧
      (|u.recover.p f| ≤ u.recover.A f - u.recover.B f ↔ (P.Tight f → 0 ≤ u.slot f)) := by
    refine eventually_all.mpr fun f => ?_
    by_cases ht : P.Tight f
    · filter_upwards [h.eventually_tight_guard ht] with u hu
      exact ⟨fun _ => hu.1, ⟨fun hg _ => hu.2.mp hg, fun ha => hu.2.mpr (ha ht)⟩⟩
    · filter_upwards [h.eventually_slack_guard ht] with u hs
      simp [ht, hs.le]
  filter_upwards [h.tendsto_recover.eventually h.eventually_regular,
    h.eventually_guard_labels, hf] with u hr hz hu
  exact ⟨hr, hz, h.recover_residual u, fun f => (hu f).1, forall_congr' fun f => (hu f).2⟩

end Pattern.Strict

theorem Attainment.eventually_guard_comparison {k : ℕ} {V v : ℝ}
    {P : Pattern (k - 1)} {W : DirectModel.PhysWord} (h : Attainment V k v P W) :
    ∀ᶠ u in 𝓝 (0 : GuardChange P), u.Admissible →
      u.recover.smoothPart (P 0).w v ≤ ∑ f, u.recover.weight (P 0).w f * |u.d f| := by
  filter_upwards [h.strict.eventually_guard_coordinates,
    h.strict.tendsto_recover.eventually h.eventually_comparison] with u hu hc hg
  simpa only [Variables.cost, hu.residual] using
    sub_nonpos.mp (hc (hu.guards.mpr hg) _ hu.labels)

end

end DelaunayDirect.SaturatedTrials
