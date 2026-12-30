import DelaunayDirect.MinimalFailure.JumpResiduals

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Variations Filter
open JumpPropagation (Trial decrease)
open scoped Topology
noncomputable section

variable {V : ℝ} {p : List Bool} {u : Row p} {j : Trial p}

structure TrialVariation.Neighbors (j : Trial p) where
  left : Fin p.length
  right : Fin p.length
  left_face : p[left] = true
  right_face : p[right] = true
  left_end : left.succ = j.1.castSucc
  right_start : right.castSucc = j.1.succ

open TrialVariation

def ProjectedMaximum.trial_neighbors
    (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (j : Trial p) : Neighbors j := by
  obtain ⟨ha, hb, _⟩ := h.trial_cuts j
  have pos : 0 < j.1.val := Nat.pos_of_ne_zero (fun e => ha (Fin.ext e))
  have lt : j.1.val + 1 < p.length := (Fin.le_last j.1.succ).lt_of_ne hb
  let i : Fin p.length := ⟨j.1.val - 1, by omega⟩
  have eq : i.val + 1 = j.1.val := Nat.sub_add_cancel pos
  refine ⟨i, ⟨j.1.val + 1, lt⟩, ?_, ?_, Fin.ext eq, rfl⟩
  · have ht : p[i.val + 1]'(eq.trans_lt j.1.isLt) = false := by simp only [eq]; exact j.2
    exact Bool.eq_true_of_not_eq_false fun e =>
      List.isChain_iff_getElem.mp h.alternating_pattern i.val (eq.trans_lt j.1.isLt)
        (e.trans ht.symm)
  · exact Bool.eq_true_of_not_eq_false fun e =>
      List.isChain_iff_getElem.mp h.alternating_pattern j.1.val lt (j.2.trans e.symm)

namespace TrialVariation

theorem Neighbors.distinct (n : Neighbors j) : n.left ≠ n.right := by
  have hl : n.left.val + 1 = j.1.val := congrArg Fin.val n.left_end
  have hr : n.right.val = j.1.val + 1 := congrArg Fin.val n.right_start
  omega

def width (u : Row p) (j : Trial p) : ℝ := x (decode (u j.1.castSucc))

def increments (u : Row p) (n : Neighbors j) (τ : ℝ) : Input p :=
  IncrementVariation.vary
    (IncrementVariation.vary (base p u) n.left (-(τ / (u j.1.castSucc).1)))
    n.right (τ / (u j.1.succ).1)

def vary (u : Row p) (n : Neighbors j) (τ : ℝ) : Input p :=
  { increments u n τ with ratio := fun a => (base p u).ratio a +
      if a = j.1.castSucc ∨ a = j.1.succ then τ / width u j else 0 }

theorem vary_zero (u : Row p) (n : Neighbors j) : vary u n 0 = base p u := by
  simp [vary, increments, IncrementVariation.vary_zero]

theorem inc (u : Row p) (n : Neighbors j) (τ : ℝ) (i : Fin p.length) :
    (vary u n τ).inc i = (base p u).inc i -
      (if i = n.left then τ / (u i.succ).1 else 0) +
      (if i = n.right then τ / (u i.castSucc).1 else 0) := by
  by_cases hl : i = n.left
  · subst i
    simp [vary, increments, IncrementVariation.vary, n.distinct, n.left_end, sub_eq_add_neg]
  by_cases hr : i = n.right
  · subst i
    simp [vary, increments, IncrementVariation.vary, hl, n.right_start]
  simp [vary, increments, IncrementVariation.vary, hl, hr]

structure Admissible (u : Row p) (n : Neighbors j) (τ : ℝ) : Prop where
  bound : |(base p u).ratio j.1.castSucc + τ / width u j| ≤ 1
  left : |(base p u).inc n.left - τ / (u j.1.castSucc).1| ≤ decrease u n.left
  right : |(base p u).inc n.right + τ / (u j.1.succ).1| ≤ decrease u n.right

theorem allowed {n : Neighbors j} {τ : ℝ} (hv : Allowed (base p u))
    (ok : Admissible u n τ) : Allowed (vary u n τ) := by
  refine ⟨hv.entry, hv.exit, ?_, ?_, ?_, ?_⟩
  · have ha : j.1.castSucc ≠ 0 := n.left_end ▸ n.left.succ_ne_zero
    have hb : j.1.succ ≠ Fin.last p.length := n.right_start ▸ n.right.castSucc_ne_last
    simp only [vary, Ne.symm ha, Ne.symm hb, Ne.symm j.1.succ_ne_zero,
      Ne.symm j.1.castSucc_ne_last, or_self, ite_false, add_zero, hv.apices, and_self]
  · intro a
    simp only [vary]
    split
    · rename_i h
      rcases h with rfl | rfl
      · exact ok.bound
      · rw [← hv.common _ j.2]; exact ok.bound
    · rw [add_zero]; exact hv.bound a
  · intro i hi
    rw [inc]
    change _ ≤ decrease u i
    by_cases hl : i = n.left
    · subst i; simpa only [ite_true, n.distinct, ite_false, add_zero, n.left_end] using ok.left
    by_cases hr : i = n.right
    · subst i; simpa only [hl, ite_false, ite_true, sub_zero, n.right_start] using ok.right
    rw [ite_eq_right hl, ite_eq_right hr, sub_zero, add_zero]
    exact hv.guard i hi
  · intro i hi
    have hl : i ≠ n.left := fun e => by rw [e, n.left_face] at hi; contradiction
    have hr : i ≠ n.right := fun e => by rw [e, n.right_face] at hi; contradiction
    have hs : i.castSucc ≠ j.1.succ := by rw [← n.right_start]; exact mt Fin.castSucc_inj.mp hr
    have hd : i.succ ≠ j.1.castSucc := by rw [← n.left_end]; exact mt Fin.succ_inj.mp hl
    simp only [vary, hs, hd, or_false, false_or, Fin.castSucc_inj, Fin.succ_inj, hv.common i hi]

theorem approaches (u : Row p) (n : Neighbors j) {T : Type*} {F : Filter T} {τ : T → ℝ}
    (lim : Tendsto τ F (𝓝 0)) : Approaches (fun t => vary u n (τ t)) F u := by
  refine ⟨fun _ => tendsto_const_nhds, ?_, ?_⟩
  · intro i _
    have hc : Continuous (fun s => (vary u n s).inc i) := by
      simp only [inc]
      split_ifs <;> fun_prop
    simpa only [Function.comp_def, vary_zero] using (hc.tendsto 0).comp lim
  · intro a
    have hc : Continuous (fun s => (vary u n s).ratio a) := by
      simp only [vary]
      split_ifs <;> fun_prop
    simpa only [Function.comp_def, vary_zero] using (hc.tendsto 0).comp lim

def velocity (u : Row p) (n : Neighbors j) (a : Fin (p.length + 1)) : ℝ :=
  (if n.left.val < a.val then -(u j.1.castSucc).1⁻¹ else 0) +
  (if n.right.val < a.val then (u j.1.succ).1⁻¹ else 0)

end TrialVariation

namespace ProjectedMaximum

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
include h

theorem trial_width (j : Trial p) :
    0 < width u j ∧ width u j = x (decode (u j.1.succ)) := by
  have hm := (step_at h.path j.1).1
  rw [j.2, step] at hm
  have ht := (h.shortest.move hm).1
  exact ⟨mul_pos (h.cut_weight_pos _) ht.2.2.2.2.1, (ClosedTrial.equations ht).width⟩

variable (n : Neighbors j) (τ : ℝ)

theorem trial_base :
    (vary u n 0).raw u = u ∧ Heights.reconstruct p ((vary u n 0).raw u) = u := by
  rw [vary_zero, h.raw_base, h.heights_base]
  exact ⟨rfl, rfl⟩

theorem trial_propagation (a : Fin (p.length + 1)) :
    let r := (vary u n τ).raw u
    (r a).1 = (u a).1 ∧ (r a).2.1 = (u a).2.1 + τ * velocity u n a := by
  let r := (increments u n τ).raw u
  change (r a).1 = (u a).1 ∧ (r a).2.1 = (u a).2.1 + τ * velocity u n a
  dsimp only [r, increments]
  rw [IncrementVariation.raw_vary _ _ _ n.right_face,
    IncrementVariation.raw_vary _ _ _ n.left_face, h.raw_base]
  simp only [IncrementVariation.shift, Heights.rotate, velocity, div_eq_mul_inv]
  split_ifs <;> simp only [true_and] <;> ring

theorem trial_label (a : Fin (p.length + 1)) :
    let r := (vary u n τ).raw u
    (r a).2.2.2.1 = (u a).2.2.2.1 +
      if a = j.1.castSucc ∨ a = j.1.succ then τ / (u a).1 else 0 := by
  change ((base p u).ratio a + _) * sin ((base p u).t a) = _
  rw [add_mul, (h.ratio_at a).2]
  split
  · rename_i ha
    have hx : width u j = (u a).1 * sin ((base p u).t a) := by
      rcases ha with rfl | rfl
      · rfl
      · exact (h.trial_width j).2
    have hs := (h.trial_width j).1
    rw [hx] at hs ⊢
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ (right_ne_zero_of_mul hs.ne')]
  · rw [zero_mul]

theorem trial_scaled_label (a : Fin (p.length + 1)) :
    let r := (vary u n τ).raw u
    D (decode (r a)) = D (decode (u a)) +
      if a = j.1.castSucc ∨ a = j.1.succ then τ else 0 := by
  dsimp only [D, decode]
  rw [(h.trial_propagation n τ a).1, h.trial_label n τ a, mul_add]
  split <;> simp [mul_div_cancel₀ _ (h.cut_weight_pos a).ne']

variable (hV : 159 / 100 ≤ V)
include hV

theorem trial_face_alpha {i : Fin p.length} (hi : p[i] = true) :
    let r := (vary u n τ).raw u
    (decode (r i.succ)).2.alpha = (decode (r i.castSucc)).2.alpha := by
  have ne : i ≠ j.1 := by intro e; rw [e, j.2] at hi; contradiction
  have src : (i.castSucc = j.1.castSucc ∨ i.castSucc = j.1.succ) ↔ i = n.right := by
    rw [Fin.castSucc_inj, or_iff_right ne, ← n.right_start, Fin.castSucc_inj]
  have dst : (i.succ = j.1.castSucc ∨ i.succ = j.1.succ) ↔ i = n.left := by
    rw [Fin.succ_inj, or_iff_left ne, ← n.left_end, Fin.succ_inj]
  have old := h.face_alpha_at hV hi
  have new := ((vary u n τ).face u i hi).2
  rw [inc] at new
  dsimp only [base] at new
  dsimp only [PhysState.alpha, decode] at old ⊢
  simp only [h.trial_label n τ, src, dst]
  linarith only [old, new]

theorem trial_face_fifteen {i : Fin p.length} (hi : p[i] = true) :
    let v := vary u n τ
    let r := v.raw u
    v.inc i = v.ratio i.castSucc * sin (v.t i.castSucc) - v.ratio i.succ * sin (v.t i.succ) ∧
      faceGain (decode (r i.castSucc)).2 (decode (r i.succ)).2 = decrease u i := by
  have ha := h.trial_face_alpha n τ hV hi
  have eq := AngleVariation.raw_residual (vary u n τ) u hi
  dsimp only at eq ⊢
  rw [ha, sub_self] at eq
  refine ⟨by linarith only [eq], ?_⟩
  rw [faceGain, ha, sub_self, abs_zero, sub_zero]
  rfl

theorem trial_gain :
    totalFaceGain (moves p ((vary u n τ).raw u)) = totalFaceGain (moves p u) := by
  rw [JumpPropagation.total_faces, JumpPropagation.total_faces]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hf := (Finset.mem_filter.mp hi).2
  rw [AngleVariation.moveAt, AngleVariation.moveAt, hf, step, step,
    MoveStep.faceContrib, MoveStep.faceContrib, (h.trial_propagation n τ _).1,
    (h.trial_face_fifteen n τ hV hf).2, faceGain, h.face_alpha_at hV hf,
    sub_self, abs_zero, sub_zero]
  rfl

theorem trial_near {T : Type*} {F : Filter T} {s : T → ℝ}
    (lim : Tendsto s F (𝓝 0)) (ok : ∀ᶠ t in F, Admissible u n (s t)) :
    let r := fun t => (vary u n (s t)).raw u
    let d := fun t => Heights.reconstruct p (r t)
    Tendsto r F (𝓝 u) ∧ Tendsto d F (𝓝 u) ∧ ∀ᶠ t in F,
      Feasible p (d t) ∧ totalFaceGain (moves p (d t)) = totalFaceGain (moves p u) ∧
        ∀ i : Fin p.length, p[i] = true →
          (decode (d t i.succ)).2.alpha = (decode (d t i.castSucc)).2.alpha := by
  intro r d
  have hv := approaches u n lim
  have hr : Tendsto r F (𝓝 u) := h.raw_limit hv
  refine ⟨hr, h.heights_limit hr, ?_⟩
  have hc := (h.local_comparison hV hv (ok.mono fun _ ht => allowed h.base_allowed ht)).2
  filter_upwards [hc] with t ht
  refine ⟨ht.1, (Heights.reconstruct_gain p (r t)).trans (h.trial_gain n (s t) hV), ?_⟩
  intro i hi
  apply sub_eq_zero.mp
  rw [(AngleVariation.reconstruct_invariants (r t) i).1, h.trial_face_alpha n (s t) hV hi,
    sub_self]

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
