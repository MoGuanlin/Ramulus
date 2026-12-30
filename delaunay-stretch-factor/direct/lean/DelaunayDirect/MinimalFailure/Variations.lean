import DelaunayDirect.MinimalFailure.Heights

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Heights Filter
open scoped Topology
noncomputable section

private theorem same_start {a b c : Endpoint} {l : List MoveStep}
    (ha : ScaledRuns a l c) (hb : ScaledRuns b l c) : a = b := by
  cases l with
  | nil => exact Eq.trans ha (Eq.symm hb)
  | cons => exact ha.1.trans hb.1.symm

namespace Coordinates

theorem step_at {p : List Bool} {u : Row p}
    (h : ScaledRuns (start u) (moves p u) (finish u)) (i : Fin p.length) :
    let m := step p[i] (u i.castSucc) (u i.succ)
    m ∈ moves p u ∧ dst m = decode (u i.succ) := by
  have hs := suffix_runs h i.castSucc
  rw [Fin.val_castSucc, drop_moves] at hs
  refine ⟨List.mem_of_mem_drop (i := i.val) (by rw [drop_moves]; exact List.mem_cons_self ..), ?_⟩
  have hd := suffix_runs h i.succ
  rw [Fin.val_succ] at hd
  exact same_start hs.2.2 hd

end Coordinates

variable {V : ℝ} {p : List Bool} {u : Row p}

theorem ProjectedMaximum.interior_at
    (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (i : Fin (p.length + 1))
    (hi : i ≠ 0) (hj : i ≠ Fin.last p.length) : (decode (u i)).2.IsInterior := by
  have left : (moves p u).take i.val ≠ [] :=
    fun e => (List.take_eq_nil_iff.mp e).elim (fun he => hi (Fin.ext he)) h.nonempty
  have right : (moves p u).drop i.val ≠ [] := by
    have len : (moves p u).length = p.length := by
      simpa using congrArg List.length (moves_pattern p u)
    rw [ne_eq, List.drop_eq_nil_iff, len]
    exact Nat.not_le.mpr (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
      (fun e => hj (Fin.ext e)))
  obtain ⟨a, _, hr, _, ha⟩ := h.interior (List.take_append_drop _ _).symm left right
  have hs := suffix_runs h.path i
  rwa [same_start hs hr.scaled]

namespace Variations

structure Input (p : List Bool) where
  t : Fin (p.length + 1) → ℝ
  inc : Fin p.length → ℝ
  ratio : Fin (p.length + 1) → ℝ

structure Allowed (v : Input p) : Prop where
  entry : v.t 0 = π
  exit : v.t (Fin.last p.length) = 0
  apices : v.ratio 0 = 0 ∧ v.ratio (Fin.last p.length) = 0
  bound : ∀ i, |v.ratio i| ≤ 1
  guard : ∀ i : Fin p.length, p[i] = true → |v.inc i| ≤ v.t i.castSucc - v.t i.succ
  common : ∀ i : Fin p.length, p[i] = false → v.ratio i.castSucc = v.ratio i.succ

def base (p : List Bool) (u : Row p) : Input p where
  t i := (u i).2.2.1
  inc i := (u i.succ).2.1 - (u i.castSucc).2.1
  ratio i := z (decode (u i)).2

def Input.propagate (v : Input p) (u : Row p) : Fin (p.length + 1) → ℝ × ℝ :=
  Fin.induction (motive := fun _ => ℝ × ℝ) ((u 0).1, (u 0).2.1) fun i a =>
    if p[i] then (a.1, a.2 + v.inc i)
    else (a.1 * sin (v.t i.castSucc) / sin (v.t i.succ), a.2)

def Input.raw (v : Input p) (u : Row p) : Row p :=
  fun i => ((v.propagate u i).1, (v.propagate u i).2, v.t i,
    v.ratio i * sin (v.t i), (u i).2.2.2.2)

theorem Input.face (v : Input p) (u : Row p) (i : Fin p.length) (hk : p[i] = true) :
    (v.raw u i.castSucc).1 = (v.raw u i.succ).1 ∧
    (v.raw u i.succ).2.1 - (v.raw u i.castSucc).2.1 = v.inc i := by
  simp only [raw, propagate, Fin.induction_succ, hk, ite_true, add_sub_cancel_left, and_self]

theorem Allowed.trial {v : Input p} (hv : Allowed v) (u : Row p)
    (i : Fin p.length) (hk : p[i] = false) (hs : 0 < sin (v.t i.succ)) :
    let a := decode (v.raw u i.castSucc)
    let b := decode (v.raw u i.succ)
    a.2.φ = b.2.φ ∧ x a = x b ∧ D a = D b := by
  dsimp only [Input.raw, Input.propagate, decode, x, D]
  simp only [Fin.induction_succ, hk, Bool.false_eq_true, ite_false, hv.common i hk,
    mul_left_comm _ (v.ratio i.succ), div_mul_cancel₀ _ hs.ne', and_self]

variable {T : Type*} {F : Filter T} {v : T → Input p}

structure Approaches (v : T → Input p) (F : Filter T) (u : Row p) : Prop where
  angle : ∀ i, Tendsto (fun a => (v a).t i) F (𝓝 ((base p u).t i))
  increment : ∀ i : Fin p.length, p[i] = true →
    Tendsto (fun a => (v a).inc i) F (𝓝 ((base p u).inc i))
  ratio : ∀ i, Tendsto (fun a => (v a).ratio i) F (𝓝 ((base p u).ratio i))

end Variations
open Variations

namespace ProjectedMaximum

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
include h

theorem ratio_at (i : Fin (p.length + 1)) :
    |(base p u).ratio i| ≤ 1 ∧ (base p u).ratio i * sin ((base p u).t i) = (u i).2.2.2.1 := by
  have he : |(decode (u i)).2.e| ≤ sin (decode (u i)).2.t := by
    rcases cut_eq p u i with e | ⟨m, hm, e⟩
    · rw [e]; exact h.ends.2.2.label
    · rw [e]; exact (h.path.move hm).ends.1.2.label
  let s := (decode (u i)).2
  change |s.e| ≤ sin s.t at he
  change |s.e / sin s.t| ≤ 1 ∧ s.e / sin s.t * sin s.t = s.e
  rcases ((abs_nonneg _).trans he).eq_or_lt with hz | hp
  · rw [← hz] at he ⊢
    simp [abs_nonpos_iff.mp he]
  · rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul, div_mul_cancel₀ _ hp.ne']
    exact ⟨he, rfl⟩

theorem base_allowed : Allowed (base p u) := by
  refine ⟨h.entry, h.exit, ?_, fun i => (h.ratio_at i).1, ?_, ?_⟩
  · change z (start u).2 = 0 ∧ z (finish u).2 = 0
    simp [z, h.entry, h.exit]
  · intro i hk
    have hm := (step_at h.path i).1
    rw [hk, step] at hm
    exact (h.shortest.move hm).1.2.2.2.2
  · intro i hk
    have hm := (step_at h.path i).1
    rw [hk, step] at hm
    exact (ClosedTrial.ratios (h.shortest.move hm).1).2.2

variable {T : Type*} {F : Filter T} {v : T → Input p}

theorem propagation_limit (hv : Approaches v F u) (i : Fin (p.length + 1)) :
    Tendsto (fun a => (v a).propagate u i) F (𝓝 ((u i).1, (u i).2.1)) := by
  induction i using Fin.induction with
  | zero => exact tendsto_const_nhds
  | succ i ih =>
    obtain ⟨hm, hd⟩ := step_at h.path i
    cases hk : p[i] with
    | true =>
      rw [hk, step] at hd
      have hw : (u i.castSucc).1 = (u i.succ).1 := congrArg (fun a : Endpoint => a.1) hd
      have ht := ih.fst_nhds.prodMk_nhds (ih.snd_nhds.add (hv.increment i hk))
      simp only [base, add_sub_cancel, hw] at ht
      simpa only [Input.propagate, Fin.induction_succ, hk, ite_true] using ht
    | false =>
      rw [hk, step] at hm
      obtain ⟨_, _, _, _, _, hs, hφ, _, hx, _⟩ := (h.shortest.move hm).1
      have st (j) := (continuous_sin.tendsto _).comp (hv.angle j)
      have ht := ((ih.fst_nhds.mul (st i.castSucc)).div (st i.succ) hs.ne').prodMk_nhds ih.snd_nhds
      simp only [decode] at hx hs hφ
      simp only [base, hx, mul_div_cancel_right₀ _ hs.ne', hφ] at ht
      simpa only [Input.propagate, Fin.induction_succ, hk, Bool.false_eq_true, ite_false,
        Pi.div_apply, Function.comp_apply] using ht

theorem raw_limit (hv : Approaches v F u) : Tendsto (fun a => (v a).raw u) F (𝓝 u) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hw := h.propagation_limit hv i
  have he := (hv.ratio i).mul ((continuous_sin.tendsto _).comp (hv.angle i))
  rw [(h.ratio_at i).2] at he
  exact hw.fst_nhds.prodMk_nhds (hw.snd_nhds.prodMk_nhds ((hv.angle i).prodMk_nhds
    (he.prodMk_nhds tendsto_const_nhds)))

theorem raw_base : (base p u).raw u = u := by
  have hc : Approaches (fun _ : Unit => base p u) (pure ()) u :=
    ⟨fun _ => tendsto_const_nhds, fun _ _ => tendsto_const_nhds, fun _ => tendsto_const_nhds⟩
  exact tendsto_nhds_unique tendsto_const_nhds (h.raw_limit hc)

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
