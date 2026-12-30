import DelaunayDirect.MinimalFailure.Rotation

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Filter
open scoped Topology
noncomputable section

namespace Heights

def suffix (q : List MoveStep) (c : Endpoint) : ℝ :=
  trialSum cos q + c.1 * cos c.2.φ

def cut (a : Endpoint) (q : List MoveStep) (c : Endpoint) : Endpoint :=
  (a.1, { a.2 with h := suffix q c / a.1 })

variable {a c : Endpoint} {q : List MoveStep} {w v : ℝ}

theorem scaled_cut (ha : 0 < a.1) (q : List MoveStep) (c : Endpoint) :
    b (cut a q c) = suffix q c :=
  mul_div_cancel₀ _ ha.ne'

theorem exit (hc : 0 < c.1) : (cut c [] c).2.h = cos c.2.φ := by
  simp [cut, suffix, trialSum, trialDirections, moment, hc.ne']

theorem entry (ha : 0 < a.1) (h : moment cos (directions a q c) = 0) :
    (cut a q c).2.h = -cos a.2.φ := by
  rw [moment_directions, add_assoc] at h
  change suffix q c / a.1 = _
  rw [div_eq_iff ha.ne', neg_mul, mul_comm]
  exact eq_neg_of_add_eq_zero_right h

theorem suffix_cons (m : MoveStep) (q : List MoveStep) (c : Endpoint) :
    suffix (m :: q) c = jump m * cos m.src.φ + suffix q c := by
  rw [suffix, trialSum_cons, add_assoc, suffix]

theorem face (w : ℝ) (s r : PhysState) (q : List MoveStep) (c : Endpoint) :
    (cut (w, s) (.face w s r :: q) c).2.h = (cut (w, r) q c).2.h := by
  simp only [cut, suffix_cons, jump, zero_mul, zero_add]

theorem trial (hw : 0 < w) (hv : 0 < v) (s r : PhysState) (q : List MoveStep) (c : Endpoint) :
    b (cut (v, r) q c) = b (cut (w, s) (.trial w v s r :: q) c) -
      trialMu w v s r * cos s.φ := by
  rw [scaled_cut (a := (v, r)) hv, scaled_cut (a := (w, s)) hw, suffix_cons]
  exact (add_sub_cancel_left _ _).symm

theorem cut_eq_self (h : ScaledRuns a q c) (ha : 0 < a.1) (hc : c.2.h = cos c.2.φ) :
    cut a q c = a := by
  have eq : a.1 * a.2.h = trialSum cos q + c.1 * c.2.h := h.balance
  rw [hc] at eq
  simp only [cut, suffix, ← eq, mul_div_cancel_left₀ _ ha.ne']

def fill (p : List Bool) (u : Row p) : Row p :=
  fun i => encode (cut (decode (u i)) ((moves p u).drop i.val) (finish u))

theorem fill_coords (p : List Bool) (u : Row p) (i : Fin (p.length + 1)) :
    let a := decode (u i)
    let d := decode (fill p u i)
    d.1 = a.1 ∧ d.2.φ = a.2.φ ∧ d.2.t = a.2.t ∧ d.2.e = a.2.e :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem fill_tail (k : Bool) (p : List Bool) (u : Row (k :: p)) :
    Fin.tail (fill (k :: p) u) = fill p (Fin.tail u) := by
  funext i
  simp only [Fin.tail, fill, moves, Fin.val_succ, List.drop_succ_cons]
  rfl

theorem fill_start (p : List Bool) (u : Row p) :
    start (fill p u) = cut (start u) (moves p u) (finish u) := by
  simp only [start, fill, decode_encode, Fin.val_zero, List.drop_zero]

theorem fill_finish (p : List Bool) (u : Row p) :
    finish (fill p u) = cut (finish u) [] (finish u) := by
  have len : (moves p u).length = p.length := by
    simpa using congrArg List.length (moves_pattern p u)
  simp only [finish, fill, decode_encode, Fin.val_last, List.drop_eq_nil_of_le len.le]

theorem drop_moves (p : List Bool) (u : Row p) (i : Fin p.length) :
    (moves p u).drop i.val =
      step p[i] (u i.castSucc) (u i.succ) :: (moves p u).drop (i.val + 1) := by
  induction p with
  | nil => exact Fin.elim0 i
  | cons k p ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (Fin.tail u) i

theorem fill_face (p : List Bool) (u : Row p) (i : Fin p.length)
    (hk : p[i] = true) (hw : (u i.castSucc).1 = (u i.succ).1) :
    (decode (fill p u i.castSucc)).2.h = (decode (fill p u i.succ)).2.h := by
  simp only [fill, decode_encode, Fin.val_castSucc, Fin.val_succ, drop_moves p u i, hk, step]
  simp only [decode, ← hw]
  exact face ..

theorem fill_trial (p : List Bool) (u : Row p) (i : Fin p.length)
    (hk : p[i] = false) (hw : 0 < (u i.castSucc).1) (hv : 0 < (u i.succ).1) :
    let a := decode (fill p u i.castSucc)
    let d := decode (fill p u i.succ)
    b d = b a - trialMu a.1 d.1 a.2 d.2 * cos a.2.φ := by
  dsimp only
  simp only [fill, decode_encode, Fin.val_castSucc, Fin.val_succ, drop_moves p u i, hk, step]
  exact trial hw hv (decode (u i.castSucc)).2 (decode (u i.succ)).2 _ _

theorem suffix_runs {p : List Bool} {u : Row p}
    (h : ScaledRuns (start u) (moves p u) (finish u)) (i : Fin (p.length + 1)) :
    ScaledRuns (decode (u i)) ((moves p u).drop i.val) (finish u) := by
  induction p with
  | nil =>
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst i
    exact h
  | cons k p ih =>
    cases i using Fin.cases with
    | zero => exact h
    | succ i =>
      simp only [Fin.val_succ, moves, List.drop_succ_cons]
      exact ih ((runs_cons_iff k p u).mp h).2 i

theorem fill_eq_self {p : List Bool} {u : Row p}
    (h : ScaledRuns (start u) (moves p u) (finish u))
    (hw : ∀ i, 0 < (u i).1) (hc : (finish u).2.h = cos (finish u).2.φ) :
    fill p u = u := by
  funext i
  rw [fill, cut_eq_self (suffix_runs h i) (hw i) hc, encode_decode]

def rotate {n : ℕ} (θ : ℝ) (u : Fin n → Point) : Fin n → Point :=
  fun i => ((u i).1, (u i).2.1 + θ, (u i).2.2)

def correct (p : List Bool) (u : Row p) : Row p :=
  rotate (Rotation.correction (directions (start u) (moves p u) (finish u))) u

def reconstruct (p : List Bool) (u : Row p) : Row p := fill p (correct p u)

theorem rotate_directions (p : List Bool) (u : Row p) (θ : ℝ) :
    directions (start (rotate θ u)) (moves p (rotate θ u)) (finish (rotate θ u)) =
      (directions (start u) (moves p u) (finish u)).map (Rotation.turn θ) := by
  have ht : trialDirections (moves p (rotate θ u)) =
      (trialDirections (moves p u)).map (Rotation.turn θ) := by
    induction p with
    | nil => rfl
    | cons k p ih =>
      rw [moves, moves, show Fin.tail (rotate θ u) = rotate θ (Fin.tail u) from rfl]
      cases k <;> simp only [step, trialDirections, ih, List.map_cons]
      rfl
  simp only [directions, ht, List.map_cons, List.map_append, List.map_nil]
  rfl

theorem reconstruct_directions (p : List Bool) (u : Row p) :
    let d := reconstruct p u
    directions (start d) (moves p d) (finish d) =
      Rotation.restore (directions (start u) (moves p u) (finish u)) := by
  have ht (p : List Bool) (r : Row p) :
      trialDirections (moves p (fill p r)) = trialDirections (moves p r) := by
    induction p with
    | nil => rfl
    | cons k p ih =>
      rw [moves, moves, fill_tail]
      cases k <;> simp only [step, trialDirections, ih]
      rfl
  dsimp only [reconstruct, Rotation.restore]
  rw [← rotate_directions, directions, ht]
  rfl

theorem apices {p : List Bool} {u : Row p}
    (hx : 0 < X (start u) (moves p u) (finish u))
    (ha : 0 < (start u).1) (hc : 0 < (finish u).1) :
    let d := reconstruct p u
    (start d).2.h = -cos (start d).2.φ ∧ (finish d).2.h = cos (finish d).2.φ := by
  have hz : moment cos (directions (start (correct p u)) (moves p (correct p u))
      (finish (correct p u))) = 0 := by
    rw [correct, rotate_directions]
    exact Rotation.cos_restore hx
  dsimp only [reconstruct]
  rw [fill_start, fill_finish]
  exact ⟨entry ha hz, exit (c := finish (correct p u)) hc⟩

theorem reconstruct_face (p : List Bool) (u : Row p) (i : Fin p.length)
    (hk : p[i] = true) (hw : (u i.castSucc).1 = (u i.succ).1) :
    let s := (decode (reconstruct p u i.castSucc)).2
    let r := (decode (reconstruct p u i.succ)).2
    s.h = r.h ∧ r.φ - s.φ = (u i.succ).2.1 - (u i.castSucc).2.1 :=
  ⟨fill_face p (correct p u) i hk hw, add_sub_add_right_eq_sub ..⟩

theorem reconstruct_trial (p : List Bool) (u : Row p) (i : Fin p.length)
    (hk : p[i] = false) (hw : 0 < (u i.castSucc).1) (hv : 0 < (u i.succ).1)
    (hφ : (u i.castSucc).2.1 = (u i.succ).2.1)
    (hx : x (decode (u i.castSucc)) = x (decode (u i.succ)))
    (he : D (decode (u i.castSucc)) = D (decode (u i.succ))) :
    let a := decode (reconstruct p u i.castSucc)
    let d := decode (reconstruct p u i.succ)
    a.2.φ = d.2.φ ∧ a.1 * sin a.2.t = d.1 * sin d.2.t ∧ a.1 * a.2.e = d.1 * d.2.e ∧
      a.1 * (a.2.h - cos a.2.φ * cos a.2.t) = d.1 * (d.2.h - cos d.2.φ * cos d.2.t) := by
  intro a d
  have hor : a.2.φ = d.2.φ := congrArg (· + Rotation.correction
    (directions (start u) (moves p u) (finish u))) hφ
  exact ⟨hor, (trialEquations_iff_weighted hor).mp
    ⟨hx, fill_trial p (correct p u) i hk hw hv, he⟩⟩

theorem reconstruct_gain (p : List Bool) (u : Row p) :
    totalFaceGain (moves p (reconstruct p u)) = totalFaceGain (moves p u) := by
  suffices ∀ θ, totalFaceGain (moves p (fill p (rotate θ u))) = totalFaceGain (moves p u) from
    this _
  intro θ
  induction p with
  | nil => rfl
  | cons k p ih =>
    rw [moves, moves, fill_tail, show Fin.tail (rotate θ u) = rotate θ (Fin.tail u) from rfl,
      totalFaceGain, totalFaceGain, ih]
    cases k with
    | false => rfl
    | true =>
      simp only [step, MoveStep.faceContrib, faceGain, PhysState.alpha, fill, encode, cut,
        decode, rotate, Fin.tail, add_right_comm _ θ, add_sub_add_right_eq_sub]

theorem continuous_suffix (p : List Bool) (j : ℕ) :
    Continuous fun u : Row p => suffix ((moves p u).drop j) (finish u) := by
  induction p generalizing j with
  | nil =>
    simp only [moves, List.drop_nil, suffix, finish, decode]
    fun_prop
  | cons k p ih =>
    have tail : Continuous fun u : Row (k :: p) => Fin.tail u :=
      continuous_pi fun i => continuous_apply i.succ
    cases j with
    | zero =>
      have pair : Continuous fun u : Row (k :: p) => (u 0, Fin.tail u 0) :=
        (continuous_apply _).prodMk (continuous_apply _)
      have angle : Continuous fun u : Row (k :: p) => cos (step k (u 0) (Fin.tail u 0)).src.φ := by
        cases k <;> exact continuous_cos.comp (continuous_apply 0).snd.fst
      simp only [List.drop_zero, moves, suffix_cons]
      exact (((continuous_jump k).comp pair).mul angle).add ((ih 0).comp tail)
    | succ j =>
      simp only [moves, List.drop_succ_cons]
      exact (ih j).comp tail

theorem continuousAt_fill {p : List Bool} {u : Row p} (hw : ∀ i, 0 < (u i).1) :
    ContinuousAt (fill p) u := by
  apply continuousAt_pi.mpr
  intro i
  have hi := continuousAt_apply i u
  have hh := (continuous_suffix p i.val).continuousAt.div hi.fst (hw i).ne'
  exact hi.fst.prodMk (hi.snd.fst.prodMk (hi.snd.snd.fst.prodMk (hi.snd.snd.snd.fst.prodMk hh)))

theorem continuousAt_reconstruct {p : List Bool} {u : Row p}
    (hx : 0 < X (start u) (moves p u) (finish u)) (hw : ∀ i, 0 < (u i).1) :
    ContinuousAt (reconstruct p) u := by
  have hθ := (Rotation.continuousAt_correction hx).comp
    (f := fun r : Row p => directions (start r) (moves p r) (finish r))
    (x := u) (continuous_directions p).continuousAt
  have hr : ContinuousAt (correct p) u := by
    apply continuousAt_pi.mpr
    intro i
    have hi := continuousAt_apply i u
    exact hi.fst.prodMk ((hi.snd.fst.add hθ).prodMk hi.snd.snd)
  exact (continuousAt_fill (p := p) (u := correct p u) hw).comp hr

end Heights

open Heights

variable {V : ℝ} {p : List Bool} {u : Row p}

theorem ProjectedMaximum.cut_weight_pos
    (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (i : Fin (p.length + 1)) :
    0 < (u i).1 := by
  change 0 < (decode (u i)).1
  rcases cut_eq p u i with e | ⟨m, hm, e⟩
  · rw [e]
    exact (h.shortest.path.positive_weights h.nonempty).2
  · rw [e]
    have hv := (h.shortest.move hm).1
    cases m <;> exact hv.1

theorem ProjectedMaximum.heights_base
    (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) :
    reconstruct p u = u := by
  have hz : correct p u = u := by
    rw [correct, h.rotation_base.2.2.1]
    funext i
    simp [rotate]
  rw [reconstruct, hz]
  exact fill_eq_self h.path h.cut_weight_pos h.toScaledWord.heights.2

theorem ProjectedMaximum.heights_limit {T : Type*} {F : Filter T} {r : T → Row p}
    (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hr : Tendsto r F (𝓝 u)) :
    Tendsto (fun t => reconstruct p (r t)) F (𝓝 u) := by
  have hc := continuousAt_reconstruct h.rotation_base.1 h.cut_weight_pos
  have ht := hc.tendsto.comp hr
  rw [h.heights_base] at ht
  exact ht

end
end DelaunayDirect.MinimalFailure
