import DelaunayDirect.MinimalFailure.SuffixPrices

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Heights Variations SuffixPrices Filter
open scoped Topology
noncomputable section

variable {V : ℝ} {p : List Bool} {u : Row p} {i j : Fin p.length}

theorem ProjectedMaximum.alternating_pattern {a c : Endpoint} {l : List MoveStep}
    (h : ProjectedMaximum V p a l c) : p.IsChain (· ≠ ·) := by
  rw [← h.pattern]
  have ha := h.shortest.alternating
  clear h
  induction l using List.twoStepInduction <;> simp_all [IsAlternating]

namespace AngleVariation

theorem face_gap (ha : p.IsChain (· ≠ ·)) (hi : p[i] = true) (hj : p[j] = true)
    (hne : j ≠ i) : j.val + 1 < i.val ∨ i.val + 1 < j.val := by
  have sep (k l : ℕ) (hk : k < p.length) (hl : l < p.length)
      (fk : p[k] = true) (fl : p[l] = true) : k + 1 ≠ l := by
    rintro rfl
    exact List.isChain_iff_getElem.mp ha k hl (fk.trans fl.symm)
  have h₁ := sep i j i.isLt j.isLt hi hj
  have h₂ := sep j i j.isLt i.isLt hj hi
  omega

def vary (v : Input p) (i : Fin p.length) (A B q : ℝ) : Input p where
  t k := if k = i.castSucc then A else if k = i.succ then B else v.t k
  inc k := if k = i then q else v.inc k
  ratio := v.ratio

theorem vary_self (v : Input p) (i : Fin p.length) :
    vary v i (v.t i.castSucc) (v.t i.succ) (v.inc i) = v := by
  have ht : (fun k => if k = i.castSucc then v.t i.castSucc else
      if k = i.succ then v.t i.succ else v.t k) = v.t := by
    funext k
    split_ifs with h h <;> simp_all
  have hq : (fun k => if k = i then v.inc i else v.inc k) = v.inc := by
    funext k
    split <;> simp_all
  simp only [vary, ht, hq]

theorem angles (v : Input p) (i : Fin p.length) (A B q : ℝ) :
    (vary v i A B q).t i.castSucc = A ∧ (vary v i A B q).t i.succ = B := by
  simp [vary, Fin.ext_iff]

theorem other_angles (v : Input p) (A B q : ℝ) (ha : p.IsChain (· ≠ ·))
    (hi : p[i] = true) (hj : p[j] = true) (hne : j ≠ i) :
    (vary v i A B q).t j.castSucc = v.t j.castSucc ∧
    (vary v i A B q).t j.succ = v.t j.succ := by
  have gap := face_gap ha hi hj hne
  simp only [vary, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  constructor <;> split_ifs <;> first | rfl | omega

theorem allowed {v : Input p} (hv : Allowed v) (ha : p.IsChain (· ≠ ·))
    (hi : p[i] = true) {A B q : ℝ} (hA : i.castSucc = 0 → A = π)
    (hB : i.succ = Fin.last p.length → B = 0) (hg : |q| ≤ A - B) :
    Allowed (vary v i A B q) := by
  refine ⟨?_, ?_, hv.apices, hv.bound, ?_, hv.common⟩
  · by_cases e : i.castSucc = 0
    · rw [← e, (angles ..).1, hA e]
    · simp [vary, Ne.symm e, Ne.symm i.succ_ne_zero, hv.entry]
  · by_cases e : i.succ = Fin.last p.length
    · rw [← e, (angles ..).2, hB e]
    · simp [vary, Ne.symm e, Ne.symm i.castSucc_ne_last, hv.exit]
  · intro j hj
    by_cases he : j = i
    · subst j
      rw [(angles ..).1, (angles ..).2]
      simpa [vary] using hg
    obtain ⟨hs, hr⟩ := other_angles v A B q ha hi hj he
    rw [hs, hr]
    simpa [vary, he] using hv.guard j hj

theorem approaches {T : Type*} {F : Filter T} {A B q : T → ℝ}
    (hA : Tendsto A F (𝓝 ((base p u).t i.castSucc)))
    (hB : Tendsto B F (𝓝 ((base p u).t i.succ)))
    (hq : Tendsto q F (𝓝 ((base p u).inc i))) :
    Approaches (fun a => vary (base p u) i (A a) (B a) (q a)) F u := by
  refine ⟨?_, ?_, fun _ => tendsto_const_nhds⟩
  · intro k
    by_cases hs : k = i.castSucc
    · subst k; simp only [(angles ..).1]; exact hA
    by_cases hr : k = i.succ
    · subst k; simp only [(angles ..).2]; exact hB
    simp only [vary, ite_eq_right hs, ite_eq_right hr]
    exact tendsto_const_nhds
  · intro j _
    by_cases e : j = i
    · subst j; simp only [vary, ite_true]; exact hq
    simp only [vary, ite_eq_right e]
    exact tendsto_const_nhds

theorem direction (v : Input p) (u : Row p) (hi : p[i] = true) (A B q : ℝ)
    (k : Fin (p.length + 1)) :
    ((vary v i A B q).raw u k).2.1 =
      (v.raw u k).2.1 + if i.val < k.val then q - v.inc i else 0 := by
  have stepφ (w : Input p) (j : Fin p.length) :
      (w.raw u j.succ).2.1 = (w.raw u j.castSucc).2.1 + if p[j] then w.inc j else 0 := by
    cases hj : p[j] <;> simp only [Input.raw, Input.propagate, Fin.induction_succ, hj,
      ite_true, Bool.false_eq_true, ite_false, add_zero]
  induction k using Fin.induction with
  | zero => simp [Input.raw, Input.propagate]
  | succ j ih =>
    rw [stepφ, stepφ v, ih]
    by_cases he : j = i
    · subst j; simp [hi, vary]
    have same : i.val < j.succ.val ↔ i.val < j.castSucc.val := by
      rw [Fin.val_succ, Fin.val_castSucc]
      omega
    simp only [same, vary, ite_eq_right he]
    exact add_right_comm ..

def incoming (v : Input p) (i : Fin p.length) (A : ℝ) : ℝ :=
  if i.castSucc = 0 then 1 else sin (v.t i.castSucc) / sin A

def outgoing (v : Input p) (i : Fin p.length) (B : ℝ) : ℝ :=
  if i.succ = Fin.last p.length then 1 else sin B / sin (v.t i.succ)

def factor (v : Input p) (i : Fin p.length) (A B : ℝ) (k : Fin (p.length + 1)) : ℝ :=
  if k.val < i.val then 1 else if i.val + 1 < k.val then
    incoming v i A * outgoing v i B else incoming v i A

private theorem factor_same (v : Input p) (A B : ℝ)
    (hl : j.succ ≠ i.castSucc) (hr : j.castSucc ≠ i.succ) :
    factor v i A B j.castSucc = factor v i A B j.succ := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hl hr
  simp only [factor, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

private theorem trial_factor (v : Input p) (A B q w w' : ℝ) (hne : j ≠ i)
    (hs : 0 < sin (v.t j.castSucc)) (hr : 0 < sin (v.t j.succ))
    (hw : w * sin (v.t j.castSucc) = w' * sin (v.t j.succ)) :
    factor v i A B j.castSucc * w * sin ((vary v i A B q).t j.castSucc) /
      sin ((vary v i A B q).t j.succ) = factor v i A B j.succ * w' := by
  have t₀ : (vary v i A B q).t j.castSucc =
      if j.castSucc = i.succ then B else v.t j.castSucc := by simp [vary, hne]
  have t₁ : (vary v i A B q).t j.succ =
      if j.succ = i.castSucc then A else v.t j.succ := by simp [vary, hne]
  rw [t₀, t₁]
  by_cases hl : j.succ = i.castSucc
  · have h₀ : i.castSucc ≠ 0 := fun e => j.succ_ne_zero (hl.trans e)
    have eq : i.val = j.val + 1 := congrArg Fin.val hl.symm
    have hn : j.castSucc ≠ i.succ := by simp [Fin.ext_iff, eq]; omega
    rw [ite_eq_right hn, ite_eq_left hl, mul_assoc, hw, hl]
    simp [factor, incoming, h₀, eq]
    ring
  rw [ite_eq_right hl]
  by_cases hd : j.castSucc = i.succ
  · have hm : i.succ ≠ Fin.last p.length := fun e => j.castSucc_ne_last (hd.trans e)
    have eq : j.val = i.val + 1 := congrArg Fin.val hd
    rw [ite_eq_left hd, div_eq_iff hr.ne', mul_assoc _ w', ← hw, hd]
    rw [hd] at hs
    simp [factor, outgoing, hm, eq, show ¬ i.val + 1 + 1 < i.val by omega]
    field_simp
  rw [ite_eq_right hd, factor_same v A B hl hd, mul_assoc, hw, ← mul_assoc,
    mul_div_cancel_right₀ _ hr.ne']

theorem weight (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
    (hi : p[i] = true) (A B q : ℝ) (k : Fin (p.length + 1)) :
    ((vary (base p u) i A B q).raw u k).1 =
      factor (base p u) i A B k * (u k).1 := by
  induction k using Fin.induction with
  | zero =>
    by_cases he : i.castSucc = 0
    · have e : i.val = 0 := congrArg Fin.val he
      simp [factor, incoming, he, e, Input.raw, Input.propagate]
    · have hp : 0 < i.val := Nat.pos_of_ne_zero (fun e => he (Fin.ext e))
      simp [factor, hp, Input.raw, Input.propagate]
  | succ j ih =>
    cases hj : p[j] with
    | true =>
      have same : factor (base p u) i A B j.castSucc = factor (base p u) i A B j.succ := by
        by_cases he : j = i
        · subst j; simp [factor]
        have gap := face_gap h.alternating_pattern hi hj he
        apply factor_same <;> simp only [ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] <;> omega
      have hw := ((base p u).face u j hj).1
      rw [h.raw_base] at hw
      rw [← ((vary (base p u) i A B q).face u j hj).1, ih, same, hw]
    | false =>
      have ht (v : Input p) : (v.raw u j.succ).1 =
          (v.raw u j.castSucc).1 * sin (v.t j.castSucc) / sin (v.t j.succ) := by
        simp only [Input.raw, Input.propagate, Fin.induction_succ, hj, Bool.false_eq_true, ite_false]
      have hm := (step_at h.path j).1
      rw [hj, step] at hm
      obtain ⟨_, _, _, _, hs, hr, _, _, hw, _⟩ := (h.shortest.move hm).1
      rw [ht, ih]
      exact trial_factor (base p u) A B q _ _ (by rintro rfl; rw [hi] at hj; cases hj) hs hr hw

theorem face_weight (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
    (hi : p[i] = true) (hj : p[j] = true) (A B q : ℝ) :
    let v := base p u
    let r := (vary v i A B q).raw u
    (r j.castSucc).1 = (if i.val ≤ j.val then incoming v i A else 1) *
      (if i.val < j.val then outgoing v i B else 1) * (u j.castSucc).1 := by
  dsimp only
  rw [weight h hi]
  by_cases he : j = i
  · subst j; simp [factor]
  rcases face_gap h.alternating_pattern hi hj he with hl | hr
  · have lt : j.val < i.val := by omega
    simp [factor, lt, lt.not_ge, lt.not_gt]
  · have lt : i.val < j.val := by omega
    simp [factor, hr, lt, lt.le, lt.not_gt]

theorem sines (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
    (i : Fin p.length) :
    (i.castSucc ≠ 0 → 0 < sin ((base p u).t i.castSucc)) ∧
    (i.succ ≠ Fin.last p.length → 0 < sin ((base p u).t i.succ)) := by
  constructor
  · intro he
    have hs := h.interior_at i.castSucc he i.castSucc_ne_last
    exact sin_pos_of_pos_of_lt_pi hs.2.2.1 hs.2.2.2.1
  · intro he
    have hr := h.interior_at i.succ i.succ_ne_zero he
    exact sin_pos_of_pos_of_lt_pi hr.2.2.1 hr.2.2.2.1

theorem sines_near (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
    {T : Type*} {F : Filter T} {A B : T → ℝ}
    (hA : Tendsto A F (𝓝 ((base p u).t i.castSucc)))
    (hB : Tendsto B F (𝓝 ((base p u).t i.succ))) :
    ∀ᶠ a in F, (i.castSucc ≠ 0 → 0 < sin (A a)) ∧
      (i.succ ≠ Fin.last p.length → 0 < sin (B a)) := by
  obtain ⟨hs, hr⟩ := sines h i
  exact (eventually_imp_distrib_left.mpr fun e =>
    ((continuous_sin.tendsto _).comp hA).eventually_const_lt (hs e)).and
    (eventually_imp_distrib_left.mpr fun e =>
      ((continuous_sin.tendsto _).comp hB).eventually_const_lt (hr e))

theorem factors_base (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
    (i : Fin p.length) :
    let v := base p u
    incoming v i (v.t i.castSucc) = 1 ∧ outgoing v i (v.t i.succ) = 1 := by
  obtain ⟨hs, hr⟩ := sines h i
  constructor
  · unfold incoming
    split <;> first | rfl | exact div_self (hs ‹_›).ne'
  · unfold outgoing
    split <;> first | rfl | exact div_self (hr ‹_›).ne'

theorem raw_residual (v : Input p) (u : Row p) (hj : p[j] = true) :
    let s := (decode (v.raw u j.castSucc)).2
    let r := (decode (v.raw u j.succ)).2
    r.alpha - s.alpha = v.inc j + v.ratio j.succ * sin (v.t j.succ) -
      v.ratio j.castSucc * sin (v.t j.castSucc) := by
  dsimp only [PhysState.alpha, decode]
  rw [← (v.face u j hj).2]
  simp only [Input.raw]
  ring

theorem selected_gain (v : Input p) (u : Row p) (hi : p[i] = true) (A B q : ℝ) :
    let d := (vary v i A B q).raw u
    faceGain (decode (d i.castSucc)).2 (decode (d i.succ)).2 =
      A - B - |q + v.ratio i.succ * sin B - v.ratio i.castSucc * sin A| := by
  dsimp only [faceGain]
  rw [raw_residual _ _ hi]
  simp [decode, Input.raw, vary, Fin.ext_iff]

theorem other_gain (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
    (hi : p[i] = true) (hj : p[j] = true) (hne : j ≠ i) (A B q : ℝ) :
    let d := (vary (base p u) i A B q).raw u
    let s := (decode (u j.castSucc)).2
    let r := (decode (u j.succ)).2
    let s' := (decode (d j.castSucc)).2
    let r' := (decode (d j.succ)).2
    r'.alpha - s'.alpha = r.alpha - s.alpha ∧ faceGain s' r' = faceGain s r := by
  intro d s r s' r'
  obtain ⟨hs, hr⟩ := other_angles (base p u) A B q h.alternating_pattern hi hj hne
  have old := raw_residual (base p u) u hj
  rw [h.raw_base] at old
  have eq : r'.alpha - s'.alpha = r.alpha - s.alpha := by
    dsimp only [s', r', d, s, r]
    rw [raw_residual _ _ hj, old, hs, hr]
    simp only [vary, ite_eq_right hne]
  refine ⟨eq, ?_⟩
  rw [faceGain, eq, faceGain, show s'.t = s.t from hs, show r'.t = r.t from hr]

theorem reconstruct_invariants (u : Row p) (j : Fin p.length) :
    let s := (decode (u j.castSucc)).2
    let r := (decode (u j.succ)).2
    let s' := (decode (reconstruct p u j.castSucc)).2
    let r' := (decode (reconstruct p u j.succ)).2
    r'.alpha - s'.alpha = r.alpha - s.alpha ∧ faceGain s' r' = faceGain s r := by
  intro s r s' r'
  have he : r'.alpha - s'.alpha = r.alpha - s.alpha := by
    let θ := Rotation.correction (directions (start u) (moves p u) (finish u))
    change r.φ + θ + r.e - (s.φ + θ + s.e) = r.φ + r.e - (s.φ + s.e)
    ring
  exact ⟨he, by rw [faceGain, he]; rfl⟩

end AngleVariation
open AngleVariation

theorem ProjectedMaximum.angle_comparison
    (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hV : 159 / 100 ≤ V)
    (hi : p[i] = true) {T : Type*} {F : Filter T} {A B q : T → ℝ}
    (hA : Tendsto A F (𝓝 ((base p u).t i.castSucc)))
    (hB : Tendsto B F (𝓝 ((base p u).t i.succ)))
    (hq : Tendsto q F (𝓝 ((base p u).inc i)))
    (ok : ∀ᶠ a in F, (i.castSucc = 0 → A a = π) ∧
      (i.succ = Fin.last p.length → B a = 0) ∧ |q a| ≤ A a - B a) :
    let δ := normalizedExcess V (start u) (moves p u) (finish u)
    let r := fun a => (vary (base p u) i (A a) (B a) (q a)).raw u
    Tendsto r F (𝓝 u) ∧ Tendsto (fun a => reconstruct p (r a)) F (𝓝 u) ∧
      ∀ᶠ a in F, Feasible p (reconstruct p (r a)) ∧
        objective V δ p (r a) = total V δ (moves p (reconstruct p (r a))) ∧
        total V δ (moves p (reconstruct p (r a))) ≤ 0 := by
  intro δ r
  have hv := approaches hA hB hq
  have hr : Tendsto r F (𝓝 u) := h.raw_limit hv
  refine ⟨hr, h.heights_limit hr, ?_⟩
  have hc := (h.local_comparison hV hv (ok.mono fun a ha =>
    allowed h.base_allowed h.alternating_pattern hi ha.1 ha.2.1 ha.2.2)).2
  have hx := ((continuous_X p).tendsto u).comp hr
  filter_upwards [hc, hx.eventually_const_lt h.rotation_base.1] with a ha hp
  have he := ha.1.objective_eq_total hp V δ
  exact ⟨ha.1, he, he.ge.trans ha.2⟩

end
end DelaunayDirect.MinimalFailure
