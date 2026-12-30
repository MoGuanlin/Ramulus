import DelaunayDirect.SaturatedTrials.Attainment
import DelaunayDirect.SaturatedTrials.PatternMoves

namespace DelaunayDirect.SaturatedTrials

open DirectModel Interfaces Real Set Filter Topology

noncomputable section

namespace Pattern

open FaceData

variable {m : ℕ}

theorem continuous_S : Continuous (S (m := m)) := by
  unfold S μ trialMu w src dst state
  fun_prop

theorem continuous_X : Continuous (X (m := m)) := by
  unfold X μ trialMu w src dst state
  fun_prop

theorem continuous_D : Continuous (D (m := m)) := by
  unfold D w src dst state
  fun_prop

theorem isClosed_feasible (m : ℕ) : IsClosed {P : Pattern m | P.Feasible} := by
  simp only [feasible_iff, closedFace_iff, closedState_iff, closedTrial_iff, PhysState.alpha,
    μ, trialMu, w, src, dst, state, ofPred_and, ofPred_forall]
  repeat' first
    | apply IsClosed.inter
    | apply isClosed_iInter; intro i
    | apply isClosed_le <;> fun_prop
    | apply isClosed_eq <;> fun_prop

theorem Feasible.weight_le_one {P : Pattern m} (h : P.Feasible) (hs : P.S = 1)
    (i : Fin (m + 1)) : (P i).w ≤ 1 :=
  (h.weight_le i).trans ((le_add_of_nonneg_right (h.faces (Fin.last m)).weight).trans_eq hs)

private theorem state_bounds {p : StateCoords} (h : ClosedState (state p)) :
    p ∈ Icc (0, 0, -1, -1) (π, π, 1, 1) := by
  have he := abs_le.mp (h.label.trans (sin_le_one _))
  exact ⟨⟨h.direction.1, h.angle.1, he.1, (neg_one_le_cos _).trans h.height.1⟩,
    h.direction.2, h.angle.2, he.2, h.height.2.trans (cos_le_one _)⟩

theorem isCompact_normalized (m : ℕ) : IsCompact {P : Pattern m | P.Feasible ∧ P.S = 1} := by
  let lo : StateCoords := (0, 0, -1, -1)
  let hi : StateCoords := (π, π, 1, 1)
  apply (isCompact_Icc (a := fun _ : Fin (m + 1) => (0, lo, lo))
    (b := fun _ => ((1 : ℝ), hi, hi))).of_isClosed_subset
  · exact (isClosed_feasible m).inter (isClosed_eq continuous_S continuous_const)
  rintro P ⟨h, hs⟩
  have bounds (i : Fin (m + 1)) : P i ∈ Icc (0, lo, lo) (1, hi, hi) := by
    have a := state_bounds (h.faces i).start
    have b := state_bounds (h.faces i).finish
    exact ⟨⟨(h.faces i).weight, a.1, b.1⟩, h.weight_le_one hs i, a.2, b.2⟩
  exact ⟨fun i => (bounds i).1, fun i => (bounds i).2⟩

theorem limit {A : ℕ → Pattern m} {v : ℝ}
    (ha : ∀ n, (A n).Feasible ∧ (A n).S = 1 ∧ 1 - 2 / π ≤ (A n).X)
    (hr : Tendsto (fun n => (A n).D / (A n).X) atTop (𝓝 v)) :
    ∃ P : Pattern m, P.Feasible ∧ P.S = 1 ∧ 1 - 2 / π ≤ P.X ∧ P.D = v * P.X ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (A ∘ φ) atTop (𝓝 P) := by
  obtain ⟨P, ⟨hp, hs⟩, φ, hφ, hlim⟩ := (isCompact_normalized m).tendsto_subseq
    (x := A) (fun n => ⟨(ha n).1, (ha n).2.1⟩)
  have hx := (continuous_X.tendsto P).comp hlim
  have hf : 1 - 2 / π ≤ P.X := ge_of_tendsto' hx (fun n => (ha (φ n)).2.2)
  have hd := (continuous_D.tendsto P).comp hlim
  have eq : P.D / P.X = v := tendsto_nhds_unique
    (hd.div hx (denom_floor_pos.trans_le hf).ne') (hr.comp hφ.tendsto_atTop)
  exact ⟨P, hp, hs, hf, (div_eq_iff (denom_floor_pos.trans_le hf).ne').mp eq, φ, hφ, hlim⟩

end Pattern

theorem FirstFailure.closed_limit {V v : ℝ} {k : ℕ} (h : FirstFailure V k v)
    (C : MinimalFailureContract) (lo : 159 / 100 ≤ V) :
    ∃ P : Pattern (k - 1), P.Feasible ∧ P.S = 1 ∧ 1 - 2 / π ≤ P.X ∧ P.D = v * P.X ∧
      faceCount P.moves = k ∧ 0 < totalFaceGain P.moves - V * P.X := by
  obtain ⟨W, hw, hr⟩ := h.maximizing_sequence C lo
  have hk : k - 1 + 1 = k := Nat.sub_add_cancel (le_trans (by decide) h.two_le)
  choose A hm ha using fun n => Pattern.index (hw n).1 ((hw n).2.1.trans hk.symm)
  have ht (n : ℕ) := Pattern.totals (hm n) (ha n)
  have hb (n : ℕ) : (A n).Feasible ∧ (A n).S = 1 ∧ 1 - 2 / π ≤ (A n).X :=
    ⟨ha n, (ht n).1.symm.trans (hw n).2.2.1, (hw n).2.2.2.1.trans_eq (ht n).2.1⟩
  obtain ⟨P, hp, hs, hx, hd, _⟩ := Pattern.limit hb
    (hr.congr (fun n => by simp only [ratio, (ht n).2.1, (ht n).2.2]))
  obtain ⟨hc, _, _, hg⟩ := P.sums hp.faces
  refine ⟨P, hp, hs, hx, hd, hc.trans hk, ?_⟩
  rw [hg, hd, ← sub_mul]
  exact mul_pos (sub_pos.mpr h.levels.1) (denom_floor_pos.trans_le hx)

end

end DelaunayDirect.SaturatedTrials
