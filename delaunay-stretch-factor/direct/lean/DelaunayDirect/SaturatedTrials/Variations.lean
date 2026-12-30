import DelaunayDirect.SaturatedTrials.VariationGeometry

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real Filter Topology FaceData

noncomputable section

variable {m : ℕ}

namespace Pattern

theorem valid_faces (P : Pattern m) (he : (P 0).src.IsEntry)
    (hx : (P (Fin.last m)).dst.IsExit)
    (ht : ∀ j : Fin m, ((P j.castSucc).trial (P j.succ)).IsValid)
    (hw : ∀ f, 0 < (P f).w) (hh : ∀ f, (P f).src.h = (P f).dst.h)
    (hg : ∀ f, |P.p f| ≤ P.A f - P.B f) (f : Fin (m + 1)) :
    (P f).face.IsValid := by
  refine ⟨hw f, ?_, ?_, hh f, hg f⟩
  · cases f using Fin.cases with
    | zero => exact .inl he
    | succ j => exact .inr (.inr (ht j).2.2.2.1)
  · cases f using Fin.lastCases with
    | last => exact .inr (.inl hx)
    | cast j => exact .inr (.inr (ht j).2.2.1)

theorem composable (P : Pattern m) (hf : ∀ f, (P f).face.IsValid)
    (ht : ∀ j : Fin m, ((P j.castSucc).trial (P j.succ)).IsValid) :
    IsComposable P.moves := by
  induction m with
  | zero => exact hf 0
  | succ n ih =>
    let Q : Pattern n := fun i => P i.succ
    have hc := ih Q (fun i => hf i.succ) (fun j => ht j.succ)
    obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp Q.endpoints.1
    rw [hl] at hc
    rw [moves, show moves (fun i => P i.succ) = _ from hl]
    exact ⟨hf 0, rfl, rfl, ht 0, rfl, rfl, hc⟩

theorem trialX_eq (P : Pattern m) :
    totalTrialX P.moves =
      ∑ j : Fin m, (P j.castSucc).μ (P j.succ) * sin (P j.castSucc).dst.φ := by
  induction m with
  | zero => simp [moves, totalTrialX, face, MoveStep.trialXContrib]
  | succ n ih =>
    simp only [moves, totalTrialX, face, trial, MoveStep.trialXContrib, zero_add,
      ih (fun i => P i.succ), Fin.sum_univ_succ, Fin.castSucc_zero, Fin.castSucc_succ, μ]

theorem denom_eq {P : Pattern m} {U : PhysWord} (hm : P.moves = U.moves) :
    U.X_denom = P.X := by
  rw [PhysWord.X_denom, PhysWord.w_in, PhysWord.w_out, PhysWord.φ_in, PhysWord.φ_out,
    ← hm, P.endpoints.1, P.endpoints.2, P.trialX_eq]
  rfl

end Pattern

structure LabelBounds (z : Fin (m + 2) → ℝ) : Prop where
  entry : z 0 = 0
  exit : z (Fin.last (m + 1)) = 0
  trial : ∀ j : Fin m, |z j.castSucc.succ| ≤ 1

namespace Variables

variable (q : Variables m) (w₀ : ℝ) (z : Fin (m + 2) → ℝ)

def Guards := ∀ f, |q.p f| ≤ q.A f - q.B f

def pattern : Pattern m := fun f => ofStates (q.weight w₀ f)
  ⟨q.φ w₀ f.castSucc, q.A f, z f.castSucc * sin (q.A f), q.height w₀ f⟩
  ⟨q.φ w₀ f.succ, q.B f, z f.succ * sin (q.B f), q.height w₀ f⟩

theorem pattern_φ : (q.pattern w₀ z).φ = q.φ w₀ := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Pattern.φ_zero]; rfl
  | succ f => rw [Pattern.φ_succ]; rfl

theorem pattern_p : (q.pattern w₀ z).p = q.p :=
  funext (q.φ_turn w₀)

theorem pattern_X (h : q.Balanced w₀) : (q.pattern w₀ z).X = q.X w₀ := by
  rw [← Pattern.sin_sum, pattern_φ]
  exact congrArg Prod.fst h.vector_eq

namespace Regular

variable {q w₀ z} (h : q.Regular w₀) (hz : LabelBounds z)
include h hz

theorem isEntry : (q.pattern w₀ z 0).src.IsEntry := by
  refine ⟨(h.direction 0).1, (h.direction 0).2, q.A_zero, ?_, h.entry⟩
  change z 0 * sin (q.A 0) = 0
  rw [hz.entry, zero_mul]

theorem isExit : (q.pattern w₀ z (Fin.last m)).dst.IsExit := by
  have hd := h.direction (Fin.last (m + 1))
  refine ⟨hd.1, hd.2, q.B_last, ?_, h.exit⟩
  change z (Fin.last (m + 1)) * sin (q.B (Fin.last m)) = 0
  rw [hz.exit, zero_mul]

theorem trial_valid (j : Fin m) :
    ((q.pattern w₀ z j.castSucc).trial (q.pattern w₀ z j.succ)).IsValid := by
  refine ⟨h.weight_pos j.castSucc, h.weight_pos j.succ,
    (h.before j).interior (h.direction j.castSucc.succ) (hz.trial j),
    (h.after j).interior (h.direction j.succ.castSucc) (hz.trial j),
    rfl, (h.increase j).le, (h.width j).2, ?_, h.trials j⟩
  change q.weight w₀ j.castSucc * (z j.castSucc.succ * sin (q.B j.castSucc)) =
    q.weight w₀ j.succ * (z j.succ.castSucc * sin (q.A j.succ))
  rw [Fin.castSucc_succ, mul_left_comm, (h.width j).2, mul_left_comm]

theorem face_valid (hg : q.Guards) (f : Fin (m + 1)) :
    (q.pattern w₀ z f).face.IsValid := by
  refine (q.pattern w₀ z).valid_faces (h.isEntry hz) (h.isExit hz) (h.trial_valid hz)
    h.weight_pos (fun i => Eq.refl (q.height w₀ i)) ?_ f
  rw [pattern_p]
  exact hg

def word (hg : q.Guards) : PhysWord where
  moves := (q.pattern w₀ z).moves
  hcomp := Pattern.composable _ (h.face_valid hz hg) (h.trial_valid hz)
  hhead := ⟨_, (q.pattern w₀ z).endpoints.1, h.isEntry hz⟩
  hlast := ⟨_, (q.pattern w₀ z).endpoints.2, h.isExit hz⟩

theorem denom (hg : q.Guards) : (h.word hz hg).X_denom = q.X w₀ :=
  (Pattern.denom_eq (P := q.pattern w₀ z) (U := h.word hz hg) rfl).trans
    (q.pattern_X w₀ z h.toBalanced)

end Regular

def D := ∑ f, q.weight w₀ f * (q.A f - q.B f)

def smoothPart (v : ℝ) := q.D w₀ - v * q.X w₀

def cost := ∑ f, q.weight w₀ f * |faceResidual q.A q.B q.p z f|

end Variables

namespace Pattern.Strict

variable {P : Pattern m}

theorem guards (h : P.Strict) : P.coords.Guards := by
  rw [Variables.Guards, h.coords_A, h.coords_B, coords_p]
  exact fun f => (h.faces f).guard

theorem labels (h : P.Strict) : LabelBounds P.z :=
  ⟨P.z_zero, P.z_last, fun j => h.z_bound j.castSucc.succ⟩

theorem coords_pattern (h : P.Strict) : P.coords.pattern (P 0).w P.z = P := by
  have recover (F : FaceData) (he : F.src.h = F.dst.h) :
      ofStates F.w F.src ⟨F.dst.φ, F.dst.t, F.dst.e, F.src.h⟩ = F := by
    rw [he]
    rfl
  funext f
  simp only [Variables.pattern, h.coords_φ, h.coords_A, h.coords_B, h.coords_weight,
    h.coords_height, h.φ_castSucc, φ_succ, ← h.src_label f, ← h.dst_label f]
  exact recover (P f) (h.faces f).height

theorem coords_D (h : P.Strict) : P.coords.D (P 0).w = P.D := by
  rw [Variables.D, h.coords_weight, h.coords_A, h.coords_B]
  rfl

theorem coords_cost (h : P.Strict) : P.coords.cost (P 0).w P.z = 0 := by
  simp [Variables.cost, h.coords_A, h.coords_B, h.residual_zero]

theorem eventually_physical (h : P.Strict) :
    ∀ᶠ q in 𝓝 P.coords, q.Guards → ∀ z, LabelBounds z →
      ∃ U : PhysWord, (q.pattern (P 0).w z).moves = U.moves ∧
        U.X_denom = q.X (P 0).w ∧ faceCount U.moves = m + 1 := by
  filter_upwards [h.eventually_regular] with q hr hg z hz
  refine ⟨hr.word hz hg, rfl, hr.denom hz hg, ?_⟩
  exact (objective_eq (P := q.pattern (P 0).w z) (U := hr.word hz hg) rfl 0).1

end Pattern.Strict

namespace Attainment

variable {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)} {W : PhysWord}

theorem smoothPart_zero (h : Attainment V k v P W) : P.coords.smoothPart (P 0).w v = 0 := by
  rw [Variables.smoothPart, h.strict.coords_D, h.strict.coords_X, h.total, sub_self]

theorem eventually_comparison (h : Attainment V k v P W) :
    ∀ᶠ q in 𝓝 P.coords, q.Guards → ∀ z, LabelBounds z →
      q.smoothPart (P 0).w v - q.cost (P 0).w z ≤ 0 := by
  filter_upwards [h.strict.eventually_physical] with q hp hg z hz
  obtain ⟨U, hm, hx, _⟩ := hp hg z hz
  have hc := h.comparison_coords hm z (fun _ => rfl) (fun _ => rfl)
  simp only [Variables.pattern_p, vectorSum, Pattern.sin_sum, ← Pattern.denom_eq hm, hx] at hc
  exact hc

theorem local_max (h : Attainment V k v P W) :
    IsLocalMaxOn (fun u : Variables (k - 1) × (Fin (k - 1 + 2) → ℝ) =>
      u.1.smoothPart (P 0).w v - u.1.cost (P 0).w u.2)
      {u | u.1.Guards ∧ LabelBounds u.2} (P.coords, P.z) := by
  have ht : Tendsto Prod.fst (𝓝 (P.coords, P.z)) (𝓝 P.coords) := continuous_fst.continuousAt
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [ht.eventually h.eventually_comparison] with u hu hg
  rw [h.smoothPart_zero, h.strict.coords_cost, sub_zero]
  exact hu hg.1 _ hg.2

end Attainment

end

end DelaunayDirect.SaturatedTrials
