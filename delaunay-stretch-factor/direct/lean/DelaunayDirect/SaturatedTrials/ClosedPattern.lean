import DelaunayDirect.DirectModel

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real Set

noncomputable section

@[mk_iff] structure ClosedState (s : PhysState) : Prop where
  direction : 0 ≤ s.φ ∧ s.φ ≤ π
  angle : 0 ≤ s.t ∧ s.t ≤ π
  label : |s.e| ≤ sin s.t
  height : cos (s.φ + s.t) ≤ s.h ∧ s.h ≤ cos (s.φ - s.t)

abbrev StateCoords := ℝ × ℝ × ℝ × ℝ
abbrev FaceData := ℝ × StateCoords × StateCoords

namespace FaceData

def ofStates (w : ℝ) (a b : PhysState) : FaceData :=
  (w, (a.φ, a.t, a.e, a.h), (b.φ, b.t, b.e, b.h))

def state (p : StateCoords) : PhysState := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
def w (F : FaceData) := F.1
def src (F : FaceData) := state F.2.1
def dst (F : FaceData) := state F.2.2
def μ (F G : FaceData) := trialMu F.w G.w F.dst G.src
def face (F : FaceData) := MoveStep.face F.w F.src F.dst
def trial (F G : FaceData) := MoveStep.trial F.w G.w F.dst G.src

@[mk_iff] structure ClosedFace (F : FaceData) : Prop where
  weight : 0 ≤ F.w
  start : ClosedState F.src
  finish : ClosedState F.dst
  height : F.src.h = F.dst.h
  guard : |F.dst.φ - F.src.φ| ≤ F.src.t - F.dst.t
  residual : F.dst.alpha = F.src.alpha

theorem ClosedFace.rotation {F : FaceData} (h : F.ClosedFace) :
    let l := F.src.t - F.dst.t
    F.w * sin F.dst.t = F.w * sin F.src.t * cos l - F.w * cos F.src.t * sin l ∧
    F.w * cos F.dst.t = F.w * sin F.src.t * sin l + F.w * cos F.src.t * cos l ∧
    F.w * F.dst.h = F.w * F.src.h := by
  intro l
  have ht : F.src.t - l = F.dst.t := sub_sub_cancel _ _
  refine ⟨?_, ?_, by rw [h.height]⟩
  · conv_lhs => rw [← ht, sin_sub]
    ring
  · conv_lhs => rw [← ht, cos_sub]
    ring

@[mk_iff] structure ClosedTrial (F G : FaceData) : Prop where
  direction : F.dst.φ = G.src.φ
  order : F.dst.t ≤ G.src.t
  nonneg : 0 ≤ F.μ G
  width : F.w * sin F.dst.t = G.w * sin G.src.t
  label : F.w * F.dst.e = G.w * G.src.e
  height : F.w * F.dst.h - G.w * G.src.h = F.μ G * cos F.dst.φ

theorem ClosedTrial.weight_le {F G : FaceData} (ht : F.ClosedTrial G) (hw : 0 ≤ F.w) :
    G.w ≤ F.w + F.μ G := by
  have normSq (w t : ℝ) : (w * sin t) ^ 2 + (w * cos t) ^ 2 = w ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one]
  apply le_of_sq_le_sq _ (add_nonneg hw ht.nonneg)
  calc
    G.w ^ 2 = (G.w * sin G.src.t) ^ 2 + (G.w * cos G.src.t) ^ 2 := (normSq _ _).symm
    _ = F.w ^ 2 - 2 * (F.w * cos F.dst.t) * F.μ G + (F.μ G) ^ 2 := by
      rw [← ht.width, ← normSq F.w F.dst.t]
      unfold μ trialMu
      ring
    _ ≤ (F.w + F.μ G) ^ 2 := by
      have hy := mul_le_mul_of_nonneg_left (neg_one_le_cos F.dst.t) hw
      linarith only [mul_le_mul_of_nonneg_right hy ht.nonneg]

end FaceData

abbrev Pattern (m : ℕ) := Fin (m + 1) → FaceData

namespace Pattern

open FaceData

variable {m : ℕ}

def S (P : Pattern m) :=
  (P 0).w + (∑ j : Fin m, (P j.castSucc).μ (P j.succ)) + (P (Fin.last m)).w

def X (P : Pattern m) :=
  (P 0).w * sin (P 0).src.φ +
    (∑ j : Fin m, (P j.castSucc).μ (P j.succ) * sin (P j.castSucc).dst.φ) +
    (P (Fin.last m)).w * sin (P (Fin.last m)).dst.φ

def D (P : Pattern m) := ∑ i, (P i).w * ((P i).src.t - (P i).dst.t)

@[mk_iff] structure Feasible (P : Pattern m) : Prop where
  faces : ∀ i, (P i).ClosedFace
  trials : ∀ j : Fin m, (P j.castSucc).ClosedTrial (P j.succ)
  entry : (P 0).src.t = π ∧ (P 0).src.e = 0 ∧ (P 0).src.h = -cos (P 0).src.φ
  exit : (P (Fin.last m)).dst.t = 0 ∧ (P (Fin.last m)).dst.e = 0 ∧
    (P (Fin.last m)).dst.h = cos (P (Fin.last m)).dst.φ

private theorem telescope (f : Fin (m + 1) → ℝ) :
    (∑ j : Fin m, (f j.castSucc - f j.succ)) = f 0 - f (Fin.last m) := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

variable {P : Pattern m}

theorem Feasible.weight_le (h : P.Feasible) (i : Fin (m + 1)) :
    (P i).w ≤ (P 0).w + ∑ j : Fin m, (P j.castSucc).μ (P j.succ) := by
  have eq := telescope (fun a => -(P (min a i)).w)
  simp only [min_eq_left (Fin.zero_le i), min_eq_right (Fin.le_last i)] at eq
  rw [add_comm, ← sub_le_iff_le_add, ← neg_sub_neg, ← eq]
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : j.succ ≤ i
  · rw [min_eq_left hij, min_eq_left (j.castSucc_le_succ.trans hij)]
    linarith only [(h.trials j).weight_le (h.faces j.castSucc).weight]
  · rw [min_eq_right (le_of_not_ge hij),
      min_eq_right (Fin.le_castSucc_iff.mpr (lt_of_not_ge hij)), sub_self]
    exact (h.trials j).nonneg

theorem Feasible.suffix (h : P.Feasible) (i : Fin (m + 1)) :
    (P i).w * (P i).src.h =
      (∑ j : Fin m with i ≤ j.castSucc,
        (P j.castSucc).μ (P j.succ) * cos (P j.castSucc).dst.φ) +
        (P (Fin.last m)).w * cos (P (Fin.last m)).dst.φ := by
  have eq := telescope (fun a => (P (max a i)).w * (P (max a i)).src.h)
  simp only [max_eq_right (Fin.zero_le i), max_eq_left (Fin.le_last i),
    (h.faces (Fin.last m)).height, h.exit.2.2] at eq
  rw [← sub_eq_iff_eq_add, ← eq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hij
  · rw [max_eq_left hij, max_eq_left (hij.trans j.castSucc_le_succ), (h.faces j.castSucc).height]
    exact (h.trials j).height
  · rw [max_eq_right (le_of_not_ge hij),
      max_eq_right (Fin.castSucc_lt_iff_succ_le.mp (lt_of_not_ge hij)), sub_self]

theorem Feasible.balance (h : P.Feasible) :
    (P 0).w * cos (P 0).src.φ +
      (∑ j : Fin m, (P j.castSucc).μ (P j.succ) * cos (P j.castSucc).dst.φ) +
      (P (Fin.last m)).w * cos (P (Fin.last m)).dst.φ = 0 := by
  have eq := h.suffix 0
  simp only [Fin.zero_le, Finset.filter_true, h.entry.2.2] at eq
  linarith

end Pattern

end

end DelaunayDirect.SaturatedTrials
