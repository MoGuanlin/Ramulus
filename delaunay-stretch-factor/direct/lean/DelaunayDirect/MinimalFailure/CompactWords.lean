import DelaunayDirect.MinimalFailure.CompactMoves
import DelaunayDirect.MinimalFailure.Rescaling

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Set
noncomputable section

def Scaled.xiSq (a : Endpoint) (l : List MoveStep) : ℝ :=
  a.1 ^ 2 + (l.map fun m => jump m ^ 2).sum

theorem Scaled.xiSq_eq (a : Endpoint) (l : List MoveStep) :
    xiSq a l = a.1 ^ 2 + ((trialDirections l).map fun t => t.1 ^ 2).sum := by
  unfold xiSq
  congr 1
  induction l with
  | nil => rfl
  | cons m l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases m <;> simp [jump, trialDirections]

namespace Coordinates
open Scaled

abbrev Row (p : List Bool) := Fin (p.length + 1) → Point

def start {n : ℕ} (q : Fin (n + 1) → Point) : Endpoint := decode (q 0)
def finish {n : ℕ} (q : Fin (n + 1) → Point) : Endpoint := decode (q (Fin.last n))

def moves : (p : List Bool) → Row p → List MoveStep
  | [], _ => []
  | k :: p, q => step k (q 0) (Fin.tail q 0) :: moves p (Fin.tail q)

theorem moves_pattern (p : List Bool) (q : Row p) : (moves p q).map MoveStep.isFace = p := by
  induction p with
  | nil => rfl
  | cons k p ih =>
    rw [moves, List.map_cons, ih]
    cases k <;> rfl

theorem represent {a c : Endpoint} {l : List MoveStep} {p : List Bool}
    (h : ScaledRuns a l c) (hp : l.map MoveStep.isFace = p) :
    ∃ q : Row p, start q = a ∧ moves p q = l ∧ finish q = c := by
  subst p
  induction l generalizing a with
  | nil => exact ⟨fun _ => encode a, rfl, rfl, h⟩
  | cons m l ih =>
    obtain ⟨rfl, _, ht⟩ := h
    obtain ⟨q, hs, hm, hf⟩ := ih ht
    have he : q 0 = encode (dst m) := congrArg encode hs
    rw [List.map_cons]
    refine ⟨Fin.cons (α := fun _ => Point) (encode (src m)) q, ?_, ?_, ?_⟩
    · simp only [start, Fin.cons_zero, decode_encode]
    · rw [moves, Fin.tail_cons, Fin.cons_zero, he, step_encode, hm]
    · exact hf

private theorem runs_start {p : List Bool} (q : Row p) {a : Endpoint}
    (h : ScaledRuns a (moves p q) (finish q)) : a = start q := by
  cases p with
  | nil => exact h
  | cons k p =>
    rw [moves, ScaledRuns] at h
    exact h.1.trans (src_step ..)

theorem runs_cons_iff (k : Bool) (p : List Bool) (q : Row (k :: p)) :
    ScaledRuns (start q) (moves (k :: p) q) (finish q) ↔
      Fits k (q 0) (Fin.tail q 0) ∧
      ScaledRuns (start (Fin.tail q)) (moves p (Fin.tail q)) (finish (Fin.tail q)) := by
  rw [moves, ScaledRuns, src_step]
  constructor
  · rintro ⟨_, hm, ht⟩
    have he := runs_start (p := p) (Fin.tail q) ht
    rw [he] at ht
    exact ⟨⟨hm, he⟩, ht⟩
  · rintro ⟨⟨hm, he⟩, ht⟩
    exact ⟨rfl, hm, he.symm ▸ ht⟩

private theorem continuous_tail (n : ℕ) :
    Continuous (fun q : Fin (n + 1) → Point => Fin.tail q) :=
  continuous_pi fun i => continuous_apply i.succ

private theorem continuous_pair (n : ℕ) :
    Continuous (fun q : Fin (n + 2) → Point => (q 0, Fin.tail q 0)) :=
  (continuous_apply _).prodMk (continuous_apply _)

theorem isClosed_runs (p : List Bool) :
    IsClosed {q : Row p | ScaledRuns (start q) (moves p q) (finish q)} := by
  induction p with
  | nil => simp [moves, ScaledRuns, start, finish]
  | cons k p ih =>
    simp only [runs_cons_iff, ofPred_and]
    exact ((isClosed_fits k).preimage (continuous_pair p.length)).inter
      (ih.preimage (continuous_tail (p.length + 1)))

theorem cut_eq (p : List Bool) (q : Row p) (i : Fin (p.length + 1)) :
    decode (q i) = finish q ∨ ∃ m ∈ moves p q, decode (q i) = src m := by
  induction p with
  | nil =>
    exact .inl (congrArg (decode ∘ q) (Subsingleton.elim (α := Fin 1) i (Fin.last 0)))
  | cons k p ih =>
    rw [moves]
    cases i using Fin.cases with
    | zero => exact .inr ⟨_, List.mem_cons_self .., (src_step ..).symm⟩
    | succ j =>
      rcases ih (Fin.tail q) j with h | ⟨m, hm, he⟩
      · exact .inl h
      · exact .inr ⟨m, List.mem_cons_of_mem _ hm, he⟩

private theorem continuous_total (f : MoveStep → ℝ) (total : List MoveStep → ℝ)
    (cons : ∀ m l, total (m :: l) = f m + total l)
    (hf : ∀ k, Continuous (fun z : Point × Point => f (step k z.1 z.2))) (p : List Bool) :
    Continuous (fun q : Row p => total (moves p q)) := by
  induction p with
  | nil =>
    simp only [moves]
    exact continuous_const
  | cons k p ih =>
    simp only [moves, cons]
    exact ((hf k).comp (continuous_pair p.length)).add
      (ih.comp (continuous_tail (p.length + 1)))

theorem continuous_S (p : List Bool) :
    Continuous (fun q : Row p => S (start q) (moves p q) (finish q)) := by
  have hj := continuous_total jump (fun l => (l.map jump).sum)
    (by intros; simp) continuous_jump p
  simp only [S_eq, start, finish, decode]
  exact ((continuous_apply _).fst.add hj).add (continuous_apply _).fst

theorem continuous_X (p : List Bool) :
    Continuous (fun q : Row p => X (start q) (moves p q) (finish q)) := by
  have ht := continuous_total MoveStep.trialXContrib totalTrialX
    (fun _ _ => rfl) continuous_trialXContrib p
  have term (i : Fin (p.length + 1)) :
      Continuous (fun q : Row p => (q i).1 * sin (q i).2.1) :=
    (continuous_apply i).fst.mul (continuous_sin.comp (continuous_apply i).snd.fst)
  simp only [X_eq, start, finish, decode]
  exact ((term 0).add ht).add (term (Fin.last p.length))

theorem continuous_E (V : ℝ) (p : List Bool) :
    Continuous (fun q : Row p => E V (start q) (moves p q) (finish q)) := by
  have hg := continuous_total MoveStep.faceContrib totalFaceGain
    (fun _ _ => rfl) continuous_faceContrib p
  exact hg.sub (continuous_const.mul (continuous_X p))

theorem continuous_xiSq (p : List Bool) :
    Continuous (fun q : Row p => xiSq (start q) (moves p q)) := by
  have hj := continuous_total (fun m => jump m ^ 2) (fun l => (l.map fun m => jump m ^ 2).sum)
    (by intros; simp) continuous_jump_sq p
  simp only [xiSq, start, decode]
  exact ((continuous_apply _).fst.pow 2).add hj

def family (p : List Bool) : Set (Row p) :=
  {q | NormalizedWord p (start q) (moves p q) (finish q)}

theorem mem_family {p : List Bool} {q : Row p} :
    q ∈ family p ↔ NormalizedWord p (start q) (moves p q) (finish q) := Iff.rfl

theorem isClosed_family (p : List Bool) : IsClosed (family p) := by
  have constraints (q : Row p) : NormalizedWord p (start q) (moves p q) (finish q) ↔
      ScaledRuns (start q) (moves p q) (finish q) ∧ (start q).2.t = π ∧
      (finish q).2.t = 0 ∧ S (start q) (moves p q) (finish q) = 1 :=
    ⟨fun h => ⟨h.path, h.entry, h.exit, h.unit⟩,
      fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, moves_pattern p q, h.2.2.2⟩⟩
  simp only [family, constraints, ofPred_and]
  refine (isClosed_runs p).inter (IsClosed.inter ?_ (IsClosed.inter ?_
    (isClosed_eq (continuous_S p) continuous_const)))
  all_goals simp only [start, finish, decode]; apply isClosed_eq <;> fun_prop

theorem isCompact_family (p : List Bool) : IsCompact (family p) := by
  have box : IsCompact {q : Row p | ∀ i, q i ∈ endpoints} :=
    isCompact_pi_infinite (fun _ => isCompact_endpoints)
  apply box.of_isClosed_subset (isClosed_family p)
  intro q hq i
  have h := mem_family.mp hq
  change ScaledEndpoint (decode (q i)) ∧ (decode (q i)).1 ≤ 1
  rcases cut_eq p q i with he | ⟨m, hm, he⟩
  · rw [he]
    exact ⟨h.ends.2, h.endpoint_bounds.2.trans_eq h.unit⟩
  · rw [he]
    exact ⟨(h.path.move hm).ends.1, (h.move_bounds hm).1.2.trans_eq h.unit⟩

end Coordinates

open Coordinates Scaled

theorem NormalizedWord.coordinates {p : List Bool} {a c : Endpoint} {l : List MoveStep}
    (h : NormalizedWord p a l c) :
    ∃ q ∈ family p, start q = a ∧ moves p q = l ∧ finish q = c := by
  obtain ⟨q, ha, hl, hc⟩ := represent h.path h.pattern
  exact ⟨q, mem_family.mpr (by rw [ha, hl, hc]; exact h), ha, hl, hc⟩

structure JointMaximum (V : ℝ) (p : List Bool) (a : Endpoint) (l : List MoveStep) (c : Endpoint) :
    Prop extends NormalizedWord p a l c where
  maximal : ∀ {u k v}, NormalizedWord p u k v → E V u k v ≤ E V a l c
  secondary : ∀ {u k v}, NormalizedWord p u k v → E V u k v = E V a l c →
    xiSq u k ≤ xiSq a l

theorem NormalizedWord.jointMaximum {p : List Bool} {a c : Endpoint} {l : List MoveStep}
    (h : NormalizedWord p a l c) (V : ℝ) : ∃ u k v, JointMaximum V p u k v := by
  obtain ⟨q, hq, _⟩ := h.coordinates
  let e (r : Row p) := E V (start r) (moves p r) (finish r)
  have he : Continuous e := continuous_E V p
  obtain ⟨r, hr, hmax⟩ := (isCompact_family p).exists_isMaxOn ⟨q, hq⟩ he.continuousOn
  have hc : IsCompact (family p ∩ {s | e s = e r}) :=
    (isCompact_family p).inter_right (isClosed_eq he continuous_const)
  obtain ⟨s, ⟨hs, eq⟩, hsecond⟩ := hc.exists_isMaxOn ⟨r, hr, rfl⟩
    (continuous_xiSq p).continuousOn
  change e s = e r at eq
  refine ⟨start s, moves p s, finish s, mem_family.mp hs, ?_, ?_⟩
  · intro u k v h'
    obtain ⟨t, ht, rfl, rfl, rfl⟩ := h'.coordinates
    exact (hmax ht).trans_eq eq.symm
  · intro u k v h' heq
    obtain ⟨t, ht, rfl, rfl, rfl⟩ := h'.coordinates
    exact hsecond (a := t) ⟨ht, heq.trans eq⟩

theorem Shortest.positive_maximum {V : ℝ} {a c : Endpoint} {l : List MoveStep}
    (h : Shortest V a l c) (he : a.2.IsEntry) (hx : c.2.IsExit) :
    ∃ u k v, JointMaximum V (l.map MoveStep.isFace) u k v ∧ 0 < E V u k v := by
  obtain ⟨hn, _, _, _, hp⟩ := h.normalized he hx
  obtain ⟨u, k, v, hm⟩ := hn.jointMaximum V
  exact ⟨u, k, v, hm, hp.trans_le (hm.maximal hn)⟩

end
end DelaunayDirect.MinimalFailure
