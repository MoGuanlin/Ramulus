module

public import Mathlib.Topology.Path
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.ArcJoin

open Set

variable {X : Type*} [TopologicalSpace X] {x y z : X} {A B : Set X}

theorem trans_injective {p : Path x y} {q : Path y z}
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hi : range p ∩ range q = {y}) : Function.Injective (p.trans q) := by
  have right_zero {s t : unitInterval} (e : p s = q t) : t = 0 := by
    have h : q t ∈ range p ∩ range q := ⟨⟨s, e⟩, mem_range_self _⟩
    rw [hi, mem_singleton_iff] at h
    exact hq (h.trans q.source.symm)
  intro s t e
  apply Subtype.ext
  rw [Path.trans_apply, Path.trans_apply] at e
  split_ifs at e with hs ht
  · have he : 2 * (s : ℝ) = 2 * t := congrArg Subtype.val (hp e)
    linarith
  · have he : 2 * (t : ℝ) - 1 = 0 := congrArg Subtype.val (right_zero e)
    linarith
  · have he : 2 * (s : ℝ) - 1 = 0 := congrArg Subtype.val (right_zero e.symm)
    linarith
  · have he : 2 * (s : ℝ) - 1 = 2 * t - 1 := congrArg Subtype.val (hq e)
    linarith

def path (a : unitInterval ≃ₜ A) : Path (a 0).val (a 1).val where
  toFun t := (a t).val
  continuous_toFun := continuous_subtypeVal.comp a.continuous
  source' := rfl
  target' := rfl

theorem range_path (a : unitInterval ≃ₜ A) : range (path a) = A :=
  (a.surjective.range_comp Subtype.val).trans Subtype.range_val

variable [T2Space X] (a : unitInterval ≃ₜ A) (b : unitInterval ≃ₜ B)
  (h : (a 1).val = (b 0).val) (hi : A ∩ B = {(a 1).val})

def param : unitInterval ≃ₜ ↥(A ∪ B) :=
  let p := (path a).trans ((path b).cast h rfl)
  have hinj : Function.Injective p :=
    trans_injective (Subtype.val_injective.comp a.injective)
      (Subtype.val_injective.comp b.injective)
      (by rw [Path.cast_coe, range_path, range_path, hi])
  have hr : range p = A ∪ B := by
    unfold p
    rw [Path.trans_range, Path.cast_coe, range_path, range_path]
  (p.continuous.isClosedEmbedding hinj).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr)

theorem param_apply (t : unitInterval) :
    (param a b h hi t).val = ((path a).trans ((path b).cast h rfl)) t := rfl

theorem param_left {s t : unitInterval} (ht : 2 * (s : ℝ) = t) :
    (param a b h hi s).val = (a t).val := by
  have hs : (s : ℝ) ≤ 1 / 2 := by linarith [t.property.2]
  rw [param_apply, ← Path.extend_extends', Path.extend_trans_of_le_half _ _ hs, ht,
    Path.extend_extends']
  rfl

theorem param_right {s t : unitInterval} (ht : 2 * (s : ℝ) - 1 = t) :
    (param a b h hi s).val = (b t).val := by
  have hs : 1 / 2 ≤ (s : ℝ) := by linarith [t.property.1]
  rw [param_apply, ← Path.extend_extends', Path.extend_trans_of_half_le _ _ hs, ht,
    Path.extend_extends']
  rfl

@[simp] theorem param_zero : (param a b h hi 0).val = (a 0).val :=
  (Path.trans (path a) ((path b).cast h rfl)).source

@[simp] theorem param_half : (param a b h hi unitInterval.half).val = (a 1).val :=
  param_left a b h hi (by simp)

@[simp] theorem param_one : (param a b h hi 1).val = (b 1).val :=
  (Path.trans (path a) ((path b).cast h rfl)).target

end DelaunayDirect.DelaunayCompletion.ArcJoin
