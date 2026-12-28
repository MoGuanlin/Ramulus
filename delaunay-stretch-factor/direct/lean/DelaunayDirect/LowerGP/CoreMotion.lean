module

public import DelaunayDirect.LowerGP.CoreOrder
import Mathlib.Data.List.Induction

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.CoreStrip

open Set Filter Topology

variable {n : ℕ} {h : ℝ} (S : CoreStrip n)

def moveHinges (xs : List (Hinge S.Vertex)) (e : ℝ) : S.Vertex → Site :=
  xs.foldl (fun p J => J.placeApex S.coreSite p e) S.coreSite

def coreMotion (e : ℝ) : S.Vertex → Site := S.moveHinges S.coreHinges e

@[simp] theorem moveHinges_nil (e : ℝ) : S.moveHinges [] e = S.coreSite := rfl

theorem moveHinges_append_singleton (xs : List (Hinge S.Vertex)) (J : Hinge S.Vertex) (e : ℝ) :
    S.moveHinges (xs ++ [J]) e = J.placeApex S.coreSite (S.moveHinges xs e) e := by
  rw [moveHinges, List.foldl_append]
  rfl

theorem moveHinges_label (xs : List (Hinge S.Vertex)) (e : ℝ) (i : S.Vertex) :
    (S.moveHinges xs e i).label = (S.coreSite i).label := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs J ih =>
    rw [moveHinges_append_singleton]
    by_cases hi : i = J.after.apex
    · rw [hi, Hinge.placeApex_self]
    · rw [Hinge.placeApex_of_ne hi, ih]

@[simp] theorem coreMotion_label (e : ℝ) (i : S.Vertex) :
    (S.coreMotion e i).label = (S.coreSite i).label :=
  S.moveHinges_label _ e i

private theorem map_moveHinges_append (F : Face S.Vertex) (xs ys : List (Hinge S.Vertex)) (e : ℝ)
    (fix : ∀ J ∈ ys, ∀ p, F.map (J.placeApex S.coreSite p e) = F.map p) :
    F.map (S.moveHinges (xs ++ ys) e) = F.map (S.moveHinges xs e) := by
  induction ys using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton ys J ih =>
    rw [← List.append_assoc, moveHinges_append_singleton, fix J (by simp)]
    exact ih fun I hi => fix I (List.mem_append_left _ hi)

namespace Valid

variable {S} (V : S.Valid h)
include V

variable (hh : h ∈ Ioc 0 (1 / 2))
include hh

theorem tendsto_moveHinges {xs : List (Hinge S.Vertex)} (hx : xs ⊆ S.coreHinges) :
    ∀ i, Tendsto (fun e => (S.moveHinges xs e i).point) (𝓝[>] 0) (𝓝 (S.coreSite i).point) := by
  induction xs using List.reverseRecOn with
  | nil => exact fun _ => tendsto_const_nhds
  | append_singleton xs J ih =>
    have hJ := hx (List.mem_append_right xs (List.mem_singleton_self J))
    obtain ⟨hl, hb, ha⟩ := V.coreHinge_ok hh hJ
    simp only [moveHinges_append_singleton]
    exact hl.tendsto_placeApex hb ha (ih ((List.subset_append_left _ _).trans hx))

theorem tendsto_coreMotion (i : S.Vertex) :
    Tendsto (fun e => (S.coreMotion e i).point) (𝓝[>] 0) (𝓝 (S.coreSite i).point) :=
  V.tendsto_moveHinges hh (List.Subset.refl _) i

variable {J : Hinge S.Vertex}

theorem coreMotion_hinge_prefix {xs ys : List (Hinge S.Vertex)}
    (cut : S.coreHinges = xs ++ ys) (hJ : J ∈ xs) (e : ℝ) :
    J.before.map (S.coreMotion e) = J.before.map (S.moveHinges xs e) ∧
    J.after.map (S.coreMotion e) = J.after.map (S.moveHinges xs e) := by
  have hp := V.coreHinges_placeApex hh
  rw [cut] at hp
  rw [coreMotion, cut]
  exact ⟨S.map_moveHinges_append _ _ _ e fun _ hi p => (hp.rel_of_mem_append hJ hi p e).1,
    S.map_moveHinges_append _ _ _ e fun _ hi p => (hp.rel_of_mem_append hJ hi p e).2⟩

theorem coreMotion_placement {xs ys : List (Hinge S.Vertex)}
    (cut : S.coreHinges = xs ++ J :: ys) (e : ℝ) :
    J.before.map (S.coreMotion e) = J.before.map (S.moveHinges xs e) ∧
    J.after.map (S.coreMotion e) =
      J.after.map (J.placeApex S.coreSite (S.moveHinges xs e) e) := by
  have hp := V.coreMotion_hinge_prefix hh (xs := xs ++ [J]) (ys := ys)
    (by rw [cut, List.append_assoc, List.singleton_append])
    (List.mem_append_right xs (List.mem_singleton_self J)) e
  have hJ : J ∈ S.coreHinges := by rw [cut]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨hl, hb, ha⟩ := V.coreHinge_ok hh hJ
  rwa [moveHinges_append_singleton, hl.before_placeApex hb ha] at hp

theorem coreMotion_apex (hJ : J ∈ S.coreHinges) (e : ℝ) :
    S.coreMotion e J.after.apex =
      ⟨(J.before.map (S.coreMotion e)).radialApex (S.coreSite J.after.apex).point e,
        (S.coreSite J.after.apex).label⟩ := by
  obtain ⟨xs, ys, cut⟩ := List.append_of_mem hJ
  obtain ⟨hb, ha⟩ := V.coreMotion_placement hh cut e
  rw [hb]
  exact (congrArg Face.apex ha).trans (J.placeApex_self ..)

theorem placeApex_coreMotion (hJ : J ∈ S.coreHinges) (e : ℝ) :
    J.placeApex S.coreSite (S.coreMotion e) e = S.coreMotion e :=
  Function.update_eq_self_iff.mpr (V.coreMotion_apex hh hJ e).symm

theorem eventually_coreMotion :
    ∀ᶠ e in 𝓝[>] 0, (∀ F ∈ S.coreFaces, (F.map (S.coreMotion e)).Clockwise) ∧
      ∀ J ∈ S.coreHinges, J.Strict (S.coreMotion e) := by
  refine Eventually.and ?_ ?_
  · refine S.coreFaces.finite_toSet.eventually_all.mpr fun F hf => ?_
    exact (F.tendstoPoints_map (V.tendsto_coreMotion hh)).eventually_clockwise
      (V.coreFaces_ok F hf).1
  · refine S.coreHinges.finite_toSet.eventually_all.mpr fun J hJ => ?_
    obtain ⟨hl, hb, ha⟩ := V.coreHinge_ok hh hJ
    have hp := J.before.tendstoPoints_map (V.tendsto_coreMotion hh)
    filter_upwards [hl.eventually_strict_placeApex hb ha hp] with e he
    simpa only [V.placeApex_coreMotion hh hJ] using he.2.2

end Valid

end DelaunayDirect.LowerGP.CoreStrip
