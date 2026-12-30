module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryPinSimilarity
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryContractedLabels
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Order.Filter.Finite

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Filter Topology

variable {n : ℕ} (D : AuxiliaryDevelopment n)

def secondPin (i : Fin (n + 1)) : (D.cell i).Vertex :=
  if i = 0 then (D.cell i).exit + 1 else (D.cell i).entry + 1

@[simp] theorem secondPin_zero : D.secondPin 0 = (D.cell 0).exit + 1 := ite_eq_left rfl

@[simp] theorem secondPin_succ (r : Fin n) :
    D.secondPin r.succ = (D.cell r.succ).entry + 1 := ite_eq_right r.succ_ne_zero

variable [NeZero n]

theorem first_pins :
    (D.cell 0).vertex (D.cell 0).entry = 0 ∧
    (D.cell 0).vertex (D.secondPin 0) = (D.separator 0).U := by
  rw [← D.develop_vertexMap, D.vertexMap_source, D.develop_source, D.secondPin_zero]
  exact ⟨rfl, (D.exit_endpoints 0).2⟩

theorem pins_ne (i : Fin (n + 1)) : (D.cell i).entry ≠ D.secondPin i := by
  apply ne_of_apply_ne (D.cell i).vertex
  cases i using Fin.cases with
  | zero =>
    rw [D.first_pins.1, D.first_pins.2]
    exact ne_of_apply_ne Complex.im (D.separator 0).upper.ne
  | succ r =>
    rw [D.secondPin_succ]
    exact (D.cell r.succ).side_endpoints_ne _

def pinTargets (u : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ × ℂ :=
  Fin.induction (motive := fun _ => ℂ × ℂ) (0, (D.separator 0).U) fun r p =>
    let C := D.cell r.castSucc
    let f := C.variationVertex C.entry (D.secondPin r.castSucc) p.1 p.2 (u r.castSucc)
    (f (C.exit + 1), f C.exit)

def movedCellVertex (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : (D.cell i).Vertex → ℂ :=
  (D.cell i).variationVertex (D.cell i).entry (D.secondPin i)
    (D.pinTargets u i).1 (D.pinTargets u i).2 (u i)

theorem pinTargets_first (u : Fin (n + 1) → ℂ) :
    D.pinTargets u 0 = (0, (D.separator 0).U) := rfl

theorem pinTargets_succ (u : Fin (n + 1) → ℂ) (r : Fin n) :
    D.pinTargets u r.succ =
      (D.movedCellVertex u r.castSucc ((D.cell r.castSucc).exit + 1),
       D.movedCellVertex u r.castSucc (D.cell r.castSucc).exit) := rfl

theorem movedCellVertex_of_targets {u : Fin (n + 1) → ℂ} {i : Fin (n + 1)}
    (h : D.pinTargets u i =
      ((D.cell i).vertex (D.cell i).entry, (D.cell i).vertex (D.secondPin i))) :
    D.movedCellVertex u i = (D.cell i).imageVertex (D.cell i).entry (D.secondPin i) (u i) := by
  rw [movedCellVertex, h]
  exact (D.cell i).variationVertex_self (D.pins_ne i) _

theorem pinTargets_zero (i : Fin (n + 1)) :
    D.pinTargets 0 i =
      ((D.cell i).vertex (D.cell i).entry, (D.cell i).vertex (D.secondPin i)) := by
  induction i using Fin.induction with
  | zero => rw [D.pinTargets_first, D.first_pins.1, D.first_pins.2]
  | succ r ih =>
    rw [D.pinTargets_succ, D.movedCellVertex_of_targets ih, Pi.zero_apply,
      (D.cell r.castSucc).imageVertex_zero (D.pins_ne _), D.secondPin_succ,
      (D.exit_endpoints r).2, (D.exit_endpoints r).1,
      (D.entry_endpoints r).1, (D.entry_endpoints r).2]

@[simp] theorem movedCellVertex_zero (i : Fin (n + 1)) :
    D.movedCellVertex 0 i = (D.cell i).vertex := by
  rw [D.movedCellVertex_of_targets (D.pinTargets_zero i), Pi.zero_apply,
    (D.cell i).imageVertex_zero (D.pins_ne i)]

private theorem analyticAt_cell_of_targets {i : Fin (n + 1)}
    (h : AnalyticAt ℂ (fun u => D.pinTargets u i) 0) (x : (D.cell i).Vertex) :
    AnalyticAt ℂ (fun u => D.movedCellVertex u i x) 0 :=
  (D.cell i).analyticAt_variationVertex (D.pins_ne i)
    (analyticAt_fst.comp h) (analyticAt_snd.comp h)
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt 0) rfl x

theorem analyticAt_pinTargets (i : Fin (n + 1)) :
    AnalyticAt ℂ (fun u => D.pinTargets u i) 0 := by
  induction i using Fin.induction with
  | zero =>
    simp only [D.pinTargets_first]
    exact analyticAt_const
  | succ r ih =>
    simp only [D.pinTargets_succ]
    exact (D.analyticAt_cell_of_targets ih _).prod (D.analyticAt_cell_of_targets ih _)

theorem analyticAt_movedCellVertex (i : Fin (n + 1)) (x : (D.cell i).Vertex) :
    AnalyticAt ℂ (fun u => D.movedCellVertex u i x) 0 :=
  D.analyticAt_cell_of_targets (D.analyticAt_pinTargets i) x

theorem tendsto_pinTargets (i : Fin (n + 1)) :
    Tendsto (fun u => D.pinTargets u i) (𝓝 0)
      (𝓝 ((D.cell i).vertex (D.cell i).entry, (D.cell i).vertex (D.secondPin i))) := by
  rw [← D.pinTargets_zero]
  exact (D.analyticAt_pinTargets i).continuousAt.tendsto

theorem eventually_pinTargets_ne :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), ∀ i, (D.pinTargets u i).1 ≠ (D.pinTargets u i).2 := by
  refine eventually_all.mpr fun i => ?_
  have ht := D.tendsto_pinTargets i
  have h := (ht.fst_nhds.sub ht.snd_nhds).eventually_ne
    (sub_ne_zero.mpr ((D.cell i).vertex_injective.ne (D.pins_ne i)))
  exact h.mono fun _ hu => sub_ne_zero.mp hu

theorem eventually_pinDomain :
    ∀ᶠ u in 𝓝 (0 : Fin (n + 1) → ℂ), (∀ i, u i ≠ -1) ∧
      (∀ i, (D.pinTargets u i).1 ≠ (D.pinTargets u i).2) ∧
      ∀ i, ∀ z ∈ Metric.sphere (D.cell i).center (D.cell i).radius,
        TwoPin.denom ((D.cell i).vertex (D.cell i).entry)
          ((D.cell i).vertex (D.secondPin i)) (u i) z ≠ 0 := by
  have h (i : Fin (n + 1)) : Tendsto (fun u : Fin (n + 1) → ℂ => u i) (𝓝 0) (𝓝 0) :=
    (continuous_apply i).tendsto 0
  filter_upwards [D.eventually_pinTargets_ne,
    eventually_all.mpr (fun i => (h i).eventually ((D.cell i).eventually_twoPin (D.pins_ne i)))]
    with u ht hu
  exact ⟨fun i => (hu i).1, ht, fun i => (hu i).2.1⟩

variable {u : Fin (n + 1) → ℂ}

theorem movedCellVertex_pins {i : Fin (n + 1)} (hi : u i ≠ -1) :
    D.movedCellVertex u i (D.cell i).entry = (D.pinTargets u i).1 ∧
    D.movedCellVertex u i (D.secondPin i) = (D.pinTargets u i).2 :=
  (D.cell i).variationVertex_pins (D.pins_ne i) _ _ hi

theorem movedCellVertex_join (r : Fin n) (hr : u r.succ ≠ -1) :
    D.movedCellVertex u r.castSucc (D.cell r.castSucc).exit =
      D.movedCellVertex u r.succ ((D.cell r.succ).entry + 1) ∧
    D.movedCellVertex u r.castSucc ((D.cell r.castSucc).exit + 1) =
      D.movedCellVertex u r.succ (D.cell r.succ).entry := by
  have h := D.movedCellVertex_pins hr
  rw [D.secondPin_succ, D.pinTargets_succ] at h
  exact ⟨h.2.symm, h.1.symm⟩

theorem existsUnique_movedVertex (hu : ∀ i, u i ≠ -1) :
    ∃! g : D.boundary.Vertex → ℂ, ∀ i x, g (D.vertexMap i x) = D.movedCellVertex u i x :=
  D.existsUnique_vertexMap_values (D.movedCellVertex u)
    (fun r => D.movedCellVertex_join r (hu r.succ))

def movedVertex (u : Fin (n + 1) → ℂ) (v : D.boundary.Vertex) : ℂ :=
  let h := D.exists_vertexMap v
  D.movedCellVertex u h.choose h.choose_spec.choose

theorem eq_movedVertex {g : D.boundary.Vertex → ℂ}
    (hg : ∀ i x, g (D.vertexMap i x) = D.movedCellVertex u i x) : g = D.movedVertex u := by
  funext v
  have h := D.exists_vertexMap v
  exact (congrArg g h.choose_spec.choose_spec.symm).trans (hg _ _)

@[simp] theorem movedVertex_zero : D.movedVertex 0 = D.develop :=
  (D.eq_movedVertex (by simp)).symm

theorem movedVertex_vertexMap (hu : ∀ i, u i ≠ -1) (i : Fin (n + 1)) (x : (D.cell i).Vertex) :
    D.movedVertex u (D.vertexMap i x) = D.movedCellVertex u i x := by
  obtain ⟨g, hg⟩ := (D.existsUnique_movedVertex hu).exists
  rw [← D.eq_movedVertex hg, hg]

theorem pinTargets_succ_eq_join (hu : ∀ i, u i ≠ -1) (r : Fin n) :
    D.pinTargets u r.succ =
      (D.movedVertex u (D.boundary.joinUpper r), D.movedVertex u (D.boundary.joinLower r)) := by
  rw [D.pinTargets_succ, ← D.movedVertex_vertexMap hu, ← D.movedVertex_vertexMap hu,
    (D.vertexMap_exit_endpoints r).2, (D.vertexMap_exit_endpoints r).1]

theorem movedVertex_fixed (hu : ∀ i, u i ≠ -1) :
    D.movedVertex u D.boundary.source = 0 ∧
    D.movedVertex u (D.boundary.joinUpper 0) = (D.separator 0).U := by
  have h := D.movedCellVertex_pins (hu 0)
  rw [← D.movedVertex_vertexMap hu, ← D.movedVertex_vertexMap hu, D.vertexMap_source,
    D.secondPin_zero, D.pinTargets_first] at h
  have he : D.vertexMap 0 ((D.cell 0).exit + 1) = D.boundary.joinUpper 0 :=
    (D.vertexMap_exit_endpoints 0).2
  rw [he] at h
  exact h

theorem analyticAt_movedVertex_apply (v : D.boundary.Vertex) :
    AnalyticAt ℂ (fun u => D.movedVertex u v) 0 :=
  D.analyticAt_movedCellVertex _ _

theorem analyticAt_movedVertex : AnalyticAt ℂ D.movedVertex 0 :=
  AnalyticAt.pi (f := fun v u => D.movedVertex u v) D.analyticAt_movedVertex_apply

theorem tendsto_movedVertex : Tendsto D.movedVertex (𝓝 0) (𝓝 D.develop) := by
  simpa only [D.movedVertex_zero] using D.analyticAt_movedVertex.continuousAt.tendsto

theorem tendsto_movedTarget :
    Tendsto (fun u => D.movedVertex u D.boundary.target) (𝓝 0) (𝓝 1) := by
  simpa only [D.develop_target] using D.tendsto_movedVertex.apply_nhds D.boundary.target

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment
