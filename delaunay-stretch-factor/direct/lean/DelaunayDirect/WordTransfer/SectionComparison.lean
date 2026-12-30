import DelaunayDirect.WordTransfer.SectionDeficits

namespace DelaunayDirect.WordTransfer.QueryFrame

open DirectModel

noncomputable section

variable {F : QueryFrame} {S : Finset Pt} {𝒟 : DelaunayTriangulation S}
  {T : Triangle} {f : S → ℝ} {C : ℝ} {P Q : Pt} {D E : S}

namespace CrossedSide.Incident

variable {s s' : F.CrossedSide} (h : s.Incident T)

def siteValue (hT : T ∈ 𝒟.triangles) (C : ℝ) (f : S → ℝ) : ℝ :=
  s.value C T (f ⟨s.A, 𝒟.vertices_subset T hT h.upper⟩) (f ⟨s.B, 𝒟.vertices_subset T hT h.lower⟩)

include h

theorem lifted_of_edgeLabels (hT : T ∈ 𝒟.triangles) (hf : EdgeLabels 𝒟 f) :
    let A : S := ⟨s.A, 𝒟.vertices_subset T hT h.upper⟩
    let B : S := ⟨s.B, 𝒟.vertices_subset T hT h.lower⟩
    F.LiftedIncidence T A.val B.val (f A) (f B) (s.state T (f A) (f B)) := by
  intro A B
  exact h.lifted (hf.on_triangle hT (A := A) (B := B) h.upper h.lower)

theorem value_le_in_triangle (h' : s'.Incident T) (hT : T ∈ 𝒟.triangles)
    (hf : EdgeLabels 𝒟 f) (hpass : ∀ W : PhysWord, W.PassesAt C)
    (hp : Wbtw ℝ s.A P s.B) (hq : Wbtw ℝ s'.A Q s'.B)
    (hy : F.Y P = F.Y Q) (hx : F.X P < F.X Q) :
    h'.siteValue hT C f ≤ h.siteValue hT C f := by
  have hl := h.lifted_of_edgeLabels hT hf
  have hr := h'.lifted_of_edgeLabels hT hf
  exact hl.value_le hr (h.lift_order_of_section h' hp hq hy hx _ _ _ _) hT hf hpass

theorem value_lt_from_entry (hT : T ∈ 𝒟.triangles) (hf : EdgeLabels 𝒟 f)
    (hpass : ∀ W : PhysWord, W.PassesAt C) (hd : D.val ∈ T.vertices)
    (hy : F.Y D.val = 0) (hc : F.InOpenChord T P) (hx : F.X D.val < F.X P) :
    h.siteValue hT C f < f D - C * F.X D.val := by
  rw [← hc.entry_value hd hy hx]
  have hl := hc.lifted_entry hd hy hx (f D)
  have hr := h.lifted_of_edgeLabels hT hf
  exact hl.value_lt hr hr.order_from_entry hT hf hpass (h.entry_changes_pos _ _)

theorem value_le_to_exit (hT : T ∈ 𝒟.triangles) (hf : EdgeLabels 𝒟 f)
    (hpass : ∀ W : PhysWord, W.PassesAt C) (hd : D.val ∈ T.vertices)
    (hy : F.Y D.val = 0) (hc : F.InOpenChord T P) (hx : F.X P < F.X D.val) :
    f D - C * F.X D.val ≤ h.siteValue hT C f := by
  rw [← hc.exit_value hd hy hx]
  have hl := h.lifted_of_edgeLabels hT hf
  have hr := hc.lifted_exit hd hy hx (f D)
  exact hl.value_le hr hl.order_to_exit hT hf hpass

end CrossedSide.Incident

theorem value_le_between_vertices (hT : T ∈ 𝒟.triangles) (hf : EdgeLabels 𝒟 f)
    (hpass : ∀ W : PhysWord, W.PassesAt C) (hd : D.val ∈ T.vertices) (he : E.val ∈ T.vertices)
    (yd : F.Y D.val = 0) (ye : F.Y E.val = 0) (hx : F.X D.val < F.X E.val) :
    f E - C * F.X E.val ≤ f D - C * F.X D.val := by
  obtain ⟨_, hc, hdx, hex⟩ := InOpenChord.of_section
    (T.vertex_mem_region hd) (T.vertex_mem_region he) yd ye hx
  rw [← hc.entry_value hd yd hdx, ← hc.exit_value he ye hex]
  have hl := hc.lifted_entry hd yd hdx (f D)
  have hr := hc.lifted_exit he ye hex (f E)
  exact hl.value_le hr hl.order_to_exit hT hf hpass

end

end DelaunayDirect.WordTransfer.QueryFrame
