import OMAStatements.S_arxiv_2609_31843

open OMA.S_arxiv_2609_31843 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps
  induction steps generalizing σ with
  | nil => intro v; simp [evolve]
  | cons p ps ih =>
    intro v
    obtain ⟨a, i⟩ := p
    simp only [evolve]
    rw [ih]
    simp only [List.count_cons, applyInstruction]
    cases i <;> simp <;> split_ifs <;> omega
