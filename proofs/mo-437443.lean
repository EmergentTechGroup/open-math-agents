import OMAStatements.S_mo_437443

namespace OMA.Sol_mo_437443
open OMA.S_mo_437443

abbrev V (n : ℕ) := Fin n × Fin n × Fin n

def D {n : ℕ} (p q : V n) : ℤ :=
  (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) ^ 2 + (((p.2.1 : ℕ) : ℤ) - ((q.2.1 : ℕ) : ℤ)) ^ 2 +
    (((p.2.2 : ℕ) : ℤ) - ((q.2.2 : ℕ) : ℤ)) ^ 2

theorem hadj {n : ℕ} (p q : V n) : (knightGraph n).Adj p q ↔ D p q = 5 := by
  simp only [knightGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rw [← h]; unfold D; ring
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    unfold D at h
    simp at h

def R : ℕ → V 4 → Finset (V 4)
  | 0, u => {u}
  | k + 1, u => insert u ((Finset.univ.filter (fun x => D u x = 5)).biUnion (R k))

theorem walk_mem {u v : V 4} (w : (knightGraph 4).Walk u v) : v ∈ R w.length u := by
  induction w with
  | nil => simp [R]
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.length_cons, R]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj a b).mp h⟩, ih⟩

theorem mem_walk : ∀ (k : ℕ) (u v : V 4), v ∈ R k u →
    ∃ w : (knightGraph 4).Walk u v, w.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro u v hv
    simp [R] at hv
    subst hv
    exact ⟨SimpleGraph.Walk.nil, le_refl _⟩
  | succ k ih =>
    intro u v hv
    rw [R, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
    · obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
      have hux : (knightGraph 4).Adj u x := (hadj u x).mpr (Finset.mem_filter.mp hx).2
      obtain ⟨w, hw⟩ := ih x v hvx
      exact ⟨SimpleGraph.Walk.cons hux w, by rw [SimpleGraph.Walk.length_cons]; omega⟩

theorem mono : ∀ (k : ℕ) (u v : V 4), v ∈ R k u → v ∈ R (k + 1) u := by
  intro k
  induction k with
  | zero =>
    intro u v hv
    simp [R] at hv ⊢
    exact Or.inl hv
  | succ k ih =>
    intro u v hv
    rw [R, Finset.mem_insert] at hv
    rw [R, Finset.mem_insert]
    rcases hv with h | hv
    · exact Or.inl h
    · obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
      exact Or.inr (Finset.mem_biUnion.mpr ⟨x, hx, ih x v hvx⟩)

theorem mono_le (u v : V 4) (k m : ℕ) (hkm : k ≤ m) (hv : v ∈ R k u) : v ∈ R m u := by
  induction m, hkm using Nat.le_induction with
  | base => exact hv
  | succ m _ ih => exact mono m u v ih

theorem isolated {n : ℕ} (c : V n) (hc : ∀ x : V n, D c x ≠ 5) (t : V n) (ht : c ≠ t) :
    ¬ (knightGraph n).Reachable c t := by
  rintro ⟨w⟩
  have key : ∀ (u v : V n) (w : (knightGraph n).Walk u v), u = c → v = t → False := by
    intro u v w
    cases w with
    | nil => intro h1 h2; exact ht (h1.symm.trans h2)
    | cons h _ => intro h1 _; subst h1; exact hc _ ((hadj _ _).mp h)
  exact key _ _ w rfl rfl

theorem R4 : R 4 (0, 0, 0) = Finset.univ := by decide +kernel
theorem R3 : (2, 3, 3) ∉ R 3 ((0, 0, 0) : V 4) := by decide +kernel

end OMA.Sol_mo_437443

open OMA.Sol_mo_437443 in
theorem OMA.solution : type_of% @OMA.S_mo_437443.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isolated _ (by decide) _ (by decide)
  · intro h
    exact isolated ((1, 1, 1) : V 3) (by decide) (0, 0, 0) (by decide) h.symm
  · intro q
    have hq : q ∈ R 4 (0, 0, 0) := by rw [R4]; exact Finset.mem_univ _
    exact mem_walk 4 _ _ hq
  · refine ⟨(2, 3, 3), fun w => ?_⟩
    by_contra hc
    push Not at hc
    exact R3 (mono_le _ _ _ 3 (by omega) (walk_mem w))
