import OMAStatements.S_mo_406009

namespace OMA.Sol_mo_406009

theorem rot_pow (k : ℕ) : ∀ j : ℕ, ∀ i : Fin (k+1),
    (((finRotate (k+1)) ^ j) i : ℕ) = (i + j) % (k+1) := by
  intro j
  induction j with
  | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
  | succ j ih =>
    intro i
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_succ_apply, Fin.val_add, ih]
    simp only [Fin.val_one']
    rw [← Nat.add_mod, add_assoc]

theorem L (N k m : ℕ) (hN : N = k + 1) (σ : Equiv.Perm (Fin N))
    (h : ∀ i : Fin N, (σ i : ℕ) = (i + m) % N) : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (k * m) := by
  subst hN
  have : σ = finRotate (k+1) ^ m := by
    ext i
    rw [h, rot_pow]
  rw [this, map_pow, sign_finRotate, ← pow_mul]
  simp

end OMA.Sol_mo_406009

open OMA.Sol_mo_406009 in
theorem OMA.solution : type_of% @OMA.S_mo_406009.main := by
  intro n m
  rcases Nat.eq_zero_or_pos (n + m) with h | h
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
    have hs : ∀ σ : Equiv.Perm (Fin (0+0)), Equiv.Perm.sign σ = 1 := fun σ => by
      rw [show σ = 1 from Equiv.ext (fun i => i.elim0), map_one]
    rw [hs]; simp
  · have key : ∀ i : Fin (n + m),
        (((finAddFlip : Fin (n + m) ≃ Fin (m + n)).trans (finCongr (Nat.add_comm m n)) i : Fin (n+m)) : ℕ)
          = (i + m) % (n + m) := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Equiv.trans_apply, finAddFlip_apply_castAdd, finCongr_apply, Fin.val_cast,
          Fin.val_natAdd, Fin.val_castAdd]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [Equiv.trans_apply, finAddFlip_apply_natAdd, finCongr_apply, Fin.val_cast,
          Fin.val_natAdd, Fin.val_castAdd]
        rw [show n + j + m = j + (n + m) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [L (n + m) (n + m - 1) m (by omega) _ key]
    rcases m with _ | m
    · simp
    · have he : Even ((m + 1) * m) := by simpa using Nat.even_mul_pred_self (m+1)
      rw [show (n + (m + 1) - 1) * (m + 1) = n * (m + 1) + (m + 1) * m by
        rw [show n + (m + 1) - 1 = n + m by omega]; ring, pow_add, Even.neg_one_pow he, mul_one]
