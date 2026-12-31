import OMAReductions.R_oeis_a066023_R4_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @vavo

private def disc (n : ℕ) := (4*n-3)*n^2+4

private theorem nonsquares : ∀ i : Fin 300,
    (disc (301+i.val)).sqrt ^ 2 ≠ disc (301+i.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a066023_R4_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n A L D k lo hi
  intros
  obtain ⟨y, hy⟩ := ‹∃ y : ℤ, y^2+(n:ℤ)*y=(n:ℤ)^3-(n:ℤ)^2+1›
  have eq : disc n = (2*y+n).natAbs ^ 2 := by
    apply Int.ofNat_inj.mp
    unfold disc
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_sub (by omega : 3 ≤ 4*n)]
    push_cast
    rw [sq_abs]
    linarith
  have root (a : ℕ) : Nat.sqrt (a^2) = a :=
    (Nat.eq_sqrt'.mpr ⟨le_rfl, Nat.pow_lt_pow_left (Nat.lt_succ_self a) (by decide : 2 ≠ 0)⟩).symm
  have h := nonsquares ⟨n-301, by omega⟩
  dsimp only at h
  rw [show 301 + (n-301) = n by omega, eq, root] at h
  exact (h rfl).elim
