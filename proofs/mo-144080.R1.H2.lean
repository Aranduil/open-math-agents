import OMAReductions.R_mo_144080_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: https://mathoverflow.net/questions/144080
-- Use the actual continuants, so reducing a fraction cannot shrink the denominator.

open GenContFract

private theorem integralPair (x : ℝ) (n : ℕ) :
    ∃ u v : ℤ, (GenContFract.of x).contsAux n = ⟨(u : ℝ), (v : ℝ)⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1,0,by simp [contsAux]⟩
  | one => exact ⟨⌊x⌋,1,by simp [contsAux]⟩
  | more n h₀ h₁ =>
    obtain ⟨u,v,h⟩ := h₁
    cases he : (GenContFract.of x).s.get? n with
    | none => exact ⟨u,v,by rw [contsAux,he]; exact h⟩
    | some z =>
      obtain ⟨s,t,h'⟩ := h₀
      obtain ⟨ha,b,hb⟩ := of_partNum_eq_one_and_exists_int_partDen_eq he
      refine ⟨b*u+s,b*v+t,?_⟩
      rw [contsAux_recurrence he h' h]
      simp [ha,hb]

theorem OMA.solution : OMA.R_mo_144080_R1.H2 := by
  intro x i a ha hi
  have hn : ¬ (GenContFract.of x).TerminatedAt i := by
    simp [terminatedAt_iff_partDen_none,hi]
  have hf : (Nat.fib (i+1) : ℝ) ≤ (GenContFract.of x).dens i :=
    succ_nth_fib_le_of_nth_den (Or.inr (mt (terminated_stable (Nat.sub_le i 1)) hn))
  obtain ⟨p,d,h⟩ := integralPair x (i+1)
  have hq : (GenContFract.of x).dens i = (d : ℝ) := congrArg GenContFract.Pair.b h
  have hp : (GenContFract.of x).nums i = (p : ℝ) := congrArg GenContFract.Pair.a h
  rw [hq] at hf
  have hd : (Nat.fib (i+1) : ℤ) ≤ d := by exact_mod_cast hf
  have hfib : 0 < Nat.fib (i+1) := Nat.fib_pos.mpr (by omega)
  let q := d.toNat
  have eq : (d : ℝ) = (q : ℝ) := by exact_mod_cast (show d = (q : ℤ) by omega)
  have hc : (GenContFract.of x).convs i = (p : ℝ) / q := by
    rw [conv_eq_num_div_den,hp,hq,eq]
  have hpos : 0 < q := by omega
  refine ⟨p,q,hpos,by omega,hc,?_⟩
  have he := abs_sub_convergents_le' hi
  rw [hq,eq,hc] at he
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  exact le_of_eq (by field_simp)
