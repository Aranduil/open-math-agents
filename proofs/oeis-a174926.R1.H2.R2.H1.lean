import OMAReductions.R_oeis_a174926_R1_H2_R2

namespace A174926CongruenceEmbeddings

open OMA.S_oeis_a174926

private def block (T : ℕ) : List ℕ := 1 :: List.replicate (T-1) 0

private def marks (T k : ℕ) : List ℕ :=
  (List.replicate k (block T)).flatten ++ [1]

private theorem marks_succ (T k : ℕ) : marks T (k+1) = block T ++ marks T k := by
  simp [marks, List.replicate_succ, List.append_assoc]

private theorem marks_binary (T k : ℕ) : ∀ a ∈ marks T k, a = 0 ∨ a = 1 := by
  induction k with
  | zero => simp [marks]
  | succ k ih =>
    intro a ha
    rw [marks_succ, List.mem_append] at ha
    rcases ha with h | h
    · rw [block, List.mem_cons] at h
      exact h.elim Or.inr (fun hr => Or.inl (List.eq_of_mem_replicate hr))
    · exact ih a h

private theorem marks_ge (T k : ℕ) : k+1 ≤ Nat.ofDigits 10 (marks T k) := by
  induction k with
  | zero => simp [marks]
  | succ k ih =>
    rw [marks_succ, Nat.ofDigits_append]
    have hv : Nat.ofDigits 10 (block T) = 1 := by simp [block,Nat.ofDigits_cons]
    rw [hv]
    have h := Nat.le_mul_of_pos_left (Nat.ofDigits 10 (marks T k))
      (show 0 < 10^(block T).length by positivity)
    omega

private theorem marks_congr {m T : ℕ} (hT : 0 < T) (hpow : 10^T ≡ 1 [MOD m]) (k : ℕ) :
    Nat.ofDigits 10 (marks T k) ≡ k+1 [MOD m] := by
  induction k with
  | zero =>
    simpa [marks] using (Nat.ModEq.refl (n := m) 1)
  | succ k ih =>
    have hl : (block T).length = T := by simp [block]; omega
    have hv : Nat.ofDigits 10 (block T) = 1 := by simp [block,Nat.ofDigits_cons]
    rw [marks_succ,Nat.ofDigits_append,hl,hv]
    simpa only [one_mul, Nat.add_comm 1 (k+1), Nat.succ_eq_add_one] using
      (Nat.ModEq.refl 1).add (hpow.mul ih)

private theorem append_one (n : ℕ) : hasSquareEmbedding (10*n^2+1) n := by
  have h := Nat.digits_add 10 (by decide) 1 (n^2) (by decide) (by simp)
  refine ⟨[],[1],?_,by simp,by simp [isSquareDigit]⟩
  simp only [decimalDigits, List.nil_append]
  rw [Nat.add_comm (10*n^2), h, List.reverse_cons]

private theorem all_residues (n m r B : ℕ) (hm : 0 < m) (hc : Nat.Coprime 10 m) :
    ∃ x : ℕ, B < x ∧ hasSquareEmbedding x n ∧ x%10=1 ∧ x ≡ r [MOD m] := by
  let T := m.totient
  let ds := Nat.digits 10 (n^2)
  let D := (ds.length+1)*T
  let zeros := List.replicate (D-(ds.length+1)) (0 : ℕ)
  let low := 1 :: (ds ++ zeros)
  let L := Nat.ofDigits 10 low
  let k := m*(B+L+2)+r-(L+1)
  let lead := zeros ++ marks T k
  let raw := low ++ marks T k
  let x := Nat.ofDigits 10 raw
  have hT : 0 < T := Nat.totient_pos.mpr hm
  have hpow : 10^T ≡ 1 [MOD m] := Nat.ModEq.pow_totient hc
  have hD : 10^D ≡ 1 [MOD m] := by
    dsimp [D]
    rw [Nat.mul_comm, pow_mul]
    simpa only [one_pow] using hpow.pow (ds.length+1)
  have hlen : low.length = D := by
    have h : ds.length+1 ≤ D := Nat.le_mul_of_pos_right (ds.length+1) hT
    simp [low,zeros]
    omega
  have hsize := Nat.le_mul_of_pos_left (B+L+2) hm
  have hk : B < k+1 := by dsimp [k]; omega
  have hkval : L+(k+1) = m*(B+L+2)+r := by dsimp [k]; omega
  have hxval : x = L+10^D*Nat.ofDigits 10 (marks T k) := by
    change Nat.ofDigits 10 (low ++ marks T k) = _
    rw [Nat.ofDigits_append,hlen]
  have hge : k+1 ≤ x := by
    rw [hxval]
    exact (marks_ge T k).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left _ _))
  have hcong : x ≡ r [MOD m] := by
    rw [hxval]
    have h : L+10^D*Nat.ofDigits 10 (marks T k) ≡ L+(k+1) [MOD m] := by
      simpa only [one_mul] using (Nat.ModEq.refl L).add (hD.mul (marks_congr hT hpow k))
    refine h.trans ?_
    rw [hkval]
    change (m*(B+L+2)+r)%m = r%m
    simp
  have hlead (a : ℕ) (ha : a ∈ lead) : a = 0 ∨ a = 1 := by
    change a ∈ zeros ++ marks T k at ha
    rcases List.mem_append.mp ha with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · exact marks_binary T k a h
  have hraw : raw = 1 :: (ds ++ lead) := by simp [raw,low,lead,List.append_assoc]
  have hlast : raw = (low ++ (List.replicate k (block T)).flatten) ++ [1] := by
    simp [raw,marks,List.append_assoc]
  have hdigits : Nat.digits 10 x = raw := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro a ha
      rw [hraw,List.mem_cons,List.mem_append] at ha
      rcases ha with rfl | ha | ha
      · decide
      · exact Nat.digits_lt_base (by decide) ha
      · rcases hlead a ha with rfl | rfl <;> decide
    · rw [hlast]
      intro h
      simp
  refine ⟨x,lt_of_lt_of_le hk hge,?_,?_,hcong⟩
  · refine ⟨lead.reverse,[1],?_,?_,by simp [isSquareDigit]⟩
    · simp [decimalDigits,hdigits,hraw,ds,List.reverse_cons,List.reverse_append,List.append_assoc]
    · intro a ha
      rcases hlead a (List.mem_reverse.mp ha) with rfl | rfl <;> simp [isSquareDigit]
  · change Nat.ofDigits 10 raw % 10 = 1
    rw [Nat.ofDigits_mod_eq_head!,hraw]
    rfl

theorem solution : OMA.R_oeis_a174926_R1_H2_R2.H1 := ⟨append_one,all_residues⟩

end A174926CongruenceEmbeddings

theorem OMA.solution : OMA.R_oeis_a174926_R1_H2_R2.H1 :=
  A174926CongruenceEmbeddings.solution
