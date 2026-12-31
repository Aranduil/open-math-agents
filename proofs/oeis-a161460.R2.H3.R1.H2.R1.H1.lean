import OMAReductions.R_oeis_a161460_R2_H3_R1_H2_R1

-- Credit: @vavo

private def tau (n : ℕ) := ((List.range (n+1)).filter (fun d => d ∣ n)).length

private theorem count_eq (n : ℕ) (hn : 0 < n) : tau n = n.divisors.card := by
  have h : ((List.range (n+1)).filter (fun d => d ∣ n)).Perm n.divisors.toList := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) n.divisors.nodup_toList]
    intro d
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_toList,
      Nat.mem_divisors]
    exact ⟨fun ⟨_, hd⟩ => ⟨hd, hn.ne'⟩, fun ⟨hd, _⟩ => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd), hd⟩⟩
  simpa only [tau, Finset.length_toList] using h.length_eq

private def witness (k : ℕ) : ℕ :=
  match tau k with
  | 10 => 112
  | 12 => 60
  | 14 => 192
  | 16 => 210
  | 18 => 180
  | 20 => 240
  | _ => if k = 420 then 540 else 420

private def valid (k : ℕ) : Prop :=
  (k+1).Prime → 8 < tau k → k ≠ k.sqrt * k.sqrt →
    0 < witness k ∧ witness k ≠ k ∧ (witness k + 1).Prime ∧ tau (witness k) = tau k

set_option maxRecDepth 8192 in
private theorem cert : ∀ i : Fin 300, valid (301+i.val) := by
  unfold valid
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a161460_R2_H3_R1_H2_R1.H1 := by
  intro k lo hi ns hp many
  let i : Fin 300 := ⟨k - 301, by omega⟩
  have eq : 301 + i.val = k := by dsimp [i]; omega
  have h := cert i
  rw [eq] at h
  rw [← count_eq k (by omega)] at many ⊢
  obtain ⟨pos, ne, prime, same⟩ := h hp many (fun he => ns ⟨k.sqrt, he⟩)
  exact ⟨_, pos, ne, prime, (count_eq _ pos).symm.trans same⟩
