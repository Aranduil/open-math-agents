import OMAStatements.S_oeis_a398793

open OMA.S_oeis_a398793

private lemma trace_translate (c : ℤ) (n : ℕ) (x m : ℤ) :
    trace c n (x + 2 ^ n * m) = ((trace c n x).1 + 3 ^ (trace c n x).2 * m, (trace c n x).2) := by
  induction n generalizing x m with
  | zero => simp [trace]
  | succ n ih =>
    have hp : (x + (2 : ℤ) ^ (n + 1) * m) % 2 = x % 2 := by rw [pow_succ, mul_right_comm]; omega
    change ((trace c n (step c (x + 2 ^ (n + 1) * m))).1, (trace c n (step c (x + 2 ^ (n + 1) * m))).2 + odd (x + 2 ^ (n + 1) * m)) = _
    rw [show odd (x + 2 ^ (n + 1) * m) = odd x by simp [odd, hp]]
    by_cases hx : x % 2 = 0
    · have hs : step c (x + 2 ^ (n + 1) * m) = step c x + 2 ^ n * m := by
        simp only [step, hp, hx, if_true]; rw [pow_succ, mul_right_comm]; omega
      simp [hs, ih, trace, odd, hx]
    · have hs : step c (x + 2 ^ (n + 1) * m) = step c x + 2 ^ n * (3 * m) := by
        simp only [step, hp, hx, if_false]; rw [pow_succ]
        rw [show (3 : ℤ) * (x + 2 ^ n * 2 * m) + c = 3 * x + c + 2 * (2 ^ n * (3 * m)) by ring]; omega
      simp only [hs, ih, trace, odd, hx, if_false, Prod.mk.injEq, and_true]; rw [pow_succ]; ring

private lemma merged_translate (c : ℤ) (n : ℕ) (x m : ℤ) : merged c n (x + 2 ^ n * m) ↔ merged c n x := by
  unfold merged; rw [show x + 2 ^ n * m + 1 = x + 1 + 2 ^ n * m by ring, trace_translate, trace_translate]
  simp only [Prod.mk.injEq]
  exact ⟨fun ⟨h, h'⟩ => Prod.ext (add_right_cancel (h' ▸ h)) h', fun h => h ▸ ⟨rfl, rfl⟩⟩

private lemma mirror (n : ℕ) (r t : ℤ) : merged (-1) n r ↔ merged 1 n (2 ^ n * t - 1 - r) := by
  have tneg : ∀ k x, trace (-1) k (-x) = (-(trace 1 k x).1, (trace 1 k x).2) := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro x
      have ho : odd (-x) = odd x := by unfold odd; by_cases h : x % 2 = 0 <;> simp [h, show (-x) % 2 = 0 ↔ x % 2 = 0 by omega]
      have hs : step (-1) (-x) = -step 1 x := by
        unfold step; by_cases h : x % 2 = 0
        · simp only [h, show (-x) % 2 = 0 by omega, if_true]; omega
        · simp only [h, show (-x) % 2 ≠ 0 by omega, if_false]; omega
      simp [trace, ho, hs, ih]
  have hn (x : ℤ) : trace (-1) n x = (-(trace 1 n (-x)).1, (trace 1 n (-x)).2) := by simpa using tneg n (-x)
  have ht := merged_translate 1 n (-1 - r) t
  rw [show -1 - r + 2 ^ n * t = 2 ^ n * t - 1 - r by ring] at ht; rw [ht]
  simp only [merged, hn, Prod.mk.injEq, neg_inj, show -(r + 1) = -1 - r by ring, show -1 - r + 1 = -r by ring]
  exact ⟨fun h => Prod.ext h.1.symm h.2.symm, fun h => ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a398793.main := fun n _ => by
  classical
  have red (c : ℤ) (k r : ℕ) : merged c k ((r % 2 ^ k : ℕ) : ℤ) ↔ merged c k (r : ℤ) := by
    have h := merged_translate c k ((r % 2 ^ k : ℕ) : ℤ) (r / 2 ^ k : ℕ)
    have he : ((r % 2 ^ k : ℕ) : ℤ) + 2 ^ k * (r / 2 ^ k : ℕ) = r := by exact_mod_cast Nat.mod_add_div r (2 ^ k)
    exact (he ▸ h).symm
  have revv (r : Fin (2 ^ (n + 1))) : (r.rev.1 : ℤ) = 2 ^ (n + 1) - 1 - r.1 := by
    rw [Fin.val_rev, Int.ofNat_sub (Nat.succ_le_of_lt r.2)]; push_cast; ring
  unfold newClasses; symm
  refine Finset.card_bij' (fun r _ => r.rev) (fun r _ => r.rev) ?_ ?_ (fun r _ => Fin.rev_rev r) (fun r _ => Fin.rev_rev r)
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, red, revv] at hr ⊢
    exact ⟨by simpa using (mirror (n + 1) r.1 1).1 hr.1, fun h => hr.2 ((mirror n r.1 2).2 (by simpa [pow_succ] using h))⟩
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and, red] at hb ⊢
    have hv := revv b.rev; rw [Fin.rev_rev] at hv; rw [hv] at hb
    exact ⟨(mirror (n + 1) b.rev.1 1).2 (by simpa using hb.1), fun h => hb.2 (by simpa [pow_succ] using (mirror n b.rev.1 2).1 h)⟩
