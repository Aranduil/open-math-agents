import OMAStatements.S_mo_203728_c2

open OMA.S_mo_203728_c2 Finset

private def L {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  ∑ j : Fin n, if i ≤ j.val ∧ ∀ k : Fin n, i ≤ k.val → k < j → ρ j < ρ k then 1 else 0

private def ins {n : ℕ} (q p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' q).trans ((Equiv.optionCongr e).trans (finSuccEquiv' p).symm)

private lemma sum_ins {n : ℕ} (q : Fin (n + 1)) (f : Equiv.Perm (Fin (n + 1)) → ℝ) :
    ∑ ρ, f ρ = ∑ p : Fin (n + 1), ∑ e : Equiv.Perm (Fin n), f (ins q p e) := by
  rw [← Fintype.sum_prod_type']
  refine (Function.Bijective.sum_comp ?_ f).symm
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun ⟨p, e⟩ ⟨p', e'⟩ h => ?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  simp only at h
  have h1 : p = p' := by have := congrArg (· q) h; simpa [ins] using this
  subst h1; congr 1; exact Equiv.ext fun k => by have := congrArg (· (q.succAbove k)) h; simpa [ins] using this

private lemma ins_sa {n : ℕ} (q p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) (k : Fin n) :
    ins q p e (q.succAbove k) = p.succAbove (e k) := by simp [ins]

private lemma L_last {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    L (ins (Fin.last n) p e) 0 = L e 0 + if p = 0 then 1 else 0 := by
  unfold L; rw [Fin.sum_univ_castSucc]
  have h (k : Fin n) : ins (Fin.last n) p e k.castSucc = p.succAbove (e k) := by simpa using ins_sa (Fin.last n) p e k
  have hself : ins (Fin.last n) p e (Fin.last n) = p := by simp [ins]
  have key : (∀ k : Fin n, p < p.succAbove (e k)) ↔ p = 0 :=
    ⟨fun hk => by_contra fun hp => by
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (Ne.symm hp)
      have := hk (e.symm m); rw [Equiv.apply_symm_apply, hm] at this; exact absurd this (Fin.not_lt_zero p),
      by rintro rfl k; simp⟩
  congr 1
  · exact sum_congr rfl fun j _ => by simp [Fin.forall_fin_succ', h, (Fin.castSucc_lt_last _).not_gt]
  · simp [Fin.forall_fin_succ', h, hself, key]

private lemma sum_exp (n i : ℕ) :
    ∑ ρ : Equiv.Perm (Fin n), Real.exp (L ρ i) ≤
      n.factorial * Real.exp ((Real.exp 1 - 1) * (harmonic n : ℝ)) := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  induction n generalizing i with
  | zero => simp [L]
  | succ n ih =>
    have hh : (harmonic (n + 1) : ℝ) = harmonic n + 1 / ((n : ℝ) + 1) := by rw [harmonic_succ]; push_cast; ring
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hh, mul_add, Real.exp_add, Nat.factorial_succ]; push_cast
    cases i with
    | succ i =>
      rw [sum_ins 0]
      have lf : ∀ p e, L (ins 0 p e) (i + 1) = L e i := fun p e => by
        unfold L; rw [Fin.sum_univ_succ]
        have h (k : Fin n) : ins 0 p e k.succ = p.succAbove (e k) := by simpa using ins_sa 0 p e k
        simp [Fin.forall_fin_succ, h]
      simp only [lf, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
      have h1 := Real.one_le_exp (mul_nonneg (sub_nonneg.2 he) (by positivity : 0 ≤ 1 / ((n : ℝ) + 1)))
      calc ((n : ℝ) + 1) * ∑ e : Equiv.Perm (Fin n), Real.exp (L e i)
          ≤ ((n : ℝ) + 1) * (n.factorial * Real.exp ((Real.exp 1 - 1) * (harmonic n : ℝ))) := mul_le_mul_of_nonneg_left (ih i) hn.le
        _ ≤ _ * Real.exp ((Real.exp 1 - 1) * (1 / ((n : ℝ) + 1))) := le_mul_of_one_le_right (by positivity) h1
        _ = _ := by ring
    | zero =>
      rw [sum_ins (Fin.last n)]
      simp only [L_last, Nat.cast_add, Real.exp_add]; simp_rw [← sum_mul]
      rw [← mul_sum, Fin.sum_univ_succ]
      simp only [Fin.succ_ne_zero, if_true, if_false, Nat.cast_one, Nat.cast_zero, Real.exp_zero,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h1 : Real.exp 1 + n ≤ ((n : ℝ) + 1) * Real.exp ((Real.exp 1 - 1) * (1 / ((n : ℝ) + 1))) :=
        (le_of_eq (by field_simp; ring)).trans <| mul_le_mul_of_nonneg_left
          (Real.add_one_le_exp ((Real.exp 1 - 1) * (1 / ((n : ℝ) + 1)))) hn.le
      calc (∑ e : Equiv.Perm (Fin n), Real.exp (L e 0)) * (Real.exp 1 + n)
          ≤ (n.factorial * Real.exp ((Real.exp 1 - 1) * (harmonic n : ℝ))) *
            (((n : ℝ) + 1) * Real.exp ((Real.exp 1 - 1) * (1 / ((n : ℝ) + 1)))) := mul_le_mul (ih 0) h1 (by positivity) (by positivity)
        _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_203728_c2.main := by
  have Leq : ∀ {n} (ρ : Equiv.Perm (Fin n)) (i : Fin n), suffixMinima ρ i = L ρ i.val := fun ρ i => by
    unfold suffixMinima L; rw [card_filter]; rfl
  have sumL : ∀ n, ∑ ρ : Equiv.Perm (Fin n), (L ρ 0 : ℝ) = n.factorial * (harmonic n : ℝ) := fun n => by
    induction n with
    | zero => simp [L]
    | succ n ih =>
      rw [sum_ins (Fin.last n)]; simp only [L_last, Nat.cast_add, sum_add_distrib, ih, harmonic_succ]
      simp [Fintype.card_perm, Nat.factorial_succ]; field_simp
  have lo : ∀ n, 1 ≤ n → (harmonic n : ℝ) ≤ expectedMax n := fun n hn => by
    unfold expectedMax; rw [le_div_iff₀ (by positivity), mul_comm, ← sumL]
    exact sum_le_sum fun ρ _ => by
      have h : suffixMinima ρ ⟨0, hn⟩ ≤ maxSuffixMinima ρ := le_sup (f := suffixMinima ρ) (mem_univ _)
      rw [Leq] at h; exact_mod_cast h
  have up : ∀ n, 1 ≤ n → expectedMax n ≤ Real.exp 1 * (harmonic n : ℝ) := fun n hn => by
    set H : ℝ := (harmonic n : ℝ); set a : ℝ := Real.exp 1 * H with ha
    have hf : (0 : ℝ) < n.factorial := by positivity
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ∑ ρ : Equiv.Perm (Fin n), Real.exp (maxSuffixMinima ρ) ≤
        n * (n.factorial * Real.exp ((Real.exp 1 - 1) * H)) := by
      calc _ ≤ ∑ ρ : Equiv.Perm (Fin n), ∑ i : Fin n, Real.exp (L ρ i.val) := sum_le_sum fun ρ _ => by
            have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
            obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ univ_nonempty (suffixMinima ρ)
            unfold maxSuffixMinima; rw [hi, Leq]
            exact single_le_sum (f := fun i : Fin n => Real.exp (L ρ i.val)) (fun _ _ => (Real.exp_pos _).le) (mem_univ i)
        _ = ∑ i : Fin n, ∑ ρ : Equiv.Perm (Fin n), Real.exp (L ρ i.val) := sum_comm
        _ ≤ ∑ _i : Fin n, (n.factorial * Real.exp ((Real.exp 1 - 1) * H)) := sum_le_sum fun i _ => sum_exp n i.val
        _ = _ := by simp
    have h2 : (n : ℝ) ≤ Real.exp H := by
      calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hnpos).symm
        _ ≤ Real.exp H := Real.exp_le_exp.2 ((Real.log_le_log hnpos (by push_cast; linarith)).trans (log_add_one_le_harmonic n))
    have h4 : ∑ ρ : Equiv.Perm (Fin n), Real.exp (maxSuffixMinima ρ) ≤ n.factorial * Real.exp a := by
      refine h1.trans ?_
      rw [show Real.exp a = Real.exp H * Real.exp ((Real.exp 1 - 1) * H) by rw [← Real.exp_add]; congr 1; rw [ha]; ring]
      exact (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (n.factorial : ℝ) * Real.exp ((Real.exp 1 - 1) * H))).trans (le_of_eq (by ring))
    have h6 : ∑ ρ : Equiv.Perm (Fin n), (((maxSuffixMinima ρ : ℝ) - a + 1) * Real.exp a) ≤ n.factorial * Real.exp a :=
      (sum_le_sum fun ρ _ => by
        have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((maxSuffixMinima ρ : ℝ) - a)) (Real.exp_pos a).le
        rwa [← Real.exp_add, sub_add_cancel] at this).trans h4
    rw [← sum_mul] at h6
    have h7 := le_of_mul_le_mul_right h6 (Real.exp_pos a)
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one] at h7
    unfold expectedMax; rw [div_le_iff₀ hf]; linarith
  refine ⟨Asymptotics.IsBigO.of_bound (Real.exp 1) ?_, fun n hn => ⟨lo n hn, up n hn⟩⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h0 : (0 : ℝ) ≤ (harmonic n : ℝ) :=
    (Real.log_nonneg (show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])).trans (log_add_one_le_harmonic n)
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans (lo n hn))]; exact up n hn
