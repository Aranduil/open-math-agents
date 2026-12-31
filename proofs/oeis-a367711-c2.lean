import OMAStatements.S_oeis_a367711_c2

open OMA.S_oeis_a367711_c2

namespace OMA.P_oeis_a367711_c2

noncomputable def b (n : ℕ) := (terms n).headD 0

theorem b_succ (n : ℕ) : b (n+1) = next (terms n) := rfl

theorem sop_pos {x : ℕ} (hx : 2 ≤ x) : 2 ≤ sopfr x := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
  exact hp.two_le.trans (List.le_sum_of_mem ((Nat.mem_primeFactorsList (by omega)).2 ⟨hp, hd⟩))

theorem gcd_big {d x y : ℕ} (hx0 : 0 < x) (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y) :
    1 < x.gcd y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx0) (Nat.dvd_gcd hx hy))

theorem candidate (n : ℕ) (h : 2 ≤ b n) :
    0 < b (n+1) ∧ b (n+1) ∉ terms n ∧ 1 < (b (n+1)).gcd (sopfr (b n)) := by
  change sInf {m : ℕ | 0 < m ∧ m ∉ terms n ∧ 1 < m.gcd (sopfr (b n))} ∈
    {m : ℕ | 0 < m ∧ m ∉ terms n ∧ 1 < m.gcd (sopfr (b n))}
  apply csInf_mem
  let d := sopfr (b n)
  have hp : 2 ≤ d := sop_pos h
  let x := d * ((terms n).sum + 1)
  have hx : (terms n).sum < x := by
    have hh := Nat.mul_le_mul_right ((terms n).sum + 1) (show 1 ≤ d by omega)
    simp only [one_mul] at hh
    exact lt_of_lt_of_le (by omega) hh
  refine ⟨x, by omega, fun hm => ?_, ?_⟩
  · exact (not_le_of_gt hx) (List.le_sum_of_mem hm)
  · exact gcd_big (by omega : 0 < x) (by omega : 1 < d) (dvd_mul_right _ _) dvd_rfl

theorem b_ge (n : ℕ) : 2 ≤ b n := by
  induction n with
  | zero => change 2 ≤ 2; omega
  | succ n ih =>
    obtain ⟨hp, _, hg⟩ := candidate n ih
    have := Nat.le_of_dvd hp (Nat.gcd_dvd_left (b (n+1)) (sopfr (b n)))
    omega

theorem greedy {n x d : ℕ} (hx : 0 < x) (hm : x ∉ terms n)
    (hd : 1 < d) (hxd : d ∣ x) (hh : d ∣ sopfr (b n)) : b (n+1) ≤ x := by
  rw [b_succ]
  exact csInf_le' (show x ∈ {m : ℕ | 0 < m ∧ m ∉ terms n ∧
      1 < m.gcd (sopfr (b n))} from ⟨hx, hm, gcd_big hx hd hxd hh⟩)

theorem mem_terms (n x : ℕ) : x ∈ terms n ↔ ∃ i ≤ n, b i = x := by
  induction n with
  | zero => simp [terms, b, eq_comm]
  | succ n ih =>
    rw [terms, List.mem_cons, ih, ← b_succ]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n+1, le_rfl, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases he : i = n+1
      · exact Or.inl (by rw [he])
      · exact Or.inr ⟨i, by omega, rfl⟩

theorem b_inj : Function.Injective b := by
  apply Function.Injective.of_lt_imp_ne
  intro i j hij he
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  exact (candidate n (b_ge n)).2.1 ((mem_terms n _).2 ⟨i, by omega, he⟩)

theorem missing {x : ℕ} (h : x ∉ Set.range b) (n : ℕ) : x ∉ terms n :=
  fun hx => let ⟨i, _, hi⟩ := (mem_terms n x).1 hx; h ⟨i, hi⟩

theorem finiteHits {m d : ℕ} (hm : m ∉ Set.range b) (hd : 1 < d) (hdm : d ∣ m)
    (hm0 : 0 < m) : {i | d ∣ sopfr (b i)}.Finite := by
  refine ((Set.finite_le_nat m).preimage
    (f := fun i => b (i+1)) (fun i _ j _ h => by simpa using b_inj h)).subset ?_
  exact fun i hi => greedy hm0 (missing hm i) hd hdm hi

theorem sop_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    sopfr (x*y) = sopfr x + sopfr y := by
  simpa [sopfr, List.sum_append] using (Nat.perm_primeFactorsList_mul hx hy).sum_eq

theorem sop_two_pow (k : ℕ) : sopfr (2^k) = k*2 := by
  simp [sopfr, Nat.prime_two.primeFactorsList_pow]

theorem gap {c p : ℕ} (hc : 0 < c) (hp : p.Prime) (h : p ≤ 30*c+5) :
    p ≤ 30*c+1 := by
  by_contra! hn
  have bad (d : ℕ) (hd : 1 < d) (hlt : d < p) (hdv : d ∣ p) : False := by
    rcases hp.eq_one_or_self_of_dvd d hdv with he | he <;> omega
  have he : p = 30*c+2 ∨ p = 30*c+3 ∨ p = 30*c+4 ∨ p = 30*c+5 := by omega
  rcases he with he | he | he | he
  · exact bad 2 (by omega) (by omega) (by omega)
  · exact bad 3 (by omega) (by omega) (by omega)
  · exact bad 2 (by omega) (by omega) (by omega)
  · exact bad 5 (by omega) (by omega) (by omega)

theorem sum_le_product (l : List ℕ) (h : ∀ q ∈ l, 2 ≤ q) : l.sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p (by simp)
    cases l with
    | nil => simp
    | cons q l =>
      have hq := h q (by simp)
      have hl := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      have hprod : 1 ≤ l.prod := List.one_le_prod_of_one_le
        (fun r hr => (show 1 ≤ 2 by decide).trans (h r (by simp [hr])))
      have ht : 2 ≤ (q :: l).prod := by simp only [List.prod_cons]; nlinarith
      simp only [List.sum_cons, List.prod_cons] at *
      nlinarith

theorem sop_le {x : ℕ} (hx : x ≠ 0) : sopfr x ≤ x := by
  exact (sum_le_product _ (fun q hq => (Nat.prime_of_mem_primeFactorsList hq).two_le)).trans_eq (Nat.prod_primeFactorsList hx)

theorem small {j p : ℕ} (hj : 0 < j) (hj6 : j ≤ 6) (hp : ¬ 2 ∣ p)
    (hh : ¬ 2 ∣ p + sopfr j) : sopfr j ≤ 4 := by
  interval_cases j
  all_goals first | decide_cbv | (simp only [show sopfr 3 = 3 by decide_cbv,
    show sopfr 5 = 5 by decide_cbv, show sopfr 6 = 5 by decide_cbv] at hh; omega)

set_option maxHeartbeats 1000000 in
theorem complete (m : ℕ) (hm : 2 ≤ m) : m ∈ Set.range b := by
  by_contra hmiss
  obtain ⟨A, hA⟩ := ((finiteHits hmiss (by omega : 1 < m) dvd_rfl (by omega)).image b).bddAbove
  let k := m*(A+1)
  have hk : A < 2^k := (show A ≤ k by dsimp [k]; nlinarith).trans_lt (Nat.lt_pow_self (by decide))
  have he : 2^k ∉ Set.range b := by
    rintro ⟨i, hi⟩
    refine (not_le_of_gt hk) (hA ⟨i, ?_, hi⟩)
    change m ∣ sopfr (b i)
    rw [hi, sop_two_pow]
    exact ⟨(A+1)*2, by simp [k, Nat.mul_assoc]⟩
  have h2 : 2 ∣ 2^k := dvd_pow_self _ (by dsimp [k]; positivity)
  have hf := finiteHits he (by decide : 1 < 2) h2 (by positivity)
  obtain ⟨N, hN⟩ := hf.bddAbove
  obtain ⟨B, hB⟩ := (hf.image b).bddAbove
  have absent {x : ℕ} (hx : B < x) (hs : 2 ∣ sopfr x) : x ∉ Set.range b := by
    rintro ⟨i, rfl⟩
    exact (not_le_of_gt hx) (hB ⟨i, hs, rfl⟩)
  let C := 2*(B*(B+1)*(B*(B+1))) + sopfr (b (N+1)) + 1
  let P := 30*C+1
  have hC : 0 < C := by dsimp [C]; omega
  have step (n : ℕ) (hn : N < n) (hs : sopfr (b n) ≤ P+4) :
      b (n+1) ≤ 6*P ∧ sopfr (b (n+1)) ≤ P+4 := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (candidate n (b_ge n)).2.2)
    have hpb := hd.trans (Nat.gcd_dvd_left (b (n+1)) (sopfr (b n)))
    have hps := hd.trans (Nat.gcd_dvd_right (b (n+1)) (sopfr (b n)))
    have hpP : p ≤ P := gap hC hp ((Nat.le_of_dvd (by have := sop_pos (b_ge n); omega) hps).trans
      (by simpa [P, Nat.add_assoc] using hs))
    by_cases hpB : p ≤ B
    · let t := p*(B+1)
      have ht : 0 < t := mul_pos hp.pos (by omega)
      have htB : B < t := by dsimp [t]; have := hp.two_le; nlinarith
      have ha : 2*(t*t) ∉ Set.range b := absent (by nlinarith)
        (by rw [sop_mul (by decide) (by positivity), sop_mul ht.ne' ht.ne', show sopfr 2 = 2 by decide_cbv]; omega)
      have hl := greedy (by positivity : 0 < 2*(t*t)) (missing ha n) hp.one_lt
        (show p ∣ 2*(t*t) from dvd_mul_of_dvd_right (dvd_mul_right p (B+1) |>.mul_right t) 2) hps
      have hbound : 2*(t*t) ≤ C := by
        dsimp [C, t]
        calc
          2 * (p * (B+1) * (p * (B+1))) ≤ 2 * (B * (B+1) * (B * (B+1))) := by gcongr
          _ ≤ _ := by omega
      have hsum := sop_le (x := b (n+1)) (by have := b_ge (n+1); omega)
      dsimp [P]
      omega
    · have hod : ¬ 2 ∣ p := fun hh => by
        rcases hp.eq_one_or_self_of_dvd 2 hh with he | he
        · omega
        · exact (not_le_of_gt hn) (hN (show 2 ∣ sopfr (b n) from he ▸ hps))
      have ha : 6*p ∉ Set.range b := absent (by omega) (by
        rw [sop_mul (by decide) hp.ne_zero, show sopfr 6 = 5 by decide_cbv]
        simp only [sopfr, Nat.primeFactorsList_prime hp, List.sum_cons, List.sum_nil, add_zero]
        omega)
      have hl := greedy (by omega : 0 < 6*p) (missing ha n) hp.one_lt
        (dvd_mul_left p 6) hps
      obtain ⟨j, hj⟩ := hpb
      have hj0 : 0 < j := by have := b_ge (n+1); by_contra! h; simp [Nat.eq_zero_of_le_zero h, hj] at this
      have hj6 : j ≤ 6 := by rw [hj, Nat.mul_comm 6 p] at hl; exact Nat.le_of_mul_le_mul_left hl hp.pos
      have hs' : sopfr (b (n+1)) = p + sopfr j := by
        rw [hj, sop_mul hp.ne_zero hj0.ne']; simp [sopfr, Nat.primeFactorsList_prime hp]
      have hodd : ¬ 2 ∣ sopfr (b (n+1)) := fun hh => (not_le_of_gt (by omega : N < n+1)) (hN hh)
      exact ⟨hl.trans (by omega), hs'.trans_le (Nat.add_le_add hpP
        (small hj0 hj6 hod (hs' ▸ hodd)))⟩
  have hall (i : ℕ) : sopfr (b (N+1+i)) ≤ P+4 := by
    induction i with
    | zero => dsimp [P, C]; omega
    | succ i => exact (step (N+1+i) (by omega) ‹_›).2
  exact Set.infinite_univ (((Set.finite_le_nat (6*P)).preimage
    (f := fun i => b (N+1+i+1)) (fun i _ j _ h => by have := b_inj h; omega)).subset
    (fun i _ => (step (N+1+i) (by omega) (hall i)).1))

theorem terms_len (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

theorem a_succ (n : ℕ) : a (n+1) = b n := by
  simp only [a, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  rw [List.getD_reverse _ (by rw [terms_len]; omega), terms_len]
  rw [show n+1+1-1-n = 1 by omega]
  exact List.headD_eq_getD.symm

end OMA.P_oeis_a367711_c2

open OMA.P_oeis_a367711_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a367711_c2.main := by
  have he (n : ℕ) (hn : 1 ≤ n) : a n = b (n-1) := by
    have h := a_succ (n-1)
    rwa [Nat.sub_add_cancel hn] at h
  refine ⟨fun n hn => ?_, fun i hi j hj hij => ?_, fun m hm => ?_⟩
  · exact (he n hn).symm ▸ b_ge (n-1)
  · have h := b_inj ((he i hi).symm.trans (hij.trans (he j hj)))
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    omega
  · obtain ⟨i, hi⟩ := complete m hm
    exact ⟨i+1, by change 1 ≤ i+1; omega, (a_succ i).trans hi⟩
