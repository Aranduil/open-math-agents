import OMAStatements.S_mo_51132_c2

open OMA.S_mo_51132_c2
open Finset
open scoped BigOperators

private theorem tri (n : ℕ) : 2 * (∑ i ∈ range n, i) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    cases n <;> simp <;> ring

private theorem oddSum (n : ℕ) : (∑ i ∈ range n, (2 * i + 1)) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

private theorem rect (N P Q R : ℕ) (hq : 0 < Q) (hr : R < Q)
    (a b : ℕ → ℕ) :
    let M := (N * P + R) / Q
    (∑ i ∈ range N, a i * (∑ j ∈ range (((i+1)*P+R)/Q), b j)) +
    (∑ j ∈ range M, b j * (∑ i ∈ range ((j*Q+(Q-1-R))/P), a i)) =
    (∑ i ∈ range N, a i) * (∑ j ∈ range M, b j) := by
  dsimp only
  generalize hm : (N * P + R) / Q = M
  have hbound (i) (hi : i ∈ range N) : ((i+1)*P+R)/Q ≤ M := by
    rw [← hm]
    exact Nat.div_le_div_right (by have := mem_range.mp hi; gcongr; omega)
  have hP (j) (hj : j ∈ range M) : 0 < P := by
    by_contra! hn
    have : P = 0 := by omega
    subst P
    simp [Nat.div_eq_of_lt hr] at hm
    simp [← hm] at hj
  have hcut (i j) (hj : j ∈ range M) :
      ¬ j < ((i+1)*P+R)/Q ↔ i < (j*Q+(Q-1-R))/P := by
    have hp := hP j hj
    rw [Nat.lt_div_iff_mul_lt hq]
    rw [show i < (j*Q+(Q-1-R))/P ↔ i+1 ≤ (j*Q+(Q-1-R))/P by omega,
      Nat.le_div_iff_mul_le hp]
    have he : Q - 1 - R + R + 1 = Q := by omega
    
    omega
  have hjbound (j) (hj : j ∈ range M) : (j*Q+(Q-1-R))/P ≤ N := by
    have hj' : j < (N*P+R)/Q := by rw [hm]; exact mem_range.mp hj
    by_contra! hn
    have hc := (hcut (N-1) j hj).mpr (by omega)
    have hN : N ≠ 0 := by
      intro hz
      simp [hz, Nat.div_eq_of_lt hr] at hj'
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at hc
    contradiction
  have extSum (f : ℕ → ℕ) (m n : ℕ) (h : m ≤ n) :
      (∑ i ∈ range m, f i) = ∑ i ∈ range n, if i < m then f i else 0 := by
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [sum_mul]
  simp_rw [mul_sum]
  calc
    _ = (∑ i ∈ range N, ∑ j ∈ range M,
            if j < ((i+1)*P+R)/Q then a i * b j else 0) +
        (∑ j ∈ range M, ∑ i ∈ range N,
            if i < (j*Q+(Q-1-R))/P then b j * a i else 0) := by
      congr 1
      · exact sum_congr rfl fun i hi => extSum _ _ _ (hbound i hi)
      · exact sum_congr rfl fun j hj => extSum _ _ _ (hjbound j hj)
    _ = _ := by
      rw [sum_comm (s := range M), ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      by_cases h : j < ((i+1)*P+R)/Q
      · have hn : ¬ i < (j*Q+(Q-1-R))/P := fun hh => (hcut i j hj).mpr hh h
        simp [h, hn]
      · simp only [h, if_false, (hcut i j hj).mp h, if_true, zero_add]
        exact mul_comm _ _

private theorem rng (M : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range M, f j) = if M = 0 then 0 else ∑ j ∈ range (M-1+1), f j := by
  cases M <;> simp

private theorem classicalSum (P Q : ℕ) (hp : 0 < P) (hq : 0 < Q)
    (hc : Nat.Coprime P Q) :
    2 * ∑ i ∈ range Q, i*P/Q = (P-1)*(Q-1) := by
  have key (i : ℕ) (hi : i < Q-1) :
      ((i+1)*P)/Q + ((Q-1-i)*P)/Q = P-1 := by
    have hn : ¬ Q ∣ (i+1)*P := by
      intro hd
      have hv : Q ∣ i+1 := hc.symm.dvd_of_dvd_mul_right hd
      exact (by omega : ¬ Q ≤ i+1) (Nat.le_of_dvd (by omega) hv)
    have hsum : (i+1)*P + (Q-1-i)*P = Q*P := by
      rw [← Nat.add_mul]; congr 1; omega
    have ha := Nat.mod_add_div ((i+1)*P) Q
    have hb := Nat.mod_add_div ((Q-1-i)*P) Q
    have hra := Nat.mod_lt ((i+1)*P) hq
    have hrb := Nat.mod_lt ((Q-1-i)*P) hq
    have hpos : 0 < ((i+1)*P)%Q := by
      exact Nat.pos_of_ne_zero (fun hh => hn (Nat.dvd_of_mod_eq_zero hh))
    have hmul : Q * (((i+1)*P)/Q + ((Q-1-i)*P)/Q + 1) = Q * P := by
      have hlt : (((i+1)*P)/Q + ((Q-1-i)*P)/Q) < P := by
        by_contra! hh
        have h' := Nat.mul_le_mul_left Q hh
        rw [Nat.mul_add] at h'
        omega
      have hle : P ≤ (((i+1)*P)/Q + ((Q-1-i)*P)/Q + 1) := by
        by_contra! hh
        have h' := Nat.mul_le_mul_left Q (show ((i+1)*P)/Q + ((Q-1-i)*P)/Q + 2 ≤ P by omega)
        simp only [Nat.mul_add, Nat.mul_succ] at h'
        omega
      congr 1
      omega
    have := Nat.eq_of_mul_eq_mul_left hq hmul
    omega
  have hs : (∑ i ∈ range Q, i*P/Q) = ∑ i ∈ range (Q-1), (i+1)*P/Q := by
    have he : Q = Q-1+1 := by omega
    rw [congrArg (fun n => ∑ i ∈ range n, i*P/Q) he]
    rw [sum_range_succ']
    simp
  rw [hs, two_mul]
  conv_lhs => arg 2; rw [← sum_range_reflect]
  rw [← sum_add_distrib]
  calc
    _ = ∑ i ∈ range (Q-1), (P-1) := by
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      have he : Q-1-1-i+1 = Q-1-i := by omega
      rw [he, key i h]
    _ = _ := by simp [mul_comm]

private theorem reduction (N P Q R : ℕ) (hq : 0 < Q) :
    floorSum N P Q R =
      (P / Q) * (N * (N + 1) / 2) + (R / Q) * (N + 1) + floorSum N (P % Q) Q (R % Q) := by
  have h (i : ℕ) : (i*P+R)/Q = (P/Q)*i + R/Q + (i*(P%Q)+R%Q)/Q := by
    have he : i*P+R = (i*(P%Q)+R%Q) + Q*((P/Q)*i + R/Q) := by
      conv_lhs => rw [← Nat.mod_add_div P Q, ← Nat.mod_add_div R Q]
      ring
    rw [he, Nat.add_mul_div_left _ _ hq, add_comm]
  have ht : (∑ i ∈ range (N+1), i) = N * (N+1) / 2 := by
    have hh := tri (N+1)
    simp only [Nat.add_sub_cancel] at hh
    rw [mul_comm N, ← hh]
    omega
  unfold floorSum
  rw [sum_congr rfl (fun i _ => h i)]
  rw [sum_add_distrib, sum_add_distrib,
    show (∑ i ∈ range (N+1), (P/Q)*i) = (P/Q)*(N*(N+1)/2) by rw [← mul_sum, ht]]
  simp [mul_comm]

private theorem recurrence (k l P Q N : ℕ) (hq : 0 < Q) :
    (OMA.S_mo_51132_c2.fwdDiff Q)^[k+l] (OMA.S_mo_51132_c2.fwdDiff 1 (floorSumPow k l P Q)) N =
      ((k+l).factorial : ℤ) * (Q : ℤ)^k * (P : ℤ)^l := by
  have hbase : OMA.S_mo_51132_c2.fwdDiff 1 (floorSumPow k l P Q) =
      fun n => ((n+1 : ℕ) : ℤ)^k * ((((n+1)*P/Q : ℕ) : ℤ))^l := by
    funext n
    simp [OMA.S_mo_51132_c2.fwdDiff, floorSumPow, sum_range_succ]
  rw [hbase]
  let p : Polynomial ℤ :=
    (Polynomial.C (((N+1 : ℕ) : ℤ)) + Polynomial.C (Q : ℤ) * Polynomial.X)^k *
    (Polynomial.C ((((N+1)*P/Q : ℕ) : ℤ)) + Polynomial.C (P : ℤ) * Polynomial.X)^l
  have he (t : ℕ) :
      (((N+t*Q+1 : ℕ) : ℤ)^k * (((((N+t*Q+1)*P/Q : ℕ) : ℤ)))^l) =
      p.eval (t : ℤ) := by
    have hh : (N+t*Q+1)*P/Q = (N+1)*P/Q + t*P := by
      rw [show (N+t*Q+1)*P = (N+1)*P + Q*(t*P) by ring,
        Nat.add_mul_div_left _ _ hq]
    rw [hh]
    simp [p]
    ring
  have transfer (d t : ℕ) :
      (OMA.S_mo_51132_c2.fwdDiff Q)^[d] (fun n => ((n+1 : ℕ) : ℤ)^k * ((((n+1)*P/Q : ℕ) : ℤ))^l) (N+t*Q) =
      (_root_.fwdDiff (1 : ℤ))^[d] p.eval (t : ℤ) := by
    induction d generalizing t with
    | zero => exact he t
    | succ d ih =>
      simp only [Function.iterate_succ_apply', OMA.S_mo_51132_c2.fwdDiff, _root_.fwdDiff]
      rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add]
      rw [show N+t*Q+Q = N+(t+1)*Q by ring, ih, ih, Nat.cast_one]
  have ht := transfer (k+l) 0
  simp only [zero_mul, add_zero] at ht
  rw [ht]
  let A : Polynomial ℤ := Polynomial.C (((N+1 : ℕ) : ℤ)) + Polynomial.C (Q : ℤ) * Polynomial.X
  let B : Polynomial ℤ := Polynomial.C ((((N+1)*P/Q : ℕ) : ℤ)) + Polynomial.C (P : ℤ) * Polynomial.X
  have deg (a b : ℤ) : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp))
  have da : A.natDegree ≤ 1 := deg _ _
  have db : B.natDegree ≤ 1 := deg _ _
  have dp (q : Polynomial ℤ) (d : ℕ) (h : q.natDegree ≤ 1) : (q^d).natDegree ≤ d :=
    (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left d h)
  have hp : p.natDegree ≤ k+l :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add (dp A k da) (dp B l db))
  have hc : p.coeff (k+l) = (Q : ℤ)^k * (P : ℤ)^l := by
    change (A^k * B^l).coeff (k+l) = _
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (dp A k da) (dp B l db)]
    have ha : (A^k).coeff k = A.coeff 1 ^ k := by
      simpa only [Nat.mul_one] using (Polynomial.coeff_pow_of_natDegree_le (m := k) da)
    have hb : (B^l).coeff l = B.coeff 1 ^ l := by
      simpa only [Nat.mul_one] using (Polynomial.coeff_pow_of_natDegree_le (m := l) db)
    rw [ha, hb]
    simp only [A, B, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Nat.one_ne_zero, if_false, if_true, zero_add]
  have hh : (_root_.fwdDiff (1 : ℤ))^[k+l] p.eval 0 =
      ((k+l).factorial : ℤ) * p.coeff (k+l) := by
    rcases lt_or_eq_of_le hp with hlt | heq
    · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hlt,
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp
    · rw [← heq, Polynomial.fwdDiff_iter_degree_eq_factorial, Polynomial.coeff_natDegree]
      simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [Nat.cast_zero, hh, hc]
  ring

private theorem shiftSum (N P Q R : ℕ) (hr : R < Q) (a : ℕ → ℕ) (b : ℕ → ℕ)
    (hb : b 0 = 0) :
    (∑ i ∈ range N, a (i+1) * b (((i+1)*P+R)/Q)) =
      ∑ i ∈ range (N+1), a i * b ((i*P+R)/Q) := by
  rw [sum_range_succ']
  simp [Nat.div_eq_of_lt hr, hb]

theorem OMA.solution : type_of% @OMA.S_mo_51132_c2.main := by
  refine ⟨classicalSum, reduction, ?_, ?_, ?_, recurrence⟩
  · intro N P Q R hq hp hr
    dsimp only
    have h := rect N P Q R hq hr (fun _ => 1) (fun _ => 1)
    dsimp only at h
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at h
    rw [shiftSum N P Q R hr (fun _ => 1) (fun x => x) rfl, rng ((N*P+R)/Q)] at h
    simpa [floorSum, one_mul] using h
  · intro N P Q R hq hp hr
    dsimp only
    have h := rect N P Q R hq hr (fun i => 2*(i+1)) (fun _ => 1)
    dsimp only at h
    have hs (n : ℕ) : (∑ i ∈ range n, 2*(i+1)) = n^2 + n := by
      calc
        _ = ∑ i ∈ range n, ((2*i+1)+1) := by
          apply sum_congr rfl
          intro i hi
          ring
        _ = _ := by rw [sum_add_distrib, oddSum]; simp
    simp only [sum_const, card_range, smul_eq_mul, mul_one, one_mul, hs] at h
    rw [shiftSum N P Q R hr (fun i => 2*i) (fun x => x) rfl, rng ((N*P+R)/Q)] at h
    simp only [sum_add_distrib, mul_assoc, ← mul_sum] at h
    have hh : N^2 + N = N*(N+1) := by ring
    rw [hh] at h
    simpa [floorSum, floorSum1, floorSum2] using h
  · intro N P Q R hq hp hr
    dsimp only
    have h := rect N P Q R hq hr (fun _ => 1) (fun j => 2*j+1)
    dsimp only at h
    simp only [oddSum, sum_const, card_range, smul_eq_mul, mul_one] at h
    rw [shiftSum N P Q R hr (fun _ => 1) (fun x => x^2) (by simp), rng ((N*P+R)/Q)] at h
    simp only [one_mul, Nat.add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at h
    simpa [floorSum, floorSum1, floorSum2] using h
