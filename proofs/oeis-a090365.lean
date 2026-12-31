import OMAStatements.S_oeis_a090365

open OMA.S_oeis_a090365 Finset

-- Strip all trailing zero bits.
private lemma strip (r q : ℕ) : A025480 (2^r * (2*q+1)-1) = q := by
  induction r with
  | zero =>
    rw [pow_zero,one_mul,A025480,dif_pos (by omega)]
    omega
  | succ r ih =>
    have : 0 < 2^r * (2*q+1) := by positivity
    rw [pow_succ',mul_assoc,A025480,dif_neg (by omega)]
    rwa [show (2*(2^r*(2*q+1))-1)/2 = 2^r*(2*q+1)-1 by omega]

private lemma valuation (r q : ℕ) : padicValNat 2 (2^r*(2*q+1)) = r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by positivity) (by omega),padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega),add_zero]

private lemma expandB {b : ℕ → ℕ} (hb : IsKurkovB b) (r q : ℕ) :
    b (2^r*(2*q+1)) = b (2^(r+1)*q) + (r+2) * b (2^r*q) +
      ∑ j ∈ range r, b (2^j*q) := by
  have step (i k : ℕ) := hb.2 (2^i*(2*k+1)) (by positivity)
  simp_rw [valuation,strip,show ∀ i k : ℕ, (2^i*(2*k+1)-2^i)/2 = 2^i*k by
    intros; ring_nf; omega] at step
  induction r generalizing q with
  | zero =>
    have e := step 0 q
    simp only [pow_zero,pow_one,one_mul,zero_add,range_zero,sum_empty,add_zero] at e ⊢
    rw [show (2*(2*q+1)-1)/2 = 2*q by omega] at e
    omega
  | succ r ih =>
    have div : (2*(2^(r+1)*(2*q+1))-2^(r+1))/2 = 2^r*(2*(2*q)+1) := by
      rw [pow_succ]; ring_nf; omega
    have e := step (r+1) q
    rw [div,ih (2*q)] at e
    have p (i : ℕ) : 2^i*(2*q) = 2^(i+1)*q := by rw [pow_succ,mul_assoc]
    simp_rw [p] at e
    rw [sum_range_succ',pow_zero,one_mul]
    linarith

private def bin (u : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range (n+1), n.choose j * u j

private lemma pascal (u : ℕ → ℕ) (n : ℕ) :
    bin u (n+1) = bin u n + bin (fun j => u (j+1)) n := by
  have e := sum_range_succ' (fun j => n.choose j * u j) (n+1)
  rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)] at e
  unfold bin
  rw [sum_range_succ' _ (n+1)]
  simp only [Nat.choose_succ_succ, add_mul, sum_add_distrib, Nat.choose_zero_right,
    one_mul,zero_mul,add_zero,Nat.succ_eq_add_one] at e ⊢
  omega

private def U (v : ℕ → ℕ) (r : ℕ) := v (r+1) + (r+3)*v r + ∑ j ∈ range r, v j

private lemma linear (f : ℕ → ℕ → ℕ) (w : ℕ → ℕ) (n r : ℕ) :
    U (fun j => ∑ i ∈ range n, w i * f i j) r = ∑ i ∈ range n, w i * U (f i) r := by
  unfold U
  rw [mul_sum,sum_comm (s := range r),← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]; ring

private def row (b : ℕ → ℕ) (m r : ℕ) := b (2^r*(2^m-1))
private def tr (b : ℕ → ℕ) (m r : ℕ) := bin (fun i => row b i r) m

private lemma grow {b : ℕ → ℕ} (hb : IsKurkovB b) (m r : ℕ) :
    row b (m+1) r = row b m (r+1) + (r+2)*row b m r + ∑ j ∈ range r, row b m j := by
  unfold row
  have h : 1 ≤ 2^m := Nat.one_le_two_pow
  rw [show 2^(m+1)-1 = 2*(2^m-1)+1 by rw [pow_succ]; omega,expandB hb]

private lemma tr_step {b : ℕ → ℕ} (hb : IsKurkovB b) (n r : ℕ) :
    tr b (n+1) r = U (tr b n) r := by
  unfold tr
  rw [pascal]
  unfold bin
  rw [linear (row b) (n.choose),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [grow hb,U]
  ring

-- Shifting the row adds one boundary term to the same linear evolution.
private lemma shift {b : ℕ → ℕ} (hb : IsKurkovB b) (n r : ℕ) :
    row b (n+1) (r+1) = row b n 0 + U (fun j => row b n (j+1)) r := by
  rw [grow hb,U,sum_range_succ']
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a090365.main := by
  intro a b ha hb
  have recA (n) : a (n+1) = ∑ i ∈ range (n+1), bin a i * a (n-i) := ha.2 n
  have p (n : ℕ) : a (n+1) = row b n 0 ∧
      ∀ r, row b n (r+1) = ∑ i ∈ range (n+1), a (n-i) * tr b i r := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => simp [recA 0,bin,tr,row,ha.1,hb.1]
      | succ n =>
        obtain ⟨e,h⟩ := ih n (by omega)
        constructor
        · have eq (i : ℕ) (hi : i ∈ range (n+1)) : bin a (i+1) = bin a i + tr b i 0 := by
            rw [pascal]
            congr 1
            refine sum_congr rfl fun j hj => ?_
            dsimp only
            rw [(ih j (by simp at hi hj; omega)).1]
          rw [recA (n+1),sum_range_succ',grow hb]
          simp only [Nat.add_sub_add_right,Nat.sub_zero,range_zero,sum_empty,zero_add,add_zero]
          have z : bin a 0 = 1 := by simp [bin,ha.1]
          rw [z,one_mul]
          have f := (recA n).symm
          calc
            _ = (∑ i ∈ range (n+1), bin a i * a (n-i)) +
                (∑ i ∈ range (n+1), a (n-i) * tr b i 0) + a (n+1) := by
              rw [← sum_add_distrib]
              congr 1
              refine sum_congr rfl fun i h => ?_
              rw [eq i h]; ring
            _ = _ := by rw [f,← h 0,e]; ring
        · intro r
          rw [shift hb, sum_range_succ']
          simp only [Nat.add_sub_add_right, Nat.sub_zero]
          have t (r) : tr b 0 r = 1 := by simp [tr,bin,row,hb.1]
          simp_rw [t,mul_one,e,h,tr_step hb]
          rw [linear (tr b) (fun i => a (n-i)), add_comm]
  rintro (_|n) hn
  · omega
  · simpa [row] using (p n).1
