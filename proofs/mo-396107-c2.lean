import OMAStatements.S_mo_396107_c2

-- Problem: A Gaussian coefficient identity from Delsarte's work on t-designs
-- Upstream: open-math-agents statements/mo-396107-c2.lean
-- Source: https://mathoverflow.net/questions/396107
-- Scope: as in the statement, r + m <= v; the source also allows r + m > v, not covered here.
-- Idea: the left side is the r-th q-difference D r of j ↦ π(j,r,s). With G(i) = [v-r-s+i, v-m]
-- the q-Pascal rule gives π_{m+1,s+1,G}(j+1) = π_{m,s,G(·+1)}(j) + q^(s+1) π_{m,s+1,G}(j), hence by
-- induction D r π = [m-r, s-r] · D r G, and D r G = q^(r(m-s)) [v-s-r, v-m-r].

open Finset OMA.S_mo_396107_c2

namespace OMA

variable (q : ℕ)

/-- The Gaussian coefficient as an integer. -/
def B (n k : ℕ) : ℤ := (qbN q n k : ℤ)

lemma B_zero (n : ℕ) : B q n 0 = 1 := by cases n <;> simp [B, qbN]

lemma B_succ (n k : ℕ) : B q (n + 1) (k + 1) = B q n k + (q : ℤ) ^ (k + 1) * B q n (k + 1) := by
  simp [B, qbN]

lemma B_gt (n : ℕ) : ∀ k, n < k → B q n k = 0 := by
  induction n with
  | zero => intro k hk; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; simp [B, qbN]
  | succ n ih =>
    intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.succ_eq_add_one, B_succ, ih k (by omega), ih (k + 1) (by omega)]; ring

lemma absorb (n : ℕ) : ∀ a b, a + b = n →
    ((q : ℤ) ^ (a + 1) - 1) * B q n (a + 1) = ((q : ℤ) ^ b - 1) * B q n a := by
  induction n with
  | zero =>
    intro a b h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rw [B_gt q 0 _ (by omega)]; simp
  | succ n ih =>
    intro a b h
    have h1 : ((q : ℤ) ^ (a + 1) - 1) * B q n (a + 1) * (q : ℤ) ^ (a + 1) =
        ((q : ℤ) ^ (n + 1) - (q : ℤ) ^ (a + 1)) * B q n a := by
      rcases b with _ | b
      · obtain rfl : a = n + 1 := by omega
        rw [B_gt q n _ (by omega), B_gt q n _ (by omega)]; ring
      · rw [ih a b (by omega), show n + 1 = a + 1 + b by omega, pow_add _ (a + 1) b]; ring
    rw [B_succ]
    rcases a with _ | a
    · rw [B_zero, B_zero] at *
      obtain rfl : b = n + 1 := by omega
      linear_combination h1
    · have h2 := ih a b (by omega)
      rw [B_succ q n a]
      have h3 : (q : ℤ) ^ (n + 1) = (q : ℤ) ^ b * (q : ℤ) ^ (a + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [h3] at h1
      linear_combination h1 + h2

lemma B_succ' (a b : ℕ) :
    B q (a + b + 1) (a + 1) = (q : ℤ) ^ b * B q (a + b) a + B q (a + b) (a + 1) := by
  rw [B_succ]; linear_combination absorb q (a + b) a b rfl

lemma B_symm (n : ℕ) : ∀ a b, a + b = n → B q n a = B q n b := by
  induction n with
  | zero => intro a b h; obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
            rfl
  | succ n ih =>
    intro a b h
    rcases a with _ | a
    · obtain rfl : b = n + 1 := by omega
      have : ∀ n, B q n n = 1 := by
        intro n
        induction n with
        | zero => exact B_zero q 0
        | succ n ih => rw [B_succ, ih, B_gt q n _ (by omega)]; ring
      rw [B_zero, this]
    rcases b with _ | b
    · obtain rfl : a = n := by omega
      have : ∀ n, B q n n = 1 := by
        intro n
        induction n with
        | zero => exact B_zero q 0
        | succ n ih => rw [B_succ, ih, B_gt q n _ (by omega)]; ring
      rw [B_zero, this]
    · have h1 := B_succ' q b (a + 1)
      obtain rfl : n = b + (a + 1) := by omega
      rw [h1, B_succ, ih a (b + 1) (by omega), ih (a + 1) b (by omega)]; ring

/-- The iterated `q`-difference at `0`. -/
def D : ℕ → (ℕ → ℤ) → ℤ
  | 0, F => F 0
  | r + 1, F => D r (fun j => F (j + 1)) - (q : ℤ) ^ r * D r F

lemma D_add (r : ℕ) : ∀ F G : ℕ → ℤ, D q r (fun j => F j + G j) = D q r F + D q r G := by
  induction r with
  | zero => intro F G; rfl
  | succ r ih => intro F G; simp only [D]; rw [ih, ih]; ring

lemma D_mul (r : ℕ) (c : ℤ) : ∀ F : ℕ → ℤ, D q r (fun j => c * F j) = c * D q r F := by
  induction r with
  | zero => intro F; rfl
  | succ r ih => intro F; simp only [D]; rw [ih, ih]; ring

lemma Mob_succ (r j : ℕ) : Mob q (r + 1) (j + 1) = Mob q r j := by
  simp [Mob]

lemma Mob_succ' (r j : ℕ) (h : j ≤ r) :
    (q : ℤ) ^ j * Mob q (r + 1) j = -((q : ℤ) ^ r * Mob q r j) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold Mob
  rw [show j + t + 1 - j = t + 1 by omega, show j + t - j = t by omega, Nat.add_sub_cancel]
  have : (t + 1) * t / 2 = t + t * (t - 1) / 2 := by
    rw [← Nat.choose_two_right]
    have := Nat.choose_two_right (t + 1)
    rw [Nat.add_sub_cancel] at this
    rw [← this, Nat.choose_succ_succ]; simp
  rw [this]; ring

lemma D_sum (r : ℕ) : ∀ F : ℕ → ℤ,
    ∑ j ∈ range (r + 1), B q r j * Mob q r j * F j = D q r F := by
  induction r with
  | zero => intro F; simp [B, qbN, Mob, D]
  | succ r ih =>
    intro F
    rw [D, ← ih, ← ih, sum_range_succ']
    have e : ∀ j ∈ range (r + 1), B q (r + 1) (j + 1) * Mob q (r + 1) (j + 1) * F (j + 1) =
        B q r j * Mob q r j * F (j + 1) +
          (q : ℤ) ^ (j + 1) * B q r (j + 1) * Mob q (r + 1) (j + 1) * F (j + 1) := by
      intro j _; rw [B_succ]
      linear_combination (B q r j * F (j + 1)) * Mob_succ q r j
    rw [sum_congr rfl e, sum_add_distrib, add_assoc]
    have e2 := sum_range_succ' (fun j => (q : ℤ) ^ j * B q r j * Mob q (r + 1) j * F j) (r + 1)
    have e3 := sum_range_succ (fun j => (q : ℤ) ^ j * B q r j * Mob q (r + 1) j * F j) (r + 1)
    rw [e3, B_gt q r (r + 1) (by omega)] at e2
    have e4 : ∑ j ∈ range (r + 1), (q : ℤ) ^ j * B q r j * Mob q (r + 1) j * F j =
        -((q : ℤ) ^ r * ∑ j ∈ range (r + 1), B q r j * Mob q r j * F j) := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      have := Mob_succ' q r j (by have := mem_range.1 hj; omega)
      linear_combination (B q r j * F j) * this
    simp only [B_zero, pow_zero, one_mul] at e2 ⊢
    linear_combination e4 - e2

/-- `[N, s - i]`, zero for `i > s`. -/
def c (N s i : ℕ) : ℤ := if i ≤ s then B q N (s - i) else 0

/-- `π(j,r,s)` for a general last factor `G`. -/
def P (m s : ℕ) (G : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range (j + 1), B q j i * c q (m - j) s i * (q : ℤ) ^ ((j - i) * (s - i)) * G i

lemma P_top (m s : ℕ) (G : ℕ → ℤ) (j : ℕ) : P q (m + 1) s G (j + 1) =
    (∑ i ∈ range (j + 1), B q j i * c q (m - j) s (i + 1) *
      (q : ℤ) ^ ((j - i) * (s - (i + 1))) * G (i + 1)) + (q : ℤ) ^ s * P q m s G j := by
  unfold P
  rw [sum_range_succ', Nat.succ_sub_succ]
  have e : ∀ i ∈ range (j + 1), B q (j + 1) (i + 1) * c q (m - j) s (i + 1) *
      (q : ℤ) ^ ((j + 1 - (i + 1)) * (s - (i + 1))) * G (i + 1) =
      B q j i * c q (m - j) s (i + 1) * (q : ℤ) ^ ((j - i) * (s - (i + 1))) * G (i + 1) +
      (q : ℤ) ^ (i + 1) * B q j (i + 1) * c q (m - j) s (i + 1) *
        (q : ℤ) ^ ((j + 1 - (i + 1)) * (s - (i + 1))) * G (i + 1) := by
    intro i _; rw [B_succ, Nat.succ_sub_succ]; ring
  rw [sum_congr rfl e, sum_add_distrib, add_assoc]
  congr 1
  have e2 := sum_range_succ' (fun i => (q : ℤ) ^ i * B q j i * c q (m - j) s i *
    (q : ℤ) ^ ((j + 1 - i) * (s - i)) * G i) (j + 1)
  have e3 := sum_range_succ (fun i => (q : ℤ) ^ i * B q j i * c q (m - j) s i *
    (q : ℤ) ^ ((j + 1 - i) * (s - i)) * G i) (j + 1)
  rw [e3, B_gt q j (j + 1) (by omega)] at e2
  have e4 : ∑ i ∈ range (j + 1), (q : ℤ) ^ i * B q j i * c q (m - j) s i *
      (q : ℤ) ^ ((j + 1 - i) * (s - i)) * G i = (q : ℤ) ^ s *
      ∑ i ∈ range (j + 1), B q j i * c q (m - j) s i * (q : ℤ) ^ ((j - i) * (s - i)) * G i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    by_cases his : i ≤ s
    · have : (q : ℤ) ^ s * (q : ℤ) ^ ((j - i) * (s - i)) =
          (q : ℤ) ^ i * (q : ℤ) ^ ((j + 1 - i) * (s - i)) := by
        rw [← pow_add, ← pow_add]; congr 1
        rw [show j + 1 - i = (j - i) + 1 by have := mem_range.1 hi; omega, add_mul]; omega
      linear_combination -(B q j i * c q (m - j) s i * G i) * this
    · simp [c, his]
  rw [← e4]
  simp only [B_zero, pow_zero, one_mul] at e2 ⊢
  linear_combination -e2

lemma D_P (r : ℕ) : ∀ (m s : ℕ) (G : ℕ → ℤ), r ≤ m →
    D q r (P q m s G) = c q (m - r) s r * D q r G := by
  induction r with
  | zero => intro m s G _; simp [D, P, B_zero, c]
  | succ r ih =>
    intro m s G hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hm : r ≤ m := by omega
    rw [D, funext (P_top q m s G), D_add, D_mul, ih m s G hm, ih (m + 1) s G (by omega), D,
      Nat.succ_sub_succ, Nat.succ_sub hm]
    rcases s with _ | s
    · have h0 : (fun j => ∑ i ∈ range (j + 1), B q j i * c q (m - j) 0 (i + 1) *
          (q : ℤ) ^ ((j - i) * (0 - (i + 1))) * G (i + 1)) = fun j => 0 * G j := by
        funext j; simp [c]
      rw [h0, D_mul]
      rcases r with _ | r <;> simp [c, B_zero]
    · have h0 : (fun j => ∑ i ∈ range (j + 1), B q j i * c q (m - j) (s + 1) (i + 1) *
          (q : ℤ) ^ ((j - i) * (s + 1 - (i + 1))) * G (i + 1)) =
          P q m s (fun i => G (i + 1)) := by
        funext j
        unfold P
        refine sum_congr rfl fun i _ => ?_
        simp [c]
      rw [h0, ih m s _ hm]
      have key : (q : ℤ) ^ (s + 1) * c q (m - r) (s + 1) r + (q : ℤ) ^ r * c q (m - r) s r =
          (q : ℤ) ^ r * c q ((m - r) + 1) (s + 1) r := by
        rcases lt_trichotomy r (s + 1) with h | h | h
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 h)
          simp only [c, if_pos (by omega : r ≤ r + t + 1), if_pos (by omega : r ≤ r + t)]
          rw [show r + t + 1 - r = t + 1 by omega, show r + t - r = t by omega, B_succ]; ring
        · subst h; simp [c, B_zero]
        · simp [c, not_le.2 h, not_le.2 (by omega : s < r)]
      have hc : c q (m - r) (s + 1) (r + 1) = c q (m - r) s r := by simp [c]
      rw [hc, Nat.succ_eq_add_one]
      linear_combination (D q r G) * key

lemma D_G (r : ℕ) : ∀ n k : ℕ, D q r (fun i => B q (n + i) (r + k)) =
    (q : ℤ) ^ (r * (n - k)) * B q n k := by
  induction r with
  | zero => intro n k; simp [D]
  | succ r ih =>
    intro n k
    have h1 := ih (n + 1) (k + 1)
    have h2 := ih n (k + 1)
    have f1 : (fun j => B q (n + (j + 1)) (r + 1 + k)) = fun i => B q (n + 1 + i) (r + (k + 1)) := by
      funext j; congr 1 <;> omega
    have f2 : (fun j => B q (n + j) (r + 1 + k)) = fun i => B q (n + i) (r + (k + 1)) := by
      funext j; congr 1; omega
    rw [D, f1, f2, h1, h2, Nat.succ_sub_succ]
    rcases lt_trichotomy k n with h | h | h
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt h
      have := B_succ' q k (b + 1)
      rw [show k + b + 1 = k + (b + 1) by ring, this, show k + (b + 1) - k = b + 1 by omega,
        show k + (b + 1) - (k + 1) = b by omega]; ring
    · subst h
      rw [B_gt q k (k + 1) (by omega), B_succ, B_gt q k (k + 1) (by omega)]; simp
    · rw [B_gt q n k h, B_gt q n (k + 1) (by omega), B_gt q (n + 1) (k + 1) (by omega)]; ring

lemma qb_eq {n k : ℤ} (a b : ℕ) (h1 : n = a) (h2 : k = b) : qb q n k = B q a b := by
  subst h1 h2; simp [qb, B]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_396107_c2.main := by
  intro q v m s r hs hr hv
  unfold Ident
  have hP : ∀ j ∈ range (r + 1), qb q r j * Mob q r j * pi' q v m r s j =
      OMA.B q r j * Mob q r j * OMA.P q m s (fun i => OMA.B q (v - r - s + i) (r + (v - m - r))) j := by
    intro j hj
    have hj := mem_range.1 hj
    rw [OMA.qb_eq q r j rfl rfl]
    congr 1
    unfold pi' OMA.P
    refine sum_congr rfl fun i hi => ?_
    have a1 : qb q ((v : ℤ) - r - s + i) ((v : ℤ) - m) =
        OMA.B q (v - r - s + i) (r + (v - m - r)) := OMA.qb_eq q _ _ (by omega) (by omega)
    have a2 : qb q ((m : ℤ) - j) ((s : ℤ) - i) = OMA.c q (m - j) s i := by
      unfold OMA.c
      split_ifs with h
      · exact OMA.qb_eq q _ _ (by omega) (by omega)
      · unfold qb; rw [if_neg]; omega
    rw [OMA.qb_eq q j i rfl rfl, a1, a2]
  have b1 : qb q ((m : ℤ) - r) ((m : ℤ) - s) = OMA.B q (m - r) (m - s) :=
    OMA.qb_eq q _ _ (by omega) (by omega)
  have b2 : qb q ((v : ℤ) - s - r) ((v : ℤ) - m - r) = OMA.B q (v - r - s) (v - m - r) :=
    OMA.qb_eq q _ _ (by omega) (by omega)
  rw [sum_congr rfl hP, OMA.D_sum, OMA.D_P q r m s _ hr, OMA.D_G, b1, b2,
    show v - r - s - (v - m - r) = m - s by omega]
  unfold OMA.c
  split_ifs with h
  · rw [OMA.B_symm q (m - r) (s - r) (m - s) (by omega)]; ring
  · rw [OMA.B_gt q (m - r) (m - s) (by omega)]; ring
