import OMAReductions.R_oeis_a027833_R2_H1_R1_H2_R1

-- Step oeis-a027833.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a027833.R2.H1.R1.H2.R1
-- Credit: @Falcury
/-!
Prime-index distances between twin starts, OEIS A027833.
The whole interval p < 1015559 is covered, including the first two overlapping pairs.
Except at 5, multiplying the proposed bound by 3/5 still suffices.
We scan backwards from the twin start 1015559, storing the number of primes
until the next twin start and using 0.69 log₂(p+1) as a lower bound for ln(p+1).
The logarithm in the integer comparison is rounded down before scaling.
The finite step comes from @walterreade's split of @yuka30240's R2.H1.
-/

namespace TwinScan

def sieve (U : ℕ) : ℕ :=
    let V := (1 <<< U : ℕ) - 1
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    let keep := fun d : ℕ => (List.range 31).all fun k =>
      decide (d = k+2 ∨ d % (k+2) ≠ 0)
    let strike := fun (x i : ℕ) =>
      if keep (i+2) then x ||| (stripe (i+2) ^^^ (1 <<< (i+2))) else x
    (List.range 1010).foldl strike 3 ^^^ V

/-- A positive code is one plus the distance in prime indices to the first
twin start at or beyond this position. Zero signals a failed comparison. -/
def tick (P b n g : ℕ) :=
  if g = 0 then 0
  else if P.testBit (2*n) then
    if P.testBit (2*n+2) then
      if 50000 * g < 14283 * (b + 2*n + 1).log2 ^ 2 then 1 else 0
    else g+1
  else g

def scan (P b : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id (fun n recFn g => recFn (tick P b n g))

def block (P b g : ℕ) :=
  scan ((P >>> b) % (1 <<< 258)) b 128 g

def sweep (P b : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id (fun n recFn g => recFn (block P (b+256*n) g))

def U := 1015562
def P := sieve U

-- Credit: @Cube-Oakley. The three sieve lemmas below are adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404475
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404290
-- The bit range and trial bound have been adjusted for this problem.
lemma stripe_bit {U d i : ℕ} (hd : 0 < d) (hi : i < U) :
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    (stripe d).testBit i = true ↔ d ∣ i := by
  intro stripe
  let g := fun k : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun _ t => 2^d * t + 1) k
  have gs (k : ℕ) : g (k+1) = 2^d * g k + 1 := rfl
  have gb (k j : ℕ) : (g k).testBit j = true ↔ ∃ t < k, j = d * t := by
    induction k generalizing j with
    | zero => change (0 : ℕ).testBit j = true ↔ _; simp
    | succ k ih =>
      have h : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
      rw [gs, Nat.testBit_two_pow_mul_add _ h]
      split
      next hj =>
        rw [show (1:ℕ) = 2^0 by decide, Nat.testBit_two_pow, decide_eq_true_eq]
        constructor
        · rintro rfl
          exact ⟨0, by omega, by simp⟩
        · rintro ⟨_|t, _, ht⟩
          · simpa using ht.symm
          · rw [Nat.mul_succ] at ht
            omega
      next hj =>
        rw [ih]
        constructor
        · rintro ⟨t, ht, e⟩
          exact ⟨t+1, by omega, by rw [Nat.mul_succ]; omega⟩
        · rintro ⟨_|t, ht, e⟩
          · simp at e
            omega
          · exact ⟨t, by omega, by rw [Nat.mul_succ] at e; omega⟩
  have ge (k : ℕ) : (2^d-1) * g k + 1 = 2^(d*k) := by
    induction k with
    | zero => simp [g]
    | succ k ih =>
      rw [gs, Nat.mul_succ d k, pow_add, ← ih]
      have h : 2^d - 1 + 1 = (2:ℕ)^d := Nat.sub_add_cancel
        (Nat.succ_le_of_lt (pow_pos (by decide : (0 : ℕ) < 2) d))
      calc
        _ = ((2^d - 1) * g k) * 2^d + (2^d - 1 + 1) := by ring
        _ = _ := by rw [h]; ring
  have h : 0 < (2:ℕ)^d-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hd.ne')
  simp only [stripe, Nat.shiftLeft_eq, one_mul]
  rw [← ge, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ h]
  rw [gb ((U - 1) / d + 1) i]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr
      (by rw [Nat.mul_comm]; omega)), rfl⟩

/-- A union of masks constructed by traversing the first k indices. -/
lemma union_bit (op : ℕ → ℕ → ℕ) (i : ℕ) (Q : ℕ → Prop) (init : ℕ)
    (h : ∀ x j, (op x j).testBit i = true ↔ x.testBit i = true ∨ Q j) (k : ℕ) :
    ((List.range k).foldl op init).testBit i = true ↔
      init.testBit i = true ∨ ∃ j < k, Q j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h, ih]
    constructor
    · rintro ((h₀ | ⟨j,hj,hq⟩) | hk)
      · exact .inl h₀
      · exact .inr ⟨j, by omega, hq⟩
      · exact .inr ⟨k, by omega, hk⟩
    · rintro (h₀ | ⟨j,hj,hq⟩)
      · exact .inl (.inl h₀)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact .inl (.inr ⟨j, hlt, hq⟩)
      · exact .inr hq

/-- For an input below 1012² the possible trial divisors need only go
through 1011. Start with 0 and 1, and remove each divisor from its
own multiples before taking the union. The preliminary filter skips
composite divisors and retains every prime. -/
lemma prime_bit {U : ℕ} (hu : U ≤ 1024144) :
    let V := (1 <<< U : ℕ) - 1
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    let keep := fun d : ℕ => (List.range 31).all fun k =>
      decide (d = k+2 ∨ d % (k+2) ≠ 0)
    let strike := fun (x i : ℕ) =>
      if keep (i+2) then x ||| (stripe (i+2) ^^^ (1 <<< (i+2))) else x
    let P := (List.range 1010).foldl strike 3 ^^^ V
    ∀ m < U, P.testBit m = true ↔ m.Prime := by
  intro V stripe keep strike P m hm
  have hv : V.testBit m = true := by
    simp [V, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hm]
  have safe {d : ℕ} (hp : d.Prime) : keep d = true := by
    unfold keep
    refine List.all_eq_true.mpr ?_
    intro k _
    apply decide_eq_true
    by_cases h : d = k+2
    · exact .inl h
    · apply Or.inr
      intro hdiv
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdiv) with h1 | h1
      · omega
      · exact h h1.symm
  have step (x i : ℕ) :
      (strike x i).testBit m = true ↔ x.testBit m = true ∨ keep (i+2) = true ∧ i+2 ≠ m ∧ i+2 ∣ m := by
    have hd : (stripe (i+2)).testBit m = true ↔ i+2 ∣ m := stripe_bit (by omega) hm
    unfold strike
    by_cases hk : keep (i+2) = true
    case neg => simp [hk]
    rw [if_pos hk, and_iff_right hk]
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_xor, Nat.shiftLeft_eq,
      one_mul, Nat.testBit_two_pow]
    by_cases e : i+2 = m
    · have h := hd.mpr (dvd_of_eq e)
      rw [h]
      simp [e]
    · simp [e, hd]
  have h := union_bit strike m (fun i => keep (i+2) = true ∧ i+2 ≠ m ∧ i+2 ∣ m) 3 step 1010
  have init : (3 : ℕ).testBit m = true ↔ m < 2 := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  rw [init] at h
  unfold P
  rw [Nat.testBit_xor, hv, Bool.xor_true, Bool.not_eq_true', ← Bool.not_eq_true, h]
  constructor
  · intro ha
    have h2 : 2 ≤ m := by omega
    by_contra hnp
    have hl := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    have hp := Nat.minFac_prime (by omega : m ≠ 1)
    have hd := hp.two_le
    have hd' : m.minFac ≤ 1011 := by nlinarith
    have hne : m.minFac ≠ m := ne_of_lt ((Nat.not_prime_iff_minFac_lt h2).mp hnp)
    apply ha
    refine .inr ⟨m.minFac-2, by omega, ?_⟩
    rw [Nat.sub_add_cancel hd]
    exact ⟨safe hp, hne, Nat.minFac_dvd m⟩
  · rintro hp (hsmall | ⟨i, _, _, he, hd⟩)
    · exact (not_lt_of_ge hp.two_le) hsmall
    · exact (Nat.prime_def_lt'.mp hp).2 (i+2) (by omega)
        (lt_of_le_of_ne (Nat.le_of_dvd hp.pos hd) he) hd


def goal (p : ℕ) : Prop :=
  ∃ r : ℕ, p < r ∧ r.Prime ∧ (r+2).Prime ∧
    5 * ((Nat.count Nat.Prime r - Nat.count Nat.Prime p : ℕ) : ℝ) <
      3 * Real.log (p+1 : ℕ) ^ 2

lemma lower (p g : ℕ)
    (h : 50000 * g < 14283 * (p+1).log2 ^ 2) :
    5 * (g : ℝ) < 3 * Real.log (p+1 : ℕ) ^ 2 := by
  let k := (p+1).log2
  have hr : 50000 * (g : ℝ) < 14283 * (k : ℝ) ^ 2 := by exact_mod_cast h
  have h2 : (69/100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have low : (k : ℝ) * (69/100) ≤ Real.log (p+1 : ℕ) := by
    calc
      _ ≤ (k : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left h2.le (by positivity)
      _ = Real.log ((2 : ℝ) ^ k) := (Real.log_pow _ _).symm
      _ ≤ _ := Real.log_le_log (by positivity) (by exact_mod_cast Nat.log2_self_le (Nat.succ_ne_zero p))
  have ineq := pow_le_pow_left₀ (by positivity) low 2
  nlinarith

/-- At position b a positive code supplies the distance plus one to a
twin start at or beyond b. All twin starts already visited satisfy goal. -/
def Valid (b g : ℕ) : Prop :=
  g ≠ 0 →
    (∃ r : ℕ, b ≤ r ∧ r.Prime ∧ (r+2).Prime ∧
       Nat.count Nat.Prime r + 1 = Nat.count Nat.Prime b + g) ∧
    ∀ p : ℕ, b ≤ p → p < 1015559 → p.Prime → (p+2).Prime → goal p

lemma advance (X b n g : ℕ) (hb : 7 ≤ b) (ho : b % 2 = 1)
    (cur : X.testBit (2*n) = true ↔ Nat.Prime (b+2*n))
    (near : X.testBit (2*n+2) = true ↔ Nat.Prime (b+2*n+2))
    (v : Valid (b+2*n+2) g) : Valid (b+2*n) (tick X b n g) := by
  let a := b+2*n
  have hn : ¬ (a+1).Prime := by
    intro h
    have := h.eq_two_or_odd
    unfold a at *
    omega
  have cnt : Nat.count Nat.Prime (a+2) =
      Nat.count Nat.Prime a + if a.Prime then 1 else 0 := by
    rw [Nat.count_succ, Nat.count_succ, if_neg hn, add_zero]
  intro good
  have hg : g ≠ 0 := by intro h; exact good (by simp [tick,h])
  obtain ⟨⟨r,hr,rp,rt,rc⟩,prev⟩ := v hg
  change Nat.count Nat.Prime r + 1 = Nat.count Nat.Prime (a+2) + g at rc
  rw [cnt] at rc
  have old (p : ℕ) (hap : a ≤ p) (h : p < 1015559) (hp : p.Prime) (ht : (p+2).Prime)
      (ne : p ≠ a) : goal p := by
    have : p ≠ a+1 := by rintro rfl; contradiction
    exact prev p (by change a+2 ≤ p; omega) h hp ht
  change X.testBit (2*n) = true ↔ a.Prime at cur
  change X.testBit (2*n+2) = true ↔ (a+2).Prime at near
  simp only [tick,if_neg hg,cur,near] at good ⊢
  change a+2 ≤ r at hr
  by_cases hp : a.Prime
  · rw [if_pos hp] at rc good ⊢
    by_cases ht : (a+2).Prime
    · rw [if_pos ht] at good ⊢
      have bound : 50000 * g < 14283 * (a+1).log2 ^ 2 := by
        by_contra fail
        exact good (if_neg fail)
      rw [if_pos bound]
      refine ⟨⟨a,le_rfl,hp,ht,rfl⟩,?_⟩
      intro p hap h prime twin
      by_cases he : p = a
      · subst p
        refine ⟨r,by omega,rp,rt,?_⟩
        rw [show Nat.count Nat.Prime r - Nat.count Nat.Prime a = g by omega]
        exact lower a g bound
      exact old p hap h prime twin he
    · rw [if_neg ht]
      refine ⟨⟨r,by change a ≤ r; omega,rp,rt,by change _ = Nat.count Nat.Prime a + _; omega⟩,?_⟩
      intro p hap h prime twin
      exact old p hap h prime twin (fun e => ht (e ▸ twin))
  · rw [if_neg hp] at rc ⊢
    refine ⟨⟨r,by change a ≤ r; omega,rp,rt,by simpa using rc⟩,?_⟩
    intro p hap h prime twin
    exact old p hap h prime twin (fun e => hp (e ▸ prime))

lemma scan_ok (X b n g : ℕ) (hb : 7 ≤ b) (ho : b % 2 = 1)
    (bits : ∀ j ≤ 2*n, X.testBit j = true ↔ Nat.Prime (b+j))
    (v : Valid (b+2*n) g) : Valid b (scan X b n g) := by
  induction n generalizing g with
  | zero => exact v
  | succ n ih =>
    change Valid b (scan X b n (tick X b n g))
    apply ih _ (fun j hj => bits j (by omega))
    apply advance _ _ _ _ hb ho (bits _ (by omega))
    · rw [Nat.add_assoc]
      exact bits _ (by omega)
    rw [show b + 2*n + 2 = b + 2*(n+1) by omega]
    exact v

lemma chunk_bit (X b k j : ℕ) (h : j < k) :
    (((X >>> b) % (1 <<< k)) : ℕ).testBit j = X.testBit (b+j) := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [h]

lemma block_ok (b g : ℕ) (hb : 7 ≤ b) (ho : b % 2 = 1) (hu : b+256 < U)
    (v : Valid (b+256) g) : Valid b (block P b g) := by
  apply scan_ok _ _ _ _ hb ho _ v
  intro j hj
  rw [chunk_bit _ _ _ _ (by omega)]
  exact prime_bit (U := U) (by decide) (b+j) (by omega)

lemma sweep_ok (b n g : ℕ) (hb : 7 ≤ b) (ho : b % 2 = 1) (hu : b+256*n < U)
    (v : Valid (b+256*n) g) : Valid b (sweep P b n g) := by
  induction n generalizing g with
  | zero => exact v
  | succ n ih =>
    change Valid b (sweep P b n (block P (b+256*n) g))
    rw [Nat.mul_succ, ← Nat.add_assoc] at hu v
    exact ih _ (by omega) (block_ok (b+256*n) g (by omega) (by omega) hu v)

private structure Mark (b g : ℕ) : Type where
  ok : Valid b g

private def down (b n h : ℕ) {t g : ℕ} (m : Mark t g)
    (low : 7 ≤ b := by decide) (odd : b % 2 = 1 := by decide)
    (top : t < U := by decide) (eq : b+256*n = t := by decide)
    (cert : sweep P b n g = h := by set_option maxRecDepth 100000 in decide +kernel) :
    Mark b h := by
  subst t h
  exact ⟨sweep_ok b n g low odd top m.ok⟩

lemma last : Valid 1015559 1 := by
  intro _
  refine ⟨⟨1015559,le_rfl,?_,?_,rfl⟩,fun p a b => (b.not_ge a).elim⟩ <;> norm_num


set_option maxHeartbeats 0 in
private def m0 : Mark 1015559 1 := ⟨last⟩
set_option maxHeartbeats 0 in
private def m1 := down 982791 128 4 m0
set_option maxHeartbeats 0 in
private def m2 := down 950023 128 3 m1
set_option maxHeartbeats 0 in
private def m3 := down 917255 128 11 m2
set_option maxHeartbeats 0 in
private def m4 := down 884487 128 1 m3
set_option maxHeartbeats 0 in
private def m5 := down 851719 128 6 m4
set_option maxHeartbeats 0 in
private def m6 := down 818951 128 5 m5
set_option maxHeartbeats 0 in
private def m7 := down 786183 128 16 m6
set_option maxHeartbeats 0 in
private def m8 := down 753415 128 3 m7
set_option maxHeartbeats 0 in
private def m9 := down 720647 128 12 m8
set_option maxHeartbeats 0 in
private def m10 := down 687879 128 43 m9
set_option maxHeartbeats 0 in
private def m11 := down 655111 128 9 m10
set_option maxHeartbeats 0 in
private def m12 := down 622343 128 3 m11
set_option maxHeartbeats 0 in
private def m13 := down 589575 128 5 m12
set_option maxHeartbeats 0 in
private def m14 := down 556807 128 2 m13
set_option maxHeartbeats 0 in
private def m15 := down 524039 128 16 m14
set_option maxHeartbeats 0 in
private def m16 := down 491271 128 3 m15
set_option maxHeartbeats 0 in
private def m17 := down 458503 128 1 m16
set_option maxHeartbeats 0 in
private def m18 := down 425735 128 7 m17
set_option maxHeartbeats 0 in
private def m19 := down 392967 128 2 m18
set_option maxHeartbeats 0 in
private def m20 := down 360199 128 7 m19
set_option maxHeartbeats 0 in
private def m21 := down 327431 128 7 m20
set_option maxHeartbeats 0 in
private def m22 := down 294663 128 23 m21
set_option maxHeartbeats 0 in
private def m23 := down 261895 128 3 m22
set_option maxHeartbeats 0 in
private def m24 := down 229127 128 14 m23
set_option maxHeartbeats 0 in
private def m25 := down 196359 128 8 m24
set_option maxHeartbeats 0 in
private def m26 := down 163591 128 24 m25
set_option maxHeartbeats 0 in
private def m27 := down 130823 128 2 m26
set_option maxHeartbeats 0 in
private def m28 := down 98055 128 15 m27
set_option maxHeartbeats 0 in
private def m29 := down 65287 128 16 m28
set_option maxHeartbeats 0 in
private def m30 := down 32519 128 1 m29
set_option maxHeartbeats 0 in
private def m31 := down 7 127 2 m30

theorem whole : Valid 7 2 := m31.ok

/-- Apart from 5 the factor 3/5 suffices. -/
theorem improved (p : ℕ) (hl : 7 ≤ p) (hu : p < 1015559)
    (hp : p.Prime) (ht : (p+2).Prime) : goal p :=
  (whole (by decide)).2 p hl hu hp ht

lemma six :
    3 < Real.log 6 ^ 2 ∧ 3 * Real.log 6 ^ 2 < 10 := by
  have e : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have a : 1.79 < Real.log 6 := by linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  have b : Real.log 6 < 1.8 := by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  constructor <;> nlinarith

lemma first : goal 3 := by
  refine ⟨5, by decide, by decide, by decide, ?_⟩
  rw [show Nat.count Nat.Prime 5 - Nat.count Nat.Prime 3 = 1 by decide]
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  norm_num
  have h : 1.38 < Real.log 4 := by linarith [Real.log_two_gt_d9]
  nlinarith

/-- Distances on the interval satisfy the original inequality. -/
theorem all_starts (p : ℕ) (hu : p < 1015559)
    (hp : p.Prime) (ht : (p+2).Prime) :
    ∃ r : ℕ, p < r ∧ r.Prime ∧ (r+2).Prime ∧
      ((Nat.count Nat.Prime r - Nat.count Nat.Prime p : ℕ) : ℝ) < Real.log (p+1 : ℕ) ^ 2 := by
  by_cases he : p = 5
  · subst p
    refine ⟨11,by decide,by decide,by decide,?_⟩
    rw [show Nat.count Nat.Prime 11 - Nat.count Nat.Prime 5 = 2 by decide]
    norm_num
    linarith [six.1]
  have g : goal p := by
    by_cases h : 7 ≤ p
    · exact improved p h hu hp ht
    have low := hp.two_le
    interval_cases p <;> first | exact first | contradiction
  obtain ⟨r,lt,rp,rt,bound⟩ := g
  refine ⟨r,lt,rp,rt,?_⟩
  linarith [show (0:ℝ) ≤ ((Nat.count Nat.Prime r - Nat.count Nat.Prime p : ℕ) : ℝ) by positivity]

/-- At p=5 the factor 3/5 cannot work, even if one can choose any later twins. -/
lemma exception : ¬ goal 5 := by
  rintro ⟨r,hr,rp,rt,bound⟩
  have lo : 11 ≤ r := by
    by_contra! h
    interval_cases r <;> contradiction
  have ge := Nat.count_monotone Nat.Prime lo
  have d : 2 ≤ Nat.count Nat.Prime r - Nat.count Nat.Prime 5 := by
    have : Nat.count Nat.Prime 11 - Nat.count Nat.Prime 5 = 2 := by decide
    omega
  have hd : (2 : ℝ) ≤ ((Nat.count Nat.Prime r - Nat.count Nat.Prime 5 : ℕ) : ℝ) := by
    exact_mod_cast d
  norm_num at bound
  linarith [six.2]

end TwinScan

theorem OMA.solution : OMA.R_oeis_a027833_R2_H1_R1_H2_R1.H1 := by
  intro p _ hi hp ht
  exact TwinScan.all_starts p (by omega) hp ht
