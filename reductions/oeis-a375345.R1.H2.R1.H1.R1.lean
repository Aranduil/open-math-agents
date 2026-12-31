import OMAReductions.R_oeis_a375345_R1_H2_R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A375345
/-!
The countdown starts at N = n−1. At a nonunit gcd h let d count
the ticks since the previous jump, including this one. Write C for
the total just before adding h. Each divisor of C greater than one
bounds d, so d² ≤ C and also d*h ≤ C. This latter product matters
when the gain is large. For S the integer square root of the total
at a proposed failure we charge N*d + S*h to each earlier jump.

The total and plateau convention is from the R1 reduction. Related
countdown and jump estimates appear in the Dec 1 note of @hafidh561
and Dec 25 notes of @vavo.
-/
namespace OMA.R_oeis_a375345_R1_H2_R1_H1_R1
open OMA.S_oeis_a375345 Finset

/-- Every divisor greater than one is missed for fewer than its
own number of ticks. -/
lemma waitBound {r d C : ℕ} (flat : ∀ j, r < j → j < r+d → C.gcd j = 1)
    {p : ℕ} (hp : 1 < p) (dv : p ∣ C) : d ≤ p := by
  by_contra! bad
  let j := p*(r/p+1)
  have he : j+r%p = r+p := by
    unfold j
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div r p
    omega
  have := Nat.mod_lt r (by omega : 0 < p)
  have e := flat j (by omega) (by omega)
  have u := Nat.dvd_gcd dv (show p ∣ j from ⟨_,rfl⟩)
  rw [e] at u
  exact (by omega : p ≠ 1) (Nat.eq_one_of_dvd_one u)

lemma waitCost {N T C r d : ℕ} (rN : r ≤ N) (pos : 0 < r) (big : r < C)
    (ct : C ≤ T) (jump : 1 < C.gcd r)
    (flat : ∀ j, r < j → j < r+d → C.gcd j = 1) :
    d ≤ T.sqrt ∧ d*C.gcd r ≤ C ∧
      N*d + T.sqrt*C.gcd r ≤ N*T.sqrt + T := by
  let h := C.gcd r
  have hh : h ≤ r := Nat.le_of_dvd pos (Nat.gcd_dvd_right _ _)
  have hd : h ∣ C := Nat.gcd_dvd_left _ _
  have np : ¬ C.Prime := by
    intro pr
    rcases pr.eq_one_or_self_of_dvd h hd with z|z <;> unfold h at * <;> omega
  have ds : d ≤ T.sqrt := by
    have first := waitBound flat (Nat.minFac_prime (show C ≠ 1 by omega)).two_le
      (Nat.minFac_dvd C)
    refine first.trans (Nat.le_sqrt.mpr ?_)
    simpa only [pow_two] using (Nat.minFac_sq_le_self (by omega) np).trans ct
  have prod : d*h ≤ C := by
    obtain ⟨q,e⟩ := hd
    have l : 1 < q := by
      by_contra! u
      have := Nat.mul_le_mul_left h u
      omega
    have w := waitBound flat l (show q ∣ C by rw [e];exact dvd_mul_left _ _)
    rw [mul_comm d,e]
    exact Nat.mul_le_mul_left _ w
  refine ⟨ds,prod,?_⟩
  change N*d + T.sqrt*h ≤ _
  have p : 0 ≤ (N : ℤ) - h := by omega
  have q : 0 ≤ (T.sqrt : ℤ) - d := by omega
  have l : (N : ℤ)*d + T.sqrt*h ≤ (N:ℤ)*T.sqrt + T := by
    have v : (d:ℤ)*h ≤ T := by exact_mod_cast prod.trans ct
    nlinarith [mul_nonneg p q]
  exact_mod_cast l

/-- Include the gain in the potential, but postpone charging elapsed
time until reaching the jump ending the current constant interval. -/
lemma account (N m T : ℕ) (time : m ≤ N)
    (cap : b (N+1) m + (N-m) ≤ T) :
    let C := b (N+1) m + (N-m)
    let k := ((range m).filter (fun i => 1 < Nat.gcd (b (N+1) i) (N-i))).card
    2*N+1 ≤ C ∧ C ≤ 2*N+1+k*N ∧
    ∃ l ≤ m, (∀ j, N-m < j → j ≤ N-l → C.gcd j = 1) ∧
      l ≤ k*T.sqrt ∧
      N*l + T.sqrt*(C+k) ≤ k*(N*T.sqrt+T) + T.sqrt*(2*N+1) := by
  let c (i : ℕ) := b (N+1) i + (N-i)
  let K (i : ℕ) := ((range i).filter (fun j => 1 < Nat.gcd (b (N+1) j) (N-j))).card
  induction m with
  | zero =>
    simp only [Nat.sub_zero,b,range_zero,filter_empty,card_empty]
    refine ⟨by omega,by omega,0,le_rfl,by intro j a b;omega,by simp,?_⟩
    simp only [Nat.add_zero,Nat.zero_add,Nat.zero_mul,Nat.mul_zero]
    exact le_of_eq (by ring)
  | succ m ih =>
    let r := N-m
    let h := (c m).gcd r
    have rp : 0 < r := by unfold r;omega
    have eh : h = Nat.gcd (b (N+1) m) (N-m) := Nat.gcd_add_self_left _ _
    have hpos : 0 < h := Nat.gcd_pos_of_pos_right _ rp
    have hr : h ≤ r := Nat.le_of_dvd rp (Nat.gcd_dvd_right _ _)
    have rn : r ≤ N := Nat.sub_le _ _
    have step : c (m+1)+1 = c m+h := by
      simp only [c,b,eh,Nat.add_sub_add_right]
      omega
    change c (m+1) ≤ T at cap
    have ct : c m ≤ T := by omega
    obtain ⟨low,hi,l,lm,flat,wait,paid⟩ := ih (by omega) ct
    change 2*N+1 ≤ c m at low
    change c m ≤ 2*N+1+K m*N at hi
    change ∀ j, r < j → j ≤ N-l → (c m).gcd j = 1 at flat
    change l ≤ K m*T.sqrt at wait
    change N*l + T.sqrt*(c m+K m) ≤ K m*(N*T.sqrt+T) + T.sqrt*(2*N+1) at paid
    change 2*N+1 ≤ c (m+1) ∧ c (m+1) ≤ 2*N+1+K (m+1)*N ∧
      ∃ j ≤ m+1, (∀ z, N-(m+1) < z → z ≤ N-j → (c (m+1)).gcd z = 1) ∧
        j ≤ K (m+1)*T.sqrt ∧
        N*j + T.sqrt*(c (m+1)+K (m+1)) ≤ K (m+1)*(N*T.sqrt+T)+T.sqrt*(2*N+1)
    have key : K (m+1) = K m + if 1 < h then 1 else 0 := by
      unfold K
      rw [range_add_one,filter_insert]
      by_cases hy : 1 < h
      · have fm : 1 < Nat.gcd (b (N+1) m) (N-m) := by rwa [← eh]
        rw [if_pos fm,if_pos hy,card_insert_of_notMem]
        simp
      · have fm : ¬ 1 < Nat.gcd (b (N+1) m) (N-m) := by rwa [← eh]
        rw [if_neg fm,if_neg hy];rfl
    by_cases jump : 1 < h
    · rw [if_pos jump] at key
      have old : ∀ j, r < j → j < r+(m+1-l) → (c m).gcd j = 1 := by
        intro j hj hj'
        apply flat j hj
        unfold r at *
        omega
      obtain ⟨wt,_,cost⟩ := waitCost rn rp (by omega) ct jump old
      change N*(m+1-l)+T.sqrt*h ≤ _ at cost
      rw [key]
      refine ⟨by omega,by rw [add_mul,one_mul];omega,m+1,le_rfl,by intro j e g;omega,
        by rw [add_mul,one_mul];omega,?_⟩
      have es : c (m+1)+(K m+1) = c m+K m+h := by omega
      have el : m+1 = l+(m+1-l) := by omega
      rw [es,el]
      nlinarith only [paid,cost]
    · rw [if_neg jump,Nat.add_zero] at key
      have eq : c (m+1) = c m := by omega
      rw [key,eq]
      refine ⟨low,hi,l,by omega,?_,wait,paid⟩
      intro j hj hj'
      have e : j=r ∨ r<j := by unfold r;omega
      rcases e with rfl|lt
      · change h=1
        omega
      exact flat j lt hj'

lemma cubic {N S J : ℕ} (hn : 0 < N) (hs : 0 < S)
    (h : N^2 + S^3 ≤ J*N*S) : 27*N ≤ 4*J^3 := by
  have agm (x y : ℕ) : 27*x^2*y ≤ 4*(x+y)^3 := by
    have t : 27*(x:ℤ)^2*y ≤ 4*((x:ℤ)+y)^3 := by
      have w := mul_nonneg (sq_nonneg ((x:ℤ)-2*y)) (show 0 ≤ 4*(x:ℤ)+y by omega)
      linarith only [w]
    exact_mod_cast t
  have u := (agm (N^2) (S^3)).trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h 3))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N^3*S^3 by positivity)
  linarith only [u]

set_option maxHeartbeats 600000 in
/-- A late proper jump after k prior nonunit steps forces the
countdown's initial size to be O(k³), with leading constant 4/27. -/
lemma sizeBound (N m r k T K : ℕ) (kj : k ≤ K) (strict : 0 < r → k < K) (sum : m+r=N)
    (large : r*(r-1) < T) (lo : 2*N+1 ≤ T) (hi : T ≤ 2*N+1+k*N)
    (charge : N*m + T.sqrt*(T+k) ≤ k*(N*T.sqrt+T)+T.sqrt*(2*N+1)+N*T.sqrt) :
    27*N ≤ 4*(K+6)^3 := by
  by_contra! bad
  let S := T.sqrt
  have sl : S*S ≤ T := Nat.sqrt_le T
  have su : T < (S+1)*(S+1) := Nat.lt_succ_sqrt T
  have rsmall : r ≤ S+1 := by
    by_contra! h
    have := Nat.mul_le_mul (by omega : S+1 ≤ r) (by omega : S+1 ≤ r-1)
    omega
  have bottom : (K+6)*((6:ℕ)^2) ≤ (K+6)^3 := by
    rw [pow_succ' (K+6) 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 6 ≤ K+6) 2)
  have hn : 5 ≤ N := by omega
  have sp : 1 ≤ S := by nlinarith
  have sn : S ≤ N := by
    have kn : k+3 ≤ N := by omega
    nlinarith [Nat.mul_le_mul_right N kn]
  have kt : k*T ≤ 3*N*S := by
    have aux : (S+2)^2 ≤ (k+7)*N := by nlinarith
    have kk : k^2*(k+7) ≤ 9*N := by
      have v : k^2*(k+7) ≤ (K+6)^3 := by
        apply le_trans _ (Nat.pow_le_pow_left (show k+6 ≤ K+6 by omega) 3)
        linarith only [Nat.zero_le (k^2),Nat.zero_le k]
      omega
    have line : k*(S+2) ≤ 3*N := by
      have p : (k*(S+2))^2 ≤ (3*N)^2 := by
        nlinarith only [Nat.mul_le_mul_left (k^2) aux,Nat.mul_le_mul_right N kk]
      by_contra! z
      exact (not_le_of_gt (Nat.pow_lt_pow_left z (by decide : 2 ≠ 0))) p
    have t : T ≤ S*(S+2) := by nlinarith
    nlinarith only [Nat.mul_le_mul_left k t,Nat.mul_le_mul_right S line]
  have kp : 1 ≤ k := by
    by_contra! h
    have e : k = 0 := by omega
    subst k
    norm_num at hi bad charge
    change N*m + S*T ≤ S*(2*N+1)+N*S at charge
    have mm : m ≤ S := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < N)
      nlinarith
    have w : N ≤ 2*S+1 := by omega
    have t : 12 ≤ S := by omega
    nlinarith only [Nat.mul_le_mul_left S t,sl,hi,w,t]
  have rem : N*r ≤ N*S + S*(T-S*S) := by
    by_cases lt : r ≤ S
    · exact (Nat.mul_le_mul_left _ lt).trans (Nat.le_add_right ..)
    have eq : r = S+1 := by omega
    rw [eq,Nat.add_sub_cancel] at large
    have l : S+1 ≤ T-S*S := by
      rw [Nat.le_sub_iff_add_le sl];nlinarith only [large]
    have j : N ≤ S*(S+1) := by nlinarith only [lo,su,Nat.zero_le (S*S)]
    rw [eq];linarith only [Nat.mul_le_mul_left S l,j]
  change N*m + S*(T+k) ≤ k*(N*S+T)+S*(2*N+1)+N*S at charge
  have f : N^2 + S^3 ≤ (K+6)*N*S := by
    have bal := congrArg (fun v => S*v) (Nat.sub_add_cancel sl)
    have sm := congrArg (fun i => N*i) sum
    by_cases h : 0 < r
    · have loss := Nat.mul_le_mul_right (N*S) (show k+1 ≤ K by exact strict h)
      linarith only [bal,rem,Nat.mul_le_mul_left S kp,sm,charge,kt,loss]
    · have z := Nat.mul_le_mul_left S sl
      have v : N*r=0 := by rw [show r=0 by omega,mul_zero]
      linarith only [z,v,Nat.mul_le_mul_left S kp,sm,charge,kt,Nat.mul_le_mul_right (N*S) kj]
  exact (Nat.not_le.mpr bad) (cubic (by omega) sp f)

/-- A bound for every possible failure, using only the earlier jumps. -/
lemma costAt (N m r : ℕ) (time : m+r=N) (rp : 0 < r)
    (jump : 1 < Nat.gcd (b (N+1) m) r) :
    let T := b (N+1) m+r
    let k := ((range m).filter (fun i => 1 < Nat.gcd (b (N+1) i) (N-i))).card
    2*N+1 ≤ T ∧ T ≤ 2*N+1+k*N ∧ m+1 ≤ (k+1)*T.sqrt ∧
    N*m + T.sqrt*(T+k) ≤ k*(N*T.sqrt+T)+T.sqrt*(2*N+1)+N*T.sqrt := by
  let T := b (N+1) m+r
  let k := ((range m).filter (fun i => 1 < Nat.gcd (b (N+1) i) (N-i))).card
  have hm : m ≤ N := by omega
  have e : N-m = r := by omega
  have acc := account N m T hm (by rw [e])
  dsimp only at acc
  rw [e] at acc
  obtain ⟨lo,hi,l,lm,flat,lt,paid⟩ := acc
  have w : ∀ j, r < j → j < r+(m+1-l) → T.gcd j = 1 :=
    fun j h a => flat j h (by omega)
  have j : 1 < T.gcd r := by unfold T;rwa [Nat.gcd_add_self_left]
  have p := (waitCost (by omega : r ≤ N) rp (by unfold T;omega) le_rfl j w).1
  refine ⟨lo,hi,?_,?_⟩
  · change m+1 ≤ (k+1)*T.sqrt
    change l ≤ k*T.sqrt at lt
    rw [add_mul,one_mul]
    omega
  · have mm : m ≤ l+T.sqrt := by omega
    change N*m + T.sqrt*(T+k) ≤ k*(N*T.sqrt+T)+T.sqrt*(2*N+1)+N*T.sqrt
    change N*l + T.sqrt*(T+k) ≤ k*(N*T.sqrt+T)+T.sqrt*(2*N+1) at paid
    linarith only [paid,Nat.mul_le_mul_left N mm]

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 20000 in
/-- Check a prefix of each row, stopping as soon as its total is
certified prime by the factorial criterion. -/
lemma smallScan (N : ℕ) (le : N < 7168) :
    let test := fun t : ℕ => decide (t < 16384 ∧ Nat.gcd t (min (t-1) 128).factorial = 1)
    let f := Nat.rec (motive := fun _ => ℕ → Bool) test
      (fun i next x =>
        test (x+(i+1)) ||
        (let h := Nat.gcd x (i+1)
         decide (h ≤ 1 ∨ i+1 ≤ h ∨ x+(i+1) ≤ (i+1)*i) && next (x+h)))
    f N (N+1) = true := by
  intro test f
  let ok := fun n : ℕ => f n (n+1)
  by_cases l0 : N < 512
  · have c : (List.range' 0 512).all ok = true := by
      dsimp only [ok,f,test]
      decide +kernel
    exact List.all_eq_true.mp c N (List.mem_range'.mpr ⟨N-0,by omega,by omega⟩)
  by_cases l512 : N < 1024
  · have c : (List.range' 512 512).all ok = true := by
      dsimp only [ok,f,test]
      decide +kernel
    exact List.all_eq_true.mp c N (List.mem_range'.mpr ⟨N-512,by omega,by omega⟩)
  by_cases l1024 : N < 1536
  · have c : (List.range' 1024 512).all ok = true := by
      dsimp only [ok,f,test]
      decide +kernel
    exact List.all_eq_true.mp c N (List.mem_range'.mpr ⟨N-1024,by omega,by omega⟩)
  by_cases l1536 : N < 2048
  · have c : (List.range' 1536 512).all ok = true := by
      dsimp only [ok,f,test]
      decide +kernel
    exact List.all_eq_true.mp c N (List.mem_range'.mpr ⟨N-1536,by omega,by omega⟩)
  by_cases l2048 : N < 2560
  · have c : (List.range' 2048 512).all ok = true := by
      dsimp only [ok,f,test]
      decide +kernel
    exact List.all_eq_true.mp c N (List.mem_range'.mpr ⟨N-2048,by omega,by omega⟩)
  by_cases l2560 : N < 3072
  · have c : (List.range' 2560 512).all ok = true := by
      dsimp only [ok,f,test]
      decide +kernel
    exact List.all_eq_true.mp c N (List.mem_range'.mpr ⟨N-2560,by omega,by omega⟩)
  by_cases l3072 : N < 3584
  · have c : (List.range' 3072 512).all ok = true := by
      dsimp only [ok,f,test]
      decide +kernel
    exact List.all_eq_true.mp c N (List.mem_range'.mpr ⟨N-3072,by omega,by omega⟩)
  by_cases l3584 : N < 4096
  · have c : (List.range' 3584 512).all ok = true := by
      dsimp only [ok,f,test]
      decide +kernel
    exact List.all_eq_true.mp c N (List.mem_range'.mpr ⟨N-3584,by omega,by omega⟩)
  by_cases l4096 : N < 4608
  · have c : (List.range' 4096 512).all ok = true := by
      dsimp only [ok,f,test]
      decide +kernel
    exact List.all_eq_true.mp c N (List.mem_range'.mpr ⟨N-4096,by omega,by omega⟩)
  by_cases l4608 : N < 5120
  · have c : (List.range' 4608 512).all ok = true := by
      dsimp only [ok,f,test]
      decide +kernel
    exact List.all_eq_true.mp c N (List.mem_range'.mpr ⟨N-4608,by omega,by omega⟩)
  by_cases l5120 : N < 5632
  · have c : (List.range' 5120 512).all ok = true := by
      dsimp only [ok,f,test]
      decide +kernel
    exact List.all_eq_true.mp c N (List.mem_range'.mpr ⟨N-5120,by omega,by omega⟩)
  by_cases l5632 : N < 6144
  · have c : (List.range' 5632 512).all ok = true := by
      dsimp only [ok,f,test]
      decide +kernel
    exact List.all_eq_true.mp c N (List.mem_range'.mpr ⟨N-5632,by omega,by omega⟩)
  by_cases l6144 : N < 6656
  · have c : (List.range' 6144 512).all ok = true := by
      dsimp only [ok,f,test]
      decide +kernel
    exact List.all_eq_true.mp c N (List.mem_range'.mpr ⟨N-6144,by omega,by omega⟩)
  by_cases l6656 : N < 7168
  · have c : (List.range' 6656 512).all ok = true := by
      dsimp only [ok,f,test]
      decide +kernel
    exact List.all_eq_true.mp c N (List.mem_range'.mpr ⟨N-6656,by omega,by omega⟩)
  omega

lemma terminal (x : ℕ) (p : 0 < x) (z : x < 16384 ∧ Nat.gcd x (min (x-1) 128).factorial = 1) :
    x = 1 ∨ x.Prime := by
  by_cases u : x=1
  · exact .inl u
  right
  by_contra np
  have sq := Nat.minFac_sq_le_self p np
  have l : x.minFac < x := (Nat.not_prime_iff_minFac_lt (by omega)).mp np
  have sm : x.minFac ≤ 128 := by
    by_contra! v
    have w := Nat.pow_le_pow_left (show 129 ≤ x.minFac by omega) 2
    norm_num at w
    omega
  have hv := (Nat.minFac_prime u).two_le
  have dv := Nat.dvd_factorial (show 0 < x.minFac by omega)
    (show x.minFac ≤ min (x-1) 128 by omega)
  have d := Nat.dvd_gcd (Nat.minFac_dvd x) dv
  rw [z.2] at d
  have := Nat.eq_one_of_dvd_one d
  omega

lemma smallCorrect (N : ℕ) (le : N < 7168) :
    (a375345 (N+1) = 1 ∨ Nat.Prime (a375345 (N+1))) ∧
    ∀ m r : ℕ, m+r=N → 1 < Nat.gcd (b (N+1) m) r → Nat.gcd (b (N+1) m) r < r →
      b (N+1) m+r ≤ r*(r-1) := by
  let test := fun t : ℕ => decide (t < 16384 ∧ Nat.gcd t (min (t-1) 128).factorial = 1)
  let f := Nat.rec (motive := fun _ => ℕ → Bool) test
      (fun i next x =>
        test (x+(i+1)) ||
        (let h := Nat.gcd x (i+1)
         decide (h ≤ 1 ∨ i+1 ≤ h ∨ x+(i+1) ≤ (i+1)*i) && next (x+h)))
  have step (i x : ℕ) (xp : 0 < x) (h : f (i+1) x = true) :
      (Nat.gcd x (i+1) ≤ 1 ∨ i+1 ≤ Nat.gcd x (i+1) ∨ x+(i+1) ≤ (i+1)*i) ∧
        f i (x+Nat.gcd x (i+1)) = true := by
    change (test (x+(i+1)) ||
      (decide (Nat.gcd x (i+1) ≤ 1 ∨ i+1 ≤ Nat.gcd x (i+1) ∨ x+(i+1) ≤ (i+1)*i) &&
        f i (x+Nat.gcd x (i+1)))) = true at h
    rcases Bool.or_eq_true_iff.mp h with fin|cont
    · have pr := (terminal (x+(i+1)) (by omega) (of_decide_eq_true fin)).resolve_left (by omega)
      have unit : Nat.gcd x (i+1) = 1 := by
        rw [← Nat.gcd_add_self_left]
        apply (pr.coprime_iff_not_dvd.mpr _).gcd_eq_one
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rw [unit]
      refine ⟨.inl le_rfl,?_⟩
      rw [show x+(i+1)=x+1+i by omega] at fin
      cases i with
      | zero => exact fin
      | succ i => exact Bool.or_eq_true_iff.mpr (.inl fin)
    · exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp cont).1,(Bool.and_eq_true_iff.mp cont).2⟩
  have pos (j : ℕ) : 0 < b (N+1) j := by
    induction j with
    | zero => simp [b]
    | succ j ih => rw [b];omega
  have run (j s : ℕ) (h : j+s=N) : f s (b (N+1) j)=true := by
    induction j generalizing s with
    | zero =>
      rw [show s=N by omega,b]
      exact smallScan N le
    | succ j ih =>
      have e := step s _ (pos j) (ih (s+1) (by omega))
      simp only [b,show N+1-(j+1)=s+1 by omega]
      exact e.2
  constructor
  · rw [a375345,Nat.add_sub_cancel]
    exact terminal _ (pos N) (of_decide_eq_true (show test (b (N+1) N)=true from run N 0 (by omega)))
  intro m r time jump proper
  cases r with
  | zero => omega
  | succ r =>
    have ok := (step r _ (pos m) (run m (r+1) time)).1
    exact (ok.resolve_left (by omega)).resolve_left (by omega)

/-- Either a composite final value or a violation at any proper
jump forces both a square-root and a cubic lower bound on the number
of nonunit increments in the whole row. -/
lemma whole (N : ℕ) (pos : 0 < N)
    (bad : ¬ (a375345 (N+1)).Prime ∨
      ∃ m r : ℕ, m+r=N ∧ 1 < Nat.gcd (b (N+1) m) r ∧
        Nat.gcd (b (N+1) m) r < r ∧ r*(r-1) < b (N+1) m+r) :
    let A := a375345 (N+1)
    let K := ((range N).filter (fun i => 1 < Nat.gcd (b (N+1) i) (N-i))).card
    7167 < N ∧ N ≤ (K+1)*A.sqrt ∧ 27*N ≤ 4*(K+6)^3 := by
  let A := a375345 (N+1)
  let K := ((range N).filter (fun i => 1 < Nat.gcd (b (N+1) i) (N-i))).card
  have eq : b (N+1) N + (N-N) = A := by simp [A,a375345]
  have ac := account N N A le_rfl eq.le
  dsimp only at ac
  rw [eq] at ac
  obtain ⟨lo,hi,l,le,flat,el,paid⟩ := ac
  change A ≤ 2*N+1+K*N at hi
  change l ≤ K*A.sqrt at el
  change N*l + A.sqrt*(A+K) ≤ K*(N*A.sqrt+A)+A.sqrt*(2*N+1) at paid
  have big : 7167 < N := by
    by_contra! h
    obtain ⟨c,d⟩ := smallCorrect N (by omega)
    rcases bad with np|⟨m,r,t,j,p,g⟩
    · change A=1 ∨ A.Prime at c
      exact np (c.resolve_left (by omega))
    · exact Nat.not_le.mpr g (d m r t j p)
  refine ⟨big,?_⟩
  change N ≤ (K+1)*A.sqrt ∧ 27*N ≤ 4*(K+6)^3
  rcases bad with np|⟨m,r,t,j,p,g⟩
  · change ¬ A.Prime at np
    have mp := (Nat.minFac_prime (by omega : A ≠ 1)).two_le
    have lt : N-l < A.minFac := by
      by_contra! h
      have e := flat A.minFac (by omega) h
      rw [Nat.gcd_eq_right (Nat.minFac_dvd A)] at e
      omega
    have sq : A.minFac ≤ A.sqrt := Nat.le_sqrt.mpr
      (by simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < A) np)
    have len : N ≤ l+A.sqrt := by omega
    constructor
    · rw [add_mul,one_mul];omega
    · apply sizeBound N N 0 K A K le_rfl (by omega) (by omega) (by simp;omega) lo hi
      linarith only [paid,Nat.mul_le_mul_left N len]
  · let T := b (N+1) m+r
    let k := ((range m).filter (fun i => 1 < Nat.gcd (b (N+1) i) (N-i))).card
    have step : k+1 ≤ K := by
      have mf : m ∉ (range m).filter (fun i => 1 < Nat.gcd (b (N+1) i) (N-i)) := by simp
      unfold k K
      rw [← card_insert_of_notMem mf]
      apply card_le_card
      intro i h
      rcases mem_insert.mp h with rfl|h
      · exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [show N-i=r by omega]⟩
      obtain ⟨e,u⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp e).trans_le (by omega)),u⟩
    have last (s : ℕ) : b (N+1) (N-s)+s ≤ A ∨ N < s := by
      induction s with
      | zero => left;simpa using eq.le
      | succ s ih =>
        by_cases h : N < s+1
        · exact Or.inr h
        left
        have q := ih.resolve_right (by omega)
        rw [show N-s=N-(s+1)+1 by omega,b,show N+1-(N-(s+1)+1)=s+1 by omega] at q
        have := Nat.gcd_pos_of_pos_right (b (N+1) (N-(s+1))) (by omega : 0 < s+1)
        omega
    have ta : T ≤ A := by
      have q := (last r).resolve_right (by omega)
      rwa [show N-r=m by omega] at q
    obtain ⟨x,y,w,v⟩ := costAt N m r t (by omega) j
    have rs : r ≤ T.sqrt+1 := by
      by_contra! lt
      have h := Nat.mul_le_mul (by omega : T.sqrt+1 ≤ r) (by omega : T.sqrt+1 ≤ r-1)
      have q : T < (T.sqrt+1)*(T.sqrt+1) := Nat.lt_succ_sqrt T
      change r*(r-1)<T at g
      omega
    change m+1 ≤ (k+1)*T.sqrt at w
    constructor
    · have u : N ≤ (k+2)*T.sqrt := by linarith
      exact u.trans (Nat.mul_le_mul (by omega) (Nat.sqrt_le_sqrt ta))
    · exact sizeBound N m r k T K (by omega) (by omega) t g x y v

/-- In particular all rows with at most 30 nonunit increments
are settled, with no upper bound on the starting index. -/
theorem few (N : ℕ) (pos : 0 < N)
    (fewJumps : ((range N).filter (fun i =>
      1 < Nat.gcd (b (N+1) i) (N-i))).card ≤ 30) :
    Nat.Prime (a375345 (N+1)) ∧
    ∀ m r : ℕ, m+r=N → 1 < Nat.gcd (b (N+1) m) r → Nat.gcd (b (N+1) m) r < r →
      b (N+1) m+r ≤ r*(r-1) := by
  have v := Nat.pow_le_pow_left (Nat.add_le_add_right fewJumps 6) 3
  constructor
  · by_contra np
    obtain ⟨large,_,z⟩ := whole N pos (.inl np)
    omega
  · intro m r t j p
    by_contra! h
    obtain ⟨large,_,z⟩ := whole N pos (.inr ⟨m,r,t,j,p,h⟩)
    omega

/-- Ordinary final size. Only the number of jumps and final value
enter this assertion. -/
def H1 : Prop :=
  ∀ N : ℕ, 7167 < N →
    let A := a375345 (N+1)
    let K := ((range N).filter (fun i => 1 < Nat.gcd (b (N+1) i) (N-i))).card
    A ≤ 4*N → (K+1)*A.sqrt < N

/-- Larger final size. A cubic bound on the jump count suffices,
regardless of the final value. -/
def H2 : Prop :=
  ∀ N : ℕ, 7167 < N →
    let A := a375345 (N+1)
    let K := ((range N).filter (fun i => 1 < Nat.gcd (b (N+1) i) (N-i))).card
    4*N < A → 4*(K+6)^3 < 27*N

lemma exclude (u : H1) (v : H2) (N : ℕ) (pos : 0 < N) :
    ¬ (¬ (a375345 (N+1)).Prime ∨
      ∃ m r : ℕ, m+r=N ∧ 1 < Nat.gcd (b (N+1) m) r ∧
        Nat.gcd (b (N+1) m) r < r ∧ r*(r-1) < b (N+1) m+r) := by
  intro bad
  obtain ⟨big,w,g⟩ := whole N pos bad
  rcases le_or_gt (a375345 (N+1)) (4*N) with h|h
  · exact Nat.not_lt.mpr w (u N big h)
  · exact Nat.not_lt.mpr g (v N big h)

/-- The two jump-count conditions would also settle the original
primality question without assuming either of the other branches. -/
theorem rowPrime (u : H1) (v : H2) (n : ℕ) (hn : 2 ≤ n) :
    Nat.Prime (a375345 n) := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact Classical.byContradiction (fun np => exclude u v N (by omega) (.inl np))

theorem main : H1 → H2 → OMA.R_oeis_a375345_R1_H2_R1.H1 := by
  intro u v n m r hn ht hj hp
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  by_contra! bad
  exact exclude u v N (by omega) (.inr ⟨m,r,by omega,hj,hp,bad⟩)

end OMA.R_oeis_a375345_R1_H2_R1_H1_R1
