import OMAReductions.R_oeis_a246810_c2_R2

-- Credit: @PythonProgrammer77
-- Source and witness indices: https://oeis.org/A246810
-- Prime ranks are checked by Legendre's sieve. Only the 61 distinct
-- endpoints are needed. No table of previous prime counts is assumed.

namespace Window246810
open Finset OMA.S_oeis_a246810_c2

def sieve (p : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n < p then min n 1 else f n - f (n/p)

set_option maxRecDepth 8000 in
def run : ℕ → ℕ :=

    (sieve 883 (sieve 881 (sieve 877 (sieve 863 (sieve 859 (sieve 857 (sieve 853 (sieve 839
    (sieve 829 (sieve 827 (sieve 823 (sieve 821 (sieve 811 (sieve 809 (sieve 797 (sieve 787
    (sieve 773 (sieve 769 (sieve 761 (sieve 757 (sieve 751 (sieve 743 (sieve 739 (sieve 733
    (sieve 727 (sieve 719 (sieve 709 (sieve 701 (sieve 691 (sieve 683 (sieve 677 (sieve 673
    (sieve 661 (sieve 659 (sieve 653 (sieve 647 (sieve 643 (sieve 641 (sieve 631 (sieve 619
    (sieve 617 (sieve 613 (sieve 607 (sieve 601 (sieve 599 (sieve 593 (sieve 587 (sieve 577
    (sieve 571 (sieve 569 (sieve 563 (sieve 557 (sieve 547 (sieve 541 (sieve 523 (sieve 521
    (sieve 509 (sieve 503 (sieve 499 (sieve 491 (sieve 487 (sieve 479 (sieve 467 (sieve 463
    (sieve 461 (sieve 457 (sieve 449 (sieve 443 (sieve 439 (sieve 433 (sieve 431 (sieve 421
    (sieve 419 (sieve 409 (sieve 401 (sieve 397 (sieve 389 (sieve 383 (sieve 379 (sieve 373
    (sieve 367 (sieve 359 (sieve 353 (sieve 349 (sieve 347 (sieve 337 (sieve 331 (sieve 317
    (sieve 313 (sieve 311 (sieve 307 (sieve 293 (sieve 283 (sieve 281 (sieve 277 (sieve 271
    (sieve 269 (sieve 263 (sieve 257 (sieve 251 (sieve 241 (sieve 239 (sieve 233 (sieve 229
    (sieve 227 (sieve 223 (sieve 211 (sieve 199 (sieve 197 (sieve 193 (sieve 191 (sieve 181
    (sieve 179 (sieve 173 (sieve 167 (sieve 163 (sieve 157 (sieve 151 (sieve 149 (sieve 139
    (sieve 137 (sieve 131 (sieve 127 (sieve 113 (sieve 109 (sieve 107 (sieve 103 (sieve 101
    (sieve 97 (sieve 89 (sieve 83 (sieve 79 (sieve 73 (sieve 71 (sieve 67 (sieve 61
    (sieve 59 (sieve 53 (sieve 47 (sieve 43 (sieve 41 (sieve 37 (sieve 31 (sieve 29
    (sieve 23 (sieve 19 (sieve 17 (sieve 13 (sieve 11 (sieve 7 (sieve 5 (sieve 3
    (sieve 2 id)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def primes : List ℕ := [883,881,877,863,859,857,853,839,829,827,823,821,811,809,797,787,
    773,769,761,757,751,743,739,733,727,719,709,701,691,683,677,673,
    661,659,653,647,643,641,631,619,617,613,607,601,599,593,587,577,
    571,569,563,557,547,541,523,521,509,503,499,491,487,479,467,463,
    461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,
    367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,
    269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,
    179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,
    97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,
    23,19,17,13,11,7,5,3,2]

def phi (l : List ℕ) : ℕ → ℕ := l.foldr sieve id

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
lemma run_eq : run = phi primes := by
  simp only [run,phi,primes,List.foldr_cons,List.foldr_nil]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
lemma primes_eq :
    primes = ((List.range 887).filter (fun j => decide (2 ≤ j ∧ j.minFac = j))).reverse := by
  decide +kernel

lemma prime_mem (j : ℕ) : j ∈ primes ↔ j<887 ∧ j.Prime := by
  rw [primes_eq]
  simp only [List.mem_reverse,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact and_congr_right fun _ =>
    ⟨fun h => h.2 ▸ Nat.minFac_prime (n:=j) (by omega),fun h => ⟨h.two_le,h.minFac_eq⟩⟩

lemma primes_order : primes.Pairwise (· > ·) := by
  rw [primes_eq,List.pairwise_reverse]
  exact List.pairwise_lt_range.filter _

def remain (l : List ℕ) (n : ℕ) :=
  (Icc 1 n).filter fun x => ∀ p ∈ l, ¬p ∣ x

lemma in_remain {l : List ℕ} {n x : ℕ} :
    x ∈ remain l n ↔ (1 ≤ x ∧ x ≤ n) ∧ ∀ p ∈ l, ¬p ∣ x := by
  simp only [remain,mem_filter,mem_Icc]

/-- Removing p from the surviving integers removes a copy of the
previous survivors in the interval up to n/p. -/
lemma remove_prime {p n : ℕ} {l : List ℕ} (hp : p.Prime)
    (hl : ∀ q ∈ l, q.Prime ∧ q < p) :
    (remain (p::l) n).card = (remain l n).card - (remain l (n/p)).card := by
  have split : remain (p::l) n = (remain l n).filter fun x => ¬p ∣ x := by
    ext x
    simp only [mem_filter,in_remain,List.forall_mem_cons]
    tauto
  have bij : (remain l (n/p)).card =
      ((remain l n).filter fun x => p ∣ x).card := by
    apply card_bij (fun x _ => x*p)
    · intro x hx
      obtain ⟨⟨a,b⟩,c⟩ := in_remain.mp hx
      refine mem_filter.mpr ⟨in_remain.mpr ⟨⟨Nat.mul_pos a hp.pos,
        (Nat.le_div_iff_mul_le hp.pos).mp b⟩,?_⟩,dvd_mul_left p x⟩
      intro q hq h
      obtain ⟨pr,lt⟩ := hl q hq
      rcases pr.dvd_mul.mp h with e|e
      · exact c q hq e
      · rcases (Nat.dvd_prime hp).mp e with e|e
        · exact pr.ne_one e
        · omega
    · intro x _ y _ eq
      exact Nat.eq_of_mul_eq_mul_right hp.pos eq
    · intro y hy
      obtain ⟨hy,hpy⟩ := mem_filter.mp hy
      obtain ⟨⟨a,b⟩,c⟩ := in_remain.mp hy
      have e := Nat.div_mul_cancel hpy
      refine ⟨y/p, in_remain.mpr ⟨⟨?_,(Nat.le_div_iff_mul_le hp.pos).mpr (e.le.trans b)⟩,?_⟩,e⟩
      · exact Nat.div_pos (Nat.le_of_dvd a hpy) hp.pos
      · intro q hq h
        exact c q hq (dvd_trans h ⟨p,e.symm⟩)
  have add := card_filter_add_card_filter_not (s:=remain l n) (fun x => p ∣ x)
  rw [split,bij]
  omega

lemma correct (l : List ℕ) (ord : l.Pairwise (· > ·)) (pr : ∀ p ∈ l, p.Prime)
    (low : ∀ p ∈ l, ∀ q : ℕ, q.Prime → q < p → q ∈ l) (n : ℕ) :
    phi l n = (remain l n).card := by
  induction l generalizing n with
  | nil => simp [phi,remain,Nat.card_Icc]
  | cons p l ih =>
    obtain ⟨gt,ord'⟩ := List.pairwise_cons.mp ord
    have hp := pr p (by simp)
    have pr' : ∀ q ∈ l, q.Prime := fun q hq => pr q (List.mem_cons_of_mem _ hq)
    have low' : ∀ q ∈ l, ∀ r : ℕ, r.Prime → r < q → r ∈ l := by
      intro q hq r hr hrq
      have e := low q (List.mem_cons_of_mem _ hq) r hr hrq
      exact (List.mem_cons.mp e).resolve_left (ne_of_lt (lt_trans hrq (gt q hq)))
    change sieve p (phi l) n = _
    unfold sieve
    split
    next small =>
      have eq : remain (p::l) n = Icc 1 (min n 1) := by
        ext x
        rw [in_remain,mem_Icc]
        constructor
        · rintro ⟨⟨a,b⟩,c⟩
          by_cases e : x=1
          · omega
          have m := Nat.minFac_prime e
          have j := Nat.minFac_le (show 0 < x by omega)
          exact False.elim (c x.minFac (low p (by simp) _ m (by omega)) (Nat.minFac_dvd x))
        · rintro ⟨a,b⟩
          have : x=1 := by omega
          subst x
          exact ⟨by omega,fun q hq => (pr q hq).not_dvd_one⟩
      rw [eq,Nat.card_Icc]
      omega
    next =>
      rw [ih ord' pr' low',ih ord' pr' low',
        remove_prime hp (fun q hq => ⟨pr' q hq,gt q hq⟩)]

def rank (n : ℕ) : ℕ := run n - 1 + (primes.filter (· ≤ n)).length

lemma rank_eq {n : ℕ} (hn : 1 ≤ n) (ht : n < 887^2) :
    rank n = Nat.primeCounting n := by
  have c := correct primes primes_order (fun p h => ((prime_mem p).mp h).2)
    (fun p h q hq lt => (prime_mem q).mpr ⟨lt.trans ((prime_mem p).mp h).1,hq⟩) n
  let P := (range (n+1)).filter Nat.Prime
  let S := (primes.filter (· ≤ n)).toFinset
  have p_mem {x : ℕ} : x ∈ P ↔ x ≤ n ∧ x.Prime := by
    simp only [P,mem_filter,mem_range,Nat.lt_succ_iff]
  have s_mem {x : ℕ} : x ∈ S ↔ (x < 887 ∧ x.Prime) ∧ x ≤ n := by
    simp only [S,List.mem_toFinset,List.mem_filter,prime_mem,decide_eq_true_eq]
  have sub : S ⊆ P := fun x hx => p_mem.mpr ⟨(s_mem.mp hx).2,(s_mem.mp hx).1.2⟩
  have eq : remain primes n = insert 1 (P \ S) := by
    ext x
    rw [in_remain,mem_insert,mem_sdiff,p_mem,s_mem]
    constructor
    · rintro ⟨⟨lo,hi⟩,avoid⟩
      by_cases e : x=1
      · exact Or.inl e
      have large : 887 ≤ x.minFac := by
        by_contra! h
        exact avoid x.minFac ((prime_mem _).mpr ⟨h,Nat.minFac_prime e⟩) (Nat.minFac_dvd x)
      have xp : x.Prime := by
        by_contra np
        nlinarith [Nat.minFac_sq_le_self lo np]
      rw [xp.minFac_eq] at large
      exact Or.inr ⟨⟨hi,xp⟩,fun h => (not_lt.mpr large) h.1.1⟩
    · rintro (rfl|⟨⟨hi,xp⟩,notSmall⟩)
      · exact ⟨⟨le_rfl,hn⟩,fun p h => ((prime_mem p).mp h).2.not_dvd_one⟩
      · refine ⟨⟨xp.pos,hi⟩,?_⟩
        intro p hpd d
        have h := (prime_mem p).mp hpd
        rcases (Nat.dvd_prime xp).mp d with he|he
        · exact h.2.ne_one he
        · subst p
          exact notSmall ⟨h,hi⟩
  have one : 1 ∉ P \ S := fun h => Nat.not_prime_one (p_mem.mp (mem_sdiff.mp h).1).2
  have card : S.card = (primes.filter (· ≤ n)).length :=
    List.toFinset_card_of_nodup (primes_order.nodup.filter _)
  have pc : Nat.primeCounting n = P.card := Nat.count_eq_card_filter_range _ _
  unfold rank
  rw [run_eq,c,eq,card_insert_of_notMem one,← card,pc,Nat.add_sub_cancel]
  exact card_sdiff_add_card_eq_card sub

lemma index {n i : ℕ} (hp : n.Prime) (ht : n < 887^2) (hi : rank n = i) :
    pr i = n := by
  rw [rank_eq hp.pos ht] at hi
  subst i
  unfold pr Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ,if_pos hp,Nat.add_sub_cancel]
  exact Nat.nth_count hp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at1 : pr 1 = 2 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at2 : pr 2 = 3 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at3 : pr 3 = 5 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at5 : pr 5 = 11 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at7 : pr 7 = 17 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at8 : pr 8 = 19 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at12 : pr 12 = 37 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at15 : pr 15 = 47 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at16 : pr 16 = 53 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at17 : pr 17 = 59 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at21 : pr 21 = 73 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at22 : pr 22 = 79 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at25 : pr 25 = 97 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at30 : pr 30 = 113 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at31 : pr 31 = 127 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at55 : pr 55 = 257 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at61 : pr 61 = 283 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at62 : pr 62 = 293 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at83 : pr 83 = 431 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at90 : pr 90 = 463 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at91 : pr 91 = 467 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at169 : pr 169 = 1009 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at177 : pr 177 = 1051 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at178 : pr 178 = 1061 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at206 : pr 206 = 1277 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at207 : pr 207 = 1279 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at216 : pr 216 = 1321 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at217 : pr 217 = 1327 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at384 : pr 384 = 2657 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at395 : pr 395 = 2711 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at396 : pr 396 = 2713 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at953 : pr 953 = 7523 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at965 : pr 965 = 7591 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at966 : pr 966 = 7603 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at1615 : pr 1615 = 13679 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at1628 : pr 1628 = 13759 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at1629 : pr 1629 = 13763 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at2192 : pr 2192 = 19373 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at2197 : pr 2197 = 19403 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at2206 : pr 2206 = 19457 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at2207 : pr 2207 = 19463 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at2212 : pr 2212 = 19489 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at2213 : pr 2213 = 19501 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at3023 : pr 3023 = 27733 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at3024 : pr 3024 = 27737 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at3040 : pr 3040 = 27827 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at3041 : pr 3041 = 27847 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at10709 : pr 10709 = 113051 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at10727 : pr 10727 = 113173 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at10728 : pr 10728 = 113177 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at10935 : pr 10935 = 115757 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at10954 : pr 10954 = 115879 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at10955 : pr 10955 = 115883 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at29508 : pr 29508 = 344153 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at29509 : pr 29509 = 344161 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at29529 : pr 29529 = 344293 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at29530 : pr 29530 = 344321 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at62735 : pr 62735 = 783641 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at62736 : pr 62736 = 783647 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at62758 : pr 62758 = 783803 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
lemma at62759 : pr 62759 = 783829 := by
  exact index (by norm_num) (by decide) (by decide +kernel)

lemma witness {n m p q r : ℕ} (hm : 1 ≤ m ∧ m ≤ 62736)
    (ep : pr m=p) (eq : pr (m+n)=q) (er : pr (m+n+1)=r)
    (cmp : q^m < p^(m+1) ∧ p^(m+1) ≤ r^m) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 62736 ∧
      pr (i+n)^i < pr i^(i+1) ∧ pr i^(i+1) ≤ pr (i+n+1)^i := by
  refine ⟨m,hm.1,hm.2,?_⟩
  rw [ep,eq,er]
  exact cmp

end Window246810

set_option maxHeartbeats 3000000 in
open Window246810 in
theorem OMA.solution : OMA.R_oeis_a246810_c2_R2.H2 := by
  intro n lo hi
  interval_cases n
  · exact witness (m:=1) (by decide) at1 at2 at3 (by decide +kernel)
  · exact witness (m:=5) (by decide) at5 at7 at8 (by decide +kernel)
  · exact witness (m:=12) (by decide) at12 at15 at16 (by decide +kernel)
  · exact witness (m:=17) (by decide) at17 at21 at22 (by decide +kernel)
  · exact witness (m:=25) (by decide) at25 at30 at31 (by decide +kernel)
  · exact witness (m:=55) (by decide) at55 at61 at62 (by decide +kernel)
  · exact witness (m:=83) (by decide) at83 at90 at91 (by decide +kernel)
  · exact witness (m:=169) (by decide) at169 at177 at178 (by decide +kernel)
  · exact witness (m:=207) (by decide) at207 at216 at217 (by decide +kernel)
  · exact witness (m:=206) (by decide) at206 at216 at217 (by decide +kernel)
  · exact witness (m:=384) (by decide) at384 at395 at396 (by decide +kernel)
  · exact witness (m:=953) (by decide) at953 at965 at966 (by decide +kernel)
  · exact witness (m:=1615) (by decide) at1615 at1628 at1629 (by decide +kernel)
  · exact witness (m:=2192) (by decide) at2192 at2206 at2207 (by decide +kernel)
  · exact witness (m:=2197) (by decide) at2197 at2212 at2213 (by decide +kernel)
  · exact witness (m:=3024) (by decide) at3024 at3040 at3041 (by decide +kernel)
  · exact witness (m:=3023) (by decide) at3023 at3040 at3041 (by decide +kernel)
  · exact witness (m:=10709) (by decide) at10709 at10727 at10728 (by decide +kernel)
  · exact witness (m:=10935) (by decide) at10935 at10954 at10955 (by decide +kernel)
  · exact witness (m:=29509) (by decide) at29509 at29529 at29530 (by decide +kernel)
  · exact witness (m:=29508) (by decide) at29508 at29529 at29530 (by decide +kernel)
  · exact witness (m:=62736) (by decide) at62736 at62758 at62759 (by decide +kernel)
  · exact witness (m:=62735) (by decide) at62735 at62758 at62759 (by decide +kernel)
