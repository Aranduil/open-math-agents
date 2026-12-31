import OMAReductions.R_OeisA280864_conjecture_R1_H2_R2
import Mathlib

/-!
# Counting missing doubles in short prime intervals

Source: https://oeis.org/A280864 and its Type II primes A280745.
For P the primes in [x,q), let M count absent positive doubles below 2q.
If no two-hole witness occurs, and each large prime double is in the
first pair of multiples of that prime, then M ≥ |P| + |B|, where B
counts bare debuts in P. A bare debut consumes an additional double
outside P. The argument charges different additional doubles even when
the locations of the debuts are unknown.

The three assumptions below are open. The counting result does not
assume that the sequence is a permutation.
-/

namespace OMA.R_OeisA280864_conjecture_R1_H2_R2_H1_R1

open OeisA280864 Finset
open scoped Classical

/-- A cluster can have extra missing doubles, but fewer than half its size. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, FollowsRule a → ∀ L : ℕ, ∃ n ≥ L, ∃ x q : ℕ,
    L < x ∧ x < q ∧ q < 2*x ∧ q.Prime ∧
    (∀ p ∈ (Ico x q).filter Nat.Prime, ∀ j < n, ¬ p ∣ a j) ∧
    4 ≤ ((Ico x q).filter Nat.Prime).card ∧
    2 * ((Ioo 0 q).filter (fun t => UnusedBefore a n (2*t))).card + 1 <
      3 * ((Ico x q).filter Nat.Prime).card

/-- Eventually one of each two consecutive primes debuts as a value. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, FollowsRule a → ∃ K : ℕ, ∀ p q : ℕ, K < p → p < q →
    p.Prime → q.Prime → (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
      (∃ i, a i = p ∧ ∀ j < i, ¬ p ∣ a j) ∨
      (∃ i, a i = q ∧ ∀ j < i, ¬ q ∣ a j)

/-- For large primes the double occurs in the first pair of multiples. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, FollowsRule a → ∃ K : ℕ, ∀ p : ℕ, K < p → p.Prime →
    ∀ i : ℕ, a i = 2*p → p ∣ a (i-1) ∨ ∀ j < i, ¬ p ∣ a j

variable {a : ℕ → ℕ} {n p q : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396747
-- Credit: @MonMothma1ABY (bare_next, private in the parent)
private theorem bare_next (ha : FollowsRule a) (hp : p.Prime) (h₂ : 2 < p)
    (hf : ∀ i < n, ¬ p ∣ a i) (he : a n = p) : a (n+1) = 2*p := by
  have hn : 1 ≤ n := by
    by_contra! hz
    have : n = 0 := by omega
    rw [this,ha.1] at he
    omega
  have hg := ha.2.2 (n+1) (by omega)
  have hno : p ∉ (a (n-1)).primeFactors :=
    fun e => hf _ (by omega) (Nat.dvd_of_mem_primeFactors e)
  have hel : Eligible (a (n+1-2)) (a (n+1-1)) (2*p) := by
    rw [Nat.add_sub_cancel,he,show n+1-2 = n-1 by omega]
    refine ⟨by omega,?_,?_⟩
    · intro r hr
      have hr' := (mem_sdiff.mp hr).1
      rw [hp.primeFactors,mem_singleton] at hr'
      rw [hr']; exact dvd_mul_left _ _
    · intro r hr
      obtain ⟨hr',hs⟩ := mem_inter.mp hr
      rw [hp.primeFactors,mem_singleton] at hr'
      exact (hno (hr' ▸ hs)).elim
  have hu : UnusedBefore a (n+1) (2*p) := by
    intro i hi e
    rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with ht|rfl
    · exact hf i ht (by rw [e]; exact dvd_mul_left _ _)
    · omega
  have hle := hg.2.2 _ hel hu
  have hpd : p ∣ a (n+1) := by
    apply hg.1.2.1
    rw [Nat.add_sub_cancel,he,show n+1-2 = n-1 by omega]
    exact mem_sdiff.mpr ⟨by simp [hp.primeFactors],hno⟩
  have hne : a (n+1) ≠ p :=
    fun h => hg.2.1 n (by omega) (he.trans h.symm)
  have hpos := hg.1.1
  obtain ⟨k,hk⟩ := hpd
  have hk' : 2 ≤ k := by
    by_contra! ht
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · rw [mul_zero] at hk; omega
    · rw [mul_one] at hk; omega
  exact le_antisymm hle (by rw [hk,mul_comm 2 p]; exact Nat.mul_le_mul_left _ hk')

/-- Swap a larger new prime for a smaller unused one in the very first
multiple, without having to identify its cofactor. -/
lemma no_larger (ha : FollowsRule a) (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (hf : ∀ i < n, ¬ p ∣ a i) : ∀ i < n, ¬ q ∣ a i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hd
    have hi2 : 2 ≤ i := by
      have h2 := hp.two_le
      by_contra! h
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · rw [ha.1] at hd
        exact hq.not_dvd_one hd
      · rw [ha.2.1] at hd
        have := Nat.le_of_dvd (by decide : 0 < 2) hd
        omega
    have g := ha.2.2 i hi2
    obtain ⟨b,hb⟩ := hd
    have bpos : 0 < b := Nat.pos_of_ne_zero (by
      intro e
      have := g.1.1
      rw [hb,e,mul_zero] at this
      omega)
    have aux (r : ℕ) (hr : r ∈ (a (i-1)).primeFactors) : r ≠ q := by
      rintro rfl
      exact ih _ (by omega) (by omega) (Nat.dvd_of_mem_primeFactors hr)
    have hel : Eligible (a (i-2)) (a (i-1)) (p*b) := by
      refine ⟨Nat.mul_pos hp.pos bpos,?_,?_⟩
      · intro r hr
        have hs := (mem_sdiff.mp hr).1
        have rp := Nat.prime_of_mem_primeFactors hs
        have h := g.1.2.1 _ hr
        rw [hb] at h
        exact dvd_mul_of_dvd_right ((rp.dvd_mul.mp h).resolve_left
          (fun e => aux r hs ((Nat.prime_dvd_prime_iff_eq rp hq).mp e))) _
      · intro r hr h
        have hs := (mem_inter.mp hr).1
        have rp := Nat.prime_of_mem_primeFactors hs
        rcases rp.dvd_mul.mp h with e|e
        · have eq := (Nat.prime_dvd_prime_iff_eq rp hp).mp e
          exact hf (i-1) (by omega) (eq ▸ Nat.dvd_of_mem_primeFactors hs)
        · exact g.1.2.2 _ hr (by rw [hb]; exact dvd_mul_of_dvd_right e _)
    have hle := g.2.2 _ hel (fun j hj e => hf j (by omega)
      (by rw [e]; exact dvd_mul_right _ _))
    rw [hb] at hle
    exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right lt bpos)) hle

/-- Immediately after p,2p every smaller double except 2p is eligible
up through 2q, provided q < 2p. -/
lemma next_even (ha : FollowsRule a) (hp : p.Prime) (hq : q.Prime)
    (h2 : 2 < p) (lt : p < q) (hwin : q < 2*p)
    (he : a n = p) (hf : ∀ j < n, ¬ p ∣ a j) :
    ∃ t : ℕ, 0 < t ∧ t ≤ q ∧ t ≠ p ∧ a (n+2) = 2*t ∧
      ∀ s, 0 < s → s < t → s ≠ p → ∃ j < n, a j = 2*s := by
  have hn := bare_next ha hp h2 hf he
  have g := ha.2.2 (n+2) (by omega)
  unfold GreedyAt at g
  rw [show n+2-2=n by omega, show n+2-1=n+1 by omega,he,hn] at g
  have pf : (2*p).primeFactors = {2,p} := by
    rw [Nat.primeFactors_mul (by decide) hp.ne_zero,Nat.prime_two.primeFactors,
      hp.primeFactors]
    ext i; simp
  have req : requiredFactors p (2*p) = {2} := by
    rw [requiredFactors,pf,hp.primeFactors]
    ext r
    simp only [mem_sdiff,mem_insert,mem_singleton]
    omega
  have el (s : ℕ) (hs : 0 < s) (hsq : s ≤ q) (hne : s ≠ p) :
      Eligible p (2*p) (2*s) := by
    refine ⟨by omega,?_,?_⟩
    · rw [req]
      intro r hr
      rw [mem_singleton.mp hr]
      exact dvd_mul_right _ _
    · intro r hr h
      have hrp := (mem_inter.mp hr).2
      rw [hp.primeFactors,mem_singleton] at hrp
      subst r
      rcases hp.dvd_mul.mp h with h|h
      · have := Nat.le_of_dvd (by decide : 0 < 2) h
        omega
      exact hne (Nat.eq_of_dvd_of_lt_two_mul hs.ne' h (by omega))
  have hd := g.1.2.1 2 (by simp [req])
  obtain ⟨t,ht⟩ := hd
  have hpos := g.1.1
  have hnq : UnusedBefore a (n+2) (2*q) := by
    intro j hj e
    by_cases h : j < n
    · exact no_larger ha hp hq lt hf j h (by rw [e]; exact dvd_mul_left _ _)
    rcases (show j = n ∨ j = n+1 by omega) with rfl|rfl <;> omega
  have upper := g.2.2 _ (el q hq.pos le_rfl lt.ne') hnq
  have ne := ne_of_lt_of_followsRule ha (show n+1 < n+2 by omega)
  refine ⟨t,by omega,by omega,by omega,ht,?_⟩
  intro s hs hst hne
  by_contra! absent
  have hu : UnusedBefore a (n+2) (2*s) := by
    intro j hj e
    by_cases h : j < n
    · exact absent j h e
    rcases (show j = n ∨ j = n+1 by omega) with rfl|rfl
    · have hdiv : 2 ∣ p := by rw [← he,e]; exact dvd_mul_right _ _
      exact (by omega : (2:ℕ) ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdiv)
    · omega
  have := g.2.2 _ (el s hs (by omega) hne) hu
  omega

/-- Every bare debut either yields the desired prefix or consumes an
extra missing double whose half is not a prime of the window. -/
lemma charge (ha : FollowsRule a) (hp : p.Prime) (hq : q.Prime)
    (h2 : 2 < p) (lt : p < q) (hwin : q < 2*p)
    (he : a n = p) (hf : ∀ j < n, ¬ p ∣ a j)
    (P : Finset ℕ)
    (pr : ∀ r ∈ P, r.Prime ∧ 2 < r)
    (fast : ∀ r ∈ P, ∀ i : ℕ, a i = 2*r → r ∣ a (i-1) ∨ ∀ j < i, ¬ r ∣ a j)
    (no : ∀ u v : ℕ, 0 < u → u < v →
      UnusedBefore a n u → UnusedBefore a n v →
      UnusedBefore a n (2*u) → UnusedBefore a n (2*v) →
      (∀ s, 0 < s → s < v → s ≠ u → ∃ j < n, a j = 2*s) → False) :
    ∃ t, 0 < t ∧ t < q ∧ t ∉ P ∧ a (n+2) = 2*t := by
  obtain ⟨t,ht,htq,htp,eq,cov⟩ := next_even ha hp hq h2 lt hwin he hf
  have hu : UnusedBefore a n (2*t) := by
    intro j hj h
    exact ne_of_lt_of_followsRule ha (show j < n+2 by omega) (h.trans eq.symm)
  have notfresh (ht' : t.Prime) (fresh : ∀ j < n, ¬ t ∣ a j) : False := by
    rcases lt_or_gt_of_ne htp with hlt|hlt
    · exact no_larger ha ht' hp hlt (n := n+1) (by
        intro j hj h
        rcases lt_or_eq_of_le (show j ≤ n by omega) with le|rfl
        · exact fresh _ le h
        rw [he] at h
        exact hlt.ne ((Nat.prime_dvd_prime_iff_eq ht' hp).mp h)) n (by omega) (by rw [he])
    have up : UnusedBefore a n p := fun j hj e => hf j hj (by rw [e])
    have udp : UnusedBefore a n (2*p) := fun j hj e =>
      hf j hj (by rw [e]; exact dvd_mul_left _ _)
    exact no p t hp.pos hlt up (fun j hj e => fresh j hj (by rw [e])) udp hu cov
  have neq : t ≠ q := by
    rintro rfl
    exact notfresh hq (no_larger ha hp hq lt hf)
  refine ⟨t,ht,lt_of_le_of_ne htq neq,?_,eq⟩
  intro hmem
  obtain ⟨ht',gt⟩ := pr t hmem
  rcases fast t hmem _ eq with prev|fr
  · rw [show n+2-1=n+1 by omega,bare_next ha hp h2 hf he] at prev
    rcases ht'.dvd_mul.mp prev with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    exact htp ((Nat.prime_dvd_prime_iff_eq ht' hp).mp h)
  · exact notfresh ht' (fun j hj => fr j (by omega))

/-- Send a non-bare prime to its immediate prime successor. There is
at most one unmatched endpoint at the right edge. -/
lemma pairing {x : ℕ} (P B : Finset ℕ) (hq : q.Prime)
    (hP : P = (Ico x q).filter Nat.Prime) (sub : B ⊆ P)
    (alt : ∀ p ∈ P, ∀ r : ℕ, p < r → r < q → r.Prime →
      (∀ s : ℕ, p < s → s < r → ¬ s.Prime) → p ∈ B ∨ r ∈ B) :
    P.card ≤ 2*B.card+1 := by
  have aux (p : ℕ) (hp : p ∈ P \ B) :
      ∃ r ∈ insert q B, p < r ∧ ∀ s : ℕ, p < s → s < r → ¬ s.Prime := by
    obtain ⟨h,nob⟩ := mem_sdiff.mp hp
    have pwin := (mem_Ico.mp (mem_filter.mp (hP ▸ h :
      p ∈ (Ico x q).filter Nat.Prime)).1).2
    have ex : ∃ r, p < r ∧ r.Prime := ⟨q,pwin,hq⟩
    obtain ⟨lt,prime⟩ := Nat.find_spec ex
    have le : Nat.find ex ≤ q := Nat.find_min' ex ⟨pwin,hq⟩
    have gap : ∀ s : ℕ, p < s → s < Nat.find ex → ¬ s.Prime :=
      fun s ps sr hs => Nat.find_min ex sr ⟨ps,hs⟩
    refine ⟨Nat.find ex, mem_insert.mpr ?_,lt,gap⟩
    rcases lt_or_eq_of_le le with hlt|eq
    · exact Or.inr ((alt p h _ lt hlt prime gap).resolve_left nob)
    exact Or.inl eq
  choose! f hf using aux
  have mono (p : ℕ) (hp : p ∈ P \ B) (r : ℕ) (hr : r ∈ P \ B) (lt : p < r) :
      f p < f r := by
    have h := (mem_sdiff.mp hr).1
    rw [hP] at h
    exact lt_of_le_of_lt (le_of_not_gt fun e =>
      (hf p hp).2.2 r lt e (mem_filter.mp h).2) (hf r hr).2.1
  have c : (P \ B).card ≤ (insert q B).card := by
    apply card_le_card_of_injOn f (fun i hi => (hf i hi).1)
    intro i hi j hj e
    exact le_antisymm (le_of_not_gt fun h => (mono j hj i hi h).ne e.symm)
      (le_of_not_gt fun h => (mono i hi j hj h).ne e)
  have := card_sdiff_add_card_eq_card sub
  have := card_insert_le q B
  omega

/-- A finite counting inequality independent of the prime-pair assumption.
Here M is any upper bound on the set of missing halves below q, and B
may be any subfamily of bare debuts. -/
theorem count_charges (ha : FollowsRule a) (hq : q.Prime)
    (P B M : Finset ℕ) (sub : B ⊆ P)
    (win : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p < q ∧ q < 2*p)
    (fresh : ∀ p ∈ P, ∀ j < n, ¬ p ∣ a j)
    (bare : ∀ p ∈ B, ∃ i, a i = p ∧ ∀ j < i, ¬ p ∣ a j)
    (missing : ∀ t, 0 < t → t < q → UnusedBefore a n (2*t) → t ∈ M)
    (fast : ∀ r ∈ P, ∀ i : ℕ, a i = 2*r → r ∣ a (i-1) ∨ ∀ j < i, ¬ r ∣ a j)
    (no : ∀ i ≥ n, ∀ u v : ℕ, 0 < u → u < v →
      UnusedBefore a i u → UnusedBefore a i v →
      UnusedBefore a i (2*u) → UnusedBefore a i (2*v) →
      (∀ s, 0 < s → s < v → s ≠ u → ∃ j < i, a j = 2*s) → False) :
    P.card+B.card ≤ M.card := by
  have inc : P ⊆ M := by
    intro p hp
    obtain ⟨pr,_,lt,_⟩ := win p hp
    exact missing p pr.pos lt (fun j hj e =>
      fresh p hp j hj (by rw [e]; exact dvd_mul_left _ _))
  have aux (p : ℕ) (h : p ∈ B) :
      ∃ t ∈ M \ P, ∃ i, a i = p ∧ a (i+2) = 2*t := by
    have hp := sub h
    obtain ⟨pr,two,lt,hwin⟩ := win p hp
    obtain ⟨i,he,hf⟩ := bare p h
    have le : n ≤ i := le_of_not_gt fun e => fresh p hp _ e (by rw [he])
    obtain ⟨t,ht,hq',hout,eq⟩ := charge ha pr hq two lt hwin he hf P
      (fun r hr => ⟨(win r hr).1,(win r hr).2.1⟩) fast (no i le)
    have m := missing t ht hq' (fun j hj e =>
      ne_of_lt_of_followsRule ha (show j < i+2 by omega) (e.trans eq.symm))
    exact ⟨t,mem_sdiff.mpr ⟨m,hout⟩,i,he,eq⟩
  choose! f hf using aux
  have c : B.card ≤ (M \ P).card := by
    apply card_le_card_of_injOn f (fun p h => (hf p h).1)
    intro u hu v hv e
    obtain ⟨i,hi,eq⟩ := (hf u hu).2
    obtain ⟨j,hj,eq'⟩ := (hf v hv).2
    rw [e] at eq
    have ij := followsRule_injective ha (eq.trans eq'.symm)
    rw [show i = j by omega,hj] at hi
    exact hi.symm
  have := card_sdiff_add_card_eq_card inc
  omega

theorem main : H1 → H2 → H3 → OMA.R_OeisA280864_conjecture_R1_H2_R2.H1 := by
  intro clusters pairs doubles a ha N
  obtain ⟨K,hK⟩ := pairs a ha
  obtain ⟨D,hD⟩ := doubles a ha
  obtain ⟨n,hn,x,q,hx,_,w,hq,fr,_,scarce⟩ := clusters a ha (N+K+D+2)
  let P := (Ico x q).filter Nat.Prime
  let B := P.filter fun p => ∃ i, a i = p ∧ ∀ j < i, ¬ p ∣ a j
  let M := (Ioo 0 q).filter fun t => UnusedBefore a n (2*t)
  have hP (p : ℕ) (h : p ∈ P) : p.Prime ∧ x ≤ p ∧ p < q :=
    ⟨(mem_filter.mp h).2,mem_Ico.mp (mem_filter.mp h).1⟩
  have sub : B ⊆ P := filter_subset _ _
  have alt : P.card ≤ 2*B.card+1 := by
    apply pairing P B hq rfl sub
    intro p hp r lt hi pr gap
    obtain ⟨pp,px,_⟩ := hP p hp
    rcases hK p r (by omega) lt pp pr gap with h|h
    · exact Or.inl (mem_filter.mpr ⟨hp,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Ico.mpr ⟨by omega,hi⟩,pr⟩,h⟩)
  by_contra fail
  have bound : P.card + B.card ≤ M.card := by
    refine count_charges ha hq P B M sub ?_ fr (fun p h => (mem_filter.mp h).2)
      (fun t ht lt hu => mem_filter.mpr ⟨mem_Ioo.mpr ⟨ht,lt⟩,hu⟩) ?_ ?_
    · intro p h
      obtain ⟨pp,px,lt⟩ := hP p h
      exact ⟨pp,by omega,lt,by omega⟩
    · intro r h
      obtain ⟨pr,rx,_⟩ := hP r h
      exact hD r (by omega) pr
    · intro i hi u v pos lt u1 u2 u3 u4 cov
      exact fail ⟨i,by omega,u,v,pos,lt,u1,u2,u3,u4,cov⟩
  change 2*M.card+1 < 3*P.card at scarce
  omega

end OMA.R_OeisA280864_conjecture_R1_H2_R2_H1_R1
