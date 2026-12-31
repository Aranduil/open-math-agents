import OMAReductions.R_mo_282159_R1

-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/282159
-- Based on @ordinarybob's reduction #141139. The block witness idea for
-- odd offsets was proposed by @Genovia35 in the desk notes of R1.H2.
namespace OMA.R_mo_282159_R1_H2_R3

open OMA.R_mo_282159_R1 (dyadic_block)

/- Write x for the member of {w,w+d} divisible by twice the two-part q
of d at time q, and y for the other one. Thus i x(i+1) = x(i)(i+y(i)).
An aligned block ending at s+B needs a numerator divisible by B.
The block lemma transfers the full order of any such numerator to the
endpoint. In a block of length 2B use a witness j in its first half.

The new point is that if B divides x(j), no second hypothesis is needed.
While the next scale is missed, the clipped orders of the numerators
starting at j follow those at 0,1,... modulo B. Every prefix dominates
the corresponding denominator sum, maintaining divisibility by B.
The full period totals are equal, so x(j+B) agrees with x(j) modulo 2B.
This forces a hit at j+B. The unconditional finite_window theorem
extracts a bound depending on x(q). H1 and H2 are still open. -/

/-- Odd offsets. Only the case of a missed lift in the first half remains. -/
def H1 : Prop :=
  ∀ (d g k s : ℕ) (x y : ℕ → ℕ),
    g = 0 → g+2 ≤ k → 2^g ∣ d → ¬2^(g+1) ∣ d → 2^(k+1) ∣ s →
    ((∀ i, y i = x i+d) ∨ (∀ i, x i = y i+d)) →
    (∀ i, s+2^g ≤ i → i < s+2^(k+1) → 0 < x i ∧
      2^(g+1) ∣ x i ∧ (∀ r : ℕ, 2^r ∣ i → 2^(r+1) ∣ x i) ∧
      i*x (i+1) = x i*(i+y i)) →
    (∃ j, s+2^g ≤ j ∧ j < s+2^k ∧ 2^k ∣ j+y j) →
    (∀ j, s+2^g ≤ j → j < s+2^k → 2^k ∣ j+y j →
      ¬2^k ∣ x j ∧ ¬2^(k+1) ∣ j+y j) →
    ∃ i, s+2^k ≤ i ∧ i < s+2^(k+1) ∧ 2^(k+1) ∣ i+y i

/-- Even offsets. Here the base grid has spacing greater than one. -/
def H2 : Prop :=
  ∀ (d g k s : ℕ) (x y : ℕ → ℕ),
    0 < g → g+2 ≤ k → 2^g ∣ d → ¬2^(g+1) ∣ d → 2^(k+1) ∣ s →
    ((∀ i, y i = x i+d) ∨ (∀ i, x i = y i+d)) →
    (∀ i, s+2^g ≤ i → i < s+2^(k+1) → 0 < x i ∧
      2^(g+1) ∣ x i ∧ (∀ r : ℕ, 2^r ∣ i → 2^(r+1) ∣ x i) ∧
      i*x (i+1) = x i*(i+y i)) →
    (∃ j, s+2^g ≤ j ∧ j < s+2^k ∧ 2^k ∣ j+y j) →
    (∀ j, s+2^g ≤ j → j < s+2^k → 2^k ∣ j+y j →
      ¬2^k ∣ x j ∧ ¬2^(k+1) ∣ j+y j) →
    ∃ i, s+2^k ≤ i ∧ i < s+2^(k+1) ∧ 2^(k+1) ∣ i+y i

lemma weaken {u v z : ℕ} (h : u ≤ v) (d : 2^v ∣ z) : 2^u ∣ z :=
  dvd_trans (pow_dvd_pow 2 h) d

lemma cancel {k a j z : ℕ} (hj : 0 < j) (hj' : ¬2^(k+1) ∣ j)
    (h : 2^(k+a) ∣ j*z) : 2^a ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hj.ne'] at hj'
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero hj.ne' hz),
    Nat.factorization_mul hj.ne' hz, Finsupp.add_apply] at h
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hz]
  omega

lemma advance {x y : ℕ → ℕ} {j k a b : ℕ} (hp : 0 < j) (hj : ¬2^(k+1) ∣ j)
    (step : j*x (j+1) = x j*(j+y j)) (hx : 2^(k+a) ∣ x j)
    (hy : 2^b ∣ j+y j) : 2^(b+a) ∣ x (j+1) := by
  apply cancel hp hj
  rw [step,show k+(b+a)=k+a+b by omega,pow_add 2 (k+a)]
  exact Nat.mul_dvd_mul hx hy

lemma gap_free {g m i : ℕ} (dm : 2^g ∣ m) (lo : m < i) (hi : i < m+2^g) :
    ¬2^g ∣ i := by
  intro d
  have := Nat.le_of_dvd (show 0 < i-m by omega) (Nat.dvd_sub d dm)
  omega

/-- Between consecutive multiples of the base power of two,
the divisibility of the distinguished coordinate cannot decrease. -/
lemma inside {N g m : ℕ} {x y : ℕ → ℕ}
    (law : ∀ i, 0 < i → i < N → i*x (i+1) = x i*(i+y i))
    (low : ∀ i, 2^g ≤ i → i < N → 2^g ∣ y i)
    (dm : 2^g ∣ m) (pos : 2^g ≤ m) (endp : m+2^g ≤ N)
    {a : ℕ} (initial : 2^a ∣ x (m+1)) : 2^a ∣ x (m+2^g) := by
  have spread (j : ℕ) (hj : m+1 ≤ j) : j ≤ m+2^g → 2^a ∣ x j := by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => initial
    | succ i hi ih =>
      intro bound
      have hp : 0 < i := by omega
      obtain ⟨e,u,hu,eq⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
      have di : 2^e ∣ i := ⟨u,eq⟩
      have eg : e < g := by
        by_contra! con
        exact gap_free dm (by omega) (by omega) (weaken con di)
      have nh : ¬2^(e+1) ∣ i := by
        rw [eq,pow_succ,Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^e)]
        exact fun d => (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr d)
      apply cancel hp nh
      rw [law i hp (by omega),add_comm e a,pow_add]
      exact Nat.mul_dvd_mul (ih (by omega)) (dvd_add di (weaken eg.le (low i (by omega) (by omega))))
  exact spread _ (by have : 0 < 2^g := by positivity
                     omega) le_rfl

lemma half_not {s k : ℕ} (ds : 2^(k+1) ∣ s) : ¬2^(k+1) ∣ s+2^k := by
  rw [← Nat.dvd_add_iff_right ds]
  exact Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega))

set_option maxHeartbeats 1200000 in
/-- A witness of height b can pay for b powers of two at the end of
the block. When it is in the left half, carry the entire surplus
through the midpoint. No independence of successive factors is used. -/
lemma block {N g : ℕ} {x y : ℕ → ℕ}
    (law : ∀ i, 0 < i → i < N → i*x (i+1) = x i*(i+y i))
    (low : ∀ i, 2^g ≤ i → i < N → 2^g ∣ y i)
    (hit : ∀ s k : ℕ, g < k → 2^k ∣ s → s+2^k ≤ N →
      ∃ j, s+2^g ≤ j ∧ j < s+2^k ∧ 2^k ∣ j+y j)
    (k : ℕ) (kg : g ≤ k) :
    ∀ s a : ℕ, 2^k ∣ s → s+2^k ≤ N → 2^(g+a) ∣ x (s+2^g) →
      2^(k+a) ∣ x (s+2^k) ∧
      ∀ j b : ℕ, s+2^g ≤ j → j < s+2^k → 2^b ∣ j+y j → 2^(b+a) ∣ x (s+2^k) := by
  induction k,kg using Nat.le_induction with
  | base =>
    intro s a _ _ h
    exact ⟨h,fun j _ lo hi => by omega⟩
  | succ k kg ih =>
    intro s a ds lim start
    have big : 2^g ≤ 2^k := Nat.pow_le_pow_right (by decide) kg
    have pos : 0 < 2^g := by positivity
    let m := s+2^k
    have cut : s+2^(k+1) = m+2^k := by unfold m;rw [pow_succ];omega
    have mg : 2^g ≤ m := by unfold m;omega
    have dl : 2^k ∣ s := weaken (by omega) ds
    have dr : 2^k ∣ m := dvd_add dl (dvd_refl _)
    have dm : 2^g ∣ m := weaken kg dr
    have left := ih s a dl (by omega) start
    have factor : 2^g ∣ m+y m := dvd_add dm (low m mg (by omega))
    have across (u b : ℕ) (atM : 2^(k+u) ∣ x m) (hm : 2^b ∣ m+y m) :
        2^(b+u) ∣ x (m+2^g) :=
      inside law low dm mg (by omega)
        (advance (by omega) (half_not ds) (law m (by omega) (by omega)) atM hm)
    have right := ih m a dr (by omega) (across a g left.1 factor)
    have carry : ∀ j b : ℕ, s+2^g ≤ j → j < s+2^(k+1) → 2^b ∣ j+y j →
        2^(b+a) ∣ x (s+2^(k+1)) := by
      intro j b lo hi wit
      rw [cut]
      by_cases small : b ≤ k
      · exact weaken (by omega) right.1
      by_cases lt : j < m
      · have arg : 2^(k+(b-k+a)) ∣ x m := by
          rw [show k+(b-k+a)=b+a by omega]
          exact left.2 j b lo lt wit
        have boost := (ih m (b-k+a) dr (by omega) (across _ g arg factor)).1
        exact weaken (by omega) boost
      by_cases eq : j = m
      · subst j
        have extra : 2^(g+(b-k+a)) ∣ x (m+2^g) :=
          weaken (by omega) (across a b left.1 wit)
        exact weaken (by omega) (ih m (b-k+a) dr (by omega) extra).1
      have out : m+2^g ≤ j := by
        by_contra! bad
        have dj : 2^g ∣ j := (Nat.dvd_add_iff_left (low j (by omega) (by omega))).mpr
          (weaken (by omega) wit)
        exact gap_free dm (by omega) bad dj
      exact right.2 j b out (by omega) wit
    obtain ⟨j,lo,hi,dj⟩ := hit s (k+1) (by omega) ds lim
    exact ⟨carry j _ lo hi dj,carry⟩

lemma exact_order {i : ℕ} (hi : 0 < i) :
    ∃ r : ℕ, 2^r ∣ i ∧ ¬ 2^(r+1) ∣ i := by
  obtain ⟨r,u,hu,eq⟩ := Nat.exists_eq_two_pow_mul_odd hi.ne'
  refine ⟨r,⟨u,eq⟩,?_⟩
  rw [eq,pow_succ,Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^r)]
  exact fun d => (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr d)

set_option maxHeartbeats 700000 in
/-- First possible loss. A window criterion up to the horizon implies
the stronger divisibility by a fixed multiple of the two-part of every index. -/
lemma strong {N g a : ℕ} {x y : ℕ → ℕ}
    (law : ∀ i, 0 < i → i < N → i*x (i+1) = x i*(i+y i))
    (orient : ∀ i, 2^(g+a) ∣ x i → 2^g ∣ y i ∧ ¬ 2^(g+1) ∣ y i)
    (start : 2^(g+a) ∣ x (2^g))
    (test : ∀ s k : ℕ, g < k → 2^k ∣ s → s+2^k ≤ N →
      (∀ i, s+2^g ≤ i → i < s+2^k →
        2^(g+a) ∣ x i ∧ ∀ r : ℕ, 2^r ∣ i → 2^(r+a) ∣ x i) →
      ∃ j, s+2^g ≤ j ∧ j < s+2^k ∧ 2^k ∣ j+y j)
    (n : ℕ) (nn : 2^g ≤ n) (lim : n ≤ N) :
    2^(g+a) ∣ x n ∧ ∀ r : ℕ, 2^r ∣ n → 2^(r+a) ∣ x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have pos : 0 < 2^g := by positivity
    have low (i : ℕ) (hi : 2^g ≤ i) (hn : i < n) : 2^g ∣ y i :=
      (orient i (ih i hn hi (by omega)).1).1
    have next : 2^(g+a) ∣ x n := by
      by_cases eq : n = 2^g
      · rwa [eq]
      let i := n-1
      have hi : 2^g ≤ i := by unfold i;omega
      have ie : i+1 = n := by unfold i;omega
      obtain ⟨r,di,nd⟩ := exact_order (show 0 < i by omega)
      have prev := ih i (by omega) hi (by omega)
      have step := law i (by omega) (by omega)
      rw [ie] at step
      apply cancel (by omega : 0 < i) nd
      rw [step]
      rcases le_total r g with h|h
      · rw [add_comm r (g+a),pow_add]
        exact Nat.mul_dvd_mul prev.1 (dvd_add di (weaken h (low i hi (by omega))))
      · rw [show r+(g+a)=r+a+g by omega,pow_add]
        exact Nat.mul_dvd_mul (prev.2 r di) (dvd_add (weaken h di) (low i hi (by omega)))
    refine ⟨next,?_⟩
    intro k dk
    by_cases kg : k ≤ g
    · exact weaken (by omega) next
    have short := Nat.pow_lt_pow_right (by decide : 1 < 2) (show g < k by omega)
    have hold (s r : ℕ) (hr : g < r) (ds : 2^r ∣ s) (hn : s+2^r ≤ n) :
        ∃ j, s+2^g ≤ j ∧ j < s+2^r ∧ 2^r ∣ j+y j :=
      test s r hr ds (by omega) (fun i hi lt => ih i (by omega) (by omega) (by omega))
    let s := n-2^k
    have bound := Nat.le_of_dvd (show 0 < n by omega) dk
    have eqn : s+2^k = n := by unfold s;omega
    have ds : 2^k ∣ s := Nat.dvd_sub dk (dvd_refl _)
    have entry := (ih (s+2^g) (by omega) (by omega) (by omega)).1
    have h := (block (N := n) (fun i hp hn => law i hp (by omega)) low hold
      k (by omega) s a ds eqn.le entry).1
    rwa [eqn] at h
lemma odd_sum {a b g : ℕ} (ha : 2^g ∣ a) (na : ¬2^(g+1) ∣ a)
    (hb : 2^g ∣ b) (nb : ¬2^(g+1) ∣ b) : 2^(g+1) ∣ a+b := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  rw [pow_succ,Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^g)] at na nb
  rw [pow_succ,← mul_add,Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^g)]
  omega

lemma same_low {a b g : ℕ} (ha : 2^g ∣ a) (hb : 2^g ∣ b)
    (eq : 2^(g+1) ∣ a ↔ 2^(g+1) ∣ b) : a ≡ b [MOD 2^(g+1)] := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  rw [pow_succ,Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^g),
    Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^g)] at eq
  rw [pow_succ,Nat.ModEq.mul_left_cancel_iff' (by positivity : (2:ℕ)^g ≠ 0)]
  unfold Nat.ModEq
  omega

lemma reflect {k j v w : ℕ} (d : 2^k ∣ j+v) (n : ¬2^(k+1) ∣ j+v)
    (same : v ≡ w [MOD 2^(k+1)]) : 2^(k+1) ∣ j+2^k+w := by
  have h := odd_sum d n (dvd_refl (2^k))
    (Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega)))
  rw [add_right_comm j] 
  exact ((same.add_left j |>.add_right (2^k)).dvd_iff (dvd_refl _)).mp h
open Finset

lemma periodic_sum {h : ℕ} (f : ℕ → ℕ) (p : ∀ i, f (i+h) = f i) (j : ℕ) :
    ∑ u ∈ range h, f (j+u) = ∑ u ∈ range h, f u := by
  induction j with
  | zero => simp
  | succ j ih =>
    have t := sum_range_succ' (fun u => f (j+u)) h
    rw [sum_range_succ] at t
    simp only [Nat.add_zero,p,← add_assoc] at t
    simpa only [show ∀ u, j+1+u=j+u+1 by intro u;omega] using
      (Nat.add_right_cancel t.symm).trans ih


/-- A progression of multiples has at most as many terms in a given
length as in the interval with its left endpoint at zero. -/
lemma most (p : ℕ) (hp : 0 < p) (j t : ℕ) :
    (∑ u ∈ range t, if p ∣ j+u then 1 else 0) ≤
    ∑ u ∈ range t, if p ∣ u then 1 else 0 := by
  induction t using Nat.strong_induction_on generalizing j with
  | h t ih =>
    by_cases h : t ≤ p
    · by_cases hex : ∃ u < t, p ∣ j+u
      · obtain ⟨u,hu,du⟩ := hex
        have unique (v : ℕ) (hv : v < t) (ne : v ≠ u) : ¬ p ∣ j+v := by
          intro dv
          rcases lt_or_gt_of_ne ne with lt|lt
          · have := Nat.le_of_dvd (by omega : 0 < j+u-(j+v)) (Nat.dvd_sub du dv)
            omega
          · have := Nat.le_of_dvd (by omega : 0 < j+v-(j+u)) (Nat.dvd_sub dv du)
            omega
        rw [sum_eq_single_of_mem u (mem_range.mpr hu) (fun v hv ne =>
          if_neg (unique v (mem_range.mp hv) ne)),if_pos du]
        exact le_trans (by simp : 1 ≤ if p ∣ (0:ℕ) then (1:ℕ) else 0)
          (single_le_sum (f := fun v => if p ∣ v then (1:ℕ) else 0)
            (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))
      · push Not at hex
        rw [sum_eq_zero (fun u hu => if_neg (hex _ (mem_range.mp hu)))]
        exact Nat.zero_le _
    let f := fun i : ℕ => if p ∣ i then (1:ℕ) else 0
    have per (i : ℕ) : f (i+p) = f i := by simp [f]
    have eq := periodic_sum f per j
    have rem := ih (t-p) (by omega) (j+p)
    change (∑ u ∈ range t, f (j+u)) ≤ ∑ u ∈ range t, f u
    conv_lhs => rw [← Nat.add_sub_of_le (by omega : p ≤ t),sum_range_add]
    conv_rhs => rw [← Nat.add_sub_of_le (by omega : p ≤ t),sum_range_add]
    rw [eq]
    apply Nat.add_le_add_left
    simp only [add_comm p,per]
    simpa only [f,add_assoc j p,add_comm p] using rem

lemma cap_succ (k i : ℕ) :
    (if 2^(k+1) ∣ i then k+1 else i.factorization 2) =
    (if 2^k ∣ i then k else i.factorization 2) + (if 2^(k+1) ∣ i then 1 else 0) := by
  by_cases d : 2^(k+1) ∣ i
  · simp [d,weaken (show k ≤ k+1 by omega) d]
  rw [if_neg d,if_neg d,add_zero]
  split
  next b =>
    have ne : i ≠ 0 := by rintro rfl; simp at d
    rw [Nat.prime_two.pow_dvd_iff_le_factorization ne] at b d
    omega
  rfl

lemma most_value (k j t : ℕ) :
    (∑ u ∈ range t, if 2^k ∣ j+u then k else (j+u).factorization 2) ≤
    ∑ u ∈ range t, if 2^k ∣ u then k else u.factorization 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [cap_succ k,sum_add_distrib]
    exact Nat.add_le_add ih (most (2^(k+1)) (by positivity) j t)
lemma clipped {i b k : ℕ} (hp : 0 < i) (no : ¬2^(k+1) ∣ i) (eq : i ≡ b [MOD 2^k]) :
    i.factorization 2 = (if 2^k ∣ b then k else b.factorization 2) := by
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hp.ne'] at no
  split
  next d =>
    have u := (eq.dvd_iff (dvd_refl _)).mpr d
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hp.ne'] at u
    omega
  next d =>
    have nz : b ≠ 0 := by rintro rfl; simp at d
    rw [Nat.prime_two.pow_dvd_iff_le_factorization nz] at d
    have test (e : ℕ) (he : e ≤ k) : e ≤ i.factorization 2 ↔ e ≤ b.factorization 2 := by
      rw [← Nat.prime_two.pow_dvd_iff_le_factorization hp.ne',
        ← Nat.prime_two.pow_dvd_iff_le_factorization nz]
      exact eq.dvd_iff (pow_dvd_pow 2 he)
    exact le_antisymm ((test _ (by omega)).mp le_rfl) ((test _ (by omega)).mpr le_rfl)

set_option maxHeartbeats 1300000 in
/-- If no numerator reaches the next scale, the orders in a full period
starting at a heavy witness add up to the same total as the denominators. -/
lemma period_balance {k j : ℕ} {x y : ℕ → ℕ}
    (pos : 0 < j)
    (active : ∀ i, j ≤ i → i ≤ j+2^k → 0 < x i)
    (law : ∀ i, j ≤ i → i < j+2^k → i*x (i+1) = x i*(i+y i))
    (den : ∀ i, j ≤ i → i < j+2^k → ¬ 2^(k+1) ∣ i)
    (num : ∀ i, j ≤ i → i < j+2^k → ¬ 2^(k+1) ∣ i+y i)
    (shift : ∀ i u b : ℕ, x i ≡ x u [MOD 2^b] → y i ≡ y u [MOD 2^b])
    (hit : 2^k ∣ j+y j) (heavy : 2^k ∣ x j) :
    (x (j+2^k)).factorization 2 = (x j).factorization 2 := by
  let f := fun i : ℕ => if 2^k ∣ i then k else i.factorization 2
  have per (i : ℕ) : f (i+2^k) = f i := by
    have eq : i + 2^k ≡ i [MOD 2^k] := by unfold Nat.ModEq;simp
    by_cases d : 2^k ∣ i
    · simp [f,d,dvd_add d (dvd_refl _)]
    have u : ¬ 2^k ∣ i+2^k := fun c => d ((eq.dvd_iff (dvd_refl _)).mp c)
    have t := clipped (by positivity) (fun c => u (weaken (by omega : k ≤ k+1) c)) eq
    simpa only [f,if_neg u] using t
  have balance (r : ℕ) (bound : r ≤ 2^k) :
      (x (j+r)).factorization 2 + (∑ i ∈ range r, f (j+i)) =
      (x j).factorization 2 + (∑ i ∈ range r, f i) ∧ 2^k ∣ x (j+r) := by
    induction r with
    | zero => simp [heavy]
    | succ r ih =>
      obtain ⟨prev,div⟩ := ih (by omega)
      have h := law (j+r) (by omega) (by omega)
      have a := congrArg (fun n : ℕ => n.factorization 2) h
      simp only [Nat.factorization_mul (by omega : j+r ≠ 0)
          (active (j+r+1) (by omega) (by omega)).ne',
        Nat.factorization_mul (active (j+r) (by omega) (by omega)).ne'
          (by omega : j+r+y (j+r) ≠ 0), Finsupp.add_apply] at a
      have u : (j+r).factorization 2 = f (j+r) :=
        clipped (by omega) (den _ (by omega) (by omega)) (Nat.ModEq.refl _)
      have v : (j+r+y (j+r)).factorization 2 = f r := by
        apply clipped (by omega) (num _ (by omega) (by omega))
        rw [add_right_comm j r]
        have eq := shift (j+r) j k ((Nat.modEq_zero_iff_dvd.mpr div).trans
          (Nat.modEq_zero_iff_dvd.mpr heavy).symm)
        have e := ((eq.add_left j).trans (Nat.modEq_zero_iff_dvd.mpr hit)).add_right r
        rwa [zero_add] at e
      rw [u,v] at a
      rw [sum_range_succ,sum_range_succ,← add_assoc j r 1]
      constructor
      · omega
      · have b : (∑ i ∈ range (r+1), f (j+i)) ≤ ∑ i ∈ range (r+1), f i :=
          most_value k j (r+1)
        rw [sum_range_succ,sum_range_succ] at b
        rw [Nat.prime_two.pow_dvd_iff_le_factorization (active j le_rfl (by omega)).ne'] at heavy
        rw [Nat.prime_two.pow_dvd_iff_le_factorization (active _ (by omega) (by omega)).ne']
        omega
  have t := (balance _ le_rfl).1
  rw [periodic_sum f per j] at t
  exact Nat.add_right_cancel t

set_option maxHeartbeats 800000 in
/-- The two witnesses cannot both miss the next power when x is
divisible by the half length at the first witness. -/
lemma flat_lift {k j : ℕ} {x y : ℕ → ℕ}
    (pos : 0 < j)
    (active : ∀ i, j ≤ i → i ≤ j+2^k → 0 < x i)
    (law : ∀ i, j ≤ i → i < j+2^k → i*x (i+1) = x i*(i+y i))
    (den : ∀ i, j ≤ i → i < j+2^k → ¬ 2^(k+1) ∣ i)
    (num : ∀ i, j ≤ i → i ≤ j+2^k → ¬ 2^(k+1) ∣ i+y i)
    (shift : ∀ i u b : ℕ, x i ≡ x u [MOD 2^b] → y i ≡ y u [MOD 2^b])
    (hit : 2^k ∣ j+y j) (heavy : 2^k ∣ x j) : False := by
  have ht : j ≤ j+2^k := by omega
  have eq := period_balance pos active law den (fun i lo hi => num i lo hi.le) shift hit heavy
  have also : 2^k ∣ x (j+2^k) := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (active _ ht le_rfl).ne',eq,
      ← Nat.prime_two.pow_dvd_iff_le_factorization (active j le_rfl ht).ne']
    exact heavy
  have branch : 2^(k+1) ∣ x j ↔ 2^(k+1) ∣ x (j+2^k) := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (active j le_rfl ht).ne',
      Nat.prime_two.pow_dvd_iff_le_factorization (active _ ht le_rfl).ne',eq]
  exact num _ ht le_rfl (reflect hit (num j le_rfl ht)
    (shift _ _ _ (same_low heavy also branch)))

lemma transport {d : ℕ} {x y : ℕ → ℕ}
    (pair : (∀ i, y i = x i+d) ∨ (∀ i, x i = y i+d)) (i j b : ℕ)
    (h : x i ≡ x j [MOD 2^b]) : y i ≡ y j [MOD 2^b] := by
  rcases pair with h1|h2
  · rw [h1 i,h1 j]
    exact h.add_right _
  rw [h2 i,h2 j] at h
  exact Nat.ModEq.add_right_cancel' d h

lemma orientation {d g a : ℕ} {x y : ℕ → ℕ}
    (pa : 0 < a) (dd : 2^g ∣ d) (nd : ¬2^(g+1) ∣ d)
    (pair : (∀ i, y i = x i+d) ∨ (∀ i, x i = y i+d))
    (i : ℕ) (dx : 2^(g+a) ∣ x i) : 2^g ∣ y i ∧ ¬2^(g+1) ∣ y i := by
  have lo := weaken (by omega : g ≤ g+a) dx
  have hi := weaken (by omega : g+1 ≤ g+a) dx
  rcases pair with p|p
  · rw [p i,← Nat.dvd_add_iff_right lo,← Nat.dvd_add_iff_right hi]
    exact ⟨dd,nd⟩
  rw [p i] at lo hi
  exact ⟨(Nat.dvd_add_iff_left dd).mpr lo,fun hy => nd ((Nat.dvd_add_iff_right hy).mpr hi)⟩

set_option maxHeartbeats 2100000 in
lemma windows {N d g a : ℕ} {x y : ℕ → ℕ}
    (pa : 0 < a) (dd : 2^g ∣ d) (nd : ¬2^(g+1) ∣ d)
    (pair : (∀ i, y i = x i+d) ∨ (∀ i, x i = y i+d))
    (active : ∀ i, 0 < i → i ≤ N → 0 < x i)
    (law : ∀ i, 0 < i → i < N → i*x (i+1) = x i*(i+y i))
    (available : N < 2^(g+a+2) ∨ (H1 ∧ H2))
    (s l : ℕ) (gl : g < l) (ds : 2^l ∣ s) (lim : s+2^l ≤ N)
    (known : ∀ i, s+2^g ≤ i → i < s+2^l →
      2^(g+a) ∣ x i ∧ ∀ r : ℕ, 2^r ∣ i → 2^(r+a) ∣ x i) :
    ∃ j, s+2^g ≤ j ∧ j < s+2^l ∧ 2^l ∣ j+y j := by
  have p : 0 < 2^g := by positivity
  induction l,gl using Nat.le_induction with
  | base =>
    have hi : s+2^g < s+2^(g+1) := by rw [pow_succ];omega
    have ord := orientation pa dd nd pair _ (known _ le_rfl hi).1
    exact ⟨_,le_rfl,hi,odd_sum (dvd_add (weaken (by omega) ds) (dvd_refl _))
      (half_not ds) ord.1 ord.2⟩
  | succ k gk ih =>
    have len : 2^(k+1) = 2^k + 2^k := by rw [pow_succ];omega
    have left := ih (weaken (by omega) ds) (by omega)
      (fun i lo hi => known i lo (by omega))
    by_contra! miss
    have hard (j : ℕ) (lo : s+2^g ≤ j) (hi : j < s+2^k) (hj : 2^k ∣ j+y j) :
        ¬ 2^k ∣ x j ∧ ¬2^(k+1) ∣ j+y j := by
      refine ⟨?_,miss j lo (by omega)⟩
      intro heavy
      exact flat_lift (by omega : 0 < j)
        (fun i il ir => active i (by omega) (by omega))
        (fun i il ir => law i (by omega) (by omega))
        (fun i il ir => gap_free ds (by omega) (by omega))
        (fun i il ir => miss i (by omega) (by omega))
        (transport pair) hj heavy
    have need : g+a < k := by
      obtain ⟨j,lo,hi,hj⟩ := left
      by_contra! small
      exact (hard _ lo hi hj).1 (weaken small (known j lo (by omega)).1)
    have rules : H1 ∧ H2 := by
      rcases available with short|hh
      · have big : 2^(g+a+2) ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact hh
    have data (i : ℕ) (lo : s+2^g ≤ i) (hi : i < s+2^(k+1)) :
        0 < x i ∧ 2^(g+1) ∣ x i ∧ (∀ r : ℕ, 2^r ∣ i → 2^(r+1) ∣ x i) ∧
          i*x (i+1) = x i*(i+y i) := by
      obtain ⟨first,second⟩ := known i lo hi
      exact ⟨active i (by omega) (by omega),weaken (by omega) first,
        fun r dr => weaken (by omega) (second r dr),law i (by omega) (by omega)⟩
    have right : ∃ i, s+2^k ≤ i ∧ i < s+2^(k+1) ∧ 2^(k+1) ∣ i+y i := by
      rcases eq_or_ne g 0 with zero|nz
      · exact rules.1 d g k s x y zero (by omega) dd nd ds pair data left hard
      exact rules.2 d g k s x y (by omega) (by omega) dd nd ds pair data left hard
    obtain ⟨i,lo,hi,di⟩ := right
    have : 2^g ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    exact miss i (by omega) hi di

/-- Unconditional. For example, with g=0 and x 1 divisible by 2^a,
the order of x n is at least a plus the order of n up to 4·2^a-1. -/
theorem finite_window {N d g a : ℕ} {x y : ℕ → ℕ}
    (pa : 0 < a) (dd : 2^g ∣ d) (nd : ¬2^(g+1) ∣ d)
    (pair : (∀ i, y i = x i+d) ∨ (∀ i, x i = y i+d))
    (active : ∀ i, 0 < i → i ≤ N → 0 < x i)
    (law : ∀ i, 0 < i → i < N → i*x (i+1) = x i*(i+y i))
    (start : 2^(g+a) ∣ x (2^g)) (short : N < 2^(g+a+2))
    (n : ℕ) (lo : 2^g ≤ n) (hi : n ≤ N) :
    2^(g+a) ∣ x n ∧ ∀ r : ℕ, 2^r ∣ n → 2^(r+a) ∣ x n :=
  strong law (orientation pa dd nd pair) start
    (windows pa dd nd pair active law (Or.inl short)) n lo hi

lemma conclude (h1 : H1) (h2 : H2) {N d g e : ℕ} {x y : ℕ → ℕ}
    (dd : 2^g ∣ d) (nd : ¬2^(g+1) ∣ d)
    (pair : (∀ i, y i = x i+d) ∨ (∀ i, x i = y i+d))
    (active : ∀ i, 0 < i → i ≤ N → 0 < x i)
    (law : ∀ i, 0 < i → i < N → i*x (i+1) = x i*(i+y i))
    (start : 2^(g+1) ∣ x (2^g)) (lo : 2^g ≤ N) (de : 2^e ∣ N) : 2^e ∣ x N := by
  have t := strong law (orientation (by decide : 0 < 1) dd nd pair) start
    (windows (by decide : 0 < 1) dd nd pair active law (Or.inr ⟨h1,h2⟩)) N lo le_rfl
  exact weaken (by omega) (t.2 e de)

theorem main : H1 → H2 → OMA.R_mo_282159_R1.H2 := by
  intro h1 h2 d w n e init pos hist past de
  have pd : 0 < d := by
    by_contra! z
    have hn := past n (by simp [show d = 0 by omega])
    have nb := Nat.lt_two_pow_self (n := n)
    omega
  obtain ⟨g,dd,nd⟩ := exact_order pd
  have lim := past g dd
  have q : 0 < 2^g := by positivity
  have first := dyadic_block w d n g hist dd (2^g) lim.le le_rfl (by omega)
  have active (i : ℕ) (p : 0 < i) : i ≤ n → 0 < w i := by
    induction i,p using Nat.le_induction with
    | base => exact fun _ => init
    | succ i hi ih =>
      intro hn
      have step := hist i hi (by omega)
      have prev := ih (by omega)
      have good : 0 < i*w (i+1) := by rw [step];positivity
      exact Nat.pos_of_mul_pos_left good
  by_cases h : 2^(g+1) ∣ w (2^g)
  · have law (i : ℕ) (p : 0 < i) (lt : i < n) :
        i*w (i+1) = w i*(i+(w i+d)) := by rw [hist i p lt];ring
    have sol := conclude h1 h2 (x := w) (y := fun i => w i+d) dd nd
      (Or.inl (fun _ => rfl)) active law h lim.le de
    exact dvd_mul_of_dvd_left sol _
  have h' := odd_sum first h dd nd
  have law (i : ℕ) (p : 0 < i) (lt : i < n) :
      i*(w (i+1)+d) = (w i+d)*(i+w i) := by
    rw [mul_add,hist i p lt]
    ring
  have sol := conclude h1 h2 (x := fun i => w i+d) (y := w) dd nd
    (Or.inr (fun _ => rfl)) (fun i p le => Nat.add_pos_left (active i p le) _)
    law h' lim.le de
  exact dvd_mul_of_dvd_right sol _

end OMA.R_mo_282159_R1_H2_R3
