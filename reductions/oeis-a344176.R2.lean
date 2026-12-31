import OMAStatements.S_oeis_a344176
import Mathlib
/-!
A344176. The obstructions at the first odd multiple of a prime.
Credit: @huynd2210. Statement: https://oeis.org/A344176
The prefix data and uniqueness lemma are from @kimihiro64's R1.
The odd factor introduction and smaller delayed candidate arguments
were described by @vavo on the desk. This proof connects them via the exact
common divisor of successive odd terms, leaving two local conditions.
-/
namespace OMA.R_oeis_a344176_R2
open OMA.S_oeis_a344176

private theorem uniq (A : ℕ → ℕ) (hA : IsSeq A) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (e : A i = A j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · by_cases h4 : 4 ≤ j
    · exact ((hA.2.2.2 j h4).1.1 i hi h e).elim
    · have small : ∀ l : ℕ, 1 ≤ l → l ≤ 3 → A l = l := by
        intro l a b
        interval_cases l
        · exact hA.1
        · exact hA.2.1
        · exact hA.2.2.1
      rw [small i hi (by omega), small j hj (by omega)] at e
      omega
  · exact h
  · by_cases h4 : 4 ≤ i
    · exact ((hA.2.2.2 i h4).1.1 j hj h e.symm).elim
    · have small : ∀ l : ℕ, 1 ≤ l → l ≤ 3 → A l = l := by
        intro l a b
        interval_cases l
        · exact hA.1
        · exact hA.2.1
        · exact hA.2.2.1
      rw [small i hi (by omega), small j hj (by omega)] at e
      omega


set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
private theorem initial (A : ℕ → ℕ) (hA : IsSeq A) :
    A 20 = 22 ∧ A 21 = 39 ∧ A 23 = 13 ∧ A 29 = 11 := by
  let data : List ℕ := [0,1,2,3,4,9,8,15,14,5,6,25,12,35,16,7,10,21,20,27,22,39,28,13,18,65,24,55,26,11]
  let y := fun n : ℕ => data.getD n 0
  let good := fun n k : ℕ => 1 < Nat.gcd k (y (n-2)) ∧ Nat.Coprime k (y (n-1)) ∧
    k%2 ≠ y (n-1)%2 ∧ ∀ j : Fin n, 1 ≤ j.val → y j.val ≠ k
  have cert : ∀ i : Fin 30, 4 ≤ i.val → good i.val (y i.val) ∧
      ∀ k : Fin (y i.val), ¬ good i.val k.val := by
    unfold good
    decide +kernel
  have eq (n : ℕ) (hn : 1 ≤ n) (lt : n < 30) : A n = y n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h4 : 4 ≤ n
      · have iff (k : ℕ) : k ∈ Cand A n ↔ good n k := by
          unfold Cand good
          simp only [Set.mem_ofPred_eq,ih (n-2) (by omega) (by omega) (by omega),
            ih (n-1) (by omega) (by omega) (by omega)]
          constructor
          · rintro ⟨unused,hg,hc,ho⟩
            refine ⟨hg,hc,ho,?_⟩
            intro j hj
            rw [← ih j j.isLt hj (by omega)]
            exact unused j hj j.isLt
          · rintro ⟨hg,hc,ho,unused⟩
            refine ⟨?_,hg,hc,ho⟩
            intro j hj hjn
            rw [ih j hjn hj (by omega)]
            exact unused ⟨j,hjn⟩ hj
        have c : good n (y n) ∧ ∀ k : Fin (y n), ¬ good n k.val := cert ⟨n,lt⟩ h4
        have h := hA.2.2.2 n h4
        exact le_antisymm (h.2 ((iff _).mpr c.1))
          (le_of_not_gt fun hlt => c.2 ⟨A n,hlt⟩ ((iff _).mp h.1))
      · interval_cases n
        · exact hA.1
        · exact hA.2.1
        · exact hA.2.2.1
  exact ⟨eq 20 (by decide) (by decide),eq 21 (by decide) (by decide),
    eq 23 (by decide) (by decide),eq 29 (by decide) (by decide)⟩

private theorem parity (A : ℕ → ℕ) (ha : IsSeq A) (i : ℕ) (hi : 1 ≤ i) :
    A i % 2 = i % 2 := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : 4 ≤ i+1
    · have h' := (ha.2.2.2 _ h).1.2.2.2
      rw [show i+1-1=i by omega, ih (by omega)] at h'
      omega
    · have ib : i ≤ 2 := by omega
      interval_cases i <;> simp [ha.1,ha.2.1,ha.2.2.1]


/-- At the first odd multiple of p there is no smaller fresh odd value
sharing factors with both the common divisor and the intervening even term. -/
def H1 : Prop := ∀ A : ℕ → ℕ, IsSeq A →
  ∀ n p : ℕ, 4 ≤ n → A n % 2 = 1 → p.Prime → 5 ≤ p → p ∣ A n →
    (∀ i, 1 ≤ i → i < n → A i % 2 = 1 → ¬ p ∣ A i) →
    ∀ y : ℕ, y % 2 = 1 → y < p →
      1 < Nat.gcd y (Nat.gcd (A n) (A (n-2))) → ¬ Nat.Coprime y (A (n-1)) →
      ∃ i, 1 ≤ i ∧ i < n ∧ A i = y

/-- At an even term containing a prime not yet used on the odd side,
bound the ratio of the next odd term to its gcd with the odd anchor. -/
def H2 : Prop := ∀ A : ℕ → ℕ, IsSeq A →
  ∀ n p : ℕ, 4 ≤ n → A n % 2 = 1 → p.Prime → 5 ≤ p → p ∣ A (n-1) →
    (∀ i, 1 ≤ i → i < n → A i % 2 = 1 → ¬ p ∣ A i) →
    ¬ (p = 11 ∧ A (n-1) = 22) →
    A n ≤ p * Nat.gcd (A n) (A (n-2))

theorem offer {A : ℕ → ℕ} (ha : IsSeq A) {n p : ℕ}
    (hn : 4 ≤ n) (ho : A n % 2 = 1) (hp : p.Prime) (hl : 5 ≤ p)
    (fresh : ∀ i, 1 ≤ i → i < n → A i % 2 = 1 → ¬ p ∣ A i)
    (free : ¬ p ∣ A (n-1)) :
    A n ≤ p * Nat.gcd (A n) (A (n-2)) := by
  let d := Nat.gcd (A n) (A (n-2))
  have b := ha.2.2.2 _ hn
  have hd : 1 < d := b.1.2.1
  have dl : d ∣ A n := Nat.gcd_dvd_left _ _
  have dr : d ∣ A (n-2) := Nat.gcd_dvd_right _ _
  have odd : (p*d)%2=1 := by
    have e : d%2=1 := by
      by_contra h
      have hh : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.mod_eq_zero_of_dvd (hh.trans dl)
      omega
    rw [Nat.mul_mod,e,Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))]
  apply b.2
  refine ⟨?_,?_,(hp.coprime_iff_not_dvd.mpr free).mul_left (b.1.2.2.1.of_dvd_left dl),?_⟩
  · intro j hj hjn e
    exact fresh j hj hjn (by rw [e]; exact odd) (by rw [e]; exact dvd_mul_right p d)
  · have g := Nat.dvd_gcd (dvd_mul_left d p) dr
    change 1 < Nat.gcd (p*d) (A (n-2))
    exact hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp.pos (by omega))) g)
  · change (p*d)%2 ≠ A (n-1)%2
    rw [odd]
    simpa only [ho] using b.1.2.2.2

private theorem intro_eq {A : ℕ → ℕ} (ha : IsSeq A) {n p : ℕ}
    (hn : 4 ≤ n) (ho : A n % 2 = 1) (hp : p.Prime) (hl : 5 ≤ p) (dv : p ∣ A n)
    (fresh : ∀ i, 1 ≤ i → i < n → A i % 2 = 1 → ¬ p ∣ A i) :
    A n = p * Nat.gcd (A n) (A (n-2)) := by
  have free := hp.coprime_iff_not_dvd.mp ((ha.2.2.2 n hn).1.2.2.1.of_dvd_left dv)
  apply le_antisymm (offer ha hn ho hp hl fresh free)
  have old := fresh (n-2) (by omega) (by omega) (by
    rw [parity A ha _ (by omega)] at ho ⊢
    omega)
  have c := (hp.coprime_iff_not_dvd.mpr old).of_dvd_right (Nat.gcd_dvd_right (A n) (A (n-2)))
  exact Nat.le_of_dvd (by omega) (c.mul_dvd_of_dvd_of_dvd dv (Nat.gcd_dvd_left _ _))

set_option maxHeartbeats 900000 in
private theorem release_prime (h₁ : H1) {A : ℕ → ℕ} (ha : IsSeq A) {n p : ℕ}
    (hn : 4 ≤ n) (ho : A n % 2 = 1) (hp : p.Prime) (hl : 5 ≤ p) (dv : p ∣ A n)
    (fresh : ∀ i, 1 ≤ i → i < n → A i % 2 = 1 → ¬ p ∣ A i) :
    A (n+2) = p := by
  let d := Nat.gcd (A n) (A (n-2))
  have hi : A n = p*d := intro_eq ha hn ho hp hl dv fresh
  have gt : p < A n := hi.symm ▸ (show p < p*d from by
    have : 1 < d := (ha.2.2.2 n hn).1.2.1
    nlinarith)
  have he : A (n+1)%2 = 0 := by
    have := parity A ha n (by omega)
    rw [parity A ha _ (by omega)]
    omega
  have op := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have step := ha.2.2.2 (n+2) (by omega)
  have can : p ∈ Cand A (n+2) := by
    refine ⟨?_,?_,?_,by change p%2 ≠ A (n+1)%2; omega⟩
    · intro j hj hjn e
      by_cases h : j < n
      · exact fresh j hj h (by omega) (by rw [e])
      rcases (show j=n ∨ j=n+1 by omega) with rfl|rfl <;> omega
    · change 1 < Nat.gcd p (A n)
      rw [Nat.gcd_eq_left dv]
      omega
    · have h := (ha.2.2.2 (n+1) (by omega)).1.2.2.1
      exact h.symm.of_dvd_left dv
  apply le_antisymm (step.2 can)
  by_contra! less
  let y := A (n+2)
  have yo : y%2=1 := by
    have h : y%2 ≠ A (n+1)%2 := step.1.2.2.2
    omega
  have yg : 1 < Nat.gcd y (A n) := step.1.2.1
  have yg' : 1 < Nat.gcd y d := by
    have c := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ y from fun h =>
      (not_le_of_gt less) (Nat.le_of_dvd (by omega) h))
    rw [hi,Nat.gcd_comm,c.gcd_mul_left_cancel d,Nat.gcd_comm] at yg
    exact yg
  have prev : ¬ Nat.Coprime y (A (n-1)) := by
    intro cp
    have hit : y ∈ Cand A n := by
      refine ⟨fun j hj lt => step.1.1 j hj (by omega),?_,cp,?_⟩
      · have hb : Nat.gcd y d ∣ Nat.gcd y (A (n-2)) :=
          Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
        exact yg'.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hb)
      · rw [yo]
        simpa only [ho] using (ha.2.2.2 n hn).1.2.2.2
    exact (not_le_of_gt (less.trans gt)) ((ha.2.2.2 n hn).2 hit)
  obtain ⟨i,hi,lt,e⟩ := h₁ A ha n p hn ho hp hl dv fresh y yo less yg' prev
  exact step.1.1 i hi (by omega) e

private theorem first_factor {A : ℕ → ℕ} (ha : IsSeq A) {p i : ℕ}
    (hp : p.Prime) (hl : 5 ≤ p) (hi : 1 ≤ i) (e : A i = p) :
    ∃ n : ℕ, 4 ≤ n ∧ A n % 2 = 1 ∧ p ∣ A n ∧
      (∀ j, 1 ≤ j → j < n → A j % 2 = 1 → ¬ p ∣ A j) := by
  have ex : ∃ n : ℕ, 1 ≤ n ∧ A n % 2 = 1 ∧ p ∣ A n :=
    ⟨i,hi,by rw [e]; exact Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)),by rw [e]⟩
  let n := Nat.find ex
  obtain ⟨lo,od,dv⟩ := Nat.find_spec ex
  change 1 ≤ n at lo
  change p ∣ A n at dv
  have ln : 4 ≤ n := by
    by_contra! h
    have eq : A n = n := by
      interval_cases n
      · exact ha.1
      · exact ha.2.1
      · exact ha.2.2.1
    rw [eq] at dv
    have := Nat.le_of_dvd lo dv
    omega
  exact ⟨n,ln,od,dv,fun j hj lt hj' h => Nat.find_min ex lt ⟨hj,hj',h⟩⟩

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344176.main := by
  intro h₁ h₂ A ha
  obtain ⟨h20,h21,h23,h29⟩ := initial A ha
  refine ⟨?_,23,29,by decide,by decide,h23,h29⟩
  intro p q i j hp hq lt ne hi hj ei ej
  have pl := hp.two_le
  by_cases hl : 5 ≤ p
  case neg =>
    have small : p < 5 := by omega
    have pi : i = p := by
      interval_cases p
      · exact uniq A ha hi (by decide : 1 ≤ 2) (ei.trans ha.2.1.symm)
      · exact uniq A ha hi (by decide : 1 ≤ 3) (ei.trans ha.2.2.1.symm)
      · exact absurd hp (by decide)
    by_contra! bad
    have js : j ≤ 3 := by
      have pn : p ≠ 4 := fun e => absurd (e ▸ hp : Nat.Prime 4) (by decide)
      omega
    interval_cases j
    · have := ha.1
      omega
    · have := ha.2.1
      omega
    · have := ha.2.2.1
      omega
  obtain ⟨k,hk,ok,dk,fk⟩ := first_factor ha hp hl hi ei
  obtain ⟨n,hn,on',dn,fn⟩ := first_factor ha hq (by omega) hj ej
  have posp := uniq A ha hi (by omega : 1 ≤ k+2) (ei.trans (release_prime h₁ ha hk ok hp hl dk fk).symm)
  have posq := uniq A ha hj (by omega : 1 ≤ n+2) (ej.trans (release_prime h₁ ha hn on' hq (by omega) dn fn).symm)
  by_contra! bad
  have fresh : ∀ t, 1 ≤ t → t < n → A t % 2 = 1 → ¬ p ∣ A t :=
    fun t ht htn => fk t ht (by omega)
  have normal : ¬ (p=11 ∧ A (n-1)=22) := by
    rintro ⟨e,he⟩
    have hx := uniq A ha (by omega : 1 ≤ n-1) (by decide : 1 ≤ 20) (he.trans h20.symm)
    have h' : j = 23 := by omega
    have eq : q = 13 := ej.symm.trans (by rw [h']; exact h23)
    exact ne ⟨e,eq⟩
  let d := Nat.gcd (A n) (A (n-2))
  have b : A n ≤ p*d := by
    by_cases h : p ∣ A (n-1)
    · exact h₂ A ha n p hn on' hp hl h fresh normal
    · exact offer ha hn on' hp hl fresh h
  have mul : q*d ≤ p*d := (intro_eq ha hn on' hq (by omega) dn fn).symm.le.trans b
  have hd : 1 < d := (ha.2.2.2 n hn).1.2.1
  exact (not_le_of_gt lt) (Nat.le_of_mul_le_mul_right mul (by omega))

end OMA.R_oeis_a344176_R2

