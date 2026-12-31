import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases


-- Scott Patterson with OpenAI Codex. This adapts the owner, price and
-- rescaling arguments at commit 5cb1ddc. A 3/2 choice keeps the prime 13
-- at a unique site. The full-factorial allowances give a separate price
-- bound when at least three owners remain. Reflection halves the checks.
open Finset
namespace Scale
def cap (k i : ℕ) := i.factorial * (k-1-i).factorial
def key (k : ℕ) (b : Finset ℕ) := ∏ p ∈ b, p ^ ((k-1).factorial.factorization p)
def price (k i : ℕ) (b : Finset ℕ) := Nat.gcd (cap k i) (key k b)
def gap (a b : ℕ) := (a-b)+(b-a)

def Limit16 (g L U h : ℕ) : Prop :=
  (g = 2 ∧ L = 1500000 ∧ U = 9800000 ∧ h ≤ 6) ∨
  (g = 4 ∧ L = 1000000 ∧ U = 26000000 ∧ h ≤ 5) ∨
  (g = 6 ∧ L = 2000000 ∧ U = 300000000 ∧ h ≤ 4)

def extra (k i : ℕ) (b : Finset ℕ) (P : ℕ) :=
  let w := 6-b.card
  let F := (k-1).factorial / key k b
  min (w * price k i b) (if P ≤ 2 then F+w else F/11+55)

def Pass16 (S T u v i : ℕ) (b : Finset ℕ) (h : ℕ) : Prop :=
  ∀ P : ℕ, P ≤ h → ∃ g L U : ℕ, Limit16 g L U P ∧
    let c := price 16 i b
    let E := extra 16 i b P
    T ≤ U+c ∧ L+c+E ≤ T ∧
    S + v + (g+15)*E + (g+2*i)*c ≤ g*T + u + 15*c ∧
    S + u + (g+15)*E + (g+15)*c ≤ g*T + v + 2*i*c

def Initial (k i : ℕ) (b : Finset ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ p ∈ k.primesBelow,
    (p ∈ b → Nat.log p k ≤ x p ∧ (p ^ Nat.log p k < gap (2*i) (k-1) → Nat.log p k < x p)) ∧
    (p ∉ b → p ^ x p ≤ max i (k-1-i))

def allowed (k j a p e : ℕ) : Prop :=
  if a = j then
    Nat.log p k ≤ e ∧ (p ^ Nat.log p k ≤ max j (k-1-j) → Nat.log p k < e)
  else p^e ∣ gap a j ∧ (e < Nat.log p k → ¬ p^(e+1) ∣ gap a j)

def maxcount (a j : ℕ) (b Q : Finset ℕ) : ℕ :=
  if a = j ∨ Q.card = 0 then 7-b.card else 8-b.card-Q.card

def Table16 : Prop :=
  let k := 16
  let S := 9504000
  ∀ i : ℕ, i < k → ∀ b : Finset ℕ, b ⊆ k.primesBelow → b.Nonempty →
    Pass16 S S 0 0 i b (7-b.card) ∨
    ∀ x : ℕ → ℕ, Initial k i b x →
      ∃ m d j : ℕ, 0 < m ∧ 0 < d ∧ j < k ∧ d ∣ S ∧
        m ∣ (∏ p ∈ k.primesBelow, p ^ x p) ∧
        let T := m*(S/d)
        let u := 2*j*T + (k-1)*S
        let v := (k-1)*T + 2*i*S
        let y := fun p => x p + d.factorization p - m.factorization p
        T ≤ (k-1).factorial ∧ S + gap u v ≤ 4*T ∧
        ∃ Q : Finset ℕ, Q ⊆ k.primesBelow ∧
          (∀ p ∈ Q, max j (k-1-j) < p^(y p)) ∧
          ∀ a : ℕ, a < k → ∀ B : Finset ℕ, B ⊆ k.primesBelow → B.Nonempty →
            (∀ p ∈ B, allowed k j a p (y p)) →
            (a = j → Q ⊆ B) → price k j Q ≤ price k a B →
            Pass16 S T u v a B (maxcount a j B Q)
end Scale

open Finset
namespace Scale


variable {k : ℕ}
def own (J : ℕ → Fin k) := k.primesBelow.image J
def bill (J : ℕ → Fin k) (i : Fin k) := k.primesBelow.filter (fun p => J p = i)
def cost (J : ℕ → Fin k) (i : Fin k) := price k i.val (bill J i)
def paid (J : ℕ → Fin k) (i : Fin k) := if i ∈ own J then cost J i else 0
def full (J : ℕ → Fin k) (i : Fin k) := key k (bill J i)
def Peak (J : ℕ → Fin k) (i : Fin k) :=
  i ∈ own J ∧ ∀ j ∈ own J, cost J j ≤ cost J i

variable {J : ℕ → Fin k} {i j : Fin k}

set_option maxHeartbeats 2800000 in
theorem listed (hi : i ∈ own J) : (bill J i).Nonempty := by
  obtain ⟨p,hp,ep⟩ := mem_image.mp hi
  exact ⟨p,mem_filter.mpr ⟨hp,ep⟩⟩

set_option maxHeartbeats 2800000 in
theorem boxpos (k i : ℕ) : 0 < cap k i :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

set_option maxHeartbeats 2800000 in
theorem costpos (J : ℕ → Fin k) (i : Fin k) : 0 < cost J i :=
  Nat.gcd_pos_of_pos_left _ (boxpos k i.val)

-- Prime-power subproducts, following SunOwners.
set_option maxHeartbeats 2800000 in
theorem subprod (s : Finset ℕ) {m : ℕ} (h : 0 < m) :
    (∏ p ∈ s, p^m.factorization p) ∣ m := by
  let t := s ∪ m.primeFactors
  have sub : m.primeFactors ⊆ t := subset_union_right
  have hprod : ∏ p ∈ t, p ^ m.factorization p = m := by
    calc
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        apply (Finset.prod_subset sub _).symm
        intro p _ hout
        have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hout
        simp [hz]
      _ = m := (Nat.prod_primeFactors_pow_factorization h.ne').symm
  exact (Finset.prod_dvd_prod_of_subset s t (fun p => p ^ m.factorization p)
    subset_union_left).trans hprod.dvd

set_option maxHeartbeats 2800000 in
theorem keypos (k : ℕ) (b : Finset ℕ) : 0 < key k b :=
  Nat.pos_of_dvd_of_pos (subprod b (Nat.factorial_pos _)) (Nat.factorial_pos _)

set_option maxHeartbeats 2800000 in
theorem charge_dvd (J : ℕ → Fin k) {p : ℕ} (hp : p ∈ k.primesBelow) :
    p ^ (cap k (J p).val).factorization p ∣ cost J (J p) := by
  have le : (cap k (J p).val).factorization p ≤ (k-1).factorial.factorization p :=
    (Nat.factorization_le_iff_dvd (boxpos k (J p).val).ne' (Nat.factorial_ne_zero _)).mpr
      (Nat.factorial_mul_factorial_dvd_factorial (show (J p).val ≤ k-1 by omega)) p
  exact Nat.dvd_gcd (Nat.ordProj_dvd _ _) ((pow_dvd_pow p le).trans
    (Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨hp,rfl⟩)))

set_option maxHeartbeats 2800000 in
theorem get_peak (J : ℕ → Fin k) (hk : 3 ≤ k) : ∃ i, Peak J i :=
  exists_max_image (own J) (cost J) ⟨J 2,mem_image_of_mem J
    (Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩)⟩

set_option maxHeartbeats 2800000 in
theorem key_mono {a b : Finset ℕ} {k i : ℕ} (h : a ⊆ b) :
    price k i a ≤ price k i b := by
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (boxpos _ _))
  apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
  exact (Nat.gcd_dvd_right _ _).trans (Finset.prod_dvd_prod_of_subset _ _ _ h)

set_option maxHeartbeats 2800000 in
theorem bill_count (hs : k.primesBelow.card = 6) (i : Fin k) (J : ℕ → Fin k) :
    ((own J).erase i).card ≤ 6-(bill J i).card := by
  have sub : (own J).erase i ⊆ (k.primesBelow \ bill J i).image J := by
    intro a ha
    obtain ⟨ne,mem⟩ := mem_erase.mp ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hp,fun h => ne (mem_filter.mp h).2⟩)
  have eq := card_sdiff_add_card_eq_card (filter_subset (fun p => J p = i) k.primesBelow)
  rw [hs] at eq
  exact (card_le_card sub).trans (card_image_le.trans (by unfold bill;omega))

set_option maxHeartbeats 2800000 in
theorem support_count (hs : k.primesBelow.card = 6) (hi : i ∈ own J) :
    (own J).card ≤ 7-(bill J i).card := by
  have m := bill_count hs i J
  have a := card_erase_add_one hi
  have b : (bill J i).card ≤ 6 := (card_le_card (filter_subset ..)).trans hs.le
  omega

set_option maxHeartbeats 2800000 in
theorem moved_count (hs : k.primesBelow.card = 6) (hi : i ∈ own J)
    (j : Fin k) {Q : Finset ℕ} (hq : Q ⊆ bill J j) :
    (own J).card ≤ maxcount i.val j.val (bill J i) Q := by
  unfold maxcount
  split
  · exact support_count hs hi
  next hn =>
    have ne : j ≠ i := fun h => hn (Or.inl (congrArg Fin.val h.symm))
    have hq' : Q.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (fun h => hn (Or.inr h)))
    obtain ⟨p,hp⟩ := hq'
    have hj : j ∈ (own J).erase i :=
      mem_erase.mpr ⟨ne,mem_image.mpr ⟨p,mem_filter.mp (hq hp)⟩⟩
    let s := k.primesBelow \ bill J i
    have qs : Q ⊆ s := by
      intro a ha
      obtain ⟨m,e⟩ := mem_filter.mp (hq ha)
      exact mem_sdiff.mpr ⟨m, fun hx => ne (e.symm.trans (mem_filter.mp hx).2)⟩
    have sub : ((own J).erase i).erase j ⊆ (s \ Q).image J := by
      intro a ha
      obtain ⟨d,h⟩ := mem_erase.mp ha
      obtain ⟨e,h⟩ := mem_erase.mp h
      obtain ⟨x,m,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨m,fun ht => e (mem_filter.mp ht).2⟩, fun ht => d (mem_filter.mp (hq ht)).2⟩)
    have aa := card_erase_add_one hi
    have ab := card_erase_add_one hj
    have ac := card_sdiff_add_card_eq_card qs
    have ad : s.card + (bill J i).card = 6 := (card_sdiff_add_card_eq_card
      (show bill J i ⊆ k.primesBelow from filter_subset ..)).trans hs
    have ae := (card_le_card sub).trans card_image_le
    omega

set_option maxHeartbeats 2800000 in
theorem all_full (J : ℕ → Fin k) : ∏ i ∈ own J, full J i ∣ (k-1).factorial := by
  have e := prod_fiberwise_of_maps_to
      (show ∀ p ∈ k.primesBelow, J p ∈ own J from fun p hp => mem_image_of_mem J hp)
      (fun p => p^((k-1).factorial.factorization p))
  exact e.dvd.trans (subprod _ (Nat.factorial_pos _))

set_option maxHeartbeats 2800000 in
theorem full_le {α : Type} (f : α → ℕ) (s : Finset α)
    (h : ∀ a ∈ s, 11 ≤ f a) : ∑ a ∈ s, f a ≤ ∏ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s na ih =>
    rw [sum_insert na,prod_insert na]
    have fa := h _ (mem_insert_self a s)
    have fs : ∀ b ∈ s, 11 ≤ f b := fun b hb => h _ (mem_insert_of_mem hb)
    rcases s.eq_empty_or_nonempty with rfl|⟨b,hb⟩
    · simp
    have ps : 11 ≤ ∏ x ∈ s, f x := (fs b hb).trans
      (Nat.le_of_dvd (Finset.prod_pos (fun x hx => by have := fs x hx;omega))
        (dvd_prod_of_mem f hb))
    have hsum := ih fs
    nlinarith

set_option maxHeartbeats 2800000 in
theorem sharper {α : Type} (f : α → ℕ) (s : Finset α)
    (h : ∀ a ∈ s, 11 ≤ f a) (hs : 2 ≤ s.card) :
    ∑ a ∈ s, f a ≤ (∏ a ∈ s, f a) / 11 + 55 := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < s.card)
  have c := card_erase_add_one ha
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (s.erase a).card)
  have fs : ∀ x ∈ s.erase a, 11 ≤ f x := fun x hx => h _ (mem_erase.mp hx).2
  have ps : 11 ≤ ∏ x ∈ s.erase a, f x := (fs b hb).trans
    (Nat.le_of_dvd (Finset.prod_pos (fun x hx => by have := fs x hx;omega))
      (dvd_prod_of_mem f hb))
  have hsum := full_le f (s.erase a) fs
  have fa := h _ ha
  have q : 11*(f a+∏ x ∈ s.erase a, f x) ≤ f a*(∏ x ∈ s.erase a, f x)+121 := by nlinarith
  rw [← add_sum_erase _ _ ha,← mul_prod_erase _ _ ha]
  omega

set_option maxHeartbeats 2800000 in
theorem rest_bound (hs : k.primesBelow.card = 6)
    (hp : ∀ p ∈ k.primesBelow, 11 ≤ p ^ ((k-1).factorial.factorization p))
    (peak : Peak J i) :
    ∑ j ∈ (own J).erase i, cost J j ≤ extra k i.val (bill J i) (own J).card := by
  let s := (own J).erase i
  have ub : ∀ j ∈ s, 11 ≤ full J j := by
    intro j hj
    obtain ⟨p,hm⟩ := listed (mem_erase.mp hj).2
    exact (hp p (mem_filter.mp hm).1).trans (Nat.le_of_dvd (keypos _ _) (dvd_prod_of_mem _ hm))
  have sum : ∑ j ∈ s, cost J j ≤ ∑ j ∈ s, full J j :=
    sum_le_sum fun j _ => Nat.le_of_dvd (keypos _ _) (Nat.gcd_dvd_right _ _)
  have prod : ∏ j ∈ s, full J j ≤ (k-1).factorial / key k (bill J i) := by
    apply (Nat.le_div_iff_mul_le (keypos _ _)).mpr
    rw [mul_comm]
    exact (mul_prod_erase _ _ peak.1).le.trans (Nat.le_of_dvd (Nat.factorial_pos _) (all_full J))
  refine le_min ?_ ?_
  · calc
      _ ≤ ∑ _j ∈ s, cost J i := sum_le_sum fun j hj => peak.2 j (mem_erase.mp hj).2
      _ = s.card * cost J i := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (bill_count hs i J)
  · split
    · exact ((sum.trans (full_le _ _ ub)).trans prod).trans (Nat.le_add_right _ _)
    next nt =>
      have c := card_erase_add_one peak.1
      have le : 2 ≤ s.card := by unfold s;omega
      exact (sum.trans (sharper _ _ ub le)).trans (Nat.add_le_add_right
        (Nat.div_le_div_right prod) _)
end Scale

open Finset
namespace Scale


-- Adapted from SunSelection, SunPrefer and SunWindow in the Patterson development.
def deviation (K i : ℕ) := gap (2*i) K
def Maxima {k : ℕ} (r : ℕ) (J : ℕ → Fin k) : Prop :=
  ∀ p : ℕ, ∀ i : Fin k,
    (r+i.val).factorization p ≤ (r+(J p).val).factorization p

set_option maxHeartbeats 2800000 in
theorem choose_max {k : ℕ} (r : ℕ) (hk : 0 < k) : ∃ J : ℕ → Fin k, Maxima r J := by
  have n : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  have ex (p : ℕ) : ∃ j : Fin k, ∀ i : Fin k,
      (r+i.val).factorization p ≤ (r+j.val).factorization p := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i : Fin k => (r+i.val).factorization p) n
    exact ⟨j,fun i => hj i (mem_univ _)⟩
  exact ⟨fun p => (ex p).choose, fun p => (ex p).choose_spec⟩

variable {k r p a : ℕ} {J : ℕ → Fin k} {f : ℕ → ℕ}

def Pref (r : ℕ) (f : ℕ → ℕ) (J : ℕ → Fin k) : Prop :=
  ∀ p : ℕ, ∀ i : Fin k, f i.val < f (J p).val →
    (r+i.val).factorization p < (r+(J p).val).factorization p

set_option maxHeartbeats 2800000 in
theorem prefer (r : ℕ) (f : ℕ → ℕ) (pk : 0 < k) :
    ∃ J : ℕ → Fin k, Maxima r J ∧ Pref r f J := by
  obtain ⟨B,hB⟩ := choose_max r pk
  let x := fun p (i : Fin k) => (r+i.val).factorization p
  have ex (p : ℕ) : ∃ j : Fin k,
      (∀ i, x p i ≤ x p j) ∧ (∀ i : Fin k, f i.val < f j.val → x p i < x p j) := by
    let U := univ.filter (fun i => x p i = x p (B p))
    have ne : U.Nonempty := ⟨B p,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    obtain ⟨j,hj,least⟩ := exists_min_image U (fun i => f i.val) ne
    have eq := (mem_filter.mp hj).2
    have h (i) : x p i ≤ x p j := (hB p i).trans eq.ge
    refine ⟨j,h,fun i l => lt_of_le_of_ne (h i) ?_⟩
    intro e
    exact l.not_ge (least i (mem_filter.mpr ⟨mem_univ _,e.trans eq⟩))
  exact ⟨fun p => (ex p).choose,fun p => (ex p).choose_spec.1,
    fun p => (ex p).choose_spec.2⟩

set_option maxHeartbeats 2800000 in
theorem among {H : ℕ} (pos : 0 < H) (le : H ≤ k) (r : ℕ) :
    ∃ j : Fin k, H ∣ r+j.val := by
  by_cases d : r%H = 0
  · exact ⟨⟨0,by omega⟩, Nat.dvd_of_mod_eq_zero d⟩
  have b := Nat.mod_lt r pos
  refine ⟨⟨H-r%H,by omega⟩,r/H+1,?_⟩
  change r+(H-r%H) = _
  rw [Nat.mul_add,Nat.mul_one]
  have e := Nat.mod_add_div r H
  omega

set_option maxHeartbeats 2800000 in
theorem gets_from (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J) (i : Fin k)
    (div : p^a ∣ r+i.val) : p^a ∣ r+(J p).val :=
  (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mpr
    (((hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp div).trans (mx p i))

set_option maxHeartbeats 2800000 in
theorem gets_power (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (le : p^a ≤ k) : p^a ∣ r+(J p).val := by
  obtain ⟨i,hi⟩ := among (pow_pos hp.pos _) le r
  exact gets_from hr hp mx i hi

set_option maxHeartbeats 2800000 in
theorem gets_more (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (pick : Pref r f J) (le : p^a ≤ k)
    (other : ∃ i : Fin k, f i.val < f (J p).val ∧
      (i.val = (J p).val+p^a ∨ (J p).val = i.val+p^a)) :
    p*p^a ∣ r+(J p).val := by
  obtain ⟨i,less,e⟩ := other
  have dv := gets_power hr hp mx le
  have d : p^a ∣ r+i.val := by
    rcases e with e|e
    · rw [e,← Nat.add_assoc]
      exact dvd_add dv (dvd_refl _)
    · rw [e,← Nat.add_assoc] at dv
      exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr dv
  have t := (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp d
  rw [mul_comm,← pow_succ]
  exact (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mpr
    (t.trans_lt (pick p i less))

def against (j x : ℕ) := if j=x then 1 else 0

set_option maxHeartbeats 2800000 in
theorem center_more (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (pick : Pref r (deviation (k-1)) J) (le : p^a ≤ k)
    (far : p^a < deviation (k-1) (J p).val) : p*p^a ∣ r+(J p).val := by
  apply gets_more hr hp mx pick le
  have pp := pow_pos hp.pos a
  unfold deviation gap at *
  by_cases b : 2*(J p).val ≤ k-1
  · refine ⟨⟨(J p).val+p^a,by omega⟩,?_,Or.inl rfl⟩
    dsimp only
    omega
  · refine ⟨⟨(J p).val-p^a,by omega⟩,?_,Or.inr ?_⟩ <;> dsimp only <;> omega

set_option maxHeartbeats 2800000 in
theorem against_more (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (pick : Pref r (against (J p).val) J) (le : p^a ≤ k)
    (near : p^a ≤ max (J p).val (k-1-(J p).val)) : p*p^a ∣ r+(J p).val := by
  apply gets_more hr hp mx pick le
  have pp := pow_pos hp.pos a
  by_cases b : p^a ≤ (J p).val
  · refine ⟨⟨(J p).val-p^a,by omega⟩,?_,Or.inr ?_⟩
    · simp [against, show (J p).val ≠ (J p).val-p^a by omega]
    · dsimp only
      omega
  · refine ⟨⟨(J p).val+p^a,by omega⟩,?_,Or.inl rfl⟩
    simp [against,hp.ne_zero]

set_option maxHeartbeats 2800000 in
theorem gap_dvd {m a i j r : ℕ} (hi : a ∣ m*(r+i)) (hj : a ∣ m*(r+j)) :
    a ∣ m*gap i j := by
  unfold gap
  rw [Nat.mul_add]
  apply dvd_add
  · simpa only [← Nat.mul_sub,Nat.add_sub_add_left] using Nat.dvd_sub hi hj
  · simpa only [← Nat.mul_sub,Nat.add_sub_add_left] using Nat.dvd_sub hj hi

set_option maxHeartbeats 2800000 in
theorem gap_back {m a i j r : ℕ} (hi : a ∣ m*(r+i)) (d : a ∣ m*gap i j) :
    a ∣ m*(r+j) := by
  by_cases ord : i ≤ j
  · rw [show gap i j = j-i by unfold gap;omega] at d
    rw [show r+j = (r+i)+(j-i) by omega,Nat.mul_add]
    exact dvd_add hi d
  · rw [show gap i j = i-j by unfold gap;omega] at d
    rw [show r+i = (r+j)+(i-j) by omega,Nat.mul_add] at hi
    exact (Nat.dvd_add_iff_left d).mpr hi


set_option maxHeartbeats 2800000 in
theorem at_distance (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J) (j : Fin k) :
    p^((r+j.val).factorization p) ∣ gap (J p).val j.val := by
  have d := Nat.ordProj_dvd (r+j.val) p
  have h := gets_from hr hp mx j d
  simpa only [one_mul] using gap_dvd (m:=1) (by simpa only [one_mul] using h :
    p^((r+j.val).factorization p) ∣ 1*(r+(J p).val))
    (by simpa only [one_mul] using d : p^((r+j.val).factorization p) ∣ 1*(r+j.val))

set_option maxHeartbeats 2800000 in
theorem lower_unique (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J) (j : Fin k)
    (ne : J p ≠ j) :
    p^((r+j.val).factorization p) ≤ max j.val (k-1-j.val) := by
  have hn : (J p).val ≠ j.val := fun h => ne (Fin.ext h)
  exact (Nat.le_of_dvd (by unfold gap;omega : 0 < gap (J p).val j.val)
    (at_distance hr hp mx j)).trans (by unfold gap;omega)

set_option maxHeartbeats 2800000 in
theorem initial_ok (hr : 0 < r) (mx : Maxima r J) (pick : Pref r (deviation (k-1)) J)
    (i : Fin k) : Initial k i.val (bill J i) ((r+i.val).factorization) := by
  intro q hq
  have hp := Nat.prime_of_mem_primesBelow hq
  have le : q^Nat.log q k ≤ k := Nat.pow_log_le_self q (by have := i.isLt;omega)
  have eq : q ∈ bill J i ↔ J q = i := by simp [bill,hq]
  rw [eq]
  constructor
  · intro e
    subst i
    refine ⟨(hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp
      (gets_power hr hp mx le), fun far => ?_⟩
    apply (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp
    rw [pow_succ,mul_comm]
    exact center_more hr hp mx pick le far
  · exact lower_unique hr hp mx i

set_option maxHeartbeats 2800000 in
theorem allowed_ok (hr : 0 < r) (mx : Maxima r J) (j : Fin k)
    (pick : Pref r (against j.val) J) (hp : p.Prime) :
    allowed k j.val (J p).val p ((r+j.val).factorization p) := by
  have le : p^Nat.log p k ≤ k := Nat.pow_log_le_self p (by have := j.isLt;omega)
  have h := gets_power hr hp mx le
  unfold allowed
  split
  next eq =>
    have e := Fin.ext eq
    subst j
    refine ⟨(hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp h, fun far => ?_⟩
    apply (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp
    rw [pow_succ,mul_comm]
    exact against_more hr hp mx pick le far
  next _ =>
    refine ⟨at_distance hr hp mx j, ?_⟩
    intro short d
    have h' := (pow_dvd_pow p short).trans h
    have fails := gap_back (m:=1)
      (by simpa only [one_mul] using h' : p^((r+j.val).factorization p+1) ∣ 1*(r+(J p).val))
      (by simpa only [one_mul] using d : p^((r+j.val).factorization p+1) ∣ 1*gap (J p).val j.val)
    rw [one_mul] at fails
    have no := (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp fails
    omega

set_option maxHeartbeats 2800000 in
theorem residue_update {m d y t : ℕ} (hd : 0 < d) (hm : 0 < m) (hy : 0 < y) (ht : 0 < t)
    (eq : d*y=m*t) (p : ℕ) : y.factorization p + d.factorization p - m.factorization p =
      t.factorization p := by
  have e := congrArg (fun a : ℕ => a.factorization p) eq
  rw [Nat.factorization_mul hd.ne' hy.ne',Nat.factorization_mul hm.ne' ht.ne',
    Finsupp.add_apply,Finsupp.add_apply] at e
  omega
end Scale

open Finset
namespace Scale


def Near (K n r S T u v : ℕ) : Prop :=
  (2*r+K)*T + u ≤ 2*n + v + S ∧ 2*n + v ≤ (2*r+K)*T + u + S

-- Nearest-start argument adapted from SunRescale.
set_option maxHeartbeats 2800000 in
theorem begin_at {k n S : ℕ} (hk : 3 ≤ k) (hn : k.factorial ≤ n)
    (ps : 0 < S) (lim : S ≤ (k-1).factorial) :
    ∃ r : ℕ, 0 < r ∧ Near (k-1) n r S S 0 0 := by
  have h : k*(k-1).factorial = k.factorial := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using (Nat.factorial_succ (k-1)).symm
  have bound := (Nat.mul_le_mul_left k lim).trans (h.le.trans hn)
  let r := (2*n+S-(k-1)*S)/(2*S)
  have h2 : 0 < 2*S := by omega
  have hx : (k-1)*S + S = k*S := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have he := Nat.mod_add_div (2*n+S-(k-1)*S) (2*S)
  have ht := Nat.mod_lt (2*n+S-(k-1)*S) h2
  change _ + 2*S*r = _ at he
  have p : 0 < r := (Nat.le_div_iff_mul_le h2).mpr (by omega)
  rw [show 2*S*r = 2*r*S by ring] at he
  refine ⟨r,p,?_⟩
  unfold Near
  simp only [Nat.add_mul]
  constructor <;> omega

set_option maxHeartbeats 2800000 in
theorem rational {K n r S m d i j : ℕ} (hk : 4 ≤ K) (hn : (K+1).factorial ≤ n)
    (cp : Near K n r S S 0 0) (ps : 0 < S) (hm : 0 < m) (hd : 0 < d)
    (div : d ∣ S) (dv : m ∣ r+i)
    (bound : m*(S/d) ≤ K.factorial)
    (fit : S + gap (2*j*(m*(S/d)) + K*S) (K*(m*(S/d)) + 2*i*S) ≤ 4*(m*(S/d))) :
    ∃ t : ℕ, 0 < t ∧ d*(r+i) = m*(t+j) ∧
      Near K n t S (m*(S/d)) (2*j*(m*(S/d)) + K*S) (K*(m*(S/d)) + 2*i*S) := by
  let T := m*(S/d)
  have pt : 0 < T := Nat.mul_pos hm (Nat.div_pos (Nat.le_of_dvd ps div) hd)
  have ss : d*(S/d)=S := Nat.mul_div_cancel' div
  obtain ⟨q,eq⟩ := dvd_mul_of_dvd_right dv d
  have tq : q*T = (r+i)*S := by
    calc
      q*T = m*q*(S/d) := by unfold T;ring
      _ = d*(r+i)*(S/d) := by rw [eq]
      _ = (r+i)*S := by rw [mul_comm d,mul_assoc,ss]
  have big : (K+1)*T ≤ n := by
    rw [Nat.factorial_succ] at hn
    exact (Nat.mul_le_mul_left (K+1) bound).trans hn
  have hq : j < q := by
    by_contra! no
    have b := Nat.mul_le_mul_right T no
    have z : 2*j*T+K*S+S ≤ K*T+2*i*S+4*T := by
      unfold gap at fit
      change S + (2*j*T+K*S-(K*T+2*i*S)+(K*T+2*i*S-(2*j*T+K*S))) ≤ 4*T at fit
      omega
    have z' := Nat.mul_le_mul_right T hk
    nlinarith only [cp.2,b,tq,z,z',big,pt]
  let t := q-j
  have qeq : t+j=q := Nat.sub_add_cancel hq.le
  refine ⟨t,Nat.sub_pos_of_lt hq,by rw [qeq,eq],?_⟩
  have eq' : (2*t+K)*T + (2*j*T+K*S) = (2*r+K)*S + (K*T+2*i*S) := by
    rw [← qeq] at tq
    nlinarith only [tq]
  unfold Near
  change (2*t+K)*T + (2*j*T+K*S) ≤ 2*n + (K*T+2*i*S) + S ∧
    2*n + (K*T+2*i*S) ≤ (2*t+K)*T + (2*j*T+K*S) + S
  obtain ⟨u,v⟩ := cp
  omega

set_option maxHeartbeats 2800000 in
theorem residual {K n r T S u v L U g a c e E Z : ℕ}
    (ng : g ≤ K) (near : Near K n r S T u v)
    (top : T ≤ U+c) (bot : L+c+E ≤ T)
    (hi : S+v+(g+K)*E+(g+2*a)*c ≤ g*T+u+K*c)
    (lo : S+u+(g+K)*E+(g+K)*c ≤ g*T+v+2*a*c)
    (cost : e ≤ E) (lower : a*c ≤ Z) (upper : Z ≤ a*c+K*e) :
    ∃ R B : ℕ, c+e+R=T ∧ T*r+Z+B=n ∧ L ≤ R ∧ R ≤ U ∧ K*R ≤ 2*B+g*R ∧ 2*B ≤ K*R+g*R := by
  let R := T-(c+e)
  have eq : c+e+R=T := by unfold R;omega
  have ne := Nat.mul_le_mul_left (g+K) cost
  have gR := Nat.mul_le_mul_left g eq.le
  have gR' := Nat.mul_le_mul_left g eq.ge
  have kR := Nat.mul_le_mul_left K eq.le
  have kR' := Nat.mul_le_mul_left K eq.ge
  have y : K*R+2*(T*r+Z) ≤ 2*n+g*R := by
    nlinarith only [near.1,hi,ne,upper,gR',kR]
  have z : 2*n ≤ K*R+g*R+2*(T*r+Z) := by
    have ee := Nat.mul_le_mul_left K cost
    nlinarith only [near.2,lo,ne,lower,gR',kR']
  have p := Nat.mul_le_mul_right R ng
  refine ⟨R,n-(T*r+Z),eq,?_,?_,?_,?_,?_⟩ <;> omega

variable {k : ℕ} {J : ℕ → Fin k} {i : Fin k}

set_option maxHeartbeats 2800000 in
theorem charged_sum (h : i ∈ own J) :
    (∑ j, paid J j) = cost J i + ∑ j ∈ (own J).erase i, cost J j := by
  unfold paid
  rw [add_sum_erase _ _ h, ← Finset.sum_filter]
  simp

set_option maxHeartbeats 2800000 in
theorem charged_moment (h : i ∈ own J) :
    i.val * cost J i ≤ ∑ j, j.val * paid J j ∧
    (∑ j, j.val * paid J j) ≤ i.val*cost J i + (k-1)*(∑ j ∈ (own J).erase i, cost J j) := by
  have eq : (∑ j, j.val * paid J j) = ∑ j ∈ own J, j.val * cost J j := by
    simp only [paid,mul_ite,mul_zero]
    rw [← Finset.sum_filter]
    simp
  rw [eq,← add_sum_erase _ _ h, Finset.mul_sum]
  refine ⟨Nat.le_add_right _ _,Nat.add_le_add_left (sum_le_sum ?_) _⟩
  intro j _
  exact Nat.mul_le_mul_right _ (show j.val ≤ k-1 by omega)

set_option maxHeartbeats 2800000 in
theorem support (J : ℕ → Fin k) : univ.filter (fun i => paid J i ≠ 0) = own J := by
  ext i
  simp [paid, (costpos J i).ne']
end Scale

open Finset
namespace Scale

def Selection15 : Prop := ∀ n : ℕ, (15:ℕ).factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ (a : Fin 15 → ℕ) (R B : ℕ),
      (∀ i, a i ≠ 0 → a i ∣ i.val.factorial * (14-i.val).factorial) ∧
      (∀ p : ℕ, p.Prime → p < 15 → p ≠ 13 → ∃ j : Fin 15, a j ≠ 0 ∧
        (∀ i : Fin 15, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (14-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) + R ≤ (14:ℕ).factorial ∧
      ((∑ i, a i) + R)*r + (∑ i, i.val * a i) + B = n ∧
      (let P := (univ.filter (fun i => a i ≠ 0)).card
       ((∃ j : Fin 15, a j ≠ 0 ∧
          (∀ i : Fin 15, (r+i.val).factorization 13 ≤ (r+j.val).factorization 13) ∧
          13 ^ (j.val.factorial * (14-j.val).factorial).factorization 13 ∣ a j) ∧
        ((P ≤ 5 ∧ 180000 ≤ R ∧ R ≤ 6900000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 17*R) ∨
         (P ≤ 4 ∧ 550000 ≤ R ∧ R ≤ 25000000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 17*R) ∨
         (P ≤ 4 ∧ 680000 ≤ R ∧ R ≤ 14000000 ∧ 10*R ≤ 2*B ∧ 2*B ≤ 18*R) ∨
         (P ≤ 3 ∧ 900000 ≤ R ∧ R ≤ 190000000 ∧ 8*R ≤ 2*B ∧ 2*B ≤ 20*R))) ∨
       (P = 5 ∧ 180000 ≤ R ∧ R ≤ 5900000 ∧ 12*R ≤ 2*B ∧ 2*B ≤ 16*R ∧
        ∃ t : Fin 15, 2 ≤ t.val ∧ t.val ≤ 12 ∧ a t = 0 ∧
          (∀ i : Fin 15, 13 ∣ r+i.val ↔ i = t)))
end Scale

open Finset
namespace Scale

def Limit15 (g L U h : ℕ) : Prop :=
  (g = 3 ∧ L = 180000 ∧ U = 6900000 ∧ h ≤ 5) ∨
  (g = 3 ∧ L = 550000 ∧ U = 25000000 ∧ h ≤ 4) ∨
  (g = 4 ∧ L = 680000 ∧ U = 14000000 ∧ h ≤ 4) ∨
  (g = 6 ∧ L = 900000 ∧ U = 190000000 ∧ h ≤ 3)

def Pass15 (S T u v i : ℕ) (b : Finset ℕ) (h : ℕ) : Prop :=
  ∀ P : ℕ, P ≤ h → ∃ g L U : ℕ, Limit15 g L U P ∧
    let c := price 15 i b
    let E := extra 15 i b P
    T ≤ U+c ∧ L+c+E ≤ T ∧
    S + v + (g+14)*E + (g+2*i)*c ≤ g*T + u + 14*c ∧
    S + u + (g+14)*E + (g+14)*c ≤ g*T + v + 2*i*c

def Table15 (S : ℕ) : Prop :=
  let k := 15
  ∀ i : ℕ, i < k → ∀ b : Finset ℕ, b ⊆ k.primesBelow → b.Nonempty →
    (13 ∈ b → 2 ≤ i ∧ i ≤ 12) →
    Pass15 S S 0 0 i b (min 5 (7-b.card)) ∨
    ∀ x : ℕ → ℕ, Initial k i b x →
      ∃ m d j : ℕ, 0 < m ∧ 0 < d ∧ j < k ∧ d ∣ S ∧
        m ∣ (∏ p ∈ k.primesBelow, p ^ x p) ∧
        let T := m*(S/d)
        let u := 2*j*T + (k-1)*S
        let v := (k-1)*T + 2*i*S
        let y := fun p => x p + d.factorization p - m.factorization p
        T ≤ (k-1).factorial ∧ S + gap u v ≤ 4*T ∧
        ∃ Q : Finset ℕ, Q ⊆ k.primesBelow ∧
          (∀ p ∈ Q, max j (k-1-j) < p^(y p)) ∧
          ∀ a : ℕ, a < k → ∀ B : Finset ℕ, B ⊆ k.primesBelow → B.Nonempty →
            (∀ p ∈ B, allowed k j a p (y p)) →
            (a = j → Q ⊆ B) → price k j Q ≤ price k a B →
            Pass15 S T u v a B (maxcount a j B Q)
end Scale

open Finset
namespace Scale

def Done15 (n : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ (a : Fin 15 → ℕ) (R B : ℕ),
      (∀ i, a i ≠ 0 → a i ∣ i.val.factorial * (14-i.val).factorial) ∧
      (∀ p : ℕ, p.Prime → p < 15 → p ≠ 13 → ∃ j : Fin 15, a j ≠ 0 ∧
        (∀ i : Fin 15, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (14-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) + R ≤ (14:ℕ).factorial ∧
      ((∑ i, a i) + R)*r + (∑ i, i.val * a i) + B = n ∧
      (let P := (univ.filter (fun i => a i ≠ 0)).card
       ((∃ j : Fin 15, a j ≠ 0 ∧
          (∀ i : Fin 15, (r+i.val).factorization 13 ≤ (r+j.val).factorization 13) ∧
          13 ^ (j.val.factorial * (14-j.val).factorial).factorization 13 ∣ a j) ∧
        ((P ≤ 5 ∧ 180000 ≤ R ∧ R ≤ 6900000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 17*R) ∨
         (P ≤ 4 ∧ 550000 ≤ R ∧ R ≤ 25000000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 17*R) ∨
         (P ≤ 4 ∧ 680000 ≤ R ∧ R ≤ 14000000 ∧ 10*R ≤ 2*B ∧ 2*B ≤ 18*R) ∨
         (P ≤ 3 ∧ 900000 ≤ R ∧ R ≤ 190000000 ∧ 8*R ≤ 2*B ∧ 2*B ≤ 20*R))) ∨
       (P = 5 ∧ 180000 ≤ R ∧ R ≤ 5900000 ∧ 12*R ≤ 2*B ∧ 2*B ≤ 16*R ∧
        ∃ t : Fin 15, 2 ≤ t.val ∧ t.val ≤ 12 ∧ a t = 0 ∧
          (∀ i : Fin 15, 13 ∣ r+i.val ↔ i = t)))

set_option maxHeartbeats 2800000 in
theorem six15 : (15:ℕ).primesBelow.card = 6 := by decide +kernel

set_option maxHeartbeats 2800000 in
theorem full15 : ∀ p ∈ (15:ℕ).primesBelow, 11 ≤ p ^ ((14:ℕ).factorial.factorization p) :=
  by decide +kernel

set_option maxHeartbeats 2800000 in
theorem finish15 {n r S T u v : ℕ} {J : ℕ → Fin 15} {i : Fin 15}
    (hr : 0 < r) (mx : Maxima r J) (top : Peak J i)
    (near : Near 14 n r S T u v) (lim : T ≤ (14:ℕ).factorial)
    {h : ℕ} (count : (own J).card ≤ h)
    (pass : Pass15 S T u v i.val (bill J i) h) :
    Done15 n := by
  obtain ⟨g,L,U,b,h1,h2,h3,h4⟩ := pass (own J).card count
  have hg : g ≤ 14 := by unfold Limit15 at b;omega
  obtain ⟨R,B,total,eq,lo,hi,x,y⟩ := residual hg near h1 h2 h3 h4
    (rest_bound six15 full15 top) (charged_moment top.1).1 (charged_moment top.1).2
  refine ⟨r,hr,paid J,R,B,?_,?_,?_,?_,?_⟩
  · intro a ha
    unfold paid at ha ⊢
    split
    · exact Nat.gcd_dvd_left _ _
    next no => exact (ha (if_neg no)).elim
  · intro p hp lp _
    have hh := Nat.mem_primesBelow.mpr ⟨lp,hp⟩
    have atp : paid J (J p) = cost J (J p) := if_pos (mem_image_of_mem J hh)
    refine ⟨J p,?_,mx p,?_⟩
    · rw [atp]
      exact (costpos J _).ne'
    · rw [atp]
      exact charge_dvd J hh
  · rw [charged_sum top.1]
    exact total.le.trans lim
  · rw [charged_sum top.1]
    change cost J i + _ + R = T at total
    rw [total]
    exact eq
  · rw [support]
    refine Or.inl ⟨?_,?_⟩
    · have hh : 13 ∈ (15:ℕ).primesBelow := by decide +kernel
      have atp : paid J (J 13) = cost J (J 13) := if_pos (mem_image_of_mem J hh)
      refine ⟨J 13,?_,mx 13,?_⟩
      · rw [atp]
        exact (costpos J _).ne'
      · rw [atp]
        exact charge_dvd J hh
    · rcases b with ⟨rfl,rfl,rfl,p⟩ | ⟨rfl,rfl,rfl,p⟩ | ⟨rfl,rfl,rfl,p⟩ | ⟨rfl,rfl,rfl,p⟩ <;> omega

def Safe15 (r : ℕ) : Prop := 1 ≤ r%13 ∧ r%13 ≤ 11

set_option maxHeartbeats 2800000 in
theorem pick15 (n : ℕ) (hn : (15:ℕ).factorial ≤ n) :
    ∃ S r : ℕ, (S=4989600 ∨ S=3326400) ∧ 0 < r ∧ Safe15 r ∧ Near 14 n r S S 0 0 := by
  obtain ⟨r,hr,c⟩ := begin_at (S:=4989600) (by decide) hn (by decide) (by decide)
  by_cases h : Safe15 r
  · exact ⟨4989600,r,Or.inl rfl,hr,h,c⟩
  obtain ⟨t,ht,d⟩ := begin_at (S:=3326400) (by decide) hn (by decide) (by decide)
  refine ⟨3326400,t,Or.inr rfl,ht,?_,d⟩
  unfold Near at c d
  have z : 3*r+5 ≤ 2*t ∧ 2*t ≤ 3*r+9 := by omega
  clear c d hn hr ht
  unfold Safe15 at h ⊢
  omega

set_option maxHeartbeats 2800000 in
theorem unique15 {r : ℕ} (hr : Safe15 r) {i : Fin 15} (hit : 13 ∣ r+i.val) :
    2 ≤ i.val ∧ i.val ≤ 12 ∧ ∀ j : Fin 15, 13 ∣ r+j.val ↔ j=i := by
  unfold Safe15 at hr
  have h := i.isLt
  refine ⟨by omega,by omega,?_⟩
  intro j
  constructor
  · intro d
    have t := j.isLt
    exact Fin.ext (by omega)
  · rintro rfl
    exact hit

set_option maxHeartbeats 2800000 in
theorem special_numbers {M Z n r S : ℕ}
    (rangeS : S = 4989600 ∨ S = 3326400) (near : Near 14 n r S S 0 0)
    (costb : M ≤ 30720) (moment : Z ≤ 14*M) :
    ∃ R B : ℕ, M + R = S ∧ 180000 ≤ R ∧ R ≤ 5900000 ∧
      S*r + Z + B = n ∧ 12*R ≤ 2*B ∧ 2*B ≤ 16*R := by
  unfold Near at near
  refine ⟨S-M,n-(S*r+Z),?_⟩
  rcases rangeS with rfl|rfl <;> omega

set_option maxHeartbeats 2800000 in
theorem prime_lim15 : ∀ p ∈ (15:ℕ).primesBelow, key 15 {p} ≤ 2048 := by
  simp only [key,prod_singleton]
  decide +kernel

section
variable {k : ℕ} {J : ℕ → Fin k}
def omitSite (J : ℕ → Fin k) (t i : Fin k) := if i = t then 0 else paid J i

set_option maxHeartbeats 2800000 in
theorem omit_support (J : ℕ → Fin k) (t : Fin k) :
    univ.filter (fun i => omitSite J t i ≠ 0) = (own J).erase t := by
  rw [← support]
  ext i
  by_cases e : i = t <;> simp [omitSite,e]

set_option maxHeartbeats 2800000 in
theorem omit_div {i t : Fin k} (ha : omitSite J t i ≠ 0) : omitSite J t i ∣ cap k i.val := by
  unfold omitSite paid at ha ⊢
  by_cases ht : i=t
  · exact (ha (if_pos ht)).elim
  rw [if_neg ht] at ha ⊢
  by_cases h : i ∈ own J
  · rw [if_pos h]
    exact Nat.gcd_dvd_left _ _
  exact (ha (if_neg h)).elim

set_option maxHeartbeats 2800000 in
theorem omit_value {p q : ℕ} (hp : p ∈ k.primesBelow) (hq : q ∈ k.primesBelow)
    (ne : p ≠ q) (inj : Set.InjOn J (↑k.primesBelow : Set ℕ)) :
    omitSite J (J q) (J p) = cost J (J p) := by
  unfold omitSite paid
  rw [if_neg (show J p ≠ J q from fun h => ne (inj hp hq h)), if_pos (show J p ∈ own J from mem_image_of_mem J hp)]

set_option maxHeartbeats 2800000 in
theorem omit_bound {t i : Fin k} {u : ℕ}
    (one : ∀ p ∈ k.primesBelow, key k {p} ≤ u)
    (inj : Set.InjOn J (↑k.primesBelow : Set ℕ)) : omitSite J t i ≤ u := by
  unfold omitSite paid
  by_cases ht : i = t
  · rw [if_pos ht]
    exact Nat.zero_le _
  rw [if_neg ht]
  by_cases o : i ∈ own J
  · rw [if_pos o]
    obtain ⟨p,hp,rfl⟩ := mem_image.mp o
    have e : bill J (J p) = {p} := by
      ext q
      rw [mem_singleton,bill,mem_filter]
      exact ⟨fun h => inj h.1 hp h.2, by rintro rfl;exact ⟨hp,rfl⟩⟩
    unfold cost price
    rw [e]
    exact (Nat.le_of_dvd (keypos k {p}) (Nat.gcd_dvd_right _ _)).trans (one p hp)
  rw [if_neg o]
  exact Nat.zero_le _

set_option maxHeartbeats 2800000 in
theorem omit_count {q : ℕ} (hq : q ∈ k.primesBelow) (ct : (own J).card = 6) :
    (univ.filter (fun i => omitSite J (J q) i ≠ 0)).card = 5 := by
  rw [omit_support]
  have h : J q ∈ own J := mem_image_of_mem J hq
  have c := card_erase_add_one h
  omega

set_option maxHeartbeats 2800000 in
theorem inj_own (ct : (own J).card = k.primesBelow.card) :
    Set.InjOn J (↑k.primesBelow : Set ℕ) := by
  unfold own at ct
  exact Finset.card_image_iff.mp ct
end

set_option maxHeartbeats 2800000 in
theorem special15 {n r S : ℕ} {J : ℕ → Fin 15}
    (rangeS : S=4989600 ∨ S=3326400)
    (hr : 0 < r) (mx : Maxima r J) (ct : (own J).card = 6)
    (near : Near 14 n r S S 0 0) (safe : Safe15 r) :
    Done15 n := by
  have inj : Set.InjOn J (↑(15:ℕ).primesBelow : Set ℕ) :=
    inj_own (J:=J) (ct.trans six15.symm)
  have hit := gets_power (a:=1) hr (by decide : Nat.Prime 13) mx (by decide)
  rw [pow_one] at hit
  obtain ⟨lt,ut,uniq⟩ := unique15 safe hit
  let a := omitSite J (J 13)
  have ms : 13 ∈ (15:ℕ).primesBelow := by decide +kernel
  have count' : (univ.filter (fun i => a i ≠ 0)).card = 5 := omit_count ms ct
  have bound (i : Fin 15) : a i ≤ 2048 := omit_bound prime_lim15 inj
  have costb : ∑ i, a i ≤ 30720 := by
    calc
      _ ≤ ∑ _i : Fin 15, 2048 := sum_le_sum fun i _ => bound i
      _ = 30720 := by simp
  have moment : ∑ i, i.val * a i ≤ 14 * ∑ i, a i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (show i.val ≤ 14 by omega)
  obtain ⟨R,B,eq,lo,hi,bal⟩ := special_numbers rangeS near costb moment
  refine ⟨r,hr,a,R,B,?_,?_,?_,?_,?_⟩
  · intro i ha
    exact omit_div ha
  · intro p hp lp ne
    have hh := Nat.mem_primesBelow.mpr ⟨lp,hp⟩
    have atp : a (J p) = cost J (J p) := omit_value hh ms ne inj
    refine ⟨J p,?_,mx p,?_⟩
    · rw [atp]
      exact (costpos J _).ne'
    · rw [atp]
      exact charge_dvd J hh
  · rw [eq]
    rcases rangeS with rfl|rfl <;> decide
  · rw [eq]
    exact bal.1
  · exact Or.inr ⟨count',lo,hi,bal.2.1,bal.2.2,J 13,lt,ut,if_pos rfl,uniq⟩


set_option maxHeartbeats 2800000 in
theorem fifteen (s1 : Table15 3326400) (s2 : Table15 4989600) : Selection15 := by
  intro n hn
  obtain ⟨S,r,ds,hr,safe,cp⟩ := pick15 n hn
  have tab : Table15 S := by rcases ds with rfl|rfl;exact s2;exact s1
  have lim : S ≤ (14:ℕ).factorial := by rcases ds with rfl|rfl <;> decide
  have ps : 0 < S := by omega
  obtain ⟨J,mx,pick⟩ := prefer r (deviation 14) (by decide : 0 < 15)
  by_cases more : (own J).card ≤ 5
  case neg =>
    have c : (own J).card ≤ 6 := card_image_le.trans six15.le
    exact special15 ds hr mx (by omega) cp safe
  obtain ⟨i,peak⟩ := get_peak J (by decide)
  have anchor : 13 ∈ bill J i → 2 ≤ i.val ∧ i.val ≤ 12 := by
    intro h
    rw [←(mem_filter.mp h).2]
    have hit := gets_power (a:=1) hr (by decide : Nat.Prime 13) mx (by decide)
    rw [pow_one] at hit
    have e := unique15 safe hit
    exact ⟨e.1,e.2.1⟩
  rcases tab i.val i.isLt (bill J i) (filter_subset ..) (listed peak.1) anchor with keep|move
  · exact finish15 hr mx peak cp lim (le_min more (support_count six15 peak.1)) keep
  obtain ⟨m,d,j,hm,hd,hj,dv,ml,tl,fit,Q,qs,force,ok⟩ :=
    move _ (initial_ok hr mx pick i)
  have my : m ∣ (r+i.val) := ml.trans (subprod _ (Nat.add_pos_left hr _))
  obtain ⟨t,ht,eq,close⟩ := rational (K:=14) (by decide) hn cp ps hm hd dv my tl fit
  let j' : Fin 15 := ⟨j,hj⟩
  obtain ⟨J',mx',pick'⟩ := prefer t (against j'.val) (by decide : 0 < 15)
  obtain ⟨a,peak'⟩ := get_peak J' (by decide)
  have boost := residue_update hd hm (Nat.add_pos_left hr _) (Nat.add_pos_left ht _) eq
  have qsub : Q ⊆ bill J' j' := by
    intro p hp
    refine mem_filter.mpr ⟨qs hp,?_⟩
    by_contra no
    have large := force p hp
    dsimp only at large
    rw [boost] at large
    exact large.not_ge (lower_unique ht (Nat.prime_of_mem_primesBelow (qs hp)) mx' j' no)
  have lift : price 15 j Q ≤ cost J' a := by
    rcases Q.eq_empty_or_nonempty with hq|⟨p,hp⟩
    · have small : price 15 j Q = 1 := by simp [price,key,hq]
      rw [small]
      exact costpos J' a
    · exact (key_mono (k:=15) (i:=j) qsub).trans (peak'.2 j'
        (mem_image.mpr ⟨p,mem_filter.mp (qsub hp)⟩))
  refine finish15 ht mx' peak' close tl (moved_count six15 peak'.1 j' qsub)
    (ok a.val a.isLt (bill J' a) (filter_subset ..) (listed peak'.1) ?_ ?_ lift)
  · intro p hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    dsimp only
    rw [boost,← e]
    exact allowed_ok ht mx' j' pick' (Nat.prime_of_mem_primesBelow hp)
  · intro e
    have e' : a = j' := Fin.ext e
    rwa [e']
end Scale


-- Scott Patterson with Codex. Compact local checking of transported valuations.
open Finset
namespace Scale

def ps : Finset ℕ := {2,3,5,7,11,13}
set_option maxHeartbeats 2800000 in
theorem eqps : (15:ℕ).primesBelow = ps := by decide +kernel

def good (S T u v i : ℕ) (b : Finset ℕ) (P g L U h : ℕ) : Bool :=
  let c := price 15 i b
  let E := extra 15 i b P
  decide (P ≤ h ∧ T ≤ U+c ∧ L+c+E ≤ T ∧
    S + v + (g+14)*E + (g+2*i)*c ≤ g*T + u + 14*c ∧
    S + u + (g+14)*E + (g+14)*c ≤ g*T + v + 2*i*c)

def band (S T u v i : ℕ) (b : Finset ℕ) (h : ℕ) : Bool :=
  [min h 2,h].all (fun P =>
    (good S T u v i b P 3 180000 6900000 5 ||
    good S T u v i b P 3 550000 25000000 4 ||
    good S T u v i b P 4 680000 14000000 4 ||
    good S T u v i b P 6 900000 190000000 3))

set_option maxHeartbeats 2800000 in
theorem band_imp {S T u v i b h} (ok : band S T u v i b h = true) :
    Pass15 S T u v i b h := by
  intro P hp
  unfold band at ok
  let z := if P ≤ 2 then min h 2 else h
  have pz : P ≤ z := by dsimp [z]; split <;> omega
  have same : extra 15 i b z = extra 15 i b P := by
    have e : z ≤ 2 ↔ P ≤ 2 := by dsimp [z]; split <;> omega
    simp only [extra,e]
  have mem : z ∈ [min h 2, h] := by dsimp [z]; split <;> simp
  have yes := List.all_eq_true.mp ok z mem
  simp only [Bool.or_eq_true] at yes
  rcases yes with ((q | q) | q) | q
  · unfold good at q
    obtain ⟨hh,inside⟩ := of_decide_eq_true q
    rw [same] at inside
    exact ⟨3,180000,6900000,Or.inl ⟨rfl,rfl,rfl,pz.trans hh⟩,inside⟩
  · unfold good at q
    obtain ⟨hh,inside⟩ := of_decide_eq_true q
    rw [same] at inside
    exact ⟨3,550000,25000000,Or.inr (Or.inl ⟨rfl,rfl,rfl,pz.trans hh⟩),inside⟩
  · unfold good at q
    obtain ⟨hh,inside⟩ := of_decide_eq_true q
    rw [same] at inside
    exact ⟨4,680000,14000000,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,pz.trans hh⟩)),inside⟩
  · unfold good at q
    obtain ⟨hh,inside⟩ := of_decide_eq_true q
    rw [same] at inside
    exact ⟨6,900000,190000000,Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,pz.trans hh⟩)),inside⟩

structure Bounds where
  lo : ℕ → ℕ
  hi : ℕ → ℕ

def Bounds.holds (s : Bounds) (x : ℕ → ℕ) : Prop :=
  ∀ p ∈ ps, s.lo p ≤ x p ∧ (s.hi p ≠ 0 → x p < s.hi p)

def initialBox (i : ℕ) (b : Finset ℕ) : Bounds :=
  ⟨fun p => if p ∈ b then Nat.log p 15 + (if p^Nat.log p 15 < gap (2*i) 14 then 1 else 0) else 0,
   fun p => if p ∈ b then 0 else Nat.log p (max i (14-i)) + 1⟩

set_option maxHeartbeats 2800000 in
theorem hold_initial {i b x} (hx : Initial 15 i b x) : (initialBox i b).holds x := by
  intro p hp
  rw [← eqps] at hp
  have he := hx p hp
  have hh := (Nat.mem_primesBelow.mp hp).2
  by_cases e : p ∈ b
  · simp only [initialBox, if_pos e]
    have w := he.1 e
    change Nat.log p 15 ≤ x p ∧ (p ^ Nat.log p 15 < gap (2*i) 14 → Nat.log p 15 < x p) at w
    split <;> omega
  · simp only [initialBox, if_neg e]
    have w := he.2 e
    have lt := Nat.lt_pow_succ_log_self hh.one_lt (max i (14-i))
    refine ⟨Nat.zero_le _, fun _ => ?_⟩
    by_contra! bad
    exact (not_le.mpr lt) ((Nat.pow_le_pow_right hh.pos bad).trans w)

def shifted (s : Bounds) (m d : ℕ) : Bounds :=
  ⟨fun p => s.lo p + d.factorization p - m.factorization p,
   fun p => if s.hi p = 0 then 0 else
      (s.hi p-1 + d.factorization p - m.factorization p)+1⟩

set_option maxHeartbeats 2800000 in
theorem hold_shift {s : Bounds} {x} (hx : s.holds x) (m d : ℕ) :
    (shifted s m d).holds (fun p => x p + d.factorization p - m.factorization p) := by
  intro p hp
  obtain ⟨l,h⟩ := hx p hp
  simp only [shifted]
  split <;> omega

def possible (s : Bounds) (j a p : ℕ) : Bool :=
  if a = j then decide (s.hi p = 0 ∨ Nat.log p 15 +
      (if p ^ Nat.log p 15 ≤ max j (14-j) then 1 else 0) < s.hi p)
  else decide (p^(s.lo p) ∣ gap a j ∧
    (s.hi p = 0 ∨ Nat.log p 15 < s.hi p ∨ ¬ p^(s.hi p) ∣ gap a j))

set_option maxHeartbeats 2800000 in
theorem possible_imp {s : Bounds} {x j a p} (hx : s.holds x)
    (hp : p ∈ ps) (ha : allowed 15 j a p (x p)) : possible s j a p = true := by
  obtain ⟨l,h⟩ := hx p hp
  unfold allowed at ha
  unfold possible
  by_cases e : a = j
  · rw [if_pos e] at ha ⊢
    apply decide_eq_true
    split <;> omega
  · rw [if_neg e] at ha ⊢
    apply decide_eq_true
    refine ⟨(Nat.pow_dvd_pow p l).trans ha.1,?_⟩
    by_cases z : s.hi p = 0
    · exact Or.inl z
    by_cases u : Nat.log p 15 < s.hi p
    · exact Or.inr (Or.inl u)
    exact Or.inr (Or.inr (fun dvd => ha.2 (by omega)
      ((Nat.pow_dvd_pow p (show x p + 1 ≤ s.hi p by omega)).trans dvd)))

def forced (s : Bounds) (j : ℕ) := ps.filter (fun p => max j (14-j) < p^(s.lo p))

def dest (S T u v j : ℕ) (s : Bounds) : Bool :=
  let Q := forced s j
  decide (∀ a ∈ range 15,
    ∀ B ∈ (ps.filter (fun p => possible s j a p = true)).powerset,
    B.Nonempty → (a = j → Q ⊆ B) → price 15 j Q ≤ price 15 a B →
    band S T u v a B (maxcount a j B Q) = true)

set_option maxHeartbeats 2800000 in
theorem dest_imp {s : Bounds} {x S T u v j}
    (hx : s.holds x) (ok : dest S T u v j s = true) :
    ∃ Q : Finset ℕ, Q ⊆ (15:ℕ).primesBelow ∧
      (∀ p ∈ Q, max j (14-j) < p^(x p)) ∧
      ∀ a : ℕ, a < 15 → ∀ B : Finset ℕ, B ⊆ (15:ℕ).primesBelow → B.Nonempty →
        (∀ p ∈ B, allowed 15 j a p (x p)) →
        (a = j → Q ⊆ B) → price 15 j Q ≤ price 15 a B →
        Pass15 S T u v a B (maxcount a j B Q) := by
  simp only [eqps]
  refine ⟨forced s j, filter_subset _ _, ?_, ?_⟩
  · intro p hp
    obtain ⟨hp,hf⟩ := mem_filter.mp hp
    have prime := (Nat.mem_primesBelow.mp (eqps.symm ▸ hp : p ∈ (15:ℕ).primesBelow)).2
    exact hf.trans_le (Nat.pow_le_pow_right prime.pos (hx p hp).1)
  · intro a ha B hb he al force mx
    unfold dest at ok
    apply band_imp
    exact of_decide_eq_true ok a (mem_range.mpr ha) B (mem_powerset.mpr
      (fun p hp => mem_filter.mpr ⟨hb hp, possible_imp hx (hb hp) (al p hp)⟩)) he force mx
end Scale


open Finset
namespace Scale

inductive Plan where
| leaf (m d j : ℕ)
| split (p : ℕ) (a b : Plan)

def lowCase (s : Bounds) (p : ℕ) : Bounds :=
  ⟨s.lo,fun q => if q = p then s.lo q + 1 else s.hi q⟩
def highCase (s : Bounds) (p : ℕ) : Bounds :=
  ⟨fun q => if q = p then s.lo q + 1 else s.lo q, s.hi⟩

def test (S i : ℕ) : Plan → Bounds → Bool
  | .leaf m d j, s =>
    let T := m*(S/d)
    let u := 2*j*T + 14*S
    let v := 14*T + 2*i*S
    decide (0 < m ∧ 0 < d ∧ j < 15 ∧ d ∣ S ∧
        m ∣ (∏ p ∈ ps, p ^ s.lo p) ∧
        T ≤ (14:ℕ).factorial ∧ S + gap u v ≤ 4*T) &&
        dest S T u v j (shifted s m d)
  | .split p a b, s => test S i a (lowCase s p) && test S i b (highCase s p)

set_option maxHeartbeats 2800000 in
theorem test_imp {x : ℕ → ℕ} {S i : ℕ} (e : Plan) (s : Bounds)
    (hx : s.holds x) (ok : test S i e s = true) :
      ∃ m d j : ℕ, 0 < m ∧ 0 < d ∧ j < 15 ∧ d ∣ S ∧
        m ∣ (∏ p ∈ (15:ℕ).primesBelow, p ^ x p) ∧
        let T := m*(S/d)
        let u := 2*j*T + 14*S
        let v := 14*T + 2*i*S
        let y := fun p => x p + d.factorization p - m.factorization p
        T ≤ (14:ℕ).factorial ∧ S + gap u v ≤ 4*T ∧
        ∃ Q : Finset ℕ, Q ⊆ (15:ℕ).primesBelow ∧
          (∀ p ∈ Q, max j (14-j) < p^(y p)) ∧
          ∀ a : ℕ, a < 15 → ∀ B : Finset ℕ, B ⊆ (15:ℕ).primesBelow → B.Nonempty →
            (∀ p ∈ B, allowed 15 j a p (y p)) →
            (a = j → Q ⊆ B) → price 15 j Q ≤ price 15 a B →
            Pass15 S T u v a B (maxcount a j B Q) := by
  induction e generalizing s with
  | leaf m d j =>
    rw [test] at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hm,hd,hj,ds,dm,ht,hg⟩ := of_decide_eq_true a
    refine ⟨m,d,j,hm,hd,hj,ds,?_,ht,hg,dest_imp (hold_shift hx m d) b⟩
    rw [eqps]
    exact dm.trans (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => Nat.pow_dvd_pow p (hx p hp).1))
  | split p a b ia ib =>
    rw [test] at ok
    obtain ⟨va,vb⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : x p ≤ s.lo p
    · refine ia _ ?_ va
      intro q hq
      obtain ⟨l,u⟩ := hx q hq
      simp only [lowCase]
      split
      · subst q; omega
      · exact ⟨l,u⟩
    · refine ib _ ?_ vb
      intro q hq
      obtain ⟨l,u⟩ := hx q hq
      simp only [highCase]
      split
      · subst q; omega
      · exact ⟨l,u⟩

def atSite (S i : ℕ) (route : ℕ → Plan) : Bool :=
  decide (∀ b ∈ ps.powerset, b.Nonempty → (13 ∈ b → 2 ≤ i ∧ i ≤ 12) →
    band S S 0 0 i b (min 5 (7-b.card)) = true ∨
    test S i (route (key 15 b)) (initialBox i b) = true)

set_option maxHeartbeats 2800000 in
theorem table_imp (S : ℕ) (route : ℕ → ℕ → Plan) (ok : ∀ i : ℕ, i < 15 → atSite S i (route i) = true) :
    Table15 S := by
  intro i hi b hb he safe
  have h := ok i hi
  unfold atSite at h
  rw [eqps] at hb
  rcases of_decide_eq_true h b (mem_powerset.mpr hb) he safe with hd|ht
  · exact Or.inl (band_imp hd)
  · exact Or.inr (fun x hx => test_imp _ _ (hold_initial hx) ht)

end Scale

open Finset
namespace Scale


set_option maxHeartbeats 2800000 in
theorem reverse_price {i i' : ℕ} (e : i+i'=14) (b : Finset ℕ) :
    price 15 i b = price 15 i' b := by
  unfold price cap
  rw [show 14-i=i' by omega,show 14-i'=i by omega,mul_comm]

set_option maxHeartbeats 2800000 in
theorem reverse_pass {S T u v u' v' i i' h : ℕ} {b : Finset ℕ}
    (e : i+i'=14) (d : u+u'=v+v') (fit : Pass15 S T u v i b h) :
    Pass15 S T u' v' i' b h := by
  intro P hp
  obtain ⟨g,L,U,H,le,ge,x,y⟩ := fit P hp
  have p := reverse_price e b
  have q : extra 15 i b P = extra 15 i' b P := by unfold extra;rw [p]
  rw [p] at le
  rw [p,q] at ge x y
  refine ⟨g,L,U,H,le,ge,?_,?_⟩
  · have z := congrArg (fun t : ℕ => t * price 15 i' b) e
    nlinarith only [d,y,z]
  · have z := congrArg (fun t : ℕ => t * price 15 i' b) e
    nlinarith only [d,x,z]

set_option maxHeartbeats 2800000 in
theorem mirror_table (S : ℕ) (route : ℕ → ℕ → Plan)
    (ok : ∀ i : ℕ, i < 8 → atSite S i (route i) = true) : Table15 S := by
  intro i hi b hb he safe
  rw [eqps] at hb
  by_cases left : i < 8
  · have h := ok i left
    unfold atSite at h
    rcases of_decide_eq_true h b (mem_powerset.mpr hb) he safe with hd|ht
    · exact Or.inl (band_imp hd)
    · exact Or.inr (fun x hx => test_imp _ _ (hold_initial hx) ht)
  change i < 15 at hi
  have h := ok (14-i) (by omega)
  unfold atSite at h
  have safe' : 13 ∈ b → 2 ≤ 14-i ∧ 14-i ≤ 12 := by
    intro hh
    obtain ⟨l,h⟩ := safe hh
    omega
  rcases of_decide_eq_true h b (mem_powerset.mpr hb) he safe' with hd|ht
  · exact Or.inl (reverse_pass (by omega) (by decide) (band_imp hd))
  refine Or.inr ?_
  intro x hx
  have init : Initial 15 (14-i) b x := by
    unfold Initial at hx ⊢
    rw [show gap (2*(14-i)) (15-1) = gap (2*i) (15-1) by unfold gap;omega,
        show max (14-i) (15-1-(14-i)) = max i (15-1-i) by omega]
    exact hx
  obtain ⟨m,d,j,hm,hd,hj,ds,dm,tl,fit,Q,sub,force,final⟩ :=
    test_imp _ _ (hold_initial init) ht
  let T := m*(S/d)
  have e : 2*j*T+14*S + (2*(14-j)*T+14*S) =
      14*T+2*(14-i)*S + (14*T+2*i*S) := by
    have a : j+(14-j)=14 := by omega
    have b : (14-i)+i=14 := by omega
    nlinarith only [congrArg (fun z : ℕ => z*T) a, congrArg (fun z : ℕ => z*S) b]
  refine ⟨m,d,14-j,hm,hd,by omega,ds,dm,tl,?_,Q,sub,?_,?_⟩
  · change S + gap (2*j*T+14*S) (14*T+2*(14-i)*S) ≤ 4*T at fit
    change S + gap (2*(14-j)*T+14*S) (14*T+2*i*S) ≤ 4*T
    unfold gap at fit ⊢
    omega
  · intro p hp
    have f := force p hp
    rw [show max (14-j) (15-1-(14-j)) = max j (14-j) by omega]
    exact f
  intro a ha B hB ne al fq pr
  change a < 15 at ha
  have ec : maxcount (14-a) j B Q = maxcount a (14-j) B Q := by
    unfold maxcount
    simp only [show (14-a=j) ↔ (a=14-j) by omega]
  have res := final (14-a) (by omega) B hB ne (by
    intro p hp
    have h := al p hp
    unfold allowed at h ⊢
    simp only [show (14-a=j) ↔ (a=14-j) by omega,
      show gap (14-a) j = gap a (14-j) by unfold gap;omega,
      show max j (15-1-j) = max (14-j) (15-1-(14-j)) by omega]
    exact h) (fun eq => fq (by omega)) (by
      rw [reverse_price (i:=j) (i':=14-j) (by omega),reverse_price (i:=14-a) (i':=a) (by omega)]
      exact pr)
  rw [ec] at res
  exact reverse_pass (by omega) e res
end Scale

open Finset
namespace Scale
def jobA0 (c : ℕ) : Plan :=
  if c = 497664 then (.split 2 (.split 3 (.split 5 (.split 7 (.leaf 27 25 0) (.leaf 7 4 2)) (.leaf 5 3 2)) (.leaf 3 2 1)) (.leaf 2 1 3)) else
  if c = 12441600 then (.leaf 6 1 7) else
  if c = 24385536 then (.leaf 2 1 3) else
  if c = 2508800 then (.leaf 1 1 1) else
  if c = 609638400 then (.leaf 147 11 6) else
  if c = 5474304 then (.leaf 2 1 3) else
  if c = 563200 then (.leaf 2 1 3) else
  if c = 136857600 then (.leaf 4 1 5) else
  if c = 1103872 then (.leaf 1 1 1) else
  if c = 268240896 then (.leaf 3 1 4) else
  if c = 27596800 then (.leaf 2 1 3) else
  if c = 3274425 then (.leaf 1 1 1) else
  if c = 6706022400 then (.leaf 11 1 6) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneA0 : atSite 3326400 0 jobA0 = true := by decide +kernel

def jobA1 (c : ℕ) : Plan :=
  if c = 12441600 then (.leaf 6 1 7) else
  if c = 24385536 then (.leaf 2 1 3) else
  if c = 609638400 then (.leaf 147 11 6) else
  if c = 5474304 then (.leaf 2 1 3) else
  if c = 136857600 then (.leaf 3 1 6) else
  if c = 268240896 then (.leaf 2 1 5) else
  if c = 27596800 then (.leaf 2 1 3) else
  if c = 6706022400 then (.leaf 10 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneA1 : atSite 3326400 1 jobA1 = true := by decide +kernel

def jobA2 (c : ℕ) : Plan :=
  if c = 497664 then (.leaf 1 1 1) else
  if c = 12441600 then (.leaf 3 1 7) else
  if c = 24385536 then (.leaf 3 1 6) else
  if c = 609638400 then (.leaf 147 11 6) else
  if c = 5474304 then (.leaf 2 1 4) else
  if c = 136857600 then (.leaf 3 1 5) else
  if c = 268240896 then (.leaf 2 1 4) else
  if c = 27596800 then (.leaf 2 1 4) else
  if c = 6706022400 then (.leaf 10 1 7) else
  if c = 161740800 then (.leaf 2 1 3) else
  if c = 317011968 then (.leaf 2 1 3) else
  if c = 7925299200 then (.leaf 10 1 7) else
  if c = 71165952 then (.leaf 2 1 4) else
  if c = 1779148800 then (.leaf 3 1 5) else
  if c = 3487131648 then (.leaf 2 1 4) else
  if c = 358758400 then (.leaf 2 1 3) else
  if c = 87178291200 then (.leaf 10 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneA2 : atSite 3326400 2 jobA2 = true := by decide +kernel

def jobA3 (c : ℕ) : Plan :=
  if c = 12441600 then (.leaf 25 11 7) else
  if c = 24385536 then (.leaf 7 6 3) else
  if c = 609638400 then (.split 2 (.leaf 1 1 3) (.split 2 (.leaf 2 1 4) (.leaf 196 11 7))) else
  if c = 5474304 then (.leaf 3 2 4) else
  if c = 136857600 then (.leaf 3 1 7) else
  if c = 268240896 then (.leaf 2 1 4) else
  if c = 6706022400 then (.leaf 11 1 7) else
  if c = 161740800 then (.leaf 3 1 7) else
  if c = 7925299200 then (.leaf 13 1 7) else
  if c = 71165952 then (.leaf 2 1 5) else
  if c = 1779148800 then (.leaf 3 1 5) else
  if c = 3487131648 then (.leaf 2 1 4) else
  if c = 87178291200 then (.leaf 10 1 6) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneA3 : atSite 3326400 3 jobA3 = true := by decide +kernel

def jobA4 (c : ℕ) : Plan :=
  if c = 12441600 then (.leaf 25 11 7) else
  if c = 24385536 then (.leaf 7 4 6) else
  if c = 609638400 then (.split 2 (.leaf 2 1 6) (.split 2 (.leaf 2 1 6) (.split 2 (.leaf 4 3 4) (.split 2 (.leaf 8 5 6) (.leaf 112 11 7))))) else
  if c = 136857600 then (.leaf 2 1 7) else
  if c = 268240896 then (.leaf 2 1 6) else
  if c = 6706022400 then (.split 2 (.leaf 1 1 4) (.leaf 14 1 7)) else
  if c = 161740800 then (.leaf 2 1 7) else
  if c = 317011968 then (.leaf 2 1 6) else
  if c = 7925299200 then (.leaf 175 11 7) else
  if c = 1779148800 then (.leaf 2 1 7) else
  if c = 3487131648 then (.leaf 2 1 5) else
  if c = 87178291200 then (.leaf 9 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneA4 : atSite 3326400 4 jobA4 = true := by decide +kernel

def jobA5 (c : ℕ) : Plan :=
  if c = 12441600 then (.split 2 (.leaf 8 5 6) (.leaf 2 1 7)) else
  if c = 24385536 then (.leaf 7 4 6) else
  if c = 609638400 then (.split 2 (.leaf 8 5 6) (.split 2 (.leaf 8 5 6) (.split 2 (.leaf 8 5 6) (.split 2 (.leaf 8 5 6) (.split 2 (.leaf 16 11 6) (.split 2 (.leaf 32 21 5) (.split 2 (.split 3 (.leaf 4 5 5) (.split 3 (.leaf 6 5 5) (.split 3 (.leaf 9 5 5) (.split 3 (.leaf 27 14 5) (.split 5 (.leaf 2 1 5) (.leaf 64 7 7)))))) (.split 3 (.leaf 4 5 5) (.split 3 (.leaf 6 5 5) (.split 3 (.leaf 9 5 5) (.split 3 (.leaf 27 14 5) (.split 5 (.leaf 2 1 5) (.leaf 64 7 7))))))))))))) else
  if c = 136857600 then (.leaf 2 1 6) else
  if c = 268240896 then (.leaf 2 1 6) else
  if c = 6706022400 then (.split 2 (.leaf 2 1 6) (.split 2 (.leaf 2 1 6) (.split 2 (.leaf 4 3 5) (.leaf 56 5 7)))) else
  if c = 161740800 then (.leaf 2 1 6) else
  if c = 317011968 then (.leaf 2 1 6) else
  if c = 7925299200 then (.split 2 (.leaf 2 1 6) (.split 2 (.leaf 2 1 6) (.leaf 140 11 7))) else
  if c = 1779148800 then (.leaf 2 1 6) else
  if c = 3487131648 then (.leaf 1 1 6) else
  if c = 87178291200 then (.leaf 35 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneA5 : atSite 3326400 5 jobA5 = true := by decide +kernel

def jobA6 (c : ℕ) : Plan :=
  if c = 12441600 then (.leaf 5 3 7) else
  if c = 609638400 then (.split 2 (.leaf 8 5 6) (.split 2 (.leaf 4 5 6) (.split 2 (.leaf 4 5 6) (.split 2 (.leaf 8 5 6) (.split 2 (.leaf 16 11 6) (.split 2 (.leaf 32 21 6) (.split 2 (.split 3 (.leaf 6 5 6) (.split 3 (.leaf 9 5 6) (.split 3 (.leaf 9 11 5) (.split 3 (.split 5 (.leaf 1 1 6) (.leaf 27 7 5)) (.split 5 (.leaf 1 1 6) (.leaf 64 7 7)))))) (.split 3 (.leaf 6 5 6) (.split 3 (.leaf 9 5 6) (.split 3 (.leaf 9 11 5) (.split 3 (.split 5 (.leaf 1 1 6) (.leaf 27 7 5)) (.split 5 (.leaf 1 1 6) (.leaf 64 7 6))))))))))))) else
  if c = 136857600 then (.leaf 1 1 7) else
  if c = 6706022400 then (.split 2 (.leaf 1 1 6) (.split 2 (.leaf 2 1 6) (.split 2 (.leaf 4 3 6) (.leaf 56 5 7)))) else
  if c = 161740800 then (.leaf 1 1 7) else
  if c = 7925299200 then (.split 2 (.leaf 1 1 6) (.split 2 (.leaf 2 1 6) (.leaf 140 11 7))) else
  if c = 1779148800 then (.leaf 1 1 7) else
  if c = 87178291200 then (.leaf 35 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneA6 : atSite 3326400 6 jobA6 = true := by decide +kernel

def jobA7 (c : ℕ) : Plan :=
  if c = 609638400 then (.split 2 (.leaf 4 5 7) (.split 2 (.leaf 4 5 7) (.split 2 (.leaf 8 5 6) (.split 2 (.leaf 8 5 6) (.split 2 (.leaf 16 11 6) (.split 2 (.leaf 32 21 6) (.split 2 (.split 3 (.leaf 3 5 7) (.split 3 (.leaf 9 5 7) (.split 3 (.leaf 27 14 6) (.split 3 (.split 5 (.leaf 1 1 7) (.leaf 64 7 7)) (.split 5 (.leaf 1 1 7) (.leaf 64 7 7)))))) (.split 3 (.leaf 3 5 7) (.split 3 (.leaf 9 5 7) (.split 3 (.leaf 27 14 6) (.split 3 (.split 5 (.leaf 1 1 7) (.leaf 64 7 6)) (.split 5 (.leaf 1 1 7) (.leaf 64 7 6))))))))))))) else
  if c = 6706022400 then (.split 2 (.leaf 2 1 6) (.split 2 (.leaf 2 1 6) (.split 2 (.leaf 4 3 6) (.leaf 56 5 7)))) else
  if c = 7925299200 then (.split 2 (.leaf 2 1 6) (.split 2 (.leaf 2 1 6) (.leaf 140 11 7))) else
  if c = 87178291200 then (.leaf 35 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneA7 : atSite 3326400 7 jobA7 = true := by decide +kernel

def jobsA (i : ℕ) : ℕ → Plan :=
  if i = 0 then jobA0 else
  if i = 1 then jobA1 else
  if i = 2 then jobA2 else
  if i = 3 then jobA3 else
  if i = 4 then jobA4 else
  if i = 5 then jobA5 else
  if i = 6 then jobA6 else
  jobA7
set_option maxHeartbeats 2800000 in
theorem verifiedA : Table15 3326400 := by
  apply mirror_table 3326400 jobsA
  intro i hi
  interval_cases i
  · exact doneA0
  · exact doneA1
  · exact doneA2
  · exact doneA3
  · exact doneA4
  · exact doneA5
  · exact doneA6
  · exact doneA7

def jobB0 (c : ℕ) : Plan :=
  if c = 12441600 then (.leaf 48 11 6) else
  if c = 24385536 then (.leaf 3 1 6) else
  if c = 2508800 then (.leaf 1 1 1) else
  if c = 609638400 then (.leaf 98 11 7) else
  if c = 5474304 then (.leaf 11 3 4) else
  if c = 136857600 then (.leaf 3 1 5) else
  if c = 1103872 then (.leaf 1 1 1) else
  if c = 268240896 then (.leaf 2 1 4) else
  if c = 27596800 then (.leaf 2 1 2) else
  if c = 3274425 then (.leaf 1 1 1) else
  if c = 6706022400 then (.leaf 8 1 6) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneB0 : atSite 4989600 0 jobB0 = true := by decide +kernel

def jobB1 (c : ℕ) : Plan :=
  if c = 12441600 then (.leaf 3 1 6) else
  if c = 24385536 then (.leaf 3 1 6) else
  if c = 609638400 then (.leaf 98 11 7) else
  if c = 5474304 then (.leaf 3 1 6) else
  if c = 136857600 then (.leaf 3 1 5) else
  if c = 268240896 then (.leaf 2 1 4) else
  if c = 27596800 then (.leaf 2 1 3) else
  if c = 6706022400 then (.leaf 8 1 6) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneB1 : atSite 4989600 1 jobB1 = true := by decide +kernel

def jobB2 (c : ℕ) : Plan :=
  if c = 12441600 then (.leaf 3 1 6) else
  if c = 24385536 then (.leaf 3 1 6) else
  if c = 609638400 then (.leaf 98 11 7) else
  if c = 5474304 then (.leaf 3 1 6) else
  if c = 136857600 then (.leaf 3 1 5) else
  if c = 268240896 then (.leaf 2 1 4) else
  if c = 27596800 then (.leaf 1 1 3) else
  if c = 6706022400 then (.leaf 7 1 7) else
  if c = 161740800 then (.leaf 2 1 3) else
  if c = 317011968 then (.leaf 1 1 3) else
  if c = 7925299200 then (.leaf 7 1 7) else
  if c = 71165952 then (.leaf 2 1 4) else
  if c = 1779148800 then (.leaf 3 1 5) else
  if c = 3487131648 then (.leaf 2 1 4) else
  if c = 358758400 then (.leaf 1 1 3) else
  if c = 87178291200 then (.leaf 7 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneB2 : atSite 4989600 2 jobB2 = true := by decide +kernel

def jobB3 (c : ℕ) : Plan :=
  if c = 12441600 then (.leaf 25 11 7) else
  if c = 609638400 then (.split 2 (.leaf 1 1 3) (.leaf 98 11 7)) else
  if c = 5474304 then (.split 2 (.leaf 4 3 5) (.leaf 11 9 3)) else
  if c = 136857600 then (.leaf 2 1 6) else
  if c = 268240896 then (.leaf 2 1 6) else
  if c = 6706022400 then (.leaf 7 1 7) else
  if c = 161740800 then (.leaf 2 1 6) else
  if c = 7925299200 then (.leaf 7 1 7) else
  if c = 1779148800 then (.leaf 2 1 6) else
  if c = 3487131648 then (.leaf 2 1 4) else
  if c = 87178291200 then (.leaf 7 1 6) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneB3 : atSite 4989600 3 jobB3 = true := by decide +kernel

def jobB4 (c : ℕ) : Plan :=
  if c = 12441600 then (.leaf 25 11 7) else
  if c = 24385536 then (.split 2 (.split 3 (.leaf 21 22 4) (.leaf 7 8 3)) (.leaf 9 7 5)) else
  if c = 609638400 then (.split 2 (.leaf 2 3 3) (.split 2 (.leaf 2 3 2) (.split 2 (.leaf 4 3 4) (.split 2 (.leaf 8 7 4) (.leaf 112 11 7))))) else
  if c = 136857600 then (.leaf 2 1 6) else
  if c = 268240896 then (.leaf 4 3 4) else
  if c = 6706022400 then (.leaf 7 1 7) else
  if c = 161740800 then (.leaf 2 1 6) else
  if c = 317011968 then (.leaf 4 3 4) else
  if c = 7925299200 then (.leaf 7 1 7) else
  if c = 1779148800 then (.leaf 2 1 5) else
  if c = 3487131648 then (.leaf 2 1 6) else
  if c = 87178291200 then (.leaf 7 1 6) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneB4 : atSite 4989600 4 jobB4 = true := by decide +kernel

def jobB5 (c : ℕ) : Plan :=
  if c = 12441600 then (.split 2 (.split 3 (.leaf 15 22 4) (.leaf 4 5 5)) (.split 2 (.split 3 (.leaf 15 11 5) (.leaf 2 5 2)) (.leaf 20 11 7))) else
  if c = 609638400 then (.split 2 (.leaf 7 15 3) (.split 2 (.leaf 8 7 6) (.split 2 (.leaf 8 7 6) (.split 2 (.leaf 8 7 6) (.split 2 (.leaf 16 15 5) (.split 2 (.leaf 32 25 6) (.split 2 (.split 3 (.leaf 4 5 4) (.split 3 (.leaf 6 5 5) (.split 3 (.leaf 9 7 5) (.split 3 (.leaf 27 20 5) (.split 5 (.leaf 1 1 5) (.leaf 48 7 6)))))) (.split 3 (.leaf 4 5 4) (.split 3 (.leaf 6 5 5) (.split 3 (.leaf 9 7 5) (.split 3 (.leaf 27 20 5) (.split 5 (.leaf 1 1 5) (.leaf 48 7 6))))))))))))) else
  if c = 136857600 then (.leaf 5 1 7) else
  if c = 6706022400 then (.split 2 (.leaf 2 3 4) (.split 2 (.leaf 2 3 4) (.split 2 (.leaf 4 3 5) (.leaf 56 5 7)))) else
  if c = 161740800 then (.leaf 5 1 7) else
  if c = 7925299200 then (.split 2 (.leaf 2 3 4) (.leaf 70 11 7)) else
  if c = 1779148800 then (.leaf 2 1 6) else
  if c = 87178291200 then (.leaf 7 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneB5 : atSite 4989600 5 jobB5 = true := by decide +kernel

def jobB6 (c : ℕ) : Plan :=
  if c = 12441600 then (.leaf 5 4 7) else
  if c = 609638400 then (.split 2 (.leaf 4 5 6) (.split 2 (.leaf 4 5 6) (.split 2 (.leaf 4 5 6) (.split 2 (.leaf 8 7 6) (.split 2 (.leaf 16 15 6) (.split 2 (.leaf 32 25 6) (.split 2 (.split 3 (.leaf 3 5 5) (.split 3 (.leaf 3 5 5) (.split 3 (.leaf 9 11 5) (.split 3 (.split 5 (.leaf 1 1 6) (.leaf 27 11 5)) (.split 5 (.leaf 1 1 6) (.leaf 48 7 6)))))) (.split 3 (.leaf 3 5 5) (.split 3 (.leaf 3 5 5) (.split 3 (.leaf 9 11 5) (.split 3 (.split 5 (.leaf 1 1 6) (.leaf 27 11 5)) (.split 5 (.leaf 1 1 6) (.leaf 48 7 6))))))))))))) else
  if c = 136857600 then (.leaf 1 1 7) else
  if c = 6706022400 then (.split 2 (.leaf 1 1 6) (.split 2 (.leaf 2 3 5) (.leaf 28 5 7))) else
  if c = 161740800 then (.leaf 1 1 7) else
  if c = 7925299200 then (.split 2 (.leaf 1 1 6) (.leaf 70 11 7)) else
  if c = 1779148800 then (.leaf 1 1 7) else
  if c = 87178291200 then (.leaf 7 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneB6 : atSite 4989600 6 jobB6 = true := by decide +kernel

def jobB7 (c : ℕ) : Plan :=
  if c = 609638400 then (.split 2 (.leaf 2 5 7) (.split 2 (.leaf 4 5 7) (.split 2 (.leaf 8 7 6) (.split 2 (.leaf 8 7 6) (.split 2 (.leaf 16 15 6) (.split 2 (.leaf 32 25 6) (.split 2 (.split 3 (.leaf 3 5 7) (.split 3 (.leaf 9 7 6) (.split 3 (.leaf 27 20 7) (.split 3 (.split 5 (.leaf 1 1 7) (.leaf 48 7 6)) (.split 5 (.leaf 1 1 7) (.leaf 48 7 6)))))) (.split 3 (.leaf 3 5 7) (.split 3 (.leaf 9 7 6) (.split 3 (.leaf 27 20 7) (.split 3 (.split 5 (.leaf 1 1 7) (.leaf 48 7 6)) (.split 5 (.leaf 1 1 7) (.leaf 48 7 6))))))))))))) else
  if c = 6706022400 then (.split 2 (.leaf 2 3 7) (.split 2 (.leaf 4 3 6) (.leaf 28 5 7))) else
  if c = 7925299200 then (.split 2 (.leaf 2 3 7) (.leaf 70 11 7)) else
  if c = 87178291200 then (.leaf 7 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem doneB7 : atSite 4989600 7 jobB7 = true := by decide +kernel

def jobsB (i : ℕ) : ℕ → Plan :=
  if i = 0 then jobB0 else
  if i = 1 then jobB1 else
  if i = 2 then jobB2 else
  if i = 3 then jobB3 else
  if i = 4 then jobB4 else
  if i = 5 then jobB5 else
  if i = 6 then jobB6 else
  jobB7
set_option maxHeartbeats 2800000 in
theorem verifiedB : Table15 4989600 := by
  apply mirror_table 4989600 jobsB
  intro i hi
  interval_cases i
  · exact doneB0
  · exact doneB1
  · exact doneB2
  · exact doneB3
  · exact doneB4
  · exact doneB5
  · exact doneB6
  · exact doneB7

end Scale


theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1.H1 := Scale.fifteen Scale.verifiedA Scale.verifiedB
