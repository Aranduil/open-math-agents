import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases


-- Scott Patterson with OpenAI Codex. Adapted from the owner and rescaling
-- arguments of Sun consecutive LCM, commit 5cb1ddc. The new bounds charge
-- the complementary groups via the prime parts of the entire factorial.
-- All numerical choices are checked inside Lean. No local imports are needed.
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

def Selection16 : Prop := ∀ n : ℕ, (16:ℕ).factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ (a : Fin 16 → ℕ) (R B : ℕ),
      (∀ i, a i ≠ 0 → a i ∣ i.val.factorial * (15-i.val).factorial) ∧
      (∀ p : ℕ, p.Prime → p < 16 → ∃ j : Fin 16, a j ≠ 0 ∧
        (∀ i : Fin 16, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (15-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) + R ≤ (15:ℕ).factorial ∧
      ((∑ i, a i) + R)*r + (∑ i, i.val * a i) + B = n ∧
      (let P := (univ.filter (fun i => a i ≠ 0)).card
       (P ≤ 6 ∧ 1500000 ≤ R ∧ R ≤ 9800000 ∧ 13*R ≤ 2*B ∧ 2*B ≤ 17*R) ∨
       (P ≤ 5 ∧ 1000000 ≤ R ∧ R ≤ 26000000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 19*R) ∨
       (P ≤ 4 ∧ 2000000 ≤ R ∧ R ≤ 300000000 ∧ 9*R ≤ 2*B ∧ 2*B ≤ 21*R))

set_option maxHeartbeats 2800000 in
theorem six16 : (16:ℕ).primesBelow.card = 6 := by decide +kernel

set_option maxHeartbeats 2800000 in
theorem full16 : ∀ p ∈ (16:ℕ).primesBelow, 11 ≤ p ^ ((15:ℕ).factorial.factorization p) :=
  by decide +kernel

set_option maxHeartbeats 2800000 in
theorem finish16 {n r S T u v : ℕ} {J : ℕ → Fin 16} {i : Fin 16}
    (hr : 0 < r) (mx : Maxima r J) (top : Peak J i)
    (near : Near 15 n r S T u v) (lim : T ≤ (15:ℕ).factorial)
    {h : ℕ} (count : (own J).card ≤ h)
    (pass : Pass16 S T u v i.val (bill J i) h) :
    ∃ r : ℕ, 0 < r ∧ ∃ (a : Fin 16 → ℕ) (R B : ℕ),
      (∀ i, a i ≠ 0 → a i ∣ i.val.factorial * (15-i.val).factorial) ∧
      (∀ p : ℕ, p.Prime → p < 16 → ∃ j : Fin 16, a j ≠ 0 ∧
        (∀ i : Fin 16, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (15-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) + R ≤ (15:ℕ).factorial ∧
      ((∑ i, a i) + R)*r + (∑ i, i.val * a i) + B = n ∧
      (let P := (univ.filter (fun i => a i ≠ 0)).card
       (P ≤ 6 ∧ 1500000 ≤ R ∧ R ≤ 9800000 ∧ 13*R ≤ 2*B ∧ 2*B ≤ 17*R) ∨
       (P ≤ 5 ∧ 1000000 ≤ R ∧ R ≤ 26000000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 19*R) ∨
       (P ≤ 4 ∧ 2000000 ≤ R ∧ R ≤ 300000000 ∧ 9*R ≤ 2*B ∧ 2*B ≤ 21*R)) := by
  obtain ⟨g,L,U,b,h1,h2,h3,h4⟩ := pass (own J).card count
  have hg : g ≤ 15 := by unfold Limit16 at b;omega
  obtain ⟨R,B,total,eq,lo,hi,x,y⟩ := residual hg near h1 h2 h3 h4
    (rest_bound six16 full16 top) (charged_moment top.1).1 (charged_moment top.1).2
  refine ⟨r,hr,paid J,R,B,?_,?_,?_,?_,?_⟩
  · intro a ha
    unfold paid at ha ⊢
    split
    · exact Nat.gcd_dvd_left _ _
    next no => exact (ha (if_neg no)).elim
  · intro p hp lp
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
    rcases b with ⟨rfl,rfl,rfl,p⟩ | ⟨rfl,rfl,rfl,p⟩ | ⟨rfl,rfl,rfl,p⟩ <;> omega

set_option maxHeartbeats 2800000 in
theorem sixteen (table : Table16) : Selection16 := by
  intro n hn
  let S := 9504000
  have lim : S ≤ (15:ℕ).factorial := by decide
  have ps : 0 < S := by decide
  obtain ⟨r,hr,cp⟩ := begin_at (k:=16) (by decide) hn ps lim
  obtain ⟨J,mx,pick⟩ := prefer r (deviation 15) (by decide : 0 < 16)
  obtain ⟨i,peak⟩ := get_peak J (by decide)
  rcases table i.val i.isLt (bill J i) (filter_subset ..) (listed peak.1) with keep|move
  · exact finish16 hr mx peak cp lim (support_count six16 peak.1) keep
  obtain ⟨m,d,j,hm,hd,hj,dv,ml,tl,fit,Q,qs,force,ok⟩ :=
    move _ (initial_ok hr mx pick i)
  have my : m ∣ (r+i.val) := ml.trans (subprod _ (Nat.add_pos_left hr _))
  obtain ⟨t,ht,eq,close⟩ := rational (K:=15) (by decide) hn cp ps hm hd dv my tl fit
  let j' : Fin 16 := ⟨j,hj⟩
  obtain ⟨J',mx',pick'⟩ := prefer t (against j'.val) (by decide : 0 < 16)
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
  have lift : price 16 j Q ≤ cost J' a := by
    rcases Q.eq_empty_or_nonempty with hq|⟨p,hp⟩
    · have small : price 16 j Q = 1 := by simp [price,key,hq]
      rw [small]
      exact costpos J' a
    · exact (key_mono (k:=16) (i:=j) qsub).trans (peak'.2 j'
        (mem_image.mpr ⟨p,mem_filter.mp (qsub hp)⟩))
  refine finish16 ht mx' peak' close tl (moved_count six16 peak'.1 j' qsub)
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
theorem eqps : (16:ℕ).primesBelow = ps := by decide +kernel

def good (S T u v i : ℕ) (b : Finset ℕ) (P g L U h : ℕ) : Bool :=
  let c := price 16 i b
  let E := extra 16 i b P
  decide (P ≤ h ∧ T ≤ U+c ∧ L+c+E ≤ T ∧
    S + v + (g+15)*E + (g+2*i)*c ≤ g*T + u + 15*c ∧
    S + u + (g+15)*E + (g+15)*c ≤ g*T + v + 2*i*c)

def band (S T u v i : ℕ) (b : Finset ℕ) (h : ℕ) : Bool :=
  [min h 2,h].all (fun P =>
    (good S T u v i b P 2 1500000 9800000 6 ||
    good S T u v i b P 4 1000000 26000000 5 ||
    good S T u v i b P 6 2000000 300000000 4))

set_option maxHeartbeats 2800000 in
theorem band_imp {S T u v i b h} (ok : band S T u v i b h = true) :
    Pass16 S T u v i b h := by
  intro P hp
  unfold band at ok
  let z := if P ≤ 2 then min h 2 else h
  have pz : P ≤ z := by dsimp [z]; split <;> omega
  have same : extra 16 i b z = extra 16 i b P := by
    have e : z ≤ 2 ↔ P ≤ 2 := by dsimp [z]; split <;> omega
    simp only [extra,e]
  have mem : z ∈ [min h 2, h] := by dsimp [z]; split <;> simp
  have yes := List.all_eq_true.mp ok z mem
  simp only [Bool.or_eq_true] at yes
  rcases yes with (q | q) | q
  · unfold good at q
    obtain ⟨hh,inside⟩ := of_decide_eq_true q
    rw [same] at inside
    exact ⟨2,1500000,9800000,Or.inl ⟨rfl,rfl,rfl,pz.trans hh⟩,inside⟩
  · unfold good at q
    obtain ⟨hh,inside⟩ := of_decide_eq_true q
    rw [same] at inside
    exact ⟨4,1000000,26000000,Or.inr (Or.inl ⟨rfl,rfl,rfl,pz.trans hh⟩),inside⟩
  · unfold good at q
    obtain ⟨hh,inside⟩ := of_decide_eq_true q
    rw [same] at inside
    exact ⟨6,2000000,300000000,Or.inr (Or.inr ⟨rfl,rfl,rfl,pz.trans hh⟩),inside⟩

structure Bounds where
  lo : ℕ → ℕ
  hi : ℕ → ℕ

def Bounds.holds (s : Bounds) (x : ℕ → ℕ) : Prop :=
  ∀ p ∈ ps, s.lo p ≤ x p ∧ (s.hi p ≠ 0 → x p < s.hi p)

def initialBox (i : ℕ) (b : Finset ℕ) : Bounds :=
  ⟨fun p => if p ∈ b then Nat.log p 16 + (if p^Nat.log p 16 < gap (2*i) 15 then 1 else 0) else 0,
   fun p => if p ∈ b then 0 else Nat.log p (max i (15-i)) + 1⟩

set_option maxHeartbeats 2800000 in
theorem hold_initial {i b x} (hx : Initial 16 i b x) : (initialBox i b).holds x := by
  intro p hp
  rw [← eqps] at hp
  have he := hx p hp
  have hh := (Nat.mem_primesBelow.mp hp).2
  by_cases e : p ∈ b
  · simp only [initialBox, if_pos e]
    have w := he.1 e
    change Nat.log p 16 ≤ x p ∧ (p ^ Nat.log p 16 < gap (2*i) 15 → Nat.log p 16 < x p) at w
    split <;> omega
  · simp only [initialBox, if_neg e]
    have w := he.2 e
    have lt := Nat.lt_pow_succ_log_self hh.one_lt (max i (15-i))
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
  if a = j then decide (s.hi p = 0 ∨ Nat.log p 16 +
      (if p ^ Nat.log p 16 ≤ max j (15-j) then 1 else 0) < s.hi p)
  else decide (p^(s.lo p) ∣ gap a j ∧
    (s.hi p = 0 ∨ Nat.log p 16 < s.hi p ∨ ¬ p^(s.hi p) ∣ gap a j))

set_option maxHeartbeats 2800000 in
theorem possible_imp {s : Bounds} {x j a p} (hx : s.holds x)
    (hp : p ∈ ps) (ha : allowed 16 j a p (x p)) : possible s j a p = true := by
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
    by_cases u : Nat.log p 16 < s.hi p
    · exact Or.inr (Or.inl u)
    exact Or.inr (Or.inr (fun dvd => ha.2 (by omega)
      ((Nat.pow_dvd_pow p (show x p + 1 ≤ s.hi p by omega)).trans dvd)))

def forced (s : Bounds) (j : ℕ) := ps.filter (fun p => max j (15-j) < p^(s.lo p))

def dest (S T u v j : ℕ) (s : Bounds) : Bool :=
  let Q := forced s j
  decide (∀ a ∈ range 16,
    ∀ B ∈ (ps.filter (fun p => possible s j a p = true)).powerset,
    B.Nonempty → (a = j → Q ⊆ B) → price 16 j Q ≤ price 16 a B →
    band S T u v a B (maxcount a j B Q) = true)

set_option maxHeartbeats 2800000 in
theorem dest_imp {s : Bounds} {x S T u v j}
    (hx : s.holds x) (ok : dest S T u v j s = true) :
    ∃ Q : Finset ℕ, Q ⊆ (16:ℕ).primesBelow ∧
      (∀ p ∈ Q, max j (15-j) < p^(x p)) ∧
      ∀ a : ℕ, a < 16 → ∀ B : Finset ℕ, B ⊆ (16:ℕ).primesBelow → B.Nonempty →
        (∀ p ∈ B, allowed 16 j a p (x p)) →
        (a = j → Q ⊆ B) → price 16 j Q ≤ price 16 a B →
        Pass16 S T u v a B (maxcount a j B Q) := by
  simp only [eqps]
  refine ⟨forced s j, filter_subset _ _, ?_, ?_⟩
  · intro p hp
    obtain ⟨hp,hf⟩ := mem_filter.mp hp
    have prime := (Nat.mem_primesBelow.mp (eqps.symm ▸ hp : p ∈ (16:ℕ).primesBelow)).2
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
    let u := 2*j*T + 15*S
    let v := 15*T + 2*i*S
    decide (0 < m ∧ 0 < d ∧ j < 16 ∧ d ∣ S ∧
        m ∣ (∏ p ∈ ps, p ^ s.lo p) ∧
        T ≤ (15:ℕ).factorial ∧ S + gap u v ≤ 4*T) &&
        dest S T u v j (shifted s m d)
  | .split p a b, s => test S i a (lowCase s p) && test S i b (highCase s p)

set_option maxHeartbeats 2800000 in
theorem test_imp {x : ℕ → ℕ} {S i : ℕ} (e : Plan) (s : Bounds)
    (hx : s.holds x) (ok : test S i e s = true) :
      ∃ m d j : ℕ, 0 < m ∧ 0 < d ∧ j < 16 ∧ d ∣ S ∧
        m ∣ (∏ p ∈ (16:ℕ).primesBelow, p ^ x p) ∧
        let T := m*(S/d)
        let u := 2*j*T + 15*S
        let v := 15*T + 2*i*S
        let y := fun p => x p + d.factorization p - m.factorization p
        T ≤ (15:ℕ).factorial ∧ S + gap u v ≤ 4*T ∧
        ∃ Q : Finset ℕ, Q ⊆ (16:ℕ).primesBelow ∧
          (∀ p ∈ Q, max j (15-j) < p^(y p)) ∧
          ∀ a : ℕ, a < 16 → ∀ B : Finset ℕ, B ⊆ (16:ℕ).primesBelow → B.Nonempty →
            (∀ p ∈ B, allowed 16 j a p (y p)) →
            (a = j → Q ⊆ B) → price 16 j Q ≤ price 16 a B →
            Pass16 S T u v a B (maxcount a j B Q) := by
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
  decide (∀ b ∈ ps.powerset, b.Nonempty →
    band S S 0 0 i b (7-b.card) = true ∨
    test S i (route (key 16 b)) (initialBox i b) = true)

set_option maxHeartbeats 2800000 in
theorem table_imp (route : ℕ → ℕ → Plan) (ok : ∀ i : ℕ, i < 16 → atSite 9504000 i (route i) = true) :
    Table16 := by
  intro i hi b hb he
  have h := ok i hi
  unfold atSite at h
  rw [eqps] at hb
  rcases of_decide_eq_true h b (mem_powerset.mpr hb) he with hd|ht
  · exact Or.inl (band_imp hd)
  · exact Or.inr (fun x hx => test_imp _ _ (hold_initial hx) ht)

end Scale

open Finset
namespace Scale


set_option maxHeartbeats 2800000 in
theorem reverse_price {i i' : ℕ} (e : i+i'=15) (b : Finset ℕ) :
    price 16 i b = price 16 i' b := by
  unfold price cap
  rw [show 15-i=i' by omega,show 15-i'=i by omega,mul_comm]

set_option maxHeartbeats 2800000 in
theorem reverse_pass {S T u v u' v' i i' h : ℕ} {b : Finset ℕ}
    (e : i+i'=15) (d : u+u'=v+v') (fit : Pass16 S T u v i b h) :
    Pass16 S T u' v' i' b h := by
  intro P hp
  obtain ⟨g,L,U,H,le,ge,x,y⟩ := fit P hp
  have p := reverse_price e b
  have q : extra 16 i b P = extra 16 i' b P := by unfold extra;rw [p]
  rw [p] at le
  rw [p,q] at ge x y
  refine ⟨g,L,U,H,le,ge,?_,?_⟩
  · have z := congrArg (fun t : ℕ => t * price 16 i' b) e
    nlinarith only [d,y,z]
  · have z := congrArg (fun t : ℕ => t * price 16 i' b) e
    nlinarith only [d,x,z]

set_option maxHeartbeats 2800000 in
theorem mirror_table  (route : ℕ → ℕ → Plan)
    (ok : ∀ i : ℕ, i < 8 → atSite 9504000 i (route i) = true) : Table16 := by
  intro i hi b hb he
  rw [eqps] at hb
  by_cases left : i < 8
  · have h := ok i left
    unfold atSite at h
    rcases of_decide_eq_true h b (mem_powerset.mpr hb) he with hd|ht
    · exact Or.inl (band_imp hd)
    · exact Or.inr (fun x hx => test_imp _ _ (hold_initial hx) ht)
  change i < 16 at hi
  have h := ok (15-i) (by omega)
  unfold atSite at h
  rcases of_decide_eq_true h b (mem_powerset.mpr hb) he with hd|ht
  · exact Or.inl (reverse_pass (by omega) (by decide) (band_imp hd))
  refine Or.inr ?_
  intro x hx
  have init : Initial 16 (15-i) b x := by
    unfold Initial at hx ⊢
    rw [show gap (2*(15-i)) (16-1) = gap (2*i) (16-1) by unfold gap;omega,
        show max (15-i) (16-1-(15-i)) = max i (16-1-i) by omega]
    exact hx
  obtain ⟨m,d,j,hm,hd,hj,ds,dm,tl,fit,Q,sub,force,final⟩ :=
    test_imp _ _ (hold_initial init) ht
  let T := m*(9504000/d)
  have e : 2*j*T+15*9504000 + (2*(15-j)*T+15*9504000) =
      15*T+2*(15-i)*9504000 + (15*T+2*i*9504000) := by
    have a : j+(15-j)=15 := by omega
    have b : (15-i)+i=15 := by omega
    nlinarith only [congrArg (fun z : ℕ => z*T) a, congrArg (fun z : ℕ => z*9504000) b]
  refine ⟨m,d,15-j,hm,hd,by omega,ds,dm,tl,?_,Q,sub,?_,?_⟩
  · change 9504000 + gap (2*j*T+15*9504000) (15*T+2*(15-i)*9504000) ≤ 4*T at fit
    change 9504000 + gap (2*(15-j)*T+15*9504000) (15*T+2*i*9504000) ≤ 4*T
    unfold gap at fit ⊢
    omega
  · intro p hp
    have f := force p hp
    rw [show max (15-j) (16-1-(15-j)) = max j (15-j) by omega]
    exact f
  intro a ha B hB ne al fq pr
  change a < 16 at ha
  have ec : maxcount (15-a) j B Q = maxcount a (15-j) B Q := by
    unfold maxcount
    simp only [show (15-a=j) ↔ (a=15-j) by omega]
  have res := final (15-a) (by omega) B hB ne (by
    intro p hp
    have h := al p hp
    unfold allowed at h ⊢
    simp only [show (15-a=j) ↔ (a=15-j) by omega,
      show gap (15-a) j = gap a (15-j) by unfold gap;omega,
      show max j (16-1-j) = max (15-j) (16-1-(15-j)) by omega]
    exact h) (fun eq => fq (by omega)) (by
      rw [reverse_price (i:=j) (i':=15-j) (by omega),reverse_price (i:=15-a) (i':=a) (by omega)]
      exact pr)
  rw [ec] at res
  exact reverse_pass (by omega) e res
end Scale

open Finset
namespace Scale
def job0 (c : ℕ) : Plan :=
  if c = 1492992 then (.split 2 (.split 3 (.leaf 27 25 0) (.leaf 3 2 2)) (.leaf 2 1 3)) else
  if c = 186624000 then (.leaf 25 9 4) else
  if c = 73156608 then (.leaf 2 1 4) else
  if c = 12544000 then (.leaf 2 1 3) else
  if c = 4465125 then (.leaf 1 1 1) else
  if c = 9144576000 then (.leaf 24 1 7) else
  if c = 16422912 then (.leaf 2 1 4) else
  if c = 2816000 then (.leaf 1 1 1) else
  if c = 1002375 then (.leaf 5 3 2) else
  if c = 2052864000 then (.leaf 4 1 7) else
  if c = 1103872 then (.leaf 7 3 5) else
  if c = 804722688 then (.leaf 2 1 5) else
  if c = 137984000 then (.leaf 2 1 2) else
  if c = 49116375 then (.leaf 3 1 5) else
  if c = 100590336000 then (.leaf 24 1 7) else
  if c = 19408896 then (.leaf 2 1 3) else
  if c = 3328000 then (.leaf 1 1 1) else
  if c = 1184625 then (.leaf 5 3 3) else
  if c = 2426112000 then (.leaf 3 1 4) else
  if c = 1304576 then (.leaf 7 3 3) else
  if c = 951035904 then (.leaf 2 1 4) else
  if c = 163072000 then (.leaf 2 1 2) else
  if c = 58046625 then (.leaf 3 1 4) else
  if c = 118879488000 then (.leaf 24 1 7) else
  if c = 213497856 then (.leaf 2 1 4) else
  if c = 36608000 then (.leaf 2 1 3) else
  if c = 13030875 then (.leaf 1 1 1) else
  if c = 26687232000 then (.leaf 4 1 7) else
  if c = 14350336 then (.leaf 7 1 5) else
  if c = 5108103 then (.leaf 7 1 5) else
  if c = 10461394944 then (.leaf 2 1 5) else
  if c = 875875 then (.leaf 5 1 6) else
  if c = 1793792000 then (.leaf 2 1 3) else
  if c = 638512875 then (.leaf 3 1 4) else
  if c = 1307674368000 then (.leaf 24 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem done0 : atSite 9504000 0 job0 = true := by decide +kernel

def job1 (c : ℕ) : Plan :=
  if c = 186624000 then (.leaf 3 1 7) else
  if c = 73156608 then (.leaf 2 1 4) else
  if c = 12544000 then (.leaf 1 1 2) else
  if c = 9144576000 then (.leaf 24 1 7) else
  if c = 16422912 then (.leaf 2 1 4) else
  if c = 2052864000 then (.leaf 3 1 7) else
  if c = 804722688 then (.leaf 2 1 5) else
  if c = 137984000 then (.leaf 2 1 3) else
  if c = 49116375 then (.leaf 1 1 2) else
  if c = 100590336000 then (.leaf 24 1 7) else
  if c = 19408896 then (.leaf 2 1 3) else
  if c = 2426112000 then (.leaf 3 1 4) else
  if c = 951035904 then (.leaf 2 1 4) else
  if c = 163072000 then (.leaf 2 1 5) else
  if c = 58046625 then (.leaf 1 1 2) else
  if c = 118879488000 then (.leaf 24 1 7) else
  if c = 213497856 then (.leaf 2 1 4) else
  if c = 36608000 then (.leaf 2 1 3) else
  if c = 26687232000 then (.leaf 3 1 7) else
  if c = 14350336 then (.leaf 7 1 5) else
  if c = 10461394944 then (.leaf 2 1 5) else
  if c = 1793792000 then (.leaf 2 1 3) else
  if c = 638512875 then (.leaf 3 1 4) else
  if c = 1307674368000 then (.leaf 24 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem done1 : atSite 9504000 1 job1 = true := by decide +kernel

def job2 (c : ℕ) : Plan :=
  if c = 186624000 then (.leaf 3 1 7) else
  if c = 73156608 then (.leaf 2 1 4) else
  if c = 9144576000 then (.leaf 24 1 7) else
  if c = 16422912 then (.leaf 2 1 5) else
  if c = 2052864000 then (.leaf 3 1 7) else
  if c = 804722688 then (.leaf 2 1 5) else
  if c = 137984000 then (.leaf 2 1 4) else
  if c = 100590336000 then (.leaf 24 1 7) else
  if c = 19408896 then (.leaf 1 1 3) else
  if c = 2426112000 then (.leaf 3 1 4) else
  if c = 951035904 then (.leaf 2 1 3) else
  if c = 163072000 then (.leaf 1 1 3) else
  if c = 118879488000 then (.leaf 24 1 7) else
  if c = 213497856 then (.leaf 2 1 4) else
  if c = 36608000 then (.leaf 1 1 3) else
  if c = 26687232000 then (.leaf 3 1 7) else
  if c = 10461394944 then (.leaf 2 1 5) else
  if c = 1793792000 then (.leaf 2 1 3) else
  if c = 638512875 then (.leaf 1 1 3) else
  if c = 1307674368000 then (.leaf 24 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem done2 : atSite 9504000 2 job2 = true := by decide +kernel

def job3 (c : ℕ) : Plan :=
  if c = 186624000 then (.leaf 5 2 7) else
  if c = 73156608 then (.leaf 1 1 2) else
  if c = 9144576000 then (.leaf 25 1 7) else
  if c = 16422912 then (.leaf 3 2 5) else
  if c = 2052864000 then (.leaf 2 1 7) else
  if c = 804722688 then (.leaf 2 1 5) else
  if c = 137984000 then (.leaf 2 1 4) else
  if c = 100590336000 then (.leaf 24 1 7) else
  if c = 2426112000 then (.leaf 2 1 7) else
  if c = 951035904 then (.leaf 2 1 4) else
  if c = 118879488000 then (.leaf 24 1 7) else
  if c = 213497856 then (.leaf 2 1 5) else
  if c = 26687232000 then (.leaf 2 1 7) else
  if c = 10461394944 then (.leaf 2 1 5) else
  if c = 1793792000 then (.leaf 2 1 4) else
  if c = 1307674368000 then (.leaf 24 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem done3 : atSite 9504000 3 job3 = true := by decide +kernel

def job4 (c : ℕ) : Plan :=
  if c = 186624000 then (.leaf 5 2 7) else
  if c = 9144576000 then (.split 2 (.leaf 2 1 7) (.split 2 (.leaf 4 3 4) (.leaf 28 1 7))) else
  if c = 16422912 then (.leaf 9 5 7) else
  if c = 2052864000 then (.leaf 2 1 7) else
  if c = 804722688 then (.leaf 2 1 7) else
  if c = 137984000 then (.leaf 1 1 3) else
  if c = 100590336000 then (.leaf 25 1 7) else
  if c = 2426112000 then (.leaf 2 1 7) else
  if c = 118879488000 then (.leaf 25 1 7) else
  if c = 213497856 then (.leaf 1 1 5) else
  if c = 26687232000 then (.leaf 2 1 7) else
  if c = 10461394944 then (.leaf 2 1 5) else
  if c = 1793792000 then (.leaf 1 1 3) else
  if c = 1307674368000 then (.leaf 24 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem done4 : atSite 9504000 4 job4 = true := by decide +kernel

def job5 (c : ℕ) : Plan :=
  if c = 186624000 then (.leaf 5 2 7) else
  if c = 9144576000 then (.split 2 (.leaf 8 5 7) (.split 2 (.leaf 8 5 7) (.split 2 (.leaf 8 5 7) (.split 2 (.leaf 16 11 7) (.leaf 112 5 7))))) else
  if c = 2052864000 then (.leaf 2 1 7) else
  if c = 100590336000 then (.leaf 112 5 7) else
  if c = 2426112000 then (.leaf 2 1 7) else
  if c = 118879488000 then (.leaf 112 5 7) else
  if c = 26687232000 then (.leaf 2 1 7) else
  if c = 1307674368000 then (.leaf 28 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem done5 : atSite 9504000 5 job5 = true := by decide +kernel

def job6 (c : ℕ) : Plan :=
  if c = 186624000 then (.leaf 5 2 7) else
  if c = 73156608 then (.leaf 7 3 6) else
  if c = 9144576000 then (.split 2 (.leaf 8 5 7) (.split 2 (.leaf 8 5 7) (.split 2 (.leaf 8 5 7) (.split 2 (.leaf 16 11 7) (.leaf 112 5 7))))) else
  if c = 2052864000 then (.leaf 2 1 7) else
  if c = 804722688 then (.leaf 1 1 5) else
  if c = 100590336000 then (.leaf 112 5 7) else
  if c = 2426112000 then (.leaf 2 1 7) else
  if c = 951035904 then (.leaf 1 1 5) else
  if c = 118879488000 then (.leaf 112 5 7) else
  if c = 26687232000 then (.leaf 2 1 7) else
  if c = 10461394944 then (.leaf 1 1 5) else
  if c = 1307674368000 then (.leaf 28 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem done6 : atSite 9504000 6 job6 = true := by decide +kernel

def job7 (c : ℕ) : Plan :=
  if c = 73156608 then (.leaf 7 3 6) else
  if c = 9144576000 then (.split 2 (.leaf 4 5 7) (.split 2 (.leaf 4 5 7) (.split 2 (.leaf 8 5 7) (.split 2 (.leaf 16 11 7) (.leaf 112 5 7))))) else
  if c = 804722688 then (.leaf 2 1 7) else
  if c = 100590336000 then (.leaf 112 5 7) else
  if c = 951035904 then (.leaf 2 1 7) else
  if c = 118879488000 then (.leaf 112 5 7) else
  if c = 10461394944 then (.leaf 2 1 6) else
  if c = 1307674368000 then (.leaf 28 1 7) else
  .leaf 0 0 0
set_option maxHeartbeats 40000000 in
theorem done7 : atSite 9504000 7 job7 = true := by decide +kernel

def jobs (i : ℕ) : ℕ → Plan :=
  if i = 0 then job0 else
  if i = 1 then job1 else
  if i = 2 then job2 else
  if i = 3 then job3 else
  if i = 4 then job4 else
  if i = 5 then job5 else
  if i = 6 then job6 else
  job7
set_option maxHeartbeats 2800000 in
theorem verified : Table16 := by
  apply mirror_table jobs
  intro i hi
  interval_cases i
  · exact done0
  · exact done1
  · exact done2
  · exact done3
  · exact done4
  · exact done5
  · exact done6
  · exact done7

end Scale


theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1.H2 := Scale.sixteen Scale.verified
