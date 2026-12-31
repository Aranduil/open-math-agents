import OMAStatements.S_oeis_a216240
import Mathlib

/-!
For the alternating sieve, a semiprime survives exactly when both prime
factors escape selection. An increasing injection of primes into escaping
primes with bounded multiplicative displacement transfers every ordinary
semiprime to a survivor with bounded displacement.
-/
namespace OMA.R_oeis_a216240_R1

open OMA.S_oeis_a216240

private theorem lower {n k : ℕ} (h : n ∈ L k) : 2 ≤ n := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.1

private theorem prime_mem {p : ℕ} (hp : p.Prime) (k : ℕ) : p ∈ L k := by
  induction k with
  | zero => exact hp.two_le
  | succ k ih =>
    refine ⟨ih, ?_⟩
    by_cases hd : (Nat.nth (fun m => m ∈ L k) (2*k)) ∣ p
    · have hne : (Nat.nth (fun m => m ∈ L k) (2*k)) ≠ 0 := fun hz => hp.ne_zero (by simpa [hz] using hd)
      have hm := Nat.nth_mem_of_ne_zero hne
      have hlo : 2 ≤ (Nat.nth (fun m => m ∈ L k) (2*k)) := lower (k := k) hm
      exact Or.inl ((hp.dvd_iff_eq (by omega)).mp hd)
    · exact Or.inr hd

private theorem pick_ge (k : ℕ) : 2 ≤ (Nat.nth (fun m => m ∈ L k) (2*k)) := by
  have hi : (Set.ofPred (fun m => m ∈ L k)).Infinite :=
    Nat.infinite_setOfPred_prime.mono (fun _ hp => prime_mem hp k)
  exact lower (k := k) (Nat.nth_mem_of_infinite hi (2*k))

theorem semiprime_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    A (p*q) ↔ (p.Prime ∧ ∀ k, (Nat.nth (fun m => m ∈ L k) (2*k)) ≠ p) ∧ (q.Prime ∧ ∀ k, (Nat.nth (fun m => m ∈ L k) (2*k)) ≠ q) := by
  constructor
  · intro h
    have hk (k : ℕ) := (h.2 (k+1)).2
    change ∀ k, p*q = (Nat.nth (fun m => m ∈ L k) (2*k)) ∨ ¬(Nat.nth (fun m => m ∈ L k) (2*k)) ∣ p*q at hk
    have hpp : p < p*q := by nlinarith [hp.two_le,hq.two_le,Nat.mul_le_mul_left p hq.two_le]
    have hqq : q < p*q := by nlinarith [hp.two_le,hq.two_le,Nat.mul_le_mul_right q hp.two_le]
    refine ⟨⟨hp, ?_⟩, ⟨hq, ?_⟩⟩
    · intro k he
      rcases hk k with h|h <;> rw [he] at h
      · omega
      · exact h (dvd_mul_right p q)
    · intro k he
      rcases hk k with h|h <;> rw [he] at h
      · omega
      · exact h (dvd_mul_left q p)
  · rintro ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩
    refine ⟨by simp [Nat.prime_mul_iff, hp.ne_one, hq.ne_one], ?_⟩
    intro k
    induction k with
    | zero => exact le_trans hp.two_le (Nat.le_mul_of_pos_right _ hq.pos)
    | succ k ih =>
      refine ⟨ih, ?_⟩
      by_cases hd : (Nat.nth (fun m => m ∈ L k) (2*k)) ∣ p*q
      · obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp hd
        have hlo := pick_ge k
        have hs := h₁ k
        have ht := h₂ k
        rcases (Nat.dvd_prime hp).mp ha with ha|ha <;>
          rcases (Nat.dvd_prime hq).mp hb with hb|hb <;>
          rw [ha,hb] at hab <;> try simp only [one_mul,mul_one] at hab
        all_goals grind
      · exact Or.inr hd

def H1 : Prop := ∃ (c : ℕ) (f : ℕ → ℕ), 0 < c ∧
  StrictMonoOn f {p | Nat.Prime p} ∧ ∀ p, p.Prime → ((f p).Prime ∧ ∀ k, (Nat.nth (fun m => m ∈ L k) (2*k)) ≠ f p) ∧ f p ≤ c*p

/-- A sieve-independent consequence of the usual semiprime counting asymptotic. -/
def H2 : Prop := ∀ d : ℕ, 0 < d → ∃ n : ℕ, ∀ x ≥ n,
  Nat.primeCounting x < ({a : ℕ × ℕ | a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1*a.2 ≤ x/d} : Set _).ncard

private theorem first_factor {a b c d : ℕ} (ha : a.Prime) (hc : c.Prime) (hd : d.Prime)
    (hab : a ≤ b) (hcd : c ≤ d) (eq : a*b = c*d) (hb : b.Prime) : a = c := by
  have h1 : a ∣ c*d := eq ▸ dvd_mul_right a b
  have h2 : c ∣ a*b := eq.symm ▸ dvd_mul_right c d
  rcases ha.dvd_mul.mp h1 with h|h
  · exact ((hc.dvd_iff_eq ha.ne_one).mp h).symm
  · have e := (hd.dvd_iff_eq ha.ne_one).mp h
    rcases hc.dvd_mul.mp h2 with h'|h'
    · exact (ha.dvd_iff_eq hc.ne_one).mp h'
    · have e' := (hb.dvd_iff_eq hc.ne_one).mp h'
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216240.main := by
  rintro ⟨c,f,hc,hmono,hf⟩ hcount
  obtain ⟨n,hn⟩ := hcount (c*c) (Nat.mul_pos hc hc)
  refine ⟨n,fun x hx => (hn x hx).trans_le ?_⟩
  refine Set.ncard_le_ncard_of_injOn (fun a : ℕ × ℕ => f a.1 * f a.2) ?_ ?_ ?_
  · rintro ⟨p,q⟩ ⟨hp,hq,_,hbound⟩
    obtain ⟨hsp,hp'⟩ := hf p hp
    obtain ⟨hsq,hq'⟩ := hf q hq
    refine ⟨?_,(semiprime_iff hsp.1 hsq.1).mpr ⟨hsp,hsq⟩⟩
    calc
      _ ≤ (c*p)*(c*q) := Nat.mul_le_mul hp' hq'
      _ = (p*q)*(c*c) := by ring
      _ ≤ x := Nat.mul_le_of_le_div _ _ _ hbound
  · rintro ⟨p,q⟩ ⟨hp,hq,hpq,_⟩ ⟨r,s⟩ ⟨hr,hs,hrs,_⟩ he
    change f p * f q = f r * f s at he
    have e := first_factor (hf p hp).1.1 (hf r hr).1.1 (hf s hs).1.1
      (hmono.monotoneOn hp hq hpq) (hmono.monotoneOn hr hs hrs) he (hf q hq).1.1
    have e' := Nat.eq_of_mul_eq_mul_left (hf r hr).1.1.pos (e ▸ he)
    exact Prod.ext (hmono.injOn hp hr e) (hmono.injOn hq hs e')
  · exact (Set.finite_Iic x).subset fun _ h => h.1

end OMA.R_oeis_a216240_R1
