import OMAReductions.R_arxiv_1812_04133_R1
import Mathlib

/-!
# Coexistence of first failures from nine small images and bounded prime tests

Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

H1 uses the large-prime cutoff of constantterm/gln at 9924a353
(serreUniformityRatAbove with b = 142), the rational singular-moduli
list and lifting of full images. No sharp cutoff at 37 is assumed here.

For H2 a single failure above 13 only needs testing against the nine
small levels and the remaining bounded primes. For H3 the certificates
are the ten maximal supports, ordered by inclusion of *prime powers*.
For instance {4,9} permits a simultaneous first failure at 4 and 9
but not at 2 and 9. A test of a small level only needs the preceding
powers in the nine-element set. The maximal supports encode the pair
and triple constraints together. See arXiv:1812.04133, Conjecture 12.
-/
namespace OMA.R_arxiv_1812_04133_R1_H2_R1
open OMA.S_arxiv_1812_04133
open scoped Classical

def H1 : Prop :=
  ∀ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants →
    ∀ p k : ℕ, p.Prime → IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p^i)} k →
      p ≤ 2^2^142 ∧ k ≤ (if p = 2 then 3 else if p = 3 then 2 else 1)

def H2 : Prop :=
  ∀ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants →
    ∀ p : ℕ, p.Prime → 13 < p → p ≤ 2^2^142 → ¬ ModSurjective E p →
      (∀ m ∈ ({2,3,4,5,7,8,9,11,13} : Finset ℕ), ModSurjective E m) ∧
      ∀ q : ℕ, q.Prime → 13 < q → q ≤ 2^2^142 → q ≠ p → ModSurjective E q

def H3 : Prop :=
  ∀ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants →
    let L : Finset ℕ := {2,3,4,5,7,8,9,11,13}
    ∃ S ∈ ({{2,3},{2,5},{2,7},{4,7},{4,9},{4,11},{8,13},{4,3,5},{8,3,5},{8,3,7}} :
        Finset (Finset ℕ)), ∀ m ∈ L, ¬ ModSurjective E m →
      (∀ n ∈ L, n ∣ m → n ≠ m → ModSurjective E n) → m ∈ S

theorem levels {p k : ℕ} (pr : p.Prime) (a : 0 < k)
    (b : k ≤ if p = 2 then 3 else if p = 3 then 2 else 1) :
    p^k ∈ ({2,3,4,5,7,8,9,11,13} : Finset ℕ) ∨ 13 < p ∧ p^k = p := by
  by_cases small : p ≤ 13
  · have fin : ∀ r ∈ Finset.range 14, Nat.Prime r →
        ∀ i ∈ Finset.Icc 1 (if r = 2 then 3 else if r = 3 then 2 else 1),
          r^i ∈ ({2,3,4,5,7,8,9,11,13} : Finset ℕ) := by decide +kernel
    exact .inl (fin p (Finset.mem_range.mpr (by omega)) pr k (Finset.mem_Icc.mpr ⟨a,b⟩))
  · have one : k = 1 := by split_ifs at b <;> omega
    exact .inr ⟨by omega,by rw [one,pow_one]⟩

theorem previous {E : RationalCurve} {p k : ℕ} (pr : p.Prime)
    (first : IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p^i)} k)
    (n : ℕ) (hn : n ∈ ({2,3,4,5,7,8,9,11,13} : Finset ℕ)) (d : n ∣ p^k) (neq : n ≠ p^k) :
    ModSurjective E n := by
  obtain ⟨a,h,rfl⟩ := (Nat.dvd_prime_pow pr).mp d
  have nz : a ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact (by decide : 1 ∉ ({2,3,4,5,7,8,9,11,13} : Finset ℕ)) hn
  by_contra fail
  have u := first.2 (show a ∈ {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p^i)}
    from ⟨Nat.pos_of_ne_zero nz,fail⟩)
  exact neq (congrArg (p ^ ·) (le_antisymm h u))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1812_04133_R1.H2 := by
  intro bound rare profiles E hj
  obtain ⟨S,valid,cover⟩ := profiles E hj
  let F (p k : ℕ) := p.Prime ∧ IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p^i)} k
  have mem {p q i j : ℕ} (ne : p ≠ q) (a : F p i) (b : F q j) : p^i ∈ S := by
    obtain ⟨bp,bi⟩ := bound E hj p i a.1 a.2
    rcases levels a.1 a.2.1.1 bi with m|⟨high,e⟩
    · exact cover _ m a.2.1.2 (previous a.1 a.2)
    have tests := rare E hj p a.1 high bp (by rw [← e];exact a.2.1.2)
    obtain ⟨bq,bj⟩ := bound E hj q j b.1 b.2
    exfalso
    apply b.2.1.2
    rcases levels b.1 b.2.1.1 bj with t|⟨big,r⟩
    · exact tests.1 _ t
    · rw [r]; exact tests.2 q b.1 big bq ne.symm
  have table : ∀ T ∈ ({{2,3},{2,5},{2,7},{4,7},{4,9},{4,11},{8,13},{4,3,5},{8,3,5},{8,3,7}} :
        Finset (Finset ℕ)), ∀ x ∈ T, ∀ y ∈ T, Nat.Coprime x y →
      x*y ∈ ({6,10,12,14,15,20,21,24,28,36,40,44,56,104} : Finset ℕ) ∧
      ∀ z ∈ T, Nat.Coprime x z → Nat.Coprime y z → x*y*z ∉ ({30,42,84} : Finset ℕ) := by
    decide +kernel
  have prime_pair {p q i j : ℕ} (ne : p ≠ q) (a : F p i) (b : F q j) :
      Nat.Coprime (p^i) (q^j) := ((Nat.coprime_primes a.1 b.1).mpr ne).pow i j
  constructor
  · intro p q i j ne a b
    exact (table S valid _ (mem ne a b) _ (mem ne.symm b a) (prime_pair ne a b)).1
  · intro p q r i j k pq pr qr a b c
    exact (table S valid _ (mem pq a b) _ (mem pq.symm b a) (prime_pair pq a b)).2
      _ (mem pr.symm c a) (prime_pair pr a c) (prime_pair qr b c)

end OMA.R_arxiv_1812_04133_R1_H2_R1
