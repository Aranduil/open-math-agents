import OMAReductions.R_oeis_a262922_R3_H1_R2_H2_R1_H3_R1

-- Credit: @Takagi-Masao
/-!
Every odd step adds. Write X k for the input at the odd step, C k for
the increment there, and A k for addition at the following even step.
An even addition requires a large input at the odd step three steps
earlier. A preceding halving gives a conflicting upper bound. Thus late
even additions propagate backwards by two pairs. Recurrence then forces
an exact affine formula on a progression, impossible modulo three.
-/
open OMA.S_oeis_a262922
namespace TripleTail

structure Pairs (R M : ℕ) (X : ℕ → ℕ) (A : ℕ → Prop) : Prop where
  plus : ∀ k ≥ M, A k → X (k+1) = X k + 2*(2*k+3+R)+1
  half : ∀ k ≥ M, ¬ A k → 2*X (k+1) = X k + (2*k+3+R)
  high : ∀ k ≥ M, A (k+1) → X (k+1) + (2*k+3+R)+5 ≤ X k
  odd : ∀ k ≥ M, (X k).gcd (2*k+3) = 1
  often : ∀ l ≥ M, ∃ k ≥ l, A k

namespace Pairs
variable {R M : ℕ} {X : ℕ → ℕ} {A : ℕ → Prop} (p : Pairs R M X A)
include p

lemma apart (k : ℕ) (hk : M ≤ k) (a : A k) : ¬ A (k+1) := by
  intro b
  have := p.high k hk b
  have := p.plus k hk a
  omega

/-- A halving restores the smaller bound. The initial excess is
charged against the increasing counter until it disappears. -/
lemma bound (k : ℕ) (hk : M ≤ k) :
    X (k+1) ≤ 5*(2*k+3+R) + (X M - (k-M)) ∧
    (¬ A k → X (k+1) ≤ 3*(2*k+3+R) + (X M - (k-M))) := by
  induction k, hk using Nat.le_induction with
  | base =>
    by_cases a : A M
    · have := p.plus M le_rfl a
      exact ⟨by omega, fun h => (h a).elim⟩
    · have := p.half M le_rfl a
      exact ⟨by omega, fun _ => by omega⟩
  | succ k hk ih =>
    by_cases a : A (k+1)
    · have := p.plus (k+1) (by omega) a
      have := ih.2 (fun b => p.apart k hk b a)
      exact ⟨by omega, fun h => (h a).elim⟩
    · have := p.half (k+1) (by omega) a
      have := ih.1
      exact ⟨by omega, fun _ => by omega⟩

lemma back (k : ℕ) (hk : M + X M ≤ k) (a : A (k+2)) : A k := by
  by_contra b
  have := (p.bound k (by omega)).2 b
  have := p.high (k+1) (by omega) a
  have := p.half (k+1) (by omega) (fun c => p.apart (k+1) (by omega) c a)
  omega

lemma forward (k : ℕ) (hk : M + X M ≤ k) (a : A k) : A (k+2) := by
  by_contra b
  have gap : ∀ i ≥ k+1, ¬ A i ∧ ¬ A (i+1) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact ⟨p.apart k (by omega) a, b⟩
    | succ i hi ih => exact ⟨ih.2, fun c => ih.1 (p.back i (by omega) c)⟩
  obtain ⟨i, hi, c⟩ := p.often (k+1) (by omega)
  exact (gap i hi).1 c

lemma triple (k : ℕ) (hk : M + X M ≤ k) (a : A k) :
    2*X (k+2) = X k + 3*(2*k+3+R) + 3 := by
  have := p.plus k (by omega) a
  have : 2*X (k+2) = X (k+1) + (2*(k+1)+3+R) := p.half (k+1) (by omega) (p.apart k (by omega) a)
  omega

def error (R k x : ℕ) := (x+21 - 3*(2*k+3+R)) + (3*(2*k+3+R) - (x+21))

lemma exactRow (k : ℕ) (hk : M + X M ≤ k) (a : A k) :
    X k + 21 = 3*(2*k+3+R) := by
  have descend : ∀ t i, M + X M ≤ i → A i → error R i (X i) ≤ t →
      X i + 21 = 3*(2*i+3+R) := by
    intro t
    induction t with
    | zero => intro i _ _ h; unfold error at h; omega
    | succ t ih =>
      intro i hi b h
      have := p.triple i hi b
      unfold error at h
      have := ih (i+2) (by omega) (p.forward i hi b) (by unfold error; omega)
      omega
  exact descend _ k hk a le_rfl

theorem impossible : False := by
  obtain ⟨k, hk, a⟩ := p.often (M+X M) (by omega)
  have avoid (i : ℕ) (hi : M+X M ≤ i) (b : A i) : ¬ 3 ∣ 2*i+3 := by
    intro h
    have := p.exactRow i hi b
    have h3 : 3 ∣ (X i).gcd (2*i+3) := Nat.dvd_gcd (by omega) h
    rw [p.odd i (by omega)] at h3
    omega
  have b := p.forward k hk a
  have h : k = 3*(k/3) ∨ k = 3*(k/3)+1 ∨ k = 3*(k/3)+2 := by omega
  rcases h with h|h|h
  · exact avoid k hk a ⟨2*(k/3)+1, by omega⟩
  · exact avoid (k+2) (by omega) b ⟨2*(k/3)+3, by omega⟩
  · exact avoid (k+4) (by omega) (p.forward (k+2) (by omega) b) ⟨2*(k/3)+5, by omega⟩

end Pairs

lemma add {R u n : ℕ} (h : (sequence R u n).gcd (n+2) = 1) :
    sequence R u (n+1) = sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_pos h]

lemma halve {R u n : ℕ} (h : (sequence R u n).gcd (n+2) = 2) :
    2 * sequence R u (n+1) = sequence R u n := by
  have hd := Nat.gcd_dvd_left (sequence R u n) (n+2)
  rw [h] at hd
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_neg (by omega), h, Nat.mul_div_cancel' hd]

theorem exclude {R u N M : ℕ} (hn : N ≤ M)
    (ht : ∀ n ≥ N, (sequence R u n).gcd (n+2) ≠ 1 ∨
      sequence R u (n+4) ≤ sequence R u (n+1))
    (ho : ∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1)
    (he : ∀ k ≥ M, (sequence R u (2*k)).gcd (2*k+2) ≤ 2)
    (hf : ∀ l ≥ M, ∃ k ≥ l, (sequence R u (2*k)).gcd (2*k+2) = 1) : False := by
  let X := fun k => sequence R u (2*k+1)
  let A := fun k => (sequence R u (2*k+2)).gcd (2*k+4) = 1
  have odd (k : ℕ) (hk : M ≤ k) :
      sequence R u (2*k+2) = sequence R u (2*k+1) + (2*k+3) + R :=
    add (n := 2*k+1) (ho k hk)
  apply Pairs.impossible (X := X) (A := A) (R := R) (M := M)
  refine ⟨?_, ?_, ?_, ho, ?_⟩
  · intro k hk ha
    have h : sequence R u (2*k+3) = sequence R u (2*k+2) + (2*k+4) + R :=
      add (n := 2*k+2) ha
    have := odd k hk
    dsimp [X]
    rw [show 2*(k+1)+1 = 2*k+3 by omega]
    omega
  · intro k hk ha
    have h := he (k+1) (by omega)
    rw [show 2*(k+1) = 2*k+2 by omega] at h
    change (sequence R u (2*k+2)).gcd (2*k+4) ≤ 2 at h
    have := Nat.gcd_pos_of_pos_right (sequence R u (2*k+2)) (show 0 < 2*k+4 by omega)
    unfold A at ha
    have eq : 2 * sequence R u (2*k+3) = sequence R u (2*k+2) :=
      halve (n := 2*k+2) (by change (sequence R u (2*k+2)).gcd (2*k+4) = 2; omega)
    have := odd k hk
    dsimp [X]
    rw [show 2*(k+1)+1 = 2*k+3 by omega]
    omega
  · intro k hk ha
    have low : sequence R u (2*k+5) ≤ sequence R u (2*k+2) :=
      (ht (2*k+1) (by omega)).resolve_left (fun h => h (ho k hk))
    have e : sequence R u (2*(k+1)+3) = sequence R u (2*(k+1)+2) + (2*(k+1)+4) + R :=
      add (n := 2*(k+1)+2) ha
    rw [show 2*(k+1)+3 = 2*k+5 by omega, odd (k+1) (by omega)] at e
    rw [odd k hk] at low
    dsimp [X]
    omega
  · intro l hl
    obtain ⟨j, hj, hg⟩ := hf (l+1) (by omega)
    refine ⟨j-1, by omega, ?_⟩
    unfold A
    rwa [show 2*(j-1)+2 = 2*j by omega, show 2*(j-1)+4 = 2*j+2 by omega]

end TripleTail

theorem OMA.solution : OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H3_R1.H3 := by
  intro R u N M _ _ hn ht ho he hf
  exact TripleTail.exclude hn ht ho he hf
