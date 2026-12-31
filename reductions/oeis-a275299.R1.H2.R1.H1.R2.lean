import OMAReductions.R_oeis_a275299_R1_H2_R1

/-!
# A275299: retain multiplicity by summing a quadratic character

Source: https://oeis.org/A275299
Credit: @retiredrats
The classical representation formula is recorded in https://oeis.org/A002325 .
For the complete shifted norms and the use of the mod 8 character, see
@billylubanski's contributions to A275299.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7db7ec1226dd53090e3b410d392b3333c903d2d/reductions/oeis-a275299.R1.H2.R1.lean

The previous split asks for four different shifts. A single shift can
already contribute four points. Keep all multiplicities in the signed
norm formula, dividing out at most four sign choices per point.
Consequently any collection of distinct shifts of total character sum
at least seven suffices. H3 is open. The norm-zero case is not needed.
-/

namespace OMA.R_oeis_a275299_R1_H2_R1_H1_R2

open Finset

def H1 : Prop :=
  let R := fun m : ℕ => (({v : ℤ × ℤ | v.1^2 + 2*v.2^2 = (m:ℤ)} : Set (ℤ × ℤ)).ncard : ℤ)
  ∀ p n : ℕ, p.Prime → 0 < n →
    R (p*n) + ZMod.χ₈' p * (if p ∣ n then R (n/p) else 0) = (1+ZMod.χ₈' p)*R n

def H2 : Prop :=
  let D := fun m : ℕ => ∑ d ∈ m.divisors, ZMod.χ₈' (d:ℕ)
  ∀ p n : ℕ, p.Prime → 0 < n →
    D (p*n) + ZMod.χ₈' p * (if p ∣ n then D (n/p) else 0) = (1+ZMod.χ₈' p)*D n

def H3 : Prop :=
  ∀ n : ℕ, 10000 < n → ∃ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, IsSquare ((t.1 : ℤ)-t.2) ∧ 2*t.1^3+t.2^2 < 2*n) ∧
    7 ≤ ∑ t ∈ S, ∑ d ∈ (2*n-(2*t.1^3+t.2^2)).divisors, ZMod.χ₈' (d:ℕ)

theorem initial :
    ({v : ℤ × ℤ | v.1^2+2*v.2^2=1} : Set (ℤ × ℤ)).ncard = 2 := by
  have eq : {v : ℤ × ℤ | v.1^2+2*v.2^2=1} = ({(1,0),(-1,0)} : Set (ℤ × ℤ)) := by
    ext ⟨x,y⟩
    simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
    constructor
    · intro h
      have hy : y=0 := by
        by_contra e
        have := sq_pos_of_ne_zero e
        have := sq_nonneg x
        omega
      subst y
      have he : (x-1)*(x+1)=0 := by linarith
      rcases mul_eq_zero.mp he with he|he
      · exact Or.inl ⟨by omega,rfl⟩
      · exact Or.inr ⟨by omega,rfl⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  rw [eq,Set.ncard_pair (by decide)]

theorem formula (h₁ : H1) (h₂ : H2) (m : ℕ) (hm : 0 < m) :
    (({v : ℤ × ℤ | v.1^2 + 2*v.2^2 = (m:ℤ)} : Set (ℤ × ℤ)).ncard : ℤ) =
      2 * ∑ d ∈ m.divisors, ZMod.χ₈' (d:ℕ) := by
  let R := fun m : ℕ => (({v : ℤ × ℤ | v.1^2 + 2*v.2^2 = (m:ℤ)} : Set (ℤ × ℤ)).ncard : ℤ)
  let D := fun m : ℕ => ∑ d ∈ m.divisors, ZMod.χ₈' (d:ℕ)
  change R m = 2*D m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m=1
    · subst m
      simp [R,D,initial]
    obtain ⟨p,hp,n,rfl⟩ := Nat.exists_prime_and_dvd h
    have hn : 0 < n := Nat.pos_of_ne_zero (fun e => by simp [e] at hm)
    have hl : n < p*n := by nlinarith [hp.two_le]
    have hi := ih n hl hn
    have ha : R (p*n) + ZMod.χ₈' p * (if p ∣ n then R (n/p) else 0) = (1+ZMod.χ₈' p)*R n :=
      h₁ p n hp hn
    have hb : D (p*n) + ZMod.χ₈' p * (if p ∣ n then D (n/p) else 0) = (1+ZMod.χ₈' p)*D n :=
      h₂ p n hp hn
    rw [hi] at ha
    by_cases dv : p ∣ n
    · have he := ih (n/p) ((Nat.div_lt_self hn hp.one_lt).trans hl)
        (Nat.div_pos (Nat.le_of_dvd hn dv) hp.pos)
      rw [if_pos dv,he] at ha
      rw [if_pos dv] at hb
      linarith only [ha,hb]
    · rw [if_neg dv] at ha hb
      linarith only [ha,hb]

theorem signEq {x y : ℤ} (h : x.natAbs=y.natAbs)
    (e : decide (x<0)=decide (y<0)) : x=y := by
  simp only [decide_eq_decide] at e
  omega

theorem fiberBound (n x d : ℕ) (s : IsSquare ((x:ℤ)-d))
    (lt : 2*x^3+d^2 < 2*n)
    (V : Finset (ℕ × ℕ × ℕ × ℕ))
    (hv : ∀ t, t ∈ V ↔ IsSquare ((t.1:ℤ)-t.2.1) ∧
      2*t.1^3+t.2.1^2+t.2.2.1^2+2*t.2.2.2^2=2*n) :
    ({v : ℤ × ℤ | v.1^2+2*v.2^2=((2*n-(2*x^3+d^2):ℕ):ℤ)} : Set (ℤ × ℤ)).ncard ≤
      4 * #{t ∈ V | (t.1,t.2.1)=(x,d)} := by
  let W := V.filter (fun t => (t.1,t.2.1)=(x,d))
  let F := fun t : ℤ × ℤ =>
    ((x,d,t.1.natAbs,t.2.natAbs),(decide (t.1<0),decide (t.2<0)))
  let U := (W : Set (ℕ × ℕ × ℕ × ℕ)) ×ˢ (Set.univ : Set (Bool × Bool))
  have key : U.ncard = 4*W.card := by
    unfold U
    rw [Set.ncard_prod,Set.ncard_coe_finset,Set.ncard_univ,Nat.card_eq_fintype_card]
    simp [mul_comm]
  change _ ≤ 4*W.card
  rw [← key]
  refine Set.ncard_le_ncard_of_injOn F ?_ ?_ ((finite_toSet W).prod Set.finite_univ)
  · intro t ht
    have e : t.1.natAbs^2+2*t.2.natAbs^2 = 2*n-(2*x^3+d^2) := by
      have h : (t.1.natAbs:ℤ)^2+2*(t.2.natAbs:ℤ)^2=((2*n-(2*x^3+d^2):ℕ):ℤ) := by
        rw [Int.natAbs_sq,Int.natAbs_sq]; exact ht
      exact_mod_cast h
    have mem : (x,d,t.1.natAbs,t.2.natAbs) ∈ V := by
      rw [hv]
      exact ⟨s,by dsimp; omega⟩
    exact ⟨mem_filter.mpr ⟨mem,rfl⟩, Set.mem_univ _⟩
  · intro a _ b _ eq
    simp only [F,Prod.mk.injEq] at eq
    exact Prod.ext (signEq eq.1.2.2.1 eq.2.1) (signEq eq.1.2.2.2 eq.2.2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a275299_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ n hn
  let R := {t : ℕ × ℕ × ℕ × ℕ | IsSquare ((t.1:ℤ)-t.2.1) ∧
    2*t.1^3+t.2.1^2+t.2.2.1^2+2*t.2.2.2^2=2*n}
  have fin : R.Finite := by
    apply (Set.finite_Iic ((2*n,2*n,2*n,2*n) : ℕ × ℕ × ℕ × ℕ)).subset
    rintro ⟨x,d,u,w⟩ ⟨_,e⟩
    change 2*x^3+d^2+u^2+2*w^2=2*n at e
    change x ≤ 2*n ∧ d ≤ 2*n ∧ u ≤ 2*n ∧ w ≤ 2*n
    have a (t : ℕ) : t ≤ t^2 := Nat.le_self_pow (by decide) t
    have b : x ≤ x^3 := Nat.le_self_pow (by decide) x
    have := a d
    have := a u
    have := a w
    omega
  let V := fin.toFinset
  let f := fun t : ℕ × ℕ × ℕ × ℕ => (t.1,t.2.1)
  let D := fun t : ℕ × ℕ => ∑ d ∈ (2*n-(2*t.1^3+t.2^2)).divisors, ZMod.χ₈' (d:ℕ)
  obtain ⟨S,hs,hm⟩ := h₃ n hn
  have h (t : ℕ × ℕ) (ht : t ∈ S) : D t ≤ 2*(#{v ∈ V | f v = t}:ℤ) := by
    obtain ⟨x,d⟩ := t
    obtain ⟨s,b⟩ := hs _ ht
    change 2*x^3+d^2 < 2*n at b
    have hb := fiberBound n x d s b V (fun _ => fin.mem_toFinset)
    have eq := formula h₁ h₂ (2*n-(2*x^3+d^2)) (by omega)
    unfold D
    dsimp only [f]
    omega
  have hsum := sum_le_sum h
  rw [← mul_sum,← Nat.cast_sum, sum_card_fiberwise_eq_card_filter] at hsum
  have hh : 7 ≤ ∑ t ∈ S, D t := hm
  have bound := card_filter_le V (fun v => f v ∈ S)
  change 4 ≤ R.ncard
  rw [Set.ncard_eq_toFinset_card _ fin]
  change 4 ≤ V.card
  omega

end OMA.R_oeis_a275299_R1_H2_R1_H1_R2
