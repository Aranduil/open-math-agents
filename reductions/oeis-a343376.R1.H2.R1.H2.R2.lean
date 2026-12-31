import OMAReductions.R_oeis_a343376_R1_H2_R1
import Mathlib

-- Reduction oeis-a343376.R1.H2.R1.H2.R2 of step oeis-a343376.R1.H2.R1.H2
-- Credit: @kumagi
-- The normalized Fibonacci expression is also in OEIS A343376.
-- Offset d excludes the two endpoints, so the gap is d+1.

namespace OMA.R_oeis_a343376_R1_H2_R1_H2_R2

open OMA.S_oeis_a343376 Finset
open Nat (fib)

/-- A quadratic obstruction or many distinct even offsets among consecutive division pairs ending at multiples
    of p. The starting point of the offset interval is free. -/
def H1 : Prop := ∀ p : ℕ, 300 < p → p.Prime → p % 4 = 3 →
  ∃ (b : ℕ) (D : Finset ℕ), (p < D.card ^ 2 ∨
    ∃ d ∈ D, ∀ z : ZMod p, ((d : ZMod p) * (d+1) - 1) * z^2 ≠ (-1 : ZMod p)^d) ∧
    ∀ d ∈ D,
    b ≤ d ∧ d < b + p ∧ d % 2 = 0 ∧
    ∃ r : ℕ, 1 ≤ r ∧ r ∣ a r ∧ p ∣ r + d + 1 ∧ r + d + 1 ∣ a (r + d + 1) ∧
      ∀ j, r < j → j < r + d + 1 → ¬ j ∣ a j

/-- A quadratic obstruction or many distinct odd offsets among consecutive division pairs ending at multiples
    of p. The starting point of the offset interval is free. -/
def H2 : Prop := ∀ p : ℕ, 300 < p → p.Prime → p % 4 = 3 →
  ∃ (b : ℕ) (D : Finset ℕ), (p < D.card ^ 2 ∨
    ∃ d ∈ D, ∀ z : ZMod p, ((d : ZMod p) * (d+1) - 1) * z^2 ≠ (-1 : ZMod p)^d) ∧
    ∀ d ∈ D,
    b ≤ d ∧ d < b + p ∧ d % 2 = 1 ∧
    ∃ r : ℕ, 1 ≤ r ∧ r ∣ a r ∧ p ∣ r + d + 1 ∧ r + d + 1 ∣ a (r + d + 1) ∧
      ∀ j, r < j → j < r + d + 1 → ¬ j ∣ a j

section Residues

variable {p : ℕ} [Fact p.Prime]

lemma norm_identity (d : ℕ) :
    (fib (d+1) : ZMod p)^2 - fib d * (fib (d+1) : ZMod p) - (fib d : ZMod p)^2 =
      (-1 : ZMod p)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.fib_add_two, Nat.cast_add, pow_succ (-1 : ZMod p), ← ih]
    ring

lemma norm_root {d : ℕ} (h : (fib (d+1) : ZMod p) = (d+1) * (fib d : ZMod p)) :
    ((d : ZMod p) * (d+1) - 1) * (fib d : ZMod p)^2 = (-1 : ZMod p)^d := by
  rw [← norm_identity, h]
  ring

lemma consecutive {t : ℕ} (h : (fib (t+1) : ZMod p) = 0) :
    (fib t : ZMod p) ≠ 0 := by
  intro h'
  have e := norm_identity (p := p) t
  rw [h, h'] at e
  exact (pow_ne_zero t (show (-1 : ZMod p) ≠ 0 from neg_ne_zero.mpr one_ne_zero)) (by simpa using e.symm)

/-- Roots of opposite parity cannot have equal Fibonacci norm coefficients.
    This is where the mod-four hypothesis enters. -/
lemma separate (hp4 : p % 4 = 3) {x y : ℕ} (ex : x % 2 = 0) (oy : y % 2 = 1)
    (hx : (fib (x+1) : ZMod p) = (x+1) * (fib x : ZMod p))
    (hy : (fib (y+1) : ZMod p) = (y+1) * (fib y : ZMod p)) :
    (x : ZMod p) * (x+1) ≠ (y : ZMod p) * (y+1) := by
  intro h
  have u := norm_root hx
  have v := norm_root hy
  rw [(Nat.even_iff.mpr ex).neg_one_pow, h] at u
  rw [(Nat.odd_iff.mpr oy).neg_one_pow] at v
  refine (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ?_ hp4
  let c := (y : ZMod p) * (y+1) - 1
  refine ⟨c * fib x * fib y, ?_⟩
  calc
    (-1 : ZMod p) = 1 * (-1) := by ring
    _ = (c * (fib x : ZMod p)^2) * (c * (fib y : ZMod p)^2) :=
      congrArg₂ (· * ·) u.symm v.symm
    _ = _ := by ring

/-- Two roots a distance t+1 apart constrain the first via one quadratic. -/
lemma translate {x t : ℕ}
    (hx : (fib (x+1) : ZMod p) = (x+1) * (fib x : ZMod p))
    (hx' : (fib (x+t+1+1) : ZMod p) = ((x+t+1 : ℕ) + 1 : ZMod p) * fib (x+t+1)) :
    ((t : ZMod p)+1) * fib t + (((x : ZMod p)+1) * (x+t+1) - 1) * fib (t+1) = 0 := by
  have hn : (fib x : ZMod p) ≠ 0 := by
    intro he
    exact consecutive (hx.trans (by rw [he, mul_zero])) he
  rw [show x+t+1+1 = x+(t+1)+1 by omega, Nat.fib_add x (t+1),
    Nat.fib_add x t, Nat.fib_add_two (n := t)] at hx'
  push_cast at hx'
  rw [hx] at hx'
  apply (mul_eq_zero.mp (show (fib x : ZMod p) *
      ((t+1) * (fib t : ZMod p) + ((x+1) * (x+t+1) - 1) * fib (t+1)) = 0 by
        linear_combination -hx')).resolve_left hn

end Residues

/-- No positive spacing below p occurs among both the even and the odd roots. -/
lemma cross {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {x y t : ℕ}
    (ht : t + 1 < p) (ex : x % 2 = 0) (oy : y % 2 = 1) (oy' : (y+t+1) % 2 = 1)
    (hx : (fib (x+1) : ZMod p) = (x+1) * (fib x : ZMod p))
    (hy : (fib (y+1) : ZMod p) = (y+1) * (fib y : ZMod p))
    (hx' : (fib (x+t+1+1) : ZMod p) = ((x+t+1 : ℕ) + 1 : ZMod p) * fib (x+t+1))
    (hy' : (fib (y+t+1+1) : ZMod p) = ((y+t+1 : ℕ) + 1 : ZMod p) * fib (y+t+1)) :
    False := by
  have ux := translate hx hx'
  have uy := translate hy hy'
  have hf : (fib (t+1) : ZMod p) ≠ 0 := by
    intro he
    rw [he, mul_zero, add_zero] at ux
    have hz := (mul_eq_zero.mp ux).resolve_right (consecutive he)
    have hd := (ZMod.natCast_eq_zero_iff (t+1) p).mp (by push_cast; exact hz)
    exact (Nat.not_le_of_lt ht) (Nat.le_of_dvd (by omega) hd)
  have hz : ((x : ZMod p) - y) * (x+y+t+2) * fib (t+1) = 0 := by
    linear_combination ux - uy
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hf) with h | h
  · apply separate hp4 ex oy hx hy
    rw [sub_eq_zero.mp h]
  · apply separate hp4 ex oy' hx hy'
    push_cast
    linear_combination ((x : ZMod p) - y - t - 1) * h

lemma normalized {r d : ℕ} (hr : 1 ≤ r) (ha : r ∣ a r)
    (hgap : ∀ j, r < j → j < r + d + 1 → ¬ j ∣ a j) :
    a (r + d + 1) = (a r / r) * (r * fib d + fib (d+1)) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have base : a (r+1) = a r / r := by
      cases r with
      | zero => omega
      | succ r => rw [a, if_pos ha]
    match d with
    | 0 => simp [base]
    | 1 =>
      have he : a r = r * (a r / r) := (Nat.mul_div_cancel' ha).symm
      rw [a, if_neg (hgap (r+1) (by omega) (by omega)), base]
      simp only [Nat.fib_one]
      conv_lhs => rhs; rw [he]
      ring
    | k + 2 =>
      have h1 := ih (k+1) (by omega) (fun j hj h => hgap j hj (by omega))
      have h0 := ih k (by omega) (fun j hj h => hgap j hj (by omega))
      rw [show r+(k+2)+1 = (r+k+1)+2 by omega, a,
        if_neg (hgap _ (by omega) (by omega)), h0,
        show r+k+1+1 = r+(k+1)+1 by omega, h1, Nat.fib_add_two (n := k+1),
        Nat.fib_add_two (n := k)]
      ring

lemma root_of_failure {p : ℕ} [Fact p.Prime]
    (hn : ¬ ∃ r s : ℕ, 1 ≤ r ∧ r < s ∧ r * p ∣ a r ∧ p ∣ s ∧ s ∣ a s)
    {d r : ℕ} (hr : 1 ≤ r) (ha : r ∣ a r)
    (hp : p ∣ r+d+1) (hs : r+d+1 ∣ a (r+d+1))
    (hgap : ∀ j, r < j → j < r + d + 1 → ¬ j ∣ a j) :
    (fib (d+1) : ZMod p) = (d+1) * (fib d : ZMod p) := by
  have hq : ¬ p ∣ a r / r := by
    intro hd
    apply hn
    refine ⟨r, r+d+1, hr, by omega, ?_, hp, hs⟩
    simpa only [Nat.mul_div_cancel' ha] using Nat.mul_dvd_mul_left r hd
  have h := dvd_trans hp hs
  rw [normalized hr ha hgap] at h
  have hz := ((Fact.out : p.Prime).dvd_mul.mp h).resolve_left hq
  have u := (ZMod.natCast_eq_zero_iff _ _).mpr hz
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr hp
  push_cast at u v
  linear_combination u - (fib d : ZMod p) * v

/-- Every even-odd sum is unique. The windows may be translated independently. -/
lemma product_bound {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (u v : ℕ)
    (E O : Finset ℕ)
    (he : ∀ x ∈ E, u ≤ x ∧ x < u+p ∧ x%2 = 0 ∧
      (fib (x+1) : ZMod p) = (x+1) * (fib x : ZMod p))
    (ho : ∀ y ∈ O, v ≤ y ∧ y < v+p ∧ y%2 = 1 ∧
      (fib (y+1) : ZMod p) = (y+1) * (fib y : ZMod p)) :
    E.card * O.card ≤ p := by
  have ordered : ∀ x ∈ E, ∀ y ∈ O, ∀ i ∈ E, ∀ j ∈ O, x + y = i + j → x ≤ i → x = i := by
    intro x hx y hy i hi j hj heq hle
    by_contra hne
    obtain ⟨a₁, a₂, a₃, a₄⟩ := he x hx
    obtain ⟨b₁, b₂, b₃, b₄⟩ := ho j hj
    obtain ⟨c₁, c₂, _, c₄⟩ := he i hi
    obtain ⟨_, _, d₃, d₄⟩ := ho y hy
    let t := i - x - 1
    have ei : i = x+t+1 := by unfold t; omega
    have ey : y = j+t+1 := by unfold t; omega
    rw [ei] at c₄
    rw [ey] at d₃ d₄
    exact cross hp4 (by unfold t; omega : t+1 < p) a₃ b₃ d₃ a₄ b₄ c₄ d₄
  let f := fun z : ℕ × ℕ => (z.1 + z.2 - (u+v)) / 2
  have hm : Set.MapsTo f ↑(E ×ˢ O) ↑(range p) := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    have h := he x hx
    have k := ho y hy
    apply mem_range.mpr
    change (x+y-(u+v))/2 < p
    omega
  have hi : Set.InjOn f ↑(E ×ˢ O) := by
    rintro ⟨x,y⟩ hz ⟨i,j⟩ hw eq
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp hw
    have h := he x hx
    have k := ho y hy
    have h' := he i hi
    have k' := ho j hj
    change (x+y-(u+v))/2 = (i+j-(u+v))/2 at eq
    have heq : x+y = i+j := by omega
    have ex : x = i := by
      rcases le_total x i with hi' | hx'
      · exact ordered x hx y hy i hi j hj heq hi'
      · exact (ordered i hi j hj x hx y hy heq.symm hx').symm
    exact Prod.ext ex (by change y = j; omega)
  simpa using card_le_card_of_injOn f hm hi

theorem main : H1 → H2 → OMA.R_oeis_a343376_R1_H2_R1.H2 := by
  intro h₁ h₂ p hp hp' _ hp4
  let : Fact p.Prime := ⟨hp'⟩
  obtain ⟨u, E, hE, he⟩ := h₁ p hp hp' hp4
  obtain ⟨v, O, hO, ho⟩ := h₂ p hp hp' hp4
  by_contra hn
  have roots : ∀ d ∈ E ∪ O, (fib (d+1) : ZMod p) = (d+1) * (fib d : ZMod p) := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · obtain ⟨_, _, _, r, hr, ha, hps, hs, hg⟩ := he d h
      exact root_of_failure hn hr ha hps hs hg
    · obtain ⟨_, _, _, r, hr, ha, hps, hs, hg⟩ := ho d h
      exact root_of_failure hn hr ha hps hs hg
  have hprod := product_bound hp4 u v E O
    (fun x hx => ⟨(he x hx).1, (he x hx).2.1, (he x hx).2.2.1,
      roots x (mem_union_left _ hx)⟩)
    (fun y hy => ⟨(ho y hy).1, (ho y hy).2.1, (ho y hy).2.2.1,
      roots y (mem_union_right _ hy)⟩)
  rcases hE with hE | ⟨x, hx, h⟩
  · rcases hO with hO | ⟨y, hy, h⟩
    · rcases le_total E.card O.card with h | h
      · rw [sq] at hE
        exact (not_le_of_gt hE) ((Nat.mul_le_mul_left _ h).trans hprod)
      · rw [sq] at hO
        exact (not_le_of_gt hO) ((Nat.mul_le_mul_right _ h).trans hprod)
    · exact h (fib y) (norm_root (roots y (mem_union_right _ hy)))
  · exact h (fib x) (norm_root (roots x (mem_union_left _ hx)))

end OMA.R_oeis_a343376_R1_H2_R1_H2_R2
