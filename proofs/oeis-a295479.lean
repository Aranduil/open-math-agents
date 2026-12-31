import OMAStatements.S_oeis_a295479
import Mathlib

/-!
# OEIS A295479: a(n/2) is an integer for every natural number n, with x! = Gamma(x+1)

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Numerator coefficients U = (24, 4, 1), denominator coefficients V = (12, 8, 7, 2); both lists have
the same sum and the same number of odd entries. (1) n = 2m: a(m) is a ratio of ordinary factorials.
(2) n odd: for odd h, Gamma(h/2 + 1) = h! * sqrt(pi) / (2^h * ((h-1)/2)!); the sqrt(pi) factors
cancel because U and V have equally many odd entries, and a(n/2) becomes 2^(e*n) times a ratio of
factorials of floors floor(c*n/2), with e >= 0. (3) Landau's criterion: by Legendre's formula the
p-adic valuation of such a ratio is a sum over j >= 1 of the step function F(t) = sum of floor(u*t)
minus sum of floor(v*t) at t = m/p^j; F has period 1 (equal coefficient sums) and is constant on
cells [j/L, (j+1)/L) with L the lcm of the coefficients, so F >= 0 is a finite check, done
separately for the even and the odd case. Hence every prime valuation is nonnegative and the ratio
is an integer.
-/

open OMA.S_oeis_a295479

namespace OMA.A295479Proof

-- Reduction of rational floor sums to a finite common-denominator certificate.
lemma factorial_prod_ne_zero (C : List ℕ) : (C.map Nat.factorial).prod ≠ 0 := by
  simp [List.prod_eq_zero_iff, Nat.factorial_ne_zero]

lemma factorial_prod_valuation (C : List ℕ) (p b : ℕ) (hp : p.Prime)
    (hb : ∀ c ∈ C, Nat.log p c < b) :
    padicValNat p (C.map Nat.factorial).prod =
      ∑ i ∈ Finset.Ico 1 b, (C.map fun c => c / p ^ i).sum := by
  have : Fact p.Prime := ⟨hp⟩
  induction C with
  | nil => simp
  | cons c C ih =>
    have hc := hb c (by simp)
    have ht : ∀ x ∈ C, Nat.log p x < b := fun x hx => hb x (by simp [hx])
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [padicValNat.mul (Nat.factorial_ne_zero c) (factorial_prod_ne_zero C),
      padicValNat_factorial hc, ih ht, Finset.sum_add_distrib]

lemma factorial_prod_dvd (A B : List ℕ)
    (hfloor : ∀ q : ℕ, 0 < q →
      (B.map fun b => b / q).sum ≤ (A.map fun a => a / q).sum) :
    (B.map Nat.factorial).prod ∣ (A.map Nat.factorial).prod := by
  apply (Nat.factorization_prime_le_iff_dvd
    (factorial_prod_ne_zero B) (factorial_prod_ne_zero A)).mp
  intro p hp
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  have hbound (C : List ℕ) (hC : C.sum ≤ A.sum + B.sum) :
      ∀ c ∈ C, Nat.log p c < A.sum + B.sum + 1 := by
    intro c hc
    have hcs := List.single_le_sum (fun x _ => Nat.zero_le x) c hc
    exact lt_of_le_of_lt ((Nat.log_le_self p c).trans (hcs.trans hC))
      (Nat.lt_succ_self _)
  rw [factorial_prod_valuation B p (A.sum + B.sum + 1) hp (hbound B (by omega)),
    factorial_prod_valuation A p (A.sum + B.sum + 1) hp (hbound A (by omega))]
  exact Finset.sum_le_sum (fun i _ => hfloor (p ^ i) (pow_pos hp.pos i))

lemma gamma_half_factorial (k : ℕ) :
    Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) =
      ((2 * k + 1).factorial : ℝ) * Real.sqrt Real.pi /
        ((2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ)) := by
  have harg : (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = (k + 1 : ℕ) + (1 : ℝ) / 2 := by
    push_cast
    ring
  rw [harg, Real.Gamma_nat_add_half]
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
  push_cast
  rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add]
  field_simp
  ring

lemma landau_factorial_dvd (A B : List ℕ) (L : ℕ) (hL : 0 < L)
    (hA : ∀ c ∈ A, 0 < c ∧ c ∣ L) (hB : ∀ c ∈ B, 0 < c ∧ c ∣ L)
    (hs : A.sum = B.sum)
    (hcheck : ∀ j : Fin L, (B.map fun c => j.val / (L / c)).sum ≤
      (A.map fun c => j.val / (L / c)).sum)
    (n d : ℕ) :
    (B.map fun c => (c * n / d).factorial).prod ∣
      (A.map fun c => (c * n / d).factorial).prod := by
  have red (m q : ℕ) (C : List ℕ) (h : ∀ c ∈ C, 0 < c ∧ c ∣ L) :
      (C.map fun c => c*m/q).sum =
        (C.map fun c => L*m/q%L/(L/c)).sum + C.sum*(L*m/q/L) := by
    induction C with
    | nil => simp
    | cons c C ih =>
      obtain ⟨p,d⟩ := h c (by simp)
      have a : 0 < L/c := Nat.div_pos (Nat.le_of_dvd hL d) p
      have b := Nat.div_mul_cancel d
      have g : c*m/q = L*m/q/(L/c) := by
        rw [Nat.div_div_eq_div_mul,mul_comm q,← Nat.mul_div_mul_left (c*m) q a,← mul_assoc,b]
      have f (j) : j/(L/c) = j%L/(L/c) + c*(j/L) := by
        rw [← Nat.add_mul_div_left _ _ a,←mul_assoc,b,Nat.mod_add_div]
      simp only [List.map_cons,List.sum_cons]
      rw [g, f, ih (fun k hk => h k (by simp [hk]))]; ring
  have hf (q : ℕ) (_ : 0<q) :
      ((B.map fun c => c*n/d).map fun x => x/q).sum ≤
        ((A.map fun c => c*n/d).map fun x => x/q).sum := by
    simp only [List.map_map,Function.comp_def,Nat.div_div_eq_div_mul]
    rw [red n _ B hB,red n _ A hA,hs]
    exact Nat.add_le_add_right (hcheck ⟨_,Nat.mod_lt _ hL⟩) _
  simpa only [List.map_map,Function.comp_def] using
    factorial_prod_dvd (A.map fun c => c*n/d) (B.map fun c => c*n/d) hf

lemma fac_nat (k : ℕ) : fac (k : ℝ) = (k.factorial : ℝ) :=
  Real.Gamma_nat_eq_factorial k

lemma fac_half_odd (n : ℕ) (hn : n % 2 = 1) :
    fac ((n : ℝ) / 2) = (n.factorial : ℝ) * Real.sqrt Real.pi /
      ((2 : ℝ) ^ n * ((n / 2).factorial : ℝ)) := by
  simpa only [show 2 * (n / 2) + 1 = n by omega, fac] using gamma_half_factorial (n / 2)

lemma int {x : ℝ} {N D : ℕ} (h : D ∣ N) (p : D ≠ 0) (e : x=(N:ℝ)/D) :
    ∃ z : ℤ, x=(z:ℝ) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k,by rw [e];push_cast;exact mul_div_cancel_left₀ _ (by exact_mod_cast p)⟩

lemma half (n : ℕ) (hn : n % 2=1) (c : ℕ) :
    fac ((c:ℝ)*(n/2)) = if c%2=0 then (((c/2)*n).factorial:ℝ)
      else ((c*n).factorial:ℝ) * Real.sqrt Real.pi /
        ((2:ℝ)^(c*n) * ((c*n/2).factorial:ℝ)) := by
  split_ifs with e
  · rw [← fac_nat]
    congr 1
    have h : ((c:ℝ))=2*↑(c/2:ℕ) := by exact_mod_cast (show c=2*(c/2) by omega)
    rw [h]; push_cast; ring
  rw [← fac_half_odd (c*n) (by rw [Nat.mul_mod,hn]; omega)]
  congr 1; push_cast; ring

end OMA.A295479Proof

open OMA.A295479Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a295479.main := by
  intro n
  obtain ⟨m,h|h⟩ := Nat.even_or_odd' n
  · subst n
    have r := landau_factorial_dvd [24, 4, 1] [12, 8, 7, 2] 168 (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) m 1
    simp at r
    refine int r (by positivity) ?_
    rw [show ((2*m:ℕ):ℝ)/2=(m:ℝ) by push_cast;ring,a]
    simp only [← Nat.cast_ofNat (R := ℝ),← Nat.cast_mul,fac_nat]
    push_cast
    ring
  have r := landau_factorial_dvd [24, 7, 4] [14, 12, 8, 1] 168 (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) n 2
  simp [show 24*n/2=12*n by omega,show 4*n/2=2*n by omega,show 14*n/2=7*n by omega,show 12*n/2=6*n by omega,show 8*n/2=4*n by omega] at r
  refine int (dvd_mul_of_dvd_right r (2^(6*n))) (by positivity) ?_
  have odd : n%2=1 := by omega
  rw [a]
  have f := half n odd
  have g := fac_half_odd n odd
  simp only [← Nat.cast_ofNat (R := ℝ)] at f g ⊢
  simp only [f,g]
  norm_num only [Nat.reduceMod,Nat.reduceDiv,ite_true,ite_false,one_mul,Nat.cast_ofNat]
  push_cast
  simp only [pow_mul']
  field_simp
