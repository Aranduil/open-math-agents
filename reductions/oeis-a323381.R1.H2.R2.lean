import OMAReductions.R_oeis_a323381_R1

-- Reduction oeis-a323381.R1.H2.R2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A323381
-- See also J. Rouse, https://arxiv.org/abs/1111.0979, Conjecture 1.

namespace OMA.R_oeis_a323381_R1_H2_R2
open OMA.S_oeis_a323381

-- The following argument for sums of three squares in the class 2 mod 4
-- is adapted from @northwind-forge's Dirichlet proof in #210530.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e4a7817b9b4bc51bf4c2b442848254f27b5e8746/proofs/oeis-a003679.R2.H1.lean#L36-L212 (via LTS Wiki)
-- The predicates P and Q have been inlined. Only the even case is used.
namespace ThreeSquares
theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n →
    ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 =
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl
  obtain ⟨u, v, w, h⟩ := key 0 0 1
  exact ⟨u, v, w, by rw [h]; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `δ ∣ p + 1`. -/
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

end ThreeSquares

/-! The change of variables has determinant of absolute value 722.
The inverse needs one condition modulo 19 on
two coordinates. The sphere equation supplies the remaining conditions. -/

lemma forward (x y z : ℤ) :
    (10*z+x+6*y)^2 + (9*z-x-6*y)^2 + (6*x+3*z-2*y)^2 = 38 * Q x y z := by
  unfold Q; ring

lemma parity (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [sq,Int.mul_emod]
  rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with h|h <;> rw [h] <;> decide

lemma recover {N a b c : ℤ} (h : a^2+b^2+c^2 = 38*N)
    (hz : 19 ∣ a+b) (hy : 19 ∣ 3*(a-b)-c) :
    ∃ x y z : ℤ, Q x y z = N := by
  obtain ⟨z,hz⟩ := hz
  have := parity a
  have := parity b
  have := parity c
  have dy : 38 ∣ 3*(a-b)-c := by omega
  obtain ⟨y,hy⟩ := dy
  let x := a-10*z-6*y
  have h' := forward x y z
  rw [show 10*z+x+6*y=a by unfold x; omega,
    show 9*z-x-6*y=b by unfold x; omega,
    show 6*x+3*z-2*y=c by unfold x; omega,h] at h'
  exact ⟨x,y,z,by omega⟩

lemma signed {N a b c : ℤ} (h : a^2+b^2+c^2 = 38*N) (hz : 19 ∣ a+b) :
    ∃ x y z : ℤ, Q x y z = N := by
  have pd : Prime (19:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have mul : 19 ∣ (3*(a-b)-c)*(3*(a-b)+c) := by
    obtain ⟨z,hz'⟩ := hz
    refine ⟨36*N-c^2-9*19*z^2,?_⟩
    linear_combination 18*h - 9*(a+b+19*z)*hz'
  rcases pd.dvd_or_dvd mul with h'|h'
  · exact recover h hz h'
  · exact recover (c := -c) (by rw [neg_sq]; exact h) hz (by rw [sub_neg_eq_add]; exact h')

lemma pair {N a b c : ℤ} (h : a^2+b^2+c^2 = 38*N)
    (he : (a : ZMod 19)^2 = (b : ZMod 19)^2) :
    ∃ x y z : ℤ, Q x y z = N := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · apply signed (a := a) (b := -b) (c := c) (by rw [neg_sq]; exact h)
    change (↑(19:ℕ) : ℤ) ∣ _
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; rw [he,add_neg_cancel]
  · apply signed h
    change (↑(19:ℕ) : ℤ) ∣ _
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; rw [he,neg_add_cancel]

lemma any_pair {N a b c : ℤ} (h : a^2+b^2+c^2 = 38*N)
    (he : (a : ZMod 19)^2 = (b : ZMod 19)^2 ∨
      (b : ZMod 19)^2 = (c : ZMod 19)^2 ∨
      (c : ZMod 19)^2 = (a : ZMod 19)^2) :
    ∃ x y z : ℤ, Q x y z = N := by
  rcases he with he|he|he
  · exact pair h he
  · exact pair (c := a) (by linarith) he
  · exact pair (c := b) (by linarith) he

/-- Exact congruence criterion. -/
theorem sphere_iff (N : ℤ) : (∃ x y z : ℤ, Q x y z = N) ↔
    ∃ a b c : ℤ, a^2+b^2+c^2 = 38*N ∧ 19 ∣ a+b := by
  constructor
  · rintro ⟨x,y,z,rfl⟩
    exact ⟨_,_,_,forward x y z,z,by ring⟩
  · rintro ⟨a,b,c,h,hz⟩
    exact signed h hz

lemma scaled {N a b c d : ℤ} (hd : d ≠ 0) (hp : (d : ZMod 19) ≠ 0)
    (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c)
    (h : a^2+b^2+c^2 = d^2*(38*N))
    (he : (a : ZMod 19)^2 = (b : ZMod 19)^2 ∨
      (b : ZMod 19)^2 = (c : ZMod 19)^2 ∨
      (c : ZMod 19)^2 = (a : ZMod 19)^2) :
    ∃ x y z : ℤ, Q x y z = N := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  obtain ⟨z,rfl⟩ := hc
  have eq : x^2+y^2+z^2 = 38*N := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination h
  apply any_pair eq
  simp only [Int.cast_mul, mul_pow, mul_right_inj' (pow_ne_zero 2 hp)] at he
  exact he

lemma residue {N a b c : ℤ} (h : a^2+b^2+c^2 = 38*N) :
    (a : ZMod 19)^2 + (b : ZMod 19)^2 + (c : ZMod 19)^2 = 0 := by
  have h' := congrArg (fun t : ℤ => (t : ZMod 19)) h
  push_cast at h'
  rw [h',show (38 : ZMod 19) = 0 by decide,zero_mul]

set_option maxHeartbeats 2400000 in
lemma rotate_five : ∀ a b c : ZMod 19, a^2+b^2+c^2=0 →
    a^2=b^2 ∨ b^2=c^2 ∨ c^2=a^2 ∨
    let x := 3*a+4*b
    let y := 3*b-4*a
    let z := 5*c
    x^2=y^2 ∨ y^2=z^2 ∨ z^2=x^2 := by decide +kernel

lemma at_five {N a b c : ℤ} (h : a^2+b^2+c^2 = 38*N) (he : 5 ∣ 3*a+4*b) :
    ∃ x y z : ℤ, Q x y z = N := by
  rcases rotate_five _ _ _ (residue h) with h'|h'|h'|h'
  · exact pair h h'
  · exact pair (c := a) (by linarith) h'
  · exact pair (c := b) (by linarith) h'
  · apply scaled (d := 5) (a := 3*a+4*b) (b := 3*b-4*a) (c := 5*c)
      (by decide) (by decide) he (by omega) (dvd_mul_right _ _)
    · linear_combination 25*h
    · push_cast; exact h'

set_option maxHeartbeats 2400000 in
lemma reflect_three : ∀ a b c : ZMod 19, a^2+b^2+c^2=0 → a+b+c ≠ 0 →
    a^2=b^2 ∨ b^2=c^2 ∨ c^2=a^2 ∨
    let x := 3*a-2*(a+b+c)
    let y := 3*b-2*(a+b+c)
    let z := 3*c-2*(a+b+c)
    x^2=y^2 ∨ y^2=z^2 ∨ z^2=x^2 := by decide +kernel

lemma at_three {N a b c : ℤ} (h : a^2+b^2+c^2 = 38*N) (he : 3 ∣ a+b+c)
    (avoid : ¬19 ∣ a+b+c) : ∃ x y z : ℤ, Q x y z = N := by
  have ne : (a : ZMod 19)+b+c ≠ 0 := by
    intro eq
    apply avoid
    change (↑(19:ℕ) : ℤ) ∣ _
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; exact eq
  rcases reflect_three _ _ _ (residue h) ne with h'|h'|h'|h'
  · exact pair h h'
  · exact pair (c := a) (by linarith) h'
  · exact pair (c := b) (by linarith) h'
  · apply scaled (d := 3) (a := 3*a-2*(a+b+c)) (b := 3*b-2*(a+b+c)) (c := 3*c-2*(a+b+c))
      (by decide) (by decide) (by omega) (by omega) (by omega)
    · linear_combination 9*h
    · push_cast; exact h'

lemma two_signs {N a b c : ℤ} (h : a^2+b^2+c^2 = 38*N)
    (he : 3 ∣ a+b) (hc : 3 ∣ c) : ∃ x y z : ℤ, Q x y z = N := by
  by_cases e : 19 ∣ a+b+c
  · by_cases f : 19 ∣ a+b+ -c
    · exact signed h (by omega)
    · exact at_three (c := -c) (by rw [neg_sq]; exact h) (by omega) f
  · exact at_three h (by omega) e

lemma mod_three : ∀ a b c : ZMod 3, a^2+b^2+c^2=2 →
    (c=0 ∧ (a+b=0 ∨ a-b=0)) ∨ (a=0 ∧ (b+c=0 ∨ b-c=0)) ∨
    (b=0 ∧ (c+a=0 ∨ c-a=0)) := by decide +kernel

lemma mod_five : ∀ a b c : ZMod 5,
    (a^2+b^2+c^2=0 ∨ a^2+b^2+c^2=1 ∨ a^2+b^2+c^2=4) →
    (3*a+4*b=0 ∨ 3*a-4*b=0) ∨ (3*b+4*c=0 ∨ 3*b-4*c=0) ∨
    (3*c+4*a=0 ∨ 3*c-4*a=0) := by decide +kernel

lemma in_three {N a b c : ℤ} (h : a^2+b^2+c^2 = 38*N) (hn : N % 3 = 1) :
    ∃ x y z : ℤ, Q x y z = N := by
  have val : (a : ZMod 3)^2 + (b : ZMod 3)^2 + (c : ZMod 3)^2 = 2 := by
    have dv : (↑(3:ℕ) : ℤ) ∣ a^2+b^2+c^2-2 := by omega
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
    push_cast at eq
    exact sub_eq_zero.mp eq
  have aux : ∀ x y z : ℤ, x^2+y^2+z^2 = 38*N →
      (z : ZMod 3)=0 ∧ ((x : ZMod 3)+y=0 ∨ (x : ZMod 3)-y=0) →
      ∃ u v w : ℤ, Q u v w = N := by
    rintro x y z hx ⟨hz,e⟩
    have hz' : 3 ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp hz
    rcases e with e|e
    · apply two_signs hx _ hz'
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      push_cast; exact e
    · apply two_signs (a := x) (b := -y) (by rw [neg_sq]; exact hx) _ hz'
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      push_cast; exact (sub_eq_add_neg _ _).symm.trans e
  rcases mod_three _ _ _ val with e|e|e
  · exact aux a b c h e
  · exact aux b c a (by linarith) e
  · exact aux c a b (by linarith) e

lemma in_five {N a b c : ℤ} (h : a^2+b^2+c^2 = 38*N)
    (hn : N%5=0 ∨ N%5=2 ∨ N%5=3) :
    ∃ x y z : ℤ, Q x y z = N := by
  have conv : ∀ t : ℤ, 5 ∣ a^2+b^2+c^2-t →
      (a : ZMod 5)^2 + (b : ZMod 5)^2 + (c : ZMod 5)^2 = (t : ZMod 5) := by
    intro t dv
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr dv
    push_cast at eq
    exact sub_eq_zero.mp eq
  let L := (a : ZMod 5)^2 + (b : ZMod 5)^2 + (c : ZMod 5)^2
  have val : L=0 ∨ L=1 ∨ L=4 := by
    rcases hn with hn|hn|hn
    · exact Or.inl (by simpa [L] using conv 0 (by omega))
    · exact Or.inr (Or.inl (by simpa [L] using conv 1 (by omega)))
    · exact Or.inr (Or.inr (by simpa [L] using conv 4 (by omega)))
  have aux : ∀ x y z : ℤ, x^2+y^2+z^2 = 38*N →
      (3*(x : ZMod 5)+4*y=0 ∨ 3*(x : ZMod 5)-4*y=0) →
      ∃ u v w : ℤ, Q u v w = N := by
    rintro x y z hx (e|e)
    · apply at_five hx
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast; exact e
    · apply at_five (a := x) (b := -y) (c := z) (by rw [neg_sq]; exact hx)
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast; rw [mul_neg,← sub_eq_add_neg]; exact e
  rcases mod_five _ _ _ val with e|e|e
  · exact aux a b c h e
  · exact aux b c a (by linarith) e
  · exact aux c a b (by linarith) e

theorem sphere (n : ℕ) (ho : Odd n) :
    ∃ a b c : ℤ, a^2+b^2+c^2 = 38*(n:ℤ) := by
  obtain ⟨a,b,c,h⟩ := ThreeSquares.caseE (38*n) (by obtain ⟨l,hl⟩ := ho; omega)
  exact ⟨a,b,c,by push_cast at h; exact h⟩

/-- No restriction on the square factors is needed in these eleven classes. -/
theorem eleven (n : ℕ) (ho : Odd n)
    (hn : n%15 ≠ 6 ∧ n%15 ≠ 9 ∧ n%15 ≠ 11 ∧ n%15 ≠ 14) :
    ∃ x y z : ℤ, Q x y z = n := by
  obtain ⟨a,b,c,h⟩ := sphere n ho
  by_cases hx : (n:ℤ)%3 = 1
  · exact in_three h hx
  · exact in_five h (by omega)

theorem divisible19 (n : ℕ) (ho : Odd n) (hd : 19 ∣ n) :
    ∃ x y z : ℤ, Q x y z = n := by
  obtain ⟨m,rfl⟩ := hd
  obtain ⟨a,b,c,h⟩ := ThreeSquares.caseE (2*m) (by obtain ⟨l,hl⟩ := ho; omega)
  push_cast at h
  apply signed (a := 19*a) (b := 19*b) (c := 19*c)
  · push_cast; linear_combination 361*h
  · exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)

theorem divisible9 (n : ℕ) (ho : Odd n) (hd : 9 ∣ n) :
    ∃ x y z : ℤ, Q x y z = n := by
  obtain ⟨m,rfl⟩ := hd
  obtain ⟨a,b,c,h⟩ := sphere m (Nat.odd_mul.mp ho).2
  apply two_signs (a := 3*a) (b := 3*b) (c := 3*c)
  · push_cast; linear_combination 9*h
  · omega
  · omega

/-- Under nonrepresentation, the planes modulo 3 and modulo 19 have to
agree. On that plane the sphere modulo 19 is a union of two lines. -/
lemma aligned {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (hs : 3 ∣ a+b+c) :
    19 ∣ a+b+c ∧ ¬19 ∣ a ∧ (19 ∣ b-7*a ∨ 19 ∣ b-11*a) := by
  have hz : 19 ∣ a+b+c := by
    by_contra e
    exact bad (at_three h hs e)
  have ha : ¬19 ∣ a := by
    intro e
    exact bad (signed (a := b) (b := c) (c := a) (by linarith) (by omega))
  refine ⟨hz,ha,?_⟩
  have hp : Prime (19:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  apply hp.dvd_or_dvd
  obtain ⟨z,hz⟩ := hz
  have hx : 19 ∣ 2*((b-7*a)*(b-11*a)) := by
    refine ⟨2*N+8*a^2-2*a*b+z*(a+b-c),?_⟩
    linear_combination h + (a+b-c)*hz
  exact (hp.dvd_or_dvd hx).resolve_left (by decide)

lemma through {N u v w d : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (hd : d ≠ 0) (h : u^2+v^2+w^2 = d^2*(38*N))
    (hu : d ∣ u) (hv : d ∣ v) (hw : d ∣ w)
    (hs : 3*d ∣ u+v+w) : 19 ∣ u+v+w := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  obtain ⟨z,rfl⟩ := hw
  have e : x^2+y^2+z^2 = 38*N := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination h
  rw [← mul_add,← mul_add,mul_comm 3] at hs
  have q := (aligned bad e (Int.dvd_of_mul_dvd_mul_left hd hs)).1
  rw [← mul_add,← mul_add]
  exact dvd_mul_of_dvd_right q _

lemma signs : ∀ a b c : ZMod 3, a^2+b^2+c^2=0 →
    (a=b ∧ a=c) ∨ (a=b ∧ a= -c) ∨ (a= -b ∧ a=c) ∨ (a= -b ∧ a= -c) := by
  decide +kernel

lemma orient {N a b c : ℤ} (h : a^2+b^2+c^2 = 38*N) (hn : 3 ∣ N) :
    ∃ u v w : ℤ, u^2+v^2+w^2 = 38*N ∧ 3 ∣ u-v ∧ 3 ∣ u-w ∧ u^4+v^4+w^4=a^4+b^4+c^4 := by
  have hv : (a : ZMod 3)^2 + (b : ZMod 3)^2 + (c : ZMod 3)^2 = 0 := by
    have dv : (↑(3:ℕ) : ℤ) ∣ a^2+b^2+c^2 := by omega
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
    push_cast at eq
    exact eq
  have cv : ∀ x y : ℤ, (x : ZMod 3) = y → 3 ∣ x-y := by
    intro x y eq
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast; exact sub_eq_zero.mpr eq
  rcases signs _ _ _ hv with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · exact ⟨a,b,c,h,cv _ _ e,cv _ _ f,by ring⟩
  · exact ⟨a,b,-c,by rw [neg_sq]; exact h,cv _ _ e,cv _ _ (by push_cast; exact f),by ring⟩
  · exact ⟨a,-b,c,by rw [neg_sq]; exact h,cv _ _ (by push_cast; exact e),cv _ _ f,by ring⟩
  · exact ⟨a,-b,-c,by rw [neg_sq,neg_sq]; exact h,cv _ _ (by push_cast; exact e),
      cv _ _ (by push_cast; exact f),by ring⟩

/-!
For each denominator p the rows below come from matrices M with
MᵀM = p²I. Each single displayed congruence makes M(a,b,c) divisible
by p. The quotient is a new point of the same sphere. The row signs
send a triple of equal residues modulo 3 to such a triple again.
The column sums cannot annihilate either line from aligned modulo 19.
The certificates concluding each block express a as a multiple of 19.

For completeness of the list, normalize a nonzero coordinate to 1 in
the field modulo p. The finite check covers all pairs of remaining
coordinates for which the negative norm is a square, including zero.
The other row directions arise by permuting the three coordinates.
-/

set_option maxHeartbeats 1200000 in
lemma block11_0 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 11 ∣ a+b+3*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := 9*a-2*b-6*c) (v := -2*a+9*b-6*c) (w := 6*a+6*b+7*c)
    (d := 11) bad (by decide) (by linear_combination 121*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(7)*(t-(-5)*g-(18)*l)-(53)*a,?_⟩
    linear_combination (7)*(ht' - (-5)*hg - (18)*hl)
  · refine ⟨(-8)*(t-(-5)*g-(18)*l)-(-91)*a,?_⟩
    linear_combination (-8)*(ht' - (-5)*hg - (18)*hl)

set_option maxHeartbeats 1200000 in
lemma block11_1 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 11 ∣ a+b+8*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := 9*a-2*b+6*c) (v := -6*a-6*b+7*c) (w := -2*a+9*b+6*c)
    (d := 11) bad (by decide) (by linear_combination 121*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(-7)*(t-(19)*g-(-18)*l)-(53)*a,?_⟩
    linear_combination (-7)*(ht' - (19)*hg - (-18)*hl)
  · refine ⟨(8)*(t-(19)*g-(-18)*l)-(-91)*a,?_⟩
    linear_combination (8)*(ht' - (19)*hg - (-18)*hl)

set_option maxHeartbeats 1200000 in
lemma block11_2 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 11 ∣ a+3*b+10*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := -2*a-6*b-9*c) (v := -9*a+6*b-2*c) (w := 6*a+7*b-6*c)
    (d := 11) bad (by decide) (by linear_combination 121*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(-2)*(t-(-17)*g-(24)*l)-(-19)*a,?_⟩
    linear_combination (-2)*(ht' - (-17)*hg - (24)*hl)
  · refine ⟨(2)*(t-(-17)*g-(24)*l)-(29)*a,?_⟩
    linear_combination (2)*(ht' - (-17)*hg - (24)*hl)

set_option maxHeartbeats 4400000 in
lemma cover11 : ∀ x y : ZMod 11, (-(1+x^2+y^2))^5 ≠ -1 →
    1+x+3*y=0 ∨ 1+3*x+y=0 ∨ 3*1+x+y=0 ∨
      1+x+8*y=0 ∨ 1+8*x+y=0 ∨ 8*1+x+y=0 ∨
      1+3*x+10*y=0 ∨ 1+10*x+3*y=0 ∨ 3*1+x+10*y=0 ∨
      10*1+x+3*y=0 ∨ 3*1+10*x+y=0 ∨ 10*1+3*x+y=0 := by
  decide +kernel

set_option maxHeartbeats 3200000 in
lemma nonzero11 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c)
    (t : ZMod 11) (ht : t^2 = -(38*(N : ZMod 11))) :
    (a : ZMod 11) = 0 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  by_contra hn
  have hv := congrArg (fun x : ℤ => (x : ZMod 11)) h
  push_cast at hv
  have eq : (t/(a : ZMod 11))^2 = -(1+((b : ZMod 11)/a)^2+((c : ZMod 11)/a)^2) := by
    field_simp
    linear_combination ht + hv
  have hh : ∀ z : ZMod 11, (z^2)^5 ≠ -1 := by decide +kernel
  have H := cover11 ((b : ZMod 11)/a) ((c : ZMod 11)/a) (by rw [← eq]; exact hh _)
  rcases H with e|e|e|e|e|e|e|e|e|e|e|e
  · apply block11_0 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block11_0 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block11_0 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block11_1 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block11_1 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block11_1 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block11_2 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block11_2 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block11_2 (a := b) (b := a) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block11_2 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block11_2 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block11_2 (a := c) (b := b) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    field_simp at e
    linear_combination e

theorem obstruction11 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬IsSquare (-(38*(N : ZMod 11))) := by
  rintro ⟨t,et⟩
  have ht : t^2 = -(38*(N : ZMod 11)) := (sq _).trans et.symm
  have ha := nonzero11 bad h ab ac t ht
  have hb := nonzero11 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega) t ht
  have hc := nonzero11 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega) t ht
  apply block11_0 bad h ab ac
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
  push_cast
  simp [ha,hb,hc]

set_option maxHeartbeats 1200000 in
lemma block17_0 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 17 ∣ b+4*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := -17*a) (v := 15*b-8*c) (w := -8*b-15*c)
    (d := 17) bad (by decide) (by linear_combination 289*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(-8)*(t-(-23)*g-(30)*l)-(-91)*a,?_⟩
    linear_combination (-8)*(ht' - (-23)*hg - (30)*hl)
  · refine ⟨(3)*(t-(-23)*g-(30)*l)-(53)*a,?_⟩
    linear_combination (3)*(ht' - (-23)*hg - (30)*hl)

set_option maxHeartbeats 1200000 in
lemma block17_1 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 17 ∣ a+b+7*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := 9*a-8*b+12*c) (v := -12*a-12*b+c) (w := -8*a+9*b+12*c)
    (d := 17) bad (by decide) (by linear_combination 289*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(6)*(t-(25)*g-(-36)*l)-(-91)*a,?_⟩
    linear_combination (6)*(ht' - (25)*hg - (-36)*hl)
  · refine ⟨(4)*(t-(25)*g-(-36)*l)-(-91)*a,?_⟩
    linear_combination (4)*(ht' - (25)*hg - (-36)*hl)

set_option maxHeartbeats 1200000 in
lemma block17_2 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 17 ∣ a+b+10*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := 9*a-8*b-12*c) (v := -8*a+9*b-12*c) (w := 12*a+12*b+c)
    (d := 17) bad (by decide) (by linear_combination 289*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(-6)*(t-(-23)*g-(36)*l)-(-91)*a,?_⟩
    linear_combination (-6)*(ht' - (-23)*hg - (36)*hl)
  · refine ⟨(-4)*(t-(-23)*g-(36)*l)-(-91)*a,?_⟩
    linear_combination (-4)*(ht' - (-23)*hg - (36)*hl)

set_option maxHeartbeats 1200000 in
lemma block17_3 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 17 ∣ a+5*b+12*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := -12*a-9*b-8*c) (v := 12*a-8*b-9*c) (w := a-12*b+12*c)
    (d := 17) bad (by decide) (by linear_combination 289*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(-2)*(t-(-5)*g-(-24)*l)-(17)*a,?_⟩
    linear_combination (-2)*(ht' - (-5)*hg - (-24)*hl)
  · refine ⟨(-7)*(t-(-5)*g-(-24)*l)-(95)*a,?_⟩
    linear_combination (-7)*(ht' - (-5)*hg - (-24)*hl)

set_option maxHeartbeats 4400000 in
lemma cover17 : ∀ x y : ZMod 17, (-(1+x^2+y^2))^8 ≠ -1 →
    x+4*y=0 ∨ 4*x+y=0 ∨ 1+4*y=0 ∨
      4*1+y=0 ∨ 1+4*x=0 ∨ 4*1+x=0 ∨
      1+x+7*y=0 ∨ 1+7*x+y=0 ∨ 7*1+x+y=0 ∨
      1+x+10*y=0 ∨ 1+10*x+y=0 ∨ 10*1+x+y=0 ∨
      1+5*x+12*y=0 ∨ 1+12*x+5*y=0 ∨ 5*1+x+12*y=0 ∨
      12*1+x+5*y=0 ∨ 5*1+12*x+y=0 ∨ 12*1+5*x+y=0 := by
  decide +kernel

set_option maxHeartbeats 3200000 in
lemma nonzero17 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c)
    (t : ZMod 17) (ht : t^2 = -(38*(N : ZMod 17))) :
    (a : ZMod 17) = 0 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  by_contra hn
  have hv := congrArg (fun x : ℤ => (x : ZMod 17)) h
  push_cast at hv
  have eq : (t/(a : ZMod 17))^2 = -(1+((b : ZMod 17)/a)^2+((c : ZMod 17)/a)^2) := by
    field_simp
    linear_combination ht + hv
  have hh : ∀ z : ZMod 17, (z^2)^8 ≠ -1 := by decide +kernel
  have H := cover17 ((b : ZMod 17)/a) ((c : ZMod 17)/a) (by rw [← eq]; exact hh _)
  rcases H with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · apply block17_0 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_0 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_0 (a := b) (b := a) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_0 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_0 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_0 (a := c) (b := b) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_1 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_1 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_1 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_2 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_2 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_2 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_3 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_3 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_3 (a := b) (b := a) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_3 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_3 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block17_3 (a := c) (b := b) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
    push_cast
    field_simp at e
    linear_combination e

theorem obstruction17 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬IsSquare (-(38*(N : ZMod 17))) := by
  rintro ⟨t,et⟩
  have ht : t^2 = -(38*(N : ZMod 17)) := (sq _).trans et.symm
  have ha := nonzero17 bad h ab ac t ht
  have hb := nonzero17 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega) t ht
  have hc := nonzero17 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega) t ht
  apply block17_0 bad h ab ac
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp
  push_cast
  simp [hb,hc]

set_option maxHeartbeats 1200000 in
lemma block23_0 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 23 ∣ a+2*b+8*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := 18*a+13*b+6*c) (v := -14*a+18*b+3*c) (w := -3*a-6*b+22*c)
    (d := 23) bad (by decide) (by linear_combination 529*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(5)*(t-(31)*g-(-6)*l)-(-19)*a,?_⟩
    linear_combination (5)*(ht' - (31)*hg - (-6)*hl)
  · refine ⟨(-1)*(t-(31)*g-(-6)*l)-(5)*a,?_⟩
    linear_combination (-1)*(ht' - (31)*hg - (-6)*hl)

set_option maxHeartbeats 1200000 in
lemma block23_1 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 23 ∣ a+2*b+15*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := 18*a+13*b-6*c) (v := -14*a+18*b-3*c) (w := 3*a+6*b+22*c)
    (d := 23) bad (by decide) (by linear_combination 529*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(2)*(t-(13)*g-(24)*l)-(17)*a,?_⟩
    linear_combination (2)*(ht' - (13)*hg - (24)*hl)
  · refine ⟨(7)*(t-(13)*g-(24)*l)-(95)*a,?_⟩
    linear_combination (7)*(ht' - (13)*hg - (24)*hl)

set_option maxHeartbeats 1200000 in
lemma block23_2 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 23 ∣ a+3*b+17*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := -6*a-18*b+13*c) (v := 22*a-3*b+6*c) (w := 3*a-14*b-18*c)
    (d := 23) bad (by decide) (by linear_combination 529*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(3)*(t-(1)*g-(-36)*l)-(-37)*a,?_⟩
    linear_combination (3)*(ht' - (1)*hg - (-36)*hl)
  · refine ⟨(-9)*(t-(1)*g-(-36)*l)-(179)*a,?_⟩
    linear_combination (-9)*(ht' - (1)*hg - (-36)*hl)

set_option maxHeartbeats 1200000 in
lemma block23_3 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 23 ∣ a+4*b+11*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := 13*a+6*b-18*c) (v := -6*a+22*b+3*c) (w := -18*a-3*b-14*c)
    (d := 23) bad (by decide) (by linear_combination 529*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(6)*(t-(-29)*g-(54)*l)-(125)*a,?_⟩
    linear_combination (6)*(ht' - (-29)*hg - (54)*hl)
  · refine ⟨(5)*(t-(-29)*g-(54)*l)-(161)*a,?_⟩
    linear_combination (5)*(ht' - (-29)*hg - (54)*hl)

set_option maxHeartbeats 4400000 in
lemma cover23 : ∀ x y : ZMod 23, (-(1+x^2+y^2))^11 ≠ -1 →
    1+2*x+8*y=0 ∨ 1+8*x+2*y=0 ∨ 2*1+x+8*y=0 ∨
      8*1+x+2*y=0 ∨ 2*1+8*x+y=0 ∨ 8*1+2*x+y=0 ∨
      1+2*x+15*y=0 ∨ 1+15*x+2*y=0 ∨ 2*1+x+15*y=0 ∨
      15*1+x+2*y=0 ∨ 2*1+15*x+y=0 ∨ 15*1+2*x+y=0 ∨
      1+3*x+17*y=0 ∨ 1+17*x+3*y=0 ∨ 3*1+x+17*y=0 ∨
      17*1+x+3*y=0 ∨ 3*1+17*x+y=0 ∨ 17*1+3*x+y=0 ∨
      1+4*x+11*y=0 ∨ 1+11*x+4*y=0 ∨ 4*1+x+11*y=0 ∨
      11*1+x+4*y=0 ∨ 4*1+11*x+y=0 ∨ 11*1+4*x+y=0 := by
  decide +kernel

set_option maxHeartbeats 3200000 in
lemma nonzero23 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c)
    (t : ZMod 23) (ht : t^2 = -(38*(N : ZMod 23))) :
    (a : ZMod 23) = 0 := by
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  by_contra hn
  have hv := congrArg (fun x : ℤ => (x : ZMod 23)) h
  push_cast at hv
  have eq : (t/(a : ZMod 23))^2 = -(1+((b : ZMod 23)/a)^2+((c : ZMod 23)/a)^2) := by
    field_simp
    linear_combination ht + hv
  have hh : ∀ z : ZMod 23, (z^2)^11 ≠ -1 := by decide +kernel
  have H := cover23 ((b : ZMod 23)/a) ((c : ZMod 23)/a) (by rw [← eq]; exact hh _)
  rcases H with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · apply block23_0 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_0 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_0 (a := b) (b := a) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_0 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_0 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_0 (a := c) (b := b) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_1 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_1 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_1 (a := b) (b := a) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_1 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_1 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_1 (a := c) (b := b) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_2 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_2 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_2 (a := b) (b := a) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_2 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_2 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_2 (a := c) (b := b) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_3 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_3 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_3 (a := b) (b := a) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_3 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_3 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block23_3 (a := c) (b := b) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
    push_cast
    field_simp at e
    linear_combination e

theorem obstruction23 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬IsSquare (-(38*(N : ZMod 23))) := by
  rintro ⟨t,et⟩
  have ht : t^2 = -(38*(N : ZMod 23)) := (sq _).trans et.symm
  have ha := nonzero23 bad h ab ac t ht
  have hb := nonzero23 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega) t ht
  have hc := nonzero23 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega) t ht
  apply block23_0 bad h ab ac
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mp
  push_cast
  simp [ha,hb,hc]

set_option maxHeartbeats 1200000 in
lemma block29_0 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 29 ∣ b+12*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := -29*a) (v := -20*b+21*c) (w := -21*b-20*c)
    (d := 29) bad (by decide) (by linear_combination 841*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(-1)*(t-(1)*g-(-42)*l)-(17)*a,?_⟩
    linear_combination (-1)*(ht' - (1)*hg - (-42)*hl)
  · refine ⟨(-9)*(t-(1)*g-(-42)*l)-(233)*a,?_⟩
    linear_combination (-9)*(ht' - (1)*hg - (-42)*hl)

set_option maxHeartbeats 1200000 in
lemma block29_1 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 29 ∣ a+2*b+13*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := -21*a+16*b-12*c) (v := 16*a+3*b-24*c) (w := -12*a-24*b-11*c)
    (d := 29) bad (by decide) (by linear_combination 841*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(1)*(t-(-47)*g-(42)*l)-(17)*a,?_⟩
    linear_combination (1)*(ht' - (-47)*hg - (42)*hl)
  · refine ⟨(9)*(t-(-47)*g-(42)*l)-(233)*a,?_⟩
    linear_combination (9)*(ht' - (-47)*hg - (42)*hl)

set_option maxHeartbeats 1200000 in
lemma block29_2 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 29 ∣ a+2*b+16*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := -21*a+16*b+12*c) (v := 12*a+24*b-11*c) (w := 16*a+3*b+24*c)
    (d := 29) bad (by decide) (by linear_combination 841*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(3)*(t-(25)*g-(18)*l)-(17)*a,?_⟩
    linear_combination (3)*(ht' - (25)*hg - (18)*hl)
  · refine ⟨(-2)*(t-(25)*g-(18)*l)-(-19)*a,?_⟩
    linear_combination (-2)*(ht' - (25)*hg - (18)*hl)

set_option maxHeartbeats 1200000 in
lemma block29_3 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 29 ∣ a+8*b+14*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := 16*a+12*b+21*c) (v := 24*a-11*b-12*c) (w := -3*a-24*b+16*c)
    (d := 29) bad (by decide) (by linear_combination 841*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(-1)*(t-(25)*g-(-48)*l)-(17)*a,?_⟩
    linear_combination (-1)*(ht' - (25)*hg - (-48)*hl)
  · refine ⟨(6)*(t-(25)*g-(-48)*l)-(-163)*a,?_⟩
    linear_combination (6)*(ht' - (25)*hg - (-48)*hl)

set_option maxHeartbeats 1200000 in
lemma block29_4 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬ 29 ∣ a+14*b+21*c := by
  intro ht
  obtain ⟨hs,ha,ord⟩ := aligned bad h (by omega)
  have hv := through (u := 16*a+21*b-12*c) (v := -3*a+16*b+24*c) (w := -24*a+12*b-11*c)
    (d := 29) bad (by decide) (by linear_combination 841*h)
    (by omega) (by omega) (by omega) (by omega)
  apply ha
  obtain ⟨g,hg⟩ := hs
  obtain ⟨t,ht'⟩ := hv
  rcases ord with ⟨l,hl⟩|⟨l,hl⟩
  · refine ⟨(1)*(t-(1)*g-(48)*l)-(17)*a,?_⟩
    linear_combination (1)*(ht' - (1)*hg - (48)*hl)
  · refine ⟨(-6)*(t-(1)*g-(48)*l)-(-163)*a,?_⟩
    linear_combination (-6)*(ht' - (1)*hg - (48)*hl)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4400000 in
lemma cover29 : ∀ x y : ZMod 29, (-(1+x^2+y^2))^14 ≠ -1 →
    x+12*y=0 ∨ 12*x+y=0 ∨ 1+12*y=0 ∨
      12*1+y=0 ∨ 1+12*x=0 ∨ 12*1+x=0 ∨
      1+2*x+13*y=0 ∨ 1+13*x+2*y=0 ∨ 2*1+x+13*y=0 ∨
      13*1+x+2*y=0 ∨ 2*1+13*x+y=0 ∨ 13*1+2*x+y=0 ∨
      1+2*x+16*y=0 ∨ 1+16*x+2*y=0 ∨ 2*1+x+16*y=0 ∨
      16*1+x+2*y=0 ∨ 2*1+16*x+y=0 ∨ 16*1+2*x+y=0 ∨
      1+8*x+14*y=0 ∨ 1+14*x+8*y=0 ∨ 8*1+x+14*y=0 ∨
      14*1+x+8*y=0 ∨ 8*1+14*x+y=0 ∨ 14*1+8*x+y=0 ∨
      1+14*x+21*y=0 ∨ 1+21*x+14*y=0 ∨ 14*1+x+21*y=0 ∨
      21*1+x+14*y=0 ∨ 14*1+21*x+y=0 ∨ 21*1+14*x+y=0 := by
  decide +kernel

set_option maxHeartbeats 3200000 in
lemma nonzero29 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c)
    (t : ZMod 29) (ht : t^2 = -(38*(N : ZMod 29))) :
    (a : ZMod 29) = 0 := by
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  by_contra hn
  have hv := congrArg (fun x : ℤ => (x : ZMod 29)) h
  push_cast at hv
  have eq : (t/(a : ZMod 29))^2 = -(1+((b : ZMod 29)/a)^2+((c : ZMod 29)/a)^2) := by
    field_simp
    linear_combination ht + hv
  have hh : ∀ z : ZMod 29, (z^2)^14 ≠ -1 := by decide +kernel
  have H := cover29 ((b : ZMod 29)/a) ((c : ZMod 29)/a) (by rw [← eq]; exact hh _)
  rcases H with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · apply block29_0 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_0 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_0 (a := b) (b := a) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_0 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_0 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_0 (a := c) (b := b) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_1 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_1 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_1 (a := b) (b := a) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_1 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_1 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_1 (a := c) (b := b) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_2 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_2 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_2 (a := b) (b := a) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_2 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_2 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_2 (a := c) (b := b) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_3 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_3 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_3 (a := b) (b := a) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_3 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_3 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_3 (a := c) (b := b) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_4 (a := a) (b := b) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_4 (a := a) (b := c) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_4 (a := b) (b := a) (c := c) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_4 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_4 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e
  · apply block29_4 (a := c) (b := b) (c := a) bad (by linarith) (by omega) (by omega)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
    push_cast
    field_simp at e
    linear_combination e

theorem obstruction29 {N a b c : ℤ} (bad : ¬∃ x y z : ℤ, Q x y z = N)
    (h : a^2+b^2+c^2 = 38*N) (ab : 3 ∣ a-b) (ac : 3 ∣ a-c) :
    ¬IsSquare (-(38*(N : ZMod 29))) := by
  rintro ⟨t,et⟩
  have ht : t^2 = -(38*(N : ZMod 29)) := (sq _).trans et.symm
  have ha := nonzero29 bad h ab ac t ht
  have hb := nonzero29 (a := b) (b := c) (c := a) bad (by linarith) (by omega) (by omega) t ht
  have hc := nonzero29 (a := c) (b := a) (c := b) bad (by linarith) (by omega) (by omega) t ht
  apply block29_0 bad h ab ac
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mp
  push_cast
  simp [hb,hc]

set_option maxHeartbeats 2400000 in
lemma fourth : ∀ a b c : ZMod 19, a^2+b^2+c^2=0 → a^4+b^4+c^4 ≠ 0 →
    a^2=b^2 ∨ b^2=c^2 ∨ c^2=a^2 := by decide +kernel

theorem fourth_test {N a b c : ℤ} (h : a^2+b^2+c^2 = 38*N)
    (ht : ¬19 ∣ a^4+b^4+c^4) : ∃ x y z : ℤ, Q x y z = N := by
  apply any_pair h
  apply fourth _ _ _ (residue h)
  intro he
  apply ht
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mp
  push_cast; exact he

theorem fourth_converse {n : ℕ} (hn : ¬19 ∣ n) {x y z : ℤ}
    (h : Q x y z = n) : ∃ a b c : ℤ, a^2+b^2+c^2=38*(n:ℤ) ∧ ¬19 ∣ a^4+b^4+c^4 := by
  let a := 10*z+x+6*y
  let b := 9*z-x-6*y
  let c := 6*x+3*z-2*y
  have e : a^2+b^2+c^2=38*(n:ℤ) := by rw [← h]; exact forward x y z
  refine ⟨a,b,c,e,?_⟩
  intro hb
  have rel : (a : ZMod 19)+(b : ZMod 19) = 0 := by
    have dv : (↑(19:ℕ) : ℤ) ∣ a+b := ⟨z,by unfold a b; ring⟩
    have t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
    push_cast at t; exact t
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mpr hb
  push_cast at hv
  have check : ∀ u v w : ZMod 19, u^2+v^2+w^2=0 → u+v=0 → u^4+v^4+w^4=0 →
      u=0 ∧ v=0 ∧ w=0 := by decide +kernel
  obtain ⟨ha',hb',hc'⟩ := check _ _ _ (residue e) rel hv
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 19).mp ha'
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 19).mp hb'
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c 19).mp hc'
  rw [hu,hv,hw] at e
  push_cast at e
  have he : (19:ℤ)*(u^2+v^2+w^2)=2*(n:ℤ) := by linarith
  omega

/-- Further restrictions in the two classes divisible by 3. -/
theorem four_tests {n : ℕ} (ho : Odd n) (hd : 3 ∣ n)
    (bad : ¬∃ x y z : ℤ, Q x y z = n) :
    ¬IsSquare (-(38*(n : ZMod 11))) ∧ ¬IsSquare (-(38*(n : ZMod 17))) ∧
    ¬IsSquare (-(38*(n : ZMod 23))) ∧ ¬IsSquare (-(38*(n : ZMod 29))) := by
  obtain ⟨a,b,c,h⟩ := sphere n ho
  obtain ⟨u,v,w,he,h₁,h₂,_⟩ := orient h (by omega)
  exact ⟨by simpa using obstruction11 bad he h₁ h₂,
    by simpa using obstruction17 bad he h₁ h₂,
    by simpa using obstruction23 bad he h₁ h₂,
    by simpa using obstruction29 bad he h₁ h₂⟩

/-- Look for a signed sum on the plane modulo 3 and off the plane modulo 19. -/
def H1 : Prop := ∀ n : ℕ, 100 < n → Odd n → Squarefree n → ¬19 ∣ n →
    (n%15 = 6 ∨ n%15 = 9) →
    ¬IsSquare (-(38*(n : ZMod 11))) → ¬IsSquare (-(38*(n : ZMod 17))) →
    ¬IsSquare (-(38*(n : ZMod 23))) → ¬IsSquare (-(38*(n : ZMod 29))) →
    ∃ a b c : ℤ, a^2+b^2+c^2 = 38*(n:ℤ) ∧ 3 ∣ a+b+c ∧ ¬19 ∣ a+b+c

/-- In the two classes not divisible by 3, only a fourth power sum is tested. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → Odd n → Squarefree n → ¬19 ∣ n →
    (n%15 = 11 ∨ n%15 = 14) →
    ∃ a b c : ℤ, a^2+b^2+c^2 = 38*(n:ℤ) ∧ ¬19 ∣ a^4+b^4+c^4


/-- Both proposed tests are necessary as well as sufficient. -/
theorem necessary (ok : OMA.R_oeis_a323381_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn ho _ hd hr _ _ _ _
    obtain ⟨x,y,z,h⟩ := ok n hn ho
    obtain ⟨a,b,c,e,f⟩ := fourth_converse hd h
    obtain ⟨u,v,w,h',hu,hv,eq⟩ := orient e (by omega)
    refine ⟨u,v,w,h',by omega,?_⟩
    intro hg
    have check : ∀ A B C : ZMod 19, A^2+B^2+C^2=0 → A+B+C=0 → A^4+B^4+C^4=0 := by
      decide +kernel
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mpr hg
    push_cast at he
    apply f
    rw [← eq]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mp
    push_cast; exact check _ _ _ (residue h') he
  · intro n hn ho _ hd _
    obtain ⟨x,y,z,h⟩ := ok n hn ho
    exact fourth_converse hd h

lemma small (n : ℕ) (ho : Odd n) (hn : n ≤ 100)
    (hr : n%15=6 ∨ n%15=9 ∨ n%15=11 ∨ n%15=14) : ∃ x y z : ℤ, Q x y z = n := by
  obtain ⟨u,hu⟩ := ho
  have : n=9 ∨ n=11 ∨ n=21 ∨ n=29 ∨ n=39 ∨ n=41 ∨ n=51 ∨
      n=59 ∨ n=69 ∨ n=71 ∨ n=81 ∨ n=89 ∨ n=99 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,0,0,by decide⟩
  · exact ⟨3,1,0,by decide⟩
  · exact ⟨-1,1,2,by decide⟩
  · exact ⟨-3,3,1,by decide⟩
  · exact ⟨-2,4,1,by decide⟩
  · exact ⟨3,4,0,by decide⟩
  · exact ⟨7,1,0,by decide⟩
  · exact ⟨3,5,0,by decide⟩
  · exact ⟨-8,2,1,by decide⟩
  · exact ⟨-6,2,3,by decide⟩
  · exact ⟨9,0,0,by decide⟩
  · exact ⟨9,2,0,by decide⟩
  · exact ⟨9,3,0,by decide⟩

lemma primitive_case (h₁ : H1) (h₂ : H2) (n : ℕ) (ho : Odd n) (sf : Squarefree n) :
    ∃ x y z : ℤ, Q x y z = n := by
  by_cases hd : 19 ∣ n
  · exact divisible19 n ho hd
  by_cases hr : n%15=6 ∨ n%15=9 ∨ n%15=11 ∨ n%15=14
  · by_cases hn : 100 < n
    · by_cases h : 3 ∣ n
      · by_contra bad
        obtain ⟨h11,h17,h23,h29⟩ := four_tests ho h bad
        obtain ⟨a,b,c,e,t,f⟩ := h₁ n hn ho sf hd (by omega) h11 h17 h23 h29
        exact bad (at_three e t f)
      · obtain ⟨a,b,c,e,t⟩ := h₂ n hn ho sf hd (by omega)
        exact fourth_test e t
    · exact small n ho (by omega) hr
  · exact eleven n ho (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a323381_R1.H2 := by
  intro h₁ h₂ n hn ho
  obtain ⟨m,b,_,_,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < n by omega)
  rw [← eq] at ho ⊢
  obtain ⟨x,y,z,h⟩ := primitive_case h₁ h₂ m (Nat.odd_mul.mp ho).2 sf
  refine ⟨b*x,b*y,b*z,?_⟩
  unfold Q at *
  push_cast
  linear_combination (b:ℤ)^2*h

end OMA.R_oeis_a323381_R1_H2_R2
