import OMAReductions.R_oeis_a233307_R1

-- Credit: @kumagi
-- Source: Zhi-Wei Sun, https://oeis.org/A233307
/-!
Primitive lattice points and representations of a radius. The proof uses
both ways of multiplying sums of two squares. Coordinates on the axes
and representations with a common factor are allowed among competitors.
-/
namespace OMA.R_oeis_a233307_R1_H2_R1

open Finset

/-- The geometric criterion, proved below. -/
def H1 : Prop := ∀ x y : ℕ, 0 < x → 0 < y → 2 < x^2+y^2 →
    ((x^2+y^2).Prime ↔ x.Coprime y ∧ ¬ 2 ∣ x^2+y^2 ∧
      ∀ u v : ℕ, u^2+v^2 = x^2+y^2 → u = x ∨ u = y)

/-- Avoid equal products in two finite lists, apart from the diagonal.
The first list uses distances below the larger coordinate, the second
uses distances above the smaller one. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧
    let a := Fintype.card (Nat.Partition k)
    let b := (Nat.Partition.distincts (n-k)).card
    let x := max a b
    let y := min a b
    x.Coprime y ∧ x % 2 ≠ y % 2 ∧
      ∀ i j : ℕ, 0 < i → i ≤ x → 0 < j → j ≤ x → i ≠ j →
        i * (2*x-i) ≠ j * (2*y+j)

lemma dot_eq {x y u v : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : u^2+v^2 = x^2+y^2) (hd : x^2+y^2 ∣ x*u+y*v) :
    u = x ∧ v = y := by
  have hp : 0 < x*u+y*v := by
    by_cases hu : u = 0
    · have hv : 0 < v := by
        by_contra! h
        have : v = 0 := by omega
        subst u v
        nlinarith
      positivity
    · have : 0 < u := Nat.pos_of_ne_zero hu
      positivity
  have hl := Nat.le_of_dvd hp hd
  have h₁ : (u : ℤ) = x := by
    zify at he hl
    nlinarith [sq_nonneg ((v : ℤ)-y)]
  have h₂ : (v : ℤ) = y := by
    zify at he hl
    nlinarith [sq_nonneg ((u : ℤ)-x)]
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

lemma rigid {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hp : (x^2+y^2).Prime)
    (u v : ℕ) (he : u^2+v^2 = x^2+y^2) : u = x ∨ u = y := by
  have hd : x^2+y^2 ∣ (x*u+y*v)*(x*v+y*u) := by
    refine ⟨u*v+x*y, ?_⟩
    calc
      _ = (x^2+y^2)*(u*v) + (u^2+v^2)*(x*y) := by ring
      _ = _ := by rw [he]; ring
  rcases hp.dvd_mul.mp hd with h|h
  · exact Or.inl (dot_eq hx hy he h).1
  · rw [add_comm] at he
    exact Or.inr (dot_eq hx hy he h).2

lemma imprimitive {x y : ℕ} (hc : x.Coprime y)
    (hi : ∀ u v : ℕ, u^2+v^2 = x^2+y^2 → u = x ∨ u = y)
    {t : ℕ} (ht : 1 < t^2) (a b : ℕ)
    (e : t^2*(a^2+b^2) = x^2+y^2) : False := by
  have ee : (t*a)^2+(t*b)^2 = x^2+y^2 := by
    rw [mul_pow, mul_pow, ← mul_add, e]
  have hh : t ∣ x ∧ t ∣ y := by
    rcases hi _ _ ee with h|h
    · rw [h] at ee
      have h' : t*b = y := (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by omega)
      exact ⟨⟨a, h.symm⟩, ⟨b, h'.symm⟩⟩
    · rw [h] at ee
      have h' : t*b = x := (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by omega)
      exact ⟨⟨b, h'.symm⟩, ⟨a, h.symm⟩⟩
  have ht1 := Nat.dvd_one.mp (show t ∣ 1 from hc.gcd_eq_one ▸ Nat.dvd_gcd hh.1 hh.2)
  simp [ht1] at ht

lemma compose (a b c d : ℕ) :
    (a*c+b*d)^2 + ((a:ℤ)*d-b*c).natAbs^2 = (a^2+b^2)*(c^2+d^2) := by
  zify
  rw [sq_abs]
  ring

lemma two_orbits {x y a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hab : a ≠ b) (hcd : c ≠ d)
    (e : (a^2+b^2)*(c^2+d^2) = x^2+y^2)
    (hi : ∀ u v : ℕ, u^2+v^2 = x^2+y^2 → u = x ∨ u = y) : False := by
  have e₁ := (compose a b c d).trans e
  have e₂ := (compose a b d c).trans (by rw [add_comm (d^2), e])
  have ne : a*c+b*d ≠ a*d+b*c := by
    intro h
    zify at h hab hcd
    have hz : ((a:ℤ)-b)*((c:ℤ)-d) = 0 := by linarith
    exact (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd)) hz
  have heq : ((a:ℤ)*c-b*d).natAbs = a*c+b*d := by
    apply (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
    rcases hi _ _ e₁ with h|h <;> rcases hi _ _ e₂ with g|g <;>
      rw [g] at e₂ <;> rw [h] <;> omega
  have hs := congrArg (fun z : ℕ => (z:ℤ)^2) heq
  rw [Int.natAbs_sq] at hs
  push_cast at hs
  have hp : (0:ℤ) < (a:ℤ)*b*c*d := by positivity
  linarith only [hp, hs]

lemma factor_collision {x y a b c d : ℕ} (hc : x.Coprime y)
    (ho : ¬ 2 ∣ x^2+y^2)
    (hi : ∀ u v : ℕ, u^2+v^2 = x^2+y^2 → u = x ∨ u = y)
    (hp : 1 < a^2+b^2) (hq : 1 < c^2+d^2)
    (e : (a^2+b^2)*(c^2+d^2) = x^2+y^2) : False := by
  by_cases ha : a = 0
  · simp only [ha, zero_pow (by decide : 2 ≠ 0), zero_add] at hp e
    exact imprimitive hc hi hp c d e
  by_cases hb : b = 0
  · simp only [hb, zero_pow (by decide : 2 ≠ 0), add_zero] at hp e
    exact imprimitive hc hi hp c d e
  rw [mul_comm] at e
  by_cases h₁ : c = 0
  · simp only [h₁, zero_pow (by decide : 2 ≠ 0), zero_add] at hq e
    exact imprimitive hc hi hq a b e
  by_cases h₂ : d = 0
  · simp only [h₂, zero_pow (by decide : 2 ≠ 0), add_zero] at hq e
    exact imprimitive hc hi hq a b e
  rw [mul_comm] at e
  refine two_orbits (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
    (Nat.pos_of_ne_zero h₁) (Nat.pos_of_ne_zero h₂) ?_ ?_ e hi
  · intro h
    apply ho
    rw [← e, h, ← two_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · intro h
    apply ho
    rw [← e, h, ← two_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem circle : H1 := by
  intro x y hx hy h
  constructor
  · intro hp
    refine ⟨?_, ?_, rigid hx hy hp⟩
    · have hd : x.gcd y ∣ x^2+y^2 :=
        dvd_add (dvd_pow (Nat.gcd_dvd_left _ _) (by decide))
          (dvd_pow (Nat.gcd_dvd_right _ _) (by decide))
      apply (Nat.prime_def_lt.mp hp).2 _ _ hd
      exact lt_of_le_of_lt (Nat.le_of_dvd hx (Nat.gcd_dvd_left _ _)) (by nlinarith)
    · intro hd
      exact (by decide : 2 ≠ 1) ((Nat.prime_def_lt.mp hp).2 2 h hd)
  · rintro ⟨hc, ho, hi⟩
    have hs := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl hc
    refine Nat.prime_def_lt.mpr ⟨by omega, ?_⟩
    intro p hlt hp
    by_contra hne
    obtain ⟨q, he⟩ := hp
    have hp' : 1 < p := by
      have := Nat.pos_of_dvd_of_pos (show p ∣ x^2+y^2 from ⟨q, he⟩) (by omega)
      omega
    have hq' : 1 < q := by
      by_contra! hq
      have := Nat.mul_le_mul_left p hq
      omega
    obtain ⟨a, b, e₁⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
      (ZMod.isSquare_neg_one_of_dvd (show p ∣ x^2+y^2 from ⟨q, he⟩) hs)
    obtain ⟨c, d, e₂⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
      (ZMod.isSquare_neg_one_of_dvd (show q ∣ x^2+y^2 from ⟨p, he.trans (mul_comm _ _)⟩) hs)
    subst p q
    exact factor_collision hc ho hi hp' hq' he.symm

lemma strict_pos {m : ℕ} (hm : 0 < m) : 0 < (Nat.Partition.distincts m).card := by
  refine card_pos.mpr ⟨Nat.Partition.indiscrete m, ?_⟩
  simp [Nat.Partition.distincts, Nat.Partition.indiscrete_parts hm.ne']

lemma strict_two {m : ℕ} (hm : 3 ≤ m) : 1 < (Nat.Partition.distincts m).card := by
  let z : Nat.Partition m :=
    ⟨{1, m-1}, by intro i hi; simp at hi; omega, by simp; omega⟩
  have h : m ≠ 0 := by omega
  have h₁ : 1 ≠ m-1 := by omega
  refine one_lt_card.mpr ⟨Nat.Partition.indiscrete m, ?_, z, ?_, ?_⟩
  · simp [Nat.Partition.distincts, Nat.Partition.indiscrete_parts h]
  · simp [Nat.Partition.distincts, z, h₁]
  · intro e
    have t := congrArg (fun p : Nat.Partition m => p.parts.card) e
    simp [Nat.Partition.indiscrete_parts h, z] at t

lemma point {n k : ℕ} (hn : 1000 < n) (hk : 0 < k) (hlt : k < n) :
    let x := Fintype.card (Nat.Partition k)
    let y := (Nat.Partition.distincts (n-k)).card
    0 < x ∧ 0 < y ∧ 2 < x^2+y^2 := by
  intro x y
  have hx : 0 < x := Fintype.card_pos
  have hy : 0 < y := strict_pos (by omega)
  refine ⟨hx, hy, ?_⟩
  by_cases h : 3 ≤ n-k
  · have : 1 < y := strict_two h
    nlinarith
  · have : 1 < x := (strict_two (show 3 ≤ k by omega)).trans_le
      (card_le_univ (Nat.Partition.distincts k))
    nlinarith

lemma gap_identity {x y i j : ℕ} (hi : i ≤ x) :
    (x-i)^2 + (y+j)^2 = x^2+y^2 ↔ i * (2*x-i) = j * (2*y+j) := by
  zify [hi, show i ≤ 2*x by omega]
  constructor <;> intro h <;> linarith

lemma gaps {x y : ℕ} (hxy : y ≤ x) :
    (∀ u v : ℕ, u^2+v^2 = x^2+y^2 → u = x ∨ u = y) ↔
    (∀ i j : ℕ, 0 < i → i ≤ x → 0 < j → j ≤ x → i ≠ j →
      i * (2*x-i) ≠ j * (2*y+j)) := by
  constructor
  · intro iso i j hi hx hj _ ne eq
    have h := (gap_identity hx).mpr eq
    have hu : x-i = y := (iso _ _ h).resolve_left (by omega)
    rw [hu] at h
    have hv : y+j = x := (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by omega)
    omega
  · intro avoid
    have sorted (u v : ℕ) (huv : u ≤ v) (he : u^2+v^2 = x^2+y^2) :
        u = y ∧ v = x := by
      by_cases hb : u = x
      · rw [hb] at he
        have : v = y := (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by omega)
        omega
      have hl : u < x := by
        by_contra! h
        have : x < u := by omega
        nlinarith
      have ht : y < v := by nlinarith
      have hj : v-y ≤ x := by
        by_contra! h
        have : x+y < v := by omega
        nlinarith
      have hx : x-u ≤ x := Nat.sub_le _ _
      have e : (x-u)*(2*x-(x-u)) = (v-y)*(2*y+(v-y)) := by
        apply (gap_identity hx).mp
        rwa [show x-(x-u) = u by omega, show y+(v-y) = v by omega]
      have hh : x-u = v-y := by
        by_contra h
        exact avoid _ _ (by omega) hx (by omega) hj h e
      rw [← hh] at e
      have h' := Nat.eq_of_mul_eq_mul_left (show 0 < x-u by omega) e
      omega
    intro u v he
    rcases le_total u v with h|h
    · exact Or.inr (sorted u v h he).1
    · exact Or.inl (sorted v u h ((add_comm _ _).trans he)).2

lemma different (x y : ℕ) : (¬ 2 ∣ x^2+y^2) ↔ x % 2 ≠ y % 2 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, Nat.pow_mod y]
  have hx : x%2 < 2 := Nat.mod_lt _ (by decide)
  have hy : y%2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases x%2 <;> interval_cases y%2 <;> decide

lemma product_test (h : H1) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hs : 2 < a^2+b^2) :
    let x := max a b
    let y := min a b
    ((a^2+b^2).Prime ↔ x.Coprime y ∧ x % 2 ≠ y % 2 ∧
      ∀ i j : ℕ, 0 < i → i ≤ x → 0 < j → j ≤ x → i ≠ j →
        i * (2*x-i) ≠ j * (2*y+j)) := by
  intro x y
  have e : a^2+b^2 = x^2+y^2 := by
    unfold x y
    rcases le_total a b with hl|hl
    · rw [max_eq_right hl, min_eq_left hl, add_comm]
    · rw [max_eq_left hl, min_eq_right hl]
  have hx : 0 < x := ha.trans_le (le_max_left _ _)
  have hy : 0 < y := lt_min ha hb
  have hl : y ≤ x := (min_le_left a b).trans (le_max_left _ _)
  rw [e, h x y hx hy (e ▸ hs), different, gaps hl]

theorem exact_iff (h : H1) : H2 ↔ OMA.R_oeis_a233307_R1.H2 := by
  constructor
  · intro hg n hn
    obtain ⟨k, hk, hkn, ht⟩ := hg n hn
    obtain ⟨ha,hb,hs⟩ := point hn hk hkn
    exact ⟨k, hk, hkn, (product_test h _ _ ha hb hs).mpr ht⟩
  · intro hp n hn
    obtain ⟨k, hk, hkn, ht⟩ := hp n hn
    obtain ⟨ha,hb,hs⟩ := point hn hk hkn
    exact ⟨k, hk, hkn, (product_test h _ _ ha hb hs).mp ht⟩

theorem main : H1 → H2 → OMA.R_oeis_a233307_R1.H2 := by
  intro h
  exact (exact_iff h).mp

end OMA.R_oeis_a233307_R1_H2_R1
