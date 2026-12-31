import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

-- Credit: @ywy0728qq-eng
/-
For x = q^d the new part (1+x^p)/(p*(1+x)) is not 1 modulo p^2.
Some prime s in this part has p dividing s-1 exactly once and p not
dividing its multiplicity. Thus a common terminal r either has this
property or occurs alongside a different terminal s that does.
Also the distinct labels at r have distinct sources q, so their number
is at most the exponent of r in n.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R2

open scoped Classical in
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    let W := fun p r q d m : ℕ =>
      0 < d ∧ Even d ∧ Odd m ∧
        n.factorization q = d*m ∧ p ∣ m ∧ 2*d ∣ p-1 ∧
        orderOf (q : ZMod p) = 2*d ∧ p ∣ q^d+1 ∧ ¬ p^2 ∣ q^d+1 ∧
        r ∣ 1+q^(d*p) ∧ ¬ r ∣ q^d+1 ∧ orderOf (-((q^d : ℕ) : ZMod r)) = p
    let E := fun p r : ℕ =>
      p ∈ P ∧ p % 4 = 1 ∧ r ∈ P ∧ r % 4 = 1 ∧ p < r ∧ p ∣ r-1 ∧
      ∃ q ∈ P, q ≠ 2 ∧ ∃ d m : ℕ, W p r q d m
    let G := fun p r : ℕ =>
      E p r ∧ ¬ p^2 ∣ r-1 ∧
      ∃ q ∈ P, q ≠ 2 ∧ ∃ d m : ℕ, W p r q d m ∧ ¬ p ∣ (1+q^(d*p)).factorization r
    ∀ r ∈ P, ∀ S : Finset ℕ, (∀ p ∈ S, G p r) →
      S.card ≤ n.factorization r → 5^(S.card*S.card) ≤ n → S.card ≤ A

open scoped Classical in
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let P := n.primeFactors
    let W := fun p r q d m : ℕ =>
      0 < d ∧ Even d ∧ Odd m ∧
        n.factorization q = d*m ∧ p ∣ m ∧ 2*d ∣ p-1 ∧
        orderOf (q : ZMod p) = 2*d ∧ p ∣ q^d+1 ∧ ¬ p^2 ∣ q^d+1 ∧
        r ∣ 1+q^(d*p) ∧ ¬ r ∣ q^d+1 ∧ orderOf (-((q^d : ℕ) : ZMod r)) = p
    let E := fun p r : ℕ =>
      p ∈ P ∧ p % 4 = 1 ∧ r ∈ P ∧ r % 4 = 1 ∧ p < r ∧ p ∣ r-1 ∧
      ∃ q ∈ P, q ≠ 2 ∧ ∃ d m : ℕ, W p r q d m
    let G := fun p r : ℕ =>
      E p r ∧ ¬ p^2 ∣ r-1 ∧
      ∃ q ∈ P, q ≠ 2 ∧ ∃ d m : ℕ, W p r q d m ∧ ¬ p ∣ (1+q^(d*p)).factorization r
    ∀ r ∈ P, ∀ S : Finset ℕ, ∀ f : ℕ → ℕ,
      (∀ p ∈ S, E p r ∧ ¬ G p r ∧ G p (f p) ∧ f p ≠ r) →
      Set.InjOn f ↑S → (∀ p ∈ S, f p ∉ S) →
      S.card ≤ n.factorization r → 5^(S.card*S.card) ≤ n → S.card ≤ B

theorem gap {p x : ℕ} (pp : p.Prime) (hp : 5 ≤ p) (div : p ∣ x+1) (simple : ¬ p^2 ∣ x+1) :
    ¬ (p : ℤ)^4 ∣ ((x:ℤ)^p + 1 - (p:ℤ)*(x+1)) := by
  intro h
  let f := fun i : ℕ => ((x:ℤ)+1)^i * (-1 : ℤ)^(p-i) * (p.choose i : ℤ)
  have high : (p : ℤ)^4 ∣ ∑ i ∈ Ico 3 (p+1), f i := by
    apply Finset.dvd_sum
    intro i hi
    have lo := (mem_Ico.mp hi).1
    have d : (p : ℤ) ∣ (x:ℤ)+1 := by exact_mod_cast div
    unfold f
    by_cases e : i = 3
    · subst i
      rw [pow_succ (p : ℤ) 3]
      exact mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d 3) _)
        (by exact_mod_cast pp.dvd_choose_self (by decide : 3 ≠ 0) (by omega : 3 < p))
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ((pow_dvd_pow_of_dvd d 4).trans (pow_dvd_pow _ (by omega : 4 ≤ i))) _) _
  obtain ⟨k, hk⟩ := pp.odd_of_ne_two (by omega)
  have even : (-1 : ℤ)^(p-1) = 1 := by
    rw [show p-1 = 2*k by omega, pow_mul]
    simp
  have odd : (-1 : ℤ)^p = -1 := by
    rw [hk, pow_succ, pow_mul]
    simp
  have odd' : (-1 : ℤ)^(p-2) = -1 := by
    rw [show p-2 = 2*(k-1)+1 by omega, pow_succ, pow_mul]
    simp
  have choose : p.choose 2 = p*k := by
    rw [Nat.choose_two_right, show p-1 = 2*k by omega, ← mul_assoc, mul_comm p 2, mul_assoc]
    omega
  have total : (x:ℤ)^p = ∑ i ∈ range (p+1), f i := by
    simpa [f] using add_pow ((x:ℤ)+1) (-1) p
  rw [← sum_range_add_sum_Ico f (by omega : 3 ≤ p+1)] at total
  have start : ∑ i ∈ range 3, f i =
      -1 + ((x:ℤ)+1)*p - ((x:ℤ)+1)^2 * (p*k) := by
    simp only [sum_range_succ, sum_range_zero, f, Nat.sub_zero, odd, even, odd',
      Nat.choose_zero_right, Nat.choose_one_right, choose, Nat.cast_one, Nat.cast_mul]
    ring
  rw [start] at total
  have quad : (p:ℤ)^4 ∣ ((x:ℤ)+1)^2 * (p*k) := by
    have eq : ((x:ℤ)+1)^2 * (p*k) =
        (∑ i ∈ Ico 3 (p+1), f i) - ((x:ℤ)^p + 1 - (p:ℤ)*(x+1)) := by
      rw [total]
      ring
    rw [eq]
    exact dvd_sub high h
  obtain ⟨u, hu⟩ := div
  have nd : ¬ p ∣ u := by
    intro a
    apply simple
    rw [hu, sq]
    exact mul_dvd_mul (dvd_refl _) a
  have dn : p^4 ∣ (x+1)^2 * (p*k) := by exact_mod_cast quad
  rw [hu, show (p*u)^2 * (p*k) = p^3 * (u^2*k) by ring, pow_succ p 3] at dn
  have v := (Nat.mul_dvd_mul_iff_left (pow_pos pp.pos 3)).mp dn
  have b := (pp.dvd_mul.mp v).resolve_left (fun a => nd (pp.dvd_of_dvd_pow a))
  have := Nat.le_of_dvd (by omega : 0 < k) b
  omega

theorem new_part {p q d : ℕ} (pp : p.Prime) (p2 : p ≠ 2)
    (qp : q.Prime) (q2 : q ≠ 2) (de : Even d) (hit : p ∣ q^d+1) :
    ∃ y : ℕ, 1 + q^(d*p) = p*(q^d+1)*y ∧
      ∀ s ∈ y.primeFactors, s ≠ 2 ∧ ¬ s ∣ q^d+1 ∧
        (1 + q^(d*p)).factorization s = y.factorization s := by
  let N := 1 + q^(d*p)
  let L := p*(q^d+1)
  have nz : N ≠ 0 := by unfold N; omega
  have lz : L ≠ 0 := mul_ne_zero pp.ne_zero (by omega)
  have po := pp.odd_of_ne_two p2
  have val (s : ℕ) (sp : s.Prime) (old : s ∣ q^d+1) :
      N.factorization s = L.factorization s := by
    unfold N L
    rw [Nat.factorization_mul pp.ne_zero (by omega : q^d+1 ≠ 0), Finsupp.add_apply]
    by_cases st : s = 2
    · obtain ⟨k, hk⟩ := de
      have ao : Odd (q^k) := (qp.odd_of_ne_two q2).pow
      have ax : q^d = (q^k)^2 := by rw [hk, pow_add, pow_two]
      rw [st, Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ p by
        intro h
        exact p2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp h).symm),
        zero_add, pow_mul, ax, ← pow_mul, mul_comm 2 p, pow_mul,
        OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1.one_add_square_two _ ao.pow,
        add_comm ((q^k)^2) 1, OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1.one_add_square_two _ ao]
    · have h := OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1.lift_value sp st old po
      rw [Nat.factorization_def _ sp, Nat.factorization_def _ sp,
        Nat.factorization_def _ sp, h, add_comm (padicValNat s p)]
  have old (s : ℕ) (sp : s.Prime) (h : s ∣ L) : s ∣ q^d+1 :=
    (sp.dvd_mul.mp h).elim (fun u => u.trans hit) id
  have sub : L ∣ N := by
    apply (Nat.factorization_le_iff_dvd lz nz).mp
    intro s
    by_cases sp : s.Prime
    · by_cases h : s ∣ L
      · exact (val s sp (old s sp h)).ge
      · rw [Nat.factorization_eq_zero_of_not_dvd h]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ sp]
      exact Nat.zero_le _
  obtain ⟨y, eq⟩ := sub
  refine ⟨y, eq, ?_⟩
  intro s hs
  obtain ⟨sp, sy, yz⟩ := Nat.mem_primeFactors.mp hs
  have add : N.factorization s = L.factorization s + y.factorization s := by
    rw [eq, Nat.factorization_mul lz yz, Finsupp.add_apply]
  have fresh : ¬ s ∣ q^d+1 := by
    intro h
    rw [val s sp h] at add
    have := sp.factorization_pos_of_dvd yz sy
    omega
  have ne : s ≠ 2 := by
    intro h
    apply fresh
    rw [h, ← even_iff_two_dvd]
    exact (show Odd (q^d) from (qp.odd_of_ne_two q2).pow).add_odd (by decide)
  rw [Nat.factorization_eq_zero_of_not_dvd (fun h => fresh (old s sp h)), zero_add] at add
  exact ⟨ne, fresh, add⟩

theorem detect {y p : ℕ} (hy : y ≠ 0) (h : ¬ 1 ≡ y [MOD p^2]) :
    ∃ s ∈ y.primeFactors, ¬ 1 ≡ s^(y.factorization s) [MOD p^2] := by
  by_contra! he
  apply h
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hy]
  exact Finset.prod_induction _ (fun a => 1 ≡ a [MOD p^2])
    (fun _ _ u v => by simpa using u.mul v) (Nat.ModEq.refl 1) he

theorem simple_factor {p s a : ℕ} (pp : p.Prime) (p2 : p ≠ 2)
    (sp : s.Prime) (ps : p ∣ s-1) (h : ¬ 1 ≡ s^a [MOD p^2]) :
    ¬ p^2 ∣ s-1 ∧ ¬ p ∣ a := by
  constructor
  · intro hs
    apply h
    simpa using ((Nat.modEq_iff_dvd' sp.pos).mpr hs).pow a
  · intro ha
    obtain ⟨b, hb⟩ := ha
    have ns : ¬ p ∣ s := fun h => pp.ne_one (Nat.dvd_one.mp (by
      have t := Nat.dvd_sub h ps
      rwa [show s - (s-1) = 1 by have := sp.pos; omega] at t))
    let : Fact p.Prime := ⟨pp⟩
    have v := padicValNat.pow_sub_pow (pp.odd_of_ne_two p2) sp.one_lt ps ns pp.ne_zero
    rw [one_pow, padicValNat.self pp.one_lt] at v
    have lt := Nat.one_lt_pow pp.ne_zero sp.one_lt
    have low : 1 ≤ padicValNat p (s-1) :=
      (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt sp.one_lt)).mp (by simpa using ps)
    have dv : p^2 ∣ s^p-1 :=
      (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt lt)).mpr (by omega)
    apply h
    rw [hb, pow_mul]
    simpa using ((Nat.modEq_iff_dvd' lt.le).mpr dv).pow b

theorem sensitive {p q d : ℕ} (pp : p.Prime) (hp : 5 ≤ p)
    (qp : q.Prime) (q2 : q ≠ 2) (de : Even d) (hit : p ∣ q^d+1)
    (once : ¬ p^2 ∣ q^d+1) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ∣ 1+q^(d*p) ∧ ¬ s ∣ q^d+1 ∧
      orderOf (-((q^d : ℕ) : ZMod s)) = p ∧ p ∣ s-1 ∧ ¬ p^2 ∣ s-1 ∧
      ¬ p ∣ (1+q^(d*p)).factorization s := by
  have p2 : p ≠ 2 := by omega
  obtain ⟨y, eq, rem⟩ := new_part pp p2 qp q2 de hit
  have yz : y ≠ 0 := by
    intro y0
    rw [y0, mul_zero] at eq
    omega
  have bad : ¬ 1 ≡ y [MOD p^2] := by
    intro cong
    apply gap pp hp hit once
    have he : (↑(q^d : ℕ) : ℤ)^p + 1 = (p : ℤ) * ((q^d : ℕ) + (1:ℤ)) * y := by
      rw [add_comm, ← Nat.cast_pow]
      rw [pow_mul] at eq
      exact_mod_cast eq
    rw [he, ← mul_sub_one]
    have dv : (p : ℤ) ∣ ((q^d : ℕ) + (1:ℤ)) := by exact_mod_cast hit
    have dm : (p : ℤ)^2 ∣ (y:ℤ) - 1 := by exact_mod_cast Nat.modEq_iff_dvd.mp cong
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
    apply mul_dvd_mul _ dm
    rw [sq]
    exact mul_dvd_mul (dvd_refl _) dv
  obtain ⟨s, hs, dif⟩ := detect yz bad
  have sp := Nat.prime_of_mem_primeFactors hs
  have dvd : s ∣ 1 + q^(d*p) := by
    rw [eq]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hs) _
  obtain ⟨s2, new, val⟩ := rem s hs
  obtain ⟨ord, sub⟩ := OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.exact_order pp
    (pp.odd_of_ne_two p2) sp (x := q^d) (by rw [pow_mul] at dvd; exact dvd) new
  obtain ⟨ns, ne⟩ := simple_factor pp p2 sp sub dif
  exact ⟨s, sp, s2, dvd, new, ord, sub, ns, by rw [val]; exact ne⟩

theorem compare {p t q r d e : ℕ} (hp : p.Prime) (ht : t.Prime) (le : t ≤ p)
    (o : orderOf (-((q^d : ℕ) : ZMod r)) = p) (small : 2*e ∣ t-1)
    (ep : 0 < e) (h : r ∣ 1+q^(e*t)) : p = t := by
  have eq : (q : ZMod r)^(e*t) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at hz
    rw [add_comm] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have div : p ∣ 2*e*t := by
    rw [← o]
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_assoc, pow_mul, neg_sq, Nat.cast_pow, ← pow_mul, mul_comm 2 (e*t),
      pow_mul, ← pow_mul (q : ZMod r) d (e*t), mul_comm d (e*t), pow_mul, eq]
    rw [← pow_mul, mul_comm d 2, pow_mul, neg_sq, one_pow, one_pow]
  have tl := ht.two_le
  have b := Nat.le_of_dvd (show 0 < t-1 by omega) small
  exact (Nat.prime_dvd_prime_iff_eq hp ht).mp ((hp.dvd_mul.mp div).resolve_left
    (fun h => by have := Nat.le_of_dvd (show 0 < 2*e by omega) h; omega))

theorem terminal_bound {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors) (S : Finset ℕ)
    (H : ∀ p ∈ S, p ∈ n.primeFactors ∧ p % 4 = 1 ∧ r ∈ n.primeFactors ∧
      r % 4 = 1 ∧ p < r ∧ p ∣ r-1 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ ∃ d m : ℕ, 0 < d ∧ Even d ∧ Odd m ∧
        n.factorization q = d*m ∧ p ∣ m ∧ 2*d ∣ p-1 ∧
        orderOf (q : ZMod p) = 2*d ∧ p ∣ q^d+1 ∧ ¬ p^2 ∣ q^d+1 ∧
        r ∣ 1+q^(d*p) ∧ ¬ r ∣ q^d+1 ∧ orderOf (-((q^d : ℕ) : ZMod r)) = p) :
    S.card ≤ n.factorization r := by
  by_cases non : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp non]
  obtain ⟨z, hz⟩ := non
  have rmod := (H z hz).2.2.2.1
  have rp := Nat.prime_of_mem_primeFactors hr
  let F := fun q : ℕ => 1 + q^n.factorization q
  have data (p) (hp : p ∈ S) : ∃ q d : ℕ, q ∈ n.primeFactors ∧ r ∣ F q ∧
      0 < d ∧ 2*d ∣ p-1 ∧ r ∣ 1+q^(d*p) ∧ orderOf (-((q^d : ℕ) : ZMod r)) = p := by
    obtain ⟨_, _, _, _, _, _, q, hq, _, d, m, hd, _, mo, em, mult, sm, _, _, _, div, _, ord⟩ := H p hp
    obtain ⟨k, mk⟩ := mult
    have ko : Odd k := by
      rw [mk] at mo
      exact Nat.not_even_iff_odd.mp
        (fun h => Nat.not_even_iff_odd.mpr mo (Nat.even_mul.mpr (Or.inr h)))
    refine ⟨q, d, hq, ?_, hd, sm, div, ord⟩
    unfold F
    rw [em, mk, ← mul_assoc, pow_mul]
    exact div.trans (by simpa using (ko.nat_add_dvd_pow_add_pow 1 (q^(d*p))))
  choose! f g spec using data
  have inj : Set.InjOn f ↑S := by
    intro p hp t ht same
    obtain ⟨_, _, a, b, c, o⟩ := spec p hp
    obtain ⟨_, _, u, v, w, i⟩ := spec t ht
    rw [← same] at w i
    have pp := Nat.prime_of_mem_primeFactors (H p hp).1
    have tp := Nat.prime_of_mem_primeFactors (H t ht).1
    rcases le_total t p with h|h
    · exact compare pp tp h o v u w
    · exact (compare tp pp h i b a c).symm
  have sub : S.image f ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact (spec p hp).1
  have pow : r^S.card ∣ 2*n := by
    have prod : (∏ q ∈ n.primeFactors, F q) = 2*n :=
      (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
    rw [← prod, ← card_image_of_injOn inj, ← prod_const]
    refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ F sub)
    apply prod_dvd_prod_of_dvd
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact (spec p hp).2.1
  have h := (rp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : (2:ℕ) ≠ 0) hn.2.ne')).mp pow
  rw [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg (by omega : (2:ℕ) ≠ r), zero_add] at h
  exact h

theorem size_bound {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors) (S : Finset ℕ)
    (H : ∀ p ∈ S, p ∈ n.primeFactors ∧ p % 4 = 1 ∧ r ∈ n.primeFactors ∧
      r % 4 = 1 ∧ p < r ∧ p ∣ r-1 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ ∃ d m : ℕ, 0 < d ∧ Even d ∧ Odd m ∧
        n.factorization q = d*m ∧ p ∣ m ∧ 2*d ∣ p-1 ∧
        orderOf (q : ZMod p) = 2*d ∧ p ∣ q^d+1 ∧ ¬ p^2 ∣ q^d+1 ∧
        r ∣ 1+q^(d*p) ∧ ¬ r ∣ q^d+1 ∧ orderOf (-((q^d : ℕ) : ZMod r)) = p) :
    5^(S.card*S.card) ≤ n := by
  have pos := (Nat.prime_of_mem_primeFactors hr).two_le
  have sub : S ⊆ (r-1).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (H p hp).1,
      (H p hp).2.2.2.2.2.1, by omega⟩
  have lower : 5^S.card ≤ r := by
    calc
      5^S.card = ∏ _p ∈ S, (5 : ℕ) := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' (by
        intro p hp
        have := (Nat.prime_of_mem_primeFactors (H p hp).1).two_le
        have := (H p hp).2.1
        omega)
      _ ≤ r-1 := Nat.le_of_dvd (by omega) ((prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans
        (Nat.prod_primeFactors_dvd _))
      _ ≤ r := Nat.sub_le _ _
  have div := ((Nat.prime_of_mem_primeFactors hr).pow_dvd_iff_le_factorization hn.2.ne').mpr
    (terminal_bound hn hr S H)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left lower S.card).trans (Nat.le_of_dvd hn.2 div)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A + B*(A+1), ?_⟩
  intro n hn four
  let P := n.primeFactors
  let W := fun p r q d m : ℕ =>
    0 < d ∧ Even d ∧ Odd m ∧
      n.factorization q = d*m ∧ p ∣ m ∧ 2*d ∣ p-1 ∧
      orderOf (q : ZMod p) = 2*d ∧ p ∣ q^d+1 ∧ ¬ p^2 ∣ q^d+1 ∧
      r ∣ 1+q^(d*p) ∧ ¬ r ∣ q^d+1 ∧ orderOf (-((q^d : ℕ) : ZMod r)) = p
  let E := fun p r : ℕ =>
    p ∈ P ∧ p % 4 = 1 ∧ r ∈ P ∧ r % 4 = 1 ∧ p < r ∧ p ∣ r-1 ∧
    ∃ q ∈ P, q ≠ 2 ∧ ∃ d m : ℕ, W p r q d m
  let G := fun p r : ℕ =>
    E p r ∧ ¬ p^2 ∣ r-1 ∧
    ∃ q ∈ P, q ≠ 2 ∧ ∃ d m : ℕ, W p r q d m ∧ ¬ p ∣ (1+q^(d*p)).factorization r
  have redirect (p r : ℕ) (edge : E p r) : ∃ s, G p s := by
    obtain ⟨pn, p4, _, _, _, _, q, hq, q2, d, m, dp, de, mo, em, mult,
      fd, ord, hit, once, _, _, _⟩ := edge
    have pp := Nat.prime_of_mem_primeFactors pn
    have hp : 5 ≤ p := by have := pp.two_le; omega
    obtain ⟨s, sp, s2, div, new, so, ps, simple, exp⟩ :=
      sensitive pp hp (Nat.prime_of_mem_primeFactors hq) q2 de hit once
    have lt : p < s := by
      have := sp.two_le
      have := Nat.le_of_dvd (by omega : 0 < s-1) ps
      omega
    have ed : Even (d*p) := Nat.even_mul.mpr (Or.inl de)
    have s4 := (OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1.first_minus_one sp s2 (Nat.mul_pos dp pp.pos) ed div).1
    have sn : s ∈ P := by
      obtain ⟨k, mk⟩ := mult
      have ko : Odd k := by
        rw [mk] at mo
        exact Nat.not_even_iff_odd.mp
          (fun h => Nat.not_even_iff_odd.mpr mo (Nat.even_mul.mpr (Or.inr h)))
      have full : s ∣ 1 + q^n.factorization q := by
        rw [em, mk, ← mul_assoc, pow_mul]
        exact div.trans (by simpa using (ko.nat_add_dvd_pow_add_pow 1 (q^(d*p))))
      let F := fun t : ℕ => 1+t^n.factorization t
      have prod : (∏ t ∈ P, F t) = 2*n :=
        (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
      have sm : s ∣ 2*n := by
        rw [← prod]
        exact full.trans (dvd_prod_of_mem F hq)
      exact Nat.mem_primeFactors.mpr ⟨sp, (sp.dvd_mul.mp sm).resolve_left
        (fun h => s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp h)), hn.2.ne'⟩
    have w : W p s q d m := ⟨dp, de, mo, em, mult, fd, ord, hit, once, div, new, so⟩
    exact ⟨s, ⟨pn, p4, sn, s4, lt, ps, q, hq, q2, d, m, w⟩,
      simple, q, hq, q2, d, m, w, exp⟩
  have star (s : ℕ) (hs : s ∈ P) (T : Finset ℕ) (ok : ∀ p ∈ T, G p s) :
      T.card ≤ A := by
    have h (p) (hp : p ∈ T) : E p s := (ok p hp).1
    exact ha n hn four s hs T ok (terminal_bound hn hs T h) (size_bound hn hs T h)
  change ∀ r ∈ P, ∀ S : Finset ℕ, (∀ p ∈ S, E p r) → S.card ≤ A + B*(A+1)
  intro r hr S edges
  let U := S.filter (fun p => G p r)
  have small : U.card ≤ A := star r hr U (fun _ h => (mem_filter.mp h).2)
  let T := S \ U
  have atR (p) (hp : p ∈ T) : E p r := edges p (mem_sdiff.mp hp).1
  have bad (p) (hp : p ∈ T) : ¬ G p r := fun h =>
    (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1, h⟩)
  have alt (p) (hp : p ∈ T) : ∃ s, G p s := redirect p r (atR p hp)
  choose! f hf using alt
  have cap (p) (hp : p ∈ T) : (T.filter (fun t => f t = f p)).card ≤ A := by
    apply star (f p) (hf p hp).1.2.2.1
    intro t ht
    obtain ⟨ts, eq⟩ := mem_filter.mp ht
    rw [← eq]
    exact hf t ts
  obtain ⟨D, ds, inj, away, size⟩ := OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.extract_matching T f A
    (fun p hp => (hf p hp).1.2.2.2.2.1) cap
  have dr (p) (hp : p ∈ D) : E p r := atR p (ds hp)
  have bound : D.card ≤ B := by
    refine hb n hn four r hr D f ?_ inj away (terminal_bound hn hr D dr) (size_bound hn hr D dr)
    intro p hp
    have g := hf p (ds hp)
    exact ⟨dr p hp, bad p (ds hp), g, fun e => bad p (ds hp) (e ▸ g)⟩
  have bt : T.card ≤ B*(A+1) := size.trans (Nat.mul_le_mul_right _ bound)
  have c : S.card ≤ T.card + U.card := card_le_card_sdiff_add_card
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
