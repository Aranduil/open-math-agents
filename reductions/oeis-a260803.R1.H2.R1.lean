import OMAReductions.R_oeis_a260803_R1

-- Reduction of oeis-a260803.R1.H2
-- Credit: @PythonProgrammer77

/-!
# Prime factors of x(n-x)+1 at an exceptional n

Use the divisor test of Conrey and Shah, Which numbers are not the sum
plus the product of three positive integers? (arXiv:2112.15551), also
discussed in the desk notes. We allow x to be any of the three entries.
Every ordering of the prime factors, counted with multiplicity, gives
distinct prefix products modulo x until the final return to one.
Consequently their number is at most Euler's totient of x.

Shevelev's x = 1 construction from A260803 rules out all composites.
In particular H2 of the parent is equivalent to the original question.
-/

namespace OMA.R_oeis_a260803_R1_H2_R1
open OMA.S_oeis_a260803

lemma sorted_witness {n x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (e : n = x*y*z+x+y+z) : a n ≠ 0 := by
  unfold a
  apply ne_of_gt
  apply Finset.card_pos.mpr
  refine ⟨(x,y,z), Finset.mem_filter.mpr ⟨?_,hxy,hyz,e.symm⟩⟩
  simp only [Finset.mem_product,Finset.mem_Icc]
  omega

lemma unsorted {n x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (e : n = x*y*z+x+y+z) : a n ≠ 0 := by
  rcases le_total x y with h|h
  · rcases le_total y z with h'|h'
    · exact sorted_witness hx h h' e
    rcases le_total x z with h''|h''
    · exact sorted_witness hx h'' h' (by rw [e]; ring)
    · exact sorted_witness hz h'' h (by rw [e]; ring)
  · rcases le_total x z with h'|h'
    · exact sorted_witness hy h h' (by rw [e]; ring)
    rcases le_total y z with h''|h''
    · exact sorted_witness hy h'' h' (by rw [e]; ring)
    · exact sorted_witness hz h'' h (by rw [e]; ring)

lemma no_factor {n x t : ℕ} (hn : a n = 0) (hx : 0 < x) (hxn : x < n)
    (ht : 1 < t) (hu : t < x*(n-x)+1) (dt : t ∣ x*(n-x)+1)
    (md : t ≡ 1 [MOD x]) : False := by
  obtain ⟨w,ew⟩ := dt
  have hw : 1 < w := by
    by_contra! h
    have := Nat.mul_le_mul_left t h
    omega
  have mw : w ≡ 1 [MOD x] := by
    have he := md.mul_right w
    rw [one_mul,← ew] at he
    exact he.symm.trans (by simp [Nat.ModEq,Nat.add_mod])
  obtain ⟨y,ey⟩ := (Nat.modEq_iff_dvd' ht.le).mp md.symm
  obtain ⟨z,ez⟩ := (Nat.modEq_iff_dvd' hw.le).mp mw.symm
  have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at ey; omega)
  have hz : 0 < z := Nat.pos_of_ne_zero (by rintro rfl; simp at ez; omega)
  apply unsorted hx hy hz _ hn
  apply Nat.eq_of_mul_eq_mul_left hx
  rw [show t=x*y+1 by omega,show w=x*z+1 by omega] at ew
  zify [hxn.le] at ew ⊢
  linear_combination ew

lemma zero_iff (n : ℕ) : a n = 0 ↔
    ∀ x : ℕ, 0 < x → x^3+3*x ≤ n →
      ∀ t : ℕ, 1 < t → t < x*(n-x)+1 → t ∣ x*(n-x)+1 → ¬ t ≡ 1 [MOD x] := by
  constructor
  · exact fun hn _ hx hn' _ ht hu dt md => no_factor hn hx (by omega) ht hu dt md
  intro h
  by_contra he
  unfold a at he
  obtain ⟨⟨x,y,z⟩,hm⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero he)
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at hm
  obtain ⟨⟨⟨hx,_⟩,⟨hy,_⟩,⟨hz,_⟩⟩,hxy,hyz,en⟩ := hm
  have hle : x^3+3*x ≤ n := by
    have h' : x*x*x ≤ x*y*z := Nat.mul_le_mul (Nat.mul_le_mul_left x hxy) (hxy.trans hyz)
    rw [show x^3=x*x*x by ring]
    omega
  have e : x*(n-x)+1=(x*y+1)*(x*z+1) := by
    rw [show n-x=x*y*z+y+z by omega]
    ring
  have ht : 1 < x*y+1 := by have := Nat.mul_pos hx hy; omega
  apply h x hx hle (x*y+1) ht
  · rw [e]
    nlinarith only [ht,show 0 < x*z by positivity]
  · exact ⟨x*z+1,e⟩
  · simp [Nat.ModEq,Nat.add_mod]

lemma nonempty_product {l : List ℕ} (hl : 0 < l.length)
    (h : ∀ a ∈ l, 1 < a) : 1 < l.prod := by
  cases l with
  | nil => simp at hl
  | cons a t =>
    rw [List.prod_cons]
    exact lt_of_lt_of_le (h a (by simp))
      (Nat.le_mul_of_pos_right _ (List.prod_pos (by
        intro b hb
        exact lt_trans Nat.zero_lt_one (h b (by simp [hb])))))

lemma prefix_dvd (l : List ℕ) (i : ℕ) : (l.take i).prod ∣ l.prod := by
  exact ⟨(l.drop i).prod, by rw [← List.prod_append, List.take_append_drop]⟩

lemma coprime_prefix {x n : ℕ} {l : List ℕ} (he : l.prod = x*(n-x)+1) (i : ℕ) :
    x.Coprime (l.take i).prod := by
  apply Nat.Coprime.of_dvd_right (prefix_dvd l i)
  rw [he,add_comm,Nat.coprime_add_mul_left_right]
  exact Nat.coprime_one_right _

lemma prefix_separated {x n : ℕ} (hn : a n = 0) (hx : 0 < x) (hxn : x < n)
    {l : List ℕ} (he : l.prod = x*(n-x)+1) (hs : ∀ t ∈ l, 1 < t)
    {i j : ℕ} (hlt : i < j) (hj : j < l.length) :
    ¬ (l.take i).prod ≡ (l.take j).prod [MOD x] := by
  intro hm
  let M := ((l.drop i).take (j-i)).prod
  have hj' : (l.take j).prod = (l.take i).prod*M := by
    dsimp [M]
    rw [← List.prod_append, ← List.take_add, Nat.add_sub_of_le hlt.le]
  have hm' : 1 < M := by
    apply nonempty_product
    · simp only [List.length_take,List.length_drop]
      omega
    exact fun t ht => hs t (List.mem_of_mem_drop (List.mem_of_mem_take ht))
  have mk : M ≡ 1 [MOD x] := by
    rw [hj'] at hm
    apply Nat.ModEq.cancel_left_of_coprime (coprime_prefix he i).gcd_eq_one
    rw [mul_one]; exact hm.symm
  have hd : M ∣ (l.take j).prod := by rw [hj']; exact dvd_mul_left _ _
  have htail : 1 < (l.drop j).prod := by
    apply nonempty_product
    · rw [List.length_drop]; omega
    exact fun t ht => hs t (List.mem_of_mem_drop ht)
  have hlt' : (l.take j).prod < l.prod := by
    have hp := List.prod_pos (s := l.take j)
      (fun t ht => lt_trans Nat.zero_lt_one (hs t (List.mem_of_mem_take ht)))
    calc
      _ < (l.take j).prod*(l.drop j).prod := by nlinarith
      _ = _ := by rw [← List.prod_append,List.take_append_drop]
  have hp := List.prod_pos (s := l.take j)
    (fun t ht => lt_trans Nat.zero_lt_one (hs t (List.mem_of_mem_take ht)))
  apply no_factor hn hx hxn hm' _ _ mk
  · rw [← he]
    exact lt_of_le_of_lt (Nat.le_of_dvd hp hd) hlt'
  · rw [← he]
    exact hd.trans (prefix_dvd l j)

lemma prefix_injective {x n : ℕ} (hn : a n = 0) (hx : 0 < x) (hxn : x < n)
    {l : List ℕ} (he : l.prod = x*(n-x)+1) (hs : ∀ t ∈ l, 1 < t) :
    Set.InjOn (fun i => (l.take i).prod % x) (↑(Finset.range l.length) : Set ℕ) := by
  intro i hi j hj h
  have li := Finset.mem_range.mp hi
  have lj := Finset.mem_range.mp hj
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (prefix_separated hn hx hxn he hs lt lj h).elim
  · exact eq
  · exact (prefix_separated hn hx hxn he hs gt li h.symm).elim

lemma prefix_coprime {x n : ℕ} (hx : 0 < x)
    {l : List ℕ} (he : l.prod = x*(n-x)+1) :
    Set.MapsTo (fun i => (l.take i).prod % x)
      (↑(Finset.range l.length) : Set ℕ)
      (↑((Finset.range x).filter fun i => x.Coprime i) : Set ℕ) := by
  intro i _
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hx),?_⟩
  change x.Coprime ((l.take i).prod % x)
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]
  exact (coprime_prefix he i).gcd_eq_one

theorem factor_count {x n : ℕ} (hn : a n = 0) (hx : 0 < x) (hxn : x < n)
    {l : List ℕ} (he : l.prod = x*(n-x)+1) (hs : ∀ t ∈ l, 1 < t) :
    l.length ≤ x.totient := by
  rw [Nat.totient_eq_card_coprime, ← Finset.card_range l.length]
  exact Finset.card_le_card_of_injOn _ (prefix_coprime hx he) (prefix_injective hn hx hxn he hs)

theorem omega_bound {x n : ℕ} (hn : a n = 0) (hx : 0 < x) (hxn : x < n) :
    (x*(n-x)+1).primeFactorsList.length ≤ x.totient :=
  factor_count hn hx hxn (Nat.prod_primeFactorsList (by omega))
    (fun _ ht => (Nat.prime_of_mem_primeFactorsList ht).one_lt)

lemma prefix_surjective {x n : ℕ} (hn : a n = 0) (hx : 0 < x) (hxn : x < n)
    {l : List ℕ} (he : l.prod = x*(n-x)+1) (hs : ∀ t ∈ l, 1 < t)
    (hl : l.length = x.totient) {b : ℕ} (hb : b < x) (hc : x.Coprime b) :
    ∃ i < l.length, (l.take i).prod % x = b := by
  let f := fun i => (l.take i).prod % x
  let T := (Finset.range x).filter fun i => x.Coprime i
  have eq : (Finset.range l.length).image f = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact prefix_coprime hx he hj
    · rw [Finset.card_image_of_injOn (prefix_injective hn hx hxn he hs),Finset.card_range,hl]
      exact le_rfl
  have m : b ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb,hc⟩
  rw [← eq] at m
  obtain ⟨i,hi,h⟩ := Finset.mem_image.mp m
  exact ⟨i,Finset.mem_range.mp hi,h⟩

/-- Swapping the first two entries only changes prefix number one.
    If all units are attained, that prefix cannot change either. -/
lemma swap_forces {x n p q : ℕ} {l : List ℕ} (hn : a n = 0) (hx : 0 < x) (hxn : x < n)
    (he : (p::q::l).prod = x*(n-x)+1) (hs : ∀ t ∈ p::q::l, 1 < t)
    (hl : (p::q::l).length = x.totient) : p ≡ q [MOD x] := by
  have he' : (q::p::l).prod = x*(n-x)+1 := by
    rw [← he]; simp only [List.prod_cons]; ring
  have hs' : ∀ t ∈ q::p::l, 1 < t := by
    intro t ht
    apply hs
    simp only [List.mem_cons] at ht ⊢
    tauto
  have hu := prefix_coprime hx he' (show 1 ∈ (↑(Finset.range (q::p::l).length) : Set ℕ) by simp)
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hu
  obtain ⟨i,hi,hv⟩ := prefix_surjective hn hx hxn he hs hl (Finset.mem_range.mp h1) h2
  by_cases h : i=1
  · subst i
    change ((p::q::l).take 1).prod % x = ((q::p::l).take 1).prod % x at hv
    simpa [Nat.ModEq] using hv
  have heq : ((q::p::l).take i).prod = ((p::q::l).take i).prod := by
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => contradiction
      | succ i => simp only [List.take_succ_cons,List.prod_cons]; ring
  have h' : i=1 := by
    apply prefix_injective hn hx hxn he' hs'
    · simpa using hi
    · simp
    · dsimp only
      rw [heq]
      exact hv
  exact (h h').elim

theorem sharp_case {x n : ℕ} (hn : a n = 0) (hx : 0 < x) (hxn : x < n)
    (hl : (x*(n-x)+1).primeFactorsList.length = x.totient) :
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ x*(n-x)+1 → q ∣ x*(n-x)+1 → p ≡ q [MOD x] := by
  intro p q hp hq dp dq
  by_cases h : p=q
  · rw [h]
  obtain ⟨b,hb⟩ := ((Nat.coprime_primes hp hq).mpr h).mul_dvd_of_dvd_of_dvd dp dq
  have b0 : b ≠ 0 := by rintro rfl; simp at hb
  have he : (p::q::b.primeFactorsList).prod = x*(n-x)+1 := by
    rw [List.prod_cons,List.prod_cons,Nat.prod_primeFactorsList b0, hb, mul_assoc]
  have pr : ∀ t ∈ p::q::b.primeFactorsList, Nat.Prime t := by
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl|rfl|ht
    · exact hp
    · exact hq
    · exact Nat.prime_of_mem_primeFactorsList ht
  exact swap_forces hn hx hxn he (fun t ht => (pr t ht).one_lt)
    ((Nat.primeFactorsList_unique he pr).length_eq.trans hl)

lemma prime_at_one {x n : ℕ} (hn : a n = 0) (hx : 0 < x) (hxn : x < n)
    (he : x.totient = 1) : Nat.Prime (x*(n-x)+1) := by
  have hx' := Nat.mul_pos hx (show 0 < n-x by omega)
  have hl := omega_bound hn hx hxn
  rw [he] at hl
  have hp := Nat.prod_primeFactorsList (show x*(n-x)+1 ≠ 0 by omega)
  generalize hL : (x*(n-x)+1).primeFactorsList = L at hp hl
  match L with
  | [] => simp at hp; omega
  | [p] =>
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactorsList (n := x*(n-x)+1) (by rw [hL]; simp)
    simp only [List.prod_cons,List.prod_nil,mul_one] at hp
    exact hp ▸ hpr
  | _::_::_ => simp at hl

theorem prime_pair {n : ℕ} (hn : a n = 0) (hl : 3 ≤ n) :
    Nat.Prime n ∧ Nat.Prime (2*n-3) := by
  have h₁ := prime_at_one hn (show 0 < 1 by decide) (by omega) (by decide)
  have h₂ := prime_at_one hn (show 0 < 2 by decide) (by omega) (by decide)
  rw [show 1*(n-1)+1 = n by omega] at h₁
  rw [show 2*(n-2)+1 = 2*n-3 by omega] at h₂
  exact ⟨h₁,h₂⟩

lemma odd_large {n : ℕ} (hn : a n = 0) (hl : 3 ≤ n) : n % 2 ≠ 0 := by
  intro h
  have := (Nat.dvd_prime (prime_pair hn hl).1).mp (Nat.dvd_of_mod_eq_zero h)
  omega

theorem even_zeros : {n : ℕ | a n = 0 ∧ n % 2 = 0} = {0,2} := by
  ext n
  simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨h,e⟩
    by_contra! hh
    exact odd_large h (by omega) e
  · rintro (rfl|rfl) <;> decide

theorem parent_first_false : ¬ OMA.R_oeis_a260803_R1.H1 := by
  unfold OMA.R_oeis_a260803_R1.H1
  rw [even_zeros]
  exact fun hi => hi ((Set.finite_singleton 2).insert 0)

theorem parent_second_iff : OMA.R_oeis_a260803_R1.H2 ↔
    type_of% @OMA.S_oeis_a260803.main := by
  unfold OMA.R_oeis_a260803_R1.H2
  constructor
  · exact fun h => h.mono (by intro n hn; exact hn.1)
  · rw [Set.infinite_iff_exists_gt,Set.infinite_iff_exists_gt]
    intro h b
    obtain ⟨n,hn,hl⟩ := h (max 2 b)
    exact ⟨n,⟨hn,odd_large hn (by omega)⟩,by omega⟩

lemma prod_pow_mod {x p : ℕ} (l : List ℕ) (h : ∀ q ∈ l, q ≡ p [MOD x]) :
    l.prod ≡ p^l.length [MOD x] := by
  induction l with
  | nil => simp [Nat.ModEq]
  | cons q L ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact (h q (by simp)).mul (ih (fun r hr => h r (by simp [hr])))

theorem sharp_generator {x n p : ℕ} (hn : a n = 0) (hx : 0 < x) (hxn : x < n)
    (hl : (x*(n-x)+1).primeFactorsList.length = x.totient)
    (hp : p.Prime) (dp : p ∣ x*(n-x)+1) :
    ∀ b < x, x.Coprime b → ∃ i < x.totient, p^i % x = b := by
  let L := (x*(n-x)+1).primeFactorsList
  have he : L.prod = x*(n-x)+1 := Nat.prod_primeFactorsList (by omega)
  intro b hb hcop
  obtain ⟨i,hi,heq⟩ := prefix_surjective hn hx hxn he
    (fun _ ht => (Nat.prime_of_mem_primeFactorsList ht).one_lt) hl hb hcop
  have h : (L.take i).prod ≡ p^(L.take i).length [MOD x] := by
    apply prod_pow_mod
    intro q hq
    have hm := List.mem_of_mem_take hq
    exact sharp_case hn hx hxn hl q p (Nat.prime_of_mem_primeFactorsList hm) hp
      (Nat.dvd_of_mem_primeFactorsList hm) dp
  rw [List.length_take_of_le hi.le] at h
  exact ⟨i,lt_of_lt_of_eq hi hl,Eq.trans (show p^i % x = (L.take i).prod % x from h.symm) heq⟩

/-- The group of units mod 8 is not cyclic. -/
theorem eight_bound {n : ℕ} (hn : a n = 0) (hl : 8 < n) :
    (8*n-63).primeFactorsList.length ≤ 3 := by
  rw [show 8*n-63 = 8*(n-8)+1 by omega]
  have h := omega_bound hn (show 0<8 by decide) hl
  rw [show Nat.totient 8 = 4 by decide] at h
  by_contra! he
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show 8*(n-8)+1 ≠ 1 by omega)
  have g := sharp_generator hn (show 0<8 by decide) hl
    (show (8*(n-8)+1).primeFactorsList.length = Nat.totient 8 by
      rw [show Nat.totient 8 = 4 by decide]; omega) hp dp
  have fact : ∀ r < 8, ¬ ((∃ i < 4, r^i % 8 = 3) ∧ (∃ j < 4, r^j % 8 = 5)) := by
    decide
  apply fact (p%8) (Nat.mod_lt _ (by decide))
  constructor
  · obtain ⟨i,hi,hi'⟩ := g 3 (by decide) (by decide)
    exact ⟨i,hi,by rw [← Nat.pow_mod]; exact hi'⟩
  · obtain ⟨i,hi,hi'⟩ := g 5 (by decide) (by decide)
    exact ⟨i,hi,by rw [← Nat.pow_mod]; exact hi'⟩

theorem sharp_order {x n p : ℕ} (hn : a n = 0) (hx : 0 < x) (hxn : x < n)
    (hl : (x*(n-x)+1).primeFactorsList.length = x.totient)
    (hp : p.Prime) (dp : p ∣ x*(n-x)+1) :
    ∀ i : ℕ, 0 < i → i < x.totient → ¬ p^i ≡ 1 [MOD x] := by
  let L := (x*(n-x)+1).primeFactorsList
  have he : L.prod = x*(n-x)+1 := Nat.prod_primeFactorsList (by omega)
  intro i hi hi' hm
  have hik : i < L.length := hi'.trans_eq hl.symm
  have h : (L.take i).prod ≡ p^(L.take i).length [MOD x] := by
    apply prod_pow_mod
    intro q hq
    have hq' := List.mem_of_mem_take hq
    exact sharp_case hn hx hxn hl q p (Nat.prime_of_mem_primeFactorsList hq') hp
      (Nat.dvd_of_mem_primeFactorsList hq') dp
  rw [List.length_take_of_le hik.le] at h
  apply prefix_separated hn hx hxn he
    (fun _ ht => (Nat.prime_of_mem_primeFactorsList ht).one_lt) hi hik
  rw [List.take_zero,List.prod_nil]
  exact (h.trans hm).symm

lemma factor_lengths {t w u : ℕ} (et : 1 < t) (ew : 1 < w) (e : u = t*w) :
    u.primeFactorsList.length = t.primeFactorsList.length + w.primeFactorsList.length := by
  rw [e,(Nat.perm_primeFactorsList_mul (a := t) (b := w) (by omega) (by omega)).length_eq,List.length_append]

lemma length_pos {t : ℕ} (et : 1 < t) : 0 < t.primeFactorsList.length := by
  have h := Nat.prod_primeFactorsList (show t ≠ 0 by omega)
  cases hL : t.primeFactorsList with
  | nil => rw [hL,List.prod_nil] at h; omega
  | cons p l => simp

lemma length_two {t : ℕ} (et : 1 < t) (ht : ¬ t.Prime) : 2 ≤ t.primeFactorsList.length := by
  have h := Nat.prod_primeFactorsList (show t ≠ 0 by omega)
  match hL : t.primeFactorsList with
  | [] => rw [hL,List.prod_nil] at h; omega
  | [p] =>
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactorsList (n := t) (by rw [hL]; simp)
    rw [hL,List.prod_cons,List.prod_nil,mul_one] at h
    exact (ht (h ▸ hp)).elim
  | _::_::_ => simp

lemma full_case {x t w u : ℕ} (et : 1 < t) (ew : 1 < w) (e : u = t*w)
    (hl : u.primeFactorsList.length = x.totient)
    (hs : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ u → q ∣ u →
      p ≡ q [MOD x] ∧ ∀ i : ℕ, 0 < i → i < x.totient → ¬ p^i ≡ 1 [MOD x])
    (hm : t ≡ 1 [MOD x]) : False := by
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
  have dt : t ∣ u := ⟨w,e⟩
  have hpu := dp.trans dt
  have h : t.primeFactorsList.prod ≡ p^t.primeFactorsList.length [MOD x] := by
    apply prod_pow_mod
    intro q hq
    exact (hs q p (Nat.prime_of_mem_primeFactorsList hq) hp
      ((Nat.dvd_of_mem_primeFactorsList hq).trans dt) hpu).1
  rw [Nat.prod_primeFactorsList (by omega)] at h
  apply (hs p p hp hp hpu hpu).2 _ (length_pos et) _ (h.symm.trans hm)
  rw [factor_lengths et ew e] at hl
  have := length_pos ew
  omega

theorem sift {n : ℕ} (hn : a n = 0) :
    ∀ x : ℕ, 0 < x → x^3+3*x ≤ n →
      let u := x*(n-x)+1
      u.primeFactorsList.length ≤ x.totient ∧
      (∀ p : ℕ, p.Prime → p ∣ u → p < u → ¬ p ≡ 1 [MOD x]) ∧
      (u.primeFactorsList.length = x.totient →
        ∀ p q : ℕ, p.Prime → q.Prime → p ∣ u → q ∣ u →
          p ≡ q [MOD x] ∧ ∀ i : ℕ, 0 < i → i < x.totient → ¬ p^i ≡ 1 [MOD x]) := by
  intro x hx hxn u
  have h : x < n := by omega
  exact ⟨omega_bound hn hx h,
    fun _ hp dp hu => no_factor hn hx h hp.one_lt hu dp,
    fun hl p q hp hq dp dq => ⟨sharp_case hn hx h hl p q hp hq dp dq,
      sharp_order hn hx h hl hp dp⟩⟩

lemma residual {n : ℕ} (hs :
    ∀ x : ℕ, 0 < x → x^3+3*x ≤ n →
      let u := x*(n-x)+1
      u.primeFactorsList.length ≤ x.totient ∧
      (∀ p : ℕ, p.Prime → p ∣ u → p < u → ¬ p ≡ 1 [MOD x]) ∧
      (u.primeFactorsList.length = x.totient →
        ∀ p q : ℕ, p.Prime → q.Prime → p ∣ u → q ∣ u →
          p ≡ q [MOD x] ∧ ∀ i : ℕ, 0 < i → i < x.totient → ¬ p^i ≡ 1 [MOD x]))
    (hn : a n ≠ 0) :
    ∃ x : ℕ, 0 < x ∧ x^3+3*x ≤ n ∧
      let u := x*(n-x)+1
      4 ≤ u.primeFactorsList.length ∧ u.primeFactorsList.length < x.totient ∧
      ∃ t w : ℕ, 1 < t ∧ 1 < w ∧ ¬ t.Prime ∧ ¬ w.Prime ∧ u = t*w ∧ t ≡ 1 [MOD x] := by
  change ¬ a n = 0 at hn
  rw [zero_iff] at hn
  push Not at hn
  obtain ⟨x,hx,hxn,t,ht,htu,dt,mt⟩ := hn
  obtain ⟨hle,hp,hf⟩ := hs x hx hxn
  have hnt : ¬ t.Prime := fun h => hp t h dt htu mt
  obtain ⟨w,e⟩ := dt
  have hw : 1 < w := by
    by_contra! h
    have := Nat.mul_le_mul_left t h
    omega
  have mw : w ≡ 1 [MOD x] := by
    have he := mt.mul_right w
    rw [one_mul,← e] at he
    exact he.symm.trans (by simp [Nat.ModEq,Nat.add_mod])
  have hnw : ¬ w.Prime := by
    intro h
    apply hp w h ⟨t,e.trans (mul_comm t w)⟩ _ mw
    rw [e]
    nlinarith
  refine ⟨x,hx,hxn,?_,lt_of_le_of_ne hle
    (fun hl => full_case ht hw e hl (hf hl) mt), t,w,ht,hw,hnt,hnw,e,mt⟩
  rw [factor_lengths ht hw e]
  exact Nat.add_le_add (length_two ht hnt) (length_two hw hnw)

/-- Infinitely many simultaneous survivors. Use only the prime factorization
    of each linear form, with no loop over composite divisors. -/
def H1 : Prop :=
  let S := fun n : ℕ =>
    ∀ x : ℕ, 0 < x → x^3+3*x ≤ n →
      let u := x*(n-x)+1
      u.primeFactorsList.length ≤ x.totient ∧
      (∀ p : ℕ, p.Prime → p ∣ u → p < u → ¬ p ≡ 1 [MOD x]) ∧
      (u.primeFactorsList.length = x.totient →
        ∀ p q : ℕ, p.Prime → q.Prime → p ∣ u → q ∣ u →
          p ≡ q [MOD x] ∧ ∀ i : ℕ, 0 < i → i < x.totient → ¬ p^i ≡ 1 [MOD x])
  ∀ B : ℕ, ∃ n : ℕ, B < n ∧ S n

/-- Descent for residual composite obstructions. At each step require
    strictly fewer prime factors in every remaining obstructed form. -/
def H2 : Prop :=
  let S := fun n : ℕ =>
    ∀ x : ℕ, 0 < x → x^3+3*x ≤ n →
      let u := x*(n-x)+1
      u.primeFactorsList.length ≤ x.totient ∧
      (∀ p : ℕ, p.Prime → p ∣ u → p < u → ¬ p ≡ 1 [MOD x]) ∧
      (u.primeFactorsList.length = x.totient →
        ∀ p q : ℕ, p.Prime → q.Prime → p ∣ u → q ∣ u →
          p ≡ q [MOD x] ∧ ∀ i : ℕ, 0 < i → i < x.totient → ¬ p^i ≡ 1 [MOD x])
  let F := fun n x : ℕ =>
    0 < x ∧ x^3+3*x ≤ n ∧
      let u := x*(n-x)+1
      4 ≤ u.primeFactorsList.length ∧ u.primeFactorsList.length < x.totient ∧
      ∃ t w : ℕ, 1 < t ∧ 1 < w ∧ ¬ t.Prime ∧ ¬ w.Prime ∧ u = t*w ∧ t ≡ 1 [MOD x]
  ∀ n x : ℕ, S n → F n x →
    ∃ m : ℕ, n < m ∧ S m ∧ ∀ y : ℕ, F m y →
      (y*(m-y)+1).primeFactorsList.length < (x*(n-x)+1).primeFactorsList.length

/-- Both hypotheses are necessary. The descent can skip directly to
    any later exceptional integer if one is already known to exist. -/
theorem necessary (h : OMA.R_oeis_a260803_R1.H2) : H1 ∧ H2 := by
  unfold OMA.R_oeis_a260803_R1.H2 at h
  rw [Set.infinite_iff_exists_gt] at h
  constructor
  · intro b
    obtain ⟨n,hn,hbn⟩ := h b
    exact ⟨n,hbn,sift hn.1⟩
  intro n x _ _
  obtain ⟨m,hm,hmn⟩ := h n
  refine ⟨m,hmn,sift hm.1,?_⟩
  rintro y ⟨hy,hym,_,_,t,w,ht,hw,_,_,e,mt⟩
  apply (no_factor hm.1 hy (by omega) ht _ ⟨w,e⟩ mt).elim
  rw [e]
  nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a260803_R1.H2 := by
  classical
  intro h₁ h₂
  unfold H2 at h₂
  extract_lets S F at h₂
  change ∀ b : ℕ, ∃ n : ℕ, b < n ∧ S n at h₁
  unfold OMA.R_oeis_a260803_R1.H2
  rw [Set.infinite_iff_exists_gt]
  intro b
  let B := max 2 b
  suffices h : ∃ n : ℕ, B < n ∧ a n = 0 by
    obtain ⟨n,hl,hz⟩ := h
    unfold B at hl
    exact ⟨n,⟨hz,odd_large hz (by omega)⟩,by omega⟩
  by_contra! bad
  let P := fun k : ℕ => ∃ n x : ℕ, B < n ∧ S n ∧ F n x ∧
    (x*(n-x)+1).primeFactorsList.length = k
  have ex : ∃ k, P k := by
    obtain ⟨n,hn,hs⟩ := h₁ B
    obtain ⟨x,hx⟩ := residual hs (bad n hn)
    exact ⟨_,n,x,hn,hs,hx,rfl⟩
  obtain ⟨n,x,hn,hs,hx,hk⟩ := Nat.find_spec ex
  obtain ⟨m,hm,hsm,lt⟩ := h₂ n x hs hx
  have hl := hn.trans hm
  obtain ⟨y,hy⟩ := residual hsm (bad m hl)
  exact Nat.find_min ex ((lt y hy).trans_eq hk) ⟨m,y,hl,hsm,hy,rfl⟩

end OMA.R_oeis_a260803_R1_H2_R1
