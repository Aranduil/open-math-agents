import OMAStatements.S_oeis_a282173_c2

namespace OMA.R_oeis_a282173_c2_R1
open OMA.S_oeis_a282173_c2
open Finset



theorem decode (a n : ℕ) (l : List ℕ)
    (h : (l.foldr (fun i r => r ||| (a <<< (i*(i+1)*(2*i+1)/6))) 0).testBit n = true) :
    ∃ x, IsSquarePyramidal x ∧ x ≤ n ∧ a.testBit (n-x) = true := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨_, ⟨i, rfl⟩, h⟩

theorem decoded (l : List ℕ) (k n : ℕ)
    (h : ((fun a : ℕ => l.foldr
      (fun i r => r ||| (a <<< (i*(i+1)*(2*i+1)/6))) 0)^[k] 1).testBit n = true) :
    ∃ b : Fin k → ℕ, (∀ i, IsSquarePyramidal (b i)) ∧ ∑ i, b i = n := by
  induction k generalizing n with
  | zero =>
    have hb : (2^0 : ℕ).testBit n = true := h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hb
    exact ⟨fun _ => 0, Fin.elim0, by simp [← hb]⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨x, hx, hle, hb⟩ := decode _ n l h
    obtain ⟨b, hb', heq⟩ := ih _ hb
    refine ⟨Fin.cons x b, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hx
      · simpa using hb' j
    · simpa [Fin.sum_univ_succ, heq] using Nat.add_sub_of_le hle

theorem bits {a l u n : ℕ}
    (h : (a ||| ((1 <<< l) - 1)) &&& ((1 <<< u) - 1) = ((1 <<< u) - 1))
    (hl : l ≤ n) (hu : n < u) : a.testBit n = true := by
  have hb := congrArg (fun x : ℕ => x.testBit n) h
  simpa [Nat.shiftLeft_eq, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, hu, not_lt.mpr hl] using hb

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem tiny (n : ℕ) (hn : n < 909) :
    ∃ b : Fin 6 → ℕ, (∀ i, IsSquarePyramidal (b i)) ∧ ∑ i, b i = n := by
  apply decoded (List.range 15)
  apply bits (l := 0) (u := 909) _ (Nat.zero_le _) hn
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem five (n : ℕ) (hn : 909 ≤ n) (hu : n < 2361000) :
    ∃ b : Fin 5 → ℕ, (∀ i, IsSquarePyramidal (b i)) ∧ ∑ i, b i = n := by
  apply decoded (List.range 150)
  apply bits _ hn hu
  decide +kernel


theorem finiteRange (n : ℕ) (hn : n < 1024^3) :
    ∃ b : Fin 6 → ℕ, (∀ i, IsSquarePyramidal (b i)) ∧ ∑ i, b i = n := by
  by_cases h : n < 909
  · exact tiny _ h
  let P := fun i : ℕ => i*(i+1)*(2*i+1)/6
  have hex : ∃ k : ℕ, n < P k + 909 := by
    refine ⟨1536, lt_of_lt_of_le hn ?_⟩
    decide +kernel
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 from by
    intro he
    have H := Nat.find_spec hex
    rw [he] at H
    exact h H)
  have hlo : P j + 909 ≤ n := le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by omega))
  have hhi := Nat.find_spec hex
  rw [hj, Nat.succ_eq_add_one] at hhi
  have hu : Nat.find hex ≤ 1536 := Nat.find_min' hex (lt_of_lt_of_le hn (by decide +kernel))
  have hsq : (j + 1)^2 ≤ 1536^2 := Nat.pow_le_pow_left (by omega) _
  have gap : P (j+1) = P j + (j+1)^2 := by
    have he : (j+1)*(j+1+1)*(2*(j+1)+1) =
        j*(j+1)*(2*j+1) + 6*(j+1)^2 := by ring
    dsimp [P]
    rw [he]
    omega
  obtain ⟨b,hb,hs⟩ := five (n-P j) (by omega) (by omega)
  refine ⟨Fin.cons (P j) b, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun u => ?_) i
    · exact ⟨j, rfl⟩
    · simpa using hb u
  · simp [Fin.sum_univ_succ, hs, Nat.add_sub_of_le (show P j ≤ n by omega)]


theorem pyr_exact (i : ℕ) :
    i*(i+1)*(2*i+1)/6 * 6 = i*(i+1)*(2*i+1) := by
  apply Nat.div_mul_cancel
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show (i+1)*(i+1+1)*(2*(i+1)+1) =
      i*(i+1)*(2*i+1) + 6*(i+1)^2 by ring]
    exact dvd_add ih (dvd_mul_right _ _)

theorem shift (T p u : ℕ) (ht : 13 ≤ T) (hp : Nat.Prime p)
    (lo : T < p) (hi : p ≤ 2*T) (hu : 4*u ≤ T) :
    ∃ a b y : ℕ, IsSquarePyramidal a ∧ IsSquarePyramidal b ∧ y = a+b ∧
      12*y + p = p*(p^2 + 12*u^2) ∧ p ∣ y ∧ 0 < y ∧ 24*y ≤ 19*T^3 := by
  let m := (p-1)/2
  have pm : p = 2*m+1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    dsimp [m]
    omega
  let P := fun i : ℕ => i*(i+1)*(2*i+1)/6
  let y := P (m+u) + P (m-u)
  have he : 12*y + p = p*(p^2 + 12*u^2) := by
    have id : (m+u)*(m+u+1)*(2*(m+u)+1) + (m-u)*(m-u+1)*(2*(m-u)+1) =
        (m-u+2*u)*(m-u+2*u+1)*(2*(m-u+2*u)+1) + (m-u)*(m-u+1)*(2*(m-u)+1) := by
      rw [show m-u+2*u = m+u by omega]
    have h : p = 2*(m-u+u)+1 := by omega
    have hd : 2*((m-u+2*u)*(m-u+2*u+1)*(2*(m-u+2*u)+1) +
        (m-u)*(m-u+1)*(2*(m-u)+1)) + p = p*(p^2 + 12*u^2) := by
      rw [h]
      ring
    have h₁ := pyr_exact (m+u)
    have h₂ := pyr_exact (m-u)
    dsimp [y,P]
    omega
  refine ⟨P (m+u), P (m-u), y, ⟨_,rfl⟩, ⟨_,rfl⟩, rfl, he, ?_, ?_, ?_⟩
  · have hd : p ∣ 12*y := (Nat.dvd_add_iff_left (dvd_refl p)).mpr (by rw [he]; exact dvd_mul_right _ _)
    exact (hp.dvd_mul.mp hd).resolve_left (by
      intro h
      have hh := Nat.le_of_dvd (by decide : 0 < 12) h
      omega)
  · by_contra! h
    have hh : 2 ≤ p^2 + 12*u^2 := by nlinarith
    have := Nat.mul_le_mul_left p hh
    nlinarith
  · have hq : 4*(p^2 + 12*u^2) ≤ 19*T^2 := by
      nlinarith [Nat.pow_le_pow_left hi 2, Nat.pow_le_pow_left hu 2]
    nlinarith [Nat.mul_le_mul hi hq]


theorem fibers (T z : ℕ) (S : Finset (ℕ × ℕ))
    (hf : ∀ i ∈ S, T < i.1 ∧ Nat.Prime i.1 ∧ i.1 ∣ z ∧
      12*z + i.1 = i.1 * (i.1^2 + 12*i.2^2))
    (hz : 0 < z) (hu : z < T^3) :
    S.card ≤ 2 := by
  have hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.1.Coprime j.1 := by
    intro i hi j hj h
    obtain ⟨hl, hp, _, he⟩ := hf i hi
    obtain ⟨_, hq, _, he'⟩ := hf j hj
    apply (Nat.coprime_primes hp hq).mpr
    intro hij
    rw [← hij, he] at he'
    have hsq := Nat.eq_of_mul_eq_mul_left hp.pos he'
    have hv : i.2^2 = j.2^2 := by omega
    exact h (Prod.ext hij (Nat.pow_left_inj (by decide : 2 ≠ 0) |>.mp hv))
  by_contra! h
  obtain ⟨j,hj,k,hk,i,hi,hjk,hji,hki⟩ := Finset.two_lt_card.mp h
  obtain ⟨li,_,di,_⟩ := hf i hi
  obtain ⟨lj,_,dj,_⟩ := hf j hj
  obtain ⟨lk,_,dk,_⟩ := hf k hk
  have hdiv := ((hd j hj i hi hji).mul_left (hd k hk i hi hki)).mul_dvd_of_dvd_of_dvd
    ((hd j hj k hk hjk).mul_dvd_of_dvd_of_dvd dj dk) di
  have hle := Nat.le_of_dvd hz hdiv
  have hlow : T^3 ≤ j.1*k.1*i.1 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul lj.le lk.le) li.le
  exact hu.not_ge (hlow.trans hle)


theorem collide (T n : ℕ) (S : Finset (ℕ × ℕ)) (Y : ℕ × ℕ → ℕ)
    (hS : ∀ i ∈ S, T < i.1 ∧ Nat.Prime i.1 ∧ i.1 ∣ Y i ∧
      12*Y i + i.1 = i.1 * (i.1^2 + 12*i.2^2) ∧
      0 < Y i ∧ Y i < T^3 ∧ Y i ≤ n) :
    S.card ≤ 2*(S.image (fun i => n - Y i)).card := by
  let f := fun i => n - Y i
  let E := S.image f
  have hsum : ∑ x ∈ E, (S.filter (fun i => f i = x)).card = S.card := by
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    intro i hi
    exact mem_image_of_mem f hi
  change S.card ≤ 2*E.card
  rw [← hsum]
  refine le_trans (sum_le_sum (g := fun _ => 2) ?_) (by simp [mul_comm])
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨_,_,_,_,hz,hu,hj'⟩ := hS j hj
  apply fibers T (Y j) _ _ hz hu
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨hl,hp,hd,he',_,_,hi'⟩ := hS i hi
  dsimp [f] at he
  rw [show Y j = Y i by omega]
  exact ⟨hl,hp,hd,he'⟩


theorem scale (n : ℕ) (hn : 1024^3 ≤ n) :
    ∃ k : ℕ, 10 ≤ k ∧ (2^k)^3 ≤ n ∧ n < (2*2^k)^3 := by
  have hex : ∃ t : ℕ, n < (2^t)^3 := by
    refine ⟨n, (Nat.lt_two_pow_self : n < 2^n).trans_le ?_⟩
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < (2:ℕ)^n by positivity) (show 1 ≤ 3 by decide)
  have h₀ : 10 < Nat.find hex := by
    by_contra! h
    have hu : (2^(Nat.find hex))^3 ≤ 1024^3 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) h) 3
    exact (Nat.find_spec hex).not_ge (hu.trans hn)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by omega)
  refine ⟨k, by omega, le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega)), ?_⟩
  have hu := Nat.find_spec hex
  rwa [hk, pow_succ 2 k, Nat.mul_comm _ 2] at hu

theorem joinPair {n a b : ℕ} (ha : IsSquarePyramidal a) (hb : IsSquarePyramidal b)
    (hle : a+b ≤ n)
    (h : ∃ c : Fin 4 → ℕ, (∀ i, IsSquarePyramidal (c i)) ∧ ∑ i, c i = n - (a+b)) :
    ∃ c : Fin 6 → ℕ, (∀ i, IsSquarePyramidal (c i)) ∧ ∑ i, c i = n := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨Fin.cons a (Fin.cons b c), ?_, ?_⟩
  · intro i
    refine Fin.cases ha (fun j => ?_) i
    simp only [Fin.cons_succ]
    refine Fin.cases hb (fun k => ?_) j
    simpa using hc k
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at he ⊢
    omega


/-- A weak quantitative form of Bertrand's postulate at dyadic points. -/
def H1 : Prop := ∀ k : ℕ, 10 ≤ k →
    2^k ≤ 6*(k+1)*((Ioc (2^k) (2*2^k)).filter Nat.Prime).card

/-- A uniform bound for the number of exceptions to four-term representation
in a multiplicative interval. -/
def H2 : Prop := ∀ k : ℕ, 10 ≤ k → ∀ E : Finset ℕ,
    (∀ m ∈ E, (2^k)^3 ≤ 5*m ∧ m < (2*2^k)^3 ∧
      ¬ ∃ b : Fin 4 → ℕ, (∀ i, IsSquarePyramidal (b i)) ∧ ∑ i, b i = m) →
    48*(k+1)*E.card < (2^k)^2


set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282173_c2.main := by
  intro hpr hex n
  by_cases hn : n < 1024^3
  · exact finiteRange n hn
  obtain ⟨k, hk, hlo, hhi⟩ := scale n (le_of_not_gt hn)
  let T := 2^k
  let primes := (Ioc T (2*T)).filter Nat.Prime
  let S := primes ×ˢ range (T/4+1)
  let Y := fun i : ℕ × ℕ => (i.1*(i.1^2 + 12*i.2^2)-i.1)/12
  let E := S.image (fun i => n - Y i)
  have ht : 13 ≤ T := le_trans (by decide : 13 ≤ 2^10)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  change T^3 ≤ n at hlo
  change n < (2*T)^3 at hhi
  have prop : ∀ i ∈ S, T < i.1 ∧ Nat.Prime i.1 ∧ i.1 ∣ Y i ∧
      12*Y i + i.1 = i.1*(i.1^2 + 12*i.2^2) ∧
      0 < Y i ∧ 24*Y i ≤ 19*T^3 ∧
      ∃ a b, IsSquarePyramidal a ∧ IsSquarePyramidal b ∧ Y i = a+b := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_product.mp hi
    obtain ⟨hi',hp⟩ := mem_filter.mp h₁
    obtain ⟨l,r⟩ := mem_Ioc.mp hi'
    have h := mem_range.mp h₂
    obtain ⟨a,b,y,ha,hb,hs,he,hd,hz,hu⟩ := shift T i.1 i.2 ht hp l r (by omega)
    rw [show Y i = y by dsimp [Y]; omega]
    exact ⟨l,hp,hd,he,hz,hu,a,b,ha,hb,hs⟩
  have hcard : S.card ≤ 2*E.card := by
    apply collide T n S Y
    intro i hi
    obtain ⟨hl, hp, hd, he, hz, hu, _⟩ := prop i hi
    exact ⟨hl, hp, hd, he, hz, by omega, by omega⟩
  have hlow : T^2 ≤ 48*(k+1)*E.card := by
    have hprime : T ≤ 6*(k+1)*primes.card := hpr k hk
    have hcount : S.card = primes.card*(T/4+1) := by simp [S]
    calc
      T^2 = T*T := sq _
      _ ≤ (6*(k+1)*primes.card)*(4*(T/4+1)) := Nat.mul_le_mul hprime (by omega)
      _ = 24*(k+1)*S.card := by rw [hcount]; ring
      _ ≤ 24*(k+1)*(2*E.card) := Nat.mul_le_mul_left _ hcard
      _ = 48*(k+1)*E.card := by ring
  by_contra hf
  apply hlow.not_gt
  apply hex k hk E
  intro m hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  obtain ⟨_, _, _, _, hz, hu, a, b, ha, hb, hs⟩ := prop i hi
  change T^3 ≤ 5*(n-Y i) ∧ n-Y i < (2*T)^3 ∧ _
  refine ⟨by omega, by omega, ?_⟩
  intro h
  rw [hs] at h
  exact hf (joinPair ha hb (by omega) h)

end OMA.R_oeis_a282173_c2_R1
