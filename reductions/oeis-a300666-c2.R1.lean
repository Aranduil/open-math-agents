import OMAStatements.S_oeis_a300666_c2

-- Reduction oeis-a300666-c2.R1
-- Credit: @huynd2210
-- Earlier quartic parametrization and scaling by 16: @perturbedmuffin
-- https://github.com/lefttosolve2/open-math-agents/blob/5015a716ef628d6a2061ac6cb2dae995669c855f/reductions/oeis-a300666.R1.lean
-- The branch obstructions in the A300666-c2 desk notes of
-- @PianothShaveck motivate retaining both kinds of pairs.

/-!
Average two signed divisor sums over all admissible pairs with positive
residual whose odd part m is 1 mod 4 and prime to 3. A triple (x,y,m)
records one pair. Equal shifts from distinct pairs count separately.

The small-divisor sum uses 1 < d < √m and d^8 ≤ m. The complementary
sum uses 1 < d < √m and d^8 > m. If no pair works, the two sums add to
exactly -1 for each retained triple. The bounds below are non-strict,
so the proof also needs the unconditional supply of retained triples.

The first possible negative small divisor is 7. Allow logarithmic loss
by counting powers of 7 up to the eighth-root cutoff. A separate kernel computation handles inputs below 8192.
-/

namespace OMA.R_oeis_a300666_c2_R1
open Finset ArithmeticFunction

/-- Including the divisor 1, the average short sum is at least 1/D. -/
def H1 : Prop :=
  ∀ n : ℕ, 7^8 ≤ n → ¬16 ∣ n →
  ∀ S : Finset (ℕ × ℕ × ℕ), (∀ x y m, (x,y,m) ∈ S ↔
    (IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
    ∃ e : ℕ, x^2+y^2+2^e*m = n) →
    let χ := fun d : ℕ => if d%4 = 1 then (1:ℤ) else if d%4 = 3 then -1 else 0
    let D : ℤ := 1 + (Nat.log (7^8) n : ℤ)
    let A := ∑ p ∈ S, ∑ d ∈ p.2.2.divisors,
      if 1 < d ∧ d^2 < p.2.2 ∧ d^8 ≤ p.2.2 then χ d else 0
    (S.card:ℤ) ≤ D*((S.card:ℤ)+A)

/-- Average complementary sum at least -8/(9D). -/
def H2 : Prop :=
  ∀ n : ℕ, 8192 ≤ n → ¬16 ∣ n →
  ∀ S : Finset (ℕ × ℕ × ℕ), (∀ x y m, (x,y,m) ∈ S ↔
    (IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
    ∃ e : ℕ, x^2+y^2+2^e*m = n) →
    let χ := fun d : ℕ => if d%4 = 1 then (1:ℤ) else if d%4 = 3 then -1 else 0
    let B := ∑ p ∈ S, ∑ d ∈ p.2.2.divisors,
      if 1 < d ∧ d^2 < p.2.2 ∧ p.2.2 < d^8 then χ d else 0
    let D : ℤ := 1 + (Nat.log (7^8) n : ℤ)
    0 ≤ 8*(S.card:ℤ) + 9*D*B

-- Two choices x=t², y=δ t² suffice for an initial residue in each class.
set_option maxHeartbeats 1500000 in
lemma menu (n : ℕ) (hn : ¬16 ∣ n) :
    ∃ δ t : ℕ, δ ≤ 1 ∧ t ≤ 6 ∧
      let r := (n%96+96-((1+δ)*t^4)%96)%96
      (r%12 = 1 ∨ r%12 = 5) ∨ (r%24 = 2 ∨ r%24 = 10) ∨
      (r%48 = 4 ∨ r%48 = 20) ∨ (r%96 = 8 ∨ r%96 = 40) := by
  have tab : ∀ i : Fin 96, ¬16 ∣ i.val →
      ∃ δ : Fin 2, ∃ t : Fin 7,
      let r := (i.val+96-((1+δ.val)*t.val^4)%96)%96
      (r%12 = 1 ∨ r%12 = 5) ∨ (r%24 = 2 ∨ r%24 = 10) ∨
      (r%48 = 4 ∨ r%48 = 20) ∨ (r%96 = 8 ∨ r%96 = 40) := by decide +kernel
  obtain ⟨δ,t,h⟩ := tab ⟨n%96,Nat.mod_lt _ (by decide)⟩
    (by change ¬16 ∣ n%96; omega)
  exact ⟨δ.val,t.val,by omega,by omega,h⟩

lemma grid_rem (n δ t i j : ℕ) (hd : δ ≤ 1)
    (ht : let r := (n%96+96-((1+δ)*t^4)%96)%96
      (r%12 = 1 ∨ r%12 = 5) ∨ (r%24 = 2 ∨ r%24 = 10) ∨
      (r%48 = 4 ∨ r%48 = 20) ∨ (r%96 = 8 ∨ r%96 = 40)) :
    let a := t+96*i
    let b := 96*j
    let y := δ*a^2 + 2*(1+δ)*a*b + 3*b^2
    (a^2)^2+y^2 < n →
    ∃ e m : ℕ, m%4 = 1 ∧ ¬3 ∣ m ∧ (a^2)^2+y^2+2^e*m = n := by
  intro a b y h
  have ha : a ≡ t [MOD 96] := by
    change (t+96*i)%96=t%96
    omega
  have hb : b ≡ 0 [MOD 96] := by
    change (96*j)%96=0%96
    omega
  have hy : y ≡ δ*t^2 [MOD 96] := by
    have hh := (((ha.pow 2).mul_left δ).add (hb.mul_left (2*(1+δ)*a))).add
      ((hb.pow 2).mul_left 3)
    simpa [y] using hh
  have hmod : ((a^2)^2+y^2)%96 = ((1+δ)*t^4)%96 := by
    have rhs : (t^2)^2+(δ*t^2)^2 = (1+δ)*t^4 := by
      interval_cases δ <;> ring
    rw [← rhs]
    exact ((ha.pow 2).pow 2).add (hy.pow 2)
  let s := (a^2)^2+y^2
  have he : (n%96+96-((1+δ)*t^4)%96)%96=(n-s)%96 := by
    change s%96 = _ at hmod
    change s < n at h
    omega
  dsimp only at ht
  rw [he] at ht
  change s < n at h
  rcases ht with h₀ | h₁ | h₂ | h₃
  · exact ⟨0,n-s,by omega,by omega,by change s+1*(n-s)=n; omega⟩
  · exact ⟨1,(n-s)/2,by omega,by omega,by change s+2*((n-s)/2)=n; omega⟩
  · exact ⟨2,(n-s)/4,by omega,by omega,by change s+4*((n-s)/4)=n; omega⟩
  · exact ⟨3,(n-s)/8,by omega,by omega,by change s+8*((n-s)/8)=n; omega⟩

/-- A square grid of distinct admissible first-coordinate pairs.
Only the branch with x square is needed for this lower bound. -/
lemma grid_size (n h : ℕ) (hn : ¬16 ∣ n)
    (hb : ((6+96*h)^2)^2 +
      ((6+96*h)^2 + 4*(6+96*h)*(96*h) + 3*(96*h)^2)^2 < n)
    (S : Finset (ℕ × ℕ × ℕ))
    (hS : ∀ x y m, (x,y,m) ∈ S ↔
      (IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ e : ℕ, x^2+y^2+2^e*m = n) :
    (h+1)^2 ≤ S.card := by
  obtain ⟨δ,t,hd,ht,hr⟩ := menu n hn
  let a := fun i => t+96*i
  let b := fun j : ℕ => 96*j
  let Y := fun i j => δ*(a i)^2 + 2*(1+δ)*a i*b j + 3*(b j)^2
  let f := fun p : ℕ × ℕ => ((a p.1)^2,Y p.1 p.2)
  let P := range (h+1) ×ˢ range (h+1)
  have he : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ hp
    have haa : (a i)^2 = (a i')^2 := congrArg Prod.fst hp
    have hi : i = i' := by
      have ha' : a i = a i' := by nlinarith
      dsimp [a] at ha'
      omega
    subst i'
    have hyy : Y i j = Y i j' := congrArg Prod.snd hp
    have inc : StrictMono (Y i) := by
      intro k l hkl
      have hbl : b k < b l := by dsimp [b]; omega
      unfold Y
      apply Nat.add_lt_add_of_le_of_lt
      · gcongr
      · gcongr
    have hj := inc.injective hyy
    rw [hj]
  have sub : P.image f ⊆ S.image (fun q => (q.1,q.2.1)) := by
    intro z hz
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp hz
    have hh := mem_product.mp hp
    have ai : a i ≤ 6+96*h := by
      have := mem_range.mp hh.1
      unfold a
      omega
    have bj : b j ≤ 96*h := by
      have := mem_range.mp hh.2
      unfold b
      omega
    have yb : Y i j ≤ (6+96*h)^2 + 4*(6+96*h)*(96*h) + 3*(96*h)^2 := by
      have hu : 2*(1+δ) ≤ 4 := by omega
      have hδ : δ*(a i)^2 ≤ (6+96*h)^2 := by
        exact (Nat.mul_le_mul_right _ hd).trans (by rw [one_mul]; gcongr)
      unfold Y
      gcongr
    have hlt : ((a i)^2)^2+(Y i j)^2 < n := by
      apply lt_of_le_of_lt _ hb
      gcongr
    obtain ⟨e,m,hm,h3,eq⟩ := grid_rem n δ t i j hd hr hlt
    refine mem_image.mpr ⟨((a i)^2,Y i j,m),(hS _ _ _).mpr ?_,rfl⟩
    refine ⟨Or.inl ⟨a i,by ring⟩,⟨(1+δ)*a i+3*b j,?_⟩,hm,h3,e,eq⟩
    unfold Y
    interval_cases δ <;> ring
  have hl := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ he] at hl
  simpa [P,sq] using hl

lemma chi_mul (a b : ℕ) :
    let χ := fun d : ℕ => if d%4 = 1 then (1:ℤ) else if d%4 = 3 then -1 else 0
    χ (a*b) = χ a * χ b := by
  let c := fun x : ℕ => if x = 1 then (1:ℤ) else if x = 3 then -1 else 0
  have tab : ∀ i j : Fin 4, c (i.val*j.val%4) = c i.val * c j.val := by
    unfold c
    decide +kernel
  change c (a*b%4) = c (a%4) * c (b%4)
  rw [Nat.mul_mod]
  exact tab ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩

/-- A prime 3 mod 4 with odd valuation cancels the entire divisor sum. -/
lemma cancellation (m : ℕ) (hm : m ≠ 0) (no : ¬∃ z w : ℕ, m = z^2+w^2) :
    (∑ d ∈ m.divisors, if d%4 = 1 then (1:ℤ) else if d%4 = 3 then -1 else 0) = 0 := by
  let χ : ArithmeticFunction ℤ :=
    ⟨fun d : ℕ => if d%4 = 1 then (1:ℤ) else if d%4 = 3 then -1 else 0, by decide⟩
  have hχ : χ.IsMultiplicative := ⟨by rfl,fun {a b} _ => chi_mul a b⟩
  rw [Nat.eq_sq_add_sq_iff] at no
  push Not at no
  obtain ⟨p,hp,h3,hodd⟩ := no
  have hpr := (Nat.mem_primeFactors.mp hp).1
  let : Fact p.Prime := ⟨hpr⟩
  have hd : p^(padicValNat p m) ∣ m := (padicValNat_dvd_iff_le hm).mpr le_rfl
  obtain ⟨r,hr⟩ := hd
  have hcop : Nat.Coprime (p^(padicValNat p m)) r := by
    apply Nat.Coprime.pow_left
    apply hpr.coprime_iff_not_dvd.mpr
    intro h
    apply pow_succ_padicValNat_not_dvd (p := p) hm
    rw [pow_succ]
    exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq hr.symm)
  have hc : χ p = -1 := by
    change (if p%4 = 1 then (1:ℤ) else if p%4 = 3 then -1 else 0) = _
    rw [h3]
    decide
  have z (j : ℕ) : (∑ i ∈ range (j+j+1+1), χ (p^i)) = 0 := by
    have pair (i : ℕ) : χ (p^i) + χ (p^(i+1)) = 0 := by
      have hh : χ (p^i*p) = χ (p^i) * χ p := chi_mul (p^i) p
      rw [pow_succ,hh,hc]
      ring
    induction j with
    | zero => simpa [sum_range_succ] using pair 0
    | succ j ih =>
      rw [show j+1+(j+1)+1+1 = j+j+1+1+1+1 by omega,
        sum_range_succ, sum_range_succ _ (j+j+1+1),ih,zero_add]
      exact pair _
  have hz : (∑ d ∈ (p^(padicValNat p m)).divisors, χ d) = 0 := by
    rw [Nat.sum_divisors_prime_pow hpr]
    obtain ⟨j,hj⟩ := (Nat.not_even_iff_odd.mp hodd)
    rw [hj, two_mul]
    exact z j
  have hmul := (hχ.mul isMultiplicative_zeta.natCast).2 hcop
  rw [coe_mul_zeta_apply,coe_mul_zeta_apply,coe_mul_zeta_apply,hz,zero_mul,← hr] at hmul
  exact hmul

/-- For a failed residual 1 mod 4 the signed excess below the square
root, excluding divisor 1, is exactly minus one. -/
lemma deficit (m : ℕ) (hm : m%4 = 1) (no : ¬∃ z w : ℕ, m = z^2+w^2) :
    (∑ d ∈ m.divisors, if 1 < d ∧ d^2 < m then
       (if d%4 = 1 then (1:ℤ) else if d%4 = 3 then -1 else 0) else 0) = -1 := by
  let χ := fun d : ℕ => if d%4 = 1 then (1:ℤ) else if d%4 = 3 then -1 else 0
  let f := fun d : ℕ => if d^2 < m then χ d else 0
  have hn : m ≠ 0 := by omega
  have hpair (a b : ℕ) (hab : a*b = m) : f a + f b = χ a := by
    have ne : a ≠ b := by
      rintro rfl
      exact no ⟨a,0,by simpa [sq] using hab.symm⟩
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at hab; omega)
    have hb : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hab; omega)
    have hc : χ a * χ b = 1 := by
      have eq : χ (a*b) = χ a * χ b := chi_mul a b
      rw [← eq,hab]
      simp [χ,hm]
    have heq : χ b = χ a := by
      have vals : χ a = 1 ∨ χ a = -1 ∨ χ a = 0 := by
        unfold χ
        split_ifs <;> simp
      rcases vals with e|e|e <;> rw [e] at hc ⊢ <;> omega
    unfold f
    rcases lt_or_gt_of_ne ne with h|h
    · rw [if_pos (show a^2 < m by rw [← hab,sq]; gcongr),
        if_neg (show ¬b^2 < m by rw [← hab,sq]; exact not_lt.mpr (Nat.mul_le_mul_right _ h.le)),
        add_zero]
    rw [if_pos (show b^2 < m by rw [← hab,sq]; gcongr),
      if_neg (show ¬a^2 < m by rw [← hab,sq]; exact not_lt.mpr (Nat.mul_le_mul_left _ h.le)),
      zero_add,heq]
  have hsum : (∑ d ∈ m.divisors, f d) + (∑ d ∈ m.divisors, f d) = 0 := by
    have eq : (∑ d ∈ m.divisors, f d) = ∑ d ∈ m.divisors, f (m/d) :=
      (Nat.sum_divisorsAntidiagonal' (n := m) (fun d _ => f d)).symm.trans
        (Nat.sum_divisorsAntidiagonal (fun d _ => f d)) |>.symm
    conv_lhs => rhs; rw [eq]
    rw [← sum_add_distrib]
    refine Eq.trans ?_ (cancellation m hn no)
    apply sum_congr rfl
    intro d hd
    exact hpair d _ (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1)
  have h1 : 1 < m := by
    have hm1 : m ≠ 1 := by rintro rfl; exact no ⟨1,0,rfl⟩
    omega
  have diff : (∑ d ∈ m.divisors, f d) =
      (∑ d ∈ m.divisors, if 1 < d ∧ d^2 < m then χ d else 0) + 1 := by
    have hone : (∑ d ∈ m.divisors, if d = 1 then (1:ℤ) else 0) = 1 := by
      simp [Nat.mem_divisors,hn]
    conv_rhs => rhs; rw [← hone]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have hp := Nat.pos_of_mem_divisors hd
    by_cases h : d = 1
    · subst d; simp [f,χ,h1]
    simp [f,h,show 1 < d by omega]
  change (∑ d ∈ m.divisors, if 1 < d ∧ d^2 < m then χ d else 0) = -1
  omega

/-- Recover a summand from a set bit of a union of shifted masks. -/
lemma unpack (v n : ℕ) (s : List ℕ)
    (h : (s.foldr (fun a z => (v <<< a) ||| z) 0).testBit n = true) :
    ∃ a ∈ s, ∃ m : ℕ, v.testBit m = true ∧ a+m=n := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    rw [List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft] at h
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨hl,hb⟩|hs
    · exact ⟨a,List.mem_cons_self,n-a,hb,by omega⟩
    obtain ⟨b,hb,m,hm,he⟩ := ih hs
    exact ⟨b,List.mem_cons_of_mem _ hb,m,hm,he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Kernel check of all inputs below 8192. The list stores (x,y,a,b)
with either x or 2y equal to a² and with x+3y=b². Combining a list
of squares with itself constructs the two-square mask. -/
lemma initial (n : ℕ) (hn : n < 8192) :
    ∃ x y z w : ℕ, z ≤ w ∧ (IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧
      x^2+y^2+z^2+w^2=n := by
  let L : List (ℕ × ℕ × ℕ × ℕ) :=
    [(0, 0, 0, 0), (1, 1, 1, 2), (1, 0, 1, 1), (10, 2, 2, 4),
     (1, 5, 1, 4), (4, 0, 2, 2), (9, 9, 3, 6), (3, 2, 2, 3),
     (4, 20, 2, 8), (0, 12, 0, 6), (9, 45, 3, 12), (16, 0, 4, 4),
     (1, 33, 1, 10), (12, 8, 4, 6), (0, 3, 0, 3), (40, 8, 4, 8),
     (49, 5, 7, 8), (4, 64, 2, 14), (16, 16, 4, 8), (4, 4, 2, 4),
     (0, 27, 0, 9), (0, 48, 0, 12), (30, 2, 2, 6), (1, 21, 1, 8),
     (4, 32, 2, 10), (36, 36, 6, 12), (48, 32, 8, 12), (64, 0, 8, 8)]
  have ok : ∀ q ∈ L, (q.1=q.2.2.1^2 ∨ 2*q.2.1=q.2.2.1^2) ∧
      q.1+3*q.2.1=q.2.2.2^2 := by
    unfold L
    decide +kernel
  let A := L.map (fun q => q.1^2 + q.2.1^2)
  let B := (List.range 91).map (fun i => i^2)
  let U := B.foldr (fun a z => ((1:ℕ) <<< a) ||| z) 0
  let V := B.foldr (fun a z => (U <<< a) ||| z) 0
  let W := A.foldr (fun a z => (V <<< a) ||| z) 0
  have full : W % 2^8192 = 2^8192-1 := by
    unfold W A V U B L
    decide +kernel
  have hbit := congrArg (fun t : ℕ => t.testBit n) full
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
    decide_eq_true hn,Bool.true_and] at hbit
  obtain ⟨a,ha,b,hb,hab⟩ := unpack V n A hbit
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
  obtain ⟨z',hz,w',hw,hzw⟩ := unpack U b B hb
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hz
  obtain ⟨v,hv,m,hm,hvm⟩ := unpack 1 w' B hw
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
  have hm0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hm
  obtain ⟨hc,hs⟩ := ok q hq
  have hor : IsSquare q.1 ∨ IsSquare (2*q.2.1) := by
    rcases hc with h|h
    · exact Or.inl ⟨q.2.2.1,by simpa [sq] using h⟩
    exact Or.inr ⟨q.2.2.1,by simpa [sq] using h⟩
  have hp : IsSquare (q.1+3*q.2.1) := ⟨q.2.2.2,by simpa [sq] using hs⟩
  rcases le_total z w with hl|hl
  · exact ⟨q.1,q.2.1,z,w,hl,hor,hp,by omega⟩
  exact ⟨q.1,q.2.1,w,z,hl,hor,hp,by omega⟩

lemma candidates (n : ℕ) :
    ∃ S : Finset (ℕ × ℕ × ℕ), ∀ x y m, (x,y,m) ∈ S ↔
      (IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧ m%4 = 1 ∧ ¬3 ∣ m ∧
      ∃ e : ℕ, x^2+y^2+2^e*m = n := by
  classical
  let P := fun q : ℕ × ℕ × ℕ =>
    (IsSquare q.1 ∨ IsSquare (2*q.2.1)) ∧ IsSquare (q.1+3*q.2.1) ∧
    q.2.2%4 = 1 ∧ ¬3 ∣ q.2.2 ∧ ∃ e : ℕ, q.1^2+q.2.1^2+2^e*q.2.2 = n
  let R := range (n+1)
  refine ⟨(R ×ˢ (R ×ˢ R)).filter P,fun x y m => ?_⟩
  rw [mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,_,_,_,e,he⟩
  have hm := Nat.le_mul_of_pos_left m (show 0 < 2^e by positivity)
  have hx : x ≤ x^2 := Nat.le_self_pow (by decide) _
  have hy : y ≤ y^2 := Nat.le_self_pow (by decide) _
  change x^2+y^2+2^e*m=n at he
  simp only [mem_product,R,mem_range]
  omega

lemma lift_norm (e m : ℕ) (h : ∃ z w : ℕ, m = z^2+w^2) :
    ∃ z w : ℕ, 2^e*m = z^2+w^2 := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    obtain ⟨z,w,he⟩ := ih
    rw [pow_succ',mul_assoc]
    exact Nat.sq_add_sq_mul (show 2=1^2+1^2 by decide) he

lemma early (m : ℕ) (hm : m < 7^8) (h3 : ¬3 ∣ m) :
    let χ := fun d : ℕ => if d%4 = 1 then (1:ℤ) else if d%4 = 3 then -1 else 0
    0 ≤ ∑ d ∈ m.divisors, if 1 < d ∧ d^2 < m ∧ d^8 ≤ m then χ d else 0 := by
  intro χ
  apply sum_nonneg
  intro d hd
  split
  next h =>
    have lt : d < 7 := by
      by_contra! hge
      exact hm.not_ge ((Nat.pow_le_pow_left hge 8).trans h.2.2)
    have hne : d ≠ 3 := by
      rintro rfl
      exact h3 (Nat.mem_divisors.mp hd).1
    unfold χ
    split_ifs <;> omega
  next => exact le_rfl

lemma average (ha : H1) (hb : H2) (n : ℕ) (hn : 8192 ≤ n) (h16 : ¬16 ∣ n) :
    ∃ x y z w : ℕ, z ≤ w ∧ (IsSquare x ∨ IsSquare (2*y)) ∧ IsSquare (x+3*y) ∧
      x^2+y^2+z^2+w^2=n := by
  obtain ⟨S,hS⟩ := candidates n
  have hs : 1 ≤ S.card := grid_size n 0 h16 (by norm_num; omega) S hS
  let χ := fun d : ℕ => if d%4 = 1 then (1:ℤ) else if d%4 = 3 then -1 else 0
  let small := fun m : ℕ => ∑ d ∈ m.divisors,
    if 1 < d ∧ d^2 < m ∧ d^8 ≤ m then χ d else 0
  let large := fun m : ℕ => ∑ d ∈ m.divisors,
    if 1 < d ∧ d^2 < m ∧ m < d^8 then χ d else 0
  let A := ∑ p ∈ S, small p.2.2
  let B := ∑ p ∈ S, large p.2.2
  by_contra fail
  have eq : A+B = -(S.card:ℤ) := by
    unfold A B
    rw [← sum_add_distrib]
    have neg : (∑ _p ∈ S, (-1:ℤ)) = -(S.card:ℤ) := by simp
    refine Eq.trans ?_ neg
    apply sum_congr rfl
    rintro ⟨x,y,m⟩ hp
    obtain ⟨hc,hl,hm,_,e,he⟩ := (hS x y m).mp hp
    have no : ¬∃ z w : ℕ, m = z^2+w^2 := by
      intro h
      obtain ⟨z,w,hzw⟩ := lift_norm e m h
      rcases le_total z w with hle|hle
      · exact fail ⟨x,y,z,w,hle,hc,hl,by omega⟩
      exact fail ⟨x,y,w,z,hle,hc,hl,by omega⟩
    change small m + large m = -1
    unfold small large
    rw [← sum_add_distrib]
    refine Eq.trans ?_ (deficit m hm no)
    apply sum_congr rfl
    intro d hd
    change (if 1 < d ∧ d^2 < m ∧ d^8 ≤ m then χ d else 0) +
      (if 1 < d ∧ d^2 < m ∧ m < d^8 then χ d else 0) =
      (if 1 < d ∧ d^2 < m then χ d else 0)
    split_ifs <;> omega
  let D : ℤ := 1 + (Nat.log (7^8) n : ℤ)
  have hl : 0 ≤ 8*(S.card:ℤ)+9*D*B := hb n hn h16 S hS
  have hlow : (S.card:ℤ) ≤ D*((S.card:ℤ)+A) := by
    by_cases hlt : n < 7^8
    · have hpos : 0 ≤ A := by
        unfold A
        apply sum_nonneg
        rintro ⟨x,y,m⟩ hp
        obtain ⟨_,_,_,h3,e,he⟩ := (hS x y m).mp hp
        have := Nat.le_mul_of_pos_left m (show 0 < 2^e by positivity)
        exact early m (by omega) h3
      have hD : 1 ≤ D := by unfold D; omega
      exact (show (S.card:ℤ) ≤ (S.card:ℤ)+A by omega).trans
        (le_mul_of_one_le_left (by omega) hD)
    exact ha n (by omega) h16 S hS
  have hex : D*((S.card:ℤ)+A) = -(D*B) := by
    rw [show (S.card:ℤ)+A = -B by omega,mul_neg]
  rw [hex] at hlow
  rw [mul_assoc (9:ℤ)] at hl
  omega

lemma scaling (a : ℕ) (ha : IsSquare a) : IsSquare (4*a) :=
  (show IsSquare (4:ℕ) from ⟨2,rfl⟩).mul ha

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300666_c2.main := by
  intro ha hb n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 8192
    · exact initial n h
    by_cases h16 : 16 ∣ n
    · obtain ⟨m,rfl⟩ := h16
      obtain ⟨x,y,z,w,hzw,hc,hl,he⟩ := ih m (by omega)
      refine ⟨4*x,4*y,4*z,4*w,by omega,?_,?_,?_⟩
      · rcases hc with h1|h2
        · exact Or.inl (scaling _ h1)
        right
        convert scaling _ h2 using 1
        ring
      · convert scaling _ hl using 1
        ring
      · rw [← he]
        ring
    exact average ha hb n (by omega) h16

end OMA.R_oeis_a300666_c2_R1
