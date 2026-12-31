import OMAStatements.S_mo_446574

-- Reduction mo-446574.R2 of Szemerédi’s theorem in really dense sets
-- Credit: @minimumnz
/-!
# Two hits on average, with exact rounding

Source: Zach Hunter, https://mathoverflow.net/questions/446574
A blocker meets every k-term progression with nonzero difference. The
terms need not be distinct. Theorem ProgressionBlock.twice gives
(k+1)|B| ≥ 2N for every blocker in Z/N, for all 1 ≤ k < N.

* For a prime divisor p > k, restrict to order-p cosets. Use Shakan's
  polynomial argument (https://arxiv.org/abs/2004.14828, Theorem 1).
  See also the LTS proof of Green32.green_32.variants.sh20_general
  (https://github.com/lefttosolve2/open-math-agents/blob/72764806f283f491752f69a57ab088858493e7f5/proofs/Green32.green_32.variants.sh20_general.lean).
  Here a coefficient interpolation proof retains the integer bound directly.
* For p ≤ k vary both the starting point and the step by the order-p
  subgroup. This gives a blocking family in the affine plane, with
  multiplicities. Vertical lines are hit because each coset meets B.
  The Jamison and Brouwer–Schrijver bound of 2p−1 supplies the estimate
  on every such family. See https://ir.cwi.nl/pub/9858/9858D.pdf.
* The prime-coset observation also appears in the work of @yuka30240
  (LTS board #2479474, factor 1.501). The exact estimate above implies
  every fixed factor below 2 for large k with just N > k.

The factor 10 remains open. The two cases below only ask for enlarging
an existing gap of length k−1. We minimize length, modulus, then size.
The density bound shows that the length shrinks by at most a factor of
five up to rounding. The prime case normalizes the gap. In the composite
case prime factors and total size are restricted, together with the
pointwise constraints on every prime subgroup.
-/

namespace OMA.R_mo_446574_R2

open Polynomial Finset
namespace ProgressionBlock
variable {p : ℕ} [Fact p.Prime]

lemma roots_degree {F ι : Type} [Field F] (s : Finset ι) (f : ι → F) :
    (∏ i ∈ s, (X - C (f i))).natDegree = s.card := by
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

/-- The coefficient at degree r of the product of T - aᵢ - u bᵢ,
as a polynomial in u. Its extremal coefficient comes from the slopes. -/
lemma pencil {F ι : Type} [Field F] (s : Finset ι) (a b : ι → F) (r : ℕ) :
    ∃ P : F[X], P.natDegree ≤ s.card-r ∧
      (∀ u, P.eval u = (∏ i ∈ s, (X - C (a i + u*b i))).coeff r) ∧
      (r ≤ s.card → P.coeff (s.card-r) = (∏ i ∈ s, (X - C (b i))).coeff r) ∧
      (s.card < r → P = 0) := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => exact ⟨1, by simp⟩
    | succ r => exact ⟨0, by simp [coeff_one]⟩
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx]
    by_cases big : s.card + 1 < r
    · refine ⟨0, by simp, ?_, by omega, fun _ => rfl⟩
      intro u
      rw [eval_zero]
      exact (coeff_eq_zero_of_natDegree_lt
        (by rw [roots_degree, card_insert_of_notMem hx]; exact big)).symm
    obtain ⟨P,hP,eP,tP,zP⟩ := ih r
    let Q := P * C (a x) + (P * X) * C (b x)
    have eq (u : F) : Q.eval u = P.eval u * (a x + u*b x) := by
      simp only [Q,eval_add,eval_mul,eval_C,eval_X]
      ring
    have qdeg : Q.natDegree ≤ s.card + 1 - r := by
      by_cases le : r ≤ s.card
      · apply (natDegree_add_le _ _).trans
        apply max_le
        · exact (natDegree_mul_C_le _ _).trans (by omega)
        · apply (natDegree_mul_C_le _ _).trans
          apply natDegree_mul_le.trans
          rw [natDegree_X]
          omega
      · simp [Q,zP (by omega)]
    have qt : Q.coeff (s.card + 1 - r) = (∏ i ∈ s, (X - C (b i))).coeff r * b x := by
      by_cases le : r ≤ s.card
      · unfold Q
        rw [show s.card + 1 - r = (s.card-r)+1 by omega, coeff_add,
          coeff_mul_C,coeff_mul_C,coeff_mul_X,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < s.card-r+1),
          zero_mul,zero_add,tP le]
      · rw [@coeff_eq_zero_of_natDegree_lt _ _ (∏ i ∈ s, (X - C (b i))) r (by rw [roots_degree];omega :
            (∏ i ∈ s, (X - C (b i))).natDegree < r)]
        simp [Q,zP (by omega)]
    cases r with
    | zero =>
      refine ⟨-Q,by simpa using qdeg,?_,?_,by omega⟩
      · intro u
        rw [eval_neg,eq,eP,prod_insert hx,sub_mul,mul_comm X,coeff_sub,coeff_mul_X_zero,
          mul_comm (C _),coeff_mul_C,zero_sub]
      · intro _
        rw [coeff_neg,qt,prod_insert hx,sub_mul,mul_comm X,coeff_sub,coeff_mul_X_zero,
          mul_comm (C _),coeff_mul_C,zero_sub]
    | succ r =>
      obtain ⟨U,hU,eU,tU,_⟩ := ih r
      refine ⟨U-Q,(natDegree_sub_le _ _).trans (max_le (by omega) qdeg),?_,?_,by omega⟩
      · intro u
        rw [eval_sub,eq,eP,eU,prod_insert hx,sub_mul,coeff_sub,coeff_X_mul,
          mul_comm (C _),coeff_mul_C]
      · intro _
        rw [coeff_sub,qt,Nat.add_sub_add_right,tU (by omega),prod_insert hx,sub_mul,
          coeff_sub,coeff_X_mul,mul_comm (C _),coeff_mul_C]

lemma field_coeff {ι : Type} (s : Finset ι) (f : ι → ZMod p)
    (cover : ∀ t, ∃ i ∈ s, f i = t) :
    p ≤ s.card ∧ ∀ r : ℕ, s.card-p < r → r < p →
      (∏ i ∈ s, (X - C (f i))).coeff r = if r = s.card-p+1 then -1 else 0 := by
  let P := ∏ i ∈ s, (X - C (f i))
  let D := (X ^ p - X : (ZMod p)[X])
  have hp := (Fact.out : Nat.Prime p).one_lt
  have degD : D.natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq _ hp
  have mD : D.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp)
  have d1 : D ≠ 1 := by intro e; rw [e,natDegree_one] at degD;omega
  have mP : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have degP : P.natDegree = s.card := roots_degree _ f
  have rem : P %ₘ D = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
    · intro t
      obtain ⟨i,hi,rfl⟩ := cover t
      have e := congrArg (eval (f i)) (modByMonic_add_div P D)
      have z : D.eval (f i) = 0 := by
        simp only [D,eval_sub,eval_pow,eval_X,sub_eq_zero]
        simpa only [ZMod.card] using FiniteField.pow_card (f i)
      have v : P.eval (f i) = 0 := by
        rw [show P = _ from rfl, eval_prod]
        exact prod_eq_zero hi (by simp)
      rw [eval_add,eval_mul,z,zero_mul,add_zero,v] at e
      exact e
    · rw [ZMod.card]
      exact (natDegree_modByMonic_lt P mD d1).trans_eq degD
  let g := P /ₘ D
  have eq : D * g = P := by simpa only [rem,zero_add] using modByMonic_add_div P D
  have mg := mD.of_mul_monic_left (show (D*g).Monic by rw [eq];exact mP)
  have dg : g.natDegree = s.card-p := by rw [show g = _ from rfl, natDegree_divByMonic P mD,degP,degD]
  have d := congrArg natDegree eq
  rw [natDegree_mul mD.ne_zero mg.ne_zero,degD,dg,degP] at d
  refine ⟨by omega,?_⟩
  rintro (_|r) hr lt
  · omega
  change P.coeff (r+1) = _
  rw [← eq,show D = X ^ p - X from rfl,sub_mul,coeff_sub,coeff_X_pow_mul',if_neg (by omega),
    coeff_X_mul,zero_sub]
  split
  · rw [show r = g.natDegree by omega,mg.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < r),neg_zero]


/-- The affine-plane blocking bound of Jamison and Brouwer–Schrijver,
allowing repeated points. The top coefficient in the varying slope must
be both zero and minus one if the list is too short. -/
lemma affine {ι : Type} (s : Finset ι) (a b : ι → ZMod p)
    (vertical : ∀ t, ∃ i ∈ s, b i = t)
    (lines : ∀ u t, ∃ i ∈ s, a i + u*b i = t) :
    2*p ≤ s.card + 1 := by
  by_contra! small
  obtain ⟨low,top⟩ := field_coeff s b vertical
  have hp := (Fact.out : Nat.Prime p).one_lt
  let r := s.card-p+1
  have rl : s.card-p < r := by unfold r;omega
  have ru : r < p := by unfold r;omega
  have er : s.card-r = p-1 := by unfold r;omega
  obtain ⟨P,deg,ev,topP,_⟩ := pencil s a b r
  have z : P + 1 = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
    · intro u
      rw [eval_add,id_eq,ev,(field_coeff s _ (lines u)).2 r rl ru,if_pos rfl,
        eval_one,neg_add_cancel]
    · rw [ZMod.card]
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      rw [natDegree_one]
      omega
  have t := topP (by omega)
  rw [top r rl ru,if_pos rfl,eq_neg_of_add_eq_zero_left z,coeff_neg,
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_one];omega : (1 : (ZMod p)[X]).natDegree < s.card-r)] at t
  exact one_ne_zero (neg_injective t).symm

/-- If only nonzero slopes are required, the middle coefficients vanish. -/
lemma missing {ι : Type} (s : Finset ι) (a b : ι → ZMod p)
    (lines : ∀ u : ZMod p, u ≠ 0 → ∀ t, ∃ i ∈ s, a i + u*b i = t) :
    p ≤ s.card ∧ ∀ r : ℕ, s.card-p+1 < r → r < p →
      (∏ i ∈ s, (X - C (a i))).coeff r = 0 := by
  have low := (field_coeff s _ (lines 1 one_ne_zero)).1
  refine ⟨low,?_⟩
  intro r rl ru
  obtain ⟨P,deg,ev,_,_⟩ := pencil s a b r
  have z : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (univ.erase 0)
    · intro u hu
      rw [ev,(field_coeff s _ (lines u (mem_erase.mp hu).1)).2 r (by omega) ru,if_neg (by omega)]
    · rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
      omega
  simpa only [z,eval_zero,zero_mul,add_zero] using (ev 0).symm
end ProgressionBlock

open Polynomial Finset
namespace ProgressionBlock
variable {p : ℕ} [Fact p.Prime]

/-- Cancel the common factors one copy at a time. This avoids any
division by factorials or any assumption on the degree of g. -/
lemma cancel_power (Q g : (ZMod p)[X]) (nz : Q ≠ 0) (sep : Q.Separable)
    (k : ℕ) (kp : k < p)
    (h : C (k : ZMod p) * derivative Q * g = Q * derivative g) : Q^k ∣ g := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    have z : ((k+1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) kp
    have dvd : Q ∣ derivative Q * g := by
      have eq : derivative Q * g = C (((k+1 : ℕ) : ZMod p)⁻¹) * (Q*derivative g) := by
        rw [← h,← mul_assoc,← mul_assoc,← C_mul,inv_mul_cancel₀ z,map_one,one_mul]
      rw [eq]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have cop : IsCoprime Q (derivative Q) := sep
    obtain ⟨q,rfl⟩ := cop.dvd_of_dvd_mul_left dvd
    rw [derivative_mul] at h
    have e : C (k : ZMod p) * derivative Q * q = Q * derivative q := by
      apply mul_left_cancel₀ nz
      rw [Nat.cast_add,Nat.cast_one,map_add,map_one] at h
      linear_combination h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih q (by omega) e)

lemma small_deriv (g : (ZMod p)[X]) (d : ℕ) (le : g.natDegree ≤ d) :
    derivative g = 0 ∨ (derivative g).natDegree < d := by
  by_cases z : g.natDegree = 0
  · left
    exact derivative_of_natDegree_zero z
  · exact Or.inr (lt_of_lt_of_le (natDegree_derivative_lt z) le)

/-- A form of Shakan's Wronskian argument. The integer estimate uses
the unequal degree bounds on g and h, retaining the last unit. -/
lemma power_bound (Q : (ZMod p)[X]) (nz : Q ≠ 0) (sep : Q.Separable)
    {k : ℕ} (kp : k < p) (low : p ≤ k*Q.natDegree)
    (gap : ∀ r : ℕ, k*Q.natDegree-p+1 < r → r < p → (Q^k).coeff r = 0) :
    2*p ≤ k*Q.natDegree + Q.natDegree := by
  let f := Q^k
  let g := f /ₘ X^p
  let h := f %ₘ X^p
  let d := k*Q.natDegree - p
  have hp := (Fact.out : Nat.Prime p).pos
  have f0 : f ≠ 0 := pow_ne_zero _ nz
  have df : f.natDegree = k*Q.natDegree := natDegree_pow Q k
  have e : h + X^p*g = f := modByMonic_add_div f _
  have dg : g.natDegree = d := by
    unfold g d
    rw [natDegree_divByMonic _ (monic_X_pow _),natDegree_X_pow,df]
  have lh : h.natDegree < p := by
    have z : (X^p : (ZMod p)[X]) ≠ 1 := by
      intro he
      have h1 := congrArg natDegree he
      rw [natDegree_X_pow,natDegree_one] at h1
      omega
    exact (natDegree_modByMonic_lt f (monic_X_pow _) z).trans_eq (natDegree_X_pow p)
  have dh : h.natDegree ≤ d+1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro r hr
    by_cases lt : r < p
    · have c := congrArg (fun P => P.coeff r) e
      rw [coeff_add,coeff_X_pow_mul',if_neg (by omega),add_zero] at c
      exact c.trans (gap r hr lt)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have g0 : g ≠ 0 := by
    intro z
    rw [z,mul_zero,add_zero] at e
    rw [e,df] at lh
    omega
  have positive : 0 < k := by
    by_contra! bad
    rw [show k = 0 by omega,zero_mul] at low
    omega
  have split := Nat.sub_add_cancel positive
  have W : derivative h * g - h * derivative g =
      Q^(k-1) * (C (k : ZMod p) * derivative Q * g - Q * derivative g) := by
    have fd : derivative f = derivative h + X^p * derivative g := by
      rw [← e,map_add,derivative_mul,derivative_pow]
      simp
    have t : derivative h * g - h * derivative g = derivative f * g - f * derivative g := by
      rw [fd,←e]
      ring
    rw [t]
    unfold f
    rw [derivative_pow]
    conv_lhs => rhs; lhs; rw [← split, pow_succ]
    ring
  have w0 : derivative h * g - h * derivative g ≠ 0 := by
    rw [W]
    refine mul_ne_zero (pow_ne_zero _ nz) (sub_ne_zero.mpr ?_)
    intro z
    have l := natDegree_le_of_dvd (cancel_power Q g nz sep k kp z) g0
    rw [natDegree_pow,dg] at l
    unfold d at l
    omega
  have up : (derivative h * g - h * derivative g).natDegree ≤ d+d := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      exact Nat.add_le_add (by have := natDegree_derivative_le h;omega) dg.le
    · rcases small_deriv g d dg.le with z|z
      · simp [z]
      · exact natDegree_mul_le.trans (by omega)
  have l := natDegree_le_of_dvd (show Q^(k-1) ∣ derivative h * g - h * derivative g from
    ⟨_, W⟩) w0
  rw [natDegree_pow] at l
  have t : k*Q.natDegree = (k-1)*Q.natDegree + Q.natDegree := by
    simpa [Nat.add_mul] using congrArg (fun m => m*Q.natDegree) split.symm
  unfold d at up
  omega

/-- The prime order bound. The hypothesis tests all differences except zero. -/
lemma prime_bound (B : Finset (ZMod p)) {k : ℕ} (kp : k < p)
    (blocker : ∀ x d : ZMod p, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ B) :
    2*p ≤ (k+1)*B.card := by
  let Q := ∏ a ∈ B, (X - C a)
  let s := B ×ˢ range k
  let a := fun i : ZMod p × ℕ => i.1
  let b := fun i : ZMod p × ℕ => -(i.2 : ZMod p)
  have m := missing s a b (by
    intro u nu t
    obtain ⟨j,hj,h⟩ := blocker t u nu
    refine ⟨(t+j*u,j),mem_product.mpr ⟨h,mem_range.mpr hj⟩,?_⟩
    dsimp [a,b];ring)
  have dQ : Q.natDegree = B.card := roots_degree B id
  have nz : Q ≠ 0 := (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero
  have sep : Q.Separable := separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ e => e
  have card : s.card = k*Q.natDegree := by rw [dQ,mul_comm];simp [s]
  have prod : (∏ i ∈ s, (X - C (a i))) = Q^k := by
    simp only [s,a,prod_product,prod_const,card_range]
    exact (prod_pow B k (fun a => X - C a))
  rw [card,prod] at m
  rw [Nat.add_mul,one_mul,←dQ]
  exact power_bound Q nz sep kp m.1 m.2

end ProgressionBlock

open Finset
namespace ProgressionBlock
variable {N m p k : ℕ}

lemma subgroup [NeZero N] (h : m ∣ N) :
    ∃ φ : ZMod m →+ ZMod N, Function.Injective φ := by
  obtain ⟨q,hq⟩ := h
  have q0 : (q : ℤ) ≠ 0 := by
    have : q ≠ 0 := by rintro rfl;rw [mul_zero] at hq; exact NeZero.ne N hq
    exact_mod_cast this
  let f : ℤ →+ ZMod N := (AddMonoidHom.mulRight (q : ZMod N)).comp (Int.castAddHom _)
  have z : f m = 0 := by
    change (((m : ℤ) : ZMod N) * (q : ZMod N)) = 0
    rw [Int.cast_natCast,← Nat.cast_mul,← hq]
    exact ZMod.natCast_self N
  refine ⟨ZMod.lift m ⟨f,z⟩,(ZMod.lift_injective m).mpr ?_⟩
  intro t ht
  change (t : ZMod N) * (q : ZMod N) = 0 at ht
  have ht' : (((t * (q : ℤ)) : ℤ) : ZMod N) = 0 := by simpa using ht
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,hq,Nat.cast_mul] at ht'
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (mul_dvd_mul_iff_right q0).mp ht'

lemma many_translates [NeZero N] {ι : Type} (B : Finset (ZMod N)) (s : Finset ι) (f : ι → ZMod N) :
    (∑ x : ZMod N, (s.filter fun i => x + f i ∈ B).card) = s.card * B.card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro i _
  have e := Equiv.sum_comp (Equiv.addRight (f i)) (fun y => if y ∈ B then 1 else (0:ℕ))
  refine e.trans ?_
  rw [sum_boole];simp

lemma fibre (B : Finset (ZMod N))
    (blocker : ∀ x d : ZMod N, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ B)
    (φ : ZMod m →+ ZMod N) (inj : Function.Injective φ) (x : ZMod N) :
    ∀ y u : ZMod m, u ≠ 0 → ∃ j : ℕ, j < k ∧ x + φ (y + j*u) ∈ B := by
  intro y u hu
  have nu : φ u ≠ 0 := fun e => hu (inj (e.trans (map_zero φ).symm))
  obtain ⟨j,hj,b⟩ := blocker (x + φ y) (φ u) nu
  refine ⟨j,hj,?_⟩
  rw [map_add,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,← add_assoc]
  exact b

lemma fibre_nonempty [Fact p.Prime] (B : Finset (ZMod N))
    (blocker : ∀ x d : ZMod N, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ B)
    (φ : ZMod p →+ ZMod N) (inj : Function.Injective φ) (x : ZMod N) :
    ∃ y, x + φ y ∈ B := by
  obtain ⟨j,_,b⟩ := fibre B blocker φ inj x 0 1 one_ne_zero
  exact ⟨_,b⟩

/-- Lift an arithmetic progression from the quotient by a subgroup
of prime order. Varying start and step supplies all nonvertical lines.
Every vertical is met because each entire fibre already meets B. -/
lemma lift_bound [Fact p.Prime] (B : Finset (ZMod N))
    (blocker : ∀ x d : ZMod N, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ B)
    (φ : ZMod p →+ ZMod N) (inj : Function.Injective φ)
    (small : p ≤ k) (x d : ZMod N) (outside : ∀ u, d ≠ φ u) :
    2*p ≤ (((range k) ×ˢ (univ : Finset (ZMod p))).filter fun i =>
      x + (i.1*d + φ i.2) ∈ B).card + 1 := by
  apply affine _ (fun i => i.2) (fun i => (i.1 : ZMod p))
  · intro t
    obtain ⟨y,hy⟩ := fibre_nonempty B blocker φ inj (x + t.val*d)
    refine ⟨(t.val,y),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr
      (t.val_lt.trans_le small),mem_univ _⟩,?_⟩,ZMod.natCast_zmod_val t⟩
    simpa only [add_assoc] using hy
  · intro u t
    obtain ⟨j,hj,b⟩ := blocker (x + φ t) (d - φ u) (sub_ne_zero.mpr (outside u))
    refine ⟨(j,t-u*j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hj,mem_univ _⟩,?_⟩,
      sub_add_cancel _ _⟩
    change x + (j*d + φ (t-u*j)) ∈ B
    have L := map_nsmul φ j u
    simp only [nsmul_eq_mul] at L
    rw [map_sub,mul_comm u,L]
    convert b using 1
    ring

lemma sparse_translate [NeZero N] {ι : Type} (B : Finset (ZMod N)) (s : Finset ι)
    (f : ι → ZMod N) :
    ∃ x : ZMod N, N*(s.filter fun i => x + f i ∈ B).card ≤ s.card * B.card := by
  classical
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le
    (f:=fun x => N*(s.filter fun i => x + f i ∈ B).card)
    (g:=fun _ => s.card * B.card) univ_nonempty
    (by rw [← mul_sum,many_translates,sum_const,card_univ,ZMod.card,smul_eq_mul])
  exact ⟨x,hx⟩

/-- Restriction to some coset of a subgroup does not increase the density. -/
lemma descend [NeZero N] [NeZero m] (B : Finset (ZMod N))
    (blocker : ∀ x d : ZMod N, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ B)
    (div : m ∣ N) :
    ∃ A : Finset (ZMod m), N*A.card ≤ m*B.card ∧
      ∀ x d : ZMod m, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ A := by
  obtain ⟨φ,inj⟩ := subgroup div
  obtain ⟨x,hx⟩ := sparse_translate B univ φ
  rw [card_univ,ZMod.card] at hx
  refine ⟨_,hx,?_⟩
  intro y d hd
  obtain ⟨i,hi,hb⟩ := fibre B blocker φ inj x y d hd
  exact ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hb⟩⟩

lemma short_stats [NeZero N] [Fact p.Prime] (B : Finset (ZMod N))
    (blocker : ∀ x d : ZMod N, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ B)
    (div : p ∣ N) (small : p ≤ k) (lt : k < N) :
    N ≤ p*B.card ∧ (2*p-1)*N ≤ k*p*B.card := by
  obtain ⟨φ,inj⟩ := subgroup div
  obtain ⟨v,hv⟩ := sparse_translate B univ φ
  rw [card_univ,ZMod.card] at hv
  have first : N ≤ p*B.card := by
    obtain ⟨y,hy⟩ := fibre_nonempty B blocker φ inj v
    have e : 1 ≤ (univ.filter fun i => v + φ i ∈ B).card :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
    exact le_trans (Nat.le_mul_of_pos_right _ e) hv
  have outside : ∀ u, (1 : ZMod N) ≠ φ u := by
    intro u eq
    have e := map_nsmul φ p u
    rw [← eq,Nat.smul_one_eq_cast,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero] at e
    exact Nat.not_dvd_of_pos_of_lt (Fact.out : p.Prime).pos (by omega)
      ((ZMod.natCast_eq_zero_iff _ _).mp e.symm)
  obtain ⟨x,hx⟩ := sparse_translate B (range k ×ˢ (univ : Finset (ZMod p)))
    (fun i => i.1*(1 : ZMod N) + φ i.2)
  rw [card_product,card_range,card_univ,ZMod.card] at hx
  have l := lift_bound B blocker φ inj small x 1 outside
  refine ⟨first,?_⟩
  rw [mul_comm _ N]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr l)) hx


/-- A finite version of the factor-two bound, with sharp rounding.
All nonzero steps count, including steps of order less than k. -/
theorem twice (B : Finset (ZMod N)) (pos : 0 < k) (lt : k < N)
    (blocker : ∀ x d : ZMod N, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ B) :
    2*N ≤ (k+1)*B.card := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd (show N ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp⟩
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  rcases le_or_gt p k with small|large
  · obtain ⟨u,v⟩ := short_stats B blocker div small lt
    have e := Nat.add_le_add v u
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by have := hp.pos;omega)] at e
    convert e using 1 <;> ring
  · obtain ⟨A,a,b⟩ := descend B blocker div
    have t := prime_bound A large b
    calc
      _ = N*(2*p) := by ring
      _ ≤ N*((k+1)*A.card) := Nat.mul_le_mul_left _ t
      _ = (k+1)*(N*A.card) := by ring
      _ ≤ (k+1)*(p*B.card) := Nat.mul_le_mul_left _ a
      _ = _ := by ring
end ProgressionBlock

open Finset
namespace ProgressionBlock
variable {N p k L : ℕ}

/-- Among blockers under a size cutoff, a smallest one gives each
element a private progression. -/
lemma trim (B : Finset (ZMod N))
    (hit : ∀ x d : ZMod N, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ B) :
    ∃ A : Finset (ZMod N), A.card ≤ B.card ∧
      (∀ x d : ZMod N, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ A) ∧
      ∀ b ∈ A, ∃ x d : ZMod N, d ≠ 0 ∧ ∀ j : ℕ, j < k → x + j*d ∈ A → x + j*d = b := by
  classical
  let P := fun i : ℕ => ∃ A : Finset (ZMod N), A.card = i ∧
    ∀ x d : ZMod N, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ A
  have ex : ∃ i, P i := ⟨B.card,B,rfl,hit⟩
  obtain ⟨A,a,h⟩ := Nat.find_spec ex
  refine ⟨A,a.trans_le (Nat.find_min' ex ⟨B,rfl,hit⟩),h,?_⟩
  intro b hb
  by_contra! bad
  apply Nat.find_min ex ((card_erase_lt_of_mem hb).trans_eq a)
  refine ⟨A.erase b,rfl,?_⟩
  intro x d hd
  obtain ⟨i,hi,mem,ne⟩ := bad x d hd
  exact ⟨i,hi,mem_erase.mpr ⟨ne,mem⟩⟩

/-- Empty stretches in prime order can be normalized to 1,...,k-1.
If length k is blocked, both endpoints 0,k are then forced. -/
lemma normalize [Fact p.Prime] (B : Finset (ZMod p)) (hk : 1 < k)
    (hit : ∀ x d : ZMod p, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ B)
    (gap : ∃ x d : ZMod p, d ≠ 0 ∧ ∀ j : ℕ, j < k-1 → x + j*d ∉ B)
    (priv : ∀ b ∈ B, ∃ x d : ZMod p, d ≠ 0 ∧ ∀ j : ℕ, j < k → x + j*d ∈ B → x + j*d = b) :
    ∃ A : Finset (ZMod p), A.card = B.card ∧ 0 ∈ A ∧ (k : ZMod p) ∈ A ∧
      (∀ i : ℕ, 0 < i → i < k → (i : ZMod p) ∉ A) ∧
      (∀ a ∈ A, ∃ y u : ZMod p, u ≠ 0 ∧ ∀ j : ℕ, j < k → y + j*u ∈ A → y + j*u = a) ∧
      ∀ x d : ZMod p, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ A := by
  classical
  obtain ⟨x,d,hd,hg⟩ := gap
  let e := (Equiv.mulRight₀ d hd).trans (Equiv.addLeft (x-d))
  let A := B.map e.symm.toEmbedding
  have mem (a : ZMod p) : a ∈ A ↔ (x-d)+a*d ∈ B := by
    change a ∈ B.map e.symm.toEmbedding ↔ e a ∈ B
    exact mem_map_equiv
  have cover : ∀ y u : ZMod p, u ≠ 0 → ∃ j : ℕ, j < k ∧ y + j*u ∈ A := by
    intro y u hu
    obtain ⟨j,hj,hb⟩ := hit ((x-d)+y*d) (u*d) (mul_ne_zero hu hd)
    refine ⟨j,hj,(mem _).mpr ?_⟩
    convert hb using 1
    ring
  have miss (i : ℕ) (hi : 0 < i) (lt : i < k) : (i : ZMod p) ∉ A := by
    rw [mem]
    convert hg (i-1) (by omega) using 2
    rw [Nat.cast_sub hi,Nat.cast_one]
    ring
  refine ⟨A,card_map _,?_,?_,miss,?_,cover⟩
  · obtain ⟨j,hj,h⟩ := cover 0 1 one_ne_zero
    simp only [mul_one,zero_add] at h
    by_cases pos : 0 < j
    · exact (miss j pos hj h).elim
    · simpa [show j = 0 by omega] using h
  · obtain ⟨j,hj,h⟩ := cover 1 1 one_ne_zero
    rw [mul_one,add_comm,←Nat.cast_succ] at h
    by_cases lt : j+1 < k
    · exact (miss _ (by omega) lt h).elim
    · rwa [show j.succ=k by omega] at h
  · intro a ha
    obtain ⟨v,w,nw,f⟩ := priv _ ((mem a).mp ha)
    obtain ⟨y,vy⟩ := e.surjective v
    obtain ⟨u,wu⟩ := (Equiv.mulRight₀ d hd).surjective w
    change x-d+y*d=v at vy
    change u*d=w at wu
    refine ⟨y,u,fun z => nw (by rw [←wu,z,zero_mul]),?_⟩
    intro j hj m
    have eq : x-d+(y+j*u)*d=v+j*w := by rw [←vy,←wu];ring
    apply e.injective
    change x-d+(y+j*u)*d=x-d+a*d
    rw [eq]
    exact f j hj (eq ▸ (mem _).mp m)

/-- A hypothetical counterexample can be made tight in three ways.
First minimize the blocked length while keeping the original density
cutoff, then minimize the modulus and finally the cardinality. -/
lemma tight {r s : ℕ} (rpos : 0 < r) (rs : r ≤ s) (minL : 10 < L)
    (big : 5*(L+1) ≤ k) (size : k^s < N) (B : Finset (ZMod N))
    (small : k*B.card < 10*N)
    (hit : ∀ x d : ZMod N, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ B) :
    ∃ t n : ℕ, L ≤ t ∧ t^r < n ∧ (n.Prime ∨ t^s < n) ∧
      (∀ m, m ∣ n → m < n → m ≤ t^s ∧ (m.Prime → m ≤ t^r)) ∧
      ∃ A : Finset (ZMod n), 2*n ≤ (t+1)*A.card ∧ t*A.card < 10*n ∧
        (∀ x d : ZMod n, d ≠ 0 → ∃ j : ℕ, j < t ∧ x + j*d ∈ A) ∧
        (∃ x d : ZMod n, d ≠ 0 ∧ ∀ j : ℕ, j < t-1 → x + j*d ∉ A) ∧
        ∀ b ∈ A, ∃ x d : ZMod n, d ≠ 0 ∧ ∀ j : ℕ, j < t → x + j*d ∈ A → x + j*d = b := by
  classical
  let good := fun t n : ℕ => t^r < n ∧ (n.Prime ∨ t^s < n)
  let P := fun t n : ℕ => good t n ∧ ∃ A : Finset (ZMod n), k*A.card < 10*n ∧
      ∀ x d : ZMod n, d ≠ 0 → ∃ j : ℕ, j < t ∧ x + j*d ∈ A
  have pk : P k N := ⟨⟨(Nat.pow_le_pow_right (by omega) rs).trans_lt size,
    Or.inr size⟩,B,small,hit⟩
  have ex : ∃ t, 0 < t ∧ ∃ n, P t n := ⟨k,by omega,N,pk⟩
  let t := Nat.find ex
  have tk : t ≤ k := Nat.find_min' ex ⟨by omega,N,pk⟩
  obtain ⟨tp,exn⟩ := Nat.find_spec ex
  let n := Nat.find exn
  obtain ⟨⟨nr,ns⟩,D,sd,hD⟩ := Nat.find_spec exn
  have bnd : t^r < n := nr
  have tn : t < n := (Nat.le_self_pow rpos.ne' _).trans_lt bnd
  have nz : 0 < n := (show 0 < t from tp).trans tn
  have : NeZero n := ⟨nz.ne'⟩
  obtain ⟨A,a,h,hpriv⟩ := trim D hD
  have sm : k*A.card < 10*n := (Nat.mul_le_mul_left k a).trans_lt sd
  have hb : ∀ x d : ZMod n, d ≠ 0 → ∃ j : ℕ, j < t ∧ x + j*d ∈ A := h
  have tw : 2*n ≤ (t+1)*A.card := twice A tp tn hb
  have strong : k < 5*(t+1) := by
    by_contra! e
    apply (Nat.mul_lt_mul_of_pos_left sm (show 0 < t+1 by omega)).not_ge
    calc
      _ = (5*(t+1))*(2*n) := by ring
      _ ≤ k*(2*n) := Nat.mul_le_mul_right _ e
      _ ≤ k*((t+1)*A.card) := Nat.mul_le_mul_left _ tw
      _ = _ := by ring
  have tl : L ≤ t := by omega
  refine ⟨t,n,tl,bnd,ns,?_,A,tw,(Nat.mul_le_mul_right _ tk).trans_lt sm,hb,?_,hpriv⟩
  · intro m div lt
    have mp := Nat.pos_of_dvd_of_pos div nz
    have : NeZero m := ⟨mp.ne'⟩
    obtain ⟨U,ud,uh⟩ := descend A hb div
    have us : k*U.card < 10*m := by
      by_contra! e
      apply (Nat.mul_lt_mul_of_pos_left sm mp).not_ge
      calc
        _ = n*(10*m) := by ring
        _ ≤ n*(k*U.card) := Nat.mul_le_mul_left _ e
        _ = k*(n*U.card) := by ring
        _ ≤ k*(m*A.card) := Nat.mul_le_mul_left _ ud
        _ = _ := by ring
    have ng : ¬good t m := fun g => Nat.find_min exn lt ⟨g,U,us,uh⟩
    have ms : m ≤ t^s := by
      by_contra! bad
      exact ng ⟨(Nat.pow_le_pow_right (show 0 < t from tp) rs).trans_lt bad, Or.inr bad⟩
    exact ⟨ms,fun pm => le_of_not_gt (fun e => ng ⟨e,Or.inl pm⟩)⟩
  · by_contra! miss
    apply Nat.find_min ex (show t-1 < t by omega)
    refine ⟨by omega,n,?_,A,sm,miss⟩
    exact ⟨(Nat.pow_le_pow_left (Nat.sub_le t 1) r).trans_lt bnd,
      ns.imp_right fun q => (Nat.pow_le_pow_left (Nat.sub_le t 1) s).trans_lt q⟩

end ProgressionBlock

open Finset
namespace ProgressionBlock
variable {N k p : ℕ}

/-- Pointwise inequality on every long prime fibre. -/
lemma long_fibre [Fact p.Prime] (B : Finset (ZMod N))
    (hit : ∀ x d : ZMod N, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ B)
    (kp : k < p) (φ : ZMod p →+ ZMod N) (inj : Function.Injective φ) (x : ZMod N) :
    2*p ≤ (k+1)*(univ.filter fun i => x + φ i ∈ B).card := by
  apply prime_bound _ kp
  intro y v hv
  obtain ⟨j,hj,h⟩ := fibre B hit φ inj x y v hv
  exact ⟨j,hj,mem_filter.mpr ⟨mem_univ _,h⟩⟩

lemma no_small_prime [NeZero N] (B : Finset (ZMod N))
    (hit : ∀ x d : ZMod N, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ B)
    (small : k*B.card < 10*N) (pr : p.Prime) (div : p ∣ N) : k < 10*p := by
  have : Fact p.Prime := ⟨pr⟩
  obtain ⟨U,le,uh⟩ := descend B hit div
  obtain ⟨j,_,b⟩ := uh 0 1 one_ne_zero
  have one : 0 < U.card := card_pos.mpr ⟨_,b⟩
  have a : N ≤ p*B.card := (Nat.le_mul_of_pos_right _ one).trans le
  by_contra! e
  exact small.not_ge (calc
    10*N ≤ 10*(p*B.card) := Nat.mul_le_mul_left _ a
    _ = (10*p)*B.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ e)

lemma composite_shape {r s : ℕ} (big : 1 < k) (large : k^s < N)
    (notPrime : ¬ N.Prime)
    (proper : ∀ m, m ∣ N → m < N → m ≤ k^s ∧ (m.Prime → m ≤ k^r))
    (B : Finset (ZMod N)) (small : k*B.card < 10*N)
    (hit : ∀ x d : ZMod N, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ B) :
    N ≤ k^(s+r) ∧ ∀ p : ℕ, p.Prime → p ∣ N → k < 10*p ∧ p ≤ k^r ∧ N ≤ k^s*p := by
  have kn : 1 < N := (Nat.one_le_pow _ _ (by omega : 0 < k)).trans_lt large
  have : NeZero N := ⟨by omega⟩
  have every : ∀ p : ℕ, p.Prime → p ∣ N → k < 10*p ∧ p ≤ k^r ∧ N ≤ k^s*p := by
    intro p hp div
    have pn : p < N := lt_of_le_of_ne (Nat.le_of_dvd (by omega) div)
      (fun e => notPrime (e ▸ hp))
    have d := (proper (N/p) (Nat.div_dvd_of_dvd div)
      (Nat.div_lt_self (by omega) hp.one_lt)).1
    refine ⟨no_small_prime B hit small hp div,(proper p div pn).2 hp,?_⟩
    exact (Nat.div_mul_cancel div).symm.trans_le (Nat.mul_le_mul_right _ d)
  obtain ⟨q,hq,div⟩ := Nat.exists_prime_and_dvd kn.ne'
  have e := every q hq div
  exact ⟨by rw [pow_add];exact e.2.2.trans (Nat.mul_le_mul_left _ e.2.1),every⟩

end ProgressionBlock

/-- In prime order, lengthen a normalized gap of k−1. Every marked
point has a progression that encounters no other marked point. -/
def H1 : Prop :=
  ∃ r K : ℕ, 0 < r ∧ 10 < K ∧ ∀ k p : ℕ, K ≤ k → p.Prime → k^r < p →
    ∀ B : Finset (ZMod p), 2*p ≤ (k+1)*B.card → k*B.card < 10*p →
    0 ∈ B → (k : ZMod p) ∈ B → (∀ i : ℕ, 0 < i → i < k → (i : ZMod p) ∉ B) →
    (∀ b ∈ B, ∃ x d : ZMod p, d ≠ 0 ∧ ∀ j : ℕ, j < k → x + j*d ∈ B → x + j*d = b) →
    ∃ x d : ZMod p, d ≠ 0 ∧ ∀ j : ℕ, j < k → x + j*d ∉ B

/-- Composite moduli in a bounded band. For each prime divisor the
order divided by that prime is at most k^s. The last two tests are local
on each prime fibre or each rectangular family of parallel lifts. -/
def H2 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ s K : ℕ, r ≤ s ∧ 10 < K ∧
    ∀ k N : ℕ, K ≤ k → ¬N.Prime → k^s < N → N ≤ k^(s+r) →
    (∀ p : ℕ, p.Prime → p ∣ N → k < 10*p ∧ p ≤ k^r ∧ N ≤ k^s*p) →
    ∀ B : Finset (ZMod N), 2*N ≤ (k+1)*B.card → k*B.card < 10*N →
    (∃ x d : ZMod N, d ≠ 0 ∧ ∀ j : ℕ, j < k-1 → x + j*d ∉ B) →
    (∀ b ∈ B, ∃ x d : ZMod N, d ≠ 0 ∧ ∀ j : ℕ, j < k → x + j*d ∈ B → x + j*d = b) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ φ : ZMod p →+ ZMod N, Function.Injective φ →
      ∀ x : ZMod N, 2*p ≤ (k+1)*(univ.filter fun i => x + φ i ∈ B).card) →
    (∀ (p : ℕ) [Fact p.Prime], p ≤ k → ∀ φ : ZMod p →+ ZMod N, Function.Injective φ →
      ∀ x d : ZMod N, (∀ u, d ≠ φ u) →
        2*p ≤ ((range k ×ˢ (univ : Finset (ZMod p))).filter fun i =>
          x + (i.1*d + φ i.2) ∈ B).card + 1) →
    ∃ x d : ZMod N, d ≠ 0 ∧ ∀ j : ℕ, j < k → x + j*d ∉ B

open ProgressionBlock

theorem main : H1 → H2 → type_of% @OMA.S_mo_446574.main := by
  classical
  rintro ⟨r,P,hr,hP,prime⟩ composite
  obtain ⟨s,Q,rs,hQ,band⟩ := composite r hr
  let L := max P Q
  have hL : 10 < L := by unfold L;omega
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (hr.trans_le rs)
  refine ⟨s,hs,?_⟩
  intro ε hε
  refine ⟨5*(L+1),by omega,?_⟩
  intro k hk N large A dense
  have kpos : 1 ≤ k := by omega
  have large' : k^s < N := by
    have t := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast kpos : (1:ℝ) ≤ k)
      (show (s : ℝ) ≤ (s : ℝ) + ε by linarith)
    rw [Real.rpow_natCast] at t
    exact_mod_cast t.trans_lt large
  have kn : k < N := (Nat.le_self_pow (hr.trans_le rs).ne' _).trans_lt large'
  have : NeZero N := ⟨by omega⟩
  let B := Aᶜ
  have size : k*B.card < 10*N := by
    have z : A.card + B.card = N := by
      rw [show B = _ from rfl,card_compl,ZMod.card]
      have := card_le_univ A
      rw [ZMod.card] at this
      omega
    have z' : (A.card : ℝ) + B.card = N := by exact_mod_cast z
    have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have f : (k:ℝ)*B.card < 10*N := by
      field_simp at dense
      nlinarith [congrArg (fun y : ℝ => (k:ℝ)*y) z']
    exact_mod_cast f
  by_contra! bad
  have bh : ∀ x d : ZMod N, d ≠ 0 → ∃ j : ℕ, j < k ∧ x + j*d ∈ B := by
    simpa only [B,mem_compl] using bad
  obtain ⟨t,n,tl,nr,ns,proper,D,lb,ub,h,gap,priv⟩ := tight hr rs hL hk large' B size bh
  have tp : 1 < t := by omega
  have pq : P ≤ t ∧ Q ≤ t := max_le_iff.mp tl
  by_cases pn : n.Prime
  · have : Fact n.Prime := ⟨pn⟩
    obtain ⟨U,u,a,b,c,d,e⟩ := normalize D tp h gap priv
    obtain ⟨x,v,hv,miss⟩ := prime t n pq.1 pn nr U (by rwa [u]) (by rwa [u]) a b c d
    obtain ⟨j,hj,hb⟩ := e x v hv
    exact miss j hj hb
  · have lg := ns.resolve_left pn
    obtain ⟨width,divs⟩ := composite_shape tp lg pn proper D ub h
    obtain ⟨x,v,hv,miss⟩ := band t n pq.2 pn lg width divs D lb ub gap priv
      (fun _ _ gt φ inj x => long_fibre D h gt φ inj x)
      (fun _ _ le φ inj x d out => lift_bound D h φ inj le x d out)
    obtain ⟨j,hj,hb⟩ := h x v hv
    exact miss j hj hb

end OMA.R_mo_446574_R2
