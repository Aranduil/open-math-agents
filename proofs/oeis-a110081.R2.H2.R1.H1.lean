import OMAReductions.R_oeis_a110081_R2_H2_R1

-- Credit: @Aranduil
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/414112 (definition and target by @PythonProgrammer77)
-- Source: https://oeis.org/A110081 (parent problem)

/-!
# Coincidences of ordinary ratios of disjoint ternary masks

For every length q at least two we bound the number of ordered pairs of
words on a common ray by O(q 3^q). The two coordinates of each word are
positive numbers with disjoint supports in ternary and digits in {0,1}.

The scale h of a word is the base-three logarithm, rounded down, of its
coordinates' gcd. We give each word a positive cost. Two estimates suffice.

* Total cost is O(3^q). Fix one mask and a candidate gcd in [3^h,3^(h+1)).
  The high digits of the other mask now determine its low h digits.
  Weighting by two for each unoccupied low position restores the full
  weight of a fixed mask. We average the number of candidate divisors
  by differencing two independent blocks of 2h digits each.
* On every ray the sum of inverse costs is at most 2q. Orient its primitive
  vector as (a,3^v c), where 3 divides neither a nor c. Necessarily v>0
  and a and c agree modulo 3. At the first position i where two first
  coordinates differ, their second coordinates must differ at i+v, in the
  same direction. Disjointness prevents branching if the second mask already
  occupies i. This gives a disjoint family of binary cylinders for every h.

The link between these estimates is a saving from repeated positions of
the second mask at lag v. If there are many repetitions, the first mask
alone can pay for branching at a discount. Otherwise we charge the second
mask and exploit the small weighted proportion of such patterns using
a matching of disjoint pairs of positions.
-/

noncomputable section
namespace TernaryRay
open Finset

/-! ## Digits, divisor estimates and the two independent blocks -/

abbrev Mask := Finset ℕ
def z (A : Mask) : ℕ := ∑ i ∈ A, 3^i
def W (S A : Mask) : ℝ := 2^(S \ A).card

lemma Wpos (S A : Mask) : 0 < W S A := by unfold W; positivity

lemma z_union {S A : Mask} (h : Disjoint S A) : z (S ∪ A) = z S + z A := sum_union h

lemma W_union {S A T B : Mask} (h : Disjoint S T) (ha : A ⊆ S) (hb : B ⊆ T) :
    W (S ∪ T) (A ∪ B) = W S A * W T B := by
  have e : (S ∪ T) \ (A ∪ B) = S \ A ∪ T \ B := by
    ext i
    have hi : i ∈ S → i ∉ T := fun a => disjoint_left.mp h a
    simp only [mem_sdiff,mem_union]
    grind
  unfold W
  rw [e, card_union_of_disjoint (h.mono sdiff_subset sdiff_subset),pow_add]

lemma z_lt {S : Mask} {h : ℕ} (a : S ⊆ range h) : z S < 3^h := by
  have l : z S ≤ z (range h) := sum_le_sum_of_subset_of_nonneg a (by intros;positivity)
  apply lt_of_le_of_lt l
  unfold z
  clear l a
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ,pow_succ]; omega

lemma z_mod (A : Mask) (i : ℕ) :
    z A % 3^i = z (A ∩ range i) := by
  have d : 3^i ∣ z (A \ range i) := by
    apply dvd_sum
    intro x hx
    exact Nat.pow_dvd_pow _ (le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_range.mpr h))
  have e : z A = z (A ∩ range i) + z (A \ range i) :=
    (sum_inter_add_sum_sdiff A (range i) _).symm
  rw [e,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (z_lt inter_subset_right)]

lemma z_step (A : Mask) (i : ℕ) :
    z A % 3^(i+1) = z A % 3^i + 3^i*(if i ∈ A then 1 else 0) := by
  rw [z_mod,z_mod,range_add_one]
  by_cases h : i ∈ A
  · have e : A ∩ insert i (range i) = insert i (A ∩ range i) := by ext; simp; grind
    rw [e,if_pos h]
    simp [z,add_comm]
  · have e : A ∩ insert i (range i) = A ∩ range i := by ext; simp; grind
    rw [e,if_neg h]; simp

lemma z_inj : Function.Injective z := by
  intro A B e
  ext i
  have h := z_step A i
  rw [e,z_step B i] at h
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^i) (Nat.add_left_cancel h)
  split_ifs at this <;> simp_all

lemma z_pos {A : Mask} (ha : A.Nonempty) : 0 < z A :=
  sum_pos (fun _ _ => by positivity) ha

lemma powersum {S T : Mask} (h : Disjoint S T) (f : Mask → ℝ) :
    (∑ A ∈ (S ∪ T).powerset, f A) =
      ∑ A ∈ S.powerset, ∑ B ∈ T.powerset, f (A ∪ B) := by
  rw [← sum_product']
  symm
  apply sum_bij' (fun x _ => x.1 ∪ x.2) (fun y _ => (y ∩ S,y ∩ T))
  · simp only [mem_product,mem_powerset]
    exact fun _ a => union_subset_union a.1 a.2
  · simp only [mem_product,mem_powerset]
    exact fun _ _ => ⟨inter_subset_right,inter_subset_right⟩
  · rintro ⟨A,B⟩ h'
    simp only [mem_product,mem_powerset] at h'
    ext i <;> have hi : i ∈ S → i ∉ T := fun a => disjoint_left.mp h a <;> simp <;> grind
  · simp only [mem_powerset]
    intro y hy
    ext i
    simp
    grind
  · intros; rfl

lemma sumW (S : Mask) : ∑ A ∈ S.powerset, W S A = 3^S.card := by
  simpa [W] using (prod_add (fun _ => (1:ℝ)) (fun _ => 2) S).symm.trans
    (by norm_num : (∏ _ ∈ S, ((1:ℝ)+2)) = 3^S.card)

lemma injSum {α β : Type} [DecidableEq β] {S : Finset α} {T : Finset β}
    (f : α → β) (g : β → ℝ) (nn : ∀ b, 0 ≤ g b)
    (m : ∀ a ∈ S, f a ∈ T) (i : Set.InjOn f S) :
    ∑ a ∈ S, g (f a) ≤ ∑ b ∈ T, g b := by
  rw [← sum_image i]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr m) (fun b _ _ => nn b)

def r : ℝ := 1001/1000
def s : ℝ := 10001/10000
lemma r1 : 1 < r := by norm_num [r]
lemma s1 : 1 < s := by norm_num [s]
lemma rp : 0 < r := lt_trans zero_lt_one r1
lemma sp : 0 < s := lt_trans zero_lt_one s1

lemma tauPow (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n.divisors.card : ℝ)^k ≤ C*n ∨ n = 0 := by
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  let B : ℝ := (L:ℝ)^k+2
  have b : 2 ≤ B := le_add_of_nonneg_left (by positivity)
  have b1 : 1 ≤ B := by linarith
  refine ⟨B^(2^k:ℕ),one_le_pow₀ b1,?_⟩
  intro n
  by_cases hn : n = 0
  · exact Or.inr hn
  left
  have aux (p e : ℕ) (hp : 2 ≤ p) :
      ((e:ℝ)+1)^k ≤ (if p < 2^k then B else 1)*(p:ℝ)^e := by
    have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
    split
    · by_cases he : L ≤ e+1
      · have hh := (div_lt_iff₀ (by positivity : (0:ℝ)<2^(e+1))).mp (hL _ he)
        push_cast at hh
        rw [one_mul,pow_succ'] at hh
        exact hh.le.trans (mul_le_mul b (pow_le_pow_left₀ (by norm_num) pp _) (by positivity)
          (by linarith))
      · have ee : (e:ℝ)+1 ≤ L := by exact_mod_cast (show e+1 ≤ L by omega)
        apply le_trans (pow_le_pow_left₀ (by positivity) ee k)
        apply le_trans (show (L:ℝ)^k ≤ B by unfold B;linarith)
        exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
    · rename_i h
      rw [one_mul]
      have h' : (2:ℝ)^k ≤ p := by exact_mod_cast le_of_not_gt h
      have ee : (e:ℝ)+1 ≤ 2^e := by
        exact_mod_cast (show e+1 ≤ 2^e from Nat.lt_two_pow_self)
      apply le_trans (pow_le_pow_left₀ (by positivity) ee k)
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h' _
  have fac : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p+1) := by
    rw [← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    simp
  rw [fac]
  push_cast
  rw [← prod_pow]
  apply le_trans (prod_le_prod (fun _ _ => by positivity) fun p hp =>
    aux p _ (Nat.prime_of_mem_primeFactors hp).two_le)
  rw [prod_mul_distrib,← prod_filter,prod_const]
  have np : ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [np]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_right₀ b1
  apply le_trans (card_le_card (show n.primeFactors.filter (· < 2^k) ⊆ range (2^k)
    from fun _ hx => mem_range.mpr (mem_filter.mp hx).2))
  simp

lemma tau : ∃ C : ℝ, 1 ≤ C ∧ ∀ h n : ℕ, n ≤ 3^(5*h) →
    (n.divisors.card : ℝ) ≤ C*s^h := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((3:ℝ)^5) s1
  have kp : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
  obtain ⟨C,c,f⟩ := tauPow k
  refine ⟨C,c,?_⟩
  intro h n hn
  have := sp
  rcases f n with d|e
  · apply le_of_pow_le_pow_left₀ kp.ne' (by positivity)
    rw [mul_pow,← pow_mul,Nat.mul_comm h k,pow_mul]
    apply d.trans (mul_le_mul (le_self_pow₀ c kp.ne') _ (by positivity) (by positivity))
    apply le_trans (by exact_mod_cast hn : (n:ℝ) ≤ 3^(5*h))
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hk.le h
  · subst n;rw [Nat.divisors_zero,card_empty,Nat.cast_zero];positivity

def D (h : ℕ) := Ico (3^h) (3^(h+1) : ℕ)
def nD (h n : ℕ) : ℝ := ((D h).filter (· ∣ n)).card

lemma nDsum (h n : ℕ) : nD h n = ∑ d ∈ D h, if d ∣ n then (1:ℝ) else 0 := by
  simp [nD]

lemma joint (d : ℕ) (S : Mask) (f : Mask → ℕ) (j : ℕ) :
    (∑ A ∈ S.powerset with f A % d = j, W S A)^2 =
      ∑ A ∈ S.powerset with f A % d = j,
        W S A * ∑ B ∈ S.powerset with f B % d = f A % d, W S B := by
  rw [sq,sum_mul]
  apply sum_congr rfl
  intro A h
  rw [(mem_filter.mp h).2]

def J (d : ℕ) (S : Mask) : ℝ :=
  ∑ A ∈ S.powerset, W S A * ∑ B ∈ S.powerset with z B % d = z A % d, W S B

lemma moment (d : ℕ) (hd : 0 < d) (S : Mask) (f : Mask → ℕ)
    (e : ∀ A B, f A % d = f B % d ↔ z A % d = z B % d) :
    ∑ j ∈ range d, (∑ A ∈ S.powerset with f A % d = j, W S A)^2 = J d S := by
  simp_rw [joint, e]
  exact sum_fiberwise_of_maps_to (g:=fun A => f A % d)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hd)) _

lemma cross (d : ℕ) (hd : 0 < d) (S T : Mask) (c : ℕ) :
    (∑ A ∈ S.powerset, W S A *
        ∑ B ∈ T.powerset with d ∣ z A + (z B + c), W T B)
        ≤ J d S + J d T := by
  let f (A : Mask) := d - z A % d
  let g (B : Mask) := z B + c
  have ef (A B : Mask) : f A % d = f B % d ↔ z A % d = z B % d := by
    have e (A : Mask) : f A + z A ≡ 0 [MOD d] := by
      unfold f
      exact ((Nat.ModEq.refl _).add (Nat.mod_modEq _ _).symm).trans (by
        rw [Nat.sub_add_cancel (Nat.mod_lt _ hd).le];exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    exact ⟨fun h => Nat.ModEq.add_left_cancel h ((e A).trans (e B).symm),
      fun h => by unfold f;rw [h]⟩
  have eg (A B : Mask) : g A % d = g B % d ↔ z A % d = z B % d :=
    ⟨fun h => Nat.ModEq.add_right_cancel (Nat.ModEq.refl c) h,
     fun h => Nat.ModEq.add_right c h⟩
  have e (A B : Mask) : d ∣ z A + (z B + c) ↔ g B % d = f A % d := by
    have eq : z A + f A ≡ 0 [MOD d] := by
      unfold f
      exact ((Nat.mod_modEq _ _).symm.add (Nat.ModEq.refl _)).trans (by
        rw [Nat.add_sub_of_le (Nat.mod_lt _ hd).le];exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (h.trans eq.symm),
      fun h => ((Nat.ModEq.refl _).add (show g B ≡ f A [MOD d] from h)).trans eq⟩
  simp_rw [e]
  rw [← moment d hd S f ef, ← moment d hd T g eg,← sum_add_distrib,
    ← sum_fiberwise_of_maps_to (s:=S.powerset) (t:=range d) (g:=fun A => f A % d)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ hd))]
  apply sum_le_sum
  intro j hj
  apply le_trans (b:= (∑ A ∈ S.powerset with f A % d = j, W S A) *
    ∑ B ∈ T.powerset with g B % d = j, W T B)
  · rw [sum_mul]
    exact le_of_eq (sum_congr rfl fun A ha => by rw [(mem_filter.mp ha).2])
  · nlinarith [sq_nonneg ((∑ A ∈ S.powerset with f A % d = j, W S A) -
      ∑ B ∈ T.powerset with g B % d = j, W T B)]

lemma nD_abs {h m n : ℕ} (hm : m < n)
    (bound : n ≤ 3^(5*h)) {C : ℝ} (tauC : ∀ a : ℕ, a ≤ 3^(5*h) →
      (a.divisors.card : ℝ) ≤ C) :
    (((D h).filter (fun d => m % d = n % d)).card : ℝ) ≤ C := by
  apply le_trans _ (tauC (n-m) ((Nat.sub_le _ _).trans bound))
  norm_cast
  apply card_le_card
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hm.le).mp (mem_filter.mp hd).2,by omega⟩

lemma Jbound {h : ℕ} {S : Mask} (size : S.card = 2*h)
    (sub : S ⊆ range (5*h)) {C : ℝ} (c : 1 ≤ C)
    (tauC : ∀ a : ℕ, a ≤ 3^(5*h) → (a.divisors.card : ℝ) ≤ C) :
    ∑ d ∈ D h, J d S ≤ 4*C*3^S.card*3^S.card := by
  have pair (A B : Mask) (ha : A ∈ S.powerset) (hb : B ∈ S.powerset) :
      (((D h).filter (fun d => z B % d = z A % d)).card : ℝ)
        ≤ C + if A = B then 3^(h+1) else 0 := by
    split
    · have hsize : (D h).card ≤ 3^(h+1) := by simp [D]
      apply le_trans (b:=(3:ℝ)^(h+1)) _ (by linarith)
      exact_mod_cast (card_filter_le _ _).trans hsize
    · rename_i hne
      rw [add_zero]
      rcases lt_or_gt_of_ne (z_inj.ne hne) with l | l
      · simp_rw [eq_comm (a:=z B % _)]
        exact nD_abs l (z_lt ((mem_powerset.mp hb).trans sub)).le tauC
      · exact nD_abs l (z_lt ((mem_powerset.mp ha).trans sub)).le tauC
  have sqs : ∑ A ∈ S.powerset, (W S A)^2 = 5^S.card := by
    convert (show ∑ A ∈ S.powerset, (4:ℝ)^(S \ A).card = 5^S.card from by
      simpa using
        (prod_add (fun _ => (1:ℝ)) (fun _ => 4) S).symm.trans
        (by norm_num : (∏ _ ∈ S, ((1:ℝ)+4)) = 5^S.card)) using 1
    apply sum_congr rfl
    intro A _
    unfold W
    rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have ex : 3^(h+1)*(5:ℝ)^S.card ≤ 3*3^S.card*3^S.card := by
    rw [size,pow_succ,pow_mul,pow_mul]
    calc
      _ = 3*((3:ℝ)*5^2)^h := by rw [mul_pow];ring
      _ ≤ 3*((3:ℝ)^2*3^2)^h := by gcongr 3*?_ ^ h; norm_num
      _ = _ := by rw [mul_pow];ring
  unfold J
  rw [sum_comm]
  calc
    _ ≤ ∑ A ∈ S.powerset, W S A * (C*3^S.card + 3^(h+1)*W S A) := by
      apply sum_le_sum
      intro A ha
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Wpos _ _).le
      simp_rw [sum_filter]
      rw [sum_comm]
      calc
        _ ≤ ∑ B ∈ S.powerset, (C + if A = B then 3^(h+1) else 0) * W S B := by
          apply sum_le_sum
          intro B hb
          rw [← sum_filter,sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (pair A B ha hb) (Wpos _ _).le
        _ = _ := by simp [add_mul,sum_add_distrib,←mul_sum,sumW,ha,ite_mul]
    _ = 3^S.card*(C*3^S.card)+3^(h+1)*5^S.card := by
      simp_rw [mul_add,mul_left_comm (W S _) ((3:ℝ)^(h+1)),←sq]
      rw [sum_add_distrib,←sum_mul,←mul_sum,sumW,sqs]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right c (sq_nonneg ((3:ℝ)^S.card))]

lemma blocks (h c : ℕ) {S T : Mask} (dis : Disjoint S T)
    (s1' : S.card = 2*h) (s2' : T.card = 2*h)
    (sub : S ∪ T ⊆ range (5*h)) {C : ℝ} (hc : 1 ≤ C)
    (tauC : ∀ a : ℕ, a ≤ 3^(5*h) → (a.divisors.card : ℝ) ≤ C) :
    ∑ A ∈ (S ∪ T).powerset, W (S ∪ T) A * nD h (z A + c) ≤
      8*C*3^(S ∪ T).card := by
  calc
    _ = ∑ d ∈ D h, ∑ A ∈ S.powerset, W S A *
        ∑ B ∈ T.powerset with d ∣ z A + (z B + c), W T B := by
      rw [powersum dis,sum_comm (s:= D h)]
      apply sum_congr rfl
      intro A ha
      simp_rw [sum_filter,mul_sum]
      rw [sum_comm (s:= D h)]
      apply sum_congr rfl
      intro B hb
      have a := mem_powerset.mp ha
      have b := mem_powerset.mp hb
      rw [z_union (dis.mono a b),W_union dis a b,add_assoc,nDsum,mul_sum]
      exact sum_congr rfl fun d _ => by split <;> simp
    _ ≤ ∑ d ∈ D h, (J d S + J d T) := sum_le_sum fun d hd =>
        cross d (lt_of_lt_of_le (by positivity) (mem_Ico.mp hd).1) S T c
    _ ≤ _ := by
      rw [sum_add_distrib,card_union_of_disjoint dis,pow_add]
      apply le_trans (add_le_add (Jbound s1' (union_subset_iff.mp sub).1 hc tauC)
        (Jbound s2' (union_subset_iff.mp sub).2 hc tauC))
      rw [s1',s2'];apply le_of_eq;ring

/-- Fixing the lowest h positions, the number of candidate gcds on the scale
[3^h,3^(h+1)) is small on weighted average over all remaining digits. -/
lemma high (q h : ℕ) (_hq : h ≤ q) {L : Mask} (hl : L ⊆ range h)
    {C : ℝ} (hc : 1 ≤ C)
    (tauC : ∀ a : ℕ, a ≤ 3^(5*h) → (a.divisors.card : ℝ) ≤ C) :
    let T := Ico h q
    (∑ A ∈ T.powerset, W T A * (if z (L ∪ A) = 0 then 0 else nD h (z (L ∪ A)))) ≤
      8*C*3^(q-h) := by
  intro T
  have p := le_trans zero_le_one hc
  by_cases b : q < 5*h
  · apply le_trans (b:=∑ A ∈ T.powerset, W T A * C)
    · apply sum_le_sum
      intro A ha
      apply mul_le_mul_of_nonneg_left _ (Wpos _ _).le
      split
      · exact p
      · rename_i hn
        have sub : (L ∪ A) ⊆ range (5*h) := by
          have a := mem_powerset.mp ha
          unfold T at a
          intro i hi
          rcases mem_union.mp hi with f|f
          · have := mem_range.mp (hl f);exact mem_range.mpr (by omega)
          · exact mem_range.mpr (lt_trans (mem_Ico.mp (a f)).2 b)
        apply le_trans _ (tauC (z (L ∪ A)) (z_lt sub).le)
        unfold nD
        norm_cast
        exact card_le_card fun _ hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn⟩
    · rw [← sum_mul,sumW,show T.card = q-h by simp [T],mul_comm]
      gcongr;linarith
  let S := Ico h (3*h)
  let U := Ico (3*h) (5*h)
  let V := Ico (5*h) q
  have d : Disjoint S U := disjoint_left.mpr fun _ x y =>
    (not_lt_of_ge (mem_Ico.mp y).1) (mem_Ico.mp x).2
  have e : S ∪ U = Ico h (5*h) := by ext;simp [S,U];omega
  have du : Disjoint V (S ∪ U) := by
    rw [e]
    exact disjoint_left.mpr fun _ x y =>
      (not_lt_of_ge (mem_Ico.mp x).1) (mem_Ico.mp y).2
  have t : T = V ∪ (S ∪ U) := by rw [e];ext;simp [V,T];omega
  have ca : S.card = 2*h := by simp [S];omega
  have cb : U.card = 2*h := by simp [U];omega
  have sub : S ∪ U ⊆ range (5*h) := by
    rw [e];exact fun _ x => mem_range.mpr (mem_Ico.mp x).2
  have dd : Disjoint L T := disjoint_left.mpr fun _ x y =>
    (not_lt_of_ge (mem_Ico.mp y).1) (mem_range.mp (hl x))
  rw [t,powersum du]
  calc
    _ ≤ ∑ A ∈ V.powerset, W V A * (8*C*3^(S ∪ U).card) := by
      apply sum_le_sum
      intro A ha
      apply le_trans _ (mul_le_mul_of_nonneg_left (blocks h (z L + z A) d ca cb sub hc tauC)
        (Wpos _ _).le)
      rw [mul_sum]
      apply sum_le_sum
      intro B hb
      have a := mem_powerset.mp ha
      have f := mem_powerset.mp hb
      have td : A ∪ B ⊆ T := t.symm ▸ union_subset_union a f
      rw [z_union (dd.mono_right td),z_union (du.mono a f),W_union du a f]
      rw [show z L + (z A + z B) = z B + (z L + z A) by omega,←mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Wpos _ _).le (Wpos _ _).le)
      split
      · unfold nD; positivity
      · exact le_rfl
    _ = _ := by
      rw [←sum_mul,sumW,mul_left_comm,←pow_add,←card_union_of_disjoint du,←t]
      simp [T]

/-! ## A matching of positions and the cost of atypical masks -/

def Pairs (v : ℕ) (J S : Mask) : Prop :=
  ∀ i ∈ J, i ∈ S ∧ i+v ∈ S ∧ i+v ∉ J

lemma exists_pairs {v : ℕ} (h : ℕ) (vp : 0 < v) :
    ∃ J : Mask, Pairs v J (Ico v h) ∧ h ≤ 2*v+3*J.card := by
  classical
  let S := Ico v h
  let F := S.powerset.filter fun J => Pairs v J S
  obtain ⟨J,hj,mj⟩ := F.exists_max_image card
    (by refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩;intro _ hi;exact (notMem_empty _ hi).elim)
  obtain ⟨sub,ok⟩ := mem_filter.mp hj
  refine ⟨J,ok,?_⟩
  let N := (J ∪ J.image (·+v)) ∪ J.image (·-v)
  have size : N.card ≤ 3*J.card := by
    have e := card_union_le J (J.image (·+v))
    have f := card_union_le (J ∪ J.image (·+v)) (J.image (·-v))
    unfold N
    have g : (J.image (·+v)).card ≤ J.card := card_image_le
    have i : (J.image (·-v)).card ≤ J.card := card_image_le
    omega
  have bound : Ico v (h-v) ⊆ N := by
    intro i hi
    have z := mem_Ico.mp hi
    by_contra hn
    have ni : i ∉ J := fun d => hn (mem_union_left _ (mem_union_left _ d))
    have a : i+v ∉ J := fun d => hn (mem_union_right _
      (mem_image.mpr ⟨i+v,d,by simp⟩))
    have b : ∀ j ∈ J, j+v ≠ i := fun j y e =>
      hn (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j,y,e⟩)))
    have c : insert i J ∈ F := by
      have iS : i ∈ S := mem_Ico.mpr (by omega)
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset iS (mem_powerset.mp sub)),?_⟩
      intro j y
      rcases mem_insert.mp y with rfl|w
      · exact ⟨iS,mem_Ico.mpr (by omega),by simp [a,vp.ne']⟩
      · exact ⟨(ok j w).1,(ok j w).2.1,by simp [b j w,(ok j w).2.2]⟩
    have t := mj _ c
    rw [card_insert_of_notMem ni] at t
    omega
  have g := card_le_card bound
  rw [Nat.card_Ico] at g
  omega

def hits (v : ℕ) (J B : Mask) := (J.filter fun i => i ∈ B ∧ i+v ∈ B).card
def t : ℝ := 10/11
lemma tp : 0 < t := by norm_num [t]

lemma pair_value {v i : ℕ} (vp : 0 < v) :
    (∑ A ∈ ({i,i+v}:Mask).powerset, W {i,i+v} A *
      t^(if i ∈ A ∧ i+v ∈ A then 1 else 0 : ℕ)) = (3:ℝ)^2*(98/99) := by
  have e : i ≠ i+v := by omega
  have a : ({i,i+v}:Mask) \ {i} = {i+v} := by ext;simp;grind
  have b : ({i,i+v}:Mask) \ {i+v} = {i} := by ext;simp;grind
  rw [sum_powerset_insert (show i ∉ ({i+v}:Mask) by simp [vp.ne'])]
  rw [show ({i+v}:Mask) = insert (i+v) ∅ from rfl,
    sum_powerset_insert (notMem_empty (i+v)),sum_powerset_insert (notMem_empty (i+v))]
  simp only [powerset_empty,sum_singleton,W]
  rw [sdiff_empty,sdiff_self]
  norm_num [Mask,t,vp.ne',a,b]

lemma matched {v : ℕ} (vp : 0 < v) {S J : Mask} (good : Pairs v J S) :
    ∑ A ∈ S.powerset, W S A * t^hits v J A = 3^S.card*(98/99)^J.card := by
  induction J using Finset.induction_on generalizing S with
  | empty => simp [hits,sumW]
  | @insert i J ni ih =>
    let P : Mask := {i,i+v}
    let T := S \ P
    have ij := good i (mem_insert_self i J)
    have ps : P ⊆ S := insert_subset ij.1 (singleton_subset_iff.mpr ij.2.1)
    have dis : Disjoint T P := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
    have dt : T ∪ P = S := sdiff_union_of_subset ps
    have gp : Pairs v J T := by
      intro j y
      obtain ⟨hj,hjv,hn⟩ := good j (mem_insert_of_mem y)
      have e : j ≠ i := ne_of_mem_of_not_mem y ni
      have f : j ≠ i+v := fun h => ij.2.2 (mem_insert_of_mem (h ▸ y))
      have g : j+v ≠ i := fun h => hn (h.symm ▸ mem_insert_self _ _)
      refine ⟨mem_sdiff.mpr ⟨hj,?_⟩,mem_sdiff.mpr ⟨hjv,?_⟩,fun h => hn (mem_insert_of_mem h)⟩
      · simp [P,e,f]
      · simp [P,e,g]
    have add (A B : Mask) (a : A ⊆ T) (b : B ⊆ P) :
        hits v (insert i J) (A ∪ B) = hits v J A +
          (if i ∈ B ∧ i+v ∈ B then 1 else 0) := by
      have eq : J.filter (fun j => j ∈ A ∪ B ∧ j+v ∈ A ∪ B) =
          J.filter (fun j => j ∈ A ∧ j+v ∈ A) := by
        apply filter_congr
        intro j hj
        have ja := disjoint_left.mp (dis.mono_right b) (gp j hj).1
        have jb := disjoint_left.mp (dis.mono_right b) (gp j hj).2.1
        simp [ja,jb]
      have x : i ∉ A := disjoint_right.mp (dis.mono_left a) (by simp [P])
      have y : i+v ∉ A := disjoint_right.mp (dis.mono_left a) (by simp [P])
      unfold hits
      rw [filter_insert,eq]
      have m : i ∉ J.filter (fun j => j ∈ A ∧ j+v ∈ A) := by simp [ni]
      by_cases h : i ∈ B ∧ i+v ∈ B <;> simp [x,y,h,m]
    have c : P.card = 2 := by rw [show P = insert i {i+v} from rfl,card_insert_of_notMem (by simp [vp.ne']),card_singleton]
    calc
      _ = ∑ A ∈ T.powerset, (W T A * t^hits v J A) * ((3:ℝ)^2*(98/99)) := by
        rw [← dt,powersum dis]
        apply sum_congr rfl
        intro A ha
        rw [← pair_value (i:=i) vp,mul_sum]
        apply sum_congr rfl
        intro B hb
        have a := mem_powerset.mp ha
        have b := mem_powerset.mp hb
        rw [W_union dis a b,add A B a b,pow_add]
        unfold P
        ring
      _ = _ := by
        rw [←sum_mul,ih gp,←dt,card_union_of_disjoint dis,c,pow_add,card_insert_of_notMem ni,pow_succ]
        ring

def tilt (h v : ℕ) (B : Mask) : ℝ :=
  if Disjoint B (range v) then (11/10:ℝ)^v * t^hits v (Ico v h) B else 0

def fee (h : ℕ) (L : Mask) : ℝ :=
  (r^h)⁻¹ + r^h * ∑ j ∈ range (h+1), tilt h (min h (j+1)) L

lemma tilt_nn (h v : ℕ) (B : Mask) : 0 ≤ tilt h v B := by
  have := tp
  unfold tilt
  split <;> positivity

lemma fee_pos (h : ℕ) (L : Mask) : 0 < fee h L := by
  have := rp
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => tilt_nn _ _ _))

lemma tiltsum (h v : ℕ) (vh : v ≤ h) (vp : 0 < v ∨ h = 0) :
    (∑ A ∈ (range h).powerset, W (range h) A * tilt h v A) ≤
      (3:ℝ)^h * (r^h)⁻¹ * (r^h)⁻¹ := by
  rcases vp with vp|rfl
  swap
  · have : v = 0 := by omega
    subst v
    norm_num [tilt,W,Mask,hits]
  obtain ⟨J,g,sz⟩ := exists_pairs h vp
  let T := Ico v h
  have ht : T.card = h-v := Nat.card_Ico v h
  have d : Disjoint (range v) T := disjoint_left.mpr fun _ x y =>
    (not_lt_of_ge (mem_Ico.mp y).1) (mem_range.mp x)
  have e : range v ∪ T = range h := by ext; simp [T];omega
  let R := (range h).powerset.filter fun A => Disjoint A (range v)
  have sub : R ⊆ T.powerset := by
    intro A a
    obtain ⟨ha,hb⟩ := mem_filter.mp a
    exact mem_powerset.mpr fun i hi => mem_Ico.mpr
      ⟨le_of_not_gt fun iv => disjoint_left.mp hb hi (mem_range.mpr iv),
        mem_range.mp (mem_powerset.mp ha hi)⟩
  have hr := rp
  calc
    _ = ∑ A ∈ R, W (range h) A * ((11/10:ℝ)^v*t^hits v T A) := by
      unfold R tilt T
      rw [sum_filter]
      apply sum_congr rfl
      intro A _
      split <;> simp
    _ ≤ ∑ A ∈ R, (2:ℝ)^v*(11/10)^v*(W T A*t^hits v J A) := by
      apply sum_le_sum
      intro A a
      have l : hits v J A ≤ hits v T A := card_le_card <|
        filter_subset_filter _ (fun i x => (g i x).1)
      have t' := pow_le_pow_of_le_one tp.le (by norm_num [t] : t ≤ 1) l
      have ww := W_union d (empty_subset _) (mem_powerset.mp (sub a))
      rw [e,empty_union,show W (range v) ∅ = 2^v by simp [W]] at ww
      rw [ww]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t' (by positivity))
        (mul_nonneg (by positivity) (Wpos _ _).le))
      exact le_of_eq (by ring)
    _ ≤ ∑ A ∈ T.powerset, (2:ℝ)^v*(11/10)^v*(W T A*t^hits v J A) :=
      sum_le_sum_of_subset_of_nonneg sub fun A _ _ => by have := tp; have := Wpos T A; positivity
    _ = (3:ℝ)^h * ((11/15:ℝ)^v * (98/99)^J.card) := by
      rw [← mul_sum,matched vp g]
      have cc : (3:ℝ)^h = 3^v*3^T.card := by rw [ht,←pow_add,Nat.add_sub_of_le vh]
      conv_rhs => rw [cc]
      rw [← mul_pow,show (2:ℝ)*(11/10) = 3*(11/15) by norm_num,mul_pow]
      ring
    _ ≤ _ := by
      rw [mul_assoc ((3:ℝ)^h) _ _]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [←mul_inv,← one_div,le_div_iff₀ (by positivity)]
      have z' : r^h*r^h ≤ (r^4)^v*(r^6)^J.card := by
        rw [←pow_add,←pow_mul,←pow_mul,←pow_add]
        exact pow_le_pow_right₀ r1.le (by omega)
      apply le_trans (mul_le_mul_of_nonneg_left z' (by positivity))
      rw [mul_mul_mul_comm,←mul_pow,←mul_pow]
      exact mul_le_one₀ (pow_le_one₀ (by positivity) (by norm_num [r]))
        (by positivity) (pow_le_one₀ (by positivity) (by norm_num [r]))

lemma feesum (h : ℕ) :
    (∑ A ∈ (range h).powerset, W (range h) A * fee h A)
      ≤ (3:ℝ)^h * ((h:ℝ)+2) * (r^h)⁻¹ := by
  have hr := rp
  unfold fee
  simp_rw [mul_add,mul_left_comm (W _ _) (r^h),mul_sum (range (h+1))]
  rw [sum_add_distrib,←sum_mul,sumW,card_range,sum_comm]
  simp_rw [←mul_sum]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum
    (s:=range (h+1)) (fun j _ => tiltsum h (min h (j+1)) (min_le_left _ _)
      (by omega))) (by positivity : 0 ≤ r^h)))
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  field_simp
  exact le_of_eq (by ring)

/-! ## Total cost over all words -/

def pay (h : ℕ) (X : Mask) : ℝ :=
  W (range h) X * fee h (X ∩ range h)

lemma paid (h : ℕ) (X : Mask) : 0 < pay h X :=
  mul_pos (Wpos _ _) (fee_pos _ _)

lemma piece {h q : ℕ} (hq : h ≤ q) {C : ℝ} (hc : 1 ≤ C)
    (tauC : ∀ a : ℕ, a ≤ 3^(5*h) → (a.divisors.card : ℝ) ≤ C*s^h) :
    (∑ A ∈ (range q).powerset, W (range q) A * fee h (A ∩ range h) *
      (if z A = 0 then 0 else nD h (z A))) ≤
        8*C*3^q*(((h:ℝ)+2)*(s/r)^h) := by
  let T := Ico h q
  have d : Disjoint (range h) T := disjoint_left.mpr fun _ x y =>
    (not_lt_of_ge (mem_Ico.mp y).1) (mem_range.mp x)
  have e : range h ∪ T = range q := by ext;simp [T];omega
  have pc := zero_lt_one.trans_le hc
  have pr := rp
  have ps := sp
  rw [←e,powersum d]
  calc
    _ ≤ ∑ L ∈ (range h).powerset, W (range h) L * fee h L * (8*(C*s^h)*3^(q-h)) := by
      apply sum_le_sum
      intro L hl
      have l := mem_powerset.mp hl
      apply le_trans _ (mul_le_mul_of_nonneg_left (high q h hq l
        (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ s1.le)) tauC)
        (mul_pos (Wpos _ _) (fee_pos _ _)).le)
      rw [mul_sum]
      apply le_of_eq
      apply sum_congr rfl
      intro A ha
      have a := mem_powerset.mp ha
      have eq : (L ∪ A) ∩ range h = L := by
        ext i
        have di : i ∈ A → i ∉ range h := fun hi => disjoint_right.mp d (a hi)
        simp only [mem_inter,mem_union];grind
      rw [W_union d l a,eq];ring
    _ ≤ _ := by
      rw [←sum_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (feesum h) (by positivity))
      have e3 : (3:ℝ)^h*3^(q-h)=3^q := by rw [←pow_add,Nat.add_sub_of_le hq]
      rw [div_pow,div_eq_mul_inv]
      apply le_of_eq
      conv_rhs => rw [←e3]
      ring

def reg (h : ℕ) (X : Mask) : Mask :=
  if z X = 0 then ∅ else (D h).filter (· ∣ z X)

lemma band {α : Type} (P : Finset α) (x y : α → Mask)
    (inj : Set.InjOn (fun a => (x a,y a)) P)
    {q h : ℕ} (hq : h ≤ q)
    (ok : ∀ a ∈ P, x a ⊆ range q ∧ y a ⊆ range q ∧ Disjoint (x a) (y a) ∧ 0 < z (x a))
    (gd : ∀ a ∈ P, (z (x a)).gcd (z (y a)) ∈ D h)
    {C : ℝ} (hc : 1 ≤ C)
    (tauC : ∀ a : ℕ, a ≤ 3^(5*h) → (a.divisors.card : ℝ) ≤ C*s^h) :
    ∑ a ∈ P, pay h (x a) ≤ 8*C*3^q*(((h:ℝ)+2)*(s/r)^h) := by
  let T := Ico h q
  let U := (range q).powerset.sigma fun X => reg h X ×ˢ (T \ X).powerset
  let F (a : α) : Σ _ : Mask, ℕ × Mask :=
    ⟨x a, (z (x a)).gcd (z (y a)),y a \ range h⟩
  have maps (a : α) (ha : a ∈ P) : F a ∈ U := by
    obtain ⟨xx,yy,di,pp⟩ := ok a ha
    refine mem_sigma.mpr ⟨mem_powerset.mpr xx,mem_product.mpr ⟨?_,mem_powerset.mpr ?_⟩⟩
    · unfold reg
      rw [if_neg pp.ne']
      exact mem_filter.mpr ⟨gd a ha,Nat.gcd_dvd_left _ _⟩
    · intro i hi
      have l := (mem_sdiff.mp hi).1
      exact mem_sdiff.mpr ⟨mem_Ico.mpr
        ⟨le_of_not_gt fun t => (mem_sdiff.mp hi).2 (mem_range.mpr t),mem_range.mp (yy l)⟩,
        disjoint_right.mp di l⟩
  have ii : Set.InjOn F P := by
    intro a ha b hb he
    have e1 : x a = x b := congrArg Sigma.fst he
    have e2 : ((z (x a)).gcd (z (y a)),y a \ range h) =
        ((z (x b)).gcd (z (y b)),y b \ range h) :=
      congrArg (fun t : Σ _ : Mask, ℕ × Mask => t.2) he
    obtain ⟨ed,et⟩ := Prod.mk.inj e2
    let d := (z (x a)).gcd (z (y a))
    have ld : 3^h ≤ d := (mem_Ico.mp (gd a ha)).1
    have la : z (y a) ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)
    have lb : z (y b) ≡ 0 [MOD d] := by
      unfold d
      rw [ed];exact Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)
    have f (i : α) : z (y i) = z (y i ∩ range h) + z (y i \ range h) :=
      (sum_inter_add_sum_sdiff (y i) (range h) _).symm
    have m := la.trans lb.symm
    rw [f a,f b,et] at m
    have low := (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) m).eq_of_lt_of_lt
      ((z_lt inter_subset_right).trans_le ld) ((z_lt inter_subset_right).trans_le ld)
    have ye : y a = y b := z_inj (by rw [f a,f b,et,low])
    exact inj ha hb (Prod.ext e1 ye)
  apply le_trans (injSum F (fun a => pay h a.1) (fun _ => (paid _ _).le) maps ii)
  apply le_trans _ (piece hq hc tauC)
  unfold U
  rw [sum_sigma]
  apply sum_le_sum
  intro X hx
  have d : Disjoint (range h) T := disjoint_left.mpr fun _ x' y' =>
    (not_lt_of_ge (mem_Ico.mp y').1) (mem_range.mp x')
  have e : range h ∪ T = range q := by ext;simp [T];omega
  have w : W (range q) X = W (range h) X * W T X := by
    unfold W
    rw [←e,union_sdiff_distrib,card_union_of_disjoint (d.mono sdiff_subset sdiff_subset),pow_add]
  change (∑ _ ∈ reg h X ×ˢ (T \ X).powerset, pay h X) ≤ _
  rw [sum_const,card_product,card_powerset,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,w]
  unfold reg pay nD
  rw [←show W T X = 2^(T \ X).card from rfl]
  split
  · simp
  · exact le_of_eq (by ring)

def level (X Y : Mask) : ℕ := Nat.log 3 ((z X).gcd (z Y))
lemma level_swap (X Y : Mask) : level X Y = level Y X := by
  unfold level;rw [Nat.gcd_comm]
lemma levlt {q : ℕ} {X Y : Mask} (hx : X ⊆ range q) (px : 0 < z X) :
    level X Y < q :=
  Nat.log_lt_of_lt_pow (Nat.gcd_pos_of_pos_left _ px).ne'
    (lt_of_le_of_lt (Nat.gcd_le_left _ px) (z_lt hx))

def G (h : ℕ) : ℝ := ((h:ℝ)+2)*(s/r)^h
def cost (X Y : Mask) := pay (level X Y) X + pay (level X Y) Y
lemma costpos (X Y : Mask) : 0 < cost X Y := add_pos (paid _ _) (paid _ _)
lemma cost_swap (X Y : Mask) : cost X Y = cost Y X := by
  unfold cost;rw [level_swap X Y,add_comm]

lemma mass {α : Type} (P : Finset α) (x y : α → Mask)
    (inj : Set.InjOn (fun a => (x a,y a)) P)
    {q : ℕ} (ok : ∀ a ∈ P, x a ⊆ range q ∧ y a ⊆ range q ∧ Disjoint (x a) (y a) ∧ 0 < z (x a))
    {C : ℝ} (hc : 1 ≤ C)
    (tauC : ∀ h a : ℕ, a ≤ 3^(5*h) → (a.divisors.card : ℝ) ≤ C*s^h) :
    ∑ a ∈ P, pay (level (x a) (y a)) (x a) ≤ 8*C*3^q*∑' h, G h := by
  have pr := rp
  have ps := sp
  have r0 : ‖s/r‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos (by positivity)];norm_num [r,s]
  have summ : Summable G := by
    unfold G
    simpa [add_mul] using ((summable_pow_mul_geometric_of_norm_lt_one 1 r0).add
      ((summable_geometric_of_norm_lt_one r0).mul_left 2))
  have maps : ∀ a ∈ P, level (x a) (y a) ∈ range q :=
    fun a ha => mem_range.mpr (levlt (ok a ha).1 (ok a ha).2.2.2)
  rw [←sum_fiberwise_of_maps_to maps]
  apply le_trans _ (mul_le_mul_of_nonneg_left (summ.sum_le_tsum (range q)
    (fun h _ => by unfold G;positivity)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro h hh
  refine le_trans ?_ (band (P.filter fun a => level (x a) (y a) = h) x y (inj.mono (filter_subset _ P)) (mem_range.mp hh).le
    (fun a ha => ok a (mem_filter.mp ha).1) ?_ hc (tauC h))
  · apply le_of_eq
    apply sum_congr rfl
    intro a ha
    rw [(mem_filter.mp ha).2]
  · intro a ha
    obtain ⟨i,e⟩ := mem_filter.mp ha
    rw [←e]
    exact mem_Ico.mpr
      ⟨Nat.pow_log_le_self _ (Nat.gcd_pos_of_pos_left _ (ok a i).2.2.2).ne',
        Nat.lt_pow_succ_log_self (by decide : 1<3) _⟩

/-! ## Digit comparison on a ray -/

def digit (A : Mask) (i : ℕ) : ℕ := if i ∈ A then 1 else 0
lemma d01 (A : Mask) (i : ℕ) : digit A i ≤ 1 := by unfold digit;split <;> omega
lemma dig (A : Mask) (i : ℕ) :
    z A % 3^i + 3^i*digit A i ≡ z A [MOD 3^i*3] := by
  rw [←pow_succ]
  exact (z_step A i) ▸ Nat.mod_modEq _ _

lemma expandRow {v a c : ℕ} {A B : Mask} (e : a*z B = 3^v*c*z A) (i : ℕ) :
    a*(z B % 3^(v+i)) + 3^(v+i)*(a*digit B (v+i)) ≡
      3^v*c*(z A % 3^i) + 3^(v+i)*(c*digit A i) [MOD 3^(v+i)*3] := by
  have E := ((dig B (v+i)).mul_left a)
  have F := ((dig A i).mul_left c).mul_left' (3^v)
  rw [←mul_assoc,←pow_add] at F
  rw [e,mul_assoc (3^v)] at E
  convert E.trans F.symm using 1 <;> ring

lemma liftRow {v a c : ℕ} {A B A' B' : Mask} (ha : Nat.Coprime 3 a)
    (e : a*z B = 3^v*c*z A) (e' : a*z B' = 3^v*c*z A')
    {i : ℕ} (same : z A % 3^i = z A' % 3^i) :
    z B % 3^(v+i) = z B' % 3^(v+i) ∧
    a*digit B (v+i) + c*digit A' i ≡ a*digit B' (v+i) + c*digit A i [MOD 3] := by
  have b : z B % 3^(v+i) = z B' % 3^(v+i) := by
    apply Nat.ModEq.cancel_left_of_coprime (ha.pow_left (v+i))
    rw [e,e',pow_add,mul_assoc,mul_assoc]
    exact ((show z A ≡ z A' [MOD 3^i] from same).mul_left c).mul_left' _
  refine ⟨b,?_⟩
  have f := expandRow e i
  rw [same,b] at f
  have g := expandRow e' i
  apply Nat.ModEq.mul_left_cancel' (by positivity : 3^(v+i) ≠ 0)
  rw [mul_add,mul_add]
  apply Nat.ModEq.add_left_cancel' (a*(z B' % 3^(v+i)) + 3^v*c*(z A' % 3^i))
  rw [add_add_add_comm, add_add_add_comm (a*(z B' % 3^(v+i))) (3^v*c*(z A' % 3^i))]
  simpa only [add_comm,add_assoc,add_left_comm] using f.add g.symm

lemma orient {v a c : ℕ} {A B : Mask} (ha : Nat.Coprime 3 a) (hc : ¬3 ∣ c)
    (pa : 0 < z A) (di : Disjoint A B) (e : a*z B = 3^v*c*z A) :
    0 < v ∧ a ≡ c [MOD 3] := by
  have ne : A.Nonempty := nonempty_iff_ne_empty.mpr (by rintro rfl;simp [z] at pa)
  let i := A.min' ne
  have im : i ∈ A := A.min'_mem ne
  have hf : z A % 3^i = z ∅ % 3^i := by
    have d : 3^i ∣ z A := dvd_sum fun j hj => Nat.pow_dvd_pow _ (A.min'_le j hj)
    rw [Nat.mod_eq_zero_of_dvd d]
    simp [z]
  have h := (liftRow (B':=∅) ha e (by simp [z]) hf).2
  simp only [digit,notMem_empty,if_false,if_pos im,mul_zero,add_zero,zero_add,mul_one] at h
  by_cases k : v+i ∈ B
  · rw [if_pos k,mul_one] at h
    exact ⟨Nat.pos_of_ne_zero (by rintro rfl;exact disjoint_left.mp di im (by simpa using k)),h⟩
  · rw [if_neg k,mul_zero] at h
    exact (hc (Nat.modEq_zero_iff_dvd.mp h.symm)).elim

lemma zeros {v a c : ℕ} {A B : Mask} (ha : Nat.Coprime 3 a)
    (e : a*z B = 3^v*c*z A) : Disjoint B (range v) := by
  have d : 3^v ∣ z B := (ha.pow_left v).dvd_of_dvd_mul_left
    (by rw [e];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have he : z (B ∩ range v) = z ∅ := by
    rw [←z_mod,Nat.mod_eq_zero_of_dvd d];simp [z]
  exact disjoint_iff_inter_eq_empty.mpr (z_inj he)

def free (v h : ℕ) (A B : Mask) : Mask :=
  (range h).filter fun i => i ∉ B ∧ digit A i = digit B (v+i)

lemma splitRow {v a c : ℕ} {A B A' B' : Mask} (ha : Nat.Coprime 3 a)
    (eq : a ≡ c [MOD 3]) (vp : 0 < v)
    (di : Disjoint A B) (di' : Disjoint A' B')
    (e : a*z B = 3^v*c*z A) (e' : a*z B' = 3^v*c*z A')
    {i h : ℕ} (ih : i < h) (same : z A % 3^i = z A' % 3^i)
    (diff : digit A i ≠ digit A' i) :
    i ∈ free v h A B ∧ i ∈ free v h A' B' := by
  obtain ⟨b,hb⟩ := liftRow ha e e' same
  have f : a*(digit B (v+i)+digit A' i) ≡ a*(digit B' (v+i)+digit A i) [MOD 3] := by
    rw [mul_add,mul_add]
    exact ((Nat.ModEq.refl _).add (eq.mul_right _)).trans
      (hb.trans ((Nat.ModEq.refl _).add (eq.symm.mul_right _)))
  have d := d01 A i
  have d' := d01 A' i
  have k := d01 B (v+i)
  have k' := d01 B' (v+i)
  have w := (Nat.ModEq.cancel_left_of_coprime ha f).eq_of_lt_of_lt (by omega) (by omega)
  rw [z_mod,z_mod] at b
  have lm := z_inj b
  have iff : i ∈ B ↔ i ∈ B' := by
    have it : i < v+i := by omega
    simpa [it] using (show i ∈ B ∩ range (v+i) ↔ i ∈ B' ∩ range (v+i) by rw [lm])
  have no : i ∉ B := by
    intro ib
    have xa := disjoint_right.mp di ib
    have ya := disjoint_right.mp di' (iff.mp ib)
    simp [digit,xa,ya] at diff
  exact ⟨mem_filter.mpr ⟨mem_range.mpr ih,no,by omega⟩,
    mem_filter.mpr ⟨mem_range.mpr ih,mt iff.mpr no,by omega⟩⟩

/-! ## Charging free positions to the two masks -/

lemma overlap (v h : ℕ) {A B : Mask} (dis : Disjoint A B) :
    (free v h A B).card + hits (min h v) (Ico (min h v) h) (B ∩ range h)
      ≤ (range h \ A).card + min h v := by
  let F := free v h A B
  have fs : F ⊆ range h := filter_subset _ _
  rcases le_total h v with hv|vh
  · rw [min_eq_left hv, Ico_self]
    simp only [hits,filter_empty,card_empty,add_zero]
    apply le_trans (card_le_card fs)
    rw [card_range]
    omega
  rw [min_eq_right vh]
  let L := A ∩ range h
  let K := B ∩ range h
  let J := (Ico v h).filter fun i => i ∈ K ∧ i+v ∈ K
  have jp : J ⊆ B := fun i hi => (mem_inter.mp (mem_filter.mp hi).2.1).1
  have fj : Disjoint (F ∩ L) J := disjoint_left.mpr fun _ x y =>
    (mem_filter.mp (mem_inter.mp x).1).2.1 (jp y)
  have size : (F ∩ L).card + J.card ≤ K.card + v := by
    have f : ∀ i ∈ F ∩ L ∪ J, v+i ∈ B ∩ range (h+v) := by
      intro i hi
      rcases mem_union.mp hi with a|a
      · obtain ⟨ix,ia⟩ := mem_inter.mp a
        have lt := mem_range.mp (fs ix)
        have eq := (mem_filter.mp ix).2.2
        have mem : i ∈ A := (mem_inter.mp ia).1
        have ib : v+i ∈ B := by
          by_contra ht
          simp [digit,mem,ht] at eq
        exact mem_inter.mpr ⟨ib,mem_range.mpr (by omega)⟩
      · have val := (mem_inter.mp (mem_filter.mp a).2.2)
        exact mem_inter.mpr ⟨by rw [add_comm];exact val.1,mem_range.mpr (by have := mem_range.mp val.2;omega)⟩
    rw [←card_union_of_disjoint fj]
    have ub : B ∩ range (h+v) ⊆ K ∪ Ico h (h+v) := by
      intro i hi
      simp only [mem_inter,mem_range] at hi
      simp [K,hi];omega
    apply le_trans (card_le_card_of_injOn (v+·) f (fun _ _ _ _ e => Nat.add_left_cancel e))
    apply le_trans (card_le_card ub)
    apply le_trans (card_union_le _ _)
    simp
  have low : (F ∪ L) ⊆ (range h \ B) := by
    intro i hi
    rcases mem_union.mp hi with a|a
    · exact mem_sdiff.mpr ⟨fs a,(mem_filter.mp a).2.1⟩
    · exact mem_sdiff.mpr ⟨(mem_inter.mp a).2,disjoint_left.mp dis (mem_inter.mp a).1⟩
  have a : (range h \ A).card + L.card = h := by
    unfold L
    rw [inter_comm,card_sdiff_add_card_inter,card_range]
  have b : (range h \ B).card + K.card = h := by
    unfold K
    rw [inter_comm,card_sdiff_add_card_inter,card_range]
  have c := card_le_card low
  have d := card_union_add_card_inter F L
  change F.card + J.card ≤ _
  omega

lemma payfree {v h : ℕ} (vp : 0 < v) {A B : Mask} (dis : Disjoint A B)
    (low : Disjoint B (range v)) :
    (2:ℝ)^(free v h A B).card ≤ pay h A + pay h B := by
  let m := min h v
  let j := hits m (Ico m h) (B ∩ range h)
  let f := (free v h A B).card
  have cf : f+j ≤ (range h \ A).card+m := overlap _ _ dis
  have pr := rp
  have pt := tp
  rcases le_or_gt ((2:ℝ)^f) (W (range h) A*(r^h)⁻¹) with enough|short
  · apply enough.trans
    apply le_trans _ (le_add_of_nonneg_right (paid _ _).le)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => tilt_nn _ _ _))) (Wpos _ _).le
  have base : (11/10:ℝ)^j ≤ r^h*(11/10)^m := by
    rcases le_total j m with lm|lm
    · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 11/10) lm).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ r1.le))
    have hj : (2:ℝ)^(j-m) ≤ r^h := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^f)
      rw [←pow_add]
      apply le_trans (b:=W (range h) A)
      · unfold W
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      · rw [←div_eq_mul_inv] at short
        exact ((div_lt_iff₀ (by positivity)).mp short).le
    rw [←Nat.sub_add_cancel lm,pow_add]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by norm_num)
      (by norm_num : (11/10:ℝ) ≤ 2) _).trans hj) (by positivity)
  have ep : 1 ≤ fee h (B ∩ range h) := by
    have d : Disjoint (B ∩ range h) (range m) := low.mono inter_subset_left
      (range_mono (min_le_right _ _))
    let i := min h (v-1)
    have ih : i ∈ range (h+1) := mem_range.mpr (by unfold i;omega)
    have im : min h (i+1) = m := by unfold i m;omega
    have b : 1 ≤ r^h*tilt h m (B ∩ range h) := by
      rw [tilt,if_pos d,←mul_assoc,show t = (11/10:ℝ)⁻¹ by norm_num [t],inv_pow,
        ←div_eq_mul_inv,one_le_div (by positivity)]
      exact base
    unfold fee
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [←im] at b
    exact b.trans (mul_le_mul_of_nonneg_left
      (single_le_sum (f:=fun a => tilt h (min h (a+1)) (B ∩ range h))
        (fun _ _ => tilt_nn _ _ _) ih) (by positivity))
  apply le_trans _ (le_add_of_nonneg_left (paid _ _).le)
  have sf : free v h A B ⊆ range h \ B := fun _ h' =>
    mem_sdiff.mpr ⟨(mem_filter.mp h').1,(mem_filter.mp h').2.1⟩
  apply le_trans (b:=W (range h) B)
  · exact pow_le_pow_right₀ (by norm_num) (card_le_card sf)
  · exact le_mul_of_one_le_right (Wpos _ _).le ep

/-! ## Binary cylinders -/

def cube (v n : ℕ) (A B : Mask) : Finset Mask :=
  let F := free v n A B
  ((range n \ F).powerset).image (fun T => T ∪ (A ∩ F))

lemma cubeSize (v n : ℕ) (A B : Mask) :
    (cube v n A B).card * 2^(free v n A B).card = 2^n := by
  let F := free v n A B
  have sub : F ⊆ range n := filter_subset _ _
  have ext (t : Mask) (ht : t ∈ (range n \ F).powerset) : (t ∪ (A ∩ F)) \ F = t := by
    ext i
    have d : i ∈ t → i ∉ F := fun h => (mem_sdiff.mp (mem_powerset.mp ht h)).2
    simp only [mem_sdiff,mem_union,mem_inter]
    grind
  have inj : Set.InjOn (fun T => T ∪ (A ∩ F)) ((range n \ F).powerset : Finset Mask) := by
    intro x hx y hy e
    simpa only [ext x hx,ext y hy] using congrArg (· \ F) e
  change (((range n \ F).powerset).image (fun T => T ∪ (A ∩ F))).card * 2^F.card = _
  rw [card_image_of_injOn inj,card_powerset,←pow_add,card_sdiff_of_subset sub,
      Nat.sub_add_cancel (card_le_card sub),card_range]

lemma cubeSub (v n : ℕ) (A B : Mask) : cube v n A B ⊆ (range n).powerset := by
  intro X hx
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
  exact mem_powerset.mpr (union_subset ((mem_powerset.mp ht).trans sdiff_subset)
    (inter_subset_right.trans (filter_subset _ _)))

lemma fixedDigit {v n i : ℕ} {A B Z : Mask} (hz : Z ∈ cube v n A B)
    (hi : i ∈ free v n A B) : digit Z i = digit A i := by
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hz
  have nt : i ∉ T := fun h => (mem_sdiff.mp (mem_powerset.mp ht h)).2 hi
  simp [digit,hi,nt]

lemma cubeMod {v a c : ℕ} {A B A' B' : Mask} (ha : Nat.Coprime 3 a)
    (eq : a ≡ c [MOD 3]) (vp : 0 < v) (di : Disjoint A B) (di' : Disjoint A' B')
    (e : a*z B = 3^v*c*z A) (e' : a*z B' = 3^v*c*z A')
    {n : ℕ} {Z : Mask} (hz : Z ∈ cube v n A B) (hz' : Z ∈ cube v n A' B') :
    z A % 3^n = z A' % 3^n := by
  suffices ∀ i ≤ n, z A % 3^i = z A' % 3^i from this _ le_rfl
  intro i
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    intro h
    have same := ih (by omega)
    have digit' : digit A i = digit A' i := by
      by_contra ht
      obtain ⟨u,w⟩ := splitRow ha eq vp di di' e e' h same ht
      exact ht ((fixedDigit hz u).symm.trans (fixedDigit hz' w))
    unfold digit at digit'
    rw [z_step,z_step,same,digit']

lemma paynext {v h : ℕ} (vp : 0 < v) {A B : Mask} (dis : Disjoint A B)
    (low : Disjoint B (range v)) (lv : level A B = h) :
    (2:ℝ)^(free v (h+1) A B).card ≤ 2*cost A B := by
  have sub : free v (h+1) A B ⊆ insert h (free v h A B) := by
    intro i hi
    have e := mem_range.mp (mem_filter.mp hi).1
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|a
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr a,(mem_filter.mp hi).2⟩)
  unfold cost
  rw [lv]
  apply le_trans _ (mul_le_mul_of_nonneg_left (payfree vp dis low) (by norm_num : (0:ℝ) ≤ 2))
  rw [←pow_succ']
  exact pow_le_pow_right₀ (by norm_num) ((card_le_card sub).trans (card_insert_le _ _))

lemma collapse {v a c : ℕ} {A B : Mask} (pa : 0 < a) (co : a.Coprime (3^v*c))
    (e : a*z B = 3^v*c*z A) :
    z A = a*Nat.gcd (z A) (z B) ∧ z B = 3^v*c*Nat.gcd (z A) (z B) := by
  have d : a ∣ z A := co.dvd_of_dvd_mul_left (by rw [←e];exact dvd_mul_right _ _)
  obtain ⟨k,ek⟩ := d
  rw [ek] at e
  have b : z B = 3^v*c*k := Nat.eq_of_mul_eq_mul_left pa (by rw [e];ring)
  rw [ek,b,Nat.gcd_mul_right,co.gcd_eq_one]
  simp

lemma unique {v a c h : ℕ} {A B A' B' : Mask} (pa : 0 < a) (co : a.Coprime (3^v*c))
    (ha : Nat.Coprime 3 a) (eq : a ≡ c [MOD 3]) (vp : 0 < v)
    (di : Disjoint A B) (di' : Disjoint A' B')
    (e : a*z B = 3^v*c*z A) (e' : a*z B' = 3^v*c*z A')
    (lv : level A B = h) (lv' : level A' B' = h)
    {Z : Mask} (hz : Z ∈ cube v (h+1) A B) (hz' : Z ∈ cube v (h+1) A' B') :
    A = A' ∧ B = B' := by
  have m := cubeMod ha eq vp di di' e e' hz hz'
  obtain ⟨fa,fb⟩ := collapse pa co e
  obtain ⟨ga,gb⟩ := collapse pa co e'
  conv_lhs at m => rw [fa]
  conv_rhs at m => rw [ga]
  have lt : Nat.gcd (z A) (z B) < 3^(h+1) := by
    rw [←lv];exact Nat.lt_pow_succ_log_self (by decide : 1<3) _
  have lt' : Nat.gcd (z A') (z B') < 3^(h+1) := by
    rw [←lv'];exact Nat.lt_pow_succ_log_self (by decide : 1<3) _
  have d := (Nat.ModEq.cancel_left_of_coprime (ha.pow_left (h+1)) m).eq_of_lt_of_lt lt lt'
  exact ⟨z_inj (fa.trans ((congrArg (a*·) d).trans ga.symm)),
    z_inj (fb.trans ((congrArg (3^v*c*·) d).trans gb.symm))⟩

lemma cylinder {α : Type} (P : Finset α) (x y : α → Mask)
    (inj : Set.InjOn (fun i => (x i,y i)) P)
    {v a c h : ℕ} (pa : 0 < a) (co : a.Coprime (3^v*c))
    (ha : Nat.Coprime 3 a) (eq : a ≡ c [MOD 3]) (vp : 0 < v)
    (di : ∀ i ∈ P, Disjoint (x i) (y i))
    (eqs : ∀ i ∈ P, a*z (y i) = 3^v*c*z (x i))
    (lv : ∀ i ∈ P, level (x i) (y i) = h) :
    ∑ i ∈ P, (cost (x i) (y i))⁻¹ ≤ 2 := by
  let C := fun i => cube v (h+1) (x i) (y i)
  have pd : (P : Set α).PairwiseDisjoint C := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro T ht ht'
    obtain ⟨l,m⟩ := unique pa co ha eq vp (di i hi) (di j hj)
      (eqs i hi) (eqs j hj) (lv i hi) (lv j hj) ht ht'
    exact ne (inj hi hj (Prod.ext l m))
  have sub : P.biUnion C ⊆ (range (h+1)).powerset := by
    intro T ht
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp ht
    exact cubeSub v (h+1) (x i) (y i) hit
  have n := card_le_card sub
  rw [card_biUnion pd,card_powerset,card_range] at n
  have nr : ∑ i ∈ P, ((C i).card:ℝ) ≤ 2^(h+1) := by exact_mod_cast n
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(h+1))
  rw [sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left nr (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have ef : (2:ℝ)^(h+1) = ((C i).card:ℝ) * 2^(free v (h+1) (x i) (y i)).card :=
    by exact_mod_cast (cubeSize v (h+1) (x i) (y i)).symm
  have b := paynext vp (di i hi) (zeros ha (eqs i hi)) (lv i hi)
  rw [inv_mul_le_iff₀ (costpos _ _),ef]
  apply le_trans (mul_le_mul_of_nonneg_left b (by positivity))
  exact le_of_eq (by ring)

/-! ## The sum of reciprocal costs -/

lemma permute {α : Type} {P : Finset α} {x y : α → Mask}
    (inj : Set.InjOn (fun i => (x i,y i)) P) : Set.InjOn (fun i => (y i,x i)) P :=
  fun _ ha _ hb e => inj ha hb (congrArg Prod.swap e)

lemma ray {α : Type} (P : Finset α) (x y : α → Mask)
    (inj : Set.InjOn (fun i => (x i,y i)) P)
    {q a b : ℕ} (pa : 0 < a) (pb : 0 < b) (co : a.Coprime b)
    (ha : Nat.Coprime 3 a) (xp : ∀ i ∈ P, 0 < z (x i))
    (ok : ∀ i ∈ P, Disjoint (x i) (y i))
    (eqs : ∀ i ∈ P, a*z (y i) = b*z (x i))
    (lt : ∀ i ∈ P, level (x i) (y i) < q) :
    ∑ i ∈ P, (cost (x i) (y i))⁻¹ ≤ 2*(q:ℝ) := by
  rcases P.eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,sum_empty]; positivity
  obtain ⟨v,c,hc,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pb.ne' 3 (by decide)
  obtain ⟨vp,e⟩ := orient ha hc (xp j hj) (ok j hj) (eqs j hj)
  have m : ∀ i ∈ P, level (x i) (y i) ∈ range q := fun i hi => mem_range.mpr (lt i hi)
  rw [←sum_fiberwise_of_maps_to m]
  apply le_trans (b:=∑ _ ∈ range q, (2:ℝ))
  · apply sum_le_sum
    intro h _
    apply cylinder _ x y (inj.mono (filter_subset _ _)) pa co ha e vp
    · exact fun i hi => ok i (mem_filter.mp hi).1
    · exact fun i hi => eqs i (mem_filter.mp hi).1
    · exact fun _ hi => (mem_filter.mp hi).2
  · simp [mul_comm]

def same (X Y U V : Mask) : Prop := z U * z Y = z X * z V

instance (X Y U V : Mask) : Decidable (same X Y U V) := by unfold same;infer_instance

lemma same_flip (X Y U V : Mask) : same X Y U V ↔ same U V X Y := eq_comm

lemma ray_sum {α : Type} (P : Finset α) (x y : α → Mask)
    (inj : Set.InjOn (fun i => (x i,y i)) P)
    {q : ℕ} (xp : ∀ i ∈ P, 0 < z (x i)) (yp : ∀ i ∈ P, 0 < z (y i))
    (ok : ∀ i ∈ P, Disjoint (x i) (y i))
    (lt : ∀ i ∈ P, level (x i) (y i) < q) {i : α} (hi : i ∈ P) :
    ∑ j ∈ P with same (x i) (y i) (x j) (y j), (cost (x j) (y j))⁻¹ ≤ 2*(q:ℝ) := by
  let d := Nat.gcd (z (x i)) (z (y i))
  let a := z (x i) / d
  let b := z (y i) / d
  have p := xp i hi
  have g := yp i hi
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ p
  have ha : d*a = z (x i) := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : d*b = z (y i) := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have pa : 0 < a := Nat.pos_of_mul_pos_left (ha.symm ▸ p)
  have pb : 0 < b := Nat.pos_of_mul_pos_left (hb.symm ▸ g)
  have co : a.Coprime b := Nat.coprime_div_gcd_div_gcd dp
  let R := P.filter fun j => same (x i) (y i) (x j) (y j)
  have sub : ∀ j ∈ R, j ∈ P := fun _ h => (mem_filter.mp h).1
  have eqs (j : α) (hj : j ∈ R) : a*z (y j) = b*z (x j) := by
    have e : z (x j) * z (y i) = z (x i) * z (y j) := (mem_filter.mp hj).2
    exact Nat.eq_of_mul_eq_mul_left dp (by rw [←mul_assoc,ha,←mul_assoc,hb,←e,mul_comm (z (x j))])
  have p3 : Nat.Prime 3 := by decide
  rcases (show Nat.Coprime 3 a ∨ 3 ∣ a by rw [p3.coprime_iff_not_dvd]; tauto) with h|h
  · exact ray R x y (inj.mono sub) pa pb co h (fun j hj => xp j (sub j hj))
      (fun j hj => ok j (sub j hj)) eqs (fun j hj => lt j (sub j hj))
  · have hb' := p3.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ b from fun e =>
      p3.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd h e))
    simp_rw [cost_swap (x _) (y _)]
    exact ray R y x ((permute inj).mono sub) pb pa co.symm hb' (fun j hj => yp j (sub j hj))
      (fun j hj => (ok j (sub j hj)).symm) (fun j hj => (eqs j hj).symm)
      (fun j hj => by rw [level_swap];exact lt j (sub j hj))

/-! ## Counting coincidences -/

lemma reciprocals {α : Type} (P : Finset α) (R : α → α → Prop)
    [∀ i, DecidablePred (R i)] (symm : ∀ i j, R i j ↔ R j i)
    (w : α → ℝ) (pos : ∀ i, 0 < w i) (K : ℝ)
    (rows : ∀ i ∈ P, ∑ j ∈ P with R i j, (w j)⁻¹ ≤ K) :
    ((∑ i ∈ P, (P.filter (R i)).card:ℕ) : ℝ) ≤ 2*K*∑ i ∈ P, w i := by
  let f (i j : α) : ℝ := if R i j then w i*(w j)⁻¹ else 0
  have b : ∑ i ∈ P, ∑ j ∈ P, f i j ≤ K*∑ i ∈ P, w i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    unfold f
    rw [←sum_filter,←mul_sum,mul_comm K]
    exact mul_le_mul_of_nonneg_left (rows i hi) (pos i).le
  push_cast
  calc
    _ ≤ ∑ i ∈ P, ∑ j ∈ P, (f i j + f j i) := by
      apply sum_le_sum
      intro i _
      have e : ((P.filter (R i)).card:ℝ) = ∑ j ∈ P, if R i j then (1:ℝ) else 0 := by simp
      rw [e]
      apply sum_le_sum
      intro j _
      unfold f
      by_cases h : R i j
      · rw [if_pos h,if_pos h,if_pos ((symm i j).mp h)]
        have p := pos i
        have q := pos j
        field_simp
        nlinarith [sq_nonneg (w i - w j)]
      · rw [if_neg h,if_neg h,if_neg (mt (symm i j).mpr h)]
        simp
    _ ≤ _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f:=fun i j => f j i)]
      linarith

def X {q : ℕ} (a : Fin 3) (w : Fin q → Fin 3) : Mask :=
  (univ.filter fun i => w i = a).image Fin.val

lemma zX {q : ℕ} (a : Fin 3) (w : Fin q → Fin 3) :
    z (X a w) = ∑ i, if w i = a then 3^i.val else 0 := by
  unfold z X
  rw [sum_image (Fin.val_injective.injOn)]
  exact sum_filter _ _

lemma Xin {q : ℕ} (a : Fin 3) (w : Fin q → Fin 3) (i : Fin q) :
    i.val ∈ X a w ↔ w i = a := by
  simp [X,Fin.val_inj]

lemma Xsub {q : ℕ} (a : Fin 3) (w : Fin q → Fin 3) : X a w ⊆ range q := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr j.isLt

lemma Xdis {q : ℕ} (w : Fin q → Fin 3) : Disjoint (X 1 w) (X 2 w) := by
  apply disjoint_left.mpr
  intro i h k
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have e := (mem_filter.mp hj).2
  have f := (Xin _ _ j).mp k
  exact (by decide : (1:Fin 3) ≠ 2) (e.symm.trans f)

lemma Xinj {q : ℕ} : Function.Injective (fun w : Fin q → Fin 3 => (X 1 w,X 2 w)) := by
  intro w v eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  funext i
  have x : w i = 1 ↔ v i = 1 := by rw [←Xin,←Xin,a]
  have y : w i = 2 ↔ v i = 2 := by rw [←Xin,←Xin,b]
  omega

def words (q : ℕ) := univ.filter fun w : Fin q → Fin 3 =>
  0 < z (X 1 w) ∧ z (X 1 w)%2 = z (X 2 w)%2 ∧ (z (X 2 w)).Coprime ((3^q-1)/2)

def energy (q : ℕ) := ∑ u ∈ words q, ((words q).filter fun w =>
    same (X 1 u) (X 2 u) (X 1 w) (X 2 w)).card

lemma bound {C : ℝ} (hc : 1 ≤ C)
    (tauC : ∀ h a : ℕ, a ≤ 3^(5*h) → (a.divisors.card : ℝ) ≤ C*s^h)
    (q : ℕ) (hq : 2 ≤ q) :
    (energy q:ℝ) ≤ (64*C*∑' h, G h) * q * 3^q := by
  have xp : ∀ w ∈ words q, 0 < z (X 1 w) := fun _ h => (mem_filter.mp h).2.1
  have yp : ∀ w ∈ words q, 0 < z (X 2 w) := by
    intro w hw
    have e := (mem_filter.mp hw).2.2.2.gcd_eq_one
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.gcd_zero_left] at e
    have g : 9 ≤ 3^q := Nat.pow_le_pow_right (by decide : 0<3) hq
    omega
  have inj := (Xinj (q:=q)).injOn (s:=(words q : Set (Fin q → Fin 3)))
  apply le_trans (reciprocals (words q) (fun u w => same (X 1 u) (X 2 u) (X 1 w) (X 2 w))
    (fun _ _ => same_flip _ _ _ _) (fun w => cost (X 1 w) (X 2 w)) (fun _ => costpos _ _)
    (2*q) (fun _ hi => ray_sum (words q) (X 1) (X 2) inj xp yp
      (fun _ _ => Xdis _) (fun _ hj => levlt (Xsub _ _) (xp _ hj)) hi))
  have a := mass (words q) (X 1) (X 2) inj
    (fun i hi => ⟨Xsub _ _,Xsub _ _,Xdis _,xp i hi⟩) hc tauC
  have b := mass (words q) (X 2) (X 1) (permute inj)
    (fun i hi => ⟨Xsub _ _,Xsub _ _,(Xdis _).symm,yp i hi⟩) hc tauC
  simp_rw [level_swap (X 2 _) (X 1 _)] at b
  unfold cost
  rw [sum_add_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity))
  exact le_of_eq (by ring)

lemma estimate : ∃ C : ℕ, ∀ N : ℕ,
    let I := (range N).filter fun q => Nat.Prime q ∧ 3^54 ≤ q
    (∑ q ∈ I, (energy q : ℝ) / ((q:ℝ)^2 * 3^q)) ≤ (C:ℝ)*(∑ q ∈ I, 1/(q:ℝ)) := by
  obtain ⟨B,hb,d⟩ := tau
  obtain ⟨C,c⟩ := exists_nat_ge (64*B*∑' h, G h)
  refine ⟨C,?_⟩
  intro N I
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have p := (mem_filter.mp hq).2.1
  have qpos := p.pos
  have h := (bound hb d q p.two_le).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right c (by positivity)) (by positivity))
  apply (div_le_iff₀ (by positivity)).mpr
  apply h.trans
  apply le_of_eq
  field_simp

end TernaryRay
end

theorem OMA.solution : OMA.R_oeis_a110081_R2_H2_R1.H1 := by
  unfold OMA.R_oeis_a110081_R2_H2_R1.H1
  simpa only [TernaryRay.energy, TernaryRay.words, TernaryRay.same, TernaryRay.zX]
    using TernaryRay.estimate
