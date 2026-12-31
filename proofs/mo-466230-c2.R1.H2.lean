import OMAReductions.R_mo_466230_c2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Preserves upstream credit: @MonMothma1ABY (reduction)

namespace EnergyBox
noncomputable section
open Finset Real
open scoped Classical

abbrev Triple (α : Type) := α × α × α
abbrev Family := (p : ℕ) → Finset (ZMod p)

def red (p : ℕ) (x : Triple ℕ) : Triple (ZMod p) :=
  (x.1, x.2.1, x.2.2)

def box (n : ℕ) := range n ×ˢ range n ×ˢ range n

lemma box_card (n : ℕ) : (box n).card = n ^ 3 := by
  simp [box, pow_three]

def good {p : ℕ} (S : Finset (ZMod p)) (x : Triple (ZMod p)) : Prop :=
  x.1 ∈ S ∧ x.2.1 ∈ S ∧ x.2.2 ∈ S ∧ x.1 + x.2.1 - x.2.2 ∈ S

lemma good_card {p : ℕ} [NeZero p] (S : Finset (ZMod p)) :
    (univ.filter (good S)).card = S.addEnergy S := by
  unfold addEnergy
  refine card_bij (fun x _ => ((x.1, x.2.2), (x.2.1, x.1 + x.2.1 - x.2.2))) ?_ ?_ ?_
  · rintro ⟨a,b,c⟩ hx
    obtain ⟨ha,hb,hc,hd⟩ := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha,hc⟩,
      mem_product.mpr ⟨hb,hd⟩⟩, ?_⟩
    change a + b = c + (a + b - c)
    abel
  · rintro ⟨a,b,c⟩ _ ⟨d,e,f⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.2.1 h.1.2)
  · rintro ⟨⟨a,c⟩,b,d⟩ hx
    simp only [mem_filter, mem_product] at hx
    obtain ⟨⟨⟨ha,hc⟩,hb,hd⟩,he⟩ := hx
    have h : a + b - c = d := by rw [he, add_sub_cancel_left]
    refine ⟨(a,b,c), mem_filter.mpr ⟨mem_univ _, ha,hb,hc,?_⟩, ?_⟩
    · change a + b - c ∈ S
      rwa [h]
    · simp [h]

def gain (R : Family) (p : ℕ) : ℝ :=
  (p : ℝ)^3 / ((R p).addEnergy (R p) : ℝ) - 1

def kernel (R : Family) (p : ℕ) (x : Triple (ZMod p)) : ℝ :=
  if good (R p) x then gain R p else -1

def cost (D : ℕ) := (2 * D)^4 + 64 * D

lemma ratio_bound {p r e D : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r) (hrp : r ≤ p)
    (he : 1 ≤ e) (hD : 0 ≤ D) (hl : p ≤ r + D) (hc : r^4 ≤ p * e) :
    (p^3 / e - 1) * p ≤ (2 * D)^4 + 64 * D := by
  have ep : 0 < e := by linarith
  have pp : 0 < p := by linarith
  rw [div_sub_one ep.ne', div_mul_eq_mul_div, div_le_iff₀ ep]
  by_cases h : p ≤ 2 * D
  · calc
      _ ≤ p^4 := by linarith only [mul_nonneg ep.le pp.le]
      _ ≤ (2 * D)^4 := by gcongr
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left he (pow_nonneg (show 0 ≤ 2 * D by positivity) 4),
        mul_nonneg hD ep.le]
  have h4 : p^4 ≤ (2*r)^4 := by gcongr <;> linarith
  have h3 : p^3 ≤ 16 * e := by
    refine le_of_mul_le_mul_left ?_ pp
    linarith only [h4, hc]
  have ht : p^3 + p^2*r + p*r^2 + r^3 ≤ 4*p^3 := by
    have h1 : p^2*r ≤ p^2*p := by gcongr
    have h2 : p*r^2 ≤ p*p^2 := by gcongr
    have h₃ : r^3 ≤ p^3 := by gcongr
    linarith
  calc
    _ ≤ (p-r)*(p^3 + p^2*r + p*r^2 + r^3) := by linarith only [hc]
    _ ≤ D * (4 * (16 * e)) := by
      refine mul_le_mul ?_ ?_ (by positivity) hD
      · linarith only [hl]
      · linarith only [ht,h3]
    _ ≤ _ := by linarith only [mul_nonneg (pow_nonneg (show 0 ≤ 2 * D by positivity) 4) ep.le]

lemma local_bounds {R : Family} {p D : ℕ} [NeZero p]
    (hs : 0 < (R p).card) (hd : p ≤ (R p).card + D) :
    0 ≤ gain R p ∧ gain R p * p ≤ (cost D : ℝ) ∧
    (1 + gain R p) * ((R p).addEnergy (R p) : ℝ) = (p : ℝ)^3 ∧
    ∀ x, |kernel R p x| ≤ (p : ℝ)^3 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have he : (1 : ℝ) ≤ ((R p).addEnergy (R p) : ℝ) := by
    exact_mod_cast show 1 ≤ (R p).addEnergy (R p) from addEnergy_self_pos (card_pos.mp hs)
  have ep : (0 : ℝ) < ((R p).addEnergy (R p) : ℝ) := by linarith
  have hu : ((R p).addEnergy (R p) : ℝ) ≤ (p : ℝ)^3 := by
    rw [← good_card]
    exact_mod_cast (card_filter_le univ (good (R p))).trans_eq
      (show (univ : Finset (Triple (ZMod p))).card = p^3 by
        simp [Triple, ZMod.card, pow_three])
  have hn : 0 ≤ gain R p := sub_nonneg.mpr ((one_le_div ep).mpr hu)
  refine ⟨hn, ?_, ?_, ?_⟩
  · have hc := card_sq_le_card_mul_addEnergy (R p) (R p) univ
    simp only [mem_univ, filter_true, card_product, card_univ, ZMod.card] at hc
    have hr : (R p).card ≤ p := by simpa [ZMod.card] using card_le_univ (R p)
    unfold gain cost
    push_cast
    refine ratio_bound (r := ((R p).card : ℝ)) (D := (D : ℝ)) hp (by positivity)
      (by exact_mod_cast hr) he (by positivity) (by exact_mod_cast hd) ?_
    exact_mod_cast show (R p).card ^ 4 ≤ p * (R p).addEnergy (R p) by
      convert hc using 1 <;> ring
  · unfold gain
    rw [show ∀ u : ℝ, 1 + (u - 1) = u from fun u => by ring, div_mul_cancel₀ _ ep.ne']
  · intro x
    unfold kernel
    split
    · rw [abs_of_nonneg hn]
      exact (sub_le_self _ zero_le_one).trans (div_le_self (by positivity) he)
    · rw [abs_neg, abs_one]
      exact one_le_pow₀ hp

lemma moments {R : Family} {p : ℕ} [NeZero p]
    (h : (1 + gain R p) * ((R p).addEnergy (R p) : ℝ) = (p : ℝ)^3) :
    (∑ x, kernel R p x) = 0 ∧
    (∑ x, kernel R p x * kernel R p x) = (p : ℝ)^3 * gain R p := by
  have hc : (Fintype.card (Triple (ZMod p)) : ℝ) = (p : ℝ)^3 := by
    simp [Triple, ZMod.card, pow_three]
  have hi : ∀ x, kernel R p x = (if good (R p) x then 1 + gain R p else 0) - 1 := by
    intro x
    unfold kernel
    split <;> ring
  have hz : (∑ x, kernel R p x) = 0 := by
    simp_rw [hi]
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, good_card, card_univ,
      nsmul_eq_mul, nsmul_eq_mul, hc]
    linarith only [h]
  refine ⟨hz, ?_⟩
  have hi' : ∀ x, kernel R p x * kernel R p x =
      (gain R p - 1) * kernel R p x + gain R p := by
    intro x
    unfold kernel
    split <;> ring
  simp_rw [hi']
  rw [sum_add_distrib, ← mul_sum, hz, sum_const, card_univ, nsmul_eq_mul, hc, mul_zero, zero_add]

-- Complete periods in each of the three coordinates.
lemma periods (q d : ℕ) [NeZero d] (f : ZMod d → ℝ) :
    (∑ i ∈ range (q*d), f i) = (q : ℝ) * ∑ i, f i := by
  have base : (∑ i ∈ range d, f i) = ∑ i, f i := by
    refine sum_bij (fun i _ => (i : ZMod d)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj e
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
        ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val e
    · intro i _
      exact ⟨i.val, mem_range.mpr i.val_lt, ZMod.natCast_zmod_val i⟩
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, base,
      Nat.cast_succ, add_mul, one_mul]

lemma cube_periods (q d : ℕ) [NeZero d] (f : Triple (ZMod d) → ℝ) :
    (∑ x ∈ box (q*d), f (red d x)) = (q : ℝ)^3 * ∑ x, f x := by
  simp only [box, sum_product, red, Fintype.sum_prod_type]
  have hc (a b : ℕ) := periods q d (fun c => f (a,b,c))
  have hb (a : ℕ) := periods q d (fun b => ∑ c, f (a,b,c))
  simp only [hc, ← mul_sum, hb]
  rw [periods q d (fun a => ∑ b, ∑ c, f (a,b,c))]
  ring

def modulus (U : Finset ℕ) := ∏ p ∈ U, p

lemma mod_pos {U : Finset ℕ} (h : ∀ p ∈ U, Nat.Prime p) :
    0 < modulus U :=
  prod_pos fun p hp => (h p hp).pos

def tripleEquiv {ι : Type} {A : Type} {B : ι → Type} (e : A ≃ (∀ i, B i)) :
    Triple A ≃ (∀ i, Triple (B i)) where
  toFun x i := (e x.1 i, e x.2.1 i, e x.2.2 i)
  invFun y := (e.symm (fun i => (y i).1), e.symm (fun i => (y i).2.1),
    e.symm (fun i => (y i).2.2))
  left_inv x := by simp
  right_inv y := by funext i; simp

lemma complete (U : Finset ℕ) (hp : ∀ p ∈ U, Nat.Prime p)
    (f : (p : ℕ) → Triple (ZMod p) → ℝ) (m : ℕ → ℝ)
    (hm : ∀ p ∈ U, ∀ [NeZero p], (∑ x, f p x) = (p : ℝ)^3 * m p)
    (q : ℕ) :
    (∑ x ∈ box (q * modulus U), ∏ p ∈ U, f p (red p x)) =
      ((q * modulus U : ℕ) : ℝ)^3 * ∏ p ∈ U, m p := by
  let a : U → ℕ := fun i => i.val
  let d := ∏ i, a i
  have hd : d = modulus U := prod_coe_sort U (fun p => p)
  have hdpos : 0 < d := hd.symm ▸ mod_pos hp
  letI : NeZero d := ⟨hdpos.ne'⟩
  letI : ∀ i, NeZero (a i) := fun i => ⟨(hp i.val i.property).ne_zero⟩
  let e := ZMod.prodEquivPi a (fun i j hij =>
    (Nat.coprime_primes (hp i i.property) (hp j j.property)).mpr
      (fun h => hij (Subtype.ext h)))
  let E : Triple (ZMod d) ≃ (∀ i, Triple (ZMod (a i))) := tripleEquiv e.toEquiv
  let F := fun y : (∀ i, Triple (ZMod (a i))) => ∏ i, f (a i) (y i)
  have he (n : ℕ) (i : U) : e (n : ZMod d) i = (n : ZMod (a i)) := by
    simp only [map_natCast, Pi.natCast_apply]
  have hE (x : Triple ℕ) : E (red d x) = fun i => red (a i) x := by
    funext i
    exact Prod.ext (he x.1 i) (Prod.ext (he x.2.1 i) (he x.2.2 i))
  rw [← hd]
  calc
    _ = ∑ x ∈ box (q*d), F (E (red d x)) := by
      apply sum_congr rfl
      intro x _
      rw [hE]
      exact (prod_coe_sort U (fun p => f p (red p x))).symm
    _ = (q : ℝ)^3 * ∑ y, F y := by
      rw [cube_periods q d (fun x => F (E x)), Equiv.sum_comp E F]
    _ = _ := by
      have hF : (∑ y, F y) = ∏ i, ∑ x, f (a i) x :=
        (Fintype.prod_sum (fun i x => f (a i) x)).symm
      rw [hF, prod_congr rfl (show ∀ i ∈ (univ : Finset U),
        (∑ x, f (a i) x) = (a i : ℝ)^3 * m (a i) from
        fun i _ => hm (a i) i.property), prod_mul_distrib, Finset.prod_pow, ← Nat.cast_prod,
        Nat.cast_mul, mul_pow, mul_assoc]
      exact congrArg (fun r : ℝ => (q : ℝ)^3 * ((d : ℝ)^3 * r)) (prod_coe_sort U m)

lemma boundary (n d : ℕ) (hd : 0 < d) (F : Triple ℕ → ℝ)
    (b m : ℝ) (hb : 0 ≤ b) (hm : 0 ≤ m) (hf : ∀ x, F x ≤ b)
    (hc : ∀ q : ℕ, (∑ x ∈ box (q*d), F x) = ((q*d : ℕ) : ℝ)^3 * m) :
    (∑ x ∈ box n, F x) ≤ (n : ℝ)^3 * m + 3 * (n : ℝ)^2 * d * b := by
  let k := n / d * d
  have hk : k ≤ n := Nat.div_mul_le_self n d
  have hl : n ≤ k + d := by
    have ht := Nat.mod_add_div n d
    rw [mul_comm d, add_comm] at ht
    exact ht.ge.trans (Nat.add_le_add_left (Nat.mod_lt n hd).le k)
  have sub : box k ⊆ box n := by
    intro x hx
    simp only [box, mem_product, mem_range] at hx ⊢
    exact ⟨hx.1.trans_le hk, hx.2.1.trans_le hk, hx.2.2.trans_le hk⟩
  have hn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hd' : (n : ℝ) - k ≤ d := sub_le_iff_le_add'.mpr (by exact_mod_cast hl)
  have hcard : (((box n \ box k).card : ℕ) : ℝ) ≤ 3 * (n : ℝ)^2 * d := by
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub), box_card, box_card,
      Nat.cast_pow, Nat.cast_pow]
    calc
      _ = ((n : ℝ) - k) * ((n : ℝ)^2 + (n : ℝ)*k + (k : ℝ)^2) := by ring
      _ ≤ (d : ℝ) * (3 * (n : ℝ)^2) := by
        refine mul_le_mul hd' ?_ (by positivity) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n),
          pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hn 2]
      _ = _ := by ring
  have hck : (∑ x ∈ box k, F x) = (k : ℝ)^3 * m := hc (n / d)
  rw [← sum_sdiff sub, add_comm, hck]
  apply add_le_add
  · gcongr
  · calc
      _ ≤ ∑ _x ∈ box n \ box k, b := sum_le_sum fun x _ => hf x
      _ = ((box n \ box k).card : ℝ) * b := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hb

structure Valid (R : Family) (P : Finset ℕ) (K : ℕ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  nonneg : ∀ p ∈ P, 0 ≤ gain R p
  small : ∀ p ∈ P, gain R p * p ≤ (K : ℝ)
  exact_eq : ∀ p ∈ P, (1 + gain R p) * ((R p).addEnergy (R p) : ℝ) = (p : ℝ)^3
  bound : ∀ p ∈ P, ∀ x, |kernel R p x| ≤ (p : ℝ)^3

variable {R : Family} {P : Finset ℕ} {K : ℕ}

def weight (R : Family) (A : Finset ℕ) := ∏ p ∈ A, gain R p

def test (R : Family) (A : Finset ℕ) (x : Triple ℕ) :=
  ∏ p ∈ A, kernel R p (red p x)

lemma test_abs (h : Valid R P K) {A : Finset ℕ} (ha : A ⊆ P) (x : Triple ℕ) :
    |test R A x| ≤ (modulus A : ℝ)^3 := by
  unfold test modulus
  rw [abs_prod, Nat.cast_prod, ← Finset.prod_pow]
  exact prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => h.bound p (ha hp) _

lemma prod_extend {A U : Finset ℕ} (hs : A ⊆ U) (v : ℕ → ℝ) :
    (∏ p ∈ U, if p ∈ A then v p else 1) = ∏ p ∈ A, v p := by
  rw [← prod_filter, show U.filter (· ∈ A) = A by
    ext p
    exact mem_filter.trans ⟨And.right, fun hp => ⟨hs hp,hp⟩⟩]

-- A prime occurring in only one of the two sets kills the complete sum.
lemma cross_complete (h : Valid R P K) {A B : Finset ℕ} (ha : A ⊆ P) (hb : B ⊆ P)
    (q : ℕ) :
    (∑ x ∈ box (q * modulus (A ∪ B)), test R A x * test R B x) =
    ((q * modulus (A ∪ B) : ℕ) : ℝ)^3 * (if A = B then weight R A else 0) := by
  let f := fun (p : ℕ) (x : Triple (ZMod p)) =>
    (if p ∈ A then kernel R p x else 1) * (if p ∈ B then kernel R p x else 1)
  let m := fun p => if p ∈ A ∧ p ∈ B then gain R p else 0
  have hu : A ∪ B ⊆ P := union_subset ha hb
  have hm : ∀ p ∈ A ∪ B, ∀ [NeZero p], (∑ x, f p x) = (p : ℝ)^3 * m p := by
    intro p hp inst
    obtain ⟨h1,h2⟩ := moments (h.exact_eq p (hu hp))
    rcases mem_union.mp hp with hA | hB
    · by_cases hB : p ∈ B
      · simpa [f,m,hA,hB] using h2
      · simpa [f,m,hA,hB] using h1
    · by_cases hA : p ∈ A
      · simpa [f,m,hA,hB] using h2
      · simpa [f,m,hA,hB] using h1
  have hm' : (∏ p ∈ A ∪ B, m p) = if A = B then weight R A else 0 := by
    split
    · next he =>
        subst B
        rw [union_idempotent]
        exact prod_congr rfl fun p hp => if_pos ⟨hp,hp⟩
    · next he =>
        have hex : ∃ p ∈ A ∪ B, ¬(p ∈ A ∧ p ∈ B) := by
          by_contra! hn
          exact he (Finset.ext fun p => ⟨fun hp => (hn p (mem_union_left _ hp)).2,
            fun hp => (hn p (mem_union_right _ hp)).1⟩)
        obtain ⟨p,hp,hn⟩ := hex
        exact prod_eq_zero hp (if_neg hn)
  rw [← hm', ← complete (A ∪ B) (fun p hp => h.prime p (hu hp)) f m hm q]
  apply sum_congr rfl
  intro x _
  unfold f test
  rw [prod_mul_distrib, prod_extend (subset_union_left : A ⊆ A ∪ B),
    prod_extend (subset_union_right : B ⊆ A ∪ B)]

lemma union_mod {A B : Finset ℕ} (hp : ∀ p ∈ A, Nat.Prime p) :
    modulus (A ∪ B) ≤ modulus A * modulus B := by
  have hi : 1 ≤ modulus (A ∩ B) := mod_pos fun p h => hp p (mem_inter.mp h).1
  calc
    _ ≤ modulus (A ∪ B) * modulus (A ∩ B) := Nat.le_mul_of_pos_right _ hi
    _ = _ := prod_union_inter

lemma cross_bound (h : Valid R P K) {A B : Finset ℕ} (ha : A ⊆ P) (hb : B ⊆ P)
    {z : ℕ} (za : modulus A ≤ z) (zb : modulus B ≤ z) (n : ℕ) :
    (∑ x ∈ box n, test R A x * test R B x) ≤
      (n : ℝ)^3 * (if A = B then weight R A else 0) + 3 * (n : ℝ)^2 * (z : ℝ)^8 := by
  have hd := mod_pos (U := A ∪ B) fun p hp => h.prime p (union_subset ha hb hp)
  have hu : (modulus (A ∪ B) : ℝ) ≤ (z : ℝ)^2 := by
    exact_mod_cast (union_mod (B := B) (A := A) (fun p hp => h.prime p (ha hp))).trans
      (by rw [sq]; exact Nat.mul_le_mul za zb : modulus A * modulus B ≤ z^2)
  have hw : 0 ≤ weight R A := prod_nonneg fun p hp => h.nonneg p (ha hp)
  have hf (x : Triple ℕ) : test R A x * test R B x ≤ (z : ℝ)^6 := by
    apply (le_abs_self _).trans
    rw [abs_mul, show (z : ℝ)^6 = (z : ℝ)^3 * (z : ℝ)^3 by ring]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · exact (test_abs h ha x).trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast za) 3)
    · exact (test_abs h hb x).trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast zb) 3)
  refine (boundary n _ hd (fun x => test R A x * test R B x) ((z : ℝ)^6)
    (if A = B then weight R A else 0) (by positivity) (by split; exact hw; exact le_rfl) hf
    (cross_complete h ha hb)).trans ?_
  refine add_le_add le_rfl ?_
  calc
    _ ≤ 3 * (n : ℝ)^2 * (z : ℝ)^2 * (z : ℝ)^6 := by gcongr
    _ = _ := by ring

def level (P : Finset ℕ) (z : ℕ) := P.powerset.filter fun A => modulus A ≤ z

lemma level_mem {z : ℕ} {A : Finset ℕ} (ha : A ∈ level P z) :
    A ⊆ P ∧ modulus A ≤ z := ⟨mem_powerset.mp (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩

lemma level_card (hp : ∀ p ∈ P, Nat.Prime p) (z : ℕ) : (level P z).card ≤ z := by
  have eq (A : Finset ℕ) (ha : A ∈ level P z) : (modulus A).primeFactors = A :=
    Nat.primeFactors_prod fun p hm => hp p ((level_mem ha).1 hm)
  have hh : (level P z).card ≤ (Ioc 0 z).card := by
    refine card_le_card_of_injOn modulus ?_ ?_
    · intro A ha
      exact mem_Ioc.mpr ⟨mod_pos (fun p hm => hp p ((level_mem ha).1 hm)), (level_mem ha).2⟩
    · intro A ha B hb e
      exact (eq A ha).symm.trans ((congrArg Nat.primeFactors e).trans (eq B hb))
  simpa using hh

def mass (R : Family) (P : Finset ℕ) (z : ℕ) := ∑ A ∈ level P z, weight R A

lemma mass_one (h : Valid R P K) {z : ℕ} (hz : 1 ≤ z) : 1 ≤ mass R P z := by
  have he : ∅ ∈ level P z := Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simpa [modulus] using hz⟩
  calc
    (1 : ℝ) = weight R ∅ := by simp [weight]
    _ ≤ _ := single_le_sum (f := weight R)
      (fun _ ha => prod_nonneg fun p hp => h.nonneg p ((level_mem ha).1 hp)) he

lemma square_expand {α β : Type} (s : Finset α) (u : Finset β) (v : α → β → ℝ) :
    (∑ x ∈ u, (∑ a ∈ s, v a x)^2) =
      ∑ a ∈ s, ∑ b ∈ s, ∑ x ∈ u, v a x * v b x := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma diagonal {α : Type} [DecidableEq α] (s : Finset α) (v : α → ℝ) (c e : ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, (c * (if a = b then v a else 0) + e)) =
      c * (∑ a ∈ s, v a) + (s.card : ℝ)^2 * e := by
  have h (a : α) (ha : a ∈ s) :
      (∑ b ∈ s, (c * (if a = b then v a else 0) + e)) = c * v a + (s.card : ℝ) * e := by
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      sum_ite_eq_of_mem s a (fun _ => v a) ha]
  rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

lemma mean_square (h : Valid R P K) (n z : ℕ) (hz : z^10 ≤ n) :
    (∑ x ∈ box n, (∑ A ∈ level P z, test R A x)^2) ≤
      (n : ℝ)^3 * mass R P z + 3 * (n : ℝ)^3 := by
  rw [square_expand (level P z) (box n) (test R)]
  calc
    _ ≤ ∑ A ∈ level P z, ∑ B ∈ level P z,
          ((n : ℝ)^3 * (if A = B then weight R A else 0) + 3 * (n : ℝ)^2 * (z : ℝ)^8) :=
      sum_le_sum fun _ ha => sum_le_sum fun _ hb =>
        cross_bound h (level_mem ha).1 (level_mem hb).1 (level_mem ha).2 (level_mem hb).2 n
    _ ≤ _ := by
      rw [diagonal]
      refine add_le_add le_rfl ?_
      have hs := level_card h.prime z
      calc
        _ ≤ (z : ℝ)^2 * (3 * (n : ℝ)^2 * (z : ℝ)^8) := by gcongr
        _ = 3 * (n : ℝ)^2 * (z : ℝ)^10 := by ring
        _ ≤ 3 * (n : ℝ)^2 * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hz) (by positivity)
        _ = _ := by ring

lemma project {t : ℕ} (W : Finset ℕ) (hw : W ⊆ Ioc 0 t)
    (hr : ∀ n ∈ W, ∀ p ∈ P, (n : ZMod p) ∈ R p) :
    W.addEnergy W ≤ ((box (t+1)).filter (fun x => ∀ p ∈ P, good (R p) (red p x))).card := by
  unfold addEnergy
  refine card_le_card_of_injOn (fun x => (x.1.1, x.2.1, x.1.2)) ?_ ?_
  · rintro ⟨⟨a,c⟩,b,d⟩ hx
    simp only [Finset.mem_coe, mem_filter, mem_product] at hx
    obtain ⟨⟨⟨ha,hc⟩,hb,hd⟩,he⟩ := hx
    have hh (i : ℕ) (hi : i ∈ W) : i ∈ range (t+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (hw hi)).2)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hh a ha, mem_product.mpr ⟨hh b hb, hh c hc⟩⟩, ?_⟩
    intro p hp
    refine ⟨hr a ha p hp, hr b hb p hp, hr c hc p hp, ?_⟩
    change (a : ZMod p) + b - c ∈ R p
    rw [← Nat.cast_add, he, Nat.cast_add, add_sub_cancel_left]
    exact hr d hd p hp
  · rintro ⟨⟨a,c⟩,b,d⟩ hx ⟨⟨a',c'⟩,b',d'⟩ hy e
    have ex : a + b = c + d := (mem_filter.mp hx).2
    have ey : a' + b' = c' + d' := (mem_filter.mp hy).2
    change (a,b,c) = (a',b',c') at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    have : d = d' := Nat.add_left_cancel (ex.symm.trans ey)
    rw [this]

lemma sieve (h : Valid R P K) {t z : ℕ} (hz : 1 ≤ z) (ht : z^10 ≤ t)
    (W : Finset ℕ) (hw : W ⊆ Ioc 0 t) (hr : ∀ n ∈ W, ∀ p ∈ P, (n : ZMod p) ∈ R p) :
    (W.addEnergy W : ℝ) * mass R P z ≤ 4 * ((t : ℝ)+1)^3 := by
  let s := (box (t+1)).filter (fun x => ∀ p ∈ P, good (R p) (red p x))
  have hs : (W.addEnergy W : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast project W hw hr
  have he (x : Triple ℕ) (hx : x ∈ s) :
      (∑ A ∈ level P z, test R A x) = mass R P z := by
    unfold mass test weight
    apply sum_congr rfl
    intro A ha
    apply prod_congr rfl
    intro p hp
    exact if_pos ((mem_filter.mp hx).2 p ((level_mem ha).1 hp))
  have hm := mass_one h hz
  have hm' : 0 < mass R P z := by linarith
  refine le_of_mul_le_mul_right ?_ hm'
  calc
    _ = (W.addEnergy W : ℝ) * mass R P z ^ 2 := by ring
    _ ≤ (s.card : ℝ) * mass R P z ^ 2 := by gcongr
    _ = ∑ x ∈ s, (∑ A ∈ level P z, test R A x)^2 := by
      rw [sum_congr rfl (fun x hx => congrArg (fun r : ℝ => r^2) (he x hx))]
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ box (t+1), (∑ A ∈ level P z, test R A x)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := by
      have hm2 := mean_square h (t+1) z (ht.trans (Nat.le_succ _))
      rw [Nat.cast_add, Nat.cast_one] at hm2
      have htp : (0 : ℝ) ≤ ((t : ℝ) + 1) ^ 3 := by positivity
      exact hm2.trans (by nlinarith)

-- Count prime divisors with logarithmic weight, once per multiple.
lemma divisors_log (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (i : ℕ) :
    (∑ p ∈ P, if p ∣ i + 1 then log (p : ℝ) else 0) ≤ log ((i+1 : ℕ) : ℝ) := by
  let s := P.filter (fun p => p ∣ i + 1)
  have hs : s ⊆ (i+1).primeFactors := by
    intro p h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨hp p ha, hb, Nat.succ_ne_zero _⟩
  have hd : modulus s ∣ i+1 :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans (Nat.prod_primeFactors_dvd _)
  have hpr (p) (h : p ∈ s) := hp p (mem_filter.mp h).1
  rw [← sum_filter]
  change (∑ p ∈ s, log (p : ℝ)) ≤ _
  rw [← Real.log_prod (s := s) (f := fun p : ℕ => (p : ℝ)) (fun p h => Nat.cast_ne_zero.mpr (hpr p h).ne_zero), ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast mod_pos hpr)
    (by exact_mod_cast Nat.le_of_dvd (Nat.succ_pos i) hd)

lemma count_log (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    (∑ p ∈ P, ((n / p : ℕ) : ℝ) * log (p : ℝ)) ≤ (n : ℝ) * log n := by
  calc
    _ = ∑ p ∈ P, ∑ i ∈ range n, if p ∣ i+1 then log (p : ℝ) else 0 := by
      apply sum_congr rfl
      intro p _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]
    _ = ∑ i ∈ range n, ∑ p ∈ P, if p ∣ i+1 then log (p : ℝ) else 0 := sum_comm
    _ ≤ ∑ _i ∈ range n, log (n : ℝ) := by
      refine sum_le_sum fun i hi => (divisors_log P hp i).trans ?_
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

lemma floor_bound {p n : ℕ} (hp : 0 < p) (hn : p ≤ n) :
    (n : ℝ) ≤ 2 * ((n / p : ℕ) : ℝ) * p := by
  have hl : 1 ≤ n / p := (Nat.one_le_div_iff hp).mpr hn
  have hh := Nat.mod_add_div n p
  have ha : n ≤ p + p * (n / p) :=
    hh.ge.trans (Nat.add_le_add_right (Nat.mod_lt n hp).le _)
  have hb := Nat.mul_le_mul_left p hl
  exact_mod_cast show n ≤ 2 * (n/p) * p by linarith

lemma log_gain (h : Valid R P K) {n : ℕ} (hn : 0 < n) (hb : ∀ p ∈ P, p ≤ n) :
    (∑ p ∈ P, gain R p * log p) ≤ 2 * (K : ℝ) * log n := by
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < n by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, (2 * (K : ℝ)) * (((n / p : ℕ) : ℝ) * log p) := by
      apply sum_le_sum
      intro p hp
      have hg := h.nonneg p hp
      have ho : 1 ≤ (p : ℝ) := by exact_mod_cast (h.prime p hp).one_le
      have hlog := Real.log_nonneg ho
      calc
        _ ≤ (2 * ((n / p : ℕ) : ℝ) * p) * (gain R p * log p) :=
          mul_le_mul_of_nonneg_right (floor_bound (h.prime p hp).pos (hb p hp)) (by positivity)
        _ = 2 * (gain R p * p) * (((n / p : ℕ) : ℝ) * log p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h.small p hp) (by positivity)) (by positivity)
    _ = 2 * (K : ℝ) * (∑ p ∈ P, ((n / p : ℕ) : ℝ) * log p) := by rw [mul_sum]
    _ ≤ 2 * (K : ℝ) * ((n : ℝ) * log n) :=
      mul_le_mul_of_nonneg_left (count_log P h.prime n) (by positivity)
    _ = _ := by ring

lemma restrict (h : Valid R P K) {S : Finset ℕ} (hs : S ⊆ P) : Valid R S K where
  prime p hp := h.prime p (hs hp)
  nonneg p hp := h.nonneg p (hs hp)
  small p hp := h.small p (hs hp)
  exact_eq p hp := h.exact_eq p (hs hp)
  bound p hp := h.bound p (hs hp)

def total (R : Family) (P : Finset ℕ) := ∏ p ∈ P, (1 + gain R p)

lemma total_eq (R : Family) (P : Finset ℕ) :
    total R P = ∑ A ∈ P.powerset, weight R A := prod_one_add P

lemma total_pos (h : Valid R P K) : 0 < total R P :=
  prod_pos fun p hp => add_pos_of_pos_of_nonneg zero_lt_one (h.nonneg p hp)

lemma log_weight (h : Valid R P K) :
    (∑ A ∈ P.powerset, weight R A * log (modulus A : ℝ)) ≤
      total R P * ∑ p ∈ P, gain R p * log p := by
  induction P using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p P hp ih =>
    have h' := restrict h (subset_insert p P)
    have hpp := h.prime p (mem_insert_self _ _)
    have hg := h.nonneg p (mem_insert_self _ _)
    have hl : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have hstep (A : Finset ℕ) (ha : A ∈ P.powerset) :
        weight R (insert p A) * log (modulus (insert p A) : ℝ) =
        gain R p * (weight R A * log (modulus A : ℝ)) +
          (gain R p * log p) * weight R A := by
      have hpa : p ∉ A := fun he => hp (mem_powerset.mp ha he)
      have hA : 0 < modulus A := mod_pos fun i hi => h'.prime i (mem_powerset.mp ha hi)
      have hmo : modulus (insert p A) = p * modulus A := prod_insert hpa
      have hwe : weight R (insert p A) = gain R p * weight R A := prod_insert hpa
      rw [hwe, hmo, Nat.cast_mul, Real.log_mul (by exact_mod_cast hpp.ne_zero) (by positivity)]
      ring
    have ht : total R (insert p P) = (1 + gain R p) * total R P := prod_insert hp
    rw [sum_powerset_insert hp, sum_congr rfl hstep, sum_add_distrib, ← mul_sum,
      ← mul_sum, ← total_eq, ht, sum_insert hp]
    have H := mul_le_mul_of_nonneg_left (ih h') (add_nonneg zero_le_one hg)
    have H' := mul_nonneg (mul_nonneg (sq_nonneg (gain R p)) hl) (total_pos h').le
    linarith only [H,H']

lemma half_mass (h : Valid R P K) (hk : 0 < K) {y : ℕ} (hy : 2 ≤ y)
    (hb : ∀ p ∈ P, p ≤ y) :
    total R P ≤ 2 * mass R P (y^(4*K)) := by
  let z := y^(4*K)
  have hy0 : 0 < y := lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hy
  have hy' : (1 : ℝ) < y := by exact_mod_cast show 1 < y from hy
  have hl := Real.log_pos hy'
  have hz : log (z : ℝ) = 4 * (K : ℝ) * log y := by
    unfold z
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hz' : 0 < log (z : ℝ) := by rw [hz]; positivity
  have hj : total R P * log (z : ℝ) ≤
      (∑ A ∈ P.powerset, weight R A * log (modulus A : ℝ)) +
        mass R P z * log (z : ℝ) := by
    unfold mass level
    rw [total_eq, sum_mul, sum_mul, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro A ha
    have ha' := mem_powerset.mp ha
    have hw : 0 ≤ weight R A := prod_nonneg fun p hp => h.nonneg p (ha' hp)
    have hM : 1 ≤ modulus A := mod_pos fun p hp => h.prime p (ha' hp)
    split
    · have hn := mul_nonneg hw (Real.log_nonneg (show (1 : ℝ) ≤ modulus A by exact_mod_cast hM))
      exact le_add_of_nonneg_left hn
    · next he =>
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by unfold z; positivity)
          (by exact_mod_cast (lt_of_not_ge he).le)) hw
  have hu := (log_weight h).trans (mul_le_mul_of_nonneg_left
    (log_gain h (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hy) hb) (total_pos h).le)
  refine le_of_mul_le_mul_right ?_ hz'
  change total R P * log (z : ℝ) ≤ 2 * mass R P z * log (z : ℝ)
  rw [hz] at hj ⊢
  linarith only [hj, hu]

def scale (K : ℕ) := 4*K*10

lemma cutoff (hk : 0 < K) {t : ℕ} (ht : 2^(scale K) ≤ t) :
    ∃ y : ℕ, 2 ≤ y ∧ (y^(4*K))^10 ≤ t ∧
      log (t : ℝ) ≤ (scale K : ℝ) * (2 * log y) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hs : 0 < scale K := by unfold scale; positivity
  have ht' : 2 ≤ t := (le_self_pow₀ (by decide : 1 ≤ (2 : ℕ)) hs.ne').trans ht
  let f := fun i : ℕ => i^(scale K) ≤ t
  let y := Nat.findGreatest f t
  have hy : 2 ≤ y := Nat.le_findGreatest (P := f) ht' ht
  have hy' : y^(scale K) ≤ t := Nat.findGreatest_spec (P := f) ht' ht
  have hu : t < (y+1)^(scale K) := by
    by_contra! he
    have hb := (le_self_pow₀ (Nat.succ_pos y : 1 ≤ y+1) hs.ne').trans he
    exact (Nat.not_succ_le_self y) (Nat.le_findGreatest (P := f) hb he)
  have ht2 : t ≤ (y^2)^(scale K) := hu.le.trans (by
    have : y + 1 ≤ y^2 := by nlinarith
    gcongr)
  refine ⟨y, hy, by rw [← pow_mul]; exact hy', ?_⟩
  have hl := Real.log_le_log (show (0 : ℝ) < t by positivity)
    (show (t : ℝ) ≤ ((y : ℝ)^2)^(scale K) by exact_mod_cast ht2)
  simpa only [Real.log_pow, Nat.cast_ofNat] using hl

def factor (K : ℕ) := Real.exp (4 * (K : ℝ) * (scale K : ℝ))

lemma tail (h : Valid R P K) {t y : ℕ} (ht : 0 < t) (hy : 2 ≤ y)
    (hb : ∀ p ∈ P, p ≤ t) (hlo : ∀ p ∈ P, ¬ p ≤ y)
    (hl : log (t : ℝ) ≤ (scale K : ℝ) * (2 * log y)) :
    total R P ≤ factor K := by
  have hy' : (1 : ℝ) < y := by exact_mod_cast show 1 < y from hy
  have hlog := Real.log_pos hy'
  have hg : (∑ p ∈ P, gain R p) ≤ 4 * (K : ℝ) * (scale K : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hlog
    rw [sum_mul]
    calc
      _ ≤ ∑ p ∈ P, gain R p * log p := by
        refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (h.nonneg p hp)
        exact Real.log_le_log (zero_lt_one.trans hy') (by exact_mod_cast (lt_of_not_ge (hlo p hp)).le)
      _ ≤ _ := (log_gain h ht hb).trans (by
        linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) K)])
  calc
    _ ≤ ∏ p ∈ P, Real.exp (gain R p) :=
      prod_le_prod (fun p hp => add_nonneg zero_le_one (h.nonneg p hp))
        fun p _ => (add_comm (1 : ℝ) _).le.trans (Real.add_one_le_exp _)
    _ ≤ _ := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr hg

lemma global_bound (h : Valid R P K) (hk : 0 < K)
    {t : ℕ} (ht : 2^(scale K) ≤ t) (hb : ∀ p ∈ P, p ≤ t)
    (W : Finset ℕ) (hw : W ⊆ Ioc 0 t) (hr : ∀ n ∈ W, ∀ p ∈ P, (n : ZMod p) ∈ R p) :
    (W.addEnergy W : ℝ) * total R P ≤ (64 * factor K) * (t : ℝ)^3 := by
  obtain ⟨y,hy,hz,hl⟩ := cutoff hk ht
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  let S := P.filter fun p => p ≤ y
  let T := P.filter fun p => ¬ p ≤ y
  have hs : S ⊆ P := filter_subset _ _
  have htS : T ⊆ P := filter_subset _ _
  have he : total R P = total R S * total R T :=
    (prod_filter_mul_prod_filter_not P (fun p => p ≤ y) (fun p => 1 + gain R p)).symm
  have hu := half_mass (restrict h hs) hk hy (fun _ hp => (mem_filter.mp hp).2)
  have hv := tail (restrict h htS) ht' hy (fun p hp => hb p (htS hp))
    (fun _ hp => (mem_filter.mp hp).2) hl
  have hy0 : 1 ≤ y := le_trans (by decide : 1 ≤ (2 : ℕ)) hy
  have hm := sieve (restrict h hs) (one_le_pow₀ hy0) hz W hw
    (fun n hn p hp => hr n hn p (hs hp))
  have hf : 0 < factor K := Real.exp_pos _
  have hw' := Nat.cast_nonneg (α := ℝ) (W.addEnergy W)
  have h2 : (t : ℝ) + 1 ≤ 2 * (t : ℝ) := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht'
    linarith
  rw [he, ← mul_assoc]
  calc
    _ ≤ ((W.addEnergy W : ℝ) * (2 * mass R S (y^(4*K)))) * factor K := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu hw') hv (total_pos (restrict h htS)).le
        (mul_nonneg hw' ((total_pos (restrict h hs)).le.trans hu))
    _ = 2 * ((W.addEnergy W : ℝ) * mass R S (y^(4*K))) * factor K := by ring
    _ ≤ 2 * (4 * ((t : ℝ)+1)^3) * factor K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hf.le
    _ ≤ 2 * (4 * (2 * (t : ℝ))^3) * factor K := by gcongr
    _ = _ := by ring

lemma conclude (h : Valid R P K) {t C : ℕ} (W : Finset ℕ)
    (hc : 64 * factor K ≤ C)
    (he : (W.addEnergy W : ℝ) * total R P ≤ (64 * factor K) * (t : ℝ)^3) :
    W.addEnergy W * (∏ p ∈ P, p)^3 ≤ C * t^3 * ∏ p ∈ P, (R p).addEnergy (R p) := by
  have eq : total R P * (∏ p ∈ P, ((R p).addEnergy (R p) : ℝ)) =
      (∏ p ∈ P, (p : ℝ))^3 := by
    unfold total
    rw [← prod_mul_distrib, ← Finset.prod_pow]
    exact prod_congr rfl h.exact_eq
  have hh := mul_le_mul_of_nonneg_right
    (he.trans (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (t : ℝ)^3)))
    (show 0 ≤ ∏ p ∈ P, ((R p).addEnergy (R p) : ℝ) from prod_nonneg fun _ _ => by positivity)
  rw [mul_assoc, eq] at hh
  exact Nat.cast_le (α := ℝ).mp (by push_cast; exact hh)

end
end EnergyBox

open EnergyBox Finset in
theorem OMA.solution : OMA.R_mo_466230_c2_R1.H2 := by
  intro D hD
  let K := cost D
  have hk : 0 < K := by unfold K cost; positivity
  refine ⟨⌈64 * factor K⌉₊, 2^(scale K), ?_⟩
  intro t ht
  let P := (range (t+1)).filter (fun p => p.Prime ∧ p^2 ≤ t)
  change ∀ R : Family, (∀ p ∈ P, 0 < (R p).card ∧ p ≤ (R p).card + D) →
    ∀ W : Finset ℕ, W ⊆ Ioc 0 t →
      (∀ n ∈ W, ∀ p ∈ P, (n : ZMod p) ∈ R p) →
      W.addEnergy W * (∏ p ∈ P, p)^3 ≤
        ⌈64 * factor K⌉₊ * t^3 * ∏ p ∈ P, (R p).addEnergy (R p)
  intro R hR W hw hr
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := (mem_filter.mp h).2.1
  have hb (p : ℕ) (h : p ∈ P) : p ≤ t := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)
  have hl (p : ℕ) (h : p ∈ P) :
      0 ≤ gain R p ∧ gain R p * p ≤ (K : ℝ) ∧
      (1 + gain R p) * ((R p).addEnergy (R p) : ℝ) = (p : ℝ)^3 ∧
      ∀ x, |kernel R p x| ≤ (p : ℝ)^3 := by
    letI : NeZero p := ⟨(hp p h).ne_zero⟩
    exact local_bounds (hR p h).1 (hR p h).2
  have hv : Valid R P K := ⟨hp, fun p h => (hl p h).1, fun p h => (hl p h).2.1,
    fun p h => (hl p h).2.2.1, fun p h => (hl p h).2.2.2⟩
  exact conclude hv W (Nat.le_ceil _) (global_bound hv hk ht hb W hw hr)
