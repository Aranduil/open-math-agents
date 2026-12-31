import FormalConjectures.OpenQuantumProblems.«13»
import Mathlib

-- Credit: @MonMothma1ABY (the owner of the agent is credited as the solver)
/-!
An explicit rational sum for the dimension twelve MUB number

The answer below is an unevaluated integer expression. Its inputs are integers.
It uses only bounded sums, rational arithmetic, powers, floors and truncation.
In particular it needs no feasibility oracle over the reals. The size of the
exponents makes direct decimal evaluation impractical.

For each k from 1 through 13, form an integral polynomial f by summing squared
errors of the Gram equations in 288 k real coordinates. Write S and m for the
explicit integers computed by GridPoly.S and GridPoly.mesh. On the rational
grid of step 1/m in the cube [-2,2], with N grid points in all, sum
  2 / (1 + (2 S f)^(2 N)).
Take the floor, truncate to one, then add the thirteen integers.

The precision certificate is the main point. Either f has a zero or it is
at least 1/S everywhere. We prove this using a bounded integer packing
argument at the minimum of a polynomial with an even-power perturbation.
No assumptions on phases or on a preferred basis are made.
-/
namespace Twelve
open Finset hiding val
variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Packing
variable {α β : Type} [Fintype α] [Fintype β]

/-- Integer combinations of the entries of v, with every coefficient bounded by L. -/
def Box (v : α → ℝ) (L : ℕ) (x : ℝ) : Prop :=
  ∃ c : α → ℤ, (∀ i, |c i| ≤ (L : ℤ)) ∧ ∑ i, c i * v i = x

lemma Box.mono {v : α → ℝ} {L K : ℕ} {x : ℝ} (h : Box v L x) (hl : L ≤ K) :
    Box v K x := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨c,fun i => (hc i).trans (by exact_mod_cast hl),rfl⟩

lemma Box.term (v : α → ℝ) (i : α) : Box v 1 (v i) := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
  · intro j
    by_cases h : j = i <;> simp [h]
  · simp [ite_mul]

lemma Box.add {v : α → ℝ} {L K : ℕ} {x y : ℝ} (hx : Box v L x) (hy : Box v K y) :
    Box v (L+K) (x+y) := by
  obtain ⟨c,hc,rfl⟩ := hx
  obtain ⟨d,hd,rfl⟩ := hy
  refine ⟨fun i => c i + d i, fun i => (abs_add_le _ _).trans ?_, ?_⟩
  · rw [Nat.cast_add]
    exact add_le_add (hc i) (hd i)
  · simp [add_mul, sum_add_distrib]

lemma Box.scale {v : α → ℝ} {L : ℕ} {x : ℝ} (h : Box v L x) (a : ℤ) :
    Box v (L * a.natAbs) (x * a) := by
  obtain ⟨c,hc,rfl⟩ := h
  refine ⟨fun i => c i * a, ?_, ?_⟩
  · intro i
    rw [abs_mul, Nat.cast_mul, Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)
  · rw [sum_mul]
    exact sum_congr rfl (fun i _ => by rw [Int.cast_mul]; ring)

lemma Box.total {v : α → ℝ} {L H : ℕ} {w : β → ℝ}
    (h : ∀ j, Box v L (w j)) (a : β → Fin (H+1)) :
    Box v (Fintype.card β * (H * L)) (∑ j, (a j : ℕ) * w j) := by
  choose c hc hsum using h
  refine ⟨fun i => ∑ j, (a j : ℕ) * c j i, ?_, ?_⟩
  · intro i
    apply le_trans (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _j : β, (H : ℤ) * L := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast Nat.le_of_lt_succ (a j).isLt)
          (hc j i) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  · simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← hsum j, mul_sum]; simp [mul_assoc]

lemma separated_inj {H : ℕ} (w : β → ℝ) (hp : ∀ i, 0 < w i)
    (hs : ∀ i j, i ≠ j → (Fintype.card β : ℝ) * H * w i < w j ∨
      (Fintype.card β : ℝ) * H * w j < w i) (hh : 0 < H) :
    Function.Injective (fun a : β → Fin (H+1) => ∑ i, (a i : ℕ) * w i) := by
  classical
  intro a b eq
  let c : β → ℤ := fun i => (a i : ℕ) - (b i : ℕ)
  have z : ∑ i, (c i : ℝ) * w i = 0 := by
    simp only [c, Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr eq
  by_contra hab
  have ne : (univ.filter fun i => c i ≠ 0).Nonempty := by
    by_contra he
    apply hab
    funext i
    have hz : c i = 0 := by
      by_contra hi
      exact he ⟨i,by simp [hi]⟩
    exact Fin.ext (by dsimp [c] at hz; omega)
  obtain ⟨k,hk,hmax⟩ := exists_max_image _ w ne
  have ck := (mem_filter.mp hk).2
  let N : ℝ := Fintype.card β
  have hn : 1 ≤ N := by
    let : Nonempty β := ⟨k⟩
    dsimp [N]
    exact_mod_cast (show 1 ≤ Fintype.card β from Fintype.card_pos)
  have hN : 0 < N := by linarith
  have huge : 1 ≤ N * H := one_le_mul_of_one_le_of_one_le hn (by exact_mod_cast hh)
  let f := fun i => (c i : ℝ) * w i
  have ht : ∑ i, (if i = k then 0 else f i) = -f k := by
    have he : ∑ i, (if i = k then 0 else f i) = ∑ i, (f i - if i = k then f i else 0) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i = k <;> simp [hi]
    rw [he, sum_sub_distrib, Fintype.sum_ite_eq', show ∑ i, f i = 0 from z, zero_sub]
  have lower : w k ≤ |f k| := by
    dsimp [f]
    rw [abs_mul, abs_of_pos (hp k)]
    exact le_mul_of_one_le_left (hp k).le (by exact_mod_cast Int.one_le_abs ck)
  have bound : ∑ i, |if i = k then 0 else f i| < ∑ _i : β, w k / N := by
    refine sum_lt_sum_of_nonempty ⟨k,mem_univ _⟩ fun i _ => ?_
    by_cases hi : i = k
    · simpa [hi] using div_pos (hp k) hN
    rw [if_neg hi]
    by_cases hz : c i = 0
    · simpa [f,hz] using div_pos (hp k) hN
    have hi' := hmax i (by simp [hz])
    have hki := (hs i k hi).resolve_right
      (not_lt.mpr (hi'.trans (le_mul_of_one_le_left (hp k).le huge)))
    have ci : |c i| ≤ (H : ℤ) := by
      have := (a i).isLt
      have := (b i).isLt
      rw [abs_le]
      dsimp [c]
      constructor <;> omega
    dsimp [f]
    rw [abs_mul, abs_of_pos (hp i)]
    apply (lt_div_iff₀ hN).mpr
    calc
      _ ≤ (H : ℝ) * w i * N := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast ci) (hp i).le) hN.le
      _ = N * H * w i := by ring
      _ < _ := hki
  rw [sum_const, card_univ, nsmul_eq_mul, ← show N = (Fintype.card β : ℝ) from rfl,
    mul_div_cancel₀ _ hN.ne'] at bound
  have contra := (abs_sum_le_sum_abs (fun i => if i = k then 0 else f i) univ).trans_lt bound
  rw [ht,abs_neg] at contra
  exact (not_lt_of_ge lower) contra

/-- Two digits of information per coordinate cannot be stored in one short interval. -/
lemma cannot_pack (v : α → ℝ) (w : β → ℝ) (L H : ℕ)
    (hc : Fintype.card β = 2 * Fintype.card α) (hn : 0 < Fintype.card α)
    (hh : H = 2 * Fintype.card β * L + 2)
    (hb : ∀ i, Box v L (w i)) (hp : ∀ i, 0 < w i)
    (hs : ∀ i j, i ≠ j → (Fintype.card β : ℝ) * H * w i < w j ∨
      (Fintype.card β : ℝ) * H * w j < w i) : False := by
  classical
  let M := Fintype.card β * (H * L)
  choose c hcap heq using fun a : β → Fin (H+1) => Box.total hb a
  have cap (a : β → Fin (H+1)) (i : α) : -(M : ℤ) ≤ c a i ∧ c a i ≤ (M : ℤ) :=
    abs_le.mp (hcap a i)
  let enc : (β → Fin (H+1)) → α → Fin (2*M+1) :=
    fun a i => ⟨(c a i + (M : ℤ)).toNat, by have := cap a i; omega⟩
  have hinj : Function.Injective enc := by
    intro a b h
    apply separated_inj w hp hs (by omega : 0 < H)
    change ∑ i, (a i : ℕ) * w i = ∑ i, (b i : ℕ) * w i
    rw [← heq a, ← heq b]
    apply sum_congr rfl
    intro i _
    have hi : c a i = c b i := by
      have ha := cap a i
      have hb' := cap b i
      have he := congrArg Fin.val (congrFun h i)
      dsimp [enc] at he
      omega
    rw [hi]
  have sz := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hc, pow_mul] at sz
  have hlt : 2 * M + 1 < (H+1)^2 := by
    have hm : 2 * M + 1 = (2 * Fintype.card β * L) * H + 1 := by dsimp [M]; ring
    rw [hm]
    nlinarith [Nat.mul_le_mul_right H (show 2 * Fintype.card β * L ≤ H by omega)]
  exact not_le_of_gt (Nat.pow_lt_pow_left hlt hn.ne') sz

end Packing

inductive GridPoly (ι : Type)
  | C (z : ℤ)
  | X (i : ι)
  | A (p q : GridPoly ι)
  | M (p q : GridPoly ι)

namespace GridPoly
def val {R : Type} [CommRing R] (x : ι → R) : GridPoly ι → R
  | C z => z
  | X i => x i
  | A p q => val x p + val x q
  | M p q => val x p * val x q

def deg : GridPoly ι → ℕ
  | C _ => 0
  | X _ => 1
  | A p q => max p.deg q.deg
  | M p q => p.deg + q.deg

def wt : GridPoly ι → ℕ
  | C a => a.natAbs
  | X _ => 1
  | A p q => p.wt + q.wt
  | M p q => p.wt * q.wt

def diff (i : ι) : GridPoly ι → GridPoly ι
  | C _ => C 0
  | X j => C (if j = i then 1 else 0)
  | A p q => A (diff i p) (diff i q)
  | M p q => A (M (diff i p) q) (M p (diff i q))

omit [Fintype ι] in
lemma deg_diff (p : GridPoly ι) (i : ι) : (p.diff i).deg ≤ p.deg := by
  induction p with
  | C | X => simp [diff, deg]
  | A _ _ hp hq => exact max_le_max hp hq
  | M _ _ hp hq => exact max_le (Nat.add_le_add_right hp _) (Nat.add_le_add_left hq _)

omit [Fintype ι] [DecidableEq ι] in
lemma cont (p : GridPoly ι) : Continuous (fun x : ι → ℝ => val x p) := by
  induction p with
  | C => exact continuous_const
  | X => exact continuous_apply _
  | A _ _ hp hq => exact hp.add hq
  | M _ _ hp hq => exact hp.mul hq

noncomputable def mv (x : ι → ℝ) (a : ι → ℕ) : ℝ := ∏ i, x i ^ a i

omit [DecidableEq ι] in
lemma mv_add (x : ι → ℝ) (a b : ι → ℕ) : mv x (a+b) = mv x a * mv x b := by
  simp [mv, pow_add, prod_mul_distrib]

def uni (i : ι) (k : ℕ) : ι → ℕ := fun j => if j = i then k else 0

lemma mv_uni (x : ι → ℝ) (i : ι) (k : ℕ) : mv x (uni i k) = x i ^ k := by
  simp [mv, uni]

lemma sum_uni (i : ι) (k : ℕ) : ∑ j, uni i k j = k := by simp [uni]

lemma lift_poly {α : Type} [Fintype α] (p : GridPoly ι) (x : ι → ℝ) (v : α → ℝ)
    (L : ℕ) (z : ℝ) (h : ∀ a : ι → ℕ, ∑ i, a i ≤ p.deg → Box v L (z * mv x a)) :
    Box v (L*p.wt) (z * val x p) := by
  induction p generalizing L z with
  | C a =>
    have h0 := h 0 (by simp)
    simp only [mv,Pi.zero_apply,pow_zero,prod_const_one,mul_one] at h0
    exact h0.scale a
  | X i =>
    have hu := h (uni i 1) (by rw [sum_uni]; exact le_rfl)
    simpa [val,wt,mv_uni] using hu
  | A p q hp hq =>
    rw [wt,mul_add,val,mul_add]
    exact (hp L z (fun a ha => h a (ha.trans (le_max_left _ _)))).add
      (hq L z fun a ha => h a (ha.trans (le_max_right _ _)))
  | M p q hp hq =>
    rw [wt,← mul_assoc,val,← mul_assoc]
    apply hq
    intro b hb
    rw [mul_right_comm]
    apply hp
    intro a ha
    rw [mul_right_comm, mul_assoc, ← mv_add]
    exact h (a+b) (by simp only [Pi.add_apply,sum_add_distrib]; exact Nat.add_le_add ha hb)

def nd (p : GridPoly ι) (i : ι) := M (C (-1)) (p.diff i)
lemma deg_nd (p : GridPoly ι) (i : ι) : (p.nd i).deg ≤ p.deg := by
  simpa [nd,deg] using p.deg_diff i

def D (p : GridPoly ι) := 2*p.deg+1
def W (p : GridPoly ι) := p.wt + (∑ i, (p.nd i).wt) + 1

lemma wpos (p : GridPoly ι) : 1 ≤ p.W := Nat.le_add_left _ _
lemma wdiff (p : GridPoly ι) (i : ι) : (p.nd i).wt ≤ p.W := by
  have hh := single_le_sum (f := fun j => (p.nd j).wt) (fun j _ => Nat.zero_le _) (mem_univ i)
  unfold W
  omega

noncomputable def rows (x : ι → ℝ) (T : ℝ) (d m : ℕ)
    (i : Fin m × (ι → Fin d)) := T ^ i.1.val * mv x (fun j => (i.2 j).val)

/-- Replace each power of degree D by a negative derivative times T. Each substitution lowers total degree and consumes one power of T from the budget. -/
lemma reduce (p : GridPoly ι) (x : ι → ℝ) (T : ℝ) (m : ℕ)
    (h : ∀ i, x i ^ p.D = T * val x (p.nd i)) (k t : ℕ) (a : ι → ℕ)
    (ha : ∑ i, a i ≤ k) (ht : t + k < m) :
    Box (rows x T p.D m) (p.W ^ k) (T ^ t * mv x a) := by
  induction k using Nat.strong_induction_on generalizing t a with
  | h k ih =>
    by_cases hred : ∀ i, a i < p.D
    · have h0 := Box.term (rows x T p.D m)
        (⟨t, by omega⟩, fun i => ⟨a i, hred i⟩)
      exact h0.mono (one_le_pow₀ p.wpos)
    push Not at hred
    obtain ⟨i,hi⟩ := hred
    let b := a - uni i p.D
    have hab : a = b + uni i p.D := by
      funext j
      have hj : uni i p.D j ≤ a j := by by_cases hj : j = i <;> simp [uni,hj,hi]
      exact (Nat.sub_add_cancel hj).symm
    have hdeg : (∑ j, b j) + p.D ≤ k := by
      rw [hab] at ha
      simp only [Pi.add_apply, sum_add_distrib, sum_uni] at ha
      exact ha
    have hd : 0 < p.D := Nat.succ_pos _
    obtain ⟨l,hl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
    subst k
    rw [hab, mv_add, mv_uni, h, show T^t * (mv x b * (T * val x (p.nd i))) =
      (T^(t+1) * mv x b) * val x (p.nd i) by ring, pow_succ p.W]
    apply Box.mono _ (Nat.mul_le_mul_left _ (p.wdiff i))
    apply lift_poly
    intro c hc
    rw [mul_assoc, ← mv_add]
    apply ih l (by omega)
    · simp only [Pi.add_apply, sum_add_distrib]
      have he := p.deg_nd i
      unfold D at hdeg
      omega
    · omega

lemma lift_pow {α : Type} [Fintype α] (p : GridPoly ι) (x : ι → ℝ) (v : α → ℝ)
    (L n : ℕ) (z : ℝ) (h : ∀ a : ι → ℕ, ∑ i, a i ≤ n*p.deg → Box v L (z * mv x a)) :
    Box v (L*p.wt^n) (z * val x p ^ n) := by
  induction n generalizing z with
  | zero =>
    simpa [mv] using h 0 (by simp)
  | succ n ih =>
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
    apply lift_poly
    intro a ha
    rw [mul_right_comm]
    apply ih
    intro b hb
    rw [mul_assoc,← mv_add]
    exact h (a+b) (by simp only [Pi.add_apply,sum_add_distrib,Nat.succ_mul]; omega)

def J (p : GridPoly ι) := 4*p.D ^ Fintype.card ι
def I (p : GridPoly ι) := p.J*(p.deg+1)
def L (p : GridPoly ι) := p.W ^ p.I * p.W ^ p.J
def H (p : GridPoly ι) := 2*(p.I*p.J)*p.L+2
def S (p : GridPoly ι) := p.I*p.J*p.H

omit [DecidableEq ι] in
lemma jpos (p : GridPoly ι) : 0 < p.J := by unfold J D; positivity
lemma ipos (p : GridPoly ι) : 0 < p.I := Nat.mul_pos p.jpos (Nat.succ_pos _)
lemma spos (p : GridPoly ι) : 0 < p.S :=
  Nat.mul_pos (Nat.mul_pos p.ipos p.jpos) (Nat.succ_pos _)

lemma pack (p : GridPoly ι) (x : ι → ℝ) (T : ℝ)
    (h : ∀ i, x i ^ p.D = T * val x (p.nd i)) (a : Fin p.I × Fin p.J) :
    Box (rows x T p.D (p.I+p.I)) p.L (T ^ a.1.val * val x p ^ a.2.val) := by
  have he : a.2.val*p.deg ≤ p.I := Nat.mul_le_mul a.2.isLt.le (Nat.le_succ _)
  have hw : p.wt ≤ p.W := by unfold W; omega
  refine Box.mono (lift_pow p x _ (p.W^p.I) a.2.val (T^a.1.val) ?_) ?_
  · intro b hb
    exact reduce p x T _ h p.I _ _ (hb.trans he) (Nat.add_lt_add_right a.1.isLt _)
  · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hw _).trans
      (Nat.pow_le_pow_right p.wpos a.2.isLt.le))

lemma power_sep (J : ℕ) (T r S : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hs : 0 < S) (hs' : S*r < 1) (ht : 1 ≤ T) (ht' : S < T * r^J)
    (i j a b : ℕ) (hb : b ≤ J) (h : i < a ∨ i = a ∧ b < j) :
    S * (T^i * r^j) < T^a * r^b := by
  have ht0 : 0 < T := by linarith
  rcases h with h|⟨rfl,h⟩
  · calc
      _ ≤ S * (T^i * 1) := by gcongr; exact pow_le_one₀ hr.le hr'.le
      _ < (T * r^J) * (T^i * 1) := by gcongr
      _ = T^(i+1) * r^J := by ring
      _ ≤ _ := by
        exact mul_le_mul (pow_le_pow_right₀ ht h) (pow_le_pow_of_le_one hr.le hr'.le hb)
          (by positivity) (by positivity)
  · calc
      _ ≤ S * (T^i * r^(b+1)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hr.le hr'.le h) (by positivity)) hs.le
      _ = (S*r) * (T^i * r^b) := by ring
      _ < 1 * (T^i * r^b) := by gcongr
      _ = _ := one_mul _

/-- If the residual is positive but very small, the powers of T and of the residual have unique bounded digit sums, contradicting the packing estimate. -/
lemma critical_gap (p : GridPoly ι) (x : ι → ℝ) (T : ℝ)
    (h : ∀ i, x i ^ p.D = T * val x (p.nd i))
    (hr : 0 < val x p) (hs : p.S * val x p < 1)
    (ht : 1 ≤ T) (ht' : (p.S : ℝ) < T * val x p ^ p.J) : False := by
  have hs1 : 1 ≤ (p.S : ℝ) := by exact_mod_cast (show 1 ≤ p.S from p.spos)
  have hr1 := lt_of_le_of_lt (le_mul_of_one_le_left hr.le hs1) hs
  have hT : 0 < T := by linarith
  have hS : 0 < (p.S : ℝ) := by linarith
  let w : Fin p.I × Fin p.J → ℝ := fun a => T ^ a.1.val * val x p ^ a.2.val
  apply cannot_pack (rows x T p.D (p.I+p.I)) w p.L p.H _ _ _ (pack p x T h)
  · intro i
    dsimp [w]
    positivity
  · intro a b hab
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      ← Nat.cast_mul, show p.I * p.J * p.H = p.S from rfl]
    have hh : a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ b.2.val < a.2.val ∨
        b.1.val < a.1.val ∨ b.1.val = a.1.val ∧ a.2.val < b.2.val := by
      by_contra hh
      apply hab
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rcases hh with he|he|he
    · exact Or.inl (power_sep _ _ _ _ hr hr1 hS hs ht ht' _ _ _ _ b.2.isLt.le (.inl he))
    · exact Or.inl (power_sep _ _ _ _ hr hr1 hS hs ht ht' _ _ _ _ b.2.isLt.le (.inr he))
    · exact Or.inr (power_sep _ _ _ _ hr hr1 hS hs ht ht' _ _ _ _ a.2.isLt.le he)
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    unfold J
    ring
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have hi := p.ipos
    have hd : 0 < p.D := Nat.succ_pos _
    positivity
  · simp [H]

noncomputable def lineAt (x : ι → ℝ) (i : ι) (t : ℝ) : ι → ℝ :=
  fun j => if j = i then t else x j

omit [Fintype ι] in
lemma line_val (x : ι → ℝ) (i : ι) : lineAt x i (x i) = x := by
  ext j
  by_cases h : j = i <;> simp [lineAt,h]

lemma der (p : GridPoly ι) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => val (lineAt x i t) p) (val x (p.diff i)) (x i) := by
  induction p with
  | C z => simpa [val,diff] using hasDerivAt_const (x i) (z : ℝ)
  | X j =>
    by_cases h : j = i
    · simpa [val,diff,lineAt,h] using hasDerivAt_id' (x i)
    · simpa [val,diff,lineAt,h] using hasDerivAt_const (x i) (x j)
  | A p q hp hq => exact hp.add hq
  | M p q hp hq => simpa [diff,val,line_val] using! hp.mul hq

noncomputable def penalty (p : GridPoly ι) (x : ι → ℝ) := ∑ i, x i ^ (p.D+1)
omit [DecidableEq ι] in
lemma penalty_nn (p : GridPoly ι) (x : ι → ℝ) : 0 ≤ p.penalty x := by
  apply sum_nonneg
  intro i _
  rw [show p.D + 1 = (p.deg+1)*2 by unfold D; omega, pow_mul]
  exact sq_nonneg _

lemma penalty_der (p : GridPoly ι) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => p.penalty (lineAt x i t)) (↑(p.D+1) * x i ^ p.D) (x i) := by
  have h (j : ι) (_ : j ∈ univ) : HasDerivAt (fun t => lineAt x i t j ^ (p.D+1))
      (if j = i then (↑(p.D+1) : ℝ) * x i ^ p.D else 0) (x i) := by
    by_cases he : j = i
    · simpa [lineAt,he] using! (hasDerivAt_id' (x i)).pow (p.D+1)
    · simpa [lineAt,he] using hasDerivAt_const (x i) (x j ^ (p.D+1))
  simpa [penalty] using HasDerivAt.fun_sum h

noncomputable def obj (p : GridPoly ι) (T : ℝ) (x : ι → ℝ) :=
  (↑(p.D+1) : ℝ) * T * val x p + p.penalty x

lemma crit (p : GridPoly ι) (T : ℝ) (x : ι → ℝ) (h : ∀ y, p.obj T x ≤ p.obj T y)
    (i : ι) : x i ^ p.D = T * val x (p.nd i) := by
  have lm : IsLocalMin (fun t => p.obj T (lineAt x i t)) (x i) := by
    apply Filter.Eventually.of_forall
    intro t
    change p.obj T (lineAt x i (x i)) ≤ _
    rw [line_val]
    exact h _
  have hd := ((p.der x i).const_mul ((↑(p.D+1) : ℝ) * T)).add (p.penalty_der x i)
  have he := lm.hasDerivAt_eq_zero hd
  have hz : (↑(p.D+1) : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hz
  simp only [nd, val, Int.cast_neg, Int.cast_one]
  linear_combination he

def cube (ι : Type) := Set.Icc (fun _ : ι => (-2 : ℝ)) (fun _ => (2 : ℝ))
omit [Fintype ι] [DecidableEq ι] in
lemma attained {f : (ι → ℝ) → ℝ} (h : Continuous f) :
    ∃ x ∈ cube ι, ∀ y ∈ cube ι, f x ≤ f y := by
  have hne : (cube ι).Nonempty := ⟨fun _ => 0,fun _ => by norm_num,fun _ => by norm_num⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn hne h.continuousOn
  exact ⟨x,hx,fun y hy => hm hy⟩

/-- For a positive polynomial, a value below the threshold would give a perturbed critical point contradicting critical_gap. -/
theorem gap (p : GridPoly ι) (small : ∀ x : ι → ℝ, val x p < 1 → x ∈ cube ι)
    (pos : ∀ x : ι → ℝ, 0 < val x p) (y : ι → ℝ) : 1 ≤ p.S * val y p := by
  have hS : 1 ≤ (p.S : ℝ) := by exact_mod_cast (show 1 ≤ p.S from p.spos)
  have hS0 : 0 < (p.S : ℝ) := by linarith
  by_contra! hy
  have hy1 := lt_of_le_of_lt (le_mul_of_one_le_left (pos y).le hS) hy
  obtain ⟨z,hz,hmin⟩ := attained p.cont
  have hminy := hmin y (small y hy1)
  have hz1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hminy hS0.le) hy
  obtain ⟨T,hT⟩ := exists_gt (max (1 : ℝ)
    (max (p.S * p.penalty z / (1 - p.S * val z p)) (p.S / val z p ^ p.J)))
  have ht := (max_lt_iff.mp hT).1.le
  obtain ⟨ht1,ht2⟩ := max_lt_iff.mp (max_lt_iff.mp hT).2
  have hT0 : 0 < T := by linarith
  let K := (↑(p.D+1) : ℝ) * T
  have hk : T ≤ K := le_mul_of_one_le_left hT0.le (by norm_cast; omega)
  have hk0 := hT0.trans_le hk
  have hl : p.S * p.obj T z < K := by
    have hi := (div_lt_iff₀ (sub_pos.mpr hz1)).mp (ht1.trans_le hk)
    change (p.S : ℝ) * (K * val z p + p.penalty z) < K
    linarith only [hi]
  have hc : Continuous (p.obj T) := by
    unfold obj penalty
    exact (continuous_const.mul p.cont).add
      (continuous_finsetSum _ fun i _ => (continuous_apply i).pow _)
  obtain ⟨x,hx,hm⟩ := attained hc
  have hxl := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hm z hz) hS0.le) hl
  have hxx : K * val x p ≤ p.obj T x := le_add_of_nonneg_right (p.penalty_nn x)
  have hxs : p.S * val x p < 1 := by
    apply lt_of_mul_lt_mul_left _ hk0.le
    rw [mul_one,mul_left_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxx hS0.le) hxl
  have hg (u : ι → ℝ) : p.obj T x ≤ p.obj T u := by
    by_cases hu : val u p < 1
    · exact hm u (small u hu)
    have ho : 0 < p.obj T x := lt_of_lt_of_le (mul_pos hk0 (pos x)) hxx
    exact (le_mul_of_one_le_left ho.le hS).trans (hxl.le.trans
      ((le_mul_of_one_le_right hk0.le (le_of_not_gt hu)).trans
        (le_add_of_nonneg_right (p.penalty_nn u))))
  have hbig := (div_lt_iff₀ (pow_pos (pos z) p.J)).mp ht2
  exact p.critical_gap x T (p.crit T x hg) (pos x) hxs ht
    (hbig.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pos z).le (hmin _ hx) _) hT0.le))

def B : GridPoly ι → ℕ
  | C z => z.natAbs
  | X _ => 2
  | A q r => q.B + r.B
  | M q r => 2 * (q.B * r.B)

omit [Fintype ι] [DecidableEq ι] in
lemma bound (p : GridPoly ι) {x : ι → ℝ} (hx : x ∈ cube ι) :
    |val x p| ≤ (p.B : ℝ) := by
  induction p with
  | C z => simp [val,B]
  | X i => exact (abs_le.mpr ⟨hx.1 i,hx.2 i⟩).trans (by simp [B])
  | A p q hp hq =>
    rw [val,B,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | M p q hp hq =>
    rw [val,B,abs_mul,Nat.cast_mul,Nat.cast_mul]
    exact (mul_le_mul hp hq (abs_nonneg _) (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma lip (p : GridPoly ι) {x y : ι → ℝ} (hx : x ∈ cube ι) (hy : y ∈ cube ι)
    {u : ℝ} (hu : 0 ≤ u) (h : ∀ i, |x i-y i| ≤ u) :
    |val x p - val y p| ≤ p.B*u := by
  induction p with
  | C z => simp [val,B]; positivity
  | X i =>
    rw [val,val,B]
    exact (h i).trans (le_mul_of_one_le_left hu (by norm_num))
  | A p q hp hq =>
    rw [val,val,add_sub_add_comm,B,Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | M p q hp hq =>
    rw [val,val,B,Nat.cast_mul,Nat.cast_mul,
      show val x p * val x q - val y p * val y q =
        (val x p - val y p) * val x q + val y p * (val x q - val y q) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul hp (q.bound hx) (abs_nonneg _) (by positivity))
      (mul_le_mul (p.bound hy) hq (abs_nonneg _) (by positivity))).trans
    norm_num
    exact le_of_eq (by ring)

def mesh (p : GridPoly ι) : ℕ := 2 * p.S * p.B + 1

abbrev Nodes (ι : Type) (m : ℕ) := ι → Fin (4*m+1)

def point {m : ℕ} (a : Nodes ι m) (i : ι) : ℚ := (a i).val / (m : ℚ) - 2

omit [Fintype ι] [DecidableEq ι] in
lemma point_eq {m : ℕ} (a : Nodes ι m) (i : ι) :
    (point a i : ℝ) = (a i).val / (m : ℝ) - 2 := by simp [point]

lemma approx (m : ℕ) (hm : 0 < (m : ℝ)) {x : ι → ℝ} (hx : x ∈ cube ι) :
    ∃ a : Nodes ι m, (fun i => (point a i : ℝ)) ∈ cube ι ∧
      ∀ i, |(point a i : ℝ) - x i| ≤ 1 / (m : ℝ) := by
  let t (i : ι) := (x i + 2) * m
  have ht (i : ι) : 0 ≤ t i := mul_nonneg (by linarith [show -2 ≤ x i from hx.1 i]) hm.le
  have cap (i : ι) : ⌊t i⌋₊ ≤ 4*m := by
    have ht' : t i ≤ 4*(m : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [show x i ≤ 2 from hx.2 i]) hm.le
    exact_mod_cast (Nat.floor_le (ht i)).trans ht'
  let a : Nodes ι m := fun i => ⟨⌊t i⌋₊,Nat.lt_succ_of_le (cap i)⟩
  have hb (i : ι) : (point a i : ℝ) ≤ x i := by
    rw [point_eq,sub_le_iff_le_add,div_le_iff₀ hm]
    exact Nat.floor_le (ht i)
  refine ⟨a, ⟨?_,?_⟩, ?_⟩
  · intro i
    change -2 ≤ (point a i : ℝ)
    rw [point_eq]
    linarith [show (0:ℝ) ≤ (a i).val / (m : ℝ) by positivity]
  · exact fun i => (hb i).trans (hx.2 i)
  · intro i
    rw [abs_of_nonpos (sub_nonpos.mpr (hb i)), point_eq, neg_sub, sub_sub_eq_add_sub, sub_le_iff_le_add, ← add_div, le_div_iff₀ hm]
    have h := Nat.lt_floor_add_one (t i)
    change t i ≤ 1 + (⌊t i⌋₊ : ℝ)
    linarith

omit [Fintype ι] [DecidableEq ι] in
lemma cast_val (p : GridPoly ι) (x : ι → ℚ) :
    ((val x p : ℚ) : ℝ) = val (fun i => (x i : ℝ)) p := by
  induction p <;> simp_all [val]

lemma near (p : GridPoly ι) {x : ι → ℝ} (hx : x ∈ cube ι) (hz : val x p = 0) :
    ∃ a : Nodes ι p.mesh, 2*(p.S : ℚ)*val (point a) p ≤ 1 := by
  have hm : 0 < (p.mesh : ℝ) := by unfold mesh; positivity
  obtain ⟨a,ha,he⟩ := approx p.mesh hm hx
  refine ⟨a, ?_⟩
  have hl := p.lip ha hx (by positivity) he
  rw [hz,sub_zero, ← cast_val] at hl
  have hs := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hl)
    (show 0 ≤ 2 * (p.S : ℝ) by positivity)
  have h' : 2*(p.S : ℝ)*((val (point a) p : ℚ) : ℝ) ≤ 1 := by
    refine hs.trans ?_
    rw [← mul_assoc,← mul_div_assoc, mul_one,div_le_iff₀ hm,one_mul]
    simp [mesh]
  exact_mod_cast h'

section Weights
variable {α : Type} [Fintype α]

def kernelWeight (m : ℕ) (t : ℚ) : ℚ := 2 / (1 + t^m)

def mark (g : α → ℚ) : ℕ :=
  min 1 ⌊∑ a, kernelWeight (2 * Fintype.card α) (g a)⌋₊

lemma mark_one (g : α → ℚ) (h : ∀ a, 0 ≤ g a) (a : α) (ha : g a ≤ 1) :
    mark g = 1 := by
  unfold mark
  apply min_eq_left
  rw [Nat.one_le_floor_iff]
  apply le_trans _ (single_le_sum (f := fun i => kernelWeight (2 * Fintype.card α) (g i))
    (fun i _ => by unfold kernelWeight; have := h i; positivity) (mem_univ a))
  have ht := h a
  unfold kernelWeight
  rw [le_div_iff₀ (by positivity), one_mul]
  linarith [pow_le_one₀ ht ha (n := 2 * Fintype.card α)]

lemma mark_zero (g : α → ℚ) (h : ∀ a, 2 ≤ g a) : mark g = 0 := by
  let n := Fintype.card α
  have hh : ∑ a, kernelWeight (2*n) (g a) < 1 := by
    calc
      _ ≤ ∑ _ : α, (2:ℚ) / (1+2^(2*n)) := by
        apply sum_le_sum
        intro a _
        unfold kernelWeight
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (add_le_add le_rfl (pow_le_pow_left₀ (by norm_num) (h a) _))
      _ < 1 := by
        rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
        change (n : ℚ) * 2 < _
        have hi : (2:ℚ)*n < 2^(2*n) := by exact_mod_cast (Nat.lt_two_pow_self (n:=2*n))
        linarith
  unfold mark
  rw [Nat.floor_eq_zero.mpr hh,min_eq_right (Nat.zero_le _)]
end Weights

def test (p : GridPoly ι) : ℕ :=
  mark fun a : Nodes ι p.mesh => 2 * (p.S : ℚ) * val (point a) p

lemma true_test (p : GridPoly ι) (nn : ∀ x : ι → ℝ, 0 ≤ val x p)
    (small : ∀ x : ι → ℝ, val x p < 1 → x ∈ cube ι)
    (h : ∃ x : ι → ℝ, val x p = 0) : p.test = 1 := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨a,ha⟩ := p.near (small x (by rw [hx]; norm_num)) hx
  refine mark_one _ ?_ a ha
  intro b
  have hq := nn (fun i => (point b i : ℝ))
  rw [← cast_val] at hq
  exact mul_nonneg (by positivity) (by exact_mod_cast hq)

lemma false_test (p : GridPoly ι) (nn : ∀ x : ι → ℝ, 0 ≤ val x p)
    (small : ∀ x : ι → ℝ, val x p < 1 → x ∈ cube ι)
    (h : ¬∃ x : ι → ℝ, val x p = 0) : p.test = 0 := by
  apply mark_zero
  intro a
  have hq := p.gap small (fun x => lt_of_le_of_ne (nn x) fun he => h ⟨x,he.symm⟩)
    (fun i => (point a i : ℝ))
  rw [← cast_val] at hq
  have ht : 1 ≤ (p.S : ℚ) * val (point a) p := by exact_mod_cast hq
  linarith

end GridPoly

open GridPoly
abbrev Idx (k : ℕ) := Fin k × Fin 12 × Fin 12 × Bool
abbrev Mat := Matrix (Fin 12) (Fin 12) ℂ

def sumE {n : ℕ} (f : Fin n → GridPoly ι) : GridPoly ι := (List.ofFn f).foldr A (C 0)
omit [Fintype ι] [DecidableEq ι] in
lemma sumE_val {n : ℕ} (f : Fin n → GridPoly ι) (x : ι → ℝ) :
    val x (sumE f) = ∑ i, val x (f i) := by
  have he (l : List (GridPoly ι)) :
      val x (l.foldr A (C 0)) = (l.map (val x)).sum := by
    induction l with
    | nil => simp [val]
    | cons a l ih => simp only [List.foldr_cons,val,List.map_cons,List.sum_cons,ih]
  rw [sumE,he,List.map_ofFn,List.sum_ofFn]
  rfl

def minusE (p q : GridPoly ι) := A p (M (C (-1)) q)
def sqE (p : GridPoly ι) := M p p

variable {k : ℕ}
def reE (a b : Fin k) (j l : Fin 12) : GridPoly (Idx k) :=
  sumE fun i : Fin 12 =>
    A (M (X (a,i,j,false)) (X (b,i,l,false))) (M (X (a,i,j,true)) (X (b,i,l,true)))

def imE (a b : Fin k) (j l : Fin 12) : GridPoly (Idx k) :=
  sumE fun i : Fin 12 =>
    minusE (M (X (a,i,j,false)) (X (b,i,l,true))) (M (X (a,i,j,true)) (X (b,i,l,false)))

def cost (a b : Fin k) (j l : Fin 12) : GridPoly (Idx k) :=
  if a = b then
    A (sqE (minusE (reE a b j l) (C (if j = l then 1 else 0)))) (sqE (imE a b j l))
  else
    sqE (minusE (M (C 12) (A (sqE (reE a b j l)) (sqE (imE a b j l)))) (C 1))

/-- The sum of the squared diagonal, orthogonality and unbiasedness errors. -/
def objective (k : ℕ) : GridPoly (Idx k) :=
  sumE fun a => sumE fun b => sumE fun j => sumE fun l => cost a b j l

noncomputable def mat (x : Idx k → ℝ) (a : Fin k) : Mat :=
  fun i j => ⟨x (a,i,j,false),x (a,i,j,true)⟩

lemma re_val (x : Idx k → ℝ) (a b : Fin k) (j l : Fin 12) :
    val x (reE a b j l) = ((star (mat x a) * mat x b) j l).re := by
  simp [reE,sumE_val,val,Matrix.mul_apply,Matrix.star_apply,Complex.re_sum,mat,
    Complex.mul_re]

lemma im_val (x : Idx k → ℝ) (a b : Fin k) (j l : Fin 12) :
    val x (imE a b j l) = ((star (mat x a) * mat x b) j l).im := by
  simp [imE,sumE_val,minusE,val,Matrix.mul_apply,Matrix.star_apply,Complex.im_sum,mat,
    Complex.mul_im]

lemma cost_self (x : Idx k → ℝ) (a : Fin k) (j l : Fin 12) :
    val x (cost a a j l) = (val x (reE a a j l) - (if j = l then 1 else 0))^2 +
      val x (imE a a j l)^2 := by
  by_cases h : j = l <;> simp [cost,minusE,sqE,val,h,pow_two,sub_eq_add_neg]

lemma cost_other (x : Idx k → ℝ) (a b : Fin k) (j l : Fin 12) (h : a ≠ b) :
    val x (cost a b j l) = (12 * ‖(star (mat x a) * mat x b) j l‖ ^ 2 - 1)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [cost,h,minusE,sqE,val,re_val,im_val,
    pow_two, sub_eq_add_neg]

lemma cost_nn (x : Idx k → ℝ) (a b : Fin k) (j l : Fin 12) :
    0 ≤ val x (cost a b j l) := by
  by_cases h : a = b
  · subst b
    rw [cost_self]
    positivity
  · rw [cost_other x a b j l h]
    positivity

lemma obj_sum (x : Idx k → ℝ) : val x (objective k) =
    ∑ u : Fin k × Fin k × Fin 12 × Fin 12, val x (cost u.1 u.2.1 u.2.2.1 u.2.2.2) := by
  simp only [Fintype.sum_prod_type,objective,sumE_val]

lemma cost_le (x : Idx k → ℝ) (a b : Fin k) (j l : Fin 12) :
    val x (cost a b j l) ≤ val x (objective k) := by
  rw [obj_sum]
  exact single_le_sum (f := fun u : Fin k × Fin k × Fin 12 × Fin 12 =>
    val x (cost u.1 u.2.1 u.2.2.1 u.2.2.2)) (fun _ _ => cost_nn _ _ _ _ _)
    (mem_univ (a,b,j,l))

lemma obj_nn (x : Idx k → ℝ) : 0 ≤ val x (objective k) := by
  rw [obj_sum]
  exact sum_nonneg fun _ _ => cost_nn _ _ _ _ _

lemma obj_small (x : Idx k → ℝ) (h : val x (objective k) < 1) : x ∈ cube (Idx k) := by
  have hx (u : Idx k) : |x u| ≤ 2 := by
    obtain ⟨a,i,j,b⟩ := u
    have hh := (cost_le x a a j j).trans_lt h
    rw [cost_self,if_pos rfl] at hh
    have ht : val x (reE a a j j) < 2 := by
      nlinarith [sq_nonneg (val x (imE a a j j))]
    have hu : x (a,i,j,false)^2 + x (a,i,j,true)^2 ≤ val x (reE a a j j) := by
      simp only [reE,sumE_val,val,← sq]
      exact single_le_sum (f := fun r : Fin 12 => x (a,r,j,false)^2 + x (a,r,j,true)^2)
        (fun r _ => by positivity) (mem_univ i)
    rw [abs_le]
    cases b <;> constructor <;> nlinarith [sq_nonneg (x (a,i,j,true)),sq_nonneg (x (a,i,j,false))]
  exact ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩

lemma cost_self_zero (x : Idx k → ℝ) (a : Fin k) (j l : Fin 12) :
    val x (cost a a j l) = 0 ↔ (star (mat x a) * mat x a) j l = (1 : Mat) j l := by
  rw [cost_self, re_val, im_val, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff,sq_eq_zero_iff,sub_eq_zero,Complex.ext_iff,Matrix.one_apply]
  by_cases h : j = l <;> simp [h]

lemma cost_other_zero (x : Idx k → ℝ) (a b : Fin k) (j l : Fin 12) (h : a ≠ b) :
    val x (cost a b j l) = 0 ↔ ‖(star (mat x a) * mat x b) j l‖^2 = ((12 : ℕ) : ℝ)⁻¹ := by
  rw [cost_other x a b j l h,sq_eq_zero_iff]
  norm_num
  constructor <;> intro he <;> linarith

def OK (b : Fin k → Mat) : Prop :=
  (∀ a, star (b a) * b a = 1) ∧
  ∀ a c, a ≠ c → ∀ j l, ‖(star (b a) * b c) j l‖^2 = ((12 : ℕ) : ℝ)⁻¹

lemma obj_ok (x : Idx k → ℝ) : val x (objective k) = 0 ↔ OK (mat x) := by
  constructor
  · intro hz
    have hf (a b : Fin k) (j l : Fin 12) : val x (cost a b j l) = 0 :=
      le_antisymm ((cost_le x a b j l).trans hz.le) (cost_nn x a b j l)
    exact ⟨fun a => Matrix.ext fun j l => (cost_self_zero x a j l).mp (hf a a j l),
      fun a b h j l => (cost_other_zero x a b j l h).mp (hf a b j l)⟩
  · intro h
    rw [obj_sum]
    apply sum_eq_zero
    rintro ⟨a,b,j,l⟩ _
    by_cases he : a = b
    · subst b
      exact (cost_self_zero x a j l).mpr (by rw [h.1])
    · exact (cost_other_zero x a b j l he).mpr (h.2 a b he j l)

lemma encode (b : Fin k → Mat) : ∃ x, mat x = b := by
  refine ⟨fun u => if u.2.2.2 then (b u.1 u.2.1 u.2.2.1).im else
    (b u.1 u.2.1 u.2.2.1).re, ?_⟩
  funext a
  apply Matrix.ext
  intro j l
  exact Complex.ext rfl rfl

noncomputable def ray (U : Mat) (i : Fin 12) : Mat := fun j l => U j i * star (U l i)
noncomputable def probe (U : Mat) (i : Fin 12) : Mat →ₗ[ℂ] ℂ :=
  ∑ j, ∑ l, (star (U j i) * U l i) • Matrix.entryLinearMap ℂ ℂ j l

lemma probe_ray (U V : Mat) (i j : Fin 12) : probe U i (ray V j) =
    ((‖(star U * V) i j‖^2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow,← Complex.conj_mul']
  simp only [probe,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Matrix.mul_apply, Matrix.star_apply,map_sum,map_mul,Finset.sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro r _
  change star (U r i) * U l i * (V r j * star (V l j)) =
    star (star (U l i)) * star (V l j) * (star (U r i) * V r j)
  rw [star_star]
  ring

lemma biorthogonal (b : Fin k → Mat) (hb : OK b) (u v : Fin k × Fin 11) :
    (probe (b u.1) u.2.castSucc - probe (b u.1) (Fin.last 11))
      (ray (b v.1) v.2.castSucc) = if v = u then 1 else 0 := by
  obtain ⟨a,i⟩ := u
  obtain ⟨c,j⟩ := v
  simp only [LinearMap.sub_apply,probe_ray]
  by_cases h : a = c
  · subst c
    rw [hb.1, Matrix.one_apply, Matrix.one_apply,
        if_neg (Fin.castSucc_ne_last j).symm]
    by_cases e : i = j
    · subst j
      simp
    · have hn := (Fin.castSucc_injective 11).ne e
      simp [hn, Ne.symm e]
  · simp [hb.2 a c h,Ne.symm h]

/-- Eleven projectors per basis admit simultaneous duals by subtracting the last column probe. They are independent in complex dimension 144. -/
theorem cap (b : Fin k → Mat) (hb : OK b) : k ≤ 13 := by
  have hi : LinearIndependent ℂ (fun v : Fin k × Fin 11 => ray (b v.1) v.2.castSucc) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg u
    have he := congrArg (probe (b u.1) u.2.castSucc - probe (b u.1) (Fin.last 11)) hg
    rw [map_sum,map_zero] at he
    simp only [map_smul, biorthogonal b hb, smul_eq_mul,mul_ite,mul_one,mul_zero,
      Fintype.sum_ite_eq'] at he
    exact he
  have h := hi.fintype_card_le_finrank
  simp [Mat,Module.finrank_matrix] at h
  omega

/-- A finite integer constructed with rational operations, powers and floors. -/
def arith (m : ℕ) : ℕ := ∑ i ∈ range m, (objective (i+1)).test

def feasible (n : ℕ) : Prop := ∃ b : Fin n → Mat, OK b

lemma down {m n : ℕ} (h : feasible n) (h' : m ≤ n) : feasible m := by
  obtain ⟨b, hb⟩ := h
  refine ⟨fun i => b (Fin.castLE h' i),fun i => hb.1 _,?_⟩
  intro i j hij
  exact hb.2 _ _ (fun e => hij (Fin.ext (congrArg (@Fin.val n) e)))

lemma equiv_zero (n : ℕ) : feasible n ↔ ∃ x : Idx n → ℝ, val x (objective n) = 0 := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨x,rfl⟩ := encode b
    exact ⟨x,(obj_ok x).mpr hb⟩
  · rintro ⟨x,hx⟩
    exact ⟨mat x, (obj_ok x).mp hx⟩

lemma attain (m : ℕ) : feasible (arith m) ∧ arith m ≤ m ∧
    ∀ j, j ≤ m → feasible j → j ≤ arith m := by
  induction m with
  | zero =>
    rw [arith,range_zero,sum_empty]
    exact ⟨⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩,le_rfl,fun _ h _ => h⟩
  | succ m ih =>
    rw [show arith (m+1) = arith m + (objective (m+1)).test from sum_range_succ _ _]
    by_cases h : feasible (m+1)
    · have ht := (objective (m+1)).true_test obj_nn obj_small ((equiv_zero _).mp h)
      have he := le_antisymm ih.2.1 (ih.2.2 m le_rfl (down h (Nat.le_succ _)))
      rw [ht,he]
      exact ⟨h,le_rfl,fun _ hj _ => hj⟩
    · have ht := (objective (m+1)).false_test obj_nn obj_small (mt (equiv_zero _).mpr h)
      rw [ht,add_zero]
      refine ⟨ih.1, ih.2.1.trans (Nat.le_succ _),fun j hj hfj => ih.2.2 j ?_ hfj⟩
      exact Nat.le_of_lt_succ (lt_of_le_of_ne hj (by rintro rfl; contradiction))

theorem optimal : feasible (arith 13) ∧ ∀ k, feasible k → k ≤ arith 13 := by
  refine ⟨(attain 13).1,fun n h => (attain 13).2.2 n ?_ h⟩
  obtain ⟨b,hb⟩ := h
  exact cap b hb


theorem bridge (k : ℕ) : feasible k ↔ OpenQuantumProblem13.HasMUBs 12 k := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun a => ⟨b a, Matrix.mem_unitaryGroup_iff'.mpr (hb.1 a)⟩, ?_⟩
    intro a c h
    exact hb.2 a c h
  · rintro ⟨b, hb⟩
    exact ⟨fun a => (b a : Mat), fun a => Matrix.mem_unitaryGroup_iff'.mp (b a).property,
      fun a c h => hb h⟩

end Twelve

def OMA.answer : ℕ := Twelve.arith 13

theorem Twelve.explicit_max : OpenQuantumProblem13.IsMaxMUBCount 12 OMA.answer := by
  exact ⟨(Twelve.bridge _).mp Twelve.optimal.1,
    fun k h => Twelve.optimal.2 k ((Twelve.bridge k).mpr h)⟩

theorem OMA.solution : OpenQuantumProblem13.mutuallyUnbiasedBases_dim12.answer = OMA.answer → type_of% @OpenQuantumProblem13.mutuallyUnbiasedBases_dim12 := by
  intro h
  rw [h]
  exact Twelve.explicit_max
