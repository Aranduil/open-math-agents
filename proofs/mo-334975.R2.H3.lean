import OMAReductions.R_mo_334975_R2
import Mathlib
-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Source: https://mathoverflow.net/questions/334975
-- Use (12*|A|)^3, (108*|B|)^2. For A < 0 the difference in
-- absolute value is 27 times the model discriminant in absolute value.
-- For A >= 0 the sum itself is bounded. All nonsingular pairs are
-- covered, regardless of minimality. Signs are retained in the injection.
-- The square-cube estimates and scale selection are adapted from
-- @qtyan0721 on MO 510833 (24 December), after Chan and Koymans,
-- Counting elliptic curves by discriminant, arXiv:2611.31390.
-- Source: https://github.com/qtyan0721/open-math-agents/tree/mo510833-shifts24/papers/mo-510833-shifts24
-- Copyright 2026 qtyan0721. Apache 2.0. Prepared with OpenAI Codex.
-- This discharges the arithmetic input with rational abc following
-- constantterm/gln, using the Lean 4.33 port of OpenAI's proof by
-- @laurilehtinen, @ddanila and others on ABC.abc.variants.lt_constant_mul.R3.
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI

/- A finite box for the cube-square cusp. qtyan0721 with OpenAI Codex.
   Based on the shifted quartic of Chan and Koymans, arXiv 2611.31390,
   Section 2. The integer packing bound is proved below. -/
namespace Cusp510833

theorem scale {n Z : ℕ} (hn : 1 ≤ n) (hl : n^20 ≤ Z) (hh : Z ≤ n^80) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ n^15 ∧ n^20*d^4 ≤ Z ∧ 2*Z ≤ 32*(n^20*d^4) := by
  let P := fun d : ℕ => n^20*d^4 ≤ Z
  have hb : 1 ≤ n^15 := Nat.one_le_pow _ _ hn
  have hp : P 1 := by simpa [P] using hl
  let d := Nat.findGreatest P (n^15)
  have hd : 1 ≤ d := Nat.le_findGreatest hb hp
  have hmax : d ≤ n^15 := Nat.findGreatest_le _
  refine ⟨d, hd, hmax, Nat.findGreatest_spec hb hp, ?_⟩
  have hu : Z ≤ n^20*(2*d)^4 := by
    by_cases e : d = n^15
    · calc
        Z ≤ n^80 := hh
        _ = n^20*d^4 := by rw [e]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have hnext : ¬ P (d+1) := fun h => (show ¬ d+1 ≤ d by omega)
      (Nat.le_findGreatest (show d+1 ≤ n^15 by omega) h)
    change ¬ n^20*(d+1)^4 ≤ Z at hnext
    exact (le_of_not_ge hnext).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  calc
    2*Z ≤ 2*(n^20*(2*d)^4) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

theorem approximate (a : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ u v : ℤ, 1 ≤ v ∧ v ≤ d ∧ Nat.Coprime u.natAbs v.natAbs ∧
      |(u:ℝ) - a*v| ≤ 1/(d:ℝ) := by
  obtain ⟨q,h,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le a hd
  have hq' := q.pos
  refine ⟨q.num,(q.den:ℤ),by exact_mod_cast hq',by exact_mod_cast hq,?_,?_⟩
  · simpa using q.reduced
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq0 : (0:ℝ) < q.den := by exact_mod_cast hq'
  rw [Int.cast_natCast, abs_sub_comm]
  rw [← div_div, le_div_iff₀ hq0, ← abs_of_pos hq0, ← abs_mul, sub_mul,
    Rat.cast_def, div_mul_cancel₀ _ hq0.ne'] at h
  exact h.trans (by gcongr; linarith)

theorem delta_bound {x y a B d : ℝ} (hB : 1 ≤ B) (hd : 1 ≤ d)
    (hy : 0 ≤ y) (hlo : B^2*d^4 ≤ x) (hhi : x ≤ 32*(B^2*d^4))
    (hne : |x^3-y^2| ≤ B^3) (ha : 0 ≤ a) (he : a^2 = x) :
    a ≤ 6*B*d^2 ∧ |a^3-y| ≤ 1/d^6 := by
  subst x
  have hb : 0 < B := by linarith
  have hd0 : 0 < d := by linarith
  have hl : B*d^2 ≤ a := by
    apply le_of_sq_le_sq _ ha
    calc
      _ = B^2*d^4 := by ring
      _ ≤ _ := hlo
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    exact hhi.trans (by nlinarith [show 0 ≤ B^2*d^4 by positivity])
  apply (le_div_iff₀ (by positivity : 0 < d^6)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B^3)
  calc
    B^3 * (|a^3-y| * d^6) = |a^3-y| * (B*d^2)^3 := by ring
    _ ≤ |a^3-y| * (a^3+y) := by gcongr; exact (pow_le_pow_left₀ (by positivity) hl 3).trans (le_add_of_nonneg_right hy)
    _ = |(a^2)^3-y^2| := by
      rw [show (a^2)^3-y^2=(a^3-y)*(a^3+y) by ring, abs_mul,abs_of_nonneg (show 0 ≤ a^3+y by positivity)]
    _ ≤ B^3 := hne
    _ = _ := by ring

end Cusp510833

namespace Cusp510833

theorem shift_bounds {a y u v B d : ℝ}
    (ha : 0 ≤ a) (hu : |u-a*v| ≤ 1/d) (hv : 1 ≤ v) (hvd : v ≤ d)
    (hB : 1 ≤ B) (haa : a ≤ 6*B*d^2) (hy : |a^3-y| ≤ 1/d^6) :
    let r := u^2-a^2*v^2
    let w := u^3-3*a^2*u*v^2+2*y*v^3
    |r| ≤ 13*B*d*v ∧ |w| ≤ 21*B*v ∧ d*|4*u*w-3*r^2| ≤ 81*B*v := by
  dsimp only
  have hv0 : 0 < v := by linarith
  have hd : 1 ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  have hb : 0 < B := by linarith
  have h1 : 1 ≤ B*v := one_le_mul_of_one_le_of_one_le hB hv
  have h2 : 1 ≤ B*v*d^2 := one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hd)
  have hu' : |u| ≤ 7*B*d^2*v := by
    calc
      _ = |(u-a*v)+a*v| := by rw [sub_add_cancel]
      _ ≤ |u-a*v| + |a*v| := abs_add_le _ _
      _ ≤ 1 + 6*B*d^2*v := by
        rw [abs_of_nonneg (mul_nonneg ha hv0.le)]
        exact add_le_add (hu.trans ((div_le_iff₀ hd0).mpr (by linarith)))
          (mul_le_mul_of_nonneg_right haa hv0.le)
      _ ≤ _ := by linarith
  have upper (j : ℝ) (hj : 0 ≤ j) : |u+j*v*a| ≤ (7+6*j)*B*d^2*v := by
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (show 0 ≤ j*v*a by positivity)]
    calc
      _ ≤ 7*B*d^2*v+j*v*(6*B*d^2) := by gcongr
      _ = _ := by ring
  have e1 : 1 ≤ d^3 := one_le_pow₀ hd
  have e2 : 1 ≤ B*v*d^3 := one_le_mul_of_one_le_of_one_le h1 e1
  refine ⟨?_,?_,?_⟩
  · rw [show u^2-a^2*v^2=(u-a*v)*(u+1*v*a) by ring,abs_mul]
    calc
      _ ≤ 1/d * ((7+6*1)*B*d^2*v) := mul_le_mul hu (upper 1 (by norm_num)) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  · rw [show u^3-3*a^2*u*v^2+2*y*v^3=(u-a*v)^2*(u+2*v*a)-2*(a^3-y)*v^3 by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_pos (by positivity : 0 < v^3)]
    calc
      _ ≤ (1/d)^2*((7+6*2)*B*d^2*v)+2*(1/d^6)*d^3 := by
        have hx := upper 2 (by norm_num)
        gcongr
      _ ≤ 21*B*v := by field_simp; linarith
  · rw [show 4*u*(u^3-3*a^2*u*v^2+2*y*v^3)-3*(u^2-a^2*v^2)^2 =
        (u-a*v)^3*(u+3*v*a)-8*(a^3-y)*u*v^3 by ring]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hd0.le).trans
    rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<8),
        abs_of_pos (by positivity : 0 < v^3)]
    calc
      _ ≤ d*((1/d)^3*((7+6*3)*B*d^2*v)+8*(1/d^6)*(7*B*d^2*v)*d^3) := by
        have hx := upper 3 (by norm_num)
        gcongr
      _ = 81*B*v := by field_simp; ring

end Cusp510833

namespace Cusp510833

abbrev Word := ℤ × ℤ × ℤ × ℤ

def admissible (n d : ℕ) (c : Word) : Prop :=
  let (u,v,r,w) := c
  1 ≤ v ∧ v ≤ (d:ℤ) ∧ Nat.Coprime u.natAbs v.natAbs ∧
  |r| ≤ 13*(n:ℤ)^10*d*v ∧ |w| ≤ 21*(n:ℤ)^10*v ∧
  (d:ℤ)*|4*u*w-3*r^2| ≤ 81*(n:ℤ)^10*v ∧
  v^2 ∣ u^2-r ∧ v^3 ∣ w+2*u^3-3*u*r ∧
  (w=0 → r ≠ 0 ∧ |r^2*(3*u^2-4*r)| ≤ 4*(n:ℤ)^30*v^6)

def decode (c : Word) : ℕ × ℕ :=
  let (u,v,r,w) := c
  (((u^2-r)/v^2).toNat, ((w+2*u^3-3*u*r)/(2*v^3)).toNat)

theorem disc (u v x y : ℤ) :
    let r := u^2-x*v^2
    let w := u^3-3*x*u*v^2+2*y*v^3
    4*(x^3-y^2)*v^6 = r^2*(3*u^2-4*r)+w*(6*r*u-4*u^3-w) := by
  dsimp only; ring

theorem regularity {x y n u v : ℤ} (hv : 1 ≤ v)
    (hne : x^3 ≠ y^2) (hb : |x^3-y^2| ≤ n^30)
    (hw : u^3-3*x*u*v^2+2*y*v^3 = 0) :
    let r := u^2-x*v^2
    r ≠ 0 ∧ |r^2*(3*u^2-4*r)| ≤ 4*n^30*v^6 := by
  dsimp only
  have eq := disc u v x y
  dsimp only at eq
  rw [hw,zero_mul,add_zero] at eq
  have hv' : 0 < v := by omega
  constructor
  · intro h
    rw [h, zero_pow (by decide : 2 ≠ 0),zero_mul] at eq
    exact (mul_ne_zero (mul_ne_zero (by decide : (4:ℤ) ≠ 0)
      (sub_ne_zero.mpr hne)) (by positivity)) eq
  · rw [← eq, abs_mul, abs_mul, abs_of_pos (by decide : (0:ℤ) < 4),
        abs_of_pos (show 0 < v^6 by positivity)]
    gcongr

theorem encode {n d x y : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hl : n^20*d^4 ≤ x) (hh : x ≤ 32*(n^20*d^4))
    (hne : x^3 ≠ y^2) (h1 : x^3 ≤ y^2+n^30) (h2 : y^2 ≤ x^3+n^30) :
    ∃ c : Word, admissible n d c ∧ decode c = (x,y) := by
  let a := Real.sqrt x
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have he : a^2 = (x:ℝ) := Real.sq_sqrt (by positivity)
  have hn' : (1:ℝ) ≤ (n:ℝ)^10 := one_le_pow₀ (by exact_mod_cast hn)
  have hl' : ((n:ℝ)^10)^2*d^4 ≤ (x:ℝ) := by
    rw [← pow_mul]; exact_mod_cast hl
  have hh' : (x:ℝ) ≤ 32*(((n:ℝ)^10)^2*d^4) := by
    rw [← pow_mul]; exact_mod_cast hh
  have hb : |(x:ℤ)^3-(y:ℤ)^2| ≤ (n:ℤ)^30 := by
    have p : (x:ℤ)^3 ≤ (y:ℤ)^2+(n:ℤ)^30 := by exact_mod_cast h1
    have q : (y:ℤ)^2 ≤ (x:ℤ)^3+(n:ℤ)^30 := by exact_mod_cast h2
    rw [abs_le]; omega
  have hb' : |(x:ℝ)^3-(y:ℝ)^2| ≤ ((n:ℝ)^10)^3 := by
    rw [← pow_mul]
    exact_mod_cast hb
  obtain ⟨haa,hy⟩ := delta_bound hn' (by exact_mod_cast hd : (1:ℝ) ≤ d)
    (Nat.cast_nonneg y) hl' hh' hb' ha he
  obtain ⟨u,v,hv,hvd,hc,hu⟩ := approximate a hd
  obtain ⟨hr,hw,hs⟩ := shift_bounds ha hu (by exact_mod_cast hv : (1:ℝ) ≤ v)
    (by exact_mod_cast hvd) hn' haa hy
  rw [he] at hr hw hs
  let r : ℤ := u^2-x*v^2
  let w : ℤ := u^3-3*x*u*v^2+2*y*v^3
  have e1 : u^2-r = v^2*x := by dsimp [r]; ring
  have e2 : w+2*u^3-3*u*r = 2*v^3*y := by dsimp [r,w]; ring
  have hv0 : 0 < v := by omega
  refine ⟨(u,v,r,w),⟨hv,hvd,hc,?_,?_,?_,⟨x,e1⟩,⟨2*y,?_⟩,?_⟩,?_⟩
  · dsimp [r]; exact_mod_cast hr
  · dsimp [w]; exact_mod_cast hw
  · dsimp [r,w]; exact_mod_cast hs
  · rw [e2]; ring
  · exact regularity hv (by exact_mod_cast hne) hb
  · dsimp [decode]
    rw [e1,e2,Int.mul_ediv_cancel_left _ (by positivity),Int.mul_ediv_cancel_left _ (by positivity),
      Int.toNat_natCast,Int.toNat_natCast]

/-- A pure integer box, with no square-root or thin-curve condition. -/
def Packing (K : ℕ) : Prop :=
  ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → d ≤ n^15 →
    ∃ F : Finset Word, F.card ≤ K*n^28 ∧ ∀ c, admissible n d c → c ∈ F

theorem shell {K : ℕ} (hp : Packing K) (n Z : ℕ) (hn : 1 ≤ n)
    (hl : n^20 ≤ Z) (hh : Z ≤ n^80) :
    ∃ F : Finset (ℕ × ℕ), F.card ≤ K*n^28 ∧
    ∀ x y : ℕ, Z ≤ x → x < 2*Z → x^3 ≠ y^2 → x^3 ≤ y^2+n^30 →
      y^2 ≤ x^3+n^30 → (x,y) ∈ F := by
  obtain ⟨d,hd,hd',h1,h2⟩ := scale hn hl hh
  obtain ⟨T,ht,ht'⟩ := hp n d hn hd hd'
  refine ⟨T.image decode,Finset.card_image_le.trans ht,?_⟩
  intro x y hx hx' hne h3 h4
  obtain ⟨c,hc,he⟩ := encode hn hd (h1.trans hx) (hx'.le.trans h2) hne h3 h4
  exact Finset.mem_image.mpr ⟨c,ht' c hc,he⟩

end Cusp510833

namespace Cusp510833
open Filter Finset
theorem divisor_growth (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ m : ℕ, m.divisors.card ^ k ≤ C*m := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 2 by norm_num)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let A := (N+1)^k+1
  have prime_step (p e : ℕ) (hp : Nat.Prime p) :
      (e+1)^k ≤ (if p < 2^k then A else 1) * p^e := by
    split
    · have hpe : 1 ≤ p^e := Nat.one_le_pow _ _ hp.pos
      by_cases he : e+1 < N
      · exact (Nat.pow_le_pow_left (show e+1 ≤ N+1 by omega) _).trans
          ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hpe))
      have he' := hN (e+1) (by omega)
      change ((e+1:ℕ):ℝ)^k / 2^(e+1) < 1/2 at he'
      rw [div_lt_iff₀ (by positivity),pow_succ,show (1/2:ℝ)*(2^e*2) = 2^e by ring] at he'
      have hk : (e+1)^k ≤ 2^e := by exact_mod_cast he'.le
      exact hk.trans ((Nat.pow_le_pow_left hp.two_le _).trans
        (Nat.le_mul_of_pos_left _ (by unfold A; omega)))
    · rename_i hbig
      rw [one_mul]
      calc
        _ ≤ (2^e)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self _
        _ = (2^k)^e := by rw [← pow_mul,← pow_mul,mul_comm e k]
        _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt hbig) _
  refine ⟨A^(2^k),fun m => ?_⟩
  by_cases hm : m = 0
  · subst m
    -- only positive powers of the divisor count will be used
    simp [hk.ne']
  rw [Nat.card_divisors hm, ← prod_pow]
  apply (prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hmem =>
    prime_step p (m.factorization p) (Nat.mem_primeFactors.mp hmem).1)).trans
  rw [prod_mul_distrib, ← prod_filter, prod_const]
  have hx : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm
  rw [hx]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by unfold A; omega)
  exact (card_le_card (t := range (2^k))
    (fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans (card_range _).le

theorem divisor_uniform (a b : ℕ) (ha : 0 < a) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n m : ℕ, 1 ≤ n → m ≤ b*n^a → m.divisors.card ≤ C*n := by
  obtain ⟨K,h⟩ := divisor_growth a ha
  refine ⟨K*b+1,by omega,fun n m _ hm => ?_⟩
  apply (Nat.pow_le_pow_iff_left ha.ne').mp
  rw [mul_pow]
  apply (h m).trans
  calc
    _ ≤ K * (b*n^a) := Nat.mul_le_mul_left _ hm
    _ = K*b*n^a := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (le_self_pow₀ (by omega) ha.ne'))

end Cusp510833

namespace Cusp510833
open Finset
variable {α β : Type} [DecidableEq β]

theorem by_key {s : Finset α} (f : α → β) {A B : ℝ}
    (hb : 0 ≤ B) (ha : ((s.image f).card:ℝ) ≤ A)
    (hf : ∀ b : β, ∀ t : Finset α, t ⊆ s → (∀ a ∈ t, f a = b) → (t.card:ℝ) ≤ B) :
    (s.card:ℝ) ≤ A*B := by
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=s.image f) (s:=s)
    (fun a h => mem_image_of_mem _ h),Nat.cast_sum]
  refine (sum_le_sum (g := fun _ => B) (fun b _ => hf b _
    (filter_subset _ s) (fun a h => (mem_filter.mp h).2))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ha hb

theorem img_le {s : Finset α} (f : α → β) {C : ℝ}
    (h : ((s.image f).card:ℝ) ≤ C)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b) :
    (s.card:ℝ) ≤ C := by
  rwa [card_image_of_injOn (fun a ha b hb => hinj a ha b hb)] at h

theorem by_cases_card {s : Finset α} (P : α → Prop) {A B : ℝ}
    (a : ∀ t : Finset α, t ⊆ s → (∀ x ∈ t, P x) → (t.card:ℝ) ≤ A)
    (b : ∀ t : Finset α, t ⊆ s → (∀ x ∈ t, ¬ P x) → (t.card:ℝ) ≤ B) :
    (s.card:ℝ) ≤ A+B := by
  classical
  have ha := a _ (filter_subset P s) (fun _ h => (mem_filter.mp h).2)
  have hb := b _ (filter_subset (fun x => ¬ P x) s) (fun _ h => (mem_filter.mp h).2)
  have h := add_le_add ha hb
  rwa [← Nat.cast_add, card_filter_add_card_filter_not] at h

theorem ap {s : Finset ℤ} {m a : ℤ} {B : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hp : 0 ≤ B) (hr : ∀ i ∈ s, |(i:ℝ)| ≤ B)
    (hd : ∀ i ∈ s, ∀ j ∈ s, m ∣ a*(i-j)) :
    (s.card:ℝ) ≤ 2*B*a/m+1 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  by_cases he : s.Nonempty
  · let u := s.min' he
    let v := s.max' he
    have hu : u ∈ s := min'_mem s he
    have hv : v ∈ s := max'_mem s he
    let code := fun i : ℤ => a*(i-u)/m
    have e (i : ℤ) (hi : i ∈ s) : code i * m = a*(i-u) := Int.ediv_mul_cancel (hd i hi u hu)
    have mono (i : ℤ) (hi : i ∈ s) : 0 ≤ code i ∧ code i ≤ code v := by
      constructor
      · apply nonneg_of_mul_nonneg_left _ hm
        rw [e i hi]
        exact mul_nonneg ha.le (sub_nonneg.mpr (min'_le s i hi))
      · apply le_of_mul_le_mul_right _ hm
        rw [e i hi,e v hv]
        apply mul_le_mul_of_nonneg_left _ ha.le; gcongr; exact le_max' s i hi
    have hinj : Set.InjOn code (s : Set ℤ) := by
      intro i hi j hj h
      have eq := congrArg (· * m) h
      rw [e i hi,e j hj] at eq
      exact sub_left_inj.mp (mul_left_cancel₀ ha.ne' eq)
    have card : s.card ≤ (Icc (0:ℤ) (code v)).card :=
      card_le_card_of_injOn code (fun i hi => mem_Icc.mpr (mono i hi)) hinj
    have hpos := (mono v hv).1
    rw [Int.card_Icc] at card
    have cb : (s.card:ℤ) ≤ code v+1 := by omega
    have cr : (s.card:ℝ) ≤ (code v:ℝ)+1 := by exact_mod_cast cb
    apply cr.trans
    refine add_le_add ?_ le_rfl
    rw [le_div_iff₀ hm']
    have ee : (code v:ℝ)*m = a*((v:ℝ)-u) := by exact_mod_cast e v hv
    rw [ee,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hr u hu)).1, (abs_le.mp (hr v hv)).2]) ha'.le
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]; positivity

theorem box {s : Finset ℤ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i ∈ s, |(i:ℝ)| ≤ B) : (s.card:ℝ) ≤ 2*B+1 := by
  simpa using ap (m:=1) (a:=1) (by decide) (by decide) hb h (fun _ _ _ _ => one_dvd _)

theorem positive_box {s : Finset ℤ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i ∈ s, 1 ≤ i ∧ (i:ℝ) ≤ B) : (s.card:ℝ) ≤ B := by
  by_cases he : s.Nonempty
  · have hv := h _ (max'_mem s he)
    have hc := card_le_card (t:=Icc (1:ℤ) (s.max' he))
      (show s ⊆ _ from fun i hi => mem_Icc.mpr ⟨(h i hi).1,le_max' s i hi⟩)
    rw [Int.card_Icc] at hc
    have hi : (s.card:ℤ) ≤ s.max' he := by omega
    exact le_trans (by exact_mod_cast hi) hv.2
  · simpa [not_nonempty_iff_eq_empty.mp he]

theorem signed_divisors {s : Finset ℤ} {m : ℤ} (hm : m ≠ 0) (h : ∀ a ∈ s, a ∣ m) :
    (s.card:ℝ) ≤ 2*(m.natAbs.divisors.card:ℝ) := by
  let F := m.natAbs.divisors
  have hs : s ⊆ (F.image (fun x : ℕ => (x:ℤ))) ∪ (F.image (fun x : ℕ => -(x:ℤ))) := by
    intro a ha
    have hd : a.natAbs ∈ F := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (h a ha),
      Int.natAbs_ne_zero.mpr hm⟩
    rcases le_or_gt 0 a with he|he
    · exact mem_union_left _ (mem_image.mpr ⟨_,hd,by rw [Int.natCast_natAbs,abs_of_nonneg he]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,hd,by rw [Int.natCast_natAbs,abs_of_neg he,neg_neg]⟩)
  have hh := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [two_mul]; exact_mod_cast hh
end Cusp510833

namespace Cusp510833
open Finset

theorem coprime_shift {m x y : ℤ} (h : IsCoprime m x) (hd : m ∣ y-x) :
    IsCoprime m y := by
  obtain ⟨a,b,he⟩ := h
  obtain ⟨c,hc⟩ := hd
  refine ⟨a-b*c,b,?_⟩
  rw [show y = m*c+x by linarith]; ring_nf at *; linarith

theorem split_factor {x y m : ℤ} (h : m ∣ x^2-y^2) :
    ∃ d : ℤ, d ∣ m ∧ d ∣ x-y ∧ m ∣ d*(x+y) := by
  rw [sq_sub_sq, mul_comm] at h
  obtain ⟨d,e,h1,h2,h3⟩ := dvd_mul.mp h
  exact ⟨d,⟨e,h3⟩,h1,h3.symm ▸ mul_dvd_mul_left d h2⟩

theorem root2 {s : Finset ℤ} {m : ℤ} (hm : 0 < m)
    (hb : ∀ i ∈ s, 0 ≤ i ∧ i < m ∧ IsCoprime m i)
    (he : ∀ i ∈ s, ∀ j ∈ s, m ∣ i^2-j^2) :
    (s.card:ℝ) ≤ 10*(m.natAbs.divisors.card:ℝ) := by
  by_cases hs : s.Nonempty
  · obtain ⟨z,hz⟩ := hs
    have splitall : ∀ i : ℤ, ∃ d : ℤ, i ∈ s → d ∣ m ∧ d ∣ i-z ∧ m ∣ d*(i+z) := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨d,hd⟩ := split_factor (he i hi z hz)
        exact ⟨d,fun _ => hd⟩
      exact ⟨0,fun h => (hi h).elim⟩
    choose f hf using splitall
    have hF := signed_divisors (s:=s.image f) hm.ne' (by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact (hf a ha).1)
    rw [show 10*(m.natAbs.divisors.card:ℝ) = 2*(m.natAbs.divisors.card:ℝ)*5 by ring]
    apply by_key f (by norm_num) hF
    intro d t hts htd
    have hmid (i : ℤ) (hi : i ∈ t) : d ∣ i-z ∧ m ∣ d*(i+z) := by
      rw [← htd i hi]; exact (hf i (hts hi)).2
    have pair (i : ℤ) (hi : i ∈ t) (j : ℤ) (hj : j ∈ t) : m ∣ 2*(i-j) := by
      obtain ⟨hi',hi''⟩ := hmid i hi
      obtain ⟨hj',hj''⟩ := hmid j hj
      have h1 : d ∣ i-j := by simpa using dvd_sub hi' hj'
      have h2 : m ∣ d*(i-j) := by simpa [← mul_sub] using dvd_sub hi'' hj''
      have h3 := hi''.trans (mul_dvd_mul h1 (dvd_refl (i+z)))
      have h4 : m ∣ (i-j)*(i-z) := by
        rw [mul_comm]; exact h2.trans (mul_dvd_mul hi' (dvd_refl (i-j)))
      apply (hb z hz).2.2.dvd_of_dvd_mul_left
      rw [show z*(2*(i-j))=(i-j)*(i+z)-(i-j)*(i-z) by ring]
      exact dvd_sub h3 h4
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hc := ap hm (by decide : (0:ℤ)<2) hm'.le (s:=t) (by
      intro i hi
      obtain ⟨hp,hl,_⟩ := hb i (hts hi)
      rw [abs_of_nonneg (by exact_mod_cast hp : (0:ℝ) ≤ i)]
      exact_mod_cast hl.le) pair
    apply hc.trans
    push_cast
    field_simp
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]; positivity

theorem rem_facts {m i : ℤ} (hm : 0 < m) (h : IsCoprime m i) :
    0 ≤ i%m ∧ i%m < m ∧ IsCoprime m (i%m) :=
  ⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm,
    coprime_shift h (Int.modEq_iff_dvd.mp (Int.mod_modEq i m).symm)⟩

theorem root4 {s : Finset ℤ} {m : ℤ} (hm : 0 < m)
    (hb : ∀ i ∈ s, 0 ≤ i ∧ i < m ∧ IsCoprime m i)
    (he : ∀ i ∈ s, ∀ j ∈ s, m ∣ i^4-j^4) :
    (s.card:ℝ) ≤ (10*(m.natAbs.divisors.card:ℝ))^2 := by
  let f := fun i : ℤ => i^2%m
  rw [pow_two]
  apply by_key f (by positivity)
  · apply root2 hm
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact rem_facts hm (hb a ha).2.2.pow_right
    · intro i hi j hj
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      obtain ⟨b,hb',rfl⟩ := mem_image.mp hj
      have h : (b^2)^2 ≡ (a^2)^2 [ZMOD m] := by
        rw [← pow_mul,← pow_mul]; exact Int.modEq_iff_dvd.mpr (he a ha b hb')
      exact Int.modEq_iff_dvd.mp (((Int.mod_modEq _ _).pow 2).trans (h.trans ((Int.mod_modEq _ _).pow 2).symm))
  · intro z t ht h
    exact root2 hm (fun i hi => hb i (ht hi)) (fun i hi j hj =>
      Int.modEq_iff_dvd.mp (show j^2 ≡ i^2 [ZMOD m] from (h j hj).trans (h i hi).symm))
end Cusp510833

namespace Cusp510833
open Finset

def U (c : Word) := c.1
def V (c : Word) := c.2.1
def R (c : Word) := c.2.2.1
def W (c : Word) := c.2.2.2
def L (c : Word) := 4*U c*W c-3*R c^2
def X (c : Word) := U c % V c^2

theorem four_dvd {u v r w z : ℤ}
    (h1 : v^2 ∣ u^2-r) (h2 : v^3 ∣ w+2*u^3-3*u*r) (hz : v^2 ∣ z-u) :
    v^2 ∣ r-z^2 ∧ v^2 ∣ w-z^3 ∧ v^2 ∣ 4*u*w-3*r^2-z^4 ∧
    v^3 ∣ z^4+8*w*z-3*(4*u*w-3*r^2)-6*r*z^2 := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  obtain ⟨t,ht⟩ := hz
  rw [show z=u+v^2*t by linarith,
      show w= v^3*b-2*u^3+3*u*r by linarith,show r=u^2-v^2*a by linarith]
  refine ⟨⟨-a-2*u*t-v^2*t^2,?_⟩,
    ⟨v*b-3*u*a-3*u^2*t-3*u*v^2*t^2-v^4*t^3,?_⟩,
    ⟨4*u*v*b-6*u^2*a-3*v^2*a^2-4*u^3*t-6*u^2*v^2*t^2-4*u*v^4*t^3-v^6*t^4,?_⟩,
    ⟨9*v*a^2-4*u*b+(8*v^2*b-12*u*v*a)*t+6*v^3*a*t^2+4*u*v^3*t^3+v^5*t^4,?_⟩⟩ <;> ring

theorem rel {n d : ℕ} {c : Word} (h : admissible n d c) :
    V c ^ 2 ∣ R c-X c^2 ∧ V c ^ 2 ∣ W c-X c^3 ∧ V c ^ 2 ∣ L c-X c^4 ∧
    V c ^ 3 ∣ X c^4+8*W c*X c-3*L c-6*R c*X c^2 :=
  four_dvd h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
    (Int.modEq_iff_dvd.mp (Int.mod_modEq (U c) (V c^2)).symm)

theorem unit_x {n d : ℕ} {c : Word} (h : admissible n d c) :
    0 ≤ X c ∧ X c < V c^2 ∧ IsCoprime (V c^2) (X c) := by
  have hv : 0 < V c := lt_of_lt_of_le (by decide : (0:ℤ) < 1) h.1
  exact rem_facts (by positivity) (Int.isCoprime_iff_nat_coprime.mpr h.2.2.1).symm.pow_left

theorem v_one {v x : ℤ} (hv : 1 ≤ v) (hc : IsCoprime v x) (h : v ∣ x) : v=1 := by
  obtain ⟨a,b,he⟩ := hc
  have h1 : v ∣ 1 := he ▸ dvd_add (dvd_mul_left v a) (dvd_mul_of_dvd_right h _)
  exact le_antisymm (Int.le_of_dvd (by decide) h1) hv

theorem zero_v {n d : ℕ} {c : Word} (h : admissible n d c)
    (h0 : U c=0 ∨ W c=0 ∨ L c=0) : V c=1 := by
  have cop : IsCoprime (V c) (U c) := (Int.isCoprime_iff_nat_coprime.mpr h.2.2.1).symm
  have cop' : IsCoprime (V c) (X c) := coprime_shift cop
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans
      (Int.modEq_iff_dvd.mp (Int.mod_modEq (U c) (V c^2)).symm))
  rcases h0 with ha | hb | hc
  · exact v_one h.1 cop (ha.symm ▸ dvd_zero _)
  · have e := (rel h).2.1
    rw [hb,zero_sub,dvd_neg] at e
    exact v_one h.1 cop'.pow_right ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans e)
  · have e := (rel h).2.2.1
    rw [hc,zero_sub,dvd_neg] at e
    exact v_one h.1 cop'.pow_right ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans e)

theorem r_linear {n d : ℕ} {c e : Word} (hc : admissible n d c) (he : admissible n d e)
    (hv : V c = V e) (hl : L c = L e) (hx : X c = X e) (hw : W c = W e) :
    V c^3 ∣ 6*(R c - R e) := by
  have h1 := (rel hc).2.2.2
  have h2 := (rel he).2.2.2
  rw [← hv,← hl,← hx,← hw] at h2
  have cp : IsCoprime (V c) (X c) := by
    exact coprime_shift ((Int.isCoprime_iff_nat_coprime.mpr hc.2.2.1).symm : IsCoprime (V c) (U c))
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans
        (Int.modEq_iff_dvd.mp (Int.mod_modEq (U c) (V c^2)).symm))
  apply (show IsCoprime (V c^3) (X c^2) from cp.pow_left.pow_right).dvd_of_dvd_mul_left
  convert dvd_sub h2 h1 using 1
  ring

theorem same_word {c e : Word} (hv : V c=V e) (hl : L c=L e)
    (hr : R c=R e) (hw : W c=W e) (h : W c ≠ 0) : c=e := by
  unfold L at hl
  rw [← hr,← hw] at hl
  have hu : U c=U e := by
    apply mul_right_cancel₀ h
    linarith
  exact Prod.ext hu (Prod.ext hv (Prod.ext hr hw))
end Cusp510833

namespace Cusp510833
open Finset
structure Control (n d : ℕ) (K : ℝ) : Prop where
  hn : 1 ≤ (n:ℝ)
  hd : 1 ≤ (d:ℝ)
  hu : (d:ℝ) ≤ (n:ℝ)^15
  hk : 1 ≤ K
  tau : ∀ m : ℤ, |(m:ℝ)| ≤ 600*(n:ℝ)^80 → (m.natAbs.divisors.card:ℝ) ≤ K*n

variable {n d : ℕ} {K : ℝ} {s : Finset Word} {v : ℤ}

theorem nonzero_box {t : Finset ℤ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i ∈ t, i ≠ 0 ∧ |(i:ℝ)| ≤ B) : (t.card:ℝ) ≤ 3*B := by
  by_cases hne : t.Nonempty
  · obtain ⟨i,hi⟩ := hne
    have e : (1:ℤ) ≤ |i| := by
      have := (h i hi).1
      rw [le_abs]; omega
    have : (1:ℝ) ≤ |(i:ℝ)| := by exact_mod_cast e
    exact (box hb (s:=t) (fun j hj => (h j hj).2)).trans (by linarith [(h i hi).2])
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]; positivity

theorem coords {c : Word} (h : admissible n d c) :
    1 ≤ (V c:ℝ) ∧ (V c:ℝ) ≤ d ∧ |(R c:ℝ)| ≤ 13*(n:ℝ)^10*d*V c ∧
      |(W c:ℝ)| ≤ 21*(n:ℝ)^10*V c ∧ (d:ℝ)*|(L c:ℝ)| ≤ 81*(n:ℝ)^10*V c := by
  rcases c with ⟨u,v,r,w⟩
  dsimp [U,V,R,W,L]
  obtain ⟨h1,h2,_,h3,h4,h5,_⟩ := h
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h3,
    by exact_mod_cast h4,by exact_mod_cast h5⟩

def regular (n d : ℕ) (c : Word) := admissible n d c ∧ U c ≠ 0 ∧ W c ≠ 0

theorem product_fiber (C : Control n d K) (hs : ∀ c ∈ s, regular n d c)
    (hv : ∀ c ∈ s, V c=v) {l r : ℤ}
    (hl : ∀ c ∈ s, L c=l) (hr : ∀ c ∈ s, R c=r) :
    (s.card:ℝ) ≤ 2*(K*n) := by
  by_cases he : s.Nonempty
  · obtain ⟨a,ha⟩ := he
    have prod (c : Word) (hc : c ∈ s) : l+3*r^2 = 4*U c*W c := by
      rw [← hl c hc,← hr c hc]; unfold L; ring
    have ne : l+3*r^2 ≠ 0 := by
      rw [prod a ha]
      exact mul_ne_zero (mul_ne_zero (by decide) (hs a ha).2.1) (hs a ha).2.2
    have hn := C.hn
    have hd := C.hd
    have hu := C.hu
    have hn0 : (0:ℝ) < n := by linarith
    obtain ⟨v1,v2,rb,_,lb⟩ := coords (hs a ha).1
    rw [hl a ha] at lb
    rw [hr a ha] at rb
    have H : |(r:ℝ)| ≤ 13*(n:ℝ)^40 := calc
      _ ≤ _ := rb
      _ ≤ 13*(n:ℝ)^10 * (n:ℝ)^15 * (n:ℝ)^15 := by gcongr;exact v2.trans hu
      _ = _ := by ring
    have G : |(l:ℝ)| ≤ 81*(n:ℝ)^10 := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ)<d by linarith)
      rw [mul_comm (d:ℝ) (81*(n:ℝ)^10)]; exact lb.trans (by gcongr)
    have m := C.tau (l+3*r^2) (by
      push_cast
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)]
      calc
        _ ≤ 81*(n:ℝ)^10 + 3*(13*(n:ℝ)^40)^2 := by gcongr
        _ ≤ 600*(n:ℝ)^80 := by linarith [pow_le_pow_right₀ hn (show 10 ≤ 80 by decide),
          show (0:ℝ) ≤ (n:ℝ)^80 by positivity])
    refine img_le W ((signed_divisors ne ?_).trans (mul_le_mul_of_nonneg_left m (by norm_num))) ?_
    · intro w hw
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
      rw [prod c hc]; exact dvd_mul_left _ _
    · intro c hc b hb h
      exact same_word ((hv c hc).trans (hv b hb).symm) ((hl c hc).trans (hl b hb).symm)
        ((hr c hc).trans (hr b hb).symm) h (hs c hc).2.2
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    have := C.hk; positivity

theorem fourth_fiber (C : Control n d K) (hs : ∀ c ∈ s, admissible n d c)
    (hv : ∀ c ∈ s, V c=v) {l : ℤ} (hl : ∀ c ∈ s, L c=l)
    (v1 : 1 ≤ v) (v2 : (v:ℝ) ≤ d) :
    ((s.image X).card:ℝ) ≤ (10*(K*n))^2 := by
  have h0 : 0 < v := by omega
  have hn := C.hn
  have vm := C.tau (v^2) (by
    push_cast
    rw [abs_of_nonneg (sq_nonneg _)]
    have hv' := v2.trans C.hu
    calc
      _ ≤ ((n:ℝ)^15)^2 := by gcongr
      _ = (n:ℝ)^30 := by ring
      _ ≤ (n:ℝ)^80 := pow_le_pow_right₀ hn (by decide)
      _ ≤ _ := by linarith [show (0:ℝ) ≤ (n:ℝ)^80 by positivity])
  apply (root4 (m:=v^2) (by positivity) ?_ ?_).trans
  · gcongr
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    rw [← hv a ha]
    exact unit_x (hs a ha)
  · intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    have e := (rel (hs a ha)).2.2.1
    have f := (rel (hs b hb)).2.2.1
    rw [hv a ha,hl a ha] at e
    rw [hv b hb,hl b hb] at f
    simpa using dvd_sub f e

theorem L_fiber (C : Control n d K) (hs : ∀ c ∈ s, admissible n d c)
    (hv : ∀ c ∈ s, V c=v) (hl : ∀ c ∈ s, L c ≠ 0) (v1 : 1 ≤ v) :
    ((s.image L).card:ℝ) ≤ 243*(n:ℝ)^10*v/d := by
  have hd : (0:ℝ)<d := by linarith [C.hd]
  have v0 : 0 < v := by omega
  rw [show 243*(n:ℝ)^10*v/d = 3*(81*(n:ℝ)^10*v/d) by ring]
  apply nonzero_box (by positivity)
  intro i hi
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
  refine ⟨hl c hc,(le_div_iff₀ hd).mpr ?_⟩
  rw [mul_comm,← hv c hc]
  exact (coords (hs c hc)).2.2.2.2

end Cusp510833

namespace Cusp510833
open Finset
variable {n d : ℕ} {K : ℝ} {s : Finset Word} {v : ℤ}

theorem small_v (C : Control n d K) (hs : ∀ c ∈ s, regular n d c)
    (hv : ∀ c ∈ s, V c=v) (hl : ∀ c ∈ s, L c ≠ 0)
    (h1 : 1 ≤ v) (h2 : (v:ℝ) ≤ d) :
    (s.card:ℝ) ≤ 1312200*K^3*(n:ℝ)^23 := by
  have hn := C.hn
  have hk := C.hk
  have hd := C.hd
  have vp : 0 < v := by omega
  have v0 : (0:ℝ)<v := by exact_mod_cast vp
  have d0 : (0:ℝ)<d := by linarith
  let B := (n:ℝ)^10
  have b1 : 1 ≤ B := one_le_pow₀ hn
  have bp : 0 < B := by linarith
  have e : 1312200*K^3*(n:ℝ)^23 =
      (243*B*v/d)*((10*(K*n))^2*((27*B*d/v)*(2*(K*n)))) := by
    dsimp [B]; field_simp; ring
  rw [e]
  apply by_key L (by positivity) (L_fiber C (fun c hc => (hs c hc).1) hv hl h1)
  intro l t ht htl
  apply by_key X (by positivity) (fourth_fiber C (fun c hc => (hs c (ht hc)).1)
    (fun c hc => hv c (ht hc)) htl h1 h2)
  intro z p hp hpz
  have per (c : Word) (hc : c ∈ p) : v^2 ∣ R c-z^2 := by
    have h := (rel (hs c (ht (hp hc))).1).1
    rw [hv c (ht (hp hc)),hpz c hc] at h
    exact h
  have key : ((p.image R).card:ℝ) ≤ 27*B*d/v := by
    have m := ap (s:=p.image R) (by positivity : 0 < v^2) (by decide : (0:ℤ)<1)
      (show 0 ≤ 13*B*d*v by positivity) (by
        intro i hi
        obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
        rw [← hv c (ht (hp hc))]
        exact (coords (hs c (ht (hp hc))).1).2.2.1) (by
        intro i hi j hj
        obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
        simpa using dvd_sub (per c hc) (per b hb))
    apply m.trans
    push_cast
    have vv : (v:ℝ) ≤ B*d := h2.trans (le_mul_of_one_le_left (by positivity) b1)
    field_simp
    linarith
  apply by_key R (by positivity) key
  intro r q hq hqr
  exact product_fiber C (fun c hc => hs c (ht (hp (hq hc))))
    (fun c hc => hv c (ht (hp (hq hc)))) (fun c hc => htl c (hp (hq hc))) hqr

theorem arithmetic_large {B D v N : ℝ} (hb : 0 < B) (hd : 0 < D) (hv : 0 < v)
    (h : v ≤ D) (h1 : B^3 ≤ N*v) (h2 : B^2 ≤ N) (h3 : B*v ≤ N) :
    v * (B*v/D) * (42*B/v+1) * (156*B*D/v^2+1) ≤ 6751*N := by
  have h4 : B^2*v ≤ N*D := (mul_le_mul_of_nonneg_right h2 hv.le).trans
    (mul_le_mul_of_nonneg_left h (le_trans (sq_nonneg _) h2))
  have h5 : B*v^2 ≤ N*D := by
    rw [pow_two, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h3 hv.le).trans
      (mul_le_mul_of_nonneg_left h ((by positivity : 0 ≤ B*v).trans h3))
  calc
    _ = 6552*(B^3/v)+42*(B^2*v/D)+156*B^2+B*v^2/D := by field_simp; ring
    _ ≤ _ := by linarith [(div_le_iff₀ hv).mpr h1, (div_le_iff₀ hd).mpr h4, (div_le_iff₀ hd).mpr h5]

theorem large_v (C : Control n d K) (hs : ∀ c ∈ s, regular n d c)
    (hv : ∀ c ∈ s, V c=v) (hl : ∀ c ∈ s, L c ≠ 0)
    (h1 : 1 ≤ v) (h2 : (v:ℝ) ≤ d) (hvbig : (n:ℝ)^5 ≤ v) :
    (s.card:ℝ) ≤ 164049300*K^2*(n:ℝ)^27/v := by
  have hn := C.hn
  have hk := C.hk
  have vp : 0 < v := by omega
  have v0 : (0:ℝ)<v := by exact_mod_cast vp
  have d0 : (0:ℝ)<d := by linarith [C.hd]
  let B := (n:ℝ)^10
  have b0 : 0 < B := by unfold B; positivity
  apply le_trans (b:=(243*B*v/d)*((10*(K*n))^2*((42*B/v+1)*(156*B*d/(v:ℝ)^2+1))))
  · apply by_key L (by positivity) (L_fiber C (fun c hc => (hs c hc).1) hv hl h1)
    intro l t ht htl
    apply by_key X (by positivity) (fourth_fiber C (fun c hc => (hs c (ht hc)).1)
      (fun c hc => hv c (ht hc)) htl h1 h2)
    intro z p hp hpz
    have per (c : Word) (hc : c ∈ p) : v^2 ∣ W c-z^3 := by
      have h := (rel (hs c (ht (hp hc))).1).2.1
      rw [hv c (ht (hp hc)),hpz c hc] at h
      exact h
    have key : ((p.image W).card:ℝ) ≤ 42*B/v+1 := by
      have m := ap (s:=p.image W) (by positivity : 0 < v^2) (by decide : (0:ℤ)<1)
        (show 0 ≤ 21*B*v by positivity) (by
          intro i hi
          obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
          rw [← hv c (ht (hp hc))]
          exact (coords (hs c (ht (hp hc))).1).2.2.2.1) (by
          intro i hi j hj
          obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
          obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
          simpa using dvd_sub (per c hc) (per b hb))
      apply m.trans_eq
      push_cast; field_simp; ring
    apply by_key W (by positivity) key
    intro w q hq hqw
    have mv (c : Word) (hc : c ∈ q) := hv c (ht (hp (hq hc)))
    have ml (c : Word) (hc : c ∈ q) := htl c (hp (hq hc))
    have mx (c : Word) (hc : c ∈ q) := hpz c (hq hc)
    have mr (c : Word) (hc : c ∈ q) := hs c (ht (hp (hq hc)))
    have m := ap (s:=q.image R) (by positivity : 0 < v^3) (by decide : (0:ℤ)<6)
      (show 0 ≤ 13*B*d*v by positivity) (by
        intro i hi
        obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
        rw [← mv c hc]
        exact (coords (mr c hc).1).2.2.1) (by
        intro i hi j hj
        obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
        rw [← mv c hc]
        exact r_linear (mr c hc).1 (mr b hb).1 ((mv c hc).trans (mv b hb).symm)
          ((ml c hc).trans (ml b hb).symm) ((mx c hc).trans (mx b hb).symm)
          ((hqw c hc).trans (hqw b hb).symm))
    apply img_le R
    · apply m.trans_eq; push_cast; field_simp; ring
    · intro c hc b hb h
      exact same_word ((mv c hc).trans (mv b hb).symm) ((ml c hc).trans (ml b hb).symm)
        h ((hqw c hc).trans (hqw b hb).symm) (mr c hc).2.2
  · have ineq := arithmetic_large (N:=(n:ℝ)^25) b0 d0 v0 h2 (by
      dsimp [B]
      calc
        _ = (n:ℝ)^25 * (n:ℝ)^5 := by ring
        _ ≤ _ := by gcongr) (by
      dsimp [B]; rw [← pow_mul]; exact pow_le_pow_right₀ hn (by decide)) (by
      calc
        _ ≤ B * (n:ℝ)^15 := by gcongr; exact h2.trans C.hu
        _ = _ := by unfold B; ring)
    rw [le_div_iff₀ v0]
    convert mul_le_mul_of_nonneg_left ineq (show 0 ≤ 24300*K^2*(n:ℝ)^2 by positivity) using 1 <;> ring
end Cusp510833

namespace Cusp510833
open Finset
variable {n d : ℕ} {K : ℝ} {s : Finset Word}

theorem zero_L (C : Control n d K) (hs : ∀ c ∈ s, regular n d c)
    (hl : ∀ c ∈ s, L c=0) :
    (s.card:ℝ) ≤ 54*K*(n:ℝ)^26 := by
  have hn := C.hn
  have hk := C.hk
  have hv (c : Word) (hc : c ∈ s) : V c = 1 := zero_v (hs c hc).1 (.inr (.inr (hl c hc)))
  have bound : ((s.image R).card:ℝ) ≤ 27*(n:ℝ)^25 := by
    have h0 := box (s:=s.image R) (show 0 ≤ 13*(n:ℝ)^25 by positivity) (by
      intro r hr
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
      have h := (coords (hs a ha).1).2.2.1
      rw [hv a ha,Int.cast_one,mul_one] at h
      exact h.trans (calc
        _ ≤ 13*(n:ℝ)^10*(n:ℝ)^15 := by gcongr; exact C.hu
        _ = _ := by ring))
    linarith [show (1:ℝ) ≤ (n:ℝ)^25 from one_le_pow₀ hn]
  rw [show 54*K*(n:ℝ)^26=(27*(n:ℝ)^25)*(2*(K*n)) by ring]
  apply by_key R (by positivity) bound
  intro r t ht hrt
  exact product_fiber C (fun a h => hs a (ht h)) (fun a h => hv a (ht h))
    (fun a h => hl a (ht h)) hrt

theorem r_when_zero (C : Control n d K) {c : Word} (h : admissible n d c)
    (hz : U c=0 ∨ W c=0) : |(R c:ℝ)| ≤ 27*(n:ℝ)^10 := by
  have hv := zero_v h (by tauto)
  have hh := (coords h).2.2.2.2
  rw [hv,Int.cast_one,mul_one] at hh
  have hl : L c = -3*R c^2 := by
    unfold L
    rcases hz with hu|hw
    · rw [hu]; ring
    · rw [hw]; ring
  have hr : |(R c:ℝ)| ≤ (R c:ℝ)^2 := by
    have hi : |R c| ≤ R c^2 := by
      rcases le_or_gt 0 (R c) with hp|hp
      · rw [abs_of_nonneg hp]
        nlinarith
      · rw [abs_of_neg hp]
        nlinarith [show R c ≤ -1 by omega]
    exact_mod_cast hi
  have g := (le_mul_of_one_le_left (abs_nonneg _) C.hd).trans hh
  rw [hl] at g
  push_cast at g
  rw [abs_mul,abs_of_neg (by norm_num : (-3:ℝ)<0),abs_of_nonneg (sq_nonneg _)] at g
  linarith

theorem u_when_zero (C : Control n d K) {c : Word} (h : admissible n d c)
    (hw : W c=0) : |(U c:ℝ)| ≤ 7*(n:ℝ)^15 := by
  have hn := C.hn
  have hv := zero_v h (.inr (.inl hw))
  have hr := r_when_zero C h (Or.inr hw)
  obtain ⟨hh,hm⟩ : R c ≠ 0 ∧ |R c^2*(3*U c^2-4*R c)| ≤ 4*(n:ℤ)^30*V c^6 :=
    h.2.2.2.2.2.2.2.2 hw
  rw [hv,one_pow,mul_one,abs_mul,abs_of_nonneg (sq_nonneg _)] at hm
  have hsq : 1 ≤ R c^2 := by
    rcases lt_or_gt_of_ne hh with h1|h1
    · nlinarith [show R c ≤ -1 by omega]
    · nlinarith [show 1 ≤ R c by omega]
  have h3 := (le_abs_self _).trans ((le_mul_of_one_le_left (abs_nonneg _) hsq).trans hm)
  have h4 : 3*(U c:ℝ)^2-4*R c ≤ 4*(n:ℝ)^30 := by exact_mod_cast h3
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith [(le_abs_self _).trans hr, pow_le_pow_right₀ hn (show 10 ≤ 30 by decide),
    show (0:ℝ) ≤ (n:ℝ)^30 by positivity]

theorem zero_prod (C : Control n d K) (hs : ∀ c ∈ s, admissible n d c)
    (h0 : ∀ c ∈ s, U c=0 ∨ W c=0) :
    (s.card:ℝ) ≤ 3190*(n:ℝ)^25 := by
  have hn := C.hn
  have hv (c : Word) (hc : c ∈ s) : V c=1 := zero_v (hs c hc) (by have := h0 c hc; tauto)
  have rb : ((s.image R).card:ℝ) ≤ 55*(n:ℝ)^10 := by
    have hr := box (s:=s.image R) (show 0 ≤ 27*(n:ℝ)^10 by positivity) (by
      intro r hr
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
      exact r_when_zero C (hs a ha) (h0 a ha))
    linarith [show (1:ℝ) ≤ (n:ℝ)^10 from one_le_pow₀ hn]
  rw [show 3190*(n:ℝ)^25=(55*(n:ℝ)^10)*(43*(n:ℝ)^15+15*(n:ℝ)^15) by ring]
  apply by_key R (by positivity) rb
  intro r t ht hrt
  apply by_cases_card (fun a => U a=0)
  · intro q hq hqu
    apply img_le W
    · have h := box (s:=q.image W) (show 0 ≤ 21*(n:ℝ)^10 by positivity) (by
        intro w hw
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
        have b := (coords (hs a (ht (hq ha)))).2.2.2.1
        rw [hv a (ht (hq ha)), Int.cast_one,mul_one] at b
        exact b)
      linarith [pow_le_pow_right₀ hn (show 10 ≤ 15 by decide),
        show (1:ℝ) ≤ (n:ℝ)^15 from one_le_pow₀ hn]
    · intro a ha b hb h
      exact Prod.ext ((hqu a ha).trans (hqu b hb).symm) (Prod.ext
        ((hv a (ht (hq ha))).trans (hv b (ht (hq hb))).symm)
        (Prod.ext ((hrt a (hq ha)).trans (hrt b (hq hb)).symm) h))
  · intro q hq hqu
    have hw (a : Word) (ha : a ∈ q) : W a=0 := (h0 a (ht (hq ha))).resolve_left (hqu a ha)
    apply img_le U
    · have h := box (s:=q.image U) (show 0 ≤ 7*(n:ℝ)^15 by positivity) (by
        intro u hu
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
        exact u_when_zero C (hs a (ht (hq ha))) (hw a ha))
      linarith [show (1:ℝ) ≤ (n:ℝ)^15 from one_le_pow₀ hn]
    · intro a ha b hb h
      exact Prod.ext h (Prod.ext ((hv a (ht (hq ha))).trans (hv b (ht (hq hb))).symm)
        (Prod.ext ((hrt a (hq ha)).trans (hrt b (hq hb)).symm) ((hw a ha).trans (hw b hb).symm)))
end Cusp510833

namespace Cusp510833
open Finset
variable {n d : ℕ} {K : ℝ} {s : Finset Word}

theorem sum_blocks {s : Finset Word} {A T : ℝ} (i : ℕ) (ha : 0 ≤ A) (ht : 1 ≤ T)
    (h : ∀ c ∈ s, 1 ≤ V c ∧ (V c:ℝ) ≤ T^i)
    (hfix : ∀ v : ℤ, 1 ≤ v → ∀ q : Finset Word, q ⊆ s →
      (∀ c ∈ q, V c=v) → (q.card:ℝ) ≤ A/v) :
    (s.card:ℝ) ≤ (i+1:ℝ)*A*T := by
  have hp : 0 < T := by linarith
  have block (j : ℕ) (t : Finset Word) (sub : t ⊆ s)
      (lo : ∀ c ∈ t, T^j ≤ (V c:ℝ)) (hi : ∀ c ∈ t, (V c:ℝ) ≤ T^(j+1)) :
      (t.card:ℝ) ≤ A*T := by
    rw [show A*T=T^(j+1)*(A/T^j) by rw [pow_succ]; field_simp]
    apply by_key V (by positivity)
    · apply positive_box (by positivity)
      intro v hv
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
      exact ⟨(h c (sub hc)).1,hi c hc⟩
    · intro v q hq hv
      by_cases he : q.Nonempty
      · obtain ⟨c,hc⟩ := he
        have h1 := (h c (sub (hq hc))).1
        have h2 := lo c (hq hc)
        rw [hv c hc] at h1 h2
        exact (hfix v h1 q (hq.trans sub) hv).trans (by gcongr)
      rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]; positivity
  induction i generalizing s with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul]
    exact block 0 s (by exact Subset.rfl) (fun c hc => by simpa using (show (1:ℝ) ≤ V c by exact_mod_cast (h c hc).1))
      (fun c hc => (h c hc).2.trans (pow_le_pow_right₀ ht (by decide)))
  | succ i ih =>
    rw [Nat.cast_succ, show ((i:ℝ)+1+1)*A*T = ((i:ℝ)+1)*A*T + A*T by ring]
    apply by_cases_card (fun c => (V c:ℝ) ≤ T^i)
    · intro t sub pt
      apply ih
      · exact fun c hc => ⟨(h c (sub hc)).1,pt c hc⟩
      · exact fun v hv q hq => hfix v hv q (hq.trans sub)
      · exact fun j q hq => block j q (hq.trans sub)
    · exact fun t sub pt => block i t sub (fun c hc => le_of_not_ge (pt c hc))
        (fun c hc => (h c (sub hc)).2)

theorem sum_small (C : Control n d K) (hs : ∀ c ∈ s, regular n d c)
    (hl : ∀ c ∈ s, L c ≠ 0) (hv : ∀ c ∈ s, (V c:ℝ) ≤ (n:ℝ)^5) :
    (s.card:ℝ) ≤ 1312200*K^3*(n:ℝ)^28 := by
  have hk := C.hk
  rw [show 1312200*K^3*(n:ℝ)^28 = (n:ℝ)^5 * (1312200*K^3*(n:ℝ)^23) by ring]
  apply by_key V (by positivity)
  · apply positive_box (by positivity)
    intro v h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact ⟨(hs c hc).1.1,hv c hc⟩
  · intro v q sub he
    by_cases h : q.Nonempty
    · obtain ⟨a,ha⟩ := h
      have h1 : 1 ≤ V a := (hs a (sub ha)).1.1
      have h2 := (coords (hs a (sub ha)).1).2.1
      rw [he a ha] at h1 h2
      exact small_v C (fun c hc => hs c (sub hc)) he (fun c hc => hl c (sub hc)) h1 h2
    rw [not_nonempty_iff_eq_empty.mp h, card_empty,Nat.cast_zero]; positivity

theorem sum_large (C : Control n d K) (hs : ∀ c ∈ s, regular n d c)
    (hl : ∀ c ∈ s, L c ≠ 0) (hv : ∀ c ∈ s, (n:ℝ)^5 < V c) :
    (s.card:ℝ) ≤ 2624788800*K^2*(n:ℝ)^28 := by
  have hn := C.hn
  rw [show 2624788800*K^2*(n:ℝ)^28 = ((↑(15:ℕ):ℝ)+1)*(164049300*K^2*(n:ℝ)^27)*n by ring]
  apply sum_blocks 15 (by positivity) hn
  · exact fun c hc => ⟨(hs c hc).1.1, (coords (hs c hc).1).2.1.trans C.hu⟩
  · intro v h1 q sub he
    by_cases h : q.Nonempty
    · obtain ⟨a,ha⟩ := h
      have h2 := (coords (hs a (sub ha)).1).2.1
      have h3 := (hv a (sub ha)).le
      rw [he a ha] at h2 h3
      exact large_v C (fun c hc => hs c (sub hc)) he (fun c hc => hl c (sub hc)) h1 h2 h3
    have : 0 < v := by omega
    rw [not_nonempty_iff_eq_empty.mp h, card_empty,Nat.cast_zero]; positivity

theorem packed (C : Control n d K) (h : ∀ c ∈ s, admissible n d c) :
    (s.card:ℝ) ≤ (3190+54*K+1312200*K^3+2624788800*K^2)*(n:ℝ)^28 := by
  have hk := C.hk
  have hn := C.hn
  rw [show (3190+54*K+1312200*K^3+2624788800*K^2)*(n:ℝ)^28 =
    3190*(n:ℝ)^28+(54*K*(n:ℝ)^28+(1312200*K^3*(n:ℝ)^28+2624788800*K^2*(n:ℝ)^28)) by ring]
  apply by_cases_card (fun c => U c=0 ∨ W c=0)
  · exact fun t sub ht => (zero_prod C (fun c hc => h c (sub hc)) ht).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by decide)) (by norm_num))
  intro t sub ht
  have hr (c : Word) (hc : c ∈ t) : regular n d c := ⟨h c (sub hc),not_or.mp (ht c hc)⟩
  apply by_cases_card (fun c => L c=0)
  · exact fun q hq hl => (zero_L C (fun c hc => hr c (hq hc)) hl).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by decide)) (by positivity))
  intro q hq hl
  apply by_cases_card (fun c => (V c:ℝ) ≤ (n:ℝ)^5)
  · exact fun p hp => sum_small C (fun c hc => hr c (hq (hp hc))) (fun c hc => hl c (hp hc))
  · exact fun p hp hh => sum_large C (fun c hc => hr c (hq (hp hc))) (fun c hc => hl c (hp hc))
      (fun c hc => lt_of_not_ge (hh c hc))

theorem packing_exists : ∃ A : ℕ, Packing A := by
  classical
  obtain ⟨K,hk,tau⟩ := divisor_uniform 80 600 (by decide)
  let A := 3190+54*K+1312200*K^3+2624788800*K^2
  refine ⟨A,?_⟩
  intro n d hn hd hu
  have C : Control n d K := by
    refine ⟨by exact_mod_cast hn,by exact_mod_cast hd,by exact_mod_cast hu,by exact_mod_cast hk,?_⟩
    intro m hm
    have b : (m.natAbs:ℝ) ≤ 600*(n:ℝ)^80 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs,Int.cast_abs]
      exact hm
    exact_mod_cast tau n m.natAbs hn (by exact_mod_cast b)
  have bound (s : Finset Word) (hs : ∀ c ∈ s, admissible n d c) : s.card ≤ A*n^28 := by
    unfold A
    exact_mod_cast packed C hs
  let T : Set Word := {c | admissible n d c}
  have finite : T.Finite := by
    by_contra hinf
    obtain ⟨f,hf,he⟩ := Set.Infinite.exists_subset_card_eq (show T.Infinite from hinf) (A*n^28+1)
    have b := bound f (fun _ h => hf h)
    omega
  have eq (c : Word) : c ∈ finite.toFinset ↔ admissible n d c := finite.mem_toFinset
  exact ⟨finite.toFinset,bound _ (fun c => (eq c).mp),fun c => (eq c).mpr⟩

end Cusp510833
-- Height.lean
/- Integer height arguments for MO510833. The coprime abc inequality
   below is a hypothesis, specialized at exponent 30/29. -/
namespace MO510833

def radN (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

def ABC29 (K : ℕ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    (a+b)^29 ≤ K * radN (a*b*(a+b))^30

theorem radN_le {a b : ℕ} (hb : 0 < b) (hs : a.primeFactors ⊆ b.primeFactors) :
    radN a ≤ b :=
  Nat.le_of_dvd hb ((Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hs).trans
    (Nat.prod_primeFactors_dvd b))

theorem radN_three {a b c x y p q : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) (hq : 0 < q)
    (had : a ∣ x^p) (hcd : c ∣ y^q) : radN (a*b*c) ≤ x*b*y := by
  apply radN_le (by positivity)
  have h1 := Nat.primeFactors_mono had (by positivity)
  have h2 := Nat.primeFactors_mono hcd (by positivity)
  rw [Nat.primeFactors_pow x hp.ne'] at h1
  rw [Nat.primeFactors_pow y hq.ne'] at h2
  rw [Nat.primeFactors_mul (by positivity) hc.ne', Nat.primeFactors_mul ha.ne' hb.ne',
    Nat.primeFactors_mul (by positivity) hy.ne', Nat.primeFactors_mul hx.ne' hb.ne']
  exact Finset.union_subset_union (Finset.union_subset_union h1 (by exact Finset.Subset.refl _)) h2

theorem height_primitive {K x y p q k : ℕ} (abc : ABC29 K)
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (he : x^p + k = y^q) : (y^q)^29 ≤ K * (x*k*y)^30 := by
  let g := Nat.gcd (x^p) k
  let a := x^p/g
  let b := k/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left k (by positivity)
  have hd : g ∣ x^p := Nat.gcd_dvd_left _ _
  have hd' : g ∣ k := Nat.gcd_dvd_right _ _
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd (by positivity) hd) hg
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hk hd') hg
  have hga : g * a = x^p := Nat.mul_div_cancel' hd
  have hgb : g * b = k := Nat.mul_div_cancel' hd'
  have hgc : g * (a+b) = y^q := by rw [mul_add, hga, hgb, he]
  have hr := radN_three ha hb (show 0 < a+b by omega) hx hy hp hq
    (show a ∣ x^p from ⟨g, by rw [mul_comm, hga]⟩)
    (show a+b ∣ y^q from ⟨g, by rw [mul_comm, hgc]⟩)
  have h := abc a b ha hb (Nat.coprime_div_gcd_div_gcd hg)
  calc
    _ = g^29 * (a+b)^29 := by rw [← hgc, mul_pow]
    _ ≤ g^30 * (K * (x*b*y)^30) := Nat.mul_le_mul
      (Nat.pow_le_pow_right hg (by decide)) (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)))
    _ = K * (x*(g*b)*y)^30 := by ring
    _ = _ := by rw [hgb]

def Near (N u v : ℕ) : Prop := u ≠ v ∧ u ≤ v + N ∧ v ≤ u + N

theorem Near.symm {N u v : ℕ} (h : Near N u v) : Near N v u :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

theorem height_general {K x y p q N : ℕ} (abc : ABC29 K)
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) (hq : 0 < q)
    (h : Near N (x^p) (y^q)) : (max (x^p) (y^q))^29 ≤ K * (x*N*y)^30 := by
  unfold Near at h
  rcases lt_or_gt_of_ne h.1 with hlt | hgt
  · rw [max_eq_right hlt.le]
    apply (height_primitive abc hx hy hp hq (show 0 < y^q-x^p by omega)
      (show x^p+(y^q-x^p)=y^q by omega)).trans
    exact Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) _)
  · rw [max_eq_left hgt.le, show x*N*y = y*N*x by ring]
    apply (height_primitive abc hy hx hq hp (show 0 < x^p-y^q by omega)
      (show y^q+(x^p-y^q)=x^p by omega)).trans
    exact Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) _)

theorem scale_product {n a b c : ℕ} (hn : 1 ≤ n) (h : a ≤ b) :
    n^a * c ≤ n^b * c :=
  Nat.mul_le_mul_right c (Nat.pow_le_pow_right hn h)

theorem height_cube {K s t n : ℕ} (abc : ABC29 K)
    (hn : 1 ≤ n) (hK : K ≤ n) (hs : 0 < s) (ht : 0 < t)
    (h : Near (n^30) (s^3) (t^2)) : s ≤ n^80 := by
  let H := max (s^3) (t^2)
  have hH : 0 < H := lt_of_lt_of_le (by positivity) (le_max_left (s^3) (t^2))
  have h1 : s^3 ≤ H := le_max_left _ _
  have h2 : t^2 ≤ H := le_max_right _ _
  have h3 : H^4 * H^25 ≤ (n^80)^12 * H^25 := calc
    _ = H^29 := by ring
    _ ≤ K * (s*n^30*t)^30 := height_general abc hs ht (by decide) (by decide) h
    _ = K * (n^900 * ((s^3)^10 * (t^2)^15)) := by ring
    _ ≤ n * (n^900 * (H^10 * H^15)) := by gcongr
    _ = n^901 * H^25 := by ring
    _ ≤ n^960 * H^25 := scale_product (n:=n) (a:=901) (b:=960) hn (by decide)
    _ = _ := by ring
  apply (Nat.pow_le_pow_iff_left (by decide : 12 ≠ 0)).mp
  rw [show s^12=(s^3)^4 by ring]
  exact (Nat.pow_le_pow_left h1 _).trans (Nat.le_of_mul_le_mul_right h3 (by positivity))
end MO510833
-- Fibers.lean
namespace MO510833
abbrev PP := ℕ × ℕ

def sorted (x y : ℕ) : PP := (max x y,min x y)

theorem sorted_comm (x y : ℕ) : sorted x y = sorted y x := by
  simp [sorted, max_comm, min_comm]

def Cover (m : ℕ) (P : PP → Prop) : Prop :=
  ∃ F : Finset PP, F.card ≤ m ∧ ∀ z, P z → z ∈ F

theorem Cover.weaken {m n : ℕ} {P Q : PP → Prop} (h : Cover m P) (hm : m ≤ n)
    (hp : ∀ z, Q z → P z) : Cover n Q := by
  obtain ⟨F, hc, hF⟩ := h
  exact ⟨F,hc.trans hm,fun z hz => hF z (hp z hz)⟩

theorem Cover.either {m n : ℕ} {P Q : PP → Prop} (h : Cover m P) (k : Cover n Q) :
    Cover (m+n) (fun z => P z ∨ Q z) := by
  obtain ⟨F,hc,hF⟩ := h
  obtain ⟨G,hd,hG⟩ := k
  refine ⟨F ∪ G,(Finset.card_union_le _ _).trans (Nat.add_le_add hc hd),?_⟩
  exact fun z hz => Finset.mem_union.mpr (Or.imp (hF z) (hG z) hz)

theorem cover_index (m n : ℕ) (P : ℕ → PP → Prop) (h : ∀ i, Cover n (P i)) :
    Cover ((m+1)*n) (fun z => ∃ i ≤ m, P i z) := by
  classical
  unfold Cover at h
  choose F hc hf using h
  refine ⟨(Finset.range (m+1)).biUnion F, ?_, ?_⟩
  · apply Finset.card_biUnion_le.trans
    exact (Finset.sum_le_sum (fun i _ => hc i)).trans (by simp)
  · rintro z ⟨i, hi, hzi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), hf i z hzi⟩

theorem cover_fiber {P : ℕ → Prop} {w : ℕ} (f : ℕ → PP)
    (h : ∀ a b, P a → P b → a ≤ b → b - a ≤ w) :
    Cover (w+1) (fun z => ∃ y, P y ∧ z = f y) := by
  classical
  by_cases he : ∃ y, P y
  · let a := Nat.find he
    refine ⟨(Finset.range (w+1)).image (fun i => f (a+i)),
      (Finset.card_image_le).trans (by simp), ?_⟩
    rintro z ⟨y,hy,rfl⟩
    have ha : a ≤ y := Nat.find_min' he hy
    have hw := h a y (Nat.find_spec he) hy ha
    exact Finset.mem_image.mpr ⟨y-a,Finset.mem_range.mpr (by omega), by rw [Nat.add_sub_of_le ha]⟩
  · refine ⟨∅,by simp,?_⟩
    rintro z ⟨y,hy,_⟩
    exact (he ⟨y,hy⟩).elim

theorem fiber_gap {N u a b q : ℕ} (hq : 1 ≤ q)
    (ha : Near N u (a^q)) (hb : Near N u (b^q)) (hle : a ≤ b) :
    (b-a)*b^(q-1) ≤ 2*N := by
  have hl := ha.2.1
  have hu := hb.2.2
  have h1 : a^q + (b-a)*b^(q-1) ≤ b^q := calc
    a^q + (b-a)*b^(q-1) = a*a^(q-1)+(b-a)*b^(q-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hq]
    _ ≤ a*b^(q-1)+(b-a)*b^(q-1) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)) _
    _ = b^q := by rw [← add_mul, Nat.add_sub_of_le hle, ← pow_succ', Nat.sub_add_cancel hq]
  omega

theorem fiber_close {n u a b q : ℕ} (hq : 2 ≤ q)
    (ha : Near (n^30) u (a^q)) (hb : Near (n^30) u (b^q)) (hle : a ≤ b) :
    b-a ≤ 2*n^15 := by
  by_cases h0 : b = 0
  · omega
  have h1 : b-a ≤ b^(q-1) := (Nat.sub_le b a).trans
    (le_self_pow₀ (by omega : 1 ≤ b) (by omega))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = (b-a)*(b-a) := by rw [pow_two]
    _ ≤ (b-a)*b^(q-1) := Nat.mul_le_mul_left _ h1
    _ ≤ 2*n^30 := fiber_gap (by omega) ha hb hle
    _ ≤ 4*n^30 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem fiber_mid {n u a b : ℕ} (hn : 1 ≤ n)
    (ha : Near (n^30) u (a^2)) (hb : Near (n^30) u (b^2)) (hle : a ≤ b)
    (hv : n^42 ≤ b^2) : b-a ≤ 2*n^9 := by
  have h1 : n^21 ≤ b := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul]
    exact hv
  have h2 : (b-a)*b ≤ 2*n^30 := by simpa using fiber_gap (by decide) ha hb hle
  apply Nat.le_of_mul_le_mul_right (c:=n^21) _ (by positivity)
  calc
    _ ≤ (b-a)*b := Nat.mul_le_mul_left _ h1
    _ ≤ 2*n^30 := h2
    _ = _ := by ring

end MO510833
namespace MO510833
def Mixed (n : ℕ) (z : PP) : Prop :=
  ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ Near (n^30) (s^3) (t^2) ∧ z=sorted (s^3) (t^2)

def MixedNear (n : ℕ) (z : PP) : Prop :=
  ∃ s ≤ n^20, ∃ t, Near (n^30) (s^3) (t^2) ∧ z=sorted (s^3) (t^2)

theorem mixed_near_cover {n : ℕ} (hn : 1 ≤ n) : Cover (15*n^29) (MixedNear n) := by
  have h1 := cover_index (2*n^14) (2*n^15+1)
    (fun s z => ∃ t, Near (n^30) (s^3) (t^2) ∧ z=sorted (s^3) (t^2)) (fun s =>
      cover_fiber (P:=fun t => Near (n^30) (s^3) (t^2)) (fun t => sorted (s^3) (t^2))
        (fun a b ha hb hab => fiber_close (by decide) ha hb hab))
  have h2 := cover_index (n^20) (2*n^9+1)
    (fun s z => ∃ t, (Near (n^30) (s^3) (t^2) ∧ n^42 ≤ t^2) ∧ z=sorted (s^3) (t^2))
    (fun s => cover_fiber (P:=fun t => Near (n^30) (s^3) (t^2) ∧ n^42 ≤ t^2)
      (fun t => sorted (s^3) (t^2))
      (fun a b ha hb hab => fiber_mid hn ha.1 hb.1 hab hb.2))
  apply (h1.either h2).weaken
  · have ha : 2*n^14+1 ≤ 3*n^14 := by have := Nat.pow_pos hn (n:=14); omega
    have hb : 2*n^15+1 ≤ 3*n^15 := by have := Nat.pow_pos hn (n:=15); omega
    have hc : n^20+1 ≤ 2*n^20 := by have := Nat.pow_pos hn (n:=20); omega
    have hd : 2*n^9+1 ≤ 3*n^9 := by have := Nat.pow_pos hn (n:=9); omega
    exact (Nat.add_le_add (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hc hd)).trans (by ring_nf;omega)
  rintro z ⟨s,hs,t,h,rfl⟩
  by_cases hsmall : s ≤ 2*n^14
  · exact Or.inl ⟨s,hsmall,t,h,rfl⟩
  · have hl : 8*n^42 ≤ s^3 := by
      rw [show 8*n^42=(2*n^14)^3 by ring]
      exact Nat.pow_le_pow_left (by omega) 3
    have hu := h.2.1
    have := Nat.pow_le_pow_right hn (show 30 ≤ 42 by decide)
    exact Or.inr ⟨s,hs,t,⟨h,by omega⟩,rfl⟩

/-- Weakened shell target used by the elementary counting proof. -/
def ShellBound (D : ℕ) : Prop :=
  ∀ n Z : ℕ, 1 ≤ n → n^20 ≤ Z → Z ≤ n^80 →
    ∃ F : Finset (ℕ × ℕ), F.card ≤ D*n^28 ∧
      ∀ s t : ℕ, Z ≤ s → s < 2*Z → Near (n^30) (s^3) (t^2) → (s,t) ∈ F

def Shell (n i : ℕ) (z : PP) : Prop :=
  let Z := n^20 * 2^i
  Z ≤ n^80 ∧ ∃ s t : ℕ, Z ≤ s ∧ s < 2*Z ∧ Near (n^30) (s^3) (t^2) ∧ z=sorted (s^3) (t^2)

theorem shell_cover {D n : ℕ} (hc : ShellBound D) (hn : 1 ≤ n) (i : ℕ) :
    Cover (D*n^28) (Shell n i) := by
  let Z := n^20*2^i
  by_cases hle : Z ≤ n^80
  · have hlow : n^20 ≤ Z := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨F,hF,hm⟩ := hc n Z hn hlow hle
    refine ⟨F.image (fun w => sorted (w.1^3) (w.2^2)),Finset.card_image_le.trans hF,?_⟩
    rintro z ⟨_,s,t,hl,hu,h,rfl⟩
    exact Finset.mem_image.mpr ⟨(s,t),hm s t hl hu h,rfl⟩
  · exact ⟨∅,by simp,fun z hz => (hle hz.1).elim⟩

theorem dyadic_slot {s B m : ℕ} (hl : B ≤ s) (hu : s < 2*(B*2^m)) :
    ∃ i ≤ m, B*2^i ≤ s ∧ s < 2*(B*2^i) := by
  induction m with
  | zero => exact ⟨0,le_rfl,by simpa using hl,hu⟩
  | succ m ih =>
    by_cases h : s < 2*(B*2^m)
    · obtain ⟨i,hi,hh⟩ := ih h
      exact ⟨i,by omega,hh⟩
    · exact ⟨m+1,le_rfl,by rw [show B*2^(m+1)=2*(B*2^m) by ring]; omega,hu⟩

def BoundedMixed (n : ℕ) (z : PP) : Prop :=
  ∃ s t : ℕ, s ≤ n^80 ∧ Near (n^30) (s^3) (t^2) ∧ z=sorted (s^3) (t^2)

theorem mixed_bounded {D n : ℕ} (hc : ShellBound D) (hn : 1 ≤ n) :
    Cover ((15+81*D)*n^29) (BoundedMixed n) := by
  have h1 := mixed_near_cover hn
  have h2 := cover_index (80*n) (D*n^28) (Shell n) (shell_cover hc hn)
  apply (h1.either h2).weaken
  · have hi : 80*n+1 ≤ 81*n := by omega
    rw [add_mul 15]
    apply Nat.add_le_add le_rfl
    calc
      _ ≤ 81*n*(D*n^28) := Nat.mul_le_mul_right _ hi
      _ = 81*D*n^29 := by ring
  rintro z ⟨s,t,hcap,h,rfl⟩
  by_cases hle : s ≤ n^20
  · exact Or.inl ⟨s,hle,t,h,rfl⟩
  · have hpow : n^80 ≤ 2^(80*n) := calc
      _ ≤ (2^n)^80 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := by rw [← pow_mul, mul_comm n 80]
    have hbig := hpow.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < n^20))
    obtain ⟨i,hi,hlo,hhi⟩ := dyadic_slot (show n^20 ≤ s by omega)
      (show s < 2*(n^20*2^(80*n)) by omega)
    exact Or.inr ⟨i,hi,hlo.trans hcap,s,t,hlo,hhi,h,rfl⟩

theorem mixed_cover {K D n : ℕ} (abc : ABC29 K) (hc : ShellBound D)
    (hn : 1 ≤ n) (hK : K ≤ n) : Cover ((15+81*D)*n^29) (Mixed n) := by
  apply (mixed_bounded hc hn).weaken le_rfl
  rintro z ⟨s,t,hs,ht,h,rfl⟩
  exact ⟨s,t,height_cube abc hn hK hs ht h,h,rfl⟩
end MO510833
namespace MO510833
open Filter
open scoped Topology

theorem shell_unconditional : ∃ D : ℕ, ShellBound D := by
  obtain ⟨A,hA⟩ := Cusp510833.packing_exists
  refine ⟨A,?_⟩
  intro n Z hn hl hu
  obtain ⟨F,hf,hm⟩ := Cusp510833.shell hA n Z hn hl hu
  exact ⟨F,hf,fun x y hx hy h => hm x y hx hy h.1 h.2.1 h.2.2⟩


end MO510833
open MO510833

theorem OMA.solution : OMA.R_mo_334975_R2.H3 := by
  intro K ha
  obtain ⟨D,hD⟩ := shell_unconditional
  refine ⟨2*(15+81*D)+4,?_⟩
  intro n hn hK
  obtain ⟨F,hf,hcov⟩ := mixed_cover (K:=K) ha hD hn hK
  let T := Finset.range (n^10+1) ×ˢ Finset.range (n^15+1)
  let box := T.image (fun z => (z.1^3,z.2^2))
  refine ⟨(F ∪ F.image Prod.swap) ∪ box,?_,?_⟩
  · have hc : (F ∪ F.image Prod.swap).card ≤ 2*(15+81*D)*n^29 := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [mul_assoc,two_mul]
      exact Nat.add_le_add hf (Finset.card_image_le.trans hf)
    have hb : box.card ≤ 4*n^29 := by
      refine Finset.card_image_le.trans ?_
      dsimp [T]
      rw [Finset.card_product, Finset.card_range, Finset.card_range]
      have h10 := Nat.pow_pos hn (n:=10)
      have h15 := Nat.pow_pos hn (n:=15)
      calc
        _ ≤ (2*n^10)*(2*n^15) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4*n^25 := by ring
        _ ≤ 4*n^29 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by decide))
    rw [add_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hc hb)
  · intro x y h₁ h₂ he
    by_cases h : 0 < x ∧ 0 < y ∧ x^3 ≠ y^2
    · have hm := hcov _ ⟨x,y,h.1,h.2.1,⟨h.2.2,h₁,h₂⟩,rfl⟩
      apply Finset.mem_union_left
      rcases le_total (x^3) (y^2) with hab|hba
      · rw [sorted,max_eq_right hab,min_eq_left hab] at hm
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hm,rfl⟩)
      · rw [sorted,max_eq_left hba,min_eq_right hba] at hm
        exact Finset.mem_union_left _ hm
    · have hxy : x^3 ≤ n^30 ∧ y^2 ≤ n^30 := by
        by_cases hh : x^3=y^2
        · exact ⟨he hh,hh ▸ he hh⟩
        have hor : x=0 ∨ y=0 := by omega
        rcases hor with rfl|rfl
        · simp_all
        · simp_all
      have hx : x ≤ n^10 :=
        (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (by rw [← pow_mul]; exact hxy.1)
      have hy : y ≤ n^15 :=
        (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by rw [← pow_mul]; exact hxy.2)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hx),
          Finset.mem_range.mpr (Nat.lt_succ_of_le hy)⟩,rfl⟩)
