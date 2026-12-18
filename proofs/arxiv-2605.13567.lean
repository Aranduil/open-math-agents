import OMAStatements.S_arxiv_2605_13567
import Mathlib
open Finset Filter
open scoped Topology
namespace OMA.LB

lemma cube (x : ℝ) (_hx : 0 ≤ x) (h1 : x ≤ 1) : x*(1-x)^2 ≤ 4/27 := by
  nlinarith [mul_nonneg (sq_nonneg (x-1/3)) (show 0 ≤ 4/3-x by linarith)]
lemma linkcap (u : ℝ) : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
lemma outregion (u : ℝ) (hu : u ≤ 3/10 ∨ 7/10 ≤ u) : u*(1-u) ≤ 21/100 := by
  rcases hu with h|h
  · nlinarith [mul_nonneg (show 0 ≤ 3/10-u by linarith) (show 0 ≤ 7/10-u by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ u-3/10 by linarith) (show 0 ≤ u-7/10 by linarith)]
lemma stepbound (t e p : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (he : e ≤ 1/4) (hp : p ≤ 9/125)
    (hs : e ≤ 21/100 ∨ p ≤ 1/16) : t*(1-t)^2*e+(1-t)^3*p ≤ 9/125 := by
  have h0 : 0 ≤ 1-t := by linarith
  have A : 0 ≤ t*(1-t)^2 := by positivity
  have B : 0 ≤ (1-t)^3 := by positivity
  rcases hs with h|h
  · have hc : 3*t*(1-t)^2 + (1-t)^3 ≤ 1 := by
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 3-2*t by linarith)]
    nlinarith only [hc, mul_le_mul_of_nonneg_left h A, mul_le_mul_of_nonneg_left hp B, A]
  · have hc : (1-t)^2*(4-3*(1-t))/16 ≤ 16/243 := by
      nlinarith [mul_nonneg (sq_nonneg ((1-t)-8/9)) (show 0 ≤ 1-t+4/9 by linarith)]
    nlinarith only [hc, mul_le_mul_of_nonneg_left he A, mul_le_mul_of_nonneg_left h B]
lemma midbound (u e p : ℝ) (hu : 3/10 ≤ u) (h1 : u ≤ 1) (he : e ≤ 1/4) (hp : p ≤ 9/125) :
    u*(1-u)^2*e+(1-u)^3*p ≤ 1/16 := by
  have h0 : 0 ≤ 1-u := by linarith
  have hc : (1-u)^3 ≤ (7/10 : ℝ)^3 := by gcongr <;> linarith
  nlinarith only [hc, cube u (by linarith) h1, mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ u*(1-u)^2), mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (1-u)^3)]
lemma capsmall (s : ℝ) (hs : 0 ≤ s) : (1-s)*s^2/4+(9/125)*s^3 ≤ 147/2000 := by
  nlinarith [mul_nonneg (sq_nonneg (s-250/267)) (show 0 ≤ s+125/267 by positivity)]
lemma topnum (x b P : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b) (hxb : x+b ≤ 1) (hP : P ≤ 9/125)
    (hi : 147/2000 < x*(1-x)^2/2-x*b^2/4+b^3*P) : (2/3)*b < x := by
  by_contra! h
  have h0 : 0 ≤ 1-x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hbc := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ b^3)
  have hsq : 0 ≤ b^2 := sq_nonneg _
  have hsmall : x ≤ 1/4 → x*(1-x)^2/2 ≤ 9/128 := by
    intro hh
    nlinarith [mul_nonneg (show 0 ≤ 1/4-x by linarith) (show 0 ≤ x^2-7*x/4+9/16 by nlinarith [sq_nonneg x])]
  by_cases h3 : b ≤ 3*x
  · have hq : (9/125)*b-x/4 ≤ -17*x/500 := by linarith
    have hq' := mul_le_mul_of_nonneg_left hq hsq
    by_cases hx4 : x ≤ 1/4
    · nlinarith only [hi, hbc, hq', hsmall hx4, mul_nonneg hx hsq]
    · have hB : (3/8 : ℝ)^2 ≤ b^2 := by gcongr <;> linarith
      have hC := mul_le_mul (show (1/4 : ℝ) ≤ x by linarith) hB (by norm_num) hx
      nlinarith only [hi, hbc, hq', hC, cube x hx hx1]
  · by_cases hbq : (9/125)*b-x/4 ≤ 0
    · nlinarith only [hi, hbc, hsmall (by linarith), mul_nonpos_of_nonneg_of_nonpos hsq hbq]
    · have hbq' : (9/125)*b-x/4 ≤ (9/125)*(1-x)-x/4 := by linarith
      have hb2 : b^2 ≤ (1-x)^2 := by gcongr <;> linarith
      have hm := mul_le_mul hb2 hbq' (by linarith : 0 ≤ (9/125)*b-x/4) (sq_nonneg (1-x))
      nlinarith only [hi,hbc,hm,capsmall (1-x) h0]
lemma inc (e P k : ℝ) (he0 : 0 ≤ e) (he : e ≤ 2/5) (hP : P ≤ 9/125) (hk : 2/3 ≤ k)
    (ht : e ≤ 1/4 ∨ P ≤ 0) : StrictMonoOn (fun t : ℝ => t*(1-t)^2*e+(1-t)^3*P+k*t*(1-t)) (Set.Icc 0 (2/5)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
  · fun_prop
  · intro t hm
    rw [interior_Icc] at hm
    have ht0 := hm.1
    have ht1 := hm.2
    have hd0 := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
    have hd : HasDerivAt (fun t : ℝ => t*(1-t)^2*e+(1-t)^3*P+k*t*(1-t))
        ((1-t)*(1-3*t)*e-3*(1-t)^2*P+k*(1-2*t)) t := by
      convert (((hasDerivAt_id t).mul (hd0.pow 2)).mul_const e |>.add ((hd0.pow 3).mul_const P) |>.add
        (((hasDerivAt_id t).const_mul k).mul hd0)) using 1 <;> try rfl
      simp [Pi.sub_apply, Pi.pow_apply] <;> ring
    rw [hd.deriv]
    have hmul := mul_le_mul_of_nonneg_right hk (show 0 ≤ 1-2*t by linarith)
    have hpp := mul_le_mul_of_nonneg_left hP (show 0 ≤ 3*(1-t)^2 by positivity)
    by_cases h : t ≤ 1/3
    · have hnon : 0 ≤ (1-t)*(1-3*t)*e := mul_nonneg (mul_nonneg (by linarith) (by linarith)) he0
      have hs : (1-t)^2 ≤ 1 := by nlinarith [mul_nonneg ht0.le (show 0 ≤ 2-t by linarith)]
      nlinarith only [hmul,hpp,hnon,hs,h]
    · have hnon : -(3/25 : ℝ) ≤ (1-t)*(1-3*t) := by
        nlinarith [mul_nonneg (show 0 ≤ 2/5-t by linarith) (show 0 ≤ 4-3*(2/5+t) by linarith)]
      have hn : (1-t)*(1-3*t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hs : (1-t)^2 ≤ (2/3 : ℝ)^2 := by gcongr <;> linarith
      rcases ht with hE|hP0
      · have hE' := mul_le_mul_of_nonpos_left hE hn
        nlinarith only [hmul,hpp,hnon,hs,hE',ht1]
      · have hP' := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3*(1-t)^2 by positivity) hP0
        have hE' := mul_le_mul_of_nonpos_left he hn
        nlinarith only [hmul,hP',hnon,hE',ht1]

-- Ordered representatives of triples, under an injective key.
structure G (V : Type) where
  key : V → ℕ
  inj : Function.Injective key
  R : V → V → V → Prop
  sorted : ∀ {a b c}, R a b c → key a < key b ∧ key b < key c
noncomputable def P {V : Type} [Fintype V] (g : G V) (w : V → ℝ) : ℝ := by
  classical
  exact ∑ a, ∑ b, ∑ c, if g.R a b c then w a * w b * w c else 0
lemma P_nonneg {V : Type} [Fintype V] (g : G V) (w : V → ℝ) (h : ∀ a, 0 ≤ w a) : 0 ≤ P g w := by
  classical
  unfold P
  apply sum_nonneg; intro a _
  apply sum_nonneg; intro b _
  apply sum_nonneg; intro c _
  split
  · exact mul_nonneg (mul_nonneg (h a) (h b)) (h c)
  · exact le_rfl
lemma contP {V : Type} [Fintype V] (g : G V) : Continuous (P g) := by
  classical
  unfold P
  refine continuous_finsetSum _ (fun a _ => continuous_finsetSum _ (fun b _ => continuous_finsetSum _ (fun c _ => ?_)))
  split <;> fun_prop
lemma scale {V : Type} [Fintype V] (g : G V) (w : V → ℝ) (r : ℝ) : P g (fun a => r * w a) = r^3 * P g w := by
  classical
  unfold P
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  split <;> ring
def W {V : Type} [Fintype V] (w : V → ℝ) : Prop := (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1
lemma Wone {V : Type} [Fintype V] {w : V → ℝ} (h : W w) (a : V) : w a ≤ 1 := by
  rw [← h.2]
  exact single_le_sum (fun b _ => h.1 b) (mem_univ a)
lemma Wexists {V : Type} [Fintype V] [Nonempty V] : ∃ w : V → ℝ, W w := by
  classical
  let a := Classical.arbitrary V
  refine ⟨fun b => if b = a then 1 else 0, ?_, by simp⟩
  intro b
  by_cases h : b = a <;> simp [h]
lemma maxP {V : Type} [Fintype V] [Nonempty V] (g : G V) : ∃ w, W w ∧ ∀ v, W v → P g v ≤ P g w := by
  obtain ⟨v,hv⟩ := Wexists (V := V)
  exact (isCompact_stdSimplex ℝ V).exists_isMaxOn ⟨v,hv⟩ (contP g).continuousOn
lemma normalizeW {V : Type} [Fintype V] [Nonempty V] (w : V → ℝ) (h : ∀ i, 0 ≤ w i) :
    ∃ v, W v ∧ w = fun a => (∑ i, w i) * v a := by
  let s := ∑ i, w i
  have hs : 0 ≤ s := sum_nonneg (fun i _ => h i)
  rcases hs.eq_or_lt with hs|hs
  · obtain ⟨v,hv⟩ := Wexists (V := V)
    refine ⟨v,hv,?_⟩
    funext a
    have hu : w a ≤ s := single_le_sum (fun i _ => h i) (mem_univ a)
    change w a = s*v a
    rw [← hs, zero_mul]
    linarith [h a]
  · refine ⟨fun a => w a / s, ⟨fun a => div_nonneg (h a) hs.le, ?_⟩, ?_⟩
    · rw [← sum_div]
      exact div_self hs.ne'
    · funext a
      change w a = s*(w a/s)
      field_simp
def cone {V : Type} (g : G V) (L : V → V → Prop) (hL : ∀ a b, L a b → g.key a < g.key b) : G (Option V) where
  key a := a.elim 0 (fun a => g.key a+1)
  inj := by
    intro a b h
    cases a <;> cases b <;> simp_all [g.inj.eq_iff]
  R
    | none, some b, some c => L b c
    | some a, some b, some c => g.R a b c
    | _, _, _ => False
  sorted := by
    intro a b c h
    cases a <;> cases b <;> cases c <;> try contradiction
    · exact ⟨Nat.zero_lt_succ _, Nat.succ_lt_succ (hL _ _ h)⟩
    · obtain ⟨h₁,h₂⟩ := g.sorted h
      exact ⟨Nat.succ_lt_succ h₁,Nat.succ_lt_succ h₂⟩
noncomputable def Q {V : Type} [Fintype V] (L : V → V → Prop) (w : V → ℝ) : ℝ := by
  classical
  exact ∑ b, ∑ c, if L b c then w b * w c else 0
lemma coneP {V : Type} [Fintype V] (g : G V) (L : V → V → Prop) (hL : ∀ a b, L a b → g.key a < g.key b)
    (w : Option V → ℝ) : P (cone g L hL) w = w none * Q L (fun i => w (some i)) + P g (fun i => w (some i)) := by
  classical
  simp only [P, Q, Fintype.sum_option, cone, ↓reduceIte, sum_const_zero, zero_add, mul_sum]
  congr 1
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  by_cases h : L b c <;> simp [h,mul_assoc]
lemma starQ {V : Type} [Fintype V] (r : V) (w : V → ℝ) : Q (fun a b => a = r ∧ b ≠ r) w = w r * ((∑ a, w a) - w r) := by
  classical
  calc
    _ = ∑ a, if a = r then ∑ b, if b ≠ r then w a * w b else 0 else 0 := by
      unfold Q
      apply sum_congr rfl; intro a _
      by_cases h : a = r <;> simp [h]
    _ = _ := by
      simp only [sum_ite_eq', mem_univ, if_true, ← sum_filter]
      rw [show (univ.filter (fun b : V => b ≠ r)) = univ.erase r by ext; simp [and_comm]]
      rw [sum_erase_eq_sub (mem_univ r), mul_sub, mul_sum]
lemma ordQ {d : ℕ} (w : Fin d → ℝ) : Q (· < ·) w = ((∑ a, w a)^2 - ∑ a, (w a)^2)/2 := by
  classical
  have hs : (∑ a, w a)^2 = ∑ a, ∑ b, w a * w b := by rw [pow_two, sum_mul]; simp only [mul_sum]
  have hh : (∑ a, ∑ b, (if b < a then w a * w b else 0)) = Q (· < ·) w := by
    rw [sum_comm]
    unfold Q
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    by_cases h : a < b <;> simp [h,mul_comm]
  have hd (a : Fin d) : w a ^ 2 = ∑ b : Fin d, if b = a then w b ^ 2 else 0 := by simp
  have h : (∑ a, ∑ b, w a * w b) =
      Q (· < ·) w + (∑ a, ∑ b, (if b < a then w a * w b else 0)) + ∑ a, (w a)^2 := by
    unfold Q
    simp only [← sum_add_distrib]
    apply sum_congr rfl; intro a _
    rw [hd a, ← sum_add_distrib]
    apply sum_congr rfl; intro b _
    rcases lt_trichotomy a b with h|rfl|h
    · simp [h, h.ne', h.not_gt]
    · simp [pow_two]
    · simp [h, h.ne, h.not_gt]
  linarith
lemma sqbound {d : ℕ} (w : Fin d → ℝ) : (∑ a, w a)^2 ≤ d * ∑ a, (w a)^2 := by
  simpa using (sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d))) (f := w))
noncomputable def mix {V : Type} (t : ℝ) (v : V → ℝ) : Option V → ℝ
  | none => t
  | some a => (1-t)*v a
lemma mixW {V : Type} [Fintype V] {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) {v : V → ℝ} (hv : W v) : W (mix t v) := by
  refine ⟨?_,?_⟩
  · intro a; cases a
    · exact h
    · exact mul_nonneg (sub_nonneg.mpr h') (hv.1 _)
  · simp [Fintype.sum_option, mix, ← mul_sum, hv.2]
lemma unmix {V : Type} [Fintype V] [Nonempty V] {w : Option V → ℝ} (hw : W w) : ∃ v, W v ∧ w = mix (w none) v := by
  obtain ⟨v,hv,hh⟩ := normalizeW (fun i => w (some i)) (fun i => hw.1 _)
  have ht : ∑ i, w (some i) = 1-w none := by
    have hs := hw.2
    rw [Fintype.sum_option] at hs
    linarith
  rw [ht] at hh
  refine ⟨v,hv,funext (fun a => ?_)⟩
  cases a
  · rfl
  · exact congrFun hh _

-- A sequence of chains with an interchangeable terminal cone.
abbrev V : ℕ → Type
  | 0 => Option (Fin 5)
  | n+1 => Option (V n)
instance (n : ℕ) : Fintype (V n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Option (Fin 5)))
  | succ n ih => exact inferInstanceAs (Fintype (Option (V n)))
@[simp] def root : (n : ℕ) → V n
  | 0 => none
  | _+1 => none
instance (n : ℕ) : Nonempty (V n) := ⟨root n⟩
abbrev empty {d : ℕ} : G (Fin d) := ⟨Fin.val, Fin.val_injective, fun _ _ _ => False, fun h => h.elim⟩
lemma root_lt {A : Type} (g : G A) (r : A) (hr : g.key r = 0) (a b : A) (h : a = r ∧ b ≠ r) : g.key a < g.key b := by
  rw [h.1,hr]
  exact Nat.pos_of_ne_zero (fun hh => h.2 (g.inj (hh.trans hr.symm)))
def chain : (n : ℕ) → {g : G (V n) // g.key (root n) = 0}
  | 0 => ⟨cone empty (· < ·) (fun _ _ h => h), rfl⟩
  | n+1 => ⟨cone (chain n).1 (fun a b => a = root n ∧ b ≠ root n) (root_lt _ _ (chain n).2), rfl⟩
lemma chain_succ (n : ℕ) (t : ℝ) (v : V n → ℝ) (hv : W v) :
    P (chain (n+1)).1 (mix t v) = t*(1-t)^2*(v (root n)*(1-v (root n)))+(1-t)^3*P (chain n).1 v := by
  simp only [chain]
  rw [coneP, starQ, show (fun i => mix t v (some i)) = (fun i => (1-t)*v i) from rfl, scale]
  simp only [mix, ← mul_sum, hv.2]
  ring
lemma chain_zero (t : ℝ) (v : Fin 5 → ℝ) (hv : W v) :
    P (chain 0).1 (mix t v) = t*(1-t)^2*((1-∑ i,v i ^ 2)/2) := by
  simp only [chain]
  rw [coneP, ordQ]
  simp only [P, ↓reduceIte, sum_const_zero, add_zero, mix, ← mul_sum, hv.2, mul_one, mul_pow]
  ring
lemma zeroE (v : Fin 5 → ℝ) (hv : W v) : 0 ≤ (1-∑ i, v i ^ 2)/2 ∧ (1-∑ i, v i ^ 2)/2 ≤ 2/5 := by
  have h := sqbound v
  norm_num [hv.2] at h
  constructor
  · have h₂ : (∑ i, v i ^ 2) ≤ ∑ i, v i := sum_le_sum (fun i _ => by nlinarith only [mul_nonneg (hv.1 i) (sub_nonneg.mpr (Wone hv i))])
    linarith [hv.2]
  · linarith
lemma termBound (t : ℝ) (v : Fin 5 → ℝ) (hv : W v) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    P (chain 0).1 (mix t v) ≤ 8/135 := by
  rw [chain_zero t v hv]
  nlinarith only [cube t ht ht',mul_le_mul_of_nonneg_left (zeroE v hv).2 (show 0 ≤ t*(1-t)^2 by positivity)]
lemma chain_bounds (n : ℕ) : ∀ w : V n → ℝ, W w → P (chain n).1 w ≤ 9/125 ∧
    (3/10 ≤ w (root n) → P (chain n).1 w ≤ 1/16) := by
  induction n with
  | zero =>
    intro w hw
    obtain ⟨v,hv,he⟩ := unmix (V := Fin 5) hw
    have h := termBound (w none) v hv (hw.1 _) (Wone hw _)
    rw [← he] at h
    exact ⟨h.trans (by norm_num), fun _ => h.trans (by norm_num)⟩
  | succ n ih =>
    intro w hw
    let t := w (root (n+1))
    have ht : 0 ≤ t := hw.1 _
    have h1 : t ≤ 1 := Wone hw _
    obtain ⟨v,hv,he⟩ := unmix (V := V n) hw
    change w = mix t v at he
    have he' := chain_succ n t v hv
    rw [← he] at he'
    have hp := (ih v hv).1
    have hq := linkcap (v (root n))
    constructor
    · rw [he']
      apply stepbound _ _ _ ht h1 hq hp
      by_cases h : v (root n) ≤ 3/10 ∨ 7/10 ≤ v (root n)
      · exact Or.inl (outregion _ h)
      · exact Or.inr ((ih v hv).2 (le_of_not_ge (fun hh => h (Or.inl hh))))
    · intro hh
      rw [he']
      exact midbound _ _ _ hh h1 hq hp
lemma chain_cap (n : ℕ) (w : V n → ℝ) (hw : W w) : P (chain n).1 w ≤ 9/125 := (chain_bounds n w hw).1
noncomputable def C (n : ℕ) (k : ℝ) (w : V n → ℝ) : ℝ := P (chain n).1 w+k*w (root n)*(1-w (root n))
lemma profile (n : ℕ) (w : V n → ℝ) (hw : W w) :
    ∃ (v : ℝ → V n → ℝ) (e p : ℝ), w = v (w (root n)) ∧ 0 ≤ e ∧ e ≤ 2/5 ∧ 0 ≤ p ∧ p ≤ 9/125 ∧ (e ≤ 1/4 ∨ p ≤ 0) ∧
      ∀ t, 0 ≤ t → t ≤ 1 → W (v t) ∧ (v t (root n) = t) ∧ P (chain n).1 (v t) = t*(1-t)^2*e+(1-t)^3*p := by
  cases n with
  | zero =>
    obtain ⟨v,hv,eq⟩ := unmix (V := Fin 5) hw
    obtain ⟨h₁,h₂⟩ := zeroE v hv
    refine ⟨fun t => mix t v, _, 0, eq, h₁,h₂, le_rfl, by norm_num, Or.inr le_rfl, ?_⟩
    intro t ht ht'
    refine ⟨mixW ht ht' hv, rfl, ?_⟩
    rw [chain_zero t v hv]; ring
  | succ n =>
    obtain ⟨v,hv,eq⟩ := unmix (V := V n) hw
    have h₁ : 0 ≤ v (root n)*(1-v (root n)) := mul_nonneg (hv.1 _) (sub_nonneg.mpr (Wone hv _))
    have h₂ := linkcap (v (root n))
    refine ⟨fun t => mix t v, _, _, eq, h₁, h₂.trans (by norm_num), P_nonneg _ _ hv.1, chain_cap _ _ hv, Or.inl h₂, ?_⟩
    intro t ht ht'
    exact ⟨mixW ht ht' hv, rfl, chain_succ n t v hv⟩
lemma cond_root (n : ℕ) (k : ℝ) (hk : 2/3 ≤ k) (w : V n → ℝ) (hw : W w)
    (hm : ∀ v, W v → C n k v ≤ C n k w) : 2/5 ≤ w (root n) ∧ w (root n) < 1 := by
  obtain ⟨v,e,p,eq,he0,he,hp0,hp,hep,hv⟩ := profile n w hw
  let u := w (root n)
  have hu0 : 0 ≤ u := hw.1 _
  have hu1 : u ≤ 1 := Wone hw _
  have ctl (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : C n k (v t) = t*(1-t)^2*e+(1-t)^3*p+k*t*(1-t) := by
    unfold C
    rw [(hv t h₀ h₁).2.1,(hv t h₀ h₁).2.2]
  have best (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : C n k (v t) ≤ C n k (v u) := by
    rw [← show w = v u from eq]
    exact hm _ (hv t h₀ h₁).1
  change 2/5 ≤ u ∧ u < 1
  constructor
  · by_contra! hh
    have hi := inc e p k he0 he hp hk hep ⟨hu0, hh.le⟩ (by constructor <;> norm_num : (2/5 : ℝ) ∈ Set.Icc 0 (2/5)) hh
    have hh' := best (2/5) (by norm_num) (by norm_num)
    rw [ctl _ (by norm_num) (by norm_num),ctl u hu0 hu1] at hh'
    exact (not_lt_of_ge hh') hi
  · by_contra! hh
    have hu : u = 1 := le_antisymm hu1 hh
    have hh' := best (1/2) (by norm_num) (by norm_num)
    rw [hu, ctl _ (by norm_num) (by norm_num), ctl _ (by norm_num) (by norm_num)] at hh'
    linarith
lemma layerC (n : ℕ) (t : ℝ) (ht : t < 1) (v : V n → ℝ) (hv : W v) :
    P (chain (n+1)).1 (mix t v) = (1-t)^3 * C n (t/(1-t)) v := by
  rw [chain_succ n t v hv,C]
  field_simp [sub_ne_zero.mpr ht.ne']
  <;> ring
lemma improve (n : ℕ) : ∀ (k : ℝ), 2/3 ≤ k → ∀ (w : V (n+1) → ℝ), W w →
    (∀ v, W v → C (n+1) k v ≤ C (n+1) k w) →
    ∃ v, W v ∧ v (root n) = w (root (n+1)) ∧ P (chain (n+1)).1 w < P (chain n).1 v := by
  induction n with
  | zero =>
    intro k hk w hw hm
    have ⟨ht,ht'⟩ := cond_root _ k hk w hw hm
    let t := w (root 1)
    change 2/5 ≤ t at ht
    change t < 1 at ht'
    obtain ⟨v,hv,he⟩ := unmix (V := V 0) hw
    change w = mix t v at he
    let z : Fin 5 → ℝ := fun _ => 1/5
    have hz : W z := ⟨fun _ => by norm_num [z], by norm_num [z]⟩
    refine ⟨mix t z,mixW (by linarith) ht'.le hz,rfl,?_⟩
    rw [he,chain_succ _ _ _ hv,chain_zero _ _ hz]
    have h1 := mul_le_mul_of_nonneg_left (linkcap (v (root 0))) (show 0 ≤ t*(1-t)^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left (chain_cap _ _ hv) (show 0 ≤ (1-t)^3 by positivity)
    have h3 := mul_pos (show 0 < (2/5-1/4)*t-(9/125)*(1-t) by linarith) (sq_pos_of_pos (sub_pos.mpr ht'))
    norm_num [z] at h1 ⊢
    nlinarith only [h1,h2,h3]
  | succ n ih =>
    intro k hk w hw hm
    have ⟨ht,ht'⟩ := cond_root _ k hk w hw hm
    let t := w (root (n+1+1))
    change 2/5 ≤ t at ht
    change t < 1 at ht'
    obtain ⟨v,hv,he⟩ := unmix (V := V (n+1)) hw
    change w = mix t v at he
    have hb : 0 < (1-t)^3 := pow_pos (sub_pos.mpr ht') _
    have hk' : 2/3 ≤ t/(1-t) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have hmv : ∀ z, W z → C (n+1) (t/(1-t)) z ≤ C (n+1) (t/(1-t)) v := by
      intro z hz
      have h := hm (mix t z) (mixW (by linarith) ht'.le hz)
      rw [he] at h
      change P (chain (n+1+1)).1 (mix t z) + k*t*(1-t) ≤ P (chain (n+1+1)).1 (mix t v) + k*t*(1-t) at h
      rw [layerC _ _ ht' _ hz,layerC _ _ ht' _ hv,add_le_add_iff_right] at h
      exact le_of_mul_le_mul_left h hb
    obtain ⟨z,hz,hzr,hzp⟩ := ih (t/(1-t)) hk' v hv hmv
    refine ⟨mix t z,mixW (by linarith) ht'.le hz,rfl,?_⟩
    rw [he,chain_succ _ _ _ hv,chain_succ _ _ _ hz,hzr]
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hzp hb)

abbrev addIso {A : Type} (g : G A) (d : ℕ) : G (Fin d ⊕ A) where
  key := Sum.elim Fin.val (fun i => g.key i+d)
  inj := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Fin.val_injective h)
      | inr b => change a.val = g.key b + d at h; have := a.isLt; omega
    | inr a =>
      cases b with
      | inl b => change g.key a + d = b.val at h; have := b.isLt; omega
      | inr b => exact congrArg Sum.inr (g.inj (Nat.add_right_cancel h))
  R
    | .inr a, .inr b, .inr c => g.R a b c
    | _, _, _ => False
  sorted := by
    intro a b c h
    cases a <;> cases b <;> cases c <;> try contradiction
    exact ⟨Nat.add_lt_add_right (g.sorted h).1 _,Nat.add_lt_add_right (g.sorted h).2 _⟩
lemma isoP {A : Type} [Fintype A] (g : G A) (d : ℕ) (w : Fin d ⊕ A → ℝ) : P (addIso g d) w = P g (fun a => w (.inr a)) := by
  classical
  simp [P, Fintype.sum_sum_type]
abbrev topL {A : Type} (r : A) : Fin 200 ⊕ A → Fin 200 ⊕ A → Prop
  | .inl a, .inl b => a < b
  | .inl _, .inr _ => True
  | .inr a, .inr b => a = r ∧ b ≠ r
  | .inr _, .inl _ => False
def top (n : ℕ) : G (Option (Fin 200 ⊕ V n)) :=
  cone (addIso (chain n).1 200) (topL (root n)) (by
    intro a b h
    cases a <;> cases b <;> try contradiction
    · exact h
    · exact lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_left _ _)
    · exact Nat.add_lt_add_right (root_lt _ _ (chain n).2 _ _ h) _)
lemma topQ {A : Type} [Fintype A] (r : A) (v : Fin 200 ⊕ A → ℝ) :
    Q (topL r) v = Q (· < ·) (fun a : Fin 200 => v (.inl a)) +
      (∑ a : Fin 200, v (.inl a))*(∑ a : A,v (.inr a)) + v (.inr r)*((∑ a : A,v (.inr a))-v (.inr r)) := by
  classical
  calc
    _ = Q (· < ·) (fun a : Fin 200 => v (.inl a)) +
        (∑ a : Fin 200, v (.inl a))*(∑ a : A,v (.inr a)) + Q (fun a b => a = r ∧ b ≠ r) (fun a => v (.inr a)) := by
      simp only [Q,Fintype.sum_sum_type,topL,↓reduceIte,sum_const_zero,add_zero,sum_add_distrib,← mul_sum,← sum_mul,add_assoc]
      congr 1
      · apply sum_congr rfl; intro a _
        apply sum_congr rfl; intro b _
        by_cases h : a < b <;> simp [h]
      · congr 1
        apply sum_congr rfl; intro a _
        apply sum_congr rfl; intro b _
        by_cases h : a = r ∧ b ≠ r <;> simp [h]
    _ = _ := by rw [starQ]
noncomputable def tw {A : Type} (x b : ℝ) (u : Fin 200 → ℝ) (v : A → ℝ) : Option (Fin 200 ⊕ A) → ℝ
  | none => x
  | some (.inl i) => u i
  | some (.inr a) => b*v a
lemma twW {A : Type} [Fintype A] {x b : ℝ} {u : Fin 200 → ℝ} {v : A → ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hu : ∀ i, 0 ≤ u i) (hv : W v) (hs : x+(∑ i,u i)+b = 1) : W (tw x b u v) := by
  refine ⟨?_,?_⟩
  · rintro (_|i)
    · exact hx
    · cases i
      · exact hu _
      · exact mul_nonneg hb (hv.1 _)
  · simpa [Fintype.sum_option,Fintype.sum_sum_type,tw,← mul_sum,hv.2,add_assoc] using hs
lemma topP (n : ℕ) (x b : ℝ) (u : Fin 200 → ℝ) (v : V n → ℝ) (hv : W v) :
    P (top n) (tw x b u v) =
      x*((((∑ i,u i)^2 - ∑ i,u i^2)/2)+(∑ i,u i)*b+b^2*(v (root n)*(1-v (root n)))) + b^3*P (chain n).1 v := by
  unfold top
  rw [coneP, topQ, ordQ, isoP]
  simp only [tw, ← mul_sum, hv.2, mul_one, scale]
  ring
lemma halfroot (n : ℕ) : ∃ w : V n → ℝ, W w ∧ w (root n) = 1/2 := by
  cases n with
  | zero =>
    obtain ⟨v,hv⟩ := Wexists (V := Fin 5)
    exact ⟨mix (1/2) v,mixW (by norm_num) (by norm_num) hv,rfl⟩
  | succ n =>
    obtain ⟨v,hv⟩ := Wexists (V := V n)
    exact ⟨mix (1/2) v,mixW (by norm_num) (by norm_num) hv,rfl⟩
lemma test (n : ℕ) : ∃ w, W w ∧ (2/27)*(1-1/202) ≤ P (top n) w := by
  obtain ⟨v,hv,hr⟩ := halfroot n
  let u : Fin 200 → ℝ := fun _ => (2/3)/202
  have hs : (1/3:ℝ)+(∑ i,u i)+2*((2/3)/202) = 1 := by norm_num [u]
  refine ⟨tw (1/3) (2*((2/3)/202)) u v,twW (by norm_num) (by norm_num) (fun _ => by norm_num [u]) hv hs,?_⟩
  rw [topP _ _ _ _ _ hv,hr]
  have hp := P_nonneg (chain n).1 v hv.1
  norm_num [u] at ⊢
  linarith
lemma top_opt (n : ℕ) (w : Option (Fin 200 ⊕ V n) → ℝ) (hw : W w) (hm : ∀ v, W v → P (top n) v ≤ P (top n) w) :
    P (top n) w < 2/27 ∧ ∃ x b u v, 0 < b ∧ (2/3)*b < x ∧ (∀ i, 0 ≤ u i) ∧ W v ∧
      x+(∑ i,u i)+b = 1 ∧ w = tw x b u v := by
  let x := w none
  let u : Fin 200 → ℝ := fun i => w (some (.inl i))
  let y : V n → ℝ := fun i => w (some (.inr i))
  let b := ∑ i,y i
  let z := ∑ i,u i
  have hx : 0 ≤ x := hw.1 _
  have hx' : x ≤ 1 := Wone hw _
  have hb : 0 ≤ b := sum_nonneg fun i _ => hw.1 _
  have hz : 0 ≤ z := sum_nonneg fun i _ => hw.1 _
  have hs : x+z+b = 1 := by
    simpa [Fintype.sum_option,Fintype.sum_sum_type,x,z,u,b,y,add_assoc] using hw.2
  obtain ⟨v,hv,hy⟩ := normalizeW y (fun i => hw.1 _)
  have he : w = tw x b u v := by
    funext i
    rcases i with _|i
    · rfl
    · cases i
      · rfl
      · exact congrFun hy _
  obtain ⟨w',hw',hp⟩ := test n
  have lo := hp.trans (hm w' hw')
  have pe : P (top n) w = x*(((z^2-∑ i,u i^2)/2)+z*b+b^2*(v (root n)*(1-v (root n))))+b^3*P (chain n).1 v := by
    rw [he,topP _ _ _ _ _ hv]
  have hU : 0 ≤ ∑ i,u i^2 := sum_nonneg fun i _ => sq_nonneg _
  have hE := mul_le_mul_of_nonneg_left (linkcap (v (root n))) (sq_nonneg b)
  have hi : P (top n) w ≤ x*(1-x)^2/2-x*b^2/4+b^3*P (chain n).1 v := by
    have ht : (z^2-∑ i,u i^2)/2+z*b+b^2*(v (root n)*(1-v (root n))) ≤ (1-x)^2/2-b^2/4 := by
      rw [show 1-x=z+b by linarith]
      nlinarith only [hU,hE]
    nlinarith only [pe,mul_le_mul_of_nonneg_left ht hx]
  have hbig : (2/3)*b < x := topnum x b _ hx hb (by linarith) (chain_cap _ _ hv) ((by norm_num : (147/2000:ℝ) < (2/27)*(1-1/202)).trans_le (lo.trans hi))
  have hb' : 0 < b := by
    by_contra! hn
    have h0 : b = 0 := le_antisymm hn hb
    have hq := sqbound u
    change z^2 ≤ (200:ℝ)*∑ i,u i^2 at hq
    have hq' : (z^2-∑ i,u i^2)/2 ≤ (1-1/200)*(1-x)^2/2 := by
      rw [show 1-x=z by linarith]
      linarith
    rw [h0] at pe
    nlinarith only [pe,lo,mul_le_mul_of_nonneg_left hq' hx,cube x hx hx']
  refine ⟨?_,x,b,u,v,hb',hbig,fun i => hw.1 _,hv,hs,he⟩
  have hbc := mul_le_mul_of_nonneg_left (chain_cap _ _ hv) (pow_nonneg hb 3)
  have hpen := mul_pos (show 0 < x/4-(9/125)*b by linarith) (pow_pos hb' 2)
  nlinarith only [hi,hbc,hpen,cube x hx hx']
lemma next_lt (n : ℕ) (w : Option (Fin 200 ⊕ V (n+1)) → ℝ) (hw : W w) (hm : ∀ v, W v → P (top (n+1)) v ≤ P (top (n+1)) w) :
    ∃ w', W w' ∧ P (top (n+1)) w < P (top n) w' := by
  obtain ⟨_,x,b,u,v,hb,hx,hu,hv,hs,he⟩ := top_opt _ w hw hm
  have hx' : 0 ≤ x := by linarith
  have hB : 0 < b^3 := pow_pos hb _
  have hf (j : ℕ) (z : V j → ℝ) (hz : W z) :
      P (top j) (tw x b u z) = x*((((∑ i,u i)^2 - ∑ i,u i^2)/2)+(∑ i,u i)*b)+b^3*C j (x/b) z := by
    rw [topP _ _ _ _ _ hz,C]
    field_simp
    <;> ring
  have hmv : ∀ z, W z → C (n+1) (x/b) z ≤ C (n+1) (x/b) v := by
    intro z hz
    have hl := hm _ (twW hx' hb.le hu hz hs)
    rw [he,hf _ _ hz,hf _ _ hv,add_le_add_iff_left] at hl
    exact le_of_mul_le_mul_left hl hB
  obtain ⟨z,hz,hr,hp⟩ := improve n (x/b) ((le_div_iff₀ hb).mpr hx.le) v hv hmv
  refine ⟨tw x b u z,twW hx' hb.le hu hz hs,?_⟩
  rw [he,topP _ _ _ _ _ hv,topP _ _ _ _ _ hz,hr]
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hp hB)

-- Convert weighted bounds to simple finite blow-ups.
noncomputable def Tr {V A : Type} (g : G V) (f : A → V) (S : Finset A) : Finset (A × A × A) := by
  classical
  exact (S ×ˢ S ×ˢ S).filter (fun e => g.R (f e.1) (f e.2.1) (f e.2.2))
noncomputable def U {A : Type} (e : A × A × A) : Finset A := by
  classical
  exact {e.1,e.2.1,e.2.2}
noncomputable def Eg {V A : Type} (g : G V) (f : A → V) (S : Finset A) : Finset (Finset A) := by
  classical
  exact (Tr g f S).image U
lemma tri_sort {V A : Type} (g : G V) (f : A → V) {S : Finset A} {e : A × A × A} (h : e ∈ Tr g f S) :
    g.key (f e.1) < g.key (f e.2.1) ∧ g.key (f e.2.1) < g.key (f e.2.2) := by
  classical
  exact g.sorted (mem_filter.mp h).2
lemma injU {V A : Type} (g : G V) (f : A → V) (S : Finset A) : Set.InjOn U (Tr g f S : Set (A × A × A)) := by
  classical
  rintro ⟨a,b,c⟩ h ⟨d,e,j⟩ h' he
  have h₁ := tri_sort g f h
  have h₂ := tri_sort g f h'
  change g.key (f a) < g.key (f b) ∧ g.key (f b) < g.key (f c) at h₁
  change g.key (f d) < g.key (f e) ∧ g.key (f e) < g.key (f j) at h₂
  change ({a,b,c} : Finset A) = {d,e,j} at he
  have ha : a = d ∨ a = e ∨ a = j := by simpa using (show a ∈ ({d,e,j} : Finset A) from he ▸ by simp)
  have hd : d = a ∨ d = b ∨ d = c := by simpa using (show d ∈ ({a,b,c} : Finset A) from he.symm ▸ by simp)
  have hc : c = d ∨ c = e ∨ c = j := by simpa using (show c ∈ ({d,e,j} : Finset A) from he ▸ by simp)
  have hj : j = a ∨ j = b ∨ j = c := by simpa using (show j ∈ ({a,b,c} : Finset A) from he.symm ▸ by simp)
  have hb : b = d ∨ b = e ∨ b = j := by simpa using (show b ∈ ({d,e,j} : Finset A) from he ▸ by simp)
  have h₁' := h₁.1.trans h₁.2
  have h₂' := h₂.1.trans h₂.2
  grind
lemma Eg_three {V A : Type} (g : G V) (f : A → V) {S : Finset A} {e : Finset A} (he : e ∈ Eg g f S) : e.card = 3 := by
  classical
  obtain ⟨⟨a,b,c⟩,hh,rfl⟩ := mem_image.mp he
  have h := tri_sort g f hh
  change g.key (f a) < g.key (f b) ∧ g.key (f b) < g.key (f c) at h
  have hab : a ≠ b := fun e => h.1.ne (congrArg (g.key ∘ f) e)
  have hbc : b ≠ c := fun e => h.2.ne (congrArg (g.key ∘ f) e)
  have hac : a ≠ c := fun e => (h.1.trans h.2).ne (congrArg (g.key ∘ f) e)
  simp [U,card_insert_of_notMem,hab,hbc,hac]
lemma Eg_sub {V A : Type} [Fintype A] [DecidableEq A] (g : G V) (f : A → V) (S : Finset A) :
    (Eg g f univ).filter (fun e => e ⊆ S) = Eg g f S := by
  classical
  ext e
  simp only [Eg, Tr, mem_filter, mem_image, mem_product, mem_univ, and_self, true_and]
  constructor
  · rintro ⟨⟨⟨a,b,c⟩,h,rfl⟩,hS⟩
    exact ⟨(a,b,c),⟨⟨hS (by simp [U]),hS (by simp [U]),hS (by simp [U])⟩,h⟩,rfl⟩
  · rintro ⟨⟨a,b,c⟩,⟨⟨ha,hb,hc⟩,h⟩,rfl⟩
    refine ⟨⟨(a,b,c),h,rfl⟩,?_⟩
    simp [U, insert_subset, ha,hb,hc]
noncomputable def cls {V A : Type} (f : A → V) (S : Finset A) (a : V) : ℝ := by
  classical
  exact ((S.filter (fun i => f i = a)).card : ℝ)
lemma group {V A : Type} [Fintype V] (f : A → V) (S : Finset A) (F : V → ℝ) :
    (∑ i ∈ S, F (f i)) = ∑ a, cls f S a * F a := by
  classical
  rw [← sum_fiberwise_of_maps_to (fun i (_ : i ∈ S) => mem_univ (f i)) (fun i => F (f i))]
  apply sum_congr rfl; intro a _
  rw [cls, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl; intro j hj
  rw [(mem_filter.mp hj).2]
lemma cls_sum {V A : Type} [Fintype V] (f : A → V) (S : Finset A) : ∑ a, cls f S a = S.card := by
  simpa using (group f S (fun _ => (1 : ℝ))).symm
lemma count {V A : Type} [Fintype V] (g : G V) (f : A → V) (S : Finset A) : ((Eg g f S).card : ℝ) = P g (cls f S) := by
  classical
  rw [show (Eg g f S).card = (Tr g f S).card from card_image_of_injOn (injU g f S)]
  unfold Tr P
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_product]
  let F := fun a b c => if g.R a b c then (1:ℝ) else 0
  change (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, F (f i) (f j) (f k)) = _
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ c, cls f S c * F (f i) (f j) c := by
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      exact group f S (fun c => F (f i) (f j) c)
    _ = ∑ i ∈ S, ∑ b, cls f S b * (∑ c, cls f S c * F (f i) b c) := by
      apply sum_congr rfl; intro i _
      exact group f S (fun b => ∑ c, cls f S c * F (f i) b c)
    _ = ∑ a, cls f S a * (∑ b, cls f S b * (∑ c, cls f S c * F a b c)) :=
      group f S (fun a => ∑ b, cls f S b * (∑ c, cls f S c * F a b c))
    _ = _ := by
      simp only [mul_sum]
      apply sum_congr rfl; intro a _
      apply sum_congr rfl; intro b _
      apply sum_congr rfl; intro c _
      by_cases h : g.R a b c <;> simp [F,h,mul_assoc]
lemma fiber {V : Type} [Fintype V] (s : V → ℕ) (n : ℕ) (e : Fin n ≃ (Σ v, Fin (s v))) (a : V) :
    cls (fun i => (e i).1) univ a = s a := by
  classical
  unfold cls
  congr 1
  rw [← Fintype.card_coe]
  have recast (x : Σ v, Fin (s v)) (h : x.1 = a) : Sigma.mk a (Fin.cast (congrArg s h) x.2) = x := by
    obtain ⟨b,j⟩ := x
    cases h
    rfl
  let E : ((univ : Finset (Fin n)).filter (fun i => (e i).1 = a)) ≃ Fin (s a) :=
    { toFun := fun i => Fin.cast (congrArg s (mem_filter.mp i.property).2) (e i.val).2
      invFun := fun j => ⟨e.symm ⟨a,j⟩, by simp⟩
      left_inv := by
        rintro ⟨i,hi⟩
        apply Subtype.ext
        apply e.injective
        simp only [Equiv.apply_symm_apply]
        exact recast (e i) (mem_filter.mp hi).2
      right_inv := by
        intro j
        apply Fin.ext
        exact congrArg (fun x : Σ v, Fin (s v) => x.2.val) (e.apply_symm_apply ⟨a,j⟩) }
  rw [Fintype.card_congr E, Fintype.card_fin]
lemma floor_lim (a : ℝ) (ha : 0 ≤ a) : Tendsto (fun k : ℕ => (⌊(k:ℝ)*a⌋₊ : ℝ)/(k:ℝ)) atTop (𝓝 a) := by
  have h₀ : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun k : ℕ => a - (k:ℝ)⁻¹) atTop (𝓝 a) := by simpa using tendsto_const_nhds.sub h₀
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk' : 0 < (k:ℝ) := by exact_mod_cast show 0 < k by omega
    rw [le_div_iff₀ hk']
    have h := Nat.lt_floor_add_one ((k:ℝ)*a)
    field_simp at ⊢
    rw [mul_comm a (k:ℝ)]
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk' : 0 < (k:ℝ) := by exact_mod_cast show 0 < k by omega
    rw [div_le_iff₀ hk']
    simpa [mul_comm] using Nat.floor_le (show 0 ≤ (k:ℝ)*a by positivity)
lemma choose3 (n : ℕ) (hn : 3 ≤ n) : (n.choose 3 : ℝ) * 6 = n * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have hi := Nat.descFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.descFactorial_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at hi
  have hr := congrArg (fun a : ℕ => (a : ℝ)) hi
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)] at hr
  linarith
lemma blow {V : Type} [Fintype V] (g : G V) (w : V → ℝ) (hw : W w) (r : ℝ) (hr : r < P g w) (n0 : ℕ) :
    ∃ (n : ℕ) (f : Fin n → V), max 3 n0 ≤ n ∧ r*(n:ℝ)^3 < ((Eg g f univ).card : ℝ) := by
  classical
  let sz (k : ℕ) (a : V) := ⌊(k:ℝ)*w a⌋₊
  let n (k : ℕ) := Fintype.card (Σ a, Fin (sz k a))
  let v (k : ℕ) (a : V) := (sz k a : ℝ)/(k:ℝ)
  have hv : Tendsto v atTop (𝓝 w) := tendsto_pi_nhds.mpr (fun a => floor_lim (w a) (hw.1 a))
  have hs : Tendsto (fun k => ∑ a, v k a) atTop (𝓝 1) := by
    rw [← hw.2]
    exact (continuous_finsetSum _ (fun a _ => continuous_apply a)).continuousAt.tendsto.comp hv
  have hx : Tendsto (fun k => r*(∑ a, v k a)^3) atTop (𝓝 r) := by simpa using (hs.pow 3).const_mul r
  have hy : Tendsto (fun k => P g (v k)) atTop (𝓝 (P g w)) := (contP g).continuousAt.tendsto.comp hv
  have he := hx.eventually_lt hy hr
  have hh := tendsto_const_nhds.eventually_lt hs (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨k,hk,hk₁,hk₂⟩ := (eventually_ge_atTop (2*max 3 n0) |>.and (he.and hh)).exists
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  let e := (Fintype.equivFin (Σ a, Fin (sz k a))).symm
  let f : Fin (n k) → V := fun i => (e i).1
  have hf : cls f univ = fun a => (k:ℝ)*v k a := by
    funext a
    rw [fiber (sz k) (n k) e a]
    dsimp [v]
    field_simp
  have hn : (n k : ℝ) = (k:ℝ) * ∑ a, v k a := by
    simpa [hf, ← mul_sum] using (cls_sum f univ).symm
  refine ⟨n k,f,?_,?_⟩
  · have hp := mul_lt_mul_of_pos_left hk₂ hk0
    have hnk : (2*(max 3 n0) : ℕ) ≤ k := hk
    have hh' : (2:ℝ)*(max 3 n0 : ℕ) ≤ k := by exact_mod_cast hnk
    exact_mod_cast (show ((max 3 n0 : ℕ) : ℝ) ≤ n k by nlinarith only [hn,hp,hh'])
  · rw [count, hf, scale, hn, mul_pow]
    have hmul := mul_lt_mul_of_pos_left hk₁ (pow_pos hk0 3)
    nlinarith only [hmul]
lemma gap {V : Type} [Fintype V] (g : G V) (w : V → ℝ) (hw : W w)
    (hm : ∀ v, W v → P g v ≤ P g w) {α c : ℝ} (hα : 0 ≤ α) (hc : 0 < c)
    (h₁ : α < 6*P g w) (h₂ : 6*P g w < α+c)
    (J : ∀ ε > 0, ∀ t : ℕ, 3 ≤ t → ∃ n0, ∀ n : ℕ, n0 ≤ n → ∀ E : Finset (Finset (Fin n)),
      (∀ e ∈ E, e.card = 3) → ↑E.card ≥ (α+ε)*↑(n.choose 3) →
      ∃ S, S.card = t ∧ ↑(E.filter (fun e => e ⊆ S)).card ≥ (α+c)*↑(t.choose 3)) : False := by
  let ε := (6*P g w-α)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have ha : 0 < α+c := add_pos_of_nonneg_of_pos hα hc
  obtain ⟨k,hk⟩ := exists_nat_gt (3*(α+c)/(α+c-6*P g w))
  let t := k+3
  have ht : 3 ≤ t := by dsimp [t]; omega
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ht' : 3*(α+c) < (t:ℝ)*(α+c-6*P g w) := by
    have h := (div_lt_iff₀ (show 0 < α+c-6*P g w by linarith)).mp hk
    have hh : (k:ℝ) ≤ t := by exact_mod_cast (show k ≤ t by dsimp [t]; omega)
    exact h.trans_le (mul_le_mul_of_nonneg_right hh (by linarith))
  obtain ⟨n0,hJ⟩ := J ε hε t ht
  obtain ⟨n,f,hn,hf⟩ := blow g w hw ((α+ε)/6) (by dsimp [ε]; linarith) n0
  have hn3 : 3 ≤ n := (le_max_left ..).trans hn
  have hN1 : 0 ≤ (n:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hN2 : 0 ≤ (n:ℝ)-2 := by exact sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ n by omega))
  have hN : (n.choose 3 : ℝ)*6 ≤ (n:ℝ)^3 := by
    rw [choose3 n hn3]
    calc
      _ ≤ (n:ℝ)*n*n := by gcongr <;> linarith
      _ = _ := by ring
  have hd : (α+ε) * (n.choose 3 : ℝ) ≤ ((Eg g f univ).card : ℝ) := by
    nlinarith only [hf,mul_le_mul_of_nonneg_left hN (show 0 ≤ α+ε by linarith)]
  obtain ⟨S,hS,hD⟩ := hJ n ((le_max_right ..).trans hn) (Eg g f univ) (fun _ he => Eg_three g f he) hd
  rw [Eg_sub,count] at hD
  let v := fun a => cls f S a/(t:ℝ)
  have hv : W v := by
    refine ⟨fun a => div_nonneg (by unfold cls; positivity) ht0.le,?_⟩
    simp [v, ← sum_div, cls_sum, hS, ht0.ne']
  have he : cls f S = fun a => (t:ℝ)*v a := by
    funext a
    dsimp [v]
    field_simp
  rw [he,scale] at hD
  have hmul := mul_le_mul_of_nonneg_left (hm v hv) (pow_nonneg ht0.le 3)
  have hcontr := mul_lt_mul_of_pos_left ht' (pow_pos ht0 2)
  have hpos := mul_pos ha ht0
  have hfact : (α+c)*(t.choose 3 : ℝ)*6 = (α+c)*((t:ℝ)*(t-1)*(t-2)) := by rw [mul_assoc,choose3 t ht]
  nlinarith only [hfact,hD,hmul,hcontr,hpos]
end OMA.LB

open OMA.LB

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_13567.main) := by
  intro h
  choose w hw hm using fun n : ℕ => maxP (top n)
  let L := fun n => 6*P (top n) (w n)
  let α := sInf (Set.range L)
  have hb : BddBelow (Set.range L) := ⟨0, by rintro _ ⟨n,rfl⟩; exact mul_nonneg (by norm_num) (P_nonneg _ _ (hw n).1)⟩
  have hl (n : ℕ) : α ≤ L n := csInf_le hb ⟨n,rfl⟩
  have ha : 0 ≤ α := le_csInf (Set.range_nonempty L) (by rintro _ ⟨n,rfl⟩; exact mul_nonneg (by norm_num) (P_nonneg _ _ (hw n).1))
  have ha' : α < 4/9 := (hl 0).trans_lt (by have hh := (top_opt 0 _ (hw 0) (hm 0)).1; dsimp [L]; linarith)
  obtain ⟨c,hc,hJ⟩ := h.2 α ha ha'
  have hex : ∃ n, L n < α+c := by
    by_contra! hn
    have hh : α+c ≤ α := le_csInf (Set.range_nonempty L) (by rintro _ ⟨n,rfl⟩; exact hn n)
    linarith
  obtain ⟨n,hn⟩ := hex
  obtain ⟨v,hv,hv'⟩ := next_lt n _ (hw (n+1)) (hm (n+1))
  have hs : L (n+1) < L n := by
    have hp := hv'.trans_le (hm n v hv)
    dsimp [L]
    linarith
  exact gap (top n) (w n) (hw n) (hm n) ha hc ((hl (n+1)).trans_lt hs) hn hJ
