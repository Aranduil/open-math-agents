import FormalConjectures.OpenQuantumProblems.«13»
import Mathlib

/-! 有限算术算法。把实变量逐个消去，用导数符号分割区间，
   在端点用降次代换判定符号。算法的数据只有整数、表达式、列表与符号。
   实数只出现在正确性证明中。 -/
namespace MUBCalc
open Set Filter Topology SignType

inductive Term (ι : Type)
  | lit (n : ℤ)
  | var (i : ι)
  | add (p q : Term ι)
  | mul (p q : Term ι)
  deriving DecidableEq

variable {ι : Type}

def val (e : ι → ℝ) : Term ι → ℝ
  | .lit n => n
  | .var i => e i
  | .add p q => val e p + val e q
  | .mul p q => val e p * val e q

def intval : Term ι → ℤ
  | .lit n => n
  | .var _ => 0
  | .add p q => intval p + intval q
  | .mul p q => intval p * intval q

theorem intval_ok (p : Term ι) : (intval p : ℝ) = val (fun _ => 0) p := by
  induction p <;> simp [intval, val, *]

inductive Form (ι : Type)
  | atom (p : Term ι) (s : SignType)
  | yes
  | conj (a b : Form ι)
  | neg (a : Form ι)

def readForm (r : Term ι → SignType) : Form ι → Bool
  | .atom p s => decide (r p = s)
  | .yes => true
  | .conj a b => readForm r a && readForm r b
  | .neg a => !readForm r a

structure Cert (ι : Type) (P : (ι → ℝ) → Prop) where
  code : Form ι
  spec (e : ι → ℝ) : readForm (fun p => sign (val e p)) code = true ↔ P e

namespace Cert
variable {P Q : (ι → ℝ) → Prop}

def conv (a : Cert ι P) (h : ∀ e, P e ↔ Q e) : Cert ι Q :=
  ⟨a.code, fun e => (a.spec e).trans (h e)⟩

def yes : Cert ι (fun _ => True) := ⟨.yes, fun _ => by simp [readForm]⟩

def test (p : Term ι) (s : SignType) : Cert ι (fun e => sign (val e p) = s) :=
  ⟨.atom p s, fun e => by simp [readForm]⟩

def neg (a : Cert ι P) : Cert ι (fun e => ¬ P e) :=
  ⟨.neg a.code, fun e => by simp [readForm, ← a.spec e]⟩

def both (a : Cert ι P) (b : Cert ι Q) : Cert ι (fun e => P e ∧ Q e) :=
  ⟨.conj a.code b.code, fun e => by simp [readForm, a.spec e, b.spec e]⟩

def alt (a : Cert ι P) (b : Cert ι Q) : Cert ι (fun e => P e ∨ Q e) :=
  (a.neg.both b.neg).neg.conv fun _ => by tauto

def fixed (A : Prop) [Decidable A] : Cert ι (fun _ => A) :=
  if h : A then yes.conv (fun _ => by simp [h])
  else yes.neg.conv (fun _ => by simp [h])

def someOf {α : Type} (l : List α) {R : α → (ι → ℝ) → Prop}
    (f : ∀ x, x ∈ l → Cert ι (R x)) : Cert ι (fun e => ∃ x ∈ l, R x e) := by
  induction l with
  | nil => exact yes.neg.conv (fun _ => by simp)
  | cons x xs ih =>
    exact ((f x (by simp)).alt (ih (fun y hy => f y (by simp [hy])))).conv
      (fun e => by simp)

def allOf {α : Type} (l : List α) {R : α → (ι → ℝ) → Prop}
    (f : ∀ x, x ∈ l → Cert ι (R x)) : Cert ι (fun e => ∀ x ∈ l, R x e) :=
  (someOf l (R := fun x e => ¬ R x e) fun x h => (f x h).neg).neg.conv
    fun _ => by simp

end Cert

abbrev U (ι : Type) := List (Term ι)

def ev (e : ι → ℝ) (x : ℝ) : U ι → ℝ
  | [] => 0
  | a :: p => val e a + x * ev e x p

def plus : U ι → U ι → U ι
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => .add a b :: plus p q

def times (a : Term ι) (p : U ι) := p.map (Term.mul a)

def prod (q : U ι) : U ι → U ι
  | [] => []
  | a :: p => plus (times a q) (.lit 0 :: prod q p)

def diffAux : ℕ → U ι → U ι
  | _, [] => []
  | n, a :: p => .mul (.lit n) a :: diffAux (n+1) p

def diff (p : U ι) := diffAux 1 p.tail

variable (e : ι → ℝ) (x : ℝ)

theorem ev_plus (p q : U ι) : ev e x (plus p q) = ev e x p + ev e x q := by
  induction p generalizing q with
  | nil => simp [ev, plus]
  | cons a p ih =>
    cases q <;> simp [ev, plus, val, ih]
    ring

theorem len_plus (p q : U ι) : (plus p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons a p ih => cases q <;> simp [plus, ih]

theorem ev_times (a : Term ι) (p : U ι) : ev e x (times a p) = val e a * ev e x p := by
  induction p <;> simp_all [times, ev, val]
  ring

theorem ev_prod (p q : U ι) : ev e x (prod q p) = ev e x p * ev e x q := by
  induction p <;> simp [prod, ev_plus, ev_times, ev, val, *]
  ring

theorem ev_append (p q : U ι) :
    ev e x (p ++ q) = ev e x p + x ^ p.length * ev e x q := by
  induction p <;> simp [ev, *, pow_succ]
  ring

theorem ev_zeros (n : ℕ) : ev e x (List.replicate n (.lit 0)) = 0 := by
  induction n <;> simp [List.replicate_succ, ev, val, *]

theorem len_aux (n : ℕ) (p : U ι) : (diffAux n p).length = p.length := by
  induction p generalizing n <;> simp [diffAux, *]

theorem len_diff (p : U ι) : (diff p).length = p.length - 1 := by
  simp [diff, len_aux]

theorem aux_ev (n : ℕ) (p : U ι) :
    ev e x (diffAux n p) = n * ev e x p + x * ev e x (diff p) := by
  induction p generalizing n with
  | nil => simp [ev, diffAux, diff]
  | cons a p ih =>
    have h : diff (a :: p) = diffAux 1 p := rfl
    rw [h, diffAux, ev, ev, ih (n+1), ih 1]
    simp [val]
    ring

theorem hasDer (p : U ι) : HasDerivAt (fun z => ev e z p) (ev e x (diff p)) x := by
  induction p with
  | nil => simpa [ev, diff, diffAux] using (hasDerivAt_const x (0 : ℝ))
  | cons a p ih =>
    have h : diff (a :: p) = diffAux 1 p := rfl
    rw [h, aux_ev]
    simpa [ev] using (((hasDerivAt_id' x).mul ih).const_add (val e a))

theorem cont (p : U ι) : Continuous (fun z => ev e z p) :=
  continuous_iff_continuousAt.mpr fun y => (hasDer e y p).continuousAt

def active (p : U ι) := ∃ a ∈ p, val e a ≠ 0

theorem inactive (p : U ι) (h : ¬ active e p) : ev e x p = 0 := by
  simp [active] at h
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp at h
    simp [ev, h.1, ih h.2]

theorem active_aux (p : U ι) (a : Term ι) (ha : val e a ≠ 0) (n : ℕ) (hn : 0 < n) :
    active e (diffAux n (p ++ [a])) := by
  induction p generalizing n with
  | nil =>
    exact ⟨.mul (.lit n) a, by simp [diffAux], by simp [val, hn.ne', ha]⟩
  | cons b p ih =>
    obtain ⟨c, hc, h⟩ := ih (n+1) (by omega)
    exact ⟨c, by simp [diffAux, hc], h⟩

/-- 若 q + b X^m 在 x 处为零，n ≥ m，则
    b(p + a X^n) 在 x 处的值等于 bp - a X^(n-m) q 在 x 处的值。
    保留 b 的符号即可消去最高次项，无需除法。 -/
def remStep (p q : U ι) (a b : Term ι) :=
  plus (times b p) (List.replicate (p.length - q.length) (.lit 0) ++
      times (.mul (.lit (-1)) a) q)

theorem len_remStep (p q : U ι) (a b : Term ι) (h : q.length ≤ p.length) :
    (remStep p q a b).length = p.length := by
  simp [remStep, len_plus, times]
  omega

theorem ev_remStep (p q : U ι) (a b : Term ι) (h : q.length ≤ p.length)
    (hz : ev e x (q ++ [b]) = 0) :
    ev e x (remStep p q a b) = val e b * ev e x (p ++ [a]) := by
  simp only [remStep, ev_plus, ev_times, ev_append, ev_zeros, List.length_replicate]
  simp [ev_append, ev] at hz
  have hp : x ^ p.length = x ^ (p.length - q.length) * x ^ q.length := by
    rw [← pow_add, Nat.sub_add_cancel h]
  simp [ev, val, hp]
  linear_combination - (x ^ (p.length - q.length) * val e a) * hz

variable [DecidableEq ι]

def extract (i : ι) : Term ι → U ι
  | .lit n => [.lit n]
  | .var j => if j = i then [.lit 0, .lit 1] else [.var j]
  | .add p q => plus (extract i p) (extract i q)
  | .mul p q => prod (extract i q) (extract i p)

theorem ev_extract (i : ι) (p : Term ι) :
    ev e x (extract i p) = val (Function.update e i x) p := by
  induction p with
  | var j => by_cases h : j = i <;> simp [h, extract, ev, val, Function.update]
  | _ => simp [extract, ev, val, ev_plus, ev_prod, *]

/- 导数符号固定的区间及其闭包。 -/
abbrev Row (ι : Type) := U ι → SignType

noncomputable def row (p : U ι) := sign (ev e x p)

def box := Icc (-1 : ℝ) 1

def fits (w : Bool) (qs : List (U ι)) (s r : Row ι) :=
  ∀ q ∈ qs, r q = s q ∨ w = true ∧ r q = 0

instance (w : Bool) (qs : List (U ι)) (s r : Row ι) : Decidable (fits w qs s r) := by
  unfold fits
  infer_instance

def cell (w : Bool) (qs : List (U ι)) (s : Row ι) : Set ℝ :=
  {z | z ∈ box ∧ fits w qs s (row e z)}

def edge (qs : List (U ι)) :=
  x = -1 ∨ x = 1 ∨ ∃ q ∈ qs, active e q ∧ ev e x q = 0

def stable (qs : List (U ι)) := ∀ q ∈ qs, diff q ∈ qs ∨ diff q = []

theorem step_sign {a b c : ℝ} (h : sign (b-a) = sign (c-b))
    (he : sign a = sign c ∨ a = 0 ∨ c = 0) (ha : a = 0 → c = 0)
    : sign b = sign a := by
  rcases lt_trichotomy (b-a) 0 with h₁|h₁|h₁
  · have h₂ := sign_eq_neg_one_iff.mp (h.symm.trans (sign_neg h₁))
    by_cases hb : b < 0
    · have hc : c < 0 := by linarith
      rw [sign_neg hb]
      rcases he with h'|h'|h'
      · exact (h'.trans (sign_neg hc)).symm
      · exact (hc.ne (ha h')).elim
      · exfalso; linarith
    · have h' : 0 < a := by linarith
      rcases he with he|he|he
      · have hc := sign_eq_one_iff.mp (he.symm.trans (sign_pos h'))
        rw [sign_pos h', sign_pos (show 0 < b by linarith)]
      · exfalso; linarith
      · rw [sign_pos h', sign_pos (show 0 < b by linarith)]
  · rw [sub_eq_zero.mp h₁]
  · have h₂ := sign_eq_one_iff.mp (h.symm.trans (sign_pos h₁))
    by_cases hb : 0 < b
    · have hc : 0 < c := by linarith
      rw [sign_pos hb]
      rcases he with h'|h'|h'
      · exact (h'.trans (sign_pos hc)).symm
      · exact (hc.ne' (ha h')).elim
      · exact (hc.ne' h').elim
    · have h' : a < 0 := by linarith
      rcases he with he|he|he
      · have hc := sign_eq_neg_one_iff.mp (he.symm.trans (sign_neg h'))
        rw [sign_neg h', sign_neg (show b < 0 by linarith)]
      · exfalso; linarith
      · rw [sign_neg h', sign_neg (show b < 0 by linarith)]

omit [DecidableEq ι] in
theorem jump (p : U ι) {a b : ℝ} (h : a < b) :
    ∃ z ∈ Ioo a b, sign (ev e b p - ev e a p) = row e z (diff p) := by
  obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope _ (fun t => ev e t (diff p))
    h (cont e p).continuousOn (fun t _ => hasDer e t p)
  refine ⟨z, hz, ?_⟩
  have hh := (eq_div_iff (sub_pos.mpr h).ne').mp hz'
  change ev e z (diff p) * (b-a) = ev e b p - ev e a p at hh
  rw [← hh, sign_mul, sign_pos (sub_pos.mpr h), mul_one]
  rfl

theorem jump_pair (p : U ι) {a b c : ℝ} {t : SignType} (h : b ∈ uIoo a c)
    (hs : ∀ z ∈ uIoo a c, row e z (diff p) = t) :
    sign (ev e b p - ev e a p) = sign (ev e c p - ev e b p) := by
  rcases le_total a c with hac|hac
  · rw [uIoo_of_le hac] at h hs
    obtain ⟨u, hu, hu'⟩ := jump e p h.1
    obtain ⟨v, hv, hv'⟩ := jump e p h.2
    rw [hu', hv', hs u ⟨hu.1, hu.2.trans h.2⟩, hs v ⟨h.1.trans hv.1, hv.2⟩]
  · rw [uIoo_of_ge hac] at h hs
    obtain ⟨u, hu, hu'⟩ := jump e p h.1
    obtain ⟨v, hv, hv'⟩ := jump e p h.2
    rw [← neg_sub (ev e a p), ← neg_sub (ev e b p) (ev e c p), Left.sign_neg, Left.sign_neg,
      hu', hv', hs u ⟨hu.1, hu.2.trans h.2⟩, hs v ⟨h.1.trans hv.1, hv.2⟩]

variable {e x} {qs : List (U ι)} {s : Row ι} {y : ℝ}

omit [DecidableEq ι] in
theorem weaken (hx : x ∈ cell e false qs s) : x ∈ cell e true qs s :=
  ⟨hx.1, fun q hq => .inl ((hx.2 q hq).resolve_right (by simp))⟩

/-- 每个导数在两点之间符号固定时，用中值定理逐阶恢复原多项式的符号。
    允许第二个端点处的严格不等式退化为等式。 -/
theorem segment_cell (hd : stable qs) (hx : x ∈ cell e false qs s)
    (hy : y ∈ cell e true qs s) : uIoo x y ⊆ cell e false qs s := by
  have aux (n : ℕ) (q : U ι) (hq : q ∈ qs) (hn : q.length ≤ n) :
      ∀ z ∈ uIoo x y, row e z q = s q := by
    induction n generalizing q with
    | zero =>
      have hz : q = [] := List.length_eq_zero_iff.mp (by omega)
      subst q
      exact fun _ _ => (hx.2 [] hq).resolve_right (by simp)
    | succ n ih =>
      have hder : ∃ t, ∀ z ∈ uIoo x y, row e z (diff q) = t := by
        rcases hd q hq with h|h
        · exact ⟨_, ih _ h (by rw [len_diff]; omega)⟩
        · exact ⟨0, fun z _ => by simp [h, row, ev]⟩
      obtain ⟨t, ht⟩ := hder
      intro z hz
      have hxq : row e x q = s q := (hx.2 q hq).resolve_right (by simp)
      have hyq : sign (ev e x q) = sign (ev e y q) ∨ ev e y q = 0 := by
        rcases hy.2 q hq with h|h
        · exact .inl (hxq.trans h.symm)
        · exact .inr (sign_eq_zero_iff.mp h.2)
      refine Eq.trans (step_sign (jump_pair e q hz ht) ?_ ?_) hxq
      · tauto
      · intro h
        rcases hyq with h'|h'
        · exact sign_eq_zero_iff.mp (h'.symm.trans (sign_eq_zero_iff.mpr h))
        · exact h'
  intro z hz
  exact ⟨uIcc_subset_Icc hx.1 hy.1 (uIoo_subset_uIcc_self hz),
    fun q hq => .inl (aux _ q hq le_rfl z hz)⟩

omit [DecidableEq ι] in
theorem weak_closed (e : ι → ℝ) (qs : List (U ι)) (s : Row ι) :
    IsClosed (cell e true qs s) := by
  simp only [cell, fits, ofPred_and, ofPred_forall]
  refine isClosed_Icc.inter (isClosed_iInter fun q => isClosed_iInter fun _ => ?_)
  change IsClosed {z | sign (ev e z q) = s q ∨ True ∧ sign (ev e z q) = 0}
  rcases s q with _|_|_
  · simpa [SignType.zero_eq_zero] using isClosed_eq (cont e q) (continuous_const (y := (0 : ℝ)))
  · simp only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff, sign_eq_zero_iff,
      true_and, ← le_iff_lt_or_eq]
    exact isClosed_le (cont e q) continuous_const
  · simp only [SignType.pos_eq_one, sign_eq_one_iff, sign_eq_zero_iff, true_and,
      @eq_comm ℝ _ 0, ← le_iff_lt_or_eq]
    exact isClosed_le continuous_const (cont e q)

omit [DecidableEq ι] in
theorem same_near (p : U ι) (h : ev e x p ≠ 0) :
    ∀ᶠ z in 𝓝 x, row e z p = row e x p := by
  rcases h.lt_or_gt with h|h
  · filter_upwards [(cont e p).continuousAt.eventually (gt_mem_nhds h)] with z hz
    exact (sign_neg hz).trans (sign_neg h).symm
  · filter_upwards [(cont e p).continuousAt.eventually (lt_mem_nhds h)] with z hz
    exact (sign_pos hz).trans (sign_pos h).symm

theorem near_cell {w} (hx : x ∈ cell e w qs s) (h : ¬ edge e x qs) :
    ∀ᶠ z in 𝓝 x, z ∈ cell e w qs s := by
  have hx' : x ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx.1.1 (fun he => h (.inl he.symm)),
      lt_of_le_of_ne hx.1.2 (fun he => h (.inr (.inl he)))⟩
  have hh : ∀ᶠ z in 𝓝 x, ∀ q ∈ qs.toFinset, row e z q = row e x q := by
    refine (qs.toFinset.eventually_all).mpr fun q hq => ?_
    have hq' := List.mem_toFinset.mp hq
    by_cases ha : active e q
    · have hn : ev e x q ≠ 0 := fun he => h (.inr (.inr ⟨q,hq',ha,he⟩))
      exact same_near q hn
    · exact Eventually.of_forall fun z => by simp [row, inactive e z q ha, inactive e x q ha]
  filter_upwards [hh, Ioo_mem_nhds hx'.1 hx'.2] with z hz hz'
  exact ⟨Ioo_subset_Icc_self hz', fun q hq => by rw [hz q (List.mem_toFinset.mpr hq)]; exact hx.2 q hq⟩

def hit (e : ι → ℝ) (w : Bool) (qs : List (U ι)) (s : Row ι) (p : U ι) (t : SignType) :=
  ∃ z ∈ cell e w qs s, edge e z qs ∧ row e z p = t

def realizes (e : ι → ℝ) (qs : List (U ι)) (s : Row ι) (p : U ι) (t : SignType) :=
  ∃ z ∈ cell e false qs s, row e z p = t

variable {p : U ι} {t : SignType}

theorem lift_hit (hd : stable qs) (hx : (cell e false qs s).Nonempty)
    (ht : t ≠ 0) (h : hit e true qs s p t) : realizes e qs s p t := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy,_,he⟩ := h
  by_cases hxy : x = y
  · subst y; exact ⟨_,hx,he⟩
  have hcl : y ∈ closure (cell e false qs s) :=
    closure_mono (segment_cell hd hx hy) (by rw [closure_uIoo hxy]; exact right_mem_uIcc)
  have hn : ev e y p ≠ 0 := sign_ne_zero.mp (he ▸ ht : row e y p ≠ 0)
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hcl _ (same_near p hn)
  exact ⟨z,hz',hz.trans he⟩

theorem strict_hit (hp : diff p ∈ qs) (ha : active e (diff p))
    (ht : t ≠ 0) (h : realizes e qs s p t) : hit e true qs s p t := by
  obtain ⟨x,hx,he⟩ := h
  have hx' := weaken hx
  have hc : IsCompact (cell e true qs s) :=
    isCompact_Icc.of_isClosed_subset (weak_closed e qs s) (fun _ hz => hz.1)
  have hd {y} (hy : y ∈ cell e true qs s)
      (hm : IsExtrOn (fun z => ev e z p) (cell e true qs s) y) : edge e y qs := by
    by_contra hn
    have hh : IsLocalExtr (fun z => ev e z p) y :=
      hm.elim (fun h => .inl ((near_cell hy hn).mono fun _ h' => h h'))
        (fun h => .inr ((near_cell hy hn).mono fun _ h' => h h'))
    exact hn (.inr (.inr ⟨_,hp,ha,hh.hasDerivAt_eq_zero (hasDer e y p)⟩))
  subst t
  rcases lt_trichotomy (ev e x p) 0 with h|h|h
  · obtain ⟨y,hy,hm⟩ := hc.exists_isMinOn ⟨x,hx'⟩ (cont e p).continuousOn
    exact ⟨y,hy,hd hy (.inl hm),(sign_neg ((hm hx').trans_lt h)).trans (sign_neg h).symm⟩
  · exact (ht (sign_eq_zero_iff.mpr h)).elim
  · obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn ⟨x,hx'⟩ (cont e p).continuousOn
    exact ⟨y,hy,hd hy (.inr hm),(sign_pos (h.trans_le (hm hx'))).trans (sign_pos h).symm⟩

theorem crossing (hd : stable qs) (h₁ : realizes e qs s p (-1)) (h₂ : realizes e qs s p 1) :
    realizes e qs s p 0 := by
  obtain ⟨a,ha,ha'⟩ := h₁
  obtain ⟨b,hb,hb'⟩ := h₂
  have hz := mem_uIcc_of_le (sign_eq_neg_one_iff.mp ha').le (sign_eq_one_iff.mp hb').le
  obtain ⟨z,hz',he⟩ := intermediate_value_uIcc (a := a) (b := b)
    (cont e p).continuousOn hz
  refine ⟨z, ?_, sign_eq_zero_iff.mpr he⟩
  have hza : z ≠ a := fun h => (sign_eq_neg_one_iff.mp ha').ne (h ▸ he)
  have hzb : z ≠ b := fun h => (sign_eq_one_iff.mp hb').ne' (h ▸ he)
  apply segment_cell hd ha (weaken hb)
  rcases mem_uIcc.mp hz' with h|h
  · exact mem_uIoo_of_lt (lt_of_le_of_ne h.1 hza.symm) (lt_of_le_of_ne h.2 hzb)
  · exact mem_uIoo_of_gt (lt_of_le_of_ne h.1 hzb.symm) (lt_of_le_of_ne h.2 hza)

theorem zero_hit (hp : diff p ∈ qs) (ha : active e (diff p))
    (h : realizes e qs s p 0) :
    hit e false qs s p 0 ∨ hit e true qs s p (-1) ∧ hit e true qs s p 1 := by
  obtain ⟨x,hx,he⟩ := h
  by_cases hb : edge e x qs
  · exact .inl ⟨x,hx,hb,he⟩
  have hz := sign_eq_zero_iff.mp he
  have hn : ev e x (diff p) ≠ 0 := fun h' => hb (.inr (.inr ⟨_,hp,ha,h'⟩))
  right
  constructor
  · apply strict_hit hp ha (by decide)
    by_contra h'
    have hmin : IsLocalMin (fun z => ev e z p) x := by
      filter_upwards [near_cell hx hb] with z hz'
      change ev e x p ≤ ev e z p
      rw [hz]
      exact le_of_not_gt fun hlt => h' ⟨z,hz',sign_neg hlt⟩
    exact hn (hmin.hasDerivAt_eq_zero (hasDer e x p))
  · apply strict_hit hp ha (by decide)
    by_contra h'
    have hmax : IsLocalMax (fun z => ev e z p) x := by
      filter_upwards [near_cell hx hb] with z hz'
      change ev e z p ≤ ev e x p
      rw [hz]
      exact le_of_not_gt fun hlt => h' ⟨z,hz',sign_pos hlt⟩
    exact hn (hmax.hasDerivAt_eq_zero (hasDer e x p))

/- 有限符号表。每个表项给出系数上的布尔公式。 -/
def signs : List SignType := [0, -1, 1]

theorem in_signs (t : SignType) : t ∈ signs := by cases t <;> decide

def rows : List (U ι) → List (Row ι)
  | [] => [fun _ => 0]
  | q :: qs => (rows qs).flatMap fun r => signs.map fun t => Function.update r q t

theorem rows_cover (qs : List (U ι)) (r : Row ι) :
    ∃ s ∈ rows qs, ∀ q ∈ qs, r q = s q := by
  induction qs with
  | nil => exact ⟨_, List.mem_singleton_self _, by simp⟩
  | cons q qs ih =>
    obtain ⟨s,hs,he⟩ := ih
    refine ⟨Function.update s q (r q), List.mem_flatMap.mpr
      ⟨s,hs,List.mem_map.mpr ⟨_,in_signs _,rfl⟩⟩, ?_⟩
    intro u hu
    by_cases h : u = q
    · simp [h]
    · rw [Function.update_of_ne h, he u ((List.mem_cons.mp hu).resolve_left h)]

abbrev Table (ps : List (U ι)) :=
  ∀ s : Row ι, Cert ι (fun e => (cell e false ps s).Nonempty)

def ask (ps : List (U ι)) (tab : Table ps) (P : Row ι → Prop) [DecidablePred P]
    (hl : ∀ r s : Row ι, (∀ q ∈ ps, r q = s q) → (P r ↔ P s)) :
    Cert ι (fun e => ∃ z ∈ box, P (row e z)) := by
  let c := Cert.someOf (rows ps) (ι := ι)
    (R := fun r e => P r ∧ (cell e false ps r).Nonempty)
    fun r _ => (Cert.fixed (P r)).both (tab r)
  apply c.conv
  intro e
  constructor
  · rintro ⟨r,_,hr,z,hz⟩
    exact ⟨z,hz.1,(hl _ r (fun q hq => (hz.2 q hq).resolve_right (by simp))).mpr hr⟩
  · rintro ⟨z,hz,h⟩
    obtain ⟨r,hr,he⟩ := rows_cover ps (row e z)
    exact ⟨r,hr,(hl _ _ he).mp h,z,hz,fun q hq => .inl (he q hq)⟩

def atInt (n : ℤ) : U ι → Term ι
  | [] => .lit 0
  | a :: q => .add a (.mul (.lit n) (atInt n q))

omit [DecidableEq ι] in
theorem ev_int (e : ι → ℝ) (n : ℤ) (p : U ι) :
    val e (atInt n p) = ev e n p := by
  induction p <;> simp [atInt, val, ev, *]

def endpoint (n : ℤ) (hn : (n : ℝ) ∈ box) (w : Bool) (qs : List (U ι))
    (s : Row ι) (p : U ι) (t : SignType) :
    Cert ι (fun e => (n : ℝ) ∈ cell e w qs s ∧ row e n p = t) := by
  let c := Cert.allOf qs (ι := ι)
    (R := fun q e => row e n q = s q ∨ w = true ∧ row e n q = 0)
    fun q _ => ((Cert.test (atInt n q) (s q)).alt
      ((Cert.fixed (w = true)).both (Cert.test (atInt n q) 0))).conv
        (fun e => by simp only [ev_int, row])
  exact (c.both (Cert.test (atInt n p) t)).conv fun e => by
    simp only [cell, mem_ofPred_eq, hn, true_and, fits, row, ev_int]

abbrev Smaller (qs : List (U ι)) (n : ℕ) :=
  ∀ extra : List (U ι), (∀ q ∈ extra, q.length < n) → Table (extra ++ qs)

omit [DecidableEq ι] in
theorem fits_congr {w : Bool} {r r' : Row ι} (he : ∀ q ∈ qs, r q = r' q) :
    fits w qs s r ↔ fits w qs s r' := by
  unfold fits
  exact forall_congr' fun q => forall_congr' fun hq => by rw [he q hq]

def rootQuery (w : Bool) (qs : List (U ι)) (s : Row ι) (q r : U ι) (t : SignType)
    (ps : List (U ι)) (tab : Table ps) (hq : q ∈ ps) (hr : r ∈ ps) (hqs : qs ⊆ ps) :
    Cert ι (fun e => ∃ z ∈ cell e w qs s, ev e z q = 0 ∧ row e z r = t) := by
  let c := ask ps tab (fun a => fits w qs s a ∧ a q = 0 ∧ a r = t) (by
    intro a b he
    rw [he q hq, he r hr, fits_congr (r := a) (r' := b) (fun _ h => he _ (hqs h))])
  apply c.conv
  intro e
  simp only [cell, mem_ofPred_eq, row, sign_eq_zero_iff, and_assoc]

omit [DecidableEq ι] in
theorem step_iff (e : ι → ℝ) (z : ℝ) (p q : U ι) (a b : Term ι)
    (h : q.length ≤ p.length) (hz : ev e z (q ++ [b]) = 0)
    {v t : SignType} (hv : sign (val e b) = v) (hv' : v ≠ 0) :
    row e z (remStep p q a b) = v * t ↔ row e z (p ++ [a]) = t := by
  unfold row
  rw [ev_remStep e z p q a b h hz, sign_mul, hv]
  cases v <;> simp_all

def rootCheck (w : Bool) (qs : List (U ι)) (s : Row ι) (p : U ι) (a : Term ι)
    (t : SignType) (recur : Smaller qs (p.length+1)) (q : U ι)
    (hlen : q.length ≤ p.length+1) (hok : q ∈ qs ∨ q.length < p.length+1) :
    Cert ι (fun e => active e q ∧ ∃ z ∈ cell e w qs s,
      ev e z q = 0 ∧ row e z (p ++ [a]) = t) := by
  induction q using List.reverseRecOn with
  | nil => exact Cert.yes.neg.conv (fun e => by simp [active])
  | append_singleton q b ih =>
    have hq : q.length ≤ p.length := by simpa using hlen
    let r := remStep p q a b
    have hr : r.length < p.length+1 := by unfold r; rw [len_remStep p q a b hq]; omega
    let sub := ih (by omega) (.inr (by omega))
    let test (v : SignType) : Cert ι (fun e => ∃ z ∈ cell e w qs s,
        ev e z (q ++ [b]) = 0 ∧ row e z r = v * t) := by
      by_cases h : q ++ [b] ∈ qs
      · exact rootQuery w qs s _ _ _ _ (recur [r] (by simp; omega))
          (by simp [h]) (by simp) (by simp)
      · have hlt := hok.resolve_left h
        exact rootQuery w qs s _ _ _ _ (recur [r,q ++ [b]] (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro u (rfl|rfl) <;> assumption))
          (by simp) (by simp) (by simp)
    let c := Cert.someOf signs (ι := ι)
      (R := fun v e => sign (val e b) = v ∧ v ≠ 0 ∧ ∃ z ∈ cell e w qs s,
        ev e z (q ++ [b]) = 0 ∧ row e z r = v * t)
      fun v _ => (Cert.test b v).both ((Cert.fixed (v ≠ 0)).both (test v))
    apply (((Cert.test b 0).both sub).alt c).conv
    intro e
    constructor
    · rintro (⟨hb,⟨d,hd,hne⟩,z,hz,he,ht⟩ | ⟨v,_,hv,hv',z,hz,he,ht⟩)
      · exact ⟨⟨_,List.mem_append_left _ hd,hne⟩,z,hz,
          by simp [ev_append, ev, sign_eq_zero_iff.mp hb, he],ht⟩
      · exact ⟨⟨b,by simp,sign_ne_zero.mp (fun he => hv' (hv.symm.trans he))⟩,z,hz,he,
          (step_iff e z p q a b hq he hv hv').mp ht⟩
    · rintro ⟨⟨d,hd,hne⟩,z,hz,he,ht⟩
      by_cases hb : sign (val e b) = 0
      · have he' : val e b = 0 := sign_eq_zero_iff.mp hb
        have hd' : d ∈ q := by
          simpa [show d ≠ b from fun h => hne (h.symm ▸ he')] using hd
        exact .inl ⟨hb,⟨d,hd',hne⟩,z,hz,by simpa [ev_append, ev, he'] using he,ht⟩
      · exact .inr ⟨_,in_signs _,rfl,hb,z,hz,he,(step_iff e z p q a b hq he rfl hb).mpr ht⟩

def edgeCheck (w : Bool) (qs : List (U ι)) (s : Row ι) (p : U ι) (a : Term ι)
    (t : SignType) (recur : Smaller qs (p.length+1))
    (hlen : ∀ q ∈ qs, q.length ≤ p.length+1) :
    Cert ι (fun e => hit e w qs s (p ++ [a]) t) := by
  let c := Cert.someOf qs (ι := ι)
    (R := fun q e => active e q ∧ ∃ z ∈ cell e w qs s,
      ev e z q = 0 ∧ row e z (p ++ [a]) = t)
    (fun q hq => rootCheck w qs s p a t recur q (hlen q hq) (.inl hq))
  let l := endpoint (-1) (by norm_num [box]) w qs s (p ++ [a]) t
  let r := endpoint 1 (by norm_num [box]) w qs s (p ++ [a]) t
  apply (l.alt (r.alt c)).conv
  intro e
  simp only [Int.cast_neg, Int.cast_one]
  constructor
  · rintro (⟨hm,ht⟩|⟨hm,ht⟩|⟨q,hq,ha,z,hm,hz,ht⟩)
    · exact ⟨_,hm,.inl rfl,ht⟩
    · exact ⟨_,hm,.inr (.inl rfl),ht⟩
    · exact ⟨_,hm,.inr (.inr ⟨_,hq,ha,hz⟩),ht⟩
  · rintro ⟨z,hm,(rfl|rfl|⟨q,hq,ha,hz⟩),ht⟩
    · exact .inl ⟨hm,ht⟩
    · exact .inr (.inl ⟨hm,ht⟩)
    · exact .inr (.inr ⟨_,hq,ha,_,hm,hz,ht⟩)

def liftCheck (qs : List (U ι)) (s : Row ι) (p : U ι) (a : Term ι)
    (t : SignType) (recur : Smaller qs (p.length+1))
    (hlen : ∀ q ∈ qs, q.length ≤ p.length+1) (hd : stable qs)
    (hp : diff (p ++ [a]) ∈ qs) (hne : p ≠ []) :
    Cert ι (fun e => val e a ≠ 0 ∧ realizes e qs s (p ++ [a]) t) := by
  let test := fun w v => edgeCheck w qs s p a v recur hlen
  let base := recur [] (by simp) s
  have ha (e : ι → ℝ) (h : sign (val e a) ≠ 0) : active e (diff (p ++ [a])) := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons b p => exact active_aux e p a (sign_ne_zero.mp h) 1 (by decide)
  by_cases ht : t = 0
  · subst t
    apply ((Cert.test a 0).neg.both (base.both ((test false 0).alt
      ((test true (-1)).both (test true 1))))).conv
    intro e
    constructor
    · rintro ⟨h,hx,h'|⟨h₁,h₂⟩⟩
      · obtain ⟨z,hz,_,hz'⟩ := h'
        exact ⟨sign_ne_zero.mp h,_,hz,hz'⟩
      · exact ⟨sign_ne_zero.mp h,crossing hd (lift_hit hd hx (by decide) h₁)
          (lift_hit hd hx (by decide) h₂)⟩
    · rintro ⟨h,hz⟩
      have h' := sign_ne_zero.mpr h
      exact ⟨h',by obtain ⟨z,hz,_⟩ := hz; exact ⟨z,hz⟩,zero_hit hp (ha e h') hz⟩
  · apply ((Cert.test a 0).neg.both (base.both (test true t))).conv
    intro e
    constructor
    · rintro ⟨h,hx,h'⟩
      exact ⟨sign_ne_zero.mp h,lift_hit hd hx ht h'⟩
    · rintro ⟨h,hz⟩
      have h' := sign_ne_zero.mpr h
      exact ⟨h',by obtain ⟨z,hz,_⟩ := hz; exact ⟨z,hz⟩,strict_hit hp (ha e h') ht hz⟩

def jets : ℕ → U ι → List (U ι)
  | 0, _ => []
  | n+1, q => diff q :: jets n (diff q)

omit [DecidableEq ι] in
theorem jets_len (n : ℕ) (q r : U ι) (h : r ∈ jets n q) : r.length ≤ q.length - 1 := by
  induction n generalizing q with
  | zero => simp [jets] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl|h'
    · exact (len_diff q).le
    · have hh := ih _ h'
      rw [len_diff] at hh
      omega

omit [DecidableEq ι] in
theorem jets_stable (n : ℕ) (q : U ι) (hn : q.length ≤ n+1) : stable (jets n q) := by
  induction n generalizing q with
  | zero => simp [jets, stable]
  | succ n ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl|h
    · cases n with
      | zero =>
        right
        apply List.length_eq_zero_iff.mp
        rw [len_diff, len_diff]
        omega
      | succ n => left; simp [jets]
    · exact (ih (diff q) (by rw [len_diff]; omega) r h).imp_left (List.mem_cons_of_mem _)

def derivatives (ps : List (U ι)) := ps.flatMap (fun q => jets q.length q)

omit [DecidableEq ι] in
theorem mem_d {ps : List (U ι)} (hp : p ∈ ps) (hlen : p ≠ []) :
    diff p ∈ derivatives ps := by
  refine List.mem_flatMap.mpr ⟨p,hp,?_⟩
  cases p with
  | nil => contradiction
  | cons a p => simp [jets]

theorem d_stable (p : U ι) (qs : List (U ι)) : stable (derivatives (p :: qs) ++ qs) := by
  intro r hr
  rcases List.mem_append.mp hr with hr|hr
  · obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp hr
    exact (jets_stable _ q (Nat.le_succ _) r h).imp_left
      fun hh => List.mem_append_left _ (List.mem_flatMap.mpr ⟨q,hq,hh⟩)
  · by_cases h : r = []
    · exact .inr (by simp [h, diff, diffAux])
    · exact .inl (List.mem_append_left _ (mem_d (List.mem_cons_of_mem _ hr) h))

omit [DecidableEq ι] in
theorem cell_cons (e : ι → ℝ) (p : U ι) (qs : List (U ι)) (s : Row ι) :
    (cell e false (p :: qs) s).Nonempty ↔ realizes e qs s p (s p) := by
  simp only [Set.Nonempty, realizes, cell, mem_ofPred_eq, fits,
    List.forall_mem_cons, Bool.false_eq_true, false_and, or_false]
  exact exists_congr fun z => by tauto

def extendTable (qs : List (U ι)) (p : U ι) (a : Term ι)
    (hmax : ∀ q ∈ qs, q.length ≤ p.length+1) (hne : p ≠ [])
    (recur : Smaller qs (p.length+1)) : Table ((p ++ [a]) :: qs) := by
  intro s
  let u := p ++ [a]
  let ds := derivatives (u :: qs)
  let bs := ds ++ qs
  have hl : ∀ q ∈ ds, q.length < p.length+1 := by
    intro q h
    obtain ⟨r,hr,hr'⟩ := List.mem_flatMap.mp h
    have h' := jets_len _ _ _ hr'
    rcases List.mem_cons.mp hr with rfl|h''
    · simp [u] at h'
      omega
    · have := hmax _ h''
      omega
  have hb : ∀ q ∈ bs, q.length ≤ p.length+1 := by
    intro q h
    exact (List.mem_append.mp h).elim (fun h' => (hl _ h').le) (hmax q)
  let nextTab : Smaller bs (p.length+1) := by
    intro l h
    have h' := recur (l ++ ds) (by
      intro q hq
      exact (List.mem_append.mp hq).elim (h q) (hl q))
    exact (List.append_assoc l ds qs) ▸ h'
  have hd : diff u ∈ bs :=
    List.mem_append_left _ (mem_d (p := u) (by simp) (by simp [u]))
  let test := fun r => liftCheck bs r p a (s u) nextTab hb (d_stable u qs) hd hne
  let big := Cert.someOf (rows bs) (ι := ι)
    (R := fun r e => fits false qs s r ∧ val e a ≠ 0 ∧ realizes e bs r u (s u))
    (fun r _ => (Cert.fixed _).both (test r))
  let small := ask _ (recur [p] (by simp)) (fun r => fits false qs s r ∧ r p = s u) (by
    intro r r' h
    rw [h p (by simp), fits_congr (r := r) (r' := r') (fun q hq => h _ (by simp [hq]))])
  apply (((Cert.test a 0).both small).alt big).conv
  intro e
  rw [cell_cons]
  constructor
  · rintro (⟨ha,z,hz,hf,ht⟩|⟨r,_,hr,_,z,hz,ht⟩)
    · refine ⟨z,⟨hz,hf⟩,?_⟩
      show row e z u = s u
      simpa [u, row, ev_append, ev, sign_eq_zero_iff.mp ha] using ht
    · refine ⟨z,⟨hz.1,?_⟩,ht⟩
      intro q hq
      rw [(hz.2 q (List.mem_append_right _ hq)).resolve_right (by simp)]
      exact hr q hq
  · rintro ⟨z,hz,ht⟩
    by_cases ha : val e a = 0
    · exact .inl ⟨sign_eq_zero_iff.mpr ha,z,hz.1,hz.2,
        by simpa [u, row, ev_append, ev, ha] using ht⟩
    · obtain ⟨r,hr,he⟩ := rows_cover bs (row e z)
      exact .inr ⟨r,hr,(fits_congr (fun q hq => he q (List.mem_append_right _ hq))).mp hz.2,
        ha,z,⟨hz.1,fun q hq => .inl (he q hq)⟩,ht⟩

def promote (p : U ι) (qs : List (U ι)) (hmax : ∀ q ∈ qs, q.length ≤ p.length)
    (recur : Smaller qs p.length) : Table (p :: qs) := by
  by_cases hc : p.length ≤ 1
  · intro s
    have he (e : ι → ℝ) (z : ℝ) : val e (atInt 0 p) = ev e z p := by
      rw [ev_int]
      match p with
      | [] => rfl
      | [a] => simp [ev]
      | _ :: _ :: _ => simp at hc
    apply ((recur [] (by simp) s).both (Cert.test (atInt 0 p) (s p))).conv
    intro e
    rw [cell_cons]
    constructor
    · rintro ⟨⟨z,hz⟩,ht⟩
      exact ⟨z,hz,by rw [he e z] at ht; exact ht⟩
    · rintro ⟨z,hz,ht⟩
      exact ⟨⟨z,hz⟩,by rw [he e z]; exact ht⟩
  · induction p using List.reverseRecOn with
    | nil => simp at hc
    | append_singleton p a _ =>
      exact extendTable qs p a (by simpa using hmax) (by intro h; simp [h] at hc)
        (by simpa using recur)

def rankList (ps : List (U ι)) : Multiset ℕ := ↑(ps.map List.length)

theorem rank_lt {ps : List (U ι)} (hp : p ∈ ps) (l : List (U ι))
    (h : ∀ q ∈ l, q.length < p.length) :
    Multiset.IsDershowitzMannaLT (rankList (l ++ ps.erase p)) (rankList ps) := by
  refine ⟨rankList (ps.erase p), rankList l, {p.length}, by simp, ?_, ?_, ?_⟩
  · simp [rankList, add_comm]
  · have hh := (List.perm_cons_erase hp).map (@List.length (Term ι))
    rw [add_comm, Multiset.singleton_add]
    exact Multiset.coe_eq_coe.mpr hh
  · intro y hy
    simp only [rankList, Multiset.mem_coe, List.mem_map] at hy
    obtain ⟨q,hq,rfl⟩ := hy
    exact ⟨_,Multiset.mem_singleton_self _,h q hq⟩

def tableStep (ps : List (U ι)) (recT : ∀ l : List (U ι),
    Multiset.IsDershowitzMannaLT (rankList l) (rankList ps) → Table l) : Table ps := by
  cases h : ps.argmax List.length with
  | none =>
    have h' := List.argmax_eq_none.mp h
    subst ps
    exact fun _ => Cert.yes.conv fun e => iff_of_true trivial
      ⟨0, by norm_num [box], by simp [fits]⟩
  | some p =>
    have hp : p ∈ ps := List.argmax_mem h
    let tab := promote p (ps.erase p)
      (fun _ hq => List.le_of_mem_argmax (List.mem_of_mem_erase hq) h)
      (fun l hl => recT _ (rank_lt hp l hl))
    intro s
    apply (tab s).conv
    intro e
    have eq (q : U ι) : q ∈ p :: ps.erase p ↔ q ∈ ps := (List.perm_cons_erase hp).mem_iff.symm
    simp only [Set.Nonempty, cell, mem_ofPred_eq, fits, eq]

/-- 递归每一步删掉一个最高次数的多项式，加入若干较低次数的
    导数和余式。系数列表长度的多重集按 Dershowitz–Manna 序严格下降。 -/
def project (ps : List (U ι)) : Table ps :=
  (InvImage.wf rankList Multiset.wellFounded_isDershowitzMannaLT).fix tableStep ps

/- 每消去一个变量，就得到一份只含剩余变量的符号公式。 -/
def queries (i : ι) : Form ι → List (U ι)
  | .atom p _ => [extract i p]
  | .yes => []
  | .conj a b => queries i a ++ queries i b
  | .neg a => queries i a

theorem read_local (i : ι) (f : Form ι) (r s : Row ι)
    (h : ∀ q ∈ queries i f, r q = s q) :
    readForm (fun p => r (extract i p)) f = readForm (fun p => s (extract i p)) f := by
  induction f with
  | atom p t => simp [readForm, h _ (by simp [queries] : extract i p ∈ _)]
  | yes => rfl
  | conj a b ha hb =>
    rw [readForm, readForm, ha (fun _ hq => h _ (List.mem_append_left _ hq)),
      hb (fun _ hq => h _ (List.mem_append_right _ hq))]
  | neg a ha => rw [readForm, readForm, ha h]

def holds (e : ι → ℝ) (f : Form ι) := readForm (fun p => sign (val e p)) f = true

def eliminate (i : ι) (f : Form ι) :
    Cert ι (fun e => ∃ x ∈ box, holds (Function.update e i x) f) := by
  let ps := (queries i f).dedup
  let c := ask ps (project ps)
    (fun r => readForm (fun p => r (extract i p)) f = true)
    (fun r s h => by rw [read_local i f r s (fun q hq => h q (by simp [ps, hq]))])
  exact c.conv (fun e => by simp only [holds, row, ev_extract])

def quantify : List ι → Form ι → Form ι
  | [], f => f
  | i :: l, f => (eliminate i (quantify l f)).code

theorem quantify_ok (l : List ι) (f : Form ι) (e : ι → ℝ) :
    holds e (quantify l f) ↔
      ∃ u : ι → ℝ, (∀ j ∈ l, u j ∈ box) ∧ (∀ j ∉ l, u j = e j) ∧ holds u f := by
  induction l generalizing e with
  | nil =>
    constructor
    · exact fun h => ⟨e,by simp,by simp,h⟩
    · rintro ⟨u,_,he,h⟩
      exact (show u = e from funext (fun j => he _ (by simp))) ▸ h
  | cons i l ih =>
    rw [quantify]
    refine ((eliminate i (quantify l f)).spec e).trans ?_
    simp only [ih]
    constructor
    · rintro ⟨x,hx,u,hu,he,hf⟩
      refine ⟨u,?_,?_,hf⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|h
        · by_cases h : j ∈ l
          · exact hu _ h
          · simpa [he _ h] using hx
        · exact hu _ h
      · intro j hj
        simp at hj
        rw [he _ hj.2, Function.update_of_ne hj.1]
    · rintro ⟨u,hu,he,hf⟩
      refine ⟨u i,hu i (by simp),u,fun j hj => hu j (by simp [hj]),?_,hf⟩
      intro j hj
      by_cases h : j = i
      · simp [h]
      · rw [Function.update_of_ne h, he _ (by simp [h,hj])]

def solve (l : List ι) (f : Form ι) : Bool :=
  readForm (fun p => sign (intval p)) (quantify l f)

theorem solve_ok (l : List ι) (hl : ∀ i, i ∈ l) (f : Form ι) :
    solve l f = true ↔ ∃ u : ι → ℝ, (∀ i, u i ∈ box) ∧ holds u f := by
  have he : (fun p : Term ι => sign (intval p)) =
      fun p => sign (val (fun _ => 0) p) := by
    funext p
    rw [← intval_ok, sign_intCast]
  unfold solve
  rw [he]
  exact (quantify_ok l f (fun _ => 0)).trans (by simp [hl])

/- 矩阵方程的整数系数编码。每个复数占两个坐标。 -/
def Cert.allFin (n : ℕ) {R : Fin n → (ι → ℝ) → Prop}
    (f : ∀ i, Cert ι (R i)) : Cert ι (fun e => ∀ i, R i e) :=
  (Cert.allOf (List.finRange n) (R := R) (fun i _ => f i)).conv
    fun _ => by simp

def sumTerms : (n : ℕ) → (Fin n → Term ι) → Term ι
  | 0, _ => .lit 0
  | n+1, f => .add (f 0) (sumTerms n (fun i => f i.succ))

omit [DecidableEq ι] in
theorem val_sum (e : ι → ℝ) (n : ℕ) (f : Fin n → Term ι) :
    val e (sumTerms n f) = ∑ i, val e (f i) := by
  induction n with
  | zero => simp [sumTerms, val]
  | succ n ih => simp [sumTerms, val, ih, Fin.sum_univ_succ]

def equalTo (p : Term ι) (n : ℤ) : Cert ι (fun e => val e p = n) :=
  (Cert.test (.add p (.lit (-n))) 0).conv fun e => by
    simp [val, ← sub_eq_add_neg, sub_eq_zero]

abbrev Coord (d k : ℕ) := Fin k × Fin d × Fin d × Bool

def coords (d k : ℕ) : List (Coord d k) :=
  (List.finRange k).flatMap fun r => (List.finRange d).flatMap fun i =>
    (List.finRange d).flatMap fun j => [(r,i,j,false), (r,i,j,true)]

variable {d k : ℕ}

theorem coords_all (u : Coord d k) : u ∈ coords d k := by
  rcases u with ⟨r,i,j,b⟩
  cases b <;> simp [coords]

def block (u : Coord d k → ℝ) (r : Fin k) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ⟨u (r,i,j,false),u (r,i,j,true)⟩

noncomputable def overlap (u : Coord d k → ℝ) (r s : Fin k) (i j : Fin d) :=
  (star (block u r) * block u s) i j

def realTerm (r s : Fin k) (i j : Fin d) : Term (Coord d k) :=
  sumTerms d fun l =>
    .add (.mul (.var (r,l,i,false)) (.var (s,l,j,false)))
         (.mul (.var (r,l,i,true)) (.var (s,l,j,true)))

def imagTerm (r s : Fin k) (i j : Fin d) : Term (Coord d k) :=
  sumTerms d fun l =>
    .add (.mul (.var (r,l,i,false)) (.var (s,l,j,true)))
         (.mul (.mul (.lit (-1)) (.var (r,l,i,true))) (.var (s,l,j,false)))

theorem val_real (u : Coord d k → ℝ) (r s : Fin k) (i j : Fin d) :
    val u (realTerm r s i j) = (overlap u r s i j).re := by
  simp [realTerm, val_sum, val, overlap, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    block, Complex.mul_re]

theorem val_imag (u : Coord d k → ℝ) (r s : Fin k) (i j : Fin d) :
    val u (imagTerm r s i j) = (overlap u r s i j).im := by
  simp [imagTerm, val_sum, val, overlap, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    block, Complex.mul_im]

def diagonal (r : Fin k) (i j : Fin d) :
    Cert (Coord d k) (fun u => overlap u r r i j =
      (1 : Matrix (Fin d) (Fin d) ℂ) i j) := by
  apply ((equalTo (realTerm r r i j) (if i = j then 1 else 0)).both
    (equalTo (imagTerm r r i j) 0)).conv
  intro u
  by_cases h : i = j <;>
    simp [val_real, val_imag, Matrix.one_apply, h, Complex.ext_iff]

def offDiag (r s : Fin k) (i j : Fin d) :
    Cert (Coord d k) (fun u => (d : ℝ) * ‖overlap u r s i j‖ ^ 2 = 1) := by
  let a := realTerm r s i j
  let b := imagTerm r s i j
  apply (equalTo (.mul (.lit d) (.add (.mul a a) (.mul b b))) 1).conv
  intro u
  simp [a, b, val, val_real, val_imag, Complex.sq_norm, Complex.normSq_apply]

def equations (d k : ℕ) : Cert (Coord d k) (fun u =>
    (∀ r, star (block u r) * block u r = 1) ∧
    ∀ r s : Fin k, r ≠ s → ∀ i j : Fin d, (d : ℝ) * ‖overlap u r s i j‖ ^ 2 = 1) := by
  apply Cert.both
  · refine Cert.allFin k (R := fun r u => star (block u r) * block u r = 1) fun r => ?_
    let c := Cert.allFin d (R := fun i u => ∀ j, overlap u r r i j =
        (1 : Matrix (Fin d) (Fin d) ℂ) i j) (fun i =>
      Cert.allFin d (R := fun j u => overlap u r r i j =
        (1 : Matrix (Fin d) (Fin d) ℂ) i j) (diagonal r i))
    exact c.conv fun _ => Matrix.ext_iff
  · let P := fun r s (i j : Fin d) (u : Coord d k → ℝ) =>
      (d : ℝ) * ‖overlap u r s i j‖ ^ 2 = 1
    refine Cert.allFin k (R := fun r u => ∀ s, r ≠ s → ∀ i j, P r s i j u) fun r => ?_
    refine Cert.allFin k (R := fun s u => r ≠ s → ∀ i j, P r s i j u) fun s => ?_
    by_cases h : r = s
    · exact Cert.yes.conv fun _ => by simp [h]
    · let c := Cert.allFin d (R := fun i u => ∀ j, P r s i j u) (fun i =>
        Cert.allFin d (R := P r s i) (offDiag r s i))
      exact c.conv fun _ => by simp [h]

def flag (d k : ℕ) : Bool := solve (coords d k) (equations d k).code

/- 从此处开始才使用原题中的定义，证明上面的算法计算所求数值。 -/
theorem entry_bound (A : OpenQuantumProblem13.UMat d) (i j : Fin d) :
    (A.val i j).re ∈ box ∧ (A.val i j).im ∈ box := by
  have h : ∑ l, Complex.normSq (A.val l j) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    have hu := Matrix.ext_iff.mpr (Matrix.mem_unitaryGroup_iff'.mp A.property) j j
    simpa only [Complex.normSq_eq_conj_mul_self, Matrix.star_eq_conjTranspose,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply_eq] using hu
  have hle : Complex.normSq (A.val i j) ≤ 1 :=
    (Finset.single_le_sum (f := fun l => Complex.normSq (A.val l j))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)).trans_eq h
  rw [Complex.normSq_apply] at hle
  simp only [box, mem_Icc]
  constructor <;> constructor <;> nlinarith [sq_nonneg (A.val i j).re, sq_nonneg (A.val i j).im]

theorem flag_ok (hd : 2 ≤ d) : flag d k = true ↔ OpenQuantumProblem13.HasMUBs d k := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [flag, solve_ok _ coords_all]
  constructor
  · rintro ⟨u,_,h⟩
    obtain ⟨hu,hm⟩ := ((equations d k).spec u).mp h
    let B : Fin k → OpenQuantumProblem13.UMat d :=
      fun r => ⟨block u r, Matrix.mem_unitaryGroup_iff'.mpr (hu r)⟩
    refine ⟨B,fun {r s} hrs i j => ?_⟩
    change ‖overlap u r s i j‖ ^ 2 = (d : ℝ)⁻¹
    exact mul_left_cancel₀ hd' ((hm r s hrs i j).trans (mul_inv_cancel₀ hd').symm)
  · rintro ⟨B,hB⟩
    let u : Coord d k → ℝ := fun ⟨r,i,j,b⟩ =>
      if b then ((B r).val i j).im else ((B r).val i j).re
    have he (r : Fin k) : block u r = (B r).val := by
      ext i j
      rfl
    refine ⟨u,?_,((equations d k).spec u).mpr ⟨?_,?_⟩⟩
    · rintro ⟨r,i,j,b⟩
      cases b
      · exact (entry_bound (B r) i j).1
      · exact (entry_bound (B r) i j).2
    · intro r
      rw [he]
      exact Matrix.mem_unitaryGroup_iff'.mp (B r).property
    · intro r s hrs i j
      rw [overlap, he, he]
      change (d : ℝ) * ‖OpenQuantumProblem13.relativeUnitary (B r) (B s) i j‖ ^ 2 = 1
      rw [hB hrs i j, mul_inv_cancel₀ hd']

/- 用每组基前 d-1 个列投影与末列投影之差构造左逆。 -/
open scoped ComplexConjugate

noncomputable def proj (A : OpenQuantumProblem13.UMat d) (i : Fin d) (z : Fin d × Fin d) :=
  A.val z.1 i * conj (A.val z.2 i)

theorem proj_sum (A B : OpenQuantumProblem13.UMat d) (i j : Fin d) :
    (∑ z, proj A i z * conj (proj B j z)) =
      ((‖OpenQuantumProblem13.relativeUnitary A B i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  simp only [OpenQuantumProblem13.relativeUnitary, Matrix.star_eq_conjTranspose,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    map_sum, map_mul, RingHomCompTriple.comp_apply,
    Fintype.sum_mul_sum, Fintype.sum_prod_type, proj]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  simp
  ring

theorem rank_bound {n : ℕ} (h : OpenQuantumProblem13.HasMUBs (n+1) k) :
    k * n ≤ (n+1) * (n+1) := by
  obtain ⟨B,hB⟩ := h
  let L : Matrix (Fin k × Fin n) (Fin (n+1) × Fin (n+1)) ℂ :=
    Matrix.of fun a z => proj (B a.1) a.2.castSucc z - proj (B a.1) (Fin.last n) z
  let R : Matrix (Fin (n+1) × Fin (n+1)) (Fin k × Fin n) ℂ :=
    Matrix.of fun z b => conj (proj (B b.1) b.2.castSucc z)
  have hid : L * R = 1 := by
    apply Matrix.ext
    rintro ⟨r,i⟩ ⟨s,j⟩
    simp only [Matrix.mul_apply, L, R, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, proj_sum, Matrix.one_apply]
    by_cases hrs : r = s
    · subst s
      have hu : OpenQuantumProblem13.relativeUnitary (B r) (B r) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (B r).property
      by_cases hij : i = j <;>
        simp [hu, (Fin.castSucc_ne_last j).symm, hij]
    · rw [hB hrs _ _, hB hrs _ _]
      simp [hrs]
  have hr := (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  rw [hid, Matrix.rank_one] at hr
  simpa using hr

theorem limit_count (hd : 3 ≤ d) (h : OpenQuantumProblem13.HasMUBs d k) : k ≤ d+1 := by
  cases d with
  | zero => omega
  | succ n =>
    have h₁ := rank_bound h
    by_contra! h₂
    have h₃ : n + 3 ≤ k := by omega
    nlinarith [Nat.mul_le_mul_right n h₃]

theorem restrict_count {m : ℕ} (hm : m ≤ k) (h : OpenQuantumProblem13.HasMUBs d k) :
    OpenQuantumProblem13.HasMUBs d m := by
  obtain ⟨B,hB⟩ := h
  exact ⟨fun i => B (Fin.castLE hm i), fun {_ _} hne =>
    hB (fun he => hne (Fin.castLE_injective hm he))⟩

/-- 前 n 个整数判定中成立的个数。 -/
def tally (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally d n + (flag d (n+1)).toNat

theorem tally_ok (hd : 2 ≤ d) (n : ℕ) :
    tally d n ≤ n ∧ OpenQuantumProblem13.HasMUBs d (tally d n) ∧
      ∀ m ≤ n, OpenQuantumProblem13.HasMUBs d m → m ≤ tally d n := by
  induction n with
  | zero => exact ⟨le_rfl,OpenQuantumProblem13.hasMUBs_zero d,fun m hm _ => hm⟩
  | succ n ih =>
    obtain ⟨hn,he,hm⟩ := ih
    cases ht : flag d (n+1) with
    | false =>
      simp only [tally, ht, Bool.toNat_false, Nat.add_zero]
      refine ⟨by omega,he,?_⟩
      intro m hle h
      have hne : m ≠ n+1 := by
        intro h'
        subst m
        have := (flag_ok hd).mpr h
        rw [ht] at this
        contradiction
      exact hm m (by omega) h
    | true =>
      have h := (flag_ok hd).mp ht
      have eq : tally d n = n :=
        Nat.le_antisymm hn (hm n le_rfl (restrict_count (Nat.le_succ _) h))
      simp only [tally, ht, eq, Bool.toNat_true]
      exact ⟨le_rfl,h,fun _ hle _ => hle⟩

end MUBCalc

/-- 二维直接取 3。其余维数对 k 从 1 到 d+1 求和，每项是消元产生的
    闭整数符号公式的真值。该算法只保证有限终止，公式规模可能极大。 -/
def OMA.answer : ℕ → ℕ := fun d =>
  if d = 2 then 3 else MUBCalc.tally d (d+1)

theorem OMA.solution : OpenQuantumProblem13.mutuallyUnbiasedBases.answer = OMA.answer → type_of% @OpenQuantumProblem13.mutuallyUnbiasedBases := by
  intro h
  rw [h]
  intro d hd
  by_cases h₂ : d = 2
  · subst d
    simpa only [OMA.answer, if_true] using OpenQuantumProblem13.Qubit.qubit_maximal
  · simp only [OMA.answer, if_neg h₂]
    obtain ⟨_,he,hm⟩ := MUBCalc.tally_ok hd (d+1)
    exact ⟨he,fun m h' => hm m (MUBCalc.limit_count (by omega) h') h'⟩
