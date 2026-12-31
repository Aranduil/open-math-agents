import OMAReductions.R_mo_381384_R2
import Mathlib

-- Credit: @Qwert-ly
-- Preserves upstream credits: @romechenko (statement), @er3s56 (reduction)
-- Credit: @romechenko
-- Credit: @er3s56
-- Source: https://mathoverflow.net/questions/381384

namespace PrimeCircuit
open OMA.S_mo_381384
section
open Classical

-- Descend from the Fermat exponent until the exponent is odd or a minus sign occurs.
def pass {n : ℕ} (x : ZMod n) : ℕ → ℕ → Prop
  | 0, e => x ^ e = 1
  | k + 1, e => x ^ e = 1 ∧
      (e % 2 = 1 ∨ x ^ (e / 2) = -1 ∨ pass x k (e / 2))

theorem fermat {n k e : ℕ} {x : ZMod n} (h : pass x k e) : x ^ e = 1 := by
  cases k with
  | zero => exact h
  | succ => exact h.1

theorem complete {n : ℕ} [Fact n.Prime] (x : ZMod n) (k e : ℕ) (h : x ^ e = 1) :
    pass x k e := by
  induction k generalizing e with
  | zero => exact h
  | succ k ih =>
    refine ⟨h, ?_⟩
    by_cases he : e % 2 = 1
    · exact Or.inl he
    have hs : (x ^ (e / 2)) ^ 2 = 1 := by
      rw [← pow_mul, show e / 2 * 2 = e by omega, h]
    rcases sq_eq_one_iff.mp hs with hh | hh
    · exact Or.inr (Or.inr (ih _ hh))
    · exact Or.inr (Or.inl hh)

-- A disjoint translate gives the index-two bound without computing the group order.
def Sep {n : ℕ} (P : ZMod n → Prop) : Prop :=
  ∃ w : ZMod n, IsUnit w ∧ ∀ x, P x → ¬ P (w * x)

theorem separate {n d : ℕ} {P : ZMod n → Prop} {w : ZMod n}
    (hw : IsUnit w) (h : ∀ x, P x → x ^ d = 1) (hne : w ^ d ≠ 1) : Sep P := by
  refine ⟨w, hw, fun x hx hy => hne ?_⟩
  simpa only [mul_pow, h x hx, mul_one] using h _ hy

theorem repeated {n p q k : ℕ} (hn : 2 < n) (hp : 1 < p)
    (he : n = p * q) (hd : p ∣ q) :
    Sep (fun x : ZMod n => pass x k (n - 1)) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (by intro h; simp [h] at he; omega)
  have hl : q < n := by
    rw [he]
    exact lt_mul_of_one_lt_left hq hp
  let a : ZMod n := q
  have ha : a ≠ 0 := by
    exact fun h => (Nat.not_dvd_of_pos_of_lt hq hl) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hs : a ^ 2 = 0 := by
    change (q : ZMod n) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, he, sq]
    exact mul_dvd_mul hd (dvd_refl q)
  have hu : IsUnit (1 + a) := by
    have ht : (1 + a) * (1 - a) = 1 := by linear_combination -hs
    exact ⟨⟨1 + a, 1 - a, ht, by rwa [mul_comm]⟩, rfl⟩
  have hpow (i : ℕ) : (1 + a) ^ i = 1 + (i : ZMod n) * a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      linear_combination (i : ZMod n) * hs
  apply separate (P := fun x : ZMod n => pass x k (n-1)) hu (d := n - 1) (fun _ h => fermat h)
  rw [hpow, Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self]
  simp [ha]

theorem splitSign {p q d : ℕ} (hp : 2 < p) (hq : 2 < q) (hc : p.Coprime q)
    (hd : 0 < d) (x : ZMod (p * q)) (hx : x ^ d = -1) :
    ∃ w : ZMod (p * q), IsUnit w ∧ w ^ d ≠ 1 ∧ w ^ d ≠ -1 := by
  letI : Fact (2 < p) := ⟨hp⟩
  letI : Fact (2 < q) := ⟨hq⟩
  let f := ZMod.chineseRemainder hc
  let w := f.symm ((f x).1, 1)
  have hw : f (w ^ d) = (-1, 1) := by
    have h : (f x) ^ d = -1 := by rw [← map_pow, hx, map_neg, map_one]
    rw [map_pow, show f w = ((f x).1, 1) from f.apply_symm_apply _]
    exact Prod.ext (by simpa using congrArg Prod.fst h) (one_pow d)
  have hu : IsUnit w := by
    apply (isUnit_pow_iff hd.ne').mp
    have h : w ^ d * w ^ d = 1 := by
      apply f.injective
      rw [map_mul, hw, map_one]
      exact Prod.ext (by change (-1 : ZMod p) * -1 = 1; simp) (one_mul _)
    exact ⟨⟨_, _, h, h⟩, rfl⟩
  refine ⟨w, hu, fun h => ?_, fun h => ?_⟩
  · rw [h, map_one] at hw
    exact (ZMod.neg_one_ne_one (n := p)) (congrArg Prod.fst hw.symm)
  · rw [h, map_neg, map_one] at hw
    exact (ZMod.neg_one_ne_one (n := q)) (congrArg Prod.snd hw)

theorem coprimeCase {p q : ℕ} (hp : 2 < p) (hq : 2 < q) (hc : p.Coprime q)
    (k e : ℕ) (he : 0 < e) (hl : e < 2 ^ k) :
    Sep (fun x : ZMod (p * q) => pass x k e) := by
  induction k generalizing e with
  | zero => simp at hl; omega
  | succ k ih =>
    by_cases ho : e % 2 = 1
    · letI : Fact (2 < p * q) := ⟨by nlinarith⟩
      apply separate (P := fun x : ZMod (p*q) => pass x (k+1) e) (w := -1) (by simp) (d := e) (fun _ h => fermat h)
      rw [(Nat.odd_iff.mpr ho).neg_one_pow]
      exact ZMod.neg_one_ne_one
    let d := e / 2
    have hd : 0 < d := by unfold d; omega
    by_cases h : ∃ x : ZMod (p * q), x ^ d = -1
    · obtain ⟨x, hx⟩ := h
      obtain ⟨w, hu, h₁, h₂⟩ := splitSign hp hq hc hd x hx
      have signs (y : ZMod (p * q)) (hy : pass y (k+1) e) : y ^ d = -1 ∨ y ^ d = 1 :=
        (hy.2.resolve_left ho).imp_right fermat
      refine ⟨w, hu, fun y hy hz => ?_⟩
      have hz' := signs _ hz
      rw [mul_pow] at hz'
      rcases signs y hy with hy' | hy'
      · rw [hy', mul_neg_one] at hz'
        rcases hz' with h | h
        · exact h₁ (by simpa using congrArg Neg.neg h)
        · exact h₂ (neg_eq_iff_eq_neg.mp h)
      · rw [hy', mul_one] at hz'
        exact hz'.elim h₂ h₁
    · have down (y : ZMod (p * q)) (hy : pass y (k+1) e) : pass y k d :=
        (hy.2.resolve_left ho).resolve_left (fun hh => h ⟨y, hh⟩)
      rw [pow_succ] at hl
      obtain ⟨w, hw, hs⟩ := ih d hd (by unfold d; omega)
      exact ⟨w, hw, fun y hy hz => hs y (down _ hy) (down _ hz)⟩

theorem composite {n k : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) (hc : ¬ n.Prime)
    (hl : n < 2 ^ k) : Sep (fun x : ZMod n => pass x k (n - 1)) := by
  obtain ⟨p, hp, q, he⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hp2 := hp.two_le
  have hp3 : 2 < p := by
    by_contra! h
    rw [show p = 2 by omega] at he
    omega
  have hq3 : 2 < q := by
    by_contra! h
    interval_cases q
    · simp at he; omega
    · rw [mul_one] at he; exact hc (he.symm ▸ hp)
    · omega
  rcases Nat.coprime_or_dvd_of_prime hp q with h | h
  · subst n
    exact coprimeCase hp3 hq3 h _ _ (by omega) (by omega)
  · exact repeated hn hp2 he h

def trial (k n a : ℕ) := pass ((↑(a % (n - 1) + 1)) : ZMod n) k (n - 1)

theorem primeTrial {n : ℕ} (hn : n.Prime) (k a : ℕ) : trial k n a := by
  letI : Fact n.Prime := ⟨hn⟩
  have h := hn.two_le
  have hi := Nat.mod_lt a (by omega : 0 < n - 1)
  unfold trial
  apply complete
  apply ZMod.pow_card_sub_one_eq_one
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

abbrev Bad (k n : ℕ) := {a : Fin (2 ^ k) // 3 ≤ n ∧ n % 2 = 1 ∧ ¬ n.Prime ∧ trial k n a.val}

theorem countBad {k n : ℕ} (hn : 8 * n < 2 ^ k) :
    4 * Fintype.card (Bad k n) ≤ 3 * 2 ^ k := by
  cases isEmpty_or_nonempty (Bad k n) with
  | inl h => simp [Fintype.card_eq_zero_iff.mpr h]
  | inr h =>
    obtain ⟨a⟩ := h
    obtain ⟨h₃, ho, hc, _⟩ := a.property
    have h₄ : 4 ≤ n := by
      by_contra! hl
      exact hc (by rw [show n = 3 by omega]; decide)
    letI : NeZero n := ⟨by omega⟩
    obtain ⟨w, hu, hs⟩ := composite h₃ ho hc (k := k) (by omega)
    let Q := 2 ^ k / (n - 1)
    let r (b : Bad k n) := b.val.val % (n - 1) + 1
    let f (b : Bad k n) : ZMod n := r b
    have hf (b : Bad k n) : pass (f b) k (n - 1) := b.property.2.2.2
    have hv (b : Bad k n) : (f b).val = r b := by
      apply ZMod.val_natCast_of_lt
      have := Nat.mod_lt b.val.val (by omega : 0 < n - 1)
      unfold r
      omega
    let q (b : Bad k n) : Fin (Q + 1) :=
      ⟨b.val.val / (n - 1), Nat.lt_succ_of_le (Nat.div_le_div_right b.val.isLt.le)⟩
    have hinj (b c : Bad k n) (he : q b = q c) (he' : f b = f c) : b = c := by
      have hr := congrArg ZMod.val he'
      rw [hv, hv] at hr
      have hm := Nat.add_right_cancel (show b.val.val % (n-1) + 1 = c.val.val % (n-1) + 1 from hr)
      have hd : b.val.val / (n-1) = c.val.val / (n-1) := congrArg Fin.val he
      apply Subtype.ext
      apply Fin.ext
      exact (Nat.mod_add_div b.val.val (n-1)).symm.trans
        (by rw [hm, hd, Nat.mod_add_div])
    let g : Bool × Bad k n → Fin (Q+1) × ZMod n :=
      fun b => (q b.2, if b.1 then w * f b.2 else f b.2)
    have hg : Function.Injective g := by
      rintro ⟨i,b⟩ ⟨j,c⟩ he
      have hq : q b = q c := congrArg Prod.fst he
      have hh := congrArg Prod.snd he
      cases i <;> cases j <;> simp only [g, Bool.false_eq_true, eq_self, if_false, if_true] at hh
      · rw [hinj b c hq hh]
      · exact (hs _ (hf c) (hh ▸ hf b)).elim
      · exact (hs _ (hf b) (hh.symm ▸ hf c)).elim
      · rw [hinj b c hq (hu.mul_left_cancel hh)]
    have hcard := Fintype.card_le_of_injective g hg
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, ZMod.card] at hcard
    have hQ : 8 ≤ Q := by
      clear * - hn h₄ Q
      exact (Nat.le_div_iff_mul_le (by omega : 0 < n-1)).mpr (by omega)
    have hW : Q * (n-1) ≤ 2 ^ k := Nat.div_mul_le_self _ _
    have hh := Nat.mul_le_mul_right (n-3) hQ
    have he₁ : Q * n = Q * (n-1) + Q := by
      simpa only [Nat.mul_add, Nat.mul_one] using
        congrArg (Q * ·) (Nat.sub_add_cancel (by clear * - h₄; omega : 1 ≤ n)).symm
    have he₂ : Q * n = Q * (n-3) + Q * 3 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel h₃]
    have he₃ : n - 3 + 3 = n := Nat.sub_add_cancel h₃
    linarith only [hcard, hW, hh, he₁, he₂, he₃, h₄]

theorem advice (m : ℕ) :
    ∃ a : Fin (3 * (m+3)) → Fin (2 ^ (m+3)), ∀ n < 2 ^ m,
      3 ≤ n → n % 2 = 1 → (n.Prime ↔ ∀ j, trial (m+3) n (a j).val) := by
  let k := m + 3
  let I := Fin (2 ^ m)
  let T := Fin (3*k) → Fin (2 ^ k)
  let S := Σ n : I, Fin (3*k) → Bad k n.val
  have small : Fintype.card S < Fintype.card T := by
    have hm : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by unfold k; omega)
    apply Nat.lt_of_mul_lt_mul_left (a := 4 ^ (3*k))
    unfold S T
    rw [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Finset.mul_sum]
    calc
      _ ≤ ∑ _ : I, (3 * 2 ^ k) ^ (3*k) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Fintype.card_fun, Fintype.card_fin, ← mul_pow]
        apply Nat.pow_le_pow_left
        apply countBad
        change 8 * i.val < 2 ^ (m+3)
        rw [pow_add]
        have hi : i.val < 2 ^ m := i.isLt
        linarith
      _ = 2 ^ m * (3 * 2 ^ k) ^ (3*k) := by simp [I]
      _ ≤ 2 ^ k * (3 * 2 ^ k) ^ (3*k) := Nat.mul_le_mul_right _ hm
      _ = (2 * 3 ^ 3) ^ k * (2 ^ k) ^ (3*k) := by rw [mul_pow 3, mul_pow 2, ← pow_mul 3 3 k, mul_assoc]
      _ < 4 ^ (3*k) * (2 ^ k) ^ (3*k) := by
        rw [pow_mul 4]
        exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by decide) (by unfold k; omega))
          (by positivity)
  by_contra h
  have bad (a : T) : ∃ n : I, ∀ j, 3 ≤ n.val ∧ n.val % 2 = 1 ∧ ¬ n.val.Prime ∧
      trial k n.val (a j).val := by
    by_contra hb
    apply h
    refine ⟨a, fun n hn h₃ ho => ⟨fun hp j => primeTrial hp _ _, fun ht => ?_⟩⟩
    by_contra hc
    exact hb ⟨⟨n, hn⟩, fun j => ⟨h₃, ho, hc, ht j⟩⟩
  choose n hn using bad
  let f : T → S := fun a => ⟨n a, fun j => ⟨a j, hn a j⟩⟩
  let g : S → T := fun s j => (s.2 j).val
  have hi : Function.LeftInverse g f := fun _ => rfl
  exact small.not_ge (Fintype.card_le_of_injective f hi.injective)

abbrev X (m : ℕ) := Fin (2 ^ m)
variable {m : ℕ}
def bits (x : X m) (i : Fin m) := x.val.testBit i.val

theorem bitsBij (m : ℕ) : Function.Bijective (@bits m) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [X, Fintype.card_fun]⟩
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact congrFun h ⟨i, hi⟩
  · have hl := Nat.pow_le_pow_right (n := 2) (by decide) (le_of_not_gt hi)
    rw [Nat.testBit_eq_false_of_lt (x.isLt.trans_le hl),
        Nat.testBit_eq_false_of_lt (y.isLt.trans_le hl)]

structure Ckt (m : ℕ) where
  gates : List (Gate m)
  valid : ∀ i (hi : i < gates.length), gates[i].Valid i

def run (c : Ckt m) (x : X m) :=
  c.gates.foldl (fun a g => a.push (g.eval (Sum.elim (bits x) (bits x)) a)) #[]

theorem runSize (c : Ckt m) (x : X m) : (run c x).size = c.gates.length := by
  have aux (l : List (Gate m)) (a : Array Bool) :
      (l.foldl (fun b g => b.push (g.eval (Sum.elim (bits x) (bits x)) b)) a).size =
        a.size + l.length := by
    induction l generalizing a with
    | nil => simp
    | cons g l ih => rw [List.foldl_cons, ih, Array.size_push, List.length_cons]; omega
  simpa [run] using aux c.gates #[]

def push (c : Ckt m) (g : Gate m) (h : g.Valid c.gates.length) : Ckt m :=
  ⟨c.gates ++ [g], by
    intro i hi
    by_cases hl : i < c.gates.length
    · rw [List.getElem_append_left hl]
      exact c.valid _ hl
    · simp only [List.length_append, List.length_cons, List.length_nil] at hi
      have he : i = c.gates.length := by omega
      subst i
      rw [List.getElem_append_right (le_refl _)]
      simpa using h⟩

structure Step (c d : Ckt m) (r : ℕ) : Prop where
  le : c.gates.length ≤ d.gates.length
  cost : d.gates.length ≤ c.gates.length + r
  keep : ∀ x i, i < c.gates.length → (run d x)[i]? = (run c x)[i]?

def B (c : Ckt m) (f : X m → Bool) : Prop :=
  ∃ i, i < c.gates.length ∧ ∀ x, (run c x)[i]? = some (f x)

def W (c : Ckt m) (k : ℕ) (a : X m → ℕ) : Prop :=
  ∀ i < k, B c (fun x => (a x).testBit i)

variable {c d u : Ckt m} {r s k : ℕ} {f g h : X m → Bool} {a b n : X m → ℕ}

theorem stay (c : Ckt m) : Step c c 0 :=
  ⟨le_rfl, le_rfl, fun _ _ _ => rfl⟩

theorem Step.trans (p : Step c d r) (q : Step d u s) : Step c u (r+s) :=
  ⟨p.le.trans q.le, by have hp := p.cost; have hq := q.cost; omega,
    fun x i hi => (q.keep x i (hi.trans_le p.le)).trans (p.keep x i hi)⟩

theorem Step.bound (p : Step c d r) (hr : r ≤ s) : Step c d s :=
  ⟨p.le, p.cost.trans (Nat.add_le_add_left hr _), p.keep⟩

theorem B.up (hf : B c f) (p : Step c d r) : B d f := by
  obtain ⟨i, hi, he⟩ := hf
  exact ⟨i, hi.trans_le p.le, fun x => (p.keep x i hi).trans (he x)⟩

theorem B.change (hf : B c f) (he : ∀ x, f x = g x) : B c g := funext he ▸ hf

theorem W.up (ha : W c k a) (p : Step c d r) : W d k a :=
  fun i hi => (ha i hi).up p

theorem W.change (ha : W c k a) (he : ∀ x, a x = b x) : W c k b := funext he ▸ ha

theorem single (c : Ckt m) (g : Gate m) (hg : g.Valid c.gates.length)
    (he : ∀ x, g.eval (Sum.elim (bits x) (bits x)) (run c x) = f x) :
    ∃ d, Step c d 1 ∧ B d f := by
  have e (x : X m) : run (push c g hg) x = (run c x).push (f x) := by
    simp only [run, push, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← he] <;> rfl
  refine ⟨push c g hg, ⟨by simp [push], by simp [push], ?_⟩,
    c.gates.length, by simp [push], ?_⟩
  · intro x i hi
    rw [e, Array.getElem?_push, runSize, if_neg hi.ne]
  · intro x
    rw [e, Array.getElem?_push, runSize, if_pos rfl]

theorem constB (c : Ckt m) (v : Bool) : ∃ d, Step c d 1 ∧ B d (fun _ => v) :=
  single c (.const v) trivial (fun _ => rfl)

theorem negB (hf : B c f) : ∃ d, Step c d 1 ∧ B d (fun x => !(f x)) := by
  obtain ⟨i, hi, he⟩ := hf
  exact single c (.not i) hi (by intro x; simp [Gate.eval, he])

theorem andB (hf : B c f) (hg : B c g) :
    ∃ d, Step c d 1 ∧ B d (fun x => f x && g x) := by
  obtain ⟨i, hi, ei⟩ := hf
  obtain ⟨j, hj, ej⟩ := hg
  exact single c (.and i j) ⟨hi,hj⟩ (by intro x; simp [Gate.eval, ei, ej])

theorem muxB (hf : B c f) (hg : B c g) (hh : B c h) :
    ∃ d, Step c d 7 ∧ B d (fun x => if f x then g x else h x) := by
  obtain ⟨_, p, a₁⟩ := andB hf hg
  obtain ⟨_, q, a₂⟩ := negB (hf.up p)
  obtain ⟨_, t, a₃⟩ := andB a₂ (hh.up (p.trans q))
  obtain ⟨_, v, a₄⟩ := negB (a₁.up (q.trans t))
  obtain ⟨_, w, a₅⟩ := negB (a₃.up v)
  obtain ⟨_, y, a₆⟩ := andB (a₄.up w) a₅
  obtain ⟨_, z, a₇⟩ := negB a₆
  refine ⟨_, (((((p.trans q).trans t).trans v).trans w).trans y).trans z, a₇.change ?_⟩
  intro x
  cases f x <;> simp

theorem unary (hf : B c f) (F : Bool → Bool) :
    ∃ d, Step c d 9 ∧ B d (fun x => F (f x)) := by
  obtain ⟨d, p, ht⟩ := constB c (F true)
  obtain ⟨_, q, he⟩ := constB d (F false)
  obtain ⟨_, t, hb⟩ := muxB (hf.up (p.trans q)) (ht.up q) he
  exact ⟨_, (p.trans q).trans t, hb.change (by intro x; cases f x <;> rfl)⟩

theorem binary (hf : B c f) (hg : B c g) (F : Bool → Bool → Bool) :
    ∃ d, Step c d 25 ∧ B d (fun x => F (f x) (g x)) := by
  obtain ⟨_, p, ht⟩ := unary hg (F true)
  obtain ⟨_, q, he⟩ := unary (hg.up p) (F false)
  obtain ⟨_, t, hb⟩ := muxB (hf.up (p.trans q)) (ht.up q) he
  exact ⟨_, (p.trans q).trans t, hb.change (by intro x; cases f x <;> rfl)⟩

theorem ternary (hf : B c f) (hg : B c g) (hh : B c h) (F : Bool → Bool → Bool → Bool) :
    ∃ d, Step c d 57 ∧ B d (fun x => F (f x) (g x) (h x)) := by
  obtain ⟨_, p, ht⟩ := binary hg hh (F true)
  obtain ⟨_, q, he⟩ := binary (hg.up p) (hh.up p) (F false)
  obtain ⟨_, t, hb⟩ := muxB (hf.up (p.trans q)) (ht.up q) he
  exact ⟨_, (p.trans q).trans t, hb.change (by intro x; cases f x <;> rfl)⟩

theorem word (c : Ckt m) (k r : ℕ) (a : X m → ℕ)
    (build : ∀ i < k, ∀ d s, Step c d s →
      ∃ u, Step d u r ∧ B u (fun x => (a x).testBit i)) :
    ∃ d, Step c d (r*k) ∧ W d k a := by
  induction k with
  | zero => exact ⟨c, stay c, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    obtain ⟨d, p, hd⟩ := ih (fun i hi => build i (by omega))
    obtain ⟨u, q, hu⟩ := build k (by omega) d _ p
    refine ⟨u, by rw [Nat.mul_succ]; exact p.trans q, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
    · exact (hd i hl).up q
    · exact hu

theorem constW (c : Ckt m) (k v : ℕ) : ∃ d, Step c d k ∧ W d k (fun _ => v) := by
  simpa only [one_mul] using word c k 1 (fun _ => v) (fun i _ d _ _ => constB d (v.testBit i))

theorem muxW (hf : B c f) (ha : W c k a) (hb : W c k b) :
    ∃ d, Step c d (7*k) ∧ W d k (fun x => if f x then a x else b x) := by
  apply word
  intro i hi d s p
  obtain ⟨u, q, hu⟩ := muxB (hf.up p) ((ha i hi).up p) ((hb i hi).up p)
  exact ⟨u, q, hu.change (by intro x; cases f x <;> rfl)⟩

-- Ripple addition. The input words need only expose their low k bits.
def carry (k i a b : ℕ) (v : Bool) :=
  BitVec.carry i (BitVec.ofNat k a) (BitVec.ofNat k b) v

theorem sumBit (a b : ℕ) (v : Bool) {i k : ℕ} (hi : i < k) :
    (a+b+v.toNat).testBit i = (a.testBit i ^^ (b.testBit i ^^ carry k i a b v)) := by
  have h := BitVec.getLsbD_add_add_bool hi (BitVec.ofNat k a) (BitVec.ofNat k b) v
  simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool,
    BitVec.toNat_ofNat, Nat.mod_add_mod, Nat.add_mod_mod, Nat.testBit_mod_two_pow,
    hi, decide_true, Bool.true_and] at h
  exact h

theorem ripple (ha : W c k a) (hb : W c k b) (v : Bool) (j : ℕ) (hj : j ≤ k) :
    ∃ d, Step c d (1+114*j) ∧ W d j (fun x => a x + b x + v.toNat) ∧
      B d (fun x => carry k j (a x) (b x) v) := by
  induction j with
  | zero =>
    obtain ⟨d,p,hv⟩ := constB c v
    exact ⟨d,p,fun i hi => (Nat.not_lt_zero i hi).elim,
      hv.change (by intro x; simp [carry])⟩
  | succ j ih =>
    obtain ⟨d,p,hw,hv⟩ := ih (by omega)
    have fa := (ha j hj).up p
    have fb := (hb j hj).up p
    obtain ⟨u,q,hs⟩ := ternary fa fb hv (fun l t z => l ^^ (t ^^ z))
    obtain ⟨e,t,he⟩ := ternary (fa.up q) (fb.up q) (hv.up q) Bool.atLeastTwo
    refine ⟨e, ((p.trans q).trans t).bound (by clear * - j; omega), ?_, he.change ?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
      · exact (hw i hl).up (q.trans t)
      · exact (hs.up t).change (fun x => (sumBit _ _ _ hj).symm)
    · intro x
      simp only [carry, BitVec.carry_succ, BitVec.getLsbD_ofNat, show j < k from hj,
        decide_true, Bool.true_and]

theorem addW (hk : 0 < k) (ha : W c k a) (hb : W c k b) :
    ∃ d, Step c d (115*k) ∧ W d k (fun x => a x + b x) := by
  obtain ⟨d,p,hw,_⟩ := ripple ha hb false k le_rfl
  exact ⟨d, p.bound (by omega), hw⟩

def Fits (k : ℕ) (a : X m → ℕ) := ∀ x, a x < 2 ^ k

theorem subW (hk : 0 < k) (ha : W c k a) (hb : W c k b) (fa : Fits k a) (fb : Fits k b) :
    ∃ d, Step c d (123*k) ∧ B d (fun x => decide (b x ≤ a x)) ∧
      W d k (fun x => if b x ≤ a x then a x - b x else a x) := by
  let t (x : X m) := 2 ^ k - (b x + 1)
  obtain ⟨d,p,ht⟩ : ∃ d, Step c d (1*k) ∧ W d k t := by
    apply word
    intro i hi u s q
    obtain ⟨e,r,he⟩ := negB ((hb i hi).up q)
    exact ⟨e,r,he.change (by intro x; simp [t, Nat.testBit_two_pow_sub_succ (fb x), hi])⟩
  obtain ⟨u,q,hs,hc⟩ := ripple (ha.up p) ht true k le_rfl
  have hle : B u (fun x => decide (b x ≤ a x)) := by
    apply hc.change
    intro x
    have hl := fb x
    have hlt : t x < 2 ^ k := by unfold t; clear * - hl; omega
    simp only [carry, BitVec.carry, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fa x),
      Nat.mod_eq_of_lt hlt, Bool.toNat_true]
    unfold t
    simp only [ge_iff_le, decide_eq_decide]
    clear * - hl
    omega
  obtain ⟨e,r,he⟩ := muxW hle hs (ha.up (p.trans q))
  refine ⟨e, ((p.trans q).trans r).bound (by clear * - hk; omega), hle.up r, fun i hi => ?_⟩
  apply (he i hi).change
  intro x
  by_cases hl : b x ≤ a x
  · have ht' := fb x
    have eq : a x + t x + true.toNat = a x - b x + 2 ^ k := by
      simp only [t, Bool.toNat_true]; clear * - ht' hl; omega
    dsimp only
    rw [if_pos (decide_eq_true hl), if_pos hl, eq]
    have hmod := Nat.testBit_mod_two_pow (a x - b x + 2 ^ k) k i
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt (fa x))] at hmod
    simpa [hi] using hmod.symm
  · simp [hl]

theorem eqW (hk : 0 < k) (ha : W c k a) (hb : W c k b) (fa : Fits k a) (fb : Fits k b) :
    ∃ d, Step c d (247*k) ∧ B d (fun x => decide (a x = b x)) := by
  obtain ⟨d,p,hle,_⟩ := subW hk ha hb fa fb
  obtain ⟨u,q,hge,_⟩ := subW hk (hb.up p) (ha.up p) fb fa
  obtain ⟨e,r,he⟩ := andB (hle.up q) hge
  refine ⟨e, ((p.trans q).trans r).bound (by omega), he.change ?_⟩
  intro x
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge,h.le⟩⟩

theorem halfW (hk : 0 < k) (ha : W c k a) (fa : Fits k a) :
    ∃ d, Step c d 1 ∧ W d k (fun x => a x / 2) := by
  obtain ⟨d,p,hf⟩ := constB c false
  refine ⟨d,p,fun i hi => ?_⟩
  by_cases h : i+1 < k
  · exact ((ha _ h).up p).change (fun x => (Nat.testBit_div_two _ _).symm)
  · apply hf.change
    intro x
    rw [Nat.testBit_div_two, show i+1 = k by omega, Nat.testBit_eq_false_of_lt (fa x)]

def Modulus (k : ℕ) (n : X m → ℕ) := ∀ x, 1 < n x ∧ 2 * n x < 2 ^ k
def Below (a n : X m → ℕ) := ∀ x, a x < n x

theorem Modulus.fits (hn : Modulus k n) : Fits k n := by
  intro x
  have := hn x
  omega

theorem addMod (hk : 0 < k) (hn : W c k n) (fn' : Modulus k n)
    (ha : W c k a) (hb : W c k b) (la : Below a n) (lb : Below b n) :
    ∃ d, Step c d (238*k) ∧ W d k (fun x => (a x + b x) % n x) := by
  obtain ⟨d,p,hs⟩ := addW hk ha hb
  have lt (x : X m) : a x + b x < 2 * n x := by have ha' := la x; have hb' := lb x; omega
  obtain ⟨u,q,_,hr⟩ := subW hk hs (hn.up p) (fun x => (lt x).trans (fn' x).2) fn'.fits
  refine ⟨u, (p.trans q).bound (by omega), hr.change ?_⟩
  intro x
  split
  next h => rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by have := lt x; omega)]
  next h => exact (Nat.mod_eq_of_lt (lt_of_not_ge h)).symm

theorem remBelow (hn : Modulus k n) (a : X m → ℕ) :
    Below (fun x => a x % n x) n := fun x => Nat.mod_lt _ (Nat.zero_lt_of_lt (hn x).1)

theorem halfFits {j : ℕ} (ha : Fits (j+1) a) : Fits j (fun x => a x / 2) := by
  intro x
  have h := ha x
  rw [pow_succ] at h
  dsimp only
  omega

theorem parityB (hk : 0 < k) (ha : W c k a) : B c (fun x => decide (a x % 2 = 1)) :=
  (ha 0 hk).change (fun x => Nat.testBit_zero _)

theorem mulStep (a b n : ℕ) :
    (if decide (b % 2 = 1) then
      ((a * (b/2) + a * (b/2)) % n + a) % n else
      (a * (b/2) + a * (b/2)) % n) = a * b % n := by
  by_cases h : b % 2 = 1
  · rw [if_pos (decide_eq_true h), Nat.mod_add_mod]
    have he : a * b = a * (b/2) + a * (b/2) + a := by
      exact (congrArg (a * ·) (show b = b/2 + b/2 + 1 by omega)).trans (by ring)
    rw [← he]
  · rw [if_neg (fun he => h (of_decide_eq_true he))]
    have he : a * b = a * (b/2) + a * (b/2) := by
      exact (congrArg (a * ·) (show b = b/2 + b/2 by omega)).trans (by ring)
    rw [← he]

theorem mulLoop (hk : 0 < k) (hn : W c k n) (fn' : Modulus k n)
    (ha : W c k a) (la : Below a n) (j : ℕ) (hj : j ≤ k) (hb : W c k b) (fb : Fits j b) :
    ∃ d, Step c d (k + 484*k*j) ∧ W d k (fun x => a x * b x % n x) := by
  induction j generalizing c b with
  | zero =>
    obtain ⟨d,p,hz⟩ := constW c k 0
    refine ⟨d,p,hz.change ?_⟩
    intro x
    have h := fb x
    simp [show b x = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)]
  | succ j ih =>
    have fb' : Fits k b := fun x => (fb x).trans_le (Nat.pow_le_pow_right (by decide) hj)
    obtain ⟨d,p,ht⟩ := halfW hk hb fb'
    obtain ⟨u,q,hu⟩ := ih (c := d) (b := fun x => b x / 2) (hn.up p) (ha.up p) (Nat.le_of_succ_le hj) ht (halfFits fb)
    have h₁ := hn.up (p.trans q)
    have l₁ := remBelow fn' (fun x => a x * (b x / 2))
    obtain ⟨e,r,he⟩ := addMod hk h₁ fn' hu hu l₁ l₁
    have l₂ := remBelow fn' (fun x => a x * (b x / 2) % n x + a x * (b x / 2) % n x)
    have pq := (p.trans q).trans r
    obtain ⟨v,s,hv⟩ := addMod hk (hn.up pq) fn' he (ha.up pq) l₂ la
    obtain ⟨w,t,hw⟩ := muxW ((parityB hk hb).up (pq.trans s)) hv (he.up s)
    refine ⟨w, ((pq.trans s).trans t).bound ?_, hw.change ?_⟩
    · rw [Nat.mul_succ]; linarith only [hk]
    · intro x
      simpa only [Nat.mod_add_mod, Nat.add_mod_mod] using mulStep (a x) (b x) (n x)

theorem mulW (hk : 0 < k) (hn : W c k n) (fn' : Modulus k n)
    (ha : W c k a) (hb : W c k b) (la : Below a n) (fb : Fits k b) :
    ∃ d, Step c d (485*k^2) ∧ W d k (fun x => a x * b x % n x) := by
  obtain ⟨d,p,h⟩ := mulLoop hk hn fn' ha la k le_rfl hb fb
  have h₁ := Nat.pow_le_pow_right hk (by decide : 1 ≤ 2)
  rw [pow_one] at h₁
  exact ⟨d,p.bound (by linarith only [h₁]),h⟩

theorem powStep (a b n : ℕ) :
    (if decide (b % 2 = 1) then
      ((a ^ (b/2) * a ^ (b/2)) % n * a) % n else
      (a ^ (b/2) * a ^ (b/2)) % n) = a ^ b % n := by
  by_cases h : b % 2 = 1
  · rw [if_pos (decide_eq_true h), Nat.mod_mul_mod, ← pow_add, ← pow_succ]
    rw [show b/2 + b/2 + 1 = b by omega]
  · rw [if_neg (fun he => h (of_decide_eq_true he)), ← pow_add]
    rw [show b/2 + b/2 = b by omega]

theorem Below.fits (h : Below a n) (hn : Modulus k n) : Fits k a :=
  fun x => (h x).trans (hn.fits x)

theorem powLoop (hk : 0 < k) (hn : W c k n) (fn' : Modulus k n)
    (ha : W c k a) (la : Below a n) (j : ℕ) (hj : j ≤ k) (hb : W c k b) (fb : Fits j b) :
    ∃ d, Step c d (k + 978*k^2*j) ∧ W d k (fun x => a x ^ b x % n x) := by
  induction j generalizing c b with
  | zero =>
    obtain ⟨d,p,hz⟩ := constW c k 1
    refine ⟨d,p,hz.change ?_⟩
    intro x
    have h := fb x
    rw [show b x = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h), pow_zero,
      Nat.mod_eq_of_lt (fn' x).1]
  | succ j ih =>
    have fb' : Fits k b := fun x => (fb x).trans_le (Nat.pow_le_pow_right (by decide) hj)
    obtain ⟨d,p,ht⟩ := halfW hk hb fb'
    obtain ⟨u,q,hu⟩ := ih (c := d) (b := fun x => b x / 2) (hn.up p) (ha.up p) (Nat.le_of_succ_le hj) ht (halfFits fb)
    have l₁ := remBelow fn' (fun x => a x ^ (b x / 2))
    obtain ⟨e,r,he⟩ := mulW hk (hn.up (p.trans q)) fn' hu hu l₁ (l₁.fits fn')
    have l₂ := remBelow fn' (fun x => a x ^ (b x / 2) % n x * (a x ^ (b x / 2) % n x))
    have pq := (p.trans q).trans r
    obtain ⟨v,s,hv⟩ := mulW hk (hn.up pq) fn' he (ha.up pq) l₂ (la.fits fn')
    obtain ⟨w,t,hw⟩ := muxW ((parityB hk hb).up (pq.trans s)) hv (he.up s)
    refine ⟨w, ((pq.trans s).trans t).bound ?_, hw.change ?_⟩
    · rw [Nat.mul_succ]
      have h₁ := Nat.pow_le_pow_right hk (by decide : 1 ≤ 2)
      rw [pow_one] at h₁
      linarith only [hk,h₁]
    · intro x
      simpa only [Nat.mod_mul_mod, Nat.mul_mod_mod] using powStep (a x) (b x) (n x)

theorem powEq (hk : 0 < k) (hn : W c k n) (fn' : Modulus k n)
    (ha : W c k a) (la : Below a n) (hb : W c k b) (fb : Fits k b)
    {v : X m → ℕ} (hv : W c k v) (lv : Below v n) :
    ∃ d, Step c d (1300*k^3) ∧
      B d (fun x => decide ((a x : ZMod (n x)) ^ b x = (v x : ZMod (n x)))) := by
  obtain ⟨d,p,hp⟩ := powLoop hk hn fn' ha la k le_rfl hb fb
  obtain ⟨u,q,hq⟩ := eqW hk hp (hv.up p) ((remBelow fn' _).fits fn') (lv.fits fn')
  refine ⟨u,(p.trans q).bound ?_,hq.change ?_⟩
  · have h := Nat.pow_le_pow_right hk (by decide : 1 ≤ 3)
    rw [pow_one] at h
    linarith only [h, hk]
  · intro x
    rw [decide_eq_decide, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (lv x)]

theorem checkPower (hk : 0 < k) (hn : W c k n) (fn' : Modulus k n)
    (ha : W c k a) (la : Below a n) (hb : W c k b) (fb : Fits k b) :
    ∃ d, Step c d (1301*k^3) ∧ B d (fun x => decide ((a x : ZMod (n x)) ^ b x = 1)) := by
  obtain ⟨d,p,ho⟩ := constW c k 1
  obtain ⟨u,q,hu⟩ := powEq hk (hn.up p) fn' (ha.up p) la (hb.up p) fb ho (fun x => (fn' x).1)
  refine ⟨u,(p.trans q).bound ?_,hu.change (by intro x; simp)⟩
  have h := Nat.pow_le_pow_right hk (by decide : 1 ≤ 3)
  rw [pow_one] at h
  linarith only [h]

theorem passW (hk : 0 < k) (hn : W c k n) (fn' : Modulus k n)
    (hm : W c k (fun x => n x - 1)) (ha : W c k a) (la : Below a n)
    (j : ℕ) (hb : W c k b) (fb : Fits k b) :
    ∃ d, Step c d (1301*k^3 + 2700*k^3*j) ∧
      B d (fun x => decide (pass (a x : ZMod (n x)) j (b x))) := by
  induction j generalizing c b with
  | zero =>
    obtain ⟨d,p,hp⟩ := checkPower hk hn fn' ha la hb fb
    exact ⟨d,p,hp.change (by intro x; rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; rfl)⟩
  | succ j ih =>
    obtain ⟨d,p,ht⟩ := halfW hk hb fb
    have ft : Fits k (fun x => b x / 2) :=
      fun x => (Nat.div_le_self _ _).trans_lt (fb x)
    obtain ⟨u,q,hu⟩ := ih (c := d) (b := fun x => b x / 2) (hn.up p) (hm.up p) (ha.up p) ht ft
    have pq := p.trans q
    have lm : Below (fun x => n x - 1) n := by
      intro x
      exact Nat.sub_lt (Nat.zero_lt_of_lt (fn' x).1) (by decide)
    obtain ⟨e,r,he⟩ := powEq hk (hn.up pq) fn' (ha.up pq) la (ht.up q) ft (hm.up pq) lm
    have pr := pq.trans r
    obtain ⟨v,s,hv⟩ := checkPower hk (hn.up pr) fn' (ha.up pr) la (hb.up pr) fb
    obtain ⟨w,t,hw⟩ := ternary ((parityB hk hb).up (pr.trans s)) (he.up s)
      (hu.up (r.trans s)) (fun i l z => i || l || z)
    obtain ⟨y,l,hy⟩ := andB (hv.up t) hw
    refine ⟨y, (((pr.trans s).trans t).trans l).bound ?_,hy.change ?_⟩
    · rw [Nat.mul_succ]
      have h : 1 ≤ k^3 := Nat.one_le_pow _ _ hk
      linarith only [h]
    · intro x
      have hh : ((n x - 1 : ℕ) : ZMod (n x)) = -1 := by
        rw [Nat.cast_sub (fn' x).1.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
      rw [Bool.eq_iff_iff, Bool.and_eq_true_iff, Bool.or_eq_true_iff, Bool.or_eq_true_iff,
        decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      simp only [pass, hh, or_assoc]

theorem trialW (hk : 0 < k) (hn : W c k n) (fn' : Modulus k n)
    (h₃ : ∀ x, 3 ≤ n x) (z : Fin (2 ^ k)) :
    ∃ d, Step c d (5000*k^4) ∧ B d (fun x => decide (trial k (n x) z.val)) := by
  let t (x : X m) := n x - 1
  have ft : Modulus k t := by
    intro x
    have h := h₃ x
    have hl := (fn' x).2
    unfold t
    omega
  obtain ⟨d,p,ho⟩ := constW c k 1
  obtain ⟨u,q,_,hu⟩ := subW hk (hn.up p) ho fn'.fits
    (fun x => (fn' x).1.trans (fn'.fits x))
  have ht : W u k t := hu.change (by intro x; simp [t, (fn' x).1.le])
  obtain ⟨e,r,hz⟩ := constW u k z.val
  obtain ⟨v,s,hv⟩ := mulW hk (ht.up r) ft (ho.up (q.trans r)) hz (fun x => (ft x).1)
    (fun _ => z.isLt)
  have hr : W v k (fun x => z.val % t x) := hv.change (by intro x; simp)
  obtain ⟨w,l,hw⟩ := addW hk hr (ho.up ((q.trans r).trans s))
  have la : Below (fun x => z.val % t x + 1) n := by
    intro x
    have h := Nat.mod_lt z.val (Nat.zero_lt_of_lt (ft x).1)
    change z.val % t x + 1 < n x
    clear * - h t n h₃
    have hl := h₃ x
    unfold t at h ⊢
    omega
  have ps := (r.trans s).trans l
  have pw := (p.trans q).trans ps
  obtain ⟨y,o,hy⟩ := passW hk (hn.up pw) fn' (ht.up ps) hw la k (ht.up ps) ft.fits
  refine ⟨y,(pw.trans o).bound ?_,hy⟩
  have h (i : ℕ) (hi : i ≤ 4) := Nat.pow_le_pow_right hk hi
  have h₁ := h 1 (by decide)
  rw [pow_one] at h₁
  linarith only [h₁, h 2 (by decide), h 3 (by decide), hk]

theorem allW (hk : 0 < k) (hn : W c k n) (fn' : Modulus k n)
    (h₃ : ∀ x, 3 ≤ n x) (j : ℕ) (z : Fin j → Fin (2 ^ k)) :
    ∃ d, Step c d (1 + 5001*k^4*j) ∧
      B d (fun x => decide (∀ i, trial k (n x) (z i).val)) := by
  induction j with
  | zero =>
    obtain ⟨d,p,ht⟩ := constB c true
    exact ⟨d,p,ht.change (by intro x; simp)⟩
  | succ j ih =>
    obtain ⟨d,p,ht⟩ := ih (fun i => z i.succ)
    obtain ⟨u,q,hu⟩ := trialW hk (hn.up p) fn' h₃ (z 0)
    obtain ⟨v,r,hv⟩ := andB hu (ht.up q)
    refine ⟨v,((p.trans q).trans r).bound ?_,hv.change ?_⟩
    · rw [Nat.mul_succ]
      have h : 1 ≤ k^4 := Nat.one_le_pow _ _ hk
      linarith only [h]
    · intro x
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq, Fin.forall_fin_succ]

theorem inputW (c : Ckt m) (k : ℕ) :
    ∃ d, Step c d k ∧ W d k (fun x => x.val) := by
  have h : ∃ d, Step c d (1*k) ∧ W d k (fun x => x.val) := by
    apply word
    intro i _ u _ _
    by_cases hi : i < m
    · exact single u (.input (.inl ⟨i,hi⟩)) trivial (fun _ => rfl)
    · apply single u (.const false) trivial
      intro x
      exact (Nat.testBit_eq_false_of_lt
        (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)))).symm
  simpa only [one_mul] using h

theorem finalBit (h₂ : B c (fun x => decide (x.val = 2)))
    (h₃ : B c (fun x => decide (3 ≤ x.val)))
    (ho : B c (fun x => decide (x.val % 2 = 1))) (hf : B c f)
    (good : ∀ x : X m, 3 ≤ x.val → x.val % 2 = 1 → (x.val.Prime ↔ f x = true)) :
    ∃ d, Step c d 27 ∧ B d (fun x => decide x.val.Prime) := by
  obtain ⟨d,p,hd⟩ := andB h₃ ho
  obtain ⟨u,q,hu⟩ := andB hd (hf.up p)
  obtain ⟨v,r,hv⟩ := binary (h₂.up (p.trans q)) hu (fun i j => i || j)
  refine ⟨v, (p.trans q).trans r, hv.change ?_⟩
  intro x
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨⟨hl,ht⟩,he⟩)
    · rw [h]; exact Nat.prime_two
    · exact (good x hl ht).mpr he
  · intro hp
    rcases hp.eq_two_or_odd with he | he
    · exact Or.inl he
    · have hl : 3 ≤ x.val := by have := hp.two_le; omega
      exact Or.inr ⟨⟨hl,he⟩,(good x hl he).mp hp⟩

theorem build (c : Ckt m) :
    ∃ d, Step c d (20000*(m+3)^5) ∧ B d (fun x => decide x.val.Prime) := by
  let k := m+3
  have hk : 0 < k := by unfold k; omega
  have he : 2 ^ k = 2 ^ m * 8 := by unfold k; rw [pow_add] <;> rfl
  have hm : 0 < 2 ^ m := by positivity
  have fx : Fits k (fun x : X m => x.val) := by
    intro x
    have h : x.val < 2 ^ m := x.isLt
    dsimp only
    omega
  obtain ⟨d,p,hx⟩ := inputW c k
  obtain ⟨u,q,ht⟩ := constW d k 2
  obtain ⟨e,r,h₂⟩ := eqW hk (hx.up q) ht fx (by intro; clear * - he hm; dsimp only; omega)
  obtain ⟨v,s,hv⟩ := constW e k 3
  have qs := (q.trans r).trans s
  obtain ⟨w,t,h₃,_⟩ := subW hk (hx.up qs) hv fx (by intro; clear * - he hm; dsimp only; omega)
  obtain ⟨y,l,hy⟩ := muxW h₃ (hx.up (qs.trans t)) (hv.up t)
  let n (x : X m) := if decide (3 ≤ x.val) then x.val else 3
  have fn' : Modulus k n := by
    intro x
    have h : x.val < 2 ^ m := x.isLt
    clear * - h he hm n
    simp only [n, decide_eq_true_eq]
    split <;> omega
  have hbig : ∀ x, 3 ≤ n x := by
    intro x
    simp only [n, decide_eq_true_eq]
    split <;> first | assumption | exact le_rfl
  obtain ⟨a,ha⟩ := advice m
  obtain ⟨z,o,hz⟩ := allW hk hy fn' hbig (3*k) a
  have toZ := (t.trans l).trans o
  have fromD := qs.trans toZ
  obtain ⟨b,hb,hout⟩ := finalBit (h₂.up (s.trans toZ)) (h₃.up (l.trans o))
    ((parityB hk hx).up fromD) hz (by
      intro x hl ho
      rw [decide_eq_true_eq]
      simpa only [n, hl, decide_true, if_true, k] using ha x.val x.isLt hl ho)
  refine ⟨b, ((p.trans fromD).trans hb).bound ?_, hout⟩
  change _ ≤ 20000*k^5
  have h := Nat.pow_le_pow_right hk (by decide : 1 ≤ 5)
  rw [pow_one] at h
  linarith only [hk,h]

theorem result (m : ℕ) : ∃ test : List (Gate m),
    0 < test.length ∧ test.length ≤ 5000000 * (m+1)^5 ∧
    (∀ i (hi : i < test.length), test[i].Valid i) ∧
    ∀ z : Fin m → Bool, output test (Sum.elim z z) = true ↔
      ∃ p : ℕ, p < 2 ^ m ∧ p.Prime ∧ ∀ i : Fin m, p.testBit i.val = z i := by
  let c : Ckt m := ⟨[], by simp⟩
  obtain ⟨d,p,i,hi,hr⟩ := build c
  let g : Gate m := .and i i
  have hg : g.Valid d.gates.length := ⟨hi,hi⟩
  refine ⟨(push d g hg).gates, by simp [push], ?_, (push d g hg).valid, ?_⟩
  · have hl : d.gates.length ≤ 20000*(m+3)^5 := by simpa [c] using p.cost
    have h := Nat.pow_le_pow_left (show m+3 ≤ 3*(m+1) by omega) 5
    rw [mul_pow] at h
    have h₁ : 1 ≤ (m+1)^5 := Nat.one_le_pow _ _ (by omega)
    simp only [push, List.length_append, List.length_cons, List.length_nil]
    linarith only [hl,h,h₁]
  · intro z
    obtain ⟨x,rfl⟩ := (bitsBij m).surjective z
    have ho : output (push d g hg).gates (Sum.elim (bits x) (bits x)) =
        decide x.val.Prime := by
      simp only [push, output, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Array.back?_push]
      change ((run d x)[i]?.getD false && (run d x)[i]?.getD false) = _
      rw [hr]
      simp
    rw [ho, decide_eq_true_eq]
    refine ⟨fun h => ⟨x.val,x.isLt,h,fun _ => rfl⟩, ?_⟩
    rintro ⟨a,ha,hp,hb⟩
    have h : (⟨a,ha⟩ : X m) = x := (bitsBij m).injective (funext hb)
    rw [← h]
    exact hp

end
end PrimeCircuit

theorem OMA.solution : OMA.R_mo_381384_R2.H2 := by
  exact ⟨5000000, 5, PrimeCircuit.result⟩
