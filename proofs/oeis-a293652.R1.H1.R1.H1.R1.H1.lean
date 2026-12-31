import OMAReductions.R_oeis_a293652_R1_H1_R1_H1_R1
namespace Window

def rep (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => let x := rep p n; x ||| (x <<< (p <<< n))

theorem periodic (p n i : ℕ) :
    (rep p n).testBit i = true ↔ p ∣ i ∧ i < p * 2^n ∨ i = 0 := by
  induction n generalizing i with
  | zero =>
    simp only [rep, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    exact ⟨Or.inr, fun h => h.elim (fun ⟨d,l⟩ => by
      by_contra e
      exact l.not_ge (Nat.le_of_dvd (by omega) d)) id⟩
  | succ n ih =>
    rw [rep, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, ih, ih, pow_succ, ← mul_assoc]
    have d : p ∣ p * 2^n := dvd_mul_right _ _
    by_cases e : i ≥ p * 2^n
    · have f := Nat.dvd_sub_iff_left e d
      have g : i - p * 2^n = 0 → p ∣ i := fun h => by rwa [show i = p * 2^n by omega]
      have z : i = 0 → p ∣ i := fun h => by simp [h]
      grind
    · omega

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => (x &&& 17179869183) :: unpack n (x >>> 34)

def factor (u : ℕ) := u >>> 17
def inv (u : ℕ) := u &&& 131071
def mask (l u : ℕ) :=
  let p := factor u
  let m := l / p + 1
  let k := Nat.log2 m
  let x := rep p k
  x ||| (x <<< (p * (m + 1 - 2^k)))

def strike (l a r u : ℕ) :=
  mask l u >>> ((a + r * inv u) % factor u)

def union (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | v::vs => f v ||| union f vs

def scan (f : ℕ → ℕ) (vs : List ℕ) :=
  union (fun x => union f (unpack 100 x)) vs

def good (b u : ℕ) : Bool :=
  let p := factor u
  7 ≤ p && p ≤ b && (30 * inv u) % p == 1

def cover (b : ℕ) (vs : List ℕ) : Bool :=
  let init := 127 ||| union (fun j => let p := j+2; rep p (17 - Nat.log2 p) <<< (2*p)) (List.range 350)
  let ones := (1 <<< (b+1)) - 1
  (vs.all (fun v => (unpack 100 v).all (good b))) &&
    (((init ||| scan (fun u => 1 <<< factor u) vs) &&& ones) == ones)

theorem bits (f : ℕ → ℕ) (vs : List ℕ) (i : ℕ) :
    (union f vs).testBit i = true ↔ ∃ v ∈ vs, (f v).testBit i = true := by
  induction vs with
  | nil => simp [union]
  | cons v vs ih => simp [union, ih]

theorem scan_bits (f : ℕ → ℕ) (vs : List ℕ) (i : ℕ) :
    (scan f vs).testBit i = true ↔ ∃ v ∈ vs, ∃ u ∈ unpack 100 v, (f u).testBit i = true := by
  simp only [scan, bits]

theorem hit {l a r i u b : ℕ} (hg : good b u = true) (hi : i < l) :
    (strike l a r u).testBit i = true ↔ factor u ∣ 30*(a+i)+r := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  let p := factor u
  have hp : 0 < p := by unfold p; omega
  let m := l/p+1
  let k := Nat.log2 m
  let j := (a + r * inv u) % p + i
  have h₁ : 2^k ≤ m := Nat.log2_self_le (Nat.succ_ne_zero _)
  have h₂ : m < 2^k * 2 := by rw [← pow_succ]; exact Nat.lt_log2_self
  have h₃ : j < p * (m+1) := by
    have ht := Nat.mod_lt (a + r * inv u) hp
    have hd := Nat.mod_add_div l p
    have hl := Nat.mod_lt l hp
    unfold j m
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  have hm : (mask l u).testBit j = true ↔ p ∣ j := by
    change (rep p k ||| (rep p k <<< (p*(m+1-2^k)))).testBit j = true ↔ _
    have hx : p*(m+1-2^k)+p*2^k = p*(m+1) := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq, periodic, periodic]
    have d : p ∣ p*(m+1-2^k) := dvd_mul_right _ _
    have z : j = 0 → p ∣ j := fun h => by simp [h]
    by_cases e : j ≥ p*(m+1-2^k)
    · have f := Nat.dvd_sub_iff_left e d
      have g : j - p*(m+1-2^k) = 0 → p ∣ j :=
        fun h => by rwa [show j = p*(m+1-2^k) by omega]
      grind
    · have hle : p*(m+1-2^k) ≤ p*2^k := Nat.mul_le_mul_left _ (by omega)
      exact ⟨fun h => h.elim (fun t => t.elim And.left z) (fun t => (e t.1).elim),
        fun h => Or.inl (Or.inl ⟨h, by omega⟩)⟩
  rw [strike, Nat.testBit_shiftRight, hm]
  have he : (30 * inv u) % p = 1 := hg.2
  have he' : 30 * inv u = 1 + p * (30 * inv u / p) := by
    simpa [he] using (Nat.mod_add_div (30 * inv u) p).symm
  have hj : p ∣ j ↔ p ∣ a + r * inv u + i := by
    simp only [j, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]
  rw [hj]
  constructor
  · intro h
    have e : 30*(a + r*inv u + i) = (30*(a+i)+r) + p*(r*(30*inv u / p)) := by
      linear_combination r * he'
    exact (Nat.dvd_add_left (dvd_mul_right p _)).mp (e ▸ dvd_mul_of_dvd_right h 30)
  · intro h
    have e : (30*(a+i)+r)*inv u = a+r*inv u+i + p*((a+i)*(30*inv u / p)) := by
      linear_combination (a+i) * he'
    exact (Nat.dvd_add_left (dvd_mul_right p _)).mp (e ▸ dvd_mul_of_dvd_left h (inv u))

theorem included {b p : ℕ} {vs : List ℕ} (hc : cover b vs = true)
    (hp : p.Prime) (h : 7 ≤ p) (hb : p ≤ b) :
    ∃ v ∈ vs, ∃ u ∈ unpack 100 v, factor u = p := by
  simp only [cover, Bool.and_eq_true, beq_iff_eq] at hc
  have he := congrArg (fun x : ℕ => x.testBit p) hc.2
  have ht : (127 : ℕ).testBit p = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 127 < 2^7 by decide)
      (Nat.pow_le_pow_right (by decide) h))
  simp only [show 1 <<< (b+1) = 2^(b+1) by simp [Nat.shiftLeft_eq], Nat.testBit_and, Nat.testBit_or, ht,
    Bool.false_or, Nat.testBit_two_pow_sub_one, show p < b+1 by omega, decide_true,
    Bool.and_true, Bool.or_eq_true] at he
  rcases he with he | he
  · obtain ⟨j,_,hj⟩ := (bits _ _ _).mp he
    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, periodic] at hj
    have d : j+2 ∣ p := by
      have hd : j+2 ∣ 2*(j+2) := dvd_mul_left _ _
      apply (Nat.dvd_sub_iff_left hj.1 hd).mp
      rcases hj.2 with hj | hj
      · exact hj.1
      · rw [hj]; exact dvd_zero _
    rcases (Nat.dvd_prime hp).mp d with h'|h' <;> omega
  · simpa only [scan_bits, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] using he

def wheel (r : ℕ) := r % 2 != 0 && r % 3 != 0 && r % 5 != 0

def col (vs : List ℕ) (l a r : ℕ) :=
  if wheel r then ((1 <<< l)-1) ^^^ scan (strike l a r) vs else 0

theorem col_spec {vs : List ℕ} {b l a i r : ℕ} (hc : cover b vs = true)
    (hb : 6 ≤ b) (hlo : b < 30*a) (hhi : 30*(a+l) ≤ b*b)
    (hi : i < l) (hr : r < 30) :
    (col vs l a r).testBit i = true ↔ Nat.Prime (30*(a+i)+r) := by
  let n := 30*(a+i)+r
  have h1 : b < n := by unfold n; omega
  have h2 : n < b*b := by unfold n; omega
  have h0 : 0 < n := by omega
  have tr : wheel r = true ↔ ¬2 ∣ n ∧ ¬3 ∣ n ∧ ¬5 ∣ n := by
    simp only [wheel, Bool.and_eq_true, bne_iff_ne, Nat.dvd_iff_mod_eq_zero, n]
    omega
  have hm := Nat.minFac_dvd n
  have hm' := Nat.minFac_prime (show n ≠ 1 by omega)
  change _ ↔ Nat.Prime n
  by_cases hw : wheel r = true
  · rw [col, if_pos hw, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow_sub_one, decide_eq_true hi]
    simp only [Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, scan_bits]
    constructor
    · intro h
      by_contra hn
      have hl : 7 ≤ n.minFac := by
        have ht := tr.mp hw
        have he : ∀ x : ℕ, x < 7 → x.Prime → x = 2 ∨ x = 3 ∨ x = 5 := by
          intro x hx; interval_cases x <;> decide
        by_contra! e
        rcases he _ e hm' with e|e|e <;> rw [e] at hm <;> tauto
      have hu : n.minFac ≤ b := by
        have e := Nat.minFac_sq_le_self h0 hn
        nlinarith
      obtain ⟨v,hv,u,hu',hf⟩ := included hc hm' hl hu
      have hg := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hc).1 _ hv) _ hu'
      exact h ⟨v,hv,u,hu',(hit hg hi).mpr (hf.symm ▸ hm)⟩
    · rintro hn ⟨v,hv,u,hu',hd⟩
      have hg := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hc).1 _ hv) _ hu'
      have e := (Nat.dvd_prime hn).mp ((hit hg hi).mp hd)
      simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
      omega
  · rw [col, if_neg hw, Nat.zero_testBit]
    have hh : ¬ n.Prime := by
      intro hn
      apply hw
      apply tr.mpr
      exact ⟨fun h => by have := (Nat.dvd_prime hn).mp h; omega,
        fun h => by have := (Nat.dvd_prime hn).mp h; omega,
        fun h => by have := (Nat.dvd_prime hn).mp h; omega⟩
    simp [hh]


def inc (w : ℕ) (ds : List ℕ) : List ℕ :=
  if w == 0 then ds else
  match ds with
  | [] => [w]
  | x::xs => (w ^^^ x) :: inc (w &&& x) xs

def val (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => (d.testBit i).toNat + 2 * val i ds

theorem inc_spec (w i : ℕ) (ds : List ℕ) :
    val i (inc w ds) = (w.testBit i).toNat + val i ds := by
  induction ds generalizing w with
  | nil =>
    rw [inc]
    split
    · simp_all
    · simp [val]
  | cons x xs ih =>
    rw [inc]
    split
    · simp_all
    · simp only [val, ih, Nat.testBit_and, Nat.testBit_xor]
      cases w.testBit i <;> cases x.testBit i <;> simp; omega

def acc (j : ℕ) (ds : List ℕ) : List ℕ → List ℕ
  | [] => ds
  | w::ws => inc (w <<< j) (acc j ds ws)

theorem acc_spec (i j : ℕ) (ds ws : List ℕ) :
    val i (acc j ds ws) = val i ds + (ws.map (fun w => ((w <<< j).testBit i).toNat)).sum := by
  induction ws with
  | nil => simp [acc]
  | cons w ws ih => rw [acc, inc_spec, ih, List.map_cons, List.sum_cons]; omega

def counts (cs : List ℕ) : ℕ → List ℕ
  | 0 => acc 0 [] cs
  | t+1 => acc (t+1) (counts cs t) cs

def excess : List ℕ → ℕ
  | _::_::_::b::c::ds => (b &&& c) ||| union id ds
  | _ => 0

theorem pos_val (i : ℕ) (ds : List ℕ) :
    (union id ds).testBit i = true ↔ 0 < val i ds := by
  induction ds with
  | nil => simp [val, union]
  | cons d ds ih =>
    simp only [union, Nat.testBit_or, Bool.or_eq_true, id_eq, ih, val]
    cases d.testBit i <;> simp

theorem over_spec (i : ℕ) (ds : List ℕ) :
    (excess ds).testBit i = true ↔ 24 ≤ val i ds := by
  have lim (w : ℕ) : (w.testBit i).toNat ≤ 1 := by cases w.testBit i <;> decide
  cases ds with
  | nil => simp [excess, val]
  | cons x ds =>
    have a := lim x
    cases ds with
    | nil => simp [excess, val]; omega
    | cons y ds =>
      have b := lim y
      cases ds with
      | nil => simp [excess, val]; omega
      | cons z ds =>
        have c := lim z
        cases ds with
        | nil => simp [excess, val]; omega
        | cons u ds =>
          have d := lim u
          cases ds with
          | nil => simp [excess, val]; omega
          | cons v ds =>
            simp only [excess, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and,
              Bool.and_eq_true, pos_val, val]
            cases u.testBit i <;> cases v.testBit i <;> simp <;> omega

def cols (vs : List ℕ) (l a : ℕ) := (List.range 30).map (col vs l a)

theorem count_spec {vs : List ℕ} {b l a i : ℕ} (hc : cover b vs = true)
    (hb : 6 ≤ b) (hlo : b < 30*a) (hhi : 30*(a+l) ≤ b*b)
    (hi : i < l) (t : ℕ) (ht : t ≤ i) :
    val i (counts (cols vs l a) t) + Nat.count Nat.Prime (30*(a+i-t)) =
      Nat.count Nat.Prime (30*(a+i+1)) := by
  have aux (j : ℕ) (hj : j ≤ i) (n : ℕ) (hn : n ≤ 30) :
      (((List.range n).map (col vs l a)).map (fun w => ((w <<< j).testBit i).toNat)).sum +
        Nat.count Nat.Prime (30*(a+i-j)) = Nat.count Nat.Prime (30*(a+i-j)+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, Nat.add_succ,
          Nat.count_succ]
      have h := col_spec (r := n) (i := i-j) hc hb hlo hhi (by omega) (by omega)
      rw [show a+(i-j) = a+i-j by omega] at h
      simp only [List.map_singleton, List.sum_singleton, Nat.testBit_shiftLeft,
        decide_eq_true hj, Bool.true_and]
      have e := ih (by omega)
      simp only [Nat.testBit_shiftLeft, decide_eq_true hj, Bool.true_and] at e
      cases h' : (col vs l a n).testBit (i-j) <;> simp [h'] at h <;> simp only [h, ↓reduceIte, Bool.toNat_false, Bool.toNat_true] <;> omega
  induction t with
  | zero =>
    rw [counts, acc_spec, val, zero_add, cols, aux 0 (by omega) 30 le_rfl]
    congr 1
  | succ t ih =>
    rw [counts, acc_spec]
    have he := aux (t+1) ht 30 le_rfl
    rw [show 30*(a+i-(t+1))+30 = 30*(a+i-t) by omega] at he
    specialize ih (by omega)
    unfold cols at *
    omega


def width (u : ℕ) := u &&& 31
def cost (u : ℕ) := (u >>> 5) &&& 2047
def gap (u : ℕ) := u >>> 16

def legal (p₀ u : ℕ) : Bool :=
  let t := width u
  let w := cost u
  1 ≤ t && t ≤ 21 && 150*t ≤ p₀ && 2 ≤ w && w.primeFactorsList.sum == gap u &&
    p₀*w < (p₀-30*t)*(3*(30*t-3))

def minus (x y : ℕ) : ℕ := x ^^^ (x &&& y)

def gift (cs os : List ℕ) (r u : ℕ) :=
  let j := (gap u + 29 - r)/30
  let s := r + 30*j - gap u
  minus (cs.getD s 0 <<< j) (os.getD (width u) 0)

def missing (cs os ws : List ℕ) (r : ℕ) :=
  if wheel r then minus (cs.getD r 0) (union (gift cs os r) ws) else 0

def check (vs ws : List ℕ) (l a : ℕ) :=
  let cs := cols vs l a
  let os := (List.range 22).map (fun t => excess (counts cs t))
  (union (missing cs os ws) (List.range 30) &&& ((1 <<< l)-1)) >>> 21


theorem minus_spec (x y i : ℕ) :
    (minus x y).testBit i = true ↔ x.testBit i = true ∧ ¬ y.testBit i = true := by
  rw [minus, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> decide

theorem lookup {i n : ℕ} (h : i < n) (f : ℕ → ℕ) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem sound {vs ws : List ℕ} {b l a p₀ : ℕ} (hc : cover b vs = true)
    (hw : ws.all (legal p₀) = true) (hb : 6 ≤ b) (hlo : b < 30*a)
    (hhi : 30*(a+l) ≤ b*b) (hp₀ : p₀ ≤ 30*(a+21)) (he : check vs ws l a = 0) :
    ∀ p : ℕ, 30*(a+21) ≤ p → p < 30*(a+l) → p.Prime →
      ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
        2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3)) := by
  intro p h₁ h₂ hp
  let i := p/30-a
  let r := p%30
  have hr : r < 30 := by unfold r; omega
  have hi : i < l := by unfold i; omega
  have hl : 21 ≤ i := by unfold i; omega
  have ep : 30*(a+i)+r = p := by unfold i r; omega
  let cs := cols vs l a
  let os := (List.range 22).map (fun t => excess (counts cs t))
  have hbit := (col_spec (r := r) hc hb hlo hhi hi hr).mpr (ep.symm ▸ hp)
  have hwheel : wheel r = true := by
    by_contra h
    simp [col, h] at hbit
  have found : (union (gift cs os r) ws).testBit i = true := by
    by_contra h
    have bad : (missing cs os ws r).testBit i = true := by
      rw [missing, if_pos hwheel, minus_spec]
      exact ⟨by unfold cs cols; rwa [lookup hr], h⟩
    have hbad := (bits (missing cs os ws) (List.range 30) i).mpr
      ⟨r, List.mem_range.mpr hr, bad⟩
    have hz := congrArg (fun x : ℕ => x.testBit (i-21)) he
    change ((union (missing cs os ws) (List.range 30) &&& ((1 <<< l)-1)) >>> 21).testBit (i-21) = _ at hz
    rw [Nat.testBit_shiftRight, show 21+(i-21)=i by omega, Nat.testBit_and,
      hbad, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hi] at hz
    simp at hz
  obtain ⟨u,hu,hit⟩ := (bits _ _ _).mp found
  have goodu := List.all_eq_true.mp hw u hu
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at goodu
  rcases goodu with ⟨⟨⟨⟨⟨ht1,ht2⟩,ht3⟩,hw2⟩,hg⟩,hcst⟩
  let t := width u
  let w := cost u
  let j := (gap u + 29 - r)/30
  let s := r + 30*j - gap u
  have hs : s < 30 := by unfold s j; omega
  change (minus (cs.getD s 0 <<< j) (os.getD t 0)).testBit i = true at hit
  rw [minus_spec, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
  have hj : j ≤ i := hit.1.1
  have hprime : Nat.Prime (30*(a+(i-j))+s) := by
    apply (col_spec hc hb hlo hhi (by omega) hs).mp
    have := hit.1.2
    unfold cs cols at this
    rwa [lookup hs] at this
  have small := hit.2
  unfold os at small
  rw [lookup (show t < 22 by unfold t; omega), over_spec] at small
  have hcnt := count_spec hc hb hlo hhi hi t (by unfold t; omega)
  have hupp := Nat.count_strict_mono hp (show p < 30*(a+i+1) by omega)
  have hlow := Nat.count_monotone Nat.Prime (show 30*(a+i-t) ≤ p-30*t by unfold t; omega)
  refine ⟨30*t, w, 30*(a+(i-j))+s, by unfold t; omega, by unfold t; omega,
    ?_, hw2, hprime, ?_, ?_⟩
  · unfold cs at small; omega
  · unfold w s j; unfold j at hj; omega
  · change p₀*w < (p₀-30*t)*(3*(30*t-3)) at hcst
    have ht : 30*t ≤ p₀ := by unfold t; omega
    have hle : w ≤ 3*(30*t-3) := by
      by_contra! ha
      exact hcst.not_ge (Nat.mul_le_mul (Nat.sub_le _ _) ha.le)
    have e := Nat.mul_le_mul_left (p-p₀) hle
    rw [show p-30*t = p₀-30*t + (p-p₀) by omega, Nat.add_mul]
    exact lt_of_eq_of_lt (show p*w = p₀*w + (p-p₀)*w by rw [← Nat.add_mul]; congr 1; omega)
      (Nat.add_lt_add_of_lt_of_le hcst e)


def Span (lo hi : ℕ) : Prop := ∀ p : ℕ, lo ≤ p → p < hi → p.Prime →
      ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
        2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

theorem merge {x y z : ℕ} (a : Span x y) (b : Span y z) : Span x z := by
  intro p hp hq
  by_cases e : p < y
  · exact a p hp e
  · exact b p (by omega) hq

theorem runBlock {vs ws : List ℕ} {b p₀ : ℕ} (hc : cover b vs = true)
    (hw : ws.all (legal p₀) = true) (hb : 6 ≤ b)
    (a l : ℕ) (hlo : b < 30*a) (hhi : 30*(a+l) ≤ b*b) (hp₀ : p₀ ≤ 30*(a+21))
    (he : check vs ws l a = 0) : Span (30*(a+21)) (30*(a+l)) :=
  sound hc hw hb hlo hhi hp₀ he

def little : List ℕ := [4, 2, 5, 2, 3, 2, 8, 2, 7, 2, 3, 2, 5, 2, 15, 2, 3, 2, 4, 2, 2, 2, 3, 2, 4, 2, 2, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 33, 2, 3, 2, 4, 2, 7, 2, 3, 2, 8, 2, 2, 2, 3, 2, 11, 2, 5, 2, 3, 2, 21, 2, 2, 2, 3, 2, 5, 2, 8, 2, 3, 2, 7, 2, 8, 2, 3, 2, 4, 2, 13, 2, 3, 2, 8, 2, 5, 2, 3, 2, 8, 2, 2, 2, 3, 2, 5, 2, 11, 2, 3, 2, 21, 2, 2, 2, 3, 2, 4, 2, 2, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 33, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 35, 2, 3, 2, 4, 2, 2, 2, 3, 2, 4, 2, 5, 2, 3, 2, 8, 2, 2, 2, 3, 2, 5, 2, 13, 2, 3, 2, 21, 2, 11, 2, 3, 2, 8, 2, 7, 2, 3, 2, 8, 2, 5, 2, 3, 2, 8, 2, 2, 2, 3, 2, 5, 2, 8, 2, 3, 2, 4, 2, 2, 2, 3, 2, 7, 2, 17, 2, 3, 2, 21, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 33, 2, 3, 2, 4, 2, 2, 2, 3, 2, 4, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 33, 2, 3, 2, 5, 2, 8, 2, 3, 2, 11, 2, 7, 2, 3, 2, 21, 2, 2, 2, 3, 2, 4, 2, 5, 2, 3, 2, 8, 2, 19, 2, 3, 2, 5, 2, 15, 2, 3, 2, 7, 2, 8, 2, 3, 2, 13, 2, 8, 2, 3, 2, 4, 2, 5, 2, 3, 2, 8, 2, 17, 2, 3, 2, 5, 2, 15, 2, 3, 2, 4, 2, 13, 2, 3, 2, 11, 2, 15, 2, 3, 2, 7, 2, 5, 2, 3, 2, 21, 2, 2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 21, 2, 2, 2, 3, 2, 19, 2, 8, 2, 3, 2, 4, 2, 5, 2, 3, 2, 8, 2, 11, 2, 3, 2, 5, 2, 15, 2, 3, 2, 4, 2, 2, 2, 3, 2, 4, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 35, 2, 13, 2, 3, 2, 5, 2, 15, 2, 3, 2, 4, 2, 17, 2, 3, 2, 7, 2, 15, 2, 3, 2, 4, 2, 5, 2, 3, 2, 8, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 35, 2, 2, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 51, 2, 3, 2, 5, 2, 8, 2, 3, 2, 19, 2, 7, 2, 3, 2, 21, 2, 13, 2, 3, 2, 8, 2, 5, 2, 3, 2, 8, 2, 2, 2, 3, 2, 5, 2, 8, 2, 3, 2, 7, 2, 11, 2, 3, 2, 21, 2, 19, 2, 3, 2, 8, 2, 5, 2, 3, 2, 8, 2, 2, 2, 3, 2, 5, 2, 8, 2, 3, 2, 13, 2, 8, 2, 3, 2, 4, 2, 2, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 33, 2, 3, 2, 5, 2, 7, 2, 3, 2, 21, 2, 2, 2, 3, 2, 4, 2, 11, 2, 3, 2, 8, 2, 5, 2, 3, 2, 8, 2, 2, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 33, 2, 3, 2, 4, 2, 7, 2, 3, 2, 8, 2, 5, 2, 3, 2, 13, 2, 15, 2, 3, 2, 5, 2, 17, 2, 3, 2, 21, 2, 19, 2, 3, 2, 7, 2, 15, 2, 3, 2, 23, 2, 5, 2, 3, 2, 21, 2, 7, 2, 3, 2, 5, 2, 15, 2, 3, 2, 17, 2, 8, 2, 3, 2, 11, 2, 8, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 15, 2, 3, 2, 5, 2, 8, 2, 3, 2, 4, 2, 7, 2, 3, 2, 13, 2, 15, 2, 3, 2, 4, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 33, 2, 3, 2, 7, 2, 13, 2, 3, 2, 21, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 35, 2, 2, 2, 3, 2, 5, 2, 19, 2, 3, 2, 21, 2, 2, 2, 3, 2, 4, 2, 2, 2, 3, 2, 7, 2, 5, 2, 3, 2, 21, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 33, 2, 3, 2, 4, 2, 2, 2, 3, 2, 4, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 33, 2, 3, 2, 4, 2, 2, 2, 3, 2, 4, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29]

def testSmall (p w : ℕ) : Bool :=
  (1 < w && w < p && p%w == 0) ||
    (let d := min (p/5) 22
     let g := w.primeFactorsList.sum
     2 ≤ w && g ≤ p && Nat.Prime (p-g) && p*w < (p-d)*(3*(d-3)))

def validSmall (p : ℕ) : List ℕ → Bool
  | [] => true
  | w::ws => testSmall p w && validSmall (p+1) ws

theorem findSmall {p n : ℕ} {ws : List ℕ} (h : validSmall n ws = true)
    (h1 : n ≤ p) (h2 : p < n+ws.length) : ∃ w, testSmall p w = true := by
  induction ws generalizing n with
  | nil => simp at h2; omega
  | cons w ws ih =>
    rw [validSmall, Bool.and_eq_true] at h
    rw [List.length_cons] at h2
    by_cases e : p=n
    · exact ⟨w, e.symm ▸ h.1⟩
    exact ih h.2 (by omega) (by omega)

set_option maxHeartbeats 0 in
theorem tiny : ∀ p : ℕ, 83 ≤ p → p < 900 → p.Prime →
      ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
        2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3)) := by
  have he : validSmall 83 little = true ∧ 83 + little.length = 900 := by decide +kernel
  intro p h1 h2 hp
  obtain ⟨w,hw⟩ := findSmall he.1 h1 (by omega)
  simp only [testSmall, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  rcases hw with h | hw
  · have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2); omega
  let d := min (p/5) 22
  refine ⟨d,w,p-w.primeFactorsList.sum, by unfold d; omega, by unfold d; omega,
      ?_, hw.1.1.1, hw.1.2, by omega, hw.2⟩
  have hh := Nat.count_add Nat.Prime (p-d) d
  have hh' : Nat.count (fun k => Nat.Prime (p-d+k)) d ≤ d := Nat.count_le _
  rw [Nat.sub_add_cancel (by unfold d; omega)] at hh
  unfold d at *
  omega

def ds : List ℕ := [
  0x119803d0045a00820111804d8043a020b0105806440412014a00fe8004403ee00da00f9802dc03d6013700f38045003be001000e9801b4039e016300e6804900392010300e08003c037600c000db802840362014c00d780444034a019700d1800380332009600c8803f8031a00e100c28003402fe00a600bd8022c02ea011e00b78034002ce000c00b08026402ba008000ad8014402a200bf00a580500027a004a009c803c0026e00c50099802b8024a007f008d80364023200b2008a80274021e0106008680024020e00720080800f001f6009f0078803a401de000800748019401ca00540071800d401be00ab006980330018e00490062800b801820094005f801e4016a00af005980018015a004b00538009c0146007d004e80164012e0092004a800140116003300448008001060053003f8012000e200310036800a000d6001900338013c00ca00400030800dc00b20003002980090009e001d0024800e0008e002d002180098007a003b001d80008006a001700178002c00560021001480068004a0015000f80078003a0001000b8002800260007000880010001a000a00058001c000e0004,
  0x26a80af4099e04a60266800a4098e0212026080470097a03a202588122409520205025180454093a02ec0249811b0091601f8024080dd008fe02d902348067808c6035d022e809e408aa002502278077808920100022280d18088602b3021f809a0085a0188021380cbc084a02a0020d80fe0083200230207805f408120318020380a3407fa03db01fd8008807ea01b701f8805c807ca023501ef80ef807ae01aa01e8803900796026701e3808900772019d01d980374075a025401d48084c0742001f01cb80544071e024101c58080806ee00cf01b980a9406e2022e01b6807c406be017601ad804ec06b200c801aa80a38068e001c019e804c0067600c1019b809dc066a0208019580c400652001b018e802e8062601be01828053c0602011a017c8078805ea01ad017780b5805ce014201718043c05ba0232016b80670059e0018016280410057a01bc015980a700556012801528027805420204014a809fc0526001601468046c050e00970141807b405020196013b8098804d600e301348024004ca01d6012f8056004b20245012b8005004a2010101258022404820147011d808a004720013,
  0x3e780b740f9a01d203e4817e00f86046603dd801080f6a035703cf81d780f3a004103c6817280f1604c703bc80cf40ee601bd03b6812d00ec2003f03ab80ac40eaa01b603a8816700e9e04a103a5810880e8a0707039b806bc0e4e06ea038f80c580e26047b038481b340dfa0290037d806840dee0557037880fbc0dbe0285036c815000da603de036681a4c0d8a02ef035d814a40d7204420356800e40d46026f0350806300d3a05120342809900d060185033f813ec0cf203ab0332805f80cb6039a032a8187c0ca60036032680aec0c92024e0323805dc0c8203f6031e80e240c5e02ae03158090c0c4603e3030f80de00c2e0034030880a840c1a023803038127c0bf605c802f980a500bce03bd02ed800c80baa028702e8808880b9e015b02e5811c40b9203aa02df816380b66021702d6811680b56039702d380cd00b3e003002cc809b40b2a020c02c9805340b1e044302c0800bc0aee020102b2814dc0aba025302ab804fc0aa2035e029780bc00a5204fd0293800b00a360131028b80f9c0a2a0338028880b7c0a1604e00284800ac0a06022c027f8075409fa012a0275800a809c201ca,
  0x56781880158204a9055e80fc0156a06c80555829401552005b054f80f9415320820054b81ad4152605fe054580168150a048f054080f6814fe0273053d8202414ea05ed05378285814ce0482053180f3c14c2026c052b8177014920475051e819f0147205cb05188015c144207c4050f819a41426005604fe816a413ee09a204fa8015413de044e04f580e8c13c6064304ec82614138e077f04d6809081352076804d1815d81336005204c7808ec1312060a04c28159412ee041a04b8808d012d605f704af8014012b2040d04aa80db0129e072304a6817901292054304a1823d0126a02260497817441256053204928235c1246004e048e80fcc120e08ba04828013411f20218047a81b7811de051004748227411c203d9046e80d0011b60211046582200118603cc045f80cd4117a020a04568218c114a03bf044f8080c11360699044180c7c10e20829043480e9410be066b042e8153010b204bb04298203010a20047042081950107e0539041980118105202fe04138079c1046063d041081498102a0045040780df8100a062603fb801100fda02e803f5807640fc2047703ed81e600fa60364,
  0x704818541bfe0abb06fe823701be60d7c06f3814641bca033e06ed81f681baa0d5f06e9801d81b9a05fb06e4814381b8e033706de81f241b6e0d4206d58140c1b4608a306c6813e01b16032906c38297c1b0a089006c081e9c1af2007306b4829201aaa05c706a780c6c1a7e0cce069e801c41a5a0a1a06958215c1a420cb1068f801c01a26030d06878280c1a060c940680801bc19f605a0067b8130419e209ec067581d4819ca0c770671801b8198e0c5a065d812ac197202f8065a826f81966080b064e81280192a07f8064881c7c1912006b0641815b018ee07e5063981c3818da0c0306308122818be02e3062d825e4188202dc061882f24185e00680612811d0182200670605814e0180e046905fd81b2817ea0b8f05f48117817c2078605ee81ae4179e051e05e58114c1786077305dc82d54176e006405cd82ce01732006305c981410171a02b205c48236016f6006205b780aac16ca067505ae8018416ae04ea05a880a90168e0664059f80180165a071405948194c16460ac4058d81340162a02960588821f01606005e05798219415e206ee0576818c415ce0a8a05728017415b20288,
  0x8ac84314228e0d3f08a282bc022720093089681008224e0add088a81d9c22160d1108828269421fa00910879818dc21e203f40873826502192098308608023c21760740085883330215e0a9108528405c2146008e084e81ccc21260cb50848829f8210e0ffa08428023420f6060b083c80f6020e60a6b083483f7420a2093f081f817d4207a03ca081c831c02056008a081281bfc204205ea080f80f0c201e0f8608018177c1ffa0c4207fd8287c1fde008807f481b941fb208fb07e983d301fa2008707dd823a81f6a0f2f07d9802181f5a06cb07d380e9c1f460bfd07d0827981f2a008507bf823201ed6039907b382f3c1eb60ed807ac8020c1ea606a407a7816741e9a039207a3826b41e8608a60798816481e52099a0792822541e2e068a078682e281e1609870783822101df2067d077782dcc1dda0974076d819c01daa0376076882d701d86007e075c815981d6e036f0758825381d36055b074a82cb81d1e08400743801f01cfa0550073a824a01ce2082f0735837c01cba035a072c82c001cae09150725801e81c760ae9071a820341c5e0db60713818881c42034c070e82b481c2e07fc,
  0xa5b823e8296204d40a5084fc4293e00b00a4c823b4291a0d040a3a8131828e20fac0a37833c428d60b920a2c81dd8289a0b810a22802b42876076b0a198332c285e0b700a10822e4283604b109ff81d5427f20f5009f982d3827da134309f5802a827be04a309ec8324827aa0b3d09e181cfc27760c7f09d7802a0273e0f0b09ce831b0272612ec09c88029c2716087809c381ca427020ef409bd82c2826da086b09b481c7826ce048709ae82be426ae12b209a7821782692048009a283b1826860c33099b80290265a0708099383abc263200a30986811c8260e0c0d097e8496c25be123e096881190259a0e6a096084884257e00a0095c82074256a06dc095981174255e0e53094b81b44251e0bc1093e8200c24f206c609398389424e20bae092f81fd824a60b9b092380270248207e9091b837dc24620a4f0915846402452009b091181f70243e06a5090e810e8241a117308fd8372423ea0a2d08f78455823ce07c208eb8287023a2113908e281a102386042508d581ea0234e067908d28107823420d8408cd827e8231a079b08c1835b423020b1608b781e3822d2041008b182c0c22be09d8,
  0xc09849d4300e173a0bff829982fea125e0bf983cac2fd2171d0bf0829642faa0f180be585c002f9200cb0bdf822d42f7212300bd9835b82f4a0a3f0bcf8160c2f3612190bca835742f1a00c90bbd83b7c2eee0d4c0bb1815d42eba0ecc0ba0847502e6600c60b938159c2e4611bd0b87827f82e1205600b7c858d42dee00c40b76821a02dd605590b7283a002dc20cf70b6d858602db200c30b69827902d9e085d0b61833982d7a15fb0b5a8275c2d5e054b0b54839682d3e15de0b4b827282d2608470b3a820f02cde11330b36838d02cd20cb30b2a814d82c9e0e210b228561c2c7a09a30b1c820982c6611050b12802f42c36081b0b0c814a02c2a10ee0b09837ec2c1e0c800b04855342c0e00bc0afb8435c2bae0dd50ae68544c2b8a096f0ae081fe82b7610a90ada831342b360daf0acb830f02b2214d90ac7802e02b0605050abf841ec2afa0d9c0ab5825202ace07d90ab2813f82abe0d890aa481f382a86104d0aa0835d82a7a0c090a9b852082a5607c30a94813c02a4a10360a8f82fe02a2e00b40a88824842a1604e90a828354029ce0d3d0a7182f5829aa09070a6583fc4297a00b1,
  0xdb5803a836ca0bdf0dac8454836aa0f7d0da786998368e0bd20da0819703676113f0d9b83db036621a490d97803a0364a09f40d9181954360a064e0d7f8446435f60f4a0d798039835c6149d0d6b867c835aa00e50d6782e78359206400d5c8675435620b910d5682720355606390d53851bc35260b840d4485160350e10cd0d3e8666c34f600e20d358510434d210ba0d2881890349a142a0d1f80380346a099c0d178504c345a10940d1186510344200df0d0b82644342213fc0d028649c340600de0cfe82d0c33da0eb10ced825ec339e0ea00ce380370336a10480cd883a3c335618d00cd48036c33460b1c0ccc84e80332e10350cc9839f83302095a0cbc8408832b6100f0ca8861e432920af50ca2825103266185c0c988035c32360e3a0c8a860fc31fa0e290c7a8035431d609230c7284c5831be0e180c6c8601431ae00d40c6882b04318e12ff0c608381c317200d30c5982ad0315a05c20c5383e74313a17cb0c4d80348311e05bb0c428379430fe17ae0c3e8034430ee0a9a0c38816d030ce0dd40c2a823b0309a0f640c248370c308617740c1d82a00306e08e10c1a81698303a0a73,
  0xf8081cf03dfa17c20f7b846303dde01080f7181cd43dba138c0f65835603d8e0b490f6281cb83d8217940f5d845a83d5a0d4b0f5084d983d2a01050f47834f83d1207200f38834c43cda0b280f2782c743c9a07120f2485ce03c7a1d3b0f1781c2c3c5617210f12844543c2e0d0a0f0982c1c3c1613070f03844103c021d010efc833f43bea0afc0ef0803fc3bb60cf00eeb82bc43b8a1cc70edb81bbc3b6616c50ed3872a83b4a00fd0ecf833583b3206e80eca85ab83b121c8d0ec3803f03afa0ad00ebd81b843aea12a80eb8842bc3ad200fb0eb1832f03aba06da0ea9842783a9600fa0ea082ae83a7e06d30e9c84a083a6a108d0e9182abc3a4206cc0e8d849bc3a120c950e7c841ac39e61bfc0e708589039920a8e0e5b86f08396a00f50e52857d8394612230e4c86e94391a0a780e4581aa4390210270e398315038aa0c470e2781a6c389615b10e2284014387a00f10e198295c385a159a0e158475c384e0ff40e0c830b43826068d0e0483f8c37ee0a410df7846c437b20a360deb819fc37a2119e0de2803b4377e0c060dd3803b0373a0a200dc883e7c37060bec0dbf8285436e60f8e,
  0x11488049c450e0ca911428203844fe15d9113a8853c44e6012611338201c44c61a5d112783b7844960c93111c8845444620ed1111581fe4444a15a0111084d5c443620f81107831f444121a18110184d1843f6012210fa83adc43e20c7210f4855e843ca133510ee8048443ae0eaa10e384c90438220a110da83170436607dd10d78674c4342011f10cb83144432a07d610c28819c42fa0e8310b98669442be0e7610ad830ec42b207c810a784b804292202d10a0839a4426a1508108984af8421a1ff3107f81ecc41f61949107787f5841da011910738390841c60c0f106283010418607a5105c84a2c416201171055838a041421904104482fb840fa1269103b87d8840d2079010328635840c61483102f8496040a20e01102682f60408e18bf1019837d0405a07821014862a0404e145d100e87c2c40360112100882f083ffe1eee0ff982edc3fd614370ff3848503fc21ed10fe981db43f760dc00fda81d983f5e14110fd287a5c3f3a0db30fcc82e583f2e075f0fc884ff83f0a010d0fbd82e2c3eea181e0fb3804303ea211bf0fa5879003e92010b0f9c85fc03e3617d90f87878183e1a0109,
  0x130a805144c1e107e1305837cc4c0a1d2612fc892d44bee014412f0855dc4bb2014312e7837744b9a08d212de891ec4b620dd212d5873844b3e245e12ce805044b2e104a12c98371c4b1a1cca12c0891044ae608bd12a785e844a96152212a1804f84a7a1023129885e384a4e23ea128c822a04a26177b1283804f04a021009127d8228449ee1c57127a85da049be0d85126e8226849b21c40126b85d54499a23931265804e8498a0fef125d870a4496a14cd125788dd84942088c124d85cbc490a0d64123f86fec48fa171c123c852ac48d60fc812338356448be1709122683eec48861bcd122085bd8487a14891214821c0483222e5120b804d048160869120285b4047f2013311f983e5047de0d2d11f18515847ba22ab11ea83e1c479216aa11e285114477e228e11d882150475a1b5a11d3850d0472a0d0c11c786d0c4706225411b58504846c6012e11ac833d846a61b1511a885978468a012d119a86bf84666164b119784fc0465221fd1193804b0461621e01184804ac46060f2c117b8589445da21c3117283c7c45c20cca116d86ae4457a1aa2115b84eb045460815114f86a2c453a15ec,
  0x14df85ea0535609b914d387fbc5342179714cd8a0e0531e0f3d14c3869345306178614ba847dc52de09ab14b4868e852ca177514ae80584528e1764149f80580524627c414908057c52221f7c148289e9c5206015e147b8263c51da1731146f846d851b60efb146c8262051aa1f4e1460846a4517a0ef0145d82604513e0ee5144b866d451020eda143a85bb450ce11821430825b050ba1ef2142d8663c50a226f91424845d4507e1edb141e865f050620157141087b10503e1969140d85ae85026015614068456c500e0957140187ab44fde114e13f18650c4fa2114113e2864c04f82168713dc8054c4f66113413d783a344f4e191d13ce8992c4f36015213ca8449c4efe262e13bb844684ee60e7713b6878e84ed618f713af805404eaa0e6c13a9824b44e9a18e4139b839844e6a0926138c839584e2e091f137a877784dde1610136e839004daa18981365896004d92014b1361843304d6615ee13568958c4d3e0903134d876644d1e254613418387c4d0208fc133d8617c4cde01481334842944cca0e14132c856ec4ca6250c1325842604c7e1839131d856a84c6a24ef1314837f84c4e08e7,
  0x16d4842f85b421ce616ce867645b120aa016b884ec45aca1cc016b0866dc5a9a0a9216a488ae05a8619a6169d806085a3e2b9e168e806045a0e1984167f8060059de22731674865cc59c62b641670805fc59b6137016678718459961962165b829bc59662245165686544593e13561649870ec590e017c164084d2458ee22171634805ec58b22200162b870545882103a161c87008586a190d16178aad85846102f160b863f0581e0178160484c5457fa1bdc15fc863ac57e62a7c15f584c2057ce101915e684bec577a18c915d4828c0574a217615d186e8c57322a2515cb805d0571a0ff815bd8a82056de0fed15b68288856d2214815aa84b1c569e0a1b15a5884c4567e29ce159e805c456660fd7159882850564e187415898283455f612a01578883b055d618521571805b855ba1293156686104558a016d155d83eac557209f8154e83e80552e20a715458a4805512016b1541849b054e6180e15368a40c54d6016a15328497c54be09e3152a85ff4549e28e61517805a0544a0f74150e86ab0542628ac1500880d053e6016614f6848ac53d20f5e14f18807453ae287214ea8059453861a73,
  0x1893896bc62421bd7188c8068c62122598188186f1861fa2f5b187d8068861de0b6b187286ed461be2f3e186b854a861a20b64186587b9c618e1ba4185f806806172151d185486e4c61462f04184a82d586122253c18428bb9c60fa1503183c8471860e21eae18338bb2860b611bb182c82d2060aa250e181d82d04606e24f718148066c604614dc18068b9cc6002119a17fc879885fea1b2d17f6806645fce14c217ee892c85fb61e4f17e88b8e45f9e019817e182c945f662e1c17d5852a05f4a0b1e17c1891b45f021e1617be86ba45eea019517b7852385eae019417a8852045e9a115817a582c245e8a1df017a086b1c5e5224281793877745e2211421785890445e121dca178286a945dd61db7177386a505da60aed1766876905d862d3417608063c5d6e1121175888f305d4a2d171751806385d3a1433174b82b7c5d2623b51742806345cfe1426173c82b605cde1a50172d82b445cae2387171f843d45c722370171b875145c661a2e17168b28c5c4a13ff170f82b0c5c321d321706806245c0e13f217018437c5c020abc16ef88cac5ba62c4c16e3843245b8a0aae16da8b0bc5b660186,
  0x1a70877dc69a616e41a648a1e0697601c21a578312c694a1dd51a4e80704692e16ca1a4883110691621471a408cb0468da21341a34876cc68c632a41a2b84cc468aa0c361a228ca1c686e0c2f1a0d84c6c68320c281a09883ec681e1d801a0085a2467fa131019f8875bc67d6323019e987578679601ba19e084be8677220c219d6806e4674612ef19d08303067060c0519bf89dec66f21d2b19b98c6f066d6164819b384b6466be208919ad87468668e0bf719a0881d8666a01b51997858b8665612c3199289cd8660e271f197c806cc65e61614197682f8865d22708196884a88659e0bdb196589bc46592202a195b857e865661297195689b68654e1cb4194f806c0653215ed19468801064f615e0193b84a0464ea0bc6193787fc464d61c921931806b864ba15d3192c849d8646a267e19148c1f4643a1260190b8999c642a1fb81904806ac63fe125518fb87e9463da304318ed898e463aa1c3d18e3856486386123f18d88c0246352158518cf8982c63321c1b18c88069c62fe1f5918b98069862da156b18b382e1c62c21f4618ae86fe46296121318a28971862861f33189c8be54625a1208,
  0x1c678627871920d401c628ae18716e01e41c538adbc713201e31c47852f470fa369b1c38852c870de0d2b1c3287fd470be367e1c2b861a870a614a71c2588e9c708e1fe41c208d984706a149c1c1983474704201df1c0587f08700a36271bfb8343c6fe62ae51bf888db86fbe18361bea8ab386f9235ed1bd58d7406f5201db1bd1860706f1a35b31bbf833cc6eea1f6d1bb0833b06eba2a721ba7807606e9217f51ba2851106e7e2a5b1b8d87ce86e0e0cd71b818a8b46e0222d61b7b8d4886dd20cd01b7188b0c6da217c11b66850606d7634e81b5c8074c6d5e140d1b56833086d1e0cbb1b458a7446cda29ba1b35889dc6cc234911b2c85e346ca60cad1b278a68c6c9a22641b1d85e006c6e13e11b1a832986c62298c1b11807386c22223e1b038d0e86c0a01cd1af787a406bce01cc1aee84f006baa22181ae185d306b7e13b51ade832286b6e22051ad084ea86b3629191acc887c86b1e33c61ac6807246b020c7c1abe8a4086af621df1abb879306ae233a91ab7807206aca13941aa88071c6a8228d41a9d878a86a6601c61a9685c2c6a3a1e191a8b8cd486a120c601a7f8782069e216f1,
  0x1e2785874788622261e1a8685c7852261a1e0f8e878782e1a0a1e0883810781a2e0a1e008e80477fe02001dfa857f077c639e41df0807fc77ae15f11de88b770779621e21de1807f8777215e61ddb837bc775a21d11dd38e6a8774a01fd1dcf86758773615db1dc48e634770219c91dbd8378476e221af1daf8571476b22d801da988678768a19af1d9c89608765a01f91d91856bc76420dcc1d8d895bc762239191d818371475fa255c1d798e3f075d619881d72836f875c22d241d6a8e37c759a197b1d5b8e30875520db01d528b3d8750e2cdf1d3c807cc74da0da21d33893f474c621161d2d807c874a215621d258b2c474620d941d158935c744e20f41d0f807c0742a154c1d0983634740638141cfd8648073de24b11cf58834873ca37f71cee8644c739a20c11cdf864187376152b1cd98922c735e20b01cd3807b0734218f91ccd835c4732a24781cc88827c731637a01cc1863b072fa0d6a1cbc8b04072d601ea1cad8afe4729a01e91ca083570727a2be21c97807a0725218c51c92853d072460d551c8e890b072022bb41c7f8906471c62b9d1c708901871ba20391c6b8dbc871aa01e5,
  0x20128a28080422457200d8f7e07ffa3ddb1ff885dc87fd631011ff48a1e87fba02211fe985d9c7f9a30ea1fdf808807f5a28541fc88c2f07f1624021fbe86e0c7ef217461fb38f5287eca021d1faf86dd87eb20ec81fa086da47e7a17301f9d83b047e6e30771f868f3cc7e16021a1f7f83acc7dde3cd61f7386d087dc20eac1f6d89f3c7dae239c1f6486cd47d8a17041f6183a947d7e301b1f5e89ef07d72238b1f508c0107d0e0e971f4089e587cee3c621f328bf587cc627831f2b808507c8223471f1986bd07c5e16cd1f148bea07c4623361f0e8f02c7c2216c21f07839ec7c12274a1f0288c947be616b71ee78bd8c7b9223031ee08083c7b761ac01eda839987b5e27111ed588bc87b3a1ab31ecb8397c7b2226fe1ec2808347af6168b1ebc839607aea2f1e1eb989bac7ade22d01ea186a307a7e16751e9b89b147a6622ae1e968ec8c7a42166a1e8f8390c7a362ed91e8c89ac87a1a02091e818597c79ee228c1e788eba479be2eab1e6e89a3079a202071e6385924797e26791e5a8eabc794e0e271e4b8ea4879120e201e428b99878e21a311e358386478ca26401e2d8e96078a61a24,
  0x220483f8087f241b521f8875c487da18e821f583f6487ce340f21f0899dc879e18dd21e38abb4877a417b21da8755c875e0fcb21d48ab68874a265521c98631c871a33ca21c58ab1c86d2263321ab862c4869e2aa1219c86298866e0faf21998ce14864e40ea2192808f4863e1d16218789800860e023c2178897bc85c61cfc216e83e6885a625de2165808e8858a1cef215a89734853a3312214b896f085224059214487354850a1864214183e1484fa2a1c2139900f084c232e4212d8966884aa401f2129808d8848632cd2117872b884520f7021118a78c843e2578210c8ff94840e329f21028a74083f2023320f98725083de182d20f38a6f48396327120df8fe38837a023120db871e88356299720c983d3482f61c6020bb8600482d6251220b28fcdc82b217f6209f87118827617eb209a8c7f88266294b2090870e4822a293820888937c82163ee02084808ac81f231d0207b8a49481d6022a206f83c8c81b631b9205e8c688816e24ac20588fa2481521c05205183c5481220227204385ea480da1beb203383c1c80c228c6202e891e4808a314620218a2cc807e2468201886f4480560ef9,
  0x23d887c448f4a2d6023cc8098c8f1236d823c38b5348f06288623be9146c8ee21a3223b7842ac8eba026123a8842908e9a36aa23a58b49c8e721edd239a868708e5e369323948a14c8e4644c4238b868448e1e2d0123829129c8df21a062372809748dbe1eb6236a8d9388da62cdb23678a0808d92446d2363809708d62280f23548096c8d3a107a2346910cc8d16025a2340867688cfe1073233d8d8248cf22ca2232e8d7c88c8a19c42321841948c7a2c7c231c89f2c8c6643dc2313866e48c4a105e2309809588c1219ae23018d6b48c022c5622fb90e888bea025522f7879388bc62c4322ec90e148b8e357f22dd90da08b5e198d22d6841088b46277622c7840ec8afe432e22be809448aee1e1a22b090c448aaa196c22a9840b48a92274322a08093c8a62350c229589cc88a2634f522888aef88a0a024d227d8652c89f21018226d8404489ae34c722648092c897e1935225e84028895a4263225580928894a1dbf2250864a8891e424622418647c88de024822328645088b226bb22299083088a20247222587660888a0fee221f8ace4887626aa2214863f88846343d220b90748881618f3,
  0x25f48839497ca1bd425f1846d497be3a2b25ee8c03097b22afb25e588360977e2ff925dd8aba8976a492f25d980a18975a20cb25c28e79896ee028425b686ea096ca2fc025ac80a0c969239b825a18aa9896760282259886e48964a2a95258f9227896261b8725868e62896162f8725838aa1095de397325768bdd095b62070256a845d8958a48472561809f895622f4e25478a9009512480d2543809f095022049253e86d4094d647f0252e8456894ae2f152522880bc94821b3a251c8bc0894461b2f250e8e348941e027825018451493ce1b1924f2844f893c238a424ef8bb2493a6027624da809d493561b0324cb809d092e61fd424b68448892d2384824b18a65892aa1fc724a28a614927a0271249b87ee892562e57248f809c092321fad24868b91092064694247b86b0491de2e312472919dc919a2941245c843e091421f79244d843c4912e37a7243c8de4090da46032435809a890b63779242c8b74890aa28fd242387d48907a3762241891724903a2dac240c8a36c902645ac240587ce0900e1a6924008dcd08ff628ca23f687cac8fc22d8623ee8a2e48f961a5323e18b5cc8f7e28a8,
  0x27d2874d09f2202a727c3874a49f0a128e27c08f3d09ef62d0a27ba9333c9eda226b27b384a1c9ec63cdd27a484a009e7e2ce82796874209e4a3220278c80a8c9e123c9827838c8349df602a227748c7e89dae222a2768849909d9a3c6a2760930849d6a1cdc2759849749d5e3c53275080a7c9d362210274a849589d223c3c27458b2089d0a4be7273c873189cce4bca272f887d89ca6319b27278b1809c7a1cb0271b8efdc9c6a3188271592e409c3a123a270c8ef809c2e3175270580a689c0a21cf26fd8ef249bf2316226f680a649bc2122c26eb8b0709b9e029826e4886d49b664b1c26d880a5c9b362bfa26ca92bfc9b1a219b26c18edb49b02311626b58718c9aca3b5626ac92b149aa2218126a08af1c9a6621742697871349a523b2826938c3749a3602922687847ec9a0a2ba5267e80a4499e61c372678847d099ce2b94267092944999a30a4264c8705899263ab526468ad8498fe2126263c8476098e6306b263380a3098c22119262b8ea1c98aa305826259270098662b2e26169268c98421bea260d8e964982a2b1d260792618981a02892603883c8980211bc25fb8ac3097e24969,
  0x29cc8d3c8a72a2f5d29c794318a70e243229c187a7ca702137c29b184dd4a6ba34cc29a589060a68e1e8929a284db8a6823fd429918fef4a63a2f19298a80b14a5fe2f08297584d64a5ca3480296d94060a5923f7829638d1b4a5862ee6295d80b08a5621e5229558fd84a54a2ed5294e80b04a52e23ca29498791ca5024fc1293984cf4a4da3434293080afca4962ea2292293e1ca48602be291393da8a43e2396290d8786ca4321328290a8fbb8a42633fb290493d34a3ee3ed728fa8cfa0a3c6237c28ef87814a3a62e5e28e580ae8a3821dfa28dc8cf08a34e236228d1877bca342130c28cb8b8f0a31e02b828c488d54a2f22e2b28b880adca2921dce28a384bdca26a02b528928f8d8a2463363288b80ad0a22223212886876e0a21612e928838f87ca1f64e482877876b4a1da12e228718b758a1aa230728648cca8a16e22fa2850937c4a13e02b0284984b34a1064dd4283b87604a0e23dac28298f654a08e4d9a282280ab4a07e22c6281a8f5f8a0524d7d280e87580a03612b1280188ab09ffe1d5527fe84aa89fb63d3927ec8ca489f9e4d2627dd8c9fc9f6e2d2c27d780aa09f522285,
  0x2baf8518cae9a02e92ba389748ae4614552b8f90b2cae26542c2b85896e0ae0e1fe92b8285138ae0242b42b7f8dc64ade602e62b738511cadaa02e52b5889644ad5a1fc82b4d94ee0ad1e1fbd2b46850c8ad1242582b418c418acea25772b3887ec8acd642412b2f94df8acba02e12b26908a8ac9636a72b1f80b80ac72255d2b1985074ac5e42132b1194d10ac2e1f912b0a85058ac1e36812b058c308abfa25432af990794abda30b12af394c28abb214082ae494bb4ab6e41b72ad88c23cab5202db2acb8d8d4ab0a250f2abc8d888aade52962ab389408aac61f4f2aad8d83caaa252792aa780b60aa7a35fc2a9c8c12caa5624e82a9387ce4aa36303a2a868936caa0e13d72a7e8c0a4a9ee52222a7587c8ca9d213d02a6f8c060a9a224c12a628d6c0a96624b42a54903a0a93a51cb2a4887c08a91e13bb2a3884ed0a8da40ba2a358d5dca8c251912a2f80b40a8aa1eec2a2984eb4a8922fc32a2080b3ca87624802a1b87b84a86a13a62a0c87b58a82640752a088d4f8a81a2fa129ff89198a7f61ecb29fa90178a7e6352b29f78be40a7d2511d29ed84e44a772403029d580b28a73e1383,
  0x380010000e0004000380010000e0004000380010b602153c2d7e91708b5f6399f2d7780c20b5ca21542d6995f30b576336a2d54884f8b546457d2d508e598b53a33592d4a80c14b50a45662d3f8cd20b4ee03042d339153cb4b657582d2685448b47603022d178542cb452391a2d0f95c78b42e270a2d098841cb42215042d0691428b40257012cff80c00b3ea20fc2cf9853f4b3da38f42cf48cbccb3c656e42ced89bc0b3a244dc2cde89b8cb36644c52cd88e338b33e26d62ccc853a0b312568d2cbd85384b2ea38a82cae85368b2ae38952ca69594cb29602fa2ca289abcb24214cc2c8d8e1bcb22e327c2c8185314b1fe443b2c7c8c9acb1e202f72c6f8e124b1aa55df2c6980bd8b18e14b72c608e0d8b17a32492c5a80bd4b15620832c54852c0b14638232c4b80bd0b11a20782c3d95620b0e626542c37881b4b0da14a22c2e955acb0b602f22c2a8991cb05a439a2c158df5cb04e31f42c0a88130b01e43832c068df10b00655142bf78dec4afca54f72be990d54afa2379e2be280bb4af6a433e2bd78c6c0af5254bd2bd0897e4af1202eb2bbe851a8aeee37652bb69520caec2200a]

def ws : List ℕ := [131137, 262273, 393473, 524769, 656033, 787553, 918561, 1049825, 1181729, 1312353, 1443617, 1575906, 1706145, 1838690, 1971234, 2099938, 2231202, 2364258, 2497315, 2624994, 2758435, 2887522, 3018786, 3152611, 3281314, 3415395, 3549476, 3675106, 3809572, 3944037, 4068899, 4200163, 4335140, 4470117, 4593955, 4729316, 4856483, 4987747, 5123493, 5259238, 5381539, 5517669, 5644067, 5780453, 5916839, 6037860, 6174630, 6311400, 6462414, 6562916, 6700198, 6825444, 6956708, 7094374, 7219236, 7350500, 7488551, 7613028, 7751335, 7889641, 8040752, 8166254, 8304561, 8531877, 8671080, 8794405, 8933864, 9073323, 9188197, 9319461, 9459432, 9599403, 9747569, 9879346, 9975782, 10107046, 10247785, 10388524, 10500838, 10641961, 10783085, 10894630, 11036138, 11157158, 11298922, 11440686, 11550950, 11693098, 11835246, 11944743, 12076007, 12218667, 12361327, 12732327, 12863591, 13007019, 13126119, 13257383, 13401196, 13545008, 14044968, 14189548, 14334129, 14832552, 14977901, 15095080, 15226344, 15372077, 15488872, 15634862, 15780851, 15882665, 16013929, 16160430, 16306931, 16670249, 16817391, 16964532, 17064041, 17211567, 17359093, 17457833, 17605743, 17753653, 17851626, 17982890, 18131312, 18376682, 18525488, 18639210, 18770474, 18919664, 19426794, 19576625, 20345643, 20496370, 20608171, 20739435, 20890546, 21001963, 21153330, 21920812, 22073075, 22314604, 22467251, 22970924, 23102188, 23255604, 23364716, 23518388, 23758509, 23912565, 24283565, 24438133, 24677357, 24832309, 25071149, 25333677, 25727470, 26252526, 26515054, 27040110, 27696431, 27827695, 28484015, 28615279, 29009071, 29271599, 29665392, 30190448, 30452976, 30584240, 30846768, 31634353, 32159409, 32421937, 32946993, 33209521, 33603314, 34390898, 34522162, 35703539, 36097331, 36753651, 37147443, 37541236, 37672500, 38066292, 38722612, 39116404, 39510197, 39641461, 40035253, 40429045, 40691573, 40822837]

def dsA : List ℕ := [
  0x380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010009e001d0024800e0008e002d002180098007a003b001d80008006a001700178002c00560021001480068004a0015000f80078003a0001000b8002800260007000880010001a000a00058001c000e0004]

def wsA : List ℕ := [131137, 262273, 393473, 524769, 656033, 787553, 918561, 1049825, 1181729, 1312353, 1443617, 1575906, 1706145, 1838690, 1971235, 2099938, 2231202, 2364258, 2497315, 2624994, 2758435, 2887522, 3018786, 3152611, 3281314, 3415396, 3549477, 3675106, 3809572, 3944038, 4068899, 4200163, 4335141, 4593955, 4729317, 4856483, 4987747, 5123493, 5381540, 5517670, 5644068, 5780454, 6037860, 6562916, 6825444, 6956709, 7219237, 7350501, 7613029, 8531878, 8794406, 9188198, 9319462]

def dsB : List ℕ := [
  0x380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e0004000380010000e000400038001002ba008000ad8014402a200bf00a580500027a004a009c803c0026e00c50099802b8024a007f008d80364023200b2008a80274021e0106008680024020e00720080800f001f6009f0078803a401de000800748019401ca00540071800d401be00ab006980330018e00490062800b801820094005f801e4016a00af005980018015a004b00538009c0146007d004e80164012e0092004a800140116003300448008001060053003f8012000e200310036800a000d6001900338013c00ca00400030800dc00b20003002980090009e001d0024800e0008e002d002180098007a003b001d80008006a001700178002c00560021001480068004a0015000f80078003a0001000b8002800260007000880010001a000a00058001c000e0004]

def wsB : List ℕ := [131137, 262273, 393473, 524769, 656033, 787553, 918561, 1049825, 1181729, 1312353, 1443617, 1575906, 1706145, 1838690, 1971234, 2099938, 2231202, 2364258, 2497315, 2624994, 2758435, 2887522, 3018786, 3152611, 3281314, 3415395, 3549476, 3675106, 3809572, 3944037, 4068899, 4200163, 4335140, 4470117, 4593955, 4729316, 4856483, 4987747, 5123493, 5259238, 5381539, 5517669, 5644067, 5780453, 5916839, 6037860, 6174630, 6311400, 6462416, 6562916, 6700198, 6825444, 6956708, 7094374, 7219236, 7350500, 7488551, 7613028, 7751335, 7889642, 8040754, 8166255, 8304562, 8531877, 8671080, 8794405, 8933864, 9073323, 9188197, 9319461, 9459433, 9599404, 9747571, 9879347, 9975782, 10107046, 10247785, 10388525, 10500838, 10641962, 10783086, 10894630, 11036138, 11157158, 11298922, 11440687, 11550951, 11693099, 11835247, 11944743, 12076007, 12218667, 12361328, 12732327, 12863591, 13007020, 13126119, 13257383, 13401196, 13545009, 14044968, 14189549, 14334131, 14832552, 14977902, 15095080, 15226345, 15372078, 15488873, 15634862, 15780853, 15882665, 16013929, 16160431, 16306933, 16670249, 16817392, 17064042, 17211568, 17457834, 17605744, 17851626, 17982890, 18131313, 18376682, 18525489, 18639210, 18770475, 18919666, 19426795, 19576626, 20345643, 20496371, 20608172, 20739436, 20890548, 21001964, 21153332, 21920812, 22073077, 22314605, 22467253, 22970925, 23102189, 23364717, 23758509, 24283566, 24677358, 25071150, 25333678, 25727470, 26252527, 26515055, 27040111, 27696432, 27827696, 28484016, 28615280, 29009072, 29271601, 29665393, 30190449, 30452977, 30584241, 30846770, 31634354, 32159410, 32421939, 32946995, 33209523, 33603315, 34390900, 34522164, 35703541, 36097333, 36753653, 37147445]

set_option maxHeartbeats 0 in
theorem verified : Span 83 542714610 := by

  have e : Span 83 900 := tiny
  have hA : cover 80 dsA = true := by decide +kernel
  have wA : wsA.all (legal 900) = true := by decide +kernel
  have vA : check dsA wsA 201 9 = 0 := by decide +kernel
  have rA := runBlock hA wA (by decide) 9 201 (by decide) (by decide) (by decide) vA
  have hB : cover 350 dsB = true := by decide +kernel
  have wB : wsB.all (legal 6300) = true := by decide +kernel
  have vB : check dsB wsB 3811 189 = 0 := by decide +kernel
  have rB := runBlock hB wB (by decide) 189 3811 (by decide) (by decide) (by decide) vB
  have h : cover 23297 ds = true := by decide +kernel
  have w : ws.all (legal 120000) = true := by decide +kernel
  have v0 : check ds ws 262144 3979 = 0 := by decide +kernel
  have r0 := runBlock h w (by decide) 3979 262144 (by decide) (by decide) (by decide) v0
  have v1 : check ds ws 262144 266102 = 0 := by decide +kernel
  have r1 := runBlock h w (by decide) 266102 262144 (by decide) (by decide) (by decide) v1
  have v2 : check ds ws 262144 528225 = 0 := by decide +kernel
  have r2 := runBlock h w (by decide) 528225 262144 (by decide) (by decide) (by decide) v2
  have v3 : check ds ws 262144 790348 = 0 := by decide +kernel
  have r3 := runBlock h w (by decide) 790348 262144 (by decide) (by decide) (by decide) v3
  have v4 : check ds ws 262144 1052471 = 0 := by decide +kernel
  have r4 := runBlock h w (by decide) 1052471 262144 (by decide) (by decide) (by decide) v4
  have v5 : check ds ws 262144 1314594 = 0 := by decide +kernel
  have r5 := runBlock h w (by decide) 1314594 262144 (by decide) (by decide) (by decide) v5
  have v6 : check ds ws 262144 1576717 = 0 := by decide +kernel
  have r6 := runBlock h w (by decide) 1576717 262144 (by decide) (by decide) (by decide) v6
  have v7 : check ds ws 262144 1838840 = 0 := by decide +kernel
  have r7 := runBlock h w (by decide) 1838840 262144 (by decide) (by decide) (by decide) v7
  have v8 : check ds ws 262144 2100963 = 0 := by decide +kernel
  have r8 := runBlock h w (by decide) 2100963 262144 (by decide) (by decide) (by decide) v8
  have v9 : check ds ws 262144 2363086 = 0 := by decide +kernel
  have r9 := runBlock h w (by decide) 2363086 262144 (by decide) (by decide) (by decide) v9
  have v10 : check ds ws 262144 2625209 = 0 := by decide +kernel
  have r10 := runBlock h w (by decide) 2625209 262144 (by decide) (by decide) (by decide) v10
  have v11 : check ds ws 262144 2887332 = 0 := by decide +kernel
  have r11 := runBlock h w (by decide) 2887332 262144 (by decide) (by decide) (by decide) v11
  have v12 : check ds ws 262144 3149455 = 0 := by decide +kernel
  have r12 := runBlock h w (by decide) 3149455 262144 (by decide) (by decide) (by decide) v12
  have v13 : check ds ws 262144 3411578 = 0 := by decide +kernel
  have r13 := runBlock h w (by decide) 3411578 262144 (by decide) (by decide) (by decide) v13
  have v14 : check ds ws 262144 3673701 = 0 := by decide +kernel
  have r14 := runBlock h w (by decide) 3673701 262144 (by decide) (by decide) (by decide) v14
  have v15 : check ds ws 262144 3935824 = 0 := by decide +kernel
  have r15 := runBlock h w (by decide) 3935824 262144 (by decide) (by decide) (by decide) v15
  have v16 : check ds ws 262144 4197947 = 0 := by decide +kernel
  have r16 := runBlock h w (by decide) 4197947 262144 (by decide) (by decide) (by decide) v16
  have v17 : check ds ws 262144 4460070 = 0 := by decide +kernel
  have r17 := runBlock h w (by decide) 4460070 262144 (by decide) (by decide) (by decide) v17
  have v18 : check ds ws 262144 4722193 = 0 := by decide +kernel
  have r18 := runBlock h w (by decide) 4722193 262144 (by decide) (by decide) (by decide) v18
  have v19 : check ds ws 262144 4984316 = 0 := by decide +kernel
  have r19 := runBlock h w (by decide) 4984316 262144 (by decide) (by decide) (by decide) v19
  have v20 : check ds ws 262144 5246439 = 0 := by decide +kernel
  have r20 := runBlock h w (by decide) 5246439 262144 (by decide) (by decide) (by decide) v20
  have v21 : check ds ws 262144 5508562 = 0 := by decide +kernel
  have r21 := runBlock h w (by decide) 5508562 262144 (by decide) (by decide) (by decide) v21
  have v22 : check ds ws 262144 5770685 = 0 := by decide +kernel
  have r22 := runBlock h w (by decide) 5770685 262144 (by decide) (by decide) (by decide) v22
  have v23 : check ds ws 262144 6032808 = 0 := by decide +kernel
  have r23 := runBlock h w (by decide) 6032808 262144 (by decide) (by decide) (by decide) v23
  have v24 : check ds ws 262144 6294931 = 0 := by decide +kernel
  have r24 := runBlock h w (by decide) 6294931 262144 (by decide) (by decide) (by decide) v24
  have v25 : check ds ws 262144 6557054 = 0 := by decide +kernel
  have r25 := runBlock h w (by decide) 6557054 262144 (by decide) (by decide) (by decide) v25
  have v26 : check ds ws 262144 6819177 = 0 := by decide +kernel
  have r26 := runBlock h w (by decide) 6819177 262144 (by decide) (by decide) (by decide) v26
  have v27 : check ds ws 262144 7081300 = 0 := by decide +kernel
  have r27 := runBlock h w (by decide) 7081300 262144 (by decide) (by decide) (by decide) v27
  have v28 : check ds ws 262144 7343423 = 0 := by decide +kernel
  have r28 := runBlock h w (by decide) 7343423 262144 (by decide) (by decide) (by decide) v28
  have v29 : check ds ws 262144 7605546 = 0 := by decide +kernel
  have r29 := runBlock h w (by decide) 7605546 262144 (by decide) (by decide) (by decide) v29
  have v30 : check ds ws 262144 7867669 = 0 := by decide +kernel
  have r30 := runBlock h w (by decide) 7867669 262144 (by decide) (by decide) (by decide) v30
  have v31 : check ds ws 262144 8129792 = 0 := by decide +kernel
  have r31 := runBlock h w (by decide) 8129792 262144 (by decide) (by decide) (by decide) v31
  have v32 : check ds ws 262144 8391915 = 0 := by decide +kernel
  have r32 := runBlock h w (by decide) 8391915 262144 (by decide) (by decide) (by decide) v32
  have v33 : check ds ws 262144 8654038 = 0 := by decide +kernel
  have r33 := runBlock h w (by decide) 8654038 262144 (by decide) (by decide) (by decide) v33
  have v34 : check ds ws 262144 8916161 = 0 := by decide +kernel
  have r34 := runBlock h w (by decide) 8916161 262144 (by decide) (by decide) (by decide) v34
  have v35 : check ds ws 262144 9178284 = 0 := by decide +kernel
  have r35 := runBlock h w (by decide) 9178284 262144 (by decide) (by decide) (by decide) v35
  have v36 : check ds ws 262144 9440407 = 0 := by decide +kernel
  have r36 := runBlock h w (by decide) 9440407 262144 (by decide) (by decide) (by decide) v36
  have v37 : check ds ws 262144 9702530 = 0 := by decide +kernel
  have r37 := runBlock h w (by decide) 9702530 262144 (by decide) (by decide) (by decide) v37
  have v38 : check ds ws 262144 9964653 = 0 := by decide +kernel
  have r38 := runBlock h w (by decide) 9964653 262144 (by decide) (by decide) (by decide) v38
  have v39 : check ds ws 262144 10226776 = 0 := by decide +kernel
  have r39 := runBlock h w (by decide) 10226776 262144 (by decide) (by decide) (by decide) v39
  have v40 : check ds ws 262144 10488899 = 0 := by decide +kernel
  have r40 := runBlock h w (by decide) 10488899 262144 (by decide) (by decide) (by decide) v40
  have v41 : check ds ws 262144 10751022 = 0 := by decide +kernel
  have r41 := runBlock h w (by decide) 10751022 262144 (by decide) (by decide) (by decide) v41
  have v42 : check ds ws 262144 11013145 = 0 := by decide +kernel
  have r42 := runBlock h w (by decide) 11013145 262144 (by decide) (by decide) (by decide) v42
  have v43 : check ds ws 262144 11275268 = 0 := by decide +kernel
  have r43 := runBlock h w (by decide) 11275268 262144 (by decide) (by decide) (by decide) v43
  have v44 : check ds ws 262144 11537391 = 0 := by decide +kernel
  have r44 := runBlock h w (by decide) 11537391 262144 (by decide) (by decide) (by decide) v44
  have v45 : check ds ws 262144 11799514 = 0 := by decide +kernel
  have r45 := runBlock h w (by decide) 11799514 262144 (by decide) (by decide) (by decide) v45
  have v46 : check ds ws 262144 12061637 = 0 := by decide +kernel
  have r46 := runBlock h w (by decide) 12061637 262144 (by decide) (by decide) (by decide) v46
  have v47 : check ds ws 262144 12323760 = 0 := by decide +kernel
  have r47 := runBlock h w (by decide) 12323760 262144 (by decide) (by decide) (by decide) v47
  have v48 : check ds ws 262144 12585883 = 0 := by decide +kernel
  have r48 := runBlock h w (by decide) 12585883 262144 (by decide) (by decide) (by decide) v48
  have v49 : check ds ws 262144 12848006 = 0 := by decide +kernel
  have r49 := runBlock h w (by decide) 12848006 262144 (by decide) (by decide) (by decide) v49
  have v50 : check ds ws 262144 13110129 = 0 := by decide +kernel
  have r50 := runBlock h w (by decide) 13110129 262144 (by decide) (by decide) (by decide) v50
  have v51 : check ds ws 262144 13372252 = 0 := by decide +kernel
  have r51 := runBlock h w (by decide) 13372252 262144 (by decide) (by decide) (by decide) v51
  have v52 : check ds ws 262144 13634375 = 0 := by decide +kernel
  have r52 := runBlock h w (by decide) 13634375 262144 (by decide) (by decide) (by decide) v52
  have v53 : check ds ws 262144 13896498 = 0 := by decide +kernel
  have r53 := runBlock h w (by decide) 13896498 262144 (by decide) (by decide) (by decide) v53
  have v54 : check ds ws 262144 14158621 = 0 := by decide +kernel
  have r54 := runBlock h w (by decide) 14158621 262144 (by decide) (by decide) (by decide) v54
  have v55 : check ds ws 262144 14420744 = 0 := by decide +kernel
  have r55 := runBlock h w (by decide) 14420744 262144 (by decide) (by decide) (by decide) v55
  have v56 : check ds ws 262144 14682867 = 0 := by decide +kernel
  have r56 := runBlock h w (by decide) 14682867 262144 (by decide) (by decide) (by decide) v56
  have v57 : check ds ws 262144 14944990 = 0 := by decide +kernel
  have r57 := runBlock h w (by decide) 14944990 262144 (by decide) (by decide) (by decide) v57
  have v58 : check ds ws 262144 15207113 = 0 := by decide +kernel
  have r58 := runBlock h w (by decide) 15207113 262144 (by decide) (by decide) (by decide) v58
  have v59 : check ds ws 262144 15469236 = 0 := by decide +kernel
  have r59 := runBlock h w (by decide) 15469236 262144 (by decide) (by decide) (by decide) v59
  have v60 : check ds ws 262144 15731359 = 0 := by decide +kernel
  have r60 := runBlock h w (by decide) 15731359 262144 (by decide) (by decide) (by decide) v60
  have v61 : check ds ws 262144 15993482 = 0 := by decide +kernel
  have r61 := runBlock h w (by decide) 15993482 262144 (by decide) (by decide) (by decide) v61
  have v62 : check ds ws 262144 16255605 = 0 := by decide +kernel
  have r62 := runBlock h w (by decide) 16255605 262144 (by decide) (by decide) (by decide) v62
  have v63 : check ds ws 262144 16517728 = 0 := by decide +kernel
  have r63 := runBlock h w (by decide) 16517728 262144 (by decide) (by decide) (by decide) v63
  have v64 : check ds ws 262144 16779851 = 0 := by decide +kernel
  have r64 := runBlock h w (by decide) 16779851 262144 (by decide) (by decide) (by decide) v64
  have v65 : check ds ws 262144 17041974 = 0 := by decide +kernel
  have r65 := runBlock h w (by decide) 17041974 262144 (by decide) (by decide) (by decide) v65
  have v66 : check ds ws 262144 17304097 = 0 := by decide +kernel
  have r66 := runBlock h w (by decide) 17304097 262144 (by decide) (by decide) (by decide) v66
  have v67 : check ds ws 262144 17566220 = 0 := by decide +kernel
  have r67 := runBlock h w (by decide) 17566220 262144 (by decide) (by decide) (by decide) v67
  have v68 : check ds ws 262144 17828343 = 0 := by decide +kernel
  have r68 := runBlock h w (by decide) 17828343 262144 (by decide) (by decide) (by decide) v68
  exact (merge (merge (merge (merge (merge (merge e rA) (merge rB r0)) (merge (merge r1 r2) (merge r3 (merge r4 r5)))) (merge (merge (merge r6 r7) (merge r8 r9)) (merge (merge r10 r11) (merge r12 (merge r13 r14))))) (merge (merge (merge (merge r15 r16) (merge r17 r18)) (merge (merge r19 r20) (merge r21 (merge r22 r23)))) (merge (merge (merge r24 r25) (merge r26 r27)) (merge (merge r28 r29) (merge r30 (merge r31 r32)))))) (merge (merge (merge (merge (merge r33 r34) (merge r35 r36)) (merge (merge r37 r38) (merge r39 (merge r40 r41)))) (merge (merge (merge r42 r43) (merge r44 r45)) (merge (merge r46 r47) (merge r48 (merge r49 r50))))) (merge (merge (merge (merge r51 r52) (merge r53 r54)) (merge (merge r55 r56) (merge r57 (merge r58 r59)))) (merge (merge (merge r60 r61) (merge r62 r63)) (merge (merge r64 r65) (merge r66 (merge r67 r68)))))))

end Window

theorem OMA.solution : OMA.R_oeis_a293652_R1_H1_R1_H1_R1.H1 := Window.verified
