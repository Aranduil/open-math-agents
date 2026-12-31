import OMAReductions.R_arxiv_2604_14639_R3_H4_R1
import Mathlib

/-!
## The finite binomial estimate

For each pair of parameters, take primes in decreasing order from the top
of the interval. A three-bit instruction specifies how many to try. Zero
is reserved for pairs excluded by the prime ceiling. All instructions are
checked against the original bounds.

To check all exponents at once, encode a power vector as a natural number
with 224 bits per coefficient. The nine binary digits of an exponent give
nine factors. Each coefficient is a product of at most nine residues, so
even a full row sum stays below 2^100. A scaled reciprocal then tests all
coefficients in parallel. The proof below only requires that a marked bit
certifies nondivisibility. Each successful branch certifies a product of
distinct qualifying primes for that exponent.
-/

namespace RowF
open Finset

def B : ℕ := 2^224
def H : ℕ := 2^112
def L : ℕ := 2^100

def pack (n : ℕ) (c : ℕ → ℕ) := ∑ i ∈ range n, c i * B^i

def vec (p u : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 =>
    let z := vec p u j
    z + ((z * (u^(2^j) % p)) <<< (224 * 2^j))

def canon (p u : ℕ) : ℕ :=
  match p with
  | 0 => vec 0 u 9
  | v+1 =>
    match u with
    | 0 => vec (v+1) 0 9
    | w+1 => vec (v+1) (w+1) 9

lemma canon_eq (p u : ℕ) : canon p u = vec p u 9 := by
  cases p <;> cases u <;> rfl

def Enc (p z n A : ℕ) (f : ℕ → ℕ) :=
  ∃ c, z = pack n c ∧ ∀ i < n, c i ≤ A ∧ c i ≡ f i [MOD p]

lemma enc_vec {p : ℕ} (hp : 0 < p) (u j : ℕ) :
    Enc p (vec p u j) (2^j) (p^j) (fun i => u^i) := by
  induction j with
  | zero =>
    refine ⟨fun _ => 1, by simp [pack, vec], ?_⟩
    intro i hi
    have : i = 0 := by simpa using hi
    simp [this, Nat.ModEq.refl]
  | succ j ih =>
    obtain ⟨c,he,hc⟩ := ih
    let N := 2^j
    let d := u^N % p
    let w := fun i => if i < N then c i else c (i-N) * d
    rw [pow_succ, mul_two, pow_succ]
    refine ⟨w, ?_, ?_⟩
    · rw [vec, he, Nat.shiftLeft_eq]
      change pack N c + pack N c * d * 2^(224*N) = pack (N+N) w
      rw [pow_mul, show (2:ℕ)^224 = B from rfl]
      unfold pack
      rw [sum_range_add, sum_mul, sum_mul]
      congr 1
      · apply sum_congr rfl
        intro i hi
        simp [w,mem_range.mp hi]
      · apply sum_congr rfl
        intro i _
        simp only [w, not_lt.mpr (Nat.le_add_right N i), if_false, Nat.add_sub_cancel_left, pow_add]
        ring
    · intro i hi
      change i < N + N at hi
      by_cases h : i < N
      · simp only [w, h, if_true]
        exact ⟨(hc i h).1.trans (Nat.le_mul_of_pos_right _ hp), (hc i h).2⟩
      · have ht := hc (i-N) (by change i-N < N; omega)
        simp only [w, h, if_false]
        refine ⟨Nat.mul_le_mul ht.1 (Nat.mod_lt _ hp).le, ?_⟩
        have heq := ht.2.mul (Nat.mod_modEq (u^N) p)
        rw [← pow_add, Nat.sub_add_cancel (by omega : N ≤ i)] at heq
        exact heq

lemma enc_add {p n z w a b : ℕ} {f g : ℕ → ℕ} (h : Enc p z n a f) (k : Enc p w n b g) :
    Enc p (z+w) n (a+b) (fun i => f i + g i) := by
  obtain ⟨c,rfl,hc⟩ := h
  obtain ⟨d,rfl,hd⟩ := k
  refine ⟨fun i => c i + d i, by simp [pack, add_mul, sum_add_distrib], ?_⟩
  intro i hi
  exact ⟨Nat.add_le_add (hc i hi).1 (hd i hi).1, (hc i hi).2.add (hd i hi).2⟩

lemma pack_lt {n : ℕ} {c : ℕ → ℕ} (h : ∀ i < n, c i < B) :
    pack n c < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have hl := ih (fun i hi => h i (by omega))
    have hm := Nat.mul_le_mul_right (B^n) (show c n + 1 ≤ B from h n (by omega))
    rw [add_mul, one_mul] at hm
    rw [pack, sum_range_succ, pow_succ', ← pack]
    omega

lemma pack_bit {n l : ℕ} {c : ℕ → ℕ} (hl : l < n) (h : ∀ i < n, c i < B) :
    (pack n c).testBit (112+224*l) = (c l).testBit 112 := by
  have he : pack n c % B^(l+1) = pack (l+1) c := by
    have he := pack_lt (n:=l+1) (c:=c) (fun i hi => h i (by omega))
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show l+1 ≤ n from hl)
    change n = l+1+d at hd
    have heq : pack n c = pack (l+1) c + B^(l+1) * (∑ i ∈ range d, c (l+1+i) * B^i) := by
      rw [hd,pack,pack,sum_range_add,mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by rw [pow_add]; ring
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
  have h1 : 112+224*l < 224*(l+1) := by omega
  have h2 : 0 < B := by decide
  have h3 := pack_lt (n:=l) (c:=c) (fun i hi => h i (by omega))
  have h4 : B^(l+1) = 2^(224*(l+1)) := by rw [pow_mul]; rfl
  rw [h4] at he
  rw [← show (pack n c % 2^(224*(l+1))).testBit (112+224*l) = (pack n c).testBit (112+224*l)
        from by rw [Nat.testBit_mod_two_pow,decide_eq_true h1]; rfl, he, Nat.testBit_add]
  rw [pow_mul, show (2:ℕ)^224 = B from rfl, pack, sum_range_succ, ← pack,
    Nat.add_mul_div_right _ _ (pow_pos h2 _), Nat.div_eq_of_lt h3, zero_add]

def ones (n : ℕ) := (2^(224*n)-1)/(2^224-1)

lemma ones_eq (n : ℕ) : ones n = ∑ i ∈ range n, B^i := by
  rw [Nat.geomSum_eq (by decide : 2 ≤ B), ones, pow_mul]
  rfl

def mark (p z : ℕ) :=
  let u := z*((H-1)/p+1)
  u ^^^ (u + ones 512 * (H-L))

lemma bad_bit {p c : ℕ} (hp : 0 < p) (hc : c < L) (hd : p ∣ c) :
    (c*((H-1)/p+1)).testBit 112 = (c*((H-1)/p+1)+(H-L)).testBit 112 := by
  obtain ⟨t, rfl⟩ := hd
  let k := (H-1)/p+1
  have hm := Nat.mod_add_div (H-1) p
  have hr := Nat.mod_lt (H-1) hp
  have hh : 0 < H := by decide
  have hl : L ≤ H := by decide
  have hh' : H ≤ p*k := by dsimp [k]; rw [mul_add,mul_one]; omega
  have hq : p*k-H ≤ p := by dsimp [k]; rw [mul_add,mul_one]; omega
  have hu := (Nat.mul_le_mul_right t hq).trans_lt hc
  have he : p*t*k = (p*k-H)*t + H*t := by rw [← add_mul, Nat.sub_add_cancel hh']; ring
  have hf : p*t*k+(H-L) = ((p*k-H)*t+(H-L)) + H*t := by omega
  rw [hf,he,Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,
    show (2:ℕ)^112 = H from rfl, Nat.add_mul_div_left _ _ hh, Nat.add_mul_div_left _ _ hh,
    Nat.div_eq_of_lt (show (p*k-H)*t < H by omega),
    Nat.div_eq_of_lt (show (p*k-H)*t+(H-L) < H by omega)]

set_option maxRecDepth 4096 in
lemma mark_ok {p z l A : ℕ} {f : ℕ → ℕ} (hp : 0 < p) (hl : l < 512)
    (he : Enc p z 512 A f) (hA : A < L)
    (hb : (mark p z).testBit (112+224*l) = true) : ¬ p ∣ f l := by
  obtain ⟨c,he,hc⟩ := he
  rw [he] at hb
  let k := (H-1)/p+1
  have hk : k ≤ H := by
    have := Nat.div_le_self (H-1) p
    dsimp [k]
    have : 0 < H := by decide
    omega
  have hlt (i : ℕ) (hi : i < 512) : c i*k+(H-L) < B := by
    have hx := Nat.mul_le_mul ((hc i hi).1.trans hA.le) hk
    exact (Nat.add_le_add hx (le_refl (H-L))).trans_lt (by decide : L*H+(H-L)<B)
  have h1 : pack 512 c * k = pack 512 (fun i => c i*k) := by
    rw [pack,pack,sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  have h2 : pack 512 (fun i => c i*k) + ones 512 * (H-L) =
      pack 512 (fun i => c i*k+(H-L)) := by
    rw [pack,pack,ones_eq,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  change ((pack 512 c*k) ^^^ (pack 512 c*k+ones 512*(H-L))).testBit (112+224*l) = true at hb
  rw [Nat.testBit_xor,h1,h2,
    pack_bit hl (fun i hi => show c i*k < B from (Nat.le_add_right _ _).trans_lt (hlt i hi)),
    pack_bit hl hlt] at hb
  intro hd
  have h := bad_bit hp ((hc l hl).1.trans_lt hA) (((hc l hl).2.dvd_iff dvd_rfl).mpr hd)
  change (c l*k).testBit 112 = _ at h
  rw [h] at hb
  simp [k] at hb

def power (p u : ℕ) := canon p (u%p)

lemma power_ok {p : ℕ} (hp : 0 < p) (u : ℕ) :
    Enc p (power p u) 512 (p^9) (fun i => u^i) := by
  rw [power,canon_eq]
  obtain ⟨c,he,hc⟩ := enc_vec hp (u%p) 9
  refine ⟨c,he,fun i hi => ⟨(hc i hi).1,?_⟩⟩
  exact (hc i hi).2.trans ((Nat.mod_modEq u p).pow i)

def row (a p u : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => power p u
  | r+1, d => row a p (u*(r+1)*a/d) r (d+1) + power p u

def term (a r i : ℕ) := r.choose i * a^i

lemma enc_row {p : ℕ} (hp : 0 < p) (a R r : ℕ) (hr : r ≤ R) :
    Enc p (row a p (term a R (R-r)) r (R-r+1)) 512 ((r+1)*p^9)
      (fun l => ∑ i ∈ range (r+1), (term a R (R-i))^l) := by
  induction r with
  | zero =>
    simp only [row, zero_add, one_mul, sum_range_one]
    exact power_ok hp _
  | succ r ih =>
    let i := R-(r+1)
    have he : term a R i * (r+1) * a / (i+1) = term a R (R-r) := by
      have hh := Nat.choose_succ_right_eq R i
      rw [show R-i = r+1 by dsimp [i]; omega] at hh
      rw [show R-r = i+1 by dsimp [i]; omega]
      unfold term
      apply Nat.div_eq_of_eq_mul_right (by omega)
      rw [pow_succ]
      calc
        _ = R.choose i * (r+1) * (a^i*a) := by ring
        _ = _ := by rw [← hh]; ring
    rw [row, he,show R-r.succ+1+1 = R-r+1 by omega, Nat.succ_mul (r+1)]
    simp only [sum_range_succ _ (r+1)]
    exact enc_add (ih (by omega)) (power_ok hp _)

def good (a m p : ℕ) :=
  let r := m%p
  mark p (row a p 1 r 1)

def Pass (a m l p : ℕ) :=
  ¬ (((m%p)%2 = 1 ∧ p ∣ a^l+1) ∨ (p ≤ ((1+a)^(m%p))^l ∧
        p ∣ ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l))


lemma paired {r p a l : ℕ} (hp : 2 < p) (hpr : p.Prime) (hr : r%2=1) (hd : p ∣ a^l+1) :
    p ∣ ∑ i ∈ range (r+1), (r.choose i * a^i)^l := by
  let f := fun i => ((r.choose i * a^i)^l : ℕ)
  have hn : (a : ZMod p)^l = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hsum : p ∣ 2 * ∑ i ∈ range (r+1), f i := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [two_mul]
    conv => lhs; arg 1; rhs; rw [← sum_range_reflect f]
    rw [← sum_add_distrib,Nat.cast_sum]
    apply sum_eq_zero
    intro i hi
    have hle : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hne : (-1:ZMod p)^(r-i) = -(-1:ZMod p)^i := by
      rw [← neg_one_mul ((-1:ZMod p)^i)]
      have ho := (Nat.odd_iff.mpr hr).neg_one_pow (α:=ZMod p)
      calc
        _ = (-1:ZMod p)^(r-i) * ((-1:ZMod p)^i * (-1:ZMod p)^i) := by
          rw [← mul_pow]; simp
        _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle, ho]
    dsimp only [f]
    rw [Nat.add_sub_cancel,Nat.choose_symm hle]
    push_cast
    rw [mul_pow,mul_pow,←pow_mul, ←pow_mul, mul_comm i l, mul_comm (r-i) l, pow_mul,pow_mul,hn,hne]
    ring
  exact (hpr.dvd_mul.mp hsum).resolve_left (by
    intro h
    exact hp.not_ge (Nat.le_of_dvd (by decide) h))

lemma good_ok {p l : ℕ} (a m : ℕ) (hpr : p.Prime) (hp2 : 2 < p) (hp' : p ≤ 830) (hl : l < 512)
    (hg : (good a m p).testBit (112+224*l) = true) : Pass a m l p := by
  have hp := hpr.pos
  have h1 := enc_row hp a (m%p) (m%p) le_rfl
  rw [Nat.sub_self, show term a (m%p) 0 = 1 by simp [term]] at h1
  have hz : (m%p+1)*p^9 < L :=
    lt_of_le_of_lt (Nat.mul_le_mul ((Nat.mod_lt m hp).trans_le hp') (Nat.pow_le_pow_left hp' 9))
      (by decide : 830*830^9<L)
  have hf : ¬ p ∣ ∑ i ∈ range (m%p+1), ((m%p).choose i * a^i)^l := by
    intro hd
    apply mark_ok hp hl h1 hz hg
    have he := sum_range_reflect (fun i => (term a (m%p) i)^l) (m%p+1)
    rw [Nat.add_sub_cancel] at he
    rw [he]
    exact hd
  rintro (⟨ho,hd⟩|⟨_,hd⟩)
  · exact hf (paired hp2 hpr ho hd)
  · exact hf hd

def prime (m : ℕ) := (decide (2 ≤ m) && m.minFac == m)

def top : ℕ → ℕ → List ℕ
  | 0,_ => []
  | _+1,0 => []
  | m+1,k+1 =>
      if prime (m+1) then (m+1) :: top m k else top m (k+1)

def allBits := ones 512 * H

def win (a m X : ℕ) : List ℕ → ℕ → ℕ
  | [], c => if X ≤ c then allBits else 0
  | p::s, c =>
    if X ≤ c then allBits
    else (good a m p &&& win a m X s (c*p)) ||| win a m X s c

def target (a n : ℕ) := (ones (min n (16*a)) - ones 4)*H

def run (a n k : ℕ) :=
  let m := 2*n-1+n/a
  let ps := top m k
  decide (k ≤ 6) && ps.all (fun p => decide (m-n < p)) &&
  ((win a m ((1+a)^n) ps (a^n)) &&& target a n == target a n)

def check (a n k : ℕ) : Bool :=
  let m := 2*n-1+n/a
  if k = 0 then (prime m && decide (3^((n+a-1)/a) ≤ m))
  else run a n k

def block (n w : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => check (13+2*j) n ((w / 8^j)%8) && block n w j

lemma prime_iff (p : ℕ) : prime p = true ↔ Nat.Prime p := by
  simp [prime, Nat.prime_def_minFac]

def above (m p : ℕ) := (range (m+1)).filter (fun q => Nat.Prime q ∧ p<q)

lemma top_info (m k : ℕ) : (top m k).Nodup ∧
    ∀ p ∈ top m k, Nat.Prime p ∧ p ≤ m ∧ (above m p).card < k := by
  induction m generalizing k with
  | zero => simp [top]
  | succ m ih =>
    cases k with
    | zero => simp [top]
    | succ k =>
      rw [top]
      split
      next h =>
        have hp := (prime_iff _).mp h
        have hnot : m+1 ∉ top m k := by
          intro hn
          have := ((ih k).2 _ hn).2.1
          omega
        refine ⟨List.nodup_cons.mpr ⟨hnot,(ih k).1⟩,?_⟩
        intro p ht
        rcases List.mem_cons.mp ht with rfl|ht
        · have he : above (m+1) (m+1) = ∅ := by
            ext i
            simp [above]
            omega
          exact ⟨hp,le_rfl,by simp [he]⟩
        obtain ⟨hpr,hl,hc⟩ := (ih k).2 p ht
        have hle : (above (m+1) p).card ≤ (above m p).card+1 := by
          rw [above,range_add_one,filter_insert,if_pos ⟨hp,by omega⟩]
          exact card_insert_le _ _
        exact ⟨hpr,by omega,by omega⟩
      next h =>
        have hp := mt (prime_iff _).mpr h
        refine ⟨(ih (k+1)).1,?_⟩
        intro p ht
        obtain ⟨hpr,hl,hc⟩ := (ih (k+1)).2 p ht
        have he : above (m+1) p = above m p := by
          simp [above,range_add_one,filter_insert,hp]
        exact ⟨hpr,by omega,he.symm ▸ hc⟩

lemma target_bit {a n l : ℕ} (hl : 4 ≤ l) (h : l < n) (ha : l < 16*a) :
    (target a n).testBit (112+224*l) = true := by
  let c := fun i : ℕ => if 4 ≤ i then H else 0
  have he (j : ℕ) (hj : 4 ≤ j) : (ones j - ones 4)*H = pack j c := by
    have heq : ones j = ones 4 + ∑ i ∈ range (j-4), B^(4+i) := by
      rw [ones_eq, ones_eq]
      conv => lhs; rw [← Nat.add_sub_of_le hj, sum_range_add]
    rw [heq, Nat.add_sub_cancel_left, pack]
    conv => rhs; rw [← Nat.add_sub_of_le hj,sum_range_add]
    have hz : ∑ i ∈ range 4, c i*B^i = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [c,not_le.mpr (mem_range.mp hi)]
    rw [hz,zero_add,sum_mul]
    apply sum_congr rfl
    intro i _
    simp [c,mul_comm]
  have hl' := lt_min h ha
  rw [target,he _ (by omega),pack_bit hl' (by intro i _; unfold c; split <;> decide)]
  simp only [c, hl, if_true]
  decide

instance (a m l : ℕ) : DecidablePred (Pass a m l) := by
  intro p
  unfold Pass
  infer_instance

lemma win_ok {a m l X c : ℕ} {s : List ℕ} (hl : l < 512) (hs : s.Nodup)
    (hp : ∀ p ∈ s, 0 < p ∧ p ≤ 830 ∧ p.Prime ∧ 2 < p)
    (hw : (win a m X s c).testBit (112+224*l) = true) :
    X ≤ c * ∏ p ∈ s.toFinset with Pass a m l p, p := by
  induction s generalizing c with
  | nil =>
    rw [win] at hw
    split at hw
    · simpa
    · simp at hw
  | cons p s ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hs
    have hb := hp p (by simp)
    have ht := fun q h => hp q (List.mem_cons_of_mem p h)
    have hnot : p ∉ s.toFinset.filter (Pass a m l) := by simp [hn]
    rw [List.toFinset_cons, filter_insert]
    rw [win] at hw
    split at hw
    next hx =>
      have hpos : 0 < ∏ q ∈ s.toFinset with Pass a m l q, q := by
        apply prod_pos
        intro q hq
        exact (ht q (List.mem_toFinset.mp (mem_filter.mp hq).1)).1
      split
      · rw [prod_insert hnot]
        exact hx.trans (Nat.le_mul_of_pos_right c (Nat.mul_pos hb.1 hpos))
      · exact hx.trans (Nat.le_mul_of_pos_right c hpos)
    next =>
      rw [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hw
      rcases hw with ⟨hg,hr⟩|hr
      · have hpass := good_ok a m hb.2.2.1 hb.2.2.2 hb.2.1 hl hg
        rw [if_pos hpass, prod_insert hnot, ← mul_assoc]
        exact ih hd ht hr
      · have hx := ih hd ht hr
        split
        · rw [prod_insert hnot]
          exact hx.trans (Nat.mul_le_mul_left c (Nat.le_mul_of_pos_left _ hb.1))
        · exact hx

def candidates (n m : ℕ) :=
  (range (m+1)).filter fun p => p.Prime ∧ n < p ∧ (p ≤ m/2 ∨ m-n < p)

def chosen (n m : ℕ) :=
  (candidates n m).filter fun p => ((candidates n m).filter fun q => p < q).card < 6

lemma chosen_mem {n m k p : ℕ} (hm : 2*n ≤ m) (hk : k ≤ 6)
    (h : p ∈ top m k) (hlo : m-n < p) : p ∈ chosen n m := by
  obtain ⟨hp,hpm,hc⟩ := (top_info m k).2 p h
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hp, by omega, Or.inr hlo⟩,?_⟩
  apply lt_of_le_of_lt _ (hc.trans_le hk)
  apply card_le_card
  intro q hq
  obtain ⟨hmem,hgt⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨(mem_filter.mp hmem).1, (mem_filter.mp hmem).2.1, hgt⟩

def Goal (a n l : ℕ) :=
  let m := 2*n-1+n/a
  (m.Prime → m < 3^((n+a-1)/a)) →
    (1+a)^n ≤ (∏ p ∈ chosen n m with Pass a m l p, p) * a^n

lemma checked {a n l k : ℕ} (ha : 13 ≤ a) (han : a < n) (hn : n < 400)
    (hl : 4 ≤ l) (hln : l < n) (hla : l < 16*a) (h : check a n k = true) :
    Goal a n l := by
  let m := 2*n-1+n/a
  have hm : 2*n ≤ m ∧ m ≤ 830 := by
    have hx := (Nat.mul_le_mul_left (n/a) ha).trans (Nat.div_mul_le_self n a)
    have hy : 1 ≤ n/a := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by omega)
    dsimp [m]
    omega
  intro hmp
  rw [check] at h
  split at h
  · rw [Bool.and_eq_true,prime_iff,decide_eq_true_eq] at h
    exact False.elim (Nat.not_le_of_gt (hmp h.1) h.2)
  rw [run] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hk,he⟩,hb⟩ := h
  have hbit := congrArg (fun z : ℕ => z.testBit (112+224*l)) hb
  rw [Nat.testBit_and, target_bit hl hln hla, Bool.and_true] at hbit
  have hin (p) (hp : p ∈ top m k) := chosen_mem hm.1 hk hp (he p hp)
  have hbd (p) (hp : p ∈ top m k) : 0 < p ∧ p ≤ 830 ∧ p.Prime ∧ 2 < p :=
    ⟨((top_info m k).2 _ hp).1.pos, ((top_info m k).2 _ hp).2.1.trans hm.2,
      ((top_info m k).2 _ hp).1, by have := he p hp; omega⟩
  have hw := win_ok (by omega : l < 512) (top_info m k).1 hbd hbit
  rw [mul_comm] at hw
  apply hw.trans
  apply Nat.mul_le_mul_right
  apply prod_le_prod_of_subset_of_one_le
  · intro p hp
    exact mem_filter.mpr ⟨hin p (List.mem_toFinset.mp (mem_filter.mp hp).1), (mem_filter.mp hp).2⟩
  · exact fun _ _ => Nat.zero_le _
  · intro p hp _
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.1.pos

def group : ℕ → List ℕ → Bool
  | _, [] => true
  | n, w::ws => block n w ((n-12)/2) && group (n+1) ws

def Cert (lo hi : ℕ) := ∀ n : ℕ, lo ≤ n → n < hi → ∃ w : ℕ, block n w ((n-12)/2) = true

lemma group_ok {x : ℕ} {ws : List ℕ} (hg : group x ws = true) :
    Cert x (x+ws.length) := by
  induction ws generalizing x with
  | nil => intro n hn h; simp at h; omega
  | cons w ws ih =>
    intro n hn h
    rw [group,Bool.and_eq_true] at hg
    rw [List.length_cons] at h
    by_cases hx : x=n
    · subst n
      exact ⟨w,hg.1⟩
    exact ih hg.2 n (by omega) (by omega)

lemma combined {x y z : ℕ} (h : Cert x y) (g : Cert y z) : Cert x z := by
  intro n hn h'
  exact if ht : n < y then h n hn ht else g n (by omega) h'

lemma block_ok {n w j : ℕ} (hc : block n w j = true) (i : ℕ) (hi : i < j) :
    ∃ k, check (13+2*i) n k = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [block, Bool.and_eq_true] at hc
    by_cases he : i = j
    · subst i
      exact ⟨_, hc.1⟩
    exact ih hc.2 (by omega)

lemma finish_all (h : Cert 14 400) :
    OMA.R_arxiv_2604_14639_R3_H4_R1.H1 := by
  intro a n l ha ho han hn hl hln hla
  obtain ⟨w,hw⟩ := h n (by omega) hn
  obtain ⟨z,hz⟩ := ho
  obtain ⟨k,hk⟩ := block_ok hw (z-6) (by omega)
  rw [show 13+2*(z-6) = a by omega] at hk
  exact checked ha han hn hl hln hla hk

/- Each instruction is one octal digit. Read from the least significant end
for odd bases starting at 13. The high endpoint of a block is excluded. -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t14 : (Cert 14 56) :=
  group_ok (x:=14) (ws:=[0x2,0x2,0x12,0x13,0x92,0x92,0x492,0x492,0x1449,0x2492,0x11452,0x11452,0x52450,0x92489,0x492492,0x492488,0x1251240,0x2452491,0x12492492,0x12452480,0x51449249,0x92492400,0x491252200,0x492492449,0x2492492289,0x1492492001,0x1248a44948a,0x12492492001,0x5144924a28a,0x9249944924a,0x452651290001,0x48a492491252,0x2492492489252,0x148a49248a492,0x12492492480009,0x124922d248a252,0x924924d240000a,0x9249148a400049,0x452452451489298,0x493492492400049,0x144a44925100008a,0x245149229a28a291]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t56 : PLift (Cert 56 78) :=
  ⟨group_ok (x:=56) (ws:=[0x12451492492000051,0x1245249249248a491,0xd2492492492249491,0x92452492491249499,0x4924924924d248a48a,0x49345249249144a4d1,0x269249249249224a489,0x24924526924c0001253,0x1149244a45129249248a,0x1249249249248000144b,0x4928945124a24925148a,0x8a28a49148a25324948b,0x48a28945125220000140b,0x492293492492400011293,0x124a44a249451449452453,0x249249249249225129244b,0xb44a48a48a49344a45248b,0x925244a24949124945a44b,0x8924a49224a49000000924a,0x5228a49245248800005124b,0x49149228a44928a24929229c,0x49249249249249225149125c]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t78 : PLift (Cert 78 95) :=
  ⟨group_ok (x:=78) (ws:=[0x249149248a48928000009149b,0x228a29249248a48a49129225b,0x124d249249249248944949225b,0x1228a29249248a48000045125a,0x5148945144924a249449492253,0x92492492492492400000249263,0x45129244945244a49148a25169b,0x4924924c949248a44948925125b,0x245129245165245200000028945b,0x125249249245228a28a44a49929a,0x124924924924924922492494912db,0x114924924924522920000012492da,0x4925129225125224800000124a2d3,0x8a4522524522924922522492524d3,0x48a4522524524924d149225144a4d2,0x6924922524524924912494522912d2,0x248a49249245229248a24a4512492d3]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t95 : (Cert 95 110) :=
  group_ok (x:=95) (ws:=[0x248a4522524922924c00000112492db,0x1249144929125229224000001248a4db,0x124924924924924924892492524894d2,0x9249249249a4924924000000092896db,0x924916524924892912000000494516db,0x49325244a4924494512494892924496d3,0x49349249249249249245225148a4496db,0x249329248a49245145145149224a4918db,0x24932524524d245249948a25125144a89a,0x1249345244a49249249225128a24a4498d2,0x1249349249249244a4520000002914498e2,0x4928948a24a44945228924a2494924518e3,0x9249449249349249249224948949244a8a3,0x44928b4922524524924892494894922498e3,0x69249449249249249a49244944a49248a8a3]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t110 : PLift (Cert 110 122) :=
  ⟨group_ok (x:=110) (ws:=[0x244928949224a45145229248948a4922494e3,0x145128948b44b491452280000001249292693,0x1145149245225245144a4924524524932496db,0x1249249249249249249248000000124924a69a,0x5148925244944924944a20000000128929349b,0x8a49249a2d225229249145169249149224b6db,0x48a49249229225229249240000000129145369b,0x49249249251249248a48a44924949249144b4da,0x24924924924d24924924922514494914912534d3,0x149249249a4d249249248a0000000092492536db,0x1245149129128925228a2910000000092892534db,0xa49249249228a49249249248924a2524922534d3]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t122 : PLift (Cert 122 134) :=
  ⟨group_ok (x:=122) (ws:=[0x924924924924924924924914492894524912936db,0x924924924922924924924912512512924914934d4,0x48a49249a49248a49249249125125129248000b6db,0x48a49249249248a4924924900000000492512536d3,0x124925244949125124a25124a29224948a4892524db,0x144929244949229124a45124a44944944a2800936db,0x1224925244949229124a49124000000004945229b6db,0x1249249249249249249249248928945249248a49a6d3,0x9249249249249249249249244929224949248005a6d3,0x9249249249249249249249240000000024924a45b6da,0x45245148944a28945225229145229129228945245b4d3,0x45249149a44a28949225249145124a28928920005b69a]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t134 : (Cert 134 145) :=
  group_ok (x:=134) (ws:=[0x149245148948a29245229229100000000044920005a6d3,0x229144929245229148a45249200000000124924949b91b,0x1245144a49248a29244924949124924a24a49244945a6db,0x1249249249249249249249249245224a28a44a4002a36da,0x9249248a49269229245229169000000000129245229a693,0x9229249349249249229144a48949129229249240029a6d2,0x49269249349249249249144a49000000000245200045b69a,0x49249229248949149249148a49000000000b45145145b6da,0x144a44a45144a44924925125144a29149249349248a4526da,0x24924924924924924924924924912522492534924914d36db,0x948a44a49144a48924a29225144a2894522934924524d26db]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t145 : PLift (Cert 145 155) :=
  ⟨group_ok (x:=145) (ws:=[0x134d249249249249249249249248a2492914534920012da6db,0x8a44a48a49145248a48949125240000000000944a44a2db6db,0x9144949229229149248a29245144a44a4922924922924d36db,0x49249249249249249249249249248a29124a49248a2924d36db,0x49148949229229149248a29245244925225229249224a4db6db,0x149145149229229249248a49245145125144a29348a44a4d36db,0x149145149229249149248a29245144a48a48a29249225249b693,0x1249249249249249249249249249224a2514922924900014db493,0x1249248a49249229149248a49249200000000044924a2914da4dc,0x5145148944a44a25124925144a24a49249245249249000129a6dc]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t155 : PLift (Cert 155 164) :=
  ⟨group_ok (x:=155) (ws:=[0x9249249249249249249249249249000000000044928800a2d34dc,0x49229124a48945145125249225224800000000048944929369349b,0x49249245249244a45248a69249225144929248969248000949b6dc,0x249249245249244a45248a69249a2400000000002492512896d34dc,0x249145249229245245248949245244925128929249248944a6db4d4,0x1349249249249249249249249249248928925124a4922912526936db,0x1249145249249249245248949245244a25124a2524924924526db6d3,0x9249249249249249249249249249244928924a28a29248a28a6db4db,0xd249145249229245245248949249244948948944a2522ca24b69b6dc]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t164 : (Cert 164 173) :=
  group_ok (x:=164) (ws:=[0x49249145249229245245248949249244948924a2922926000096db6db,0x49249245249249249245249149245240000000000945128a49149b4dc,0x125125148929228925244944a48a24925124925249249245148a69c6db,0x24924924924924924924924924924922512522492514524000496db6dc,0x1129225148b29229145245145248a24a00000000001129144a24a6db6db,0x124924924924924d249249249249249244a2894914524926524936db6dc,0x924924926934924d249249249249249124a28944a2524924494936da4d4,0x524924924924924d24924924924926912894524512924924514936da4db,0x49249249a4926924d249249249249249144a29145229249200004b4936dc]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t173 : PLift (Cert 173 181) :=
  ⟨group_ok (x:=173) (ws:=[0x49a4924924924924d249249a49249249000000000004924900004b6da6dc,0x144a44949128a45124a44925125228944000000000008a29224945369b6db,0x229249248a24a48a49249248a49249248a28925228949249200044a6da69c,0x1249249249249249249249249249249248000000000004929124948b6da69c,0x124924924924924922924924924924924912492512514924d24514924db6dc,0x9249249249249249249249249249249249125148a28949249200024a6db69c,0x9249249249249249249249249a49249240000000000024924945224b6db694,0x49145149244929148928925228a29129225125125128a4d22492494926da694]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t181 : PLift (Cert 181 189) :=
  ⟨group_ok (x:=181) (ws:=[0x49145149249229148928929228a29229228a49228a28a48a24a2494524936dc,0x249145249249229148a48925248a49129228949144a48a48a49000044a4d36a4,0x149149249244929148928a45248a2912920000000000012492494524924da6e4,0x1148945245248945244a45245145225148a28928924a24a49249148a45a4db6e4,0x1249249249249249249249249249249249249245128a48949148800229b4db6a3,0x9249249249249249249245245149229148800000000000145124924a49b6d26a4,0x9224a45129249249249249248a28929148a24928948928a49269129249a6db6e3,0x4924924924924924d249249249249249249244a29145125249228000125b6da4e4]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t189 : (Cert 189 197) :=
  group_ok (x:=189) (ws:=[0x49244a49149249249249249249349229249000000000001148924a24a2926934e4,0x125225124948a48948925244944a29224944929245145129249248000125c6da4e3,0x249249249249249249249249249249249248000000000000924924948a29a6934a4,0x1145248925145a45128a25145244a45248948929225128924a4922492924924d36e3,0x124524892524524912922914524524524914d225228945225244a44000125b8db6e4,0x5249248a25249245248a49149248a49248a4000000000000114492492512536924e4,0x5229248a25248949248a49245144a45249244929248948929249248945229a6d36e4,0x49249249249249249249249249249269249244924a25225245248a45129249b6db4e4]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t197 : PLift (Cert 197 204) :=
  ⟨group_ok (x:=197) (ws:=[0x45249248a45248a49248a49245144a45249244924924929249248a40000949b6d24e4,0x245249248a49249149249249245244a4524920000000000000912922924924526db4e4,0x229249249228a49248a29249244a4526924522924924924924924924000094db6db4ec,0x124924924924924924924924924924926924920000000000000492912492894db69b6a4,0x1229249249149249249249249249149249249228928945224949249249124a4db69b6e4,0x9249249249249249249249249349249249249224924924925148a49224a48a4d36d38e4,0x922924924914924934924924924914924924922892894512894924922000092d369b6e4]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t204 : PLift (Cert 204 211) :=
  ⟨group_ok (x:=204) (ws:=[0x4922924924914924934924924924924924924900000000000002924512514494936db4a4,0x29149249229248a49249249229149149249249144925224a4894924924492924d369b6e4,0x24924924924924924924924924924924924936892492512492494924912494924db6934e4,0x24924924d229249249249249329149249249249124928924929149249229129249b69b6a4,0x1249149249249248a4924924d229149149249248929225125124a4924910000492944db6e3,0x1249149249a49249249249269249149149249248000000000000124924900004a2db6db6e3,0x4928928925244945245148925124a25125128a20000000000000245245124949229b6d36e4]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t211 : (Cert 211 218) :=
  group_ok (x:=211) (ws:=[0x9248a48a49149249229249129229249344a49124945128925128a4924924492922dc69b924,0x49248a4924924924d229249129269249248a49144a28924a28944a49249145249269469b71b,0x49248a48a49149249229249129249249248a49128944a28a48945249249228a29249b49b6e4,0x249269249249249269249249249249249249249245224a28944a25a49249000004949b4db723,0x24924924924924924924924924922924924924920000000000000092492480004926dc4d2524,0x1244949149248a25125128948925228a49124a29100000000000000a44944a4924924d349a523,0x1249249249249249249a45245249229249249249248a25225248a29249249124949249b4da524]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t218 : PLift (Cert 218 225) :=
  ⟨group_ok (x:=218) (ws:=[0x9249249249249269249245245249229249249249148a2894492494524924900002496db69b523,0x9249249a49249249249249249249249249249249000000000000004924924a44a24a49269b523,0x49225224a48a49244a24a49249244925144925144948a49249245249249248000024949a49a4e4,0x49249249a4924924924924924924924924924924d000000000000008929125224a4494db4db524,0x144945225148a48945244925224925125129225124a24924925144a28a49128949244949b69b724,0x248949245149249145245129229145229129229144924928a28928928a2912800002916db6db724,0x114894522514924c945245225229129229129245228000000000000005145249149149169b69a71c]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t225 : PLift (Cert 225 231) :=
  ⟨group_ok (x:=225) (ws:=[0x1249249249249249249249249249249249249249248a24925244a25149249248a45249249b4da71c,0x9249249249249249249249249249249249249249269144a29148929149249248a25249169b4da724,0x9249249249249249249249249249249249249249248929224924a44949249248000144a6db6db524,0x49249a4924924924924924924924924924924924d240000000000000048968929249245249b49a524,0x49248a49129249245249229229245249149149248a49145249228949249269240000229349a6db524,0x249249249a49249249249249249249249249249249200000000000000049124a40000124a6d249a724]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t231 : (Cert 231 238) :=
  group_ok (x:=231) (ws:=[0x128a48949a49244949149248949245248945249149200000000000000125124929224924a492492724,0x1145249125149249145129144a24a45148a48929225224a28949148a44a49249240000124b4db49b524,0x124924924924924924924924924924924d249249249200000000000000124924924a45248a4da6d3724,0x5124949144a48a45145224945124924925125244a24929144929145224a29248a48a4922526db4d3523,0x5144949244a49245245229245225125145145244a24924a24944a28925228a48a28a28a28b4da6da723,0x49125249144a49245145224945144924925125248a28929228925224a45248948a24944a28b6db6d3724,0x4d248949148a49249145248945924929229149245224928929248944a45248949245224a24a4db6d2524]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t238 : PLift (Cert 238 244) :=
  ⟨group_ok (x:=238) (ws:=[0x249224a49148a49249145244a49124928925229249224925124a25229229228a48a00000924b4db4d3524,0x245168a49145249249149248945248925245125249244000000000000000924924944944a28a6da4da91b,0x1244a45129128a49145148948944925248a29224a29144a24a25124a4522514494912522514936da4938e4,0x1248a45149249249249248949145129249249224a49145129145125148a2512494d128925148a4da6d3924,0x9245245129129249245149148a49145248a29224a29144a25124924a28949125149100000945a69a693924,0x5245249229148a49149148a48a48925248a29249229140000000000000005124924949249149b4dc6d3724]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t244 : PLift (Cert 244 250) :=
  ⟨group_ok (x:=244) (ws:=[0x4512d245148a49249144925145224a45149248924a44a49124a45144944949249249000000925369a6d271c,0x49249249249249249249249249249249249249249269240000000000000004a24925128a24a2536da6da924,0x124945124948949128929224929245125225228a28924924a48924924a24924a29249128a25125369369b923,0x245145144949149229149224929249129245228a29125124a249452252289492292451289492253693692924,0x1128949144949249129129228929249125229228a29129144924a49149245129249249000004929369a6938e4,0x1149149244a49149149149225229249125229228a28924900000000000000044924924a48a45125249b69b924]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t250 : (Cert 250 256) :=
  group_ok (x:=250) (ws:=[0x4948925225148925248929128945244944a28a44a25128949128a49245249249249249000004925b6d369a924,0x9249249249249249249249249249249249249249249249000000000000000024924924a29124a65b6924d2925,0x45229144944a29248944949144a44945245229224949225144929225124925124929148a25248a45b6d3492925,0x45249144944a29249244949245245145245249224a49225125124a28945249248949248000008929b6db69291d,0x245249248948a29249149149145244a49249229228a49244000000000000000044929125148a2894936db6d291d,0x228944a49249249229248a29244929248a49249245245248a24928a44929124a49249248a25149125a6db6da925]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t256 : PLift (Cert 256 261) :=
  ⟨group_ok (x:=256) (ws:=[0x1249249249249249249249249249249269249249249249249125144a45148929245249228924a49245b6d369a925,0x1248945249249249249249249244949248a49249249245248929248945145144a4924924922924912db6d2692925,0x9249249249249249249249249249249249249249249249248a44928a24a45244a45249228a2494922d36da6d3925,0x9228944a49249249229248a49245149249249249249245244944a29225124a44a4924924800004922db6db69b8dd,0x49249249249249249249249249249249249249249249249240000000000000000148945220000044949c8da6db924]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t261 : PLift (Cert 261 267) :=
  ⟨group_ok (x:=261) (ws:=[0x48a49249269249249249249249245249249249229248a49240000000000000000925124929128a4512d36d36db924,0x144944a45129244945244a25224a24924925145144948944928925229128924925249249244944a4922936d36da925,0x249249249249249249249249249249249249249249249249244928a48944a24925249248a44a48a49229b6db6db965,0x945248a49229248945245249245245248949245249149148945124924944944a29249269244948a4522db69b6da925,0x1249249249249249249249249249249249249249249249249224924929129228925249248a44a28a4522d369b69b925,0x9148a44a45149248945244a25225224925145145149149248a44a48944925228a49249149245124945229b6936d2725]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t267 : (Cert 267 272) :=
  group_ok (x:=267) (ws:=[0x9144a44a45229244a49249225225249145245145144948a48925129225144a24949245149245149249a2d36db693925,0x48945144a45229249245244a29224a25228945149164948a44a49129249145148a49249249249124a45229369b6db925,0x49249249249249249249249249249249249249249249249249245149125124948a45249244a0000012512d36db6dc925,0x249244a45245269244945248a45228a25125229145249248948000000000000000008a2492514494514512dc6936db725,0x245249249125149325144a48949249349229249248a48a28a44a44a49224948948929248a2912492494914d36db6dc925]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t272 : PLift (Cert 272 278) :=
  ⟨group_ok (x:=272) (ws:=[0x1245249249129249325144a49149249349229249248a48a28a48a28949225129149129244a2910000012496db6db6dc91c,0x1249249249129249349144a49249249349249249249249249244000000000000000029145124928948924949b6d34dc925,0x5128929244a48944a25244945148a24944925224945129148a24948924944924a24949249249225144944a6db6db4dc6dd,0x9249249249249249249249249249249249249249249249249245144924924a24945249245249144929224a6db69b6dc91d,0x29129149245248a44a45244945248a28a44a29229145149149225148a28945249144949245245245249144949b6db4db91d,0x25149149249248944a29249145148a4524492922924914914924912914924924494924924524500000112496db4db4dc8e5]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t278 : PLift (Cert 278 283) :=
  ⟨group_ok (x:=278) (ws:=[0x225129129245249244a25248a49148a25248a25248949129248a00000000000000000024925129125129144969b6936d4925,0x149249149249249245125249249129149245248948a48945249128948a49224925229249249249125225249149b69b4d4925,0x1249249249249249249249249249249249249249249249249249229128a24a24a24a25149225249000000924949b6db494925,0x1149249249249249249129249249249149245249249248a4924990000000000000000012492492492514492496a34da4d4725,0x5124945245128a25248a44948924945144924924a25245225124a48924a45149225144a29245148a28925248949b49a4dc925]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t283 : (Cert 283 288) :=
  group_ok (x:=283) (ws:=[0x5125145249129225248a48a49249249245229129225245245128924948924929128924a2924522900000092896934da6d4925,0x45124949245148a45248a48948924a49144945124a29265225144800000000000000000245229124000000924a69a69b4dc925,0x49249249249225249249249229245249249249249249149245249000000000000000001125224945225124924a6db49b6dc925,0x124a24a28944949149144a24a28928a44a44945229144a28929145144924925148925245249249248a44949248969b6db6dc924,0x249249249249249249249249249249249249249249249249249248928924a24928928945249225248000008a48b6db6db6d4925]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t288 : PLift (Cert 288 293) :=
  ⟨group_ok (x:=288) (ws:=[0xa48b49248a49149149144a48a29229248a48a45249245249249244000000000000000000a45148944924929248b6db6db6dc925,0xa4924924924924924924924924914924924d249249249249249249224a49124928925225249249248a24a49248b4db6db4dc925,0x9249249249249249249249249249249249249249249249249249244a24a49125128928a4524924924924894924934db6db6dc925,0x8a49249249249249249249249249249249249249249249249249268a24a24a45129128929249249249129249248b4db4da4dc925,0x49249249249249249249249249249249249349249249249249249245245125245224929149249249240000004924a6db6da6d4925]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t293 : PLift (Cert 293 298) :=
  ⟨group_ok (x:=293) (ws:=[0x48a49249249249249249249249249149249249249249249249249240000000000000000004924924925244945144b6db4da6dcb25,0x145124a49129145144a29145144a25225124924945124a44928a44928944a28945245129228a48a28a25148a49224a6db6db6d4925,0x145225249149145244a29145149249249145244949244a48a29244a24944a24949145129148944a44a4000004522526db69b4dc924,0x1145224a49149249148a49245145225225249164945245245129248900000000000000000008944948a24944a4524936da49b6dc925,0x1249245149249249249249249245249249249249248a49249249249225229129244944a44949249249244944949244b6da6db51c92d]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t298 : (Cert 298 303) :=
  group_ok (x:=298) (ws:=[0x924924924924924d249249249249249249249249249249249249249149244a44928a28944949249248a40000024924a69b6db6d4935,0x924924524924924924924924924524924924924924924924924924900000000000000000002492492492000004894926da49a6db92d,0x49245129249144a48924929224a25145129125229245129225224a44800000000000000000048929245229248a49244a49b6db6a492d,0x49249249249248a49249129249249249229225249249249248b49148a29229245228a48945149249245225224949244a6da6db6e48ed,0x149249249249248a49249129249249249229225249249249248a49148945148a44a24924949149249245200000029129a6db6da6a492d]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t303 : PLift (Cert 303 308) :=
  ⟨group_ok (x:=303) (ws:=[0x249a49249249248a49249129249249249249245249249249248a6914800000000000000000012512494494512494912536da4db6e492d,0x1148944945228a49249244a44a45124a49265245125245144924949228945225245224a24a44a4924924924522494924526db4db6a492d,0x1249249249249249249249249249249269249249249249249a4d249248a44924924a28925129129144a44a00000149145b6da4da6a492d,0x9148944945228a49249244a44a45144a49245245125245149225149240000000000000000000228a24a4522892524922526db69b6a492d,0x9149224a49149245225149249249229249149244949249149228949248949225248a4892912524924924920000014492536db4da6e4b2d]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t308 : PLift (Cert 308 313) :=
  ⟨group_ok (x:=308) (ws:=[0x49249249249249249249249249249249249249249249249249249249240000000000000000000248929229000000124925b6da69a6e48ed,0x4d249149249169229249249249249249149249249249249248a49249240000000000000000000925224924a44944a45145b6db4d36e492d,0x125245124924a45145228a44948a48924945224944929225244944925124948a49225248a2524524924924922514c949145a6db6db6e48ed,0x249249249249249249349249249249249249249249249249249249249224925148948925148945149249249124a29245249b6da4da6a492d,0x945245229249249145228a49248a49125245248a49149249248948929245148a29224929225129149249245124a24945149b6d249a6e492c]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t313 : (Cert 313 318) :=
  group_ok (x:=313) (ws:=[0x94d245225224a49149249244949248a28a4924c944a49249244a44a45244a48924928a44925145249244a48949245145125269b6da6a46e5,0x8a45249148925245245228a44948a4892ca49244944929245244944945124928a4892492894512914d24d249000000125125b6d36db6e4725,0x9249245249245245245228a44a48a49125249249245129249244948929000000000000000000004924924924924924a2522536d269a6e48ed,0x49149245245124a49149125b28949229144a28a44948928948a25245128924a24a48924924925129249249249128929245225b6d36db69c72d,0x49249249269249249249249349249249249249249249249249249249249124a2494492512892492914522512492512524922d36da6d26e48ed]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t318 : PLift (Cert 318 322) :=
  ⟨group_ok (x:=318) (ws:=[0x249149249245125249149129b29249229148a48a45149128a49229245128928944924944a24a25249249249248a29229245129b6d369b6a48ed,0x249249249249249249249249349249249249249249249249249249249249144928a4494512912522924524914400000124912db69b6d36e472c,0x1249249249245245249249249349249229248a49249149148a49249245228000000000000000000009144a49128000000924a4db6da6db69c925,0x124924924924924924924924924924924924924924924924924924924d248000000000000000000045124924925128a2912492936db4da6a4925]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t322 : PLift (Cert 322 327) :=
  ⟨group_ok (x:=322) (ws:=[0x5149125244945244944949145228a45124945124924925244a24944944a25149249248a28948a4924924924924800000092494db6db69b6e48ed,0x9249249249249249249249249249249249249249249249249249249249240000000000000000000025144924924a45224a2892936d24db49c92d,0x45249225148924944a44a49145125229125225145245225248945248a44945124924a24924928948a29244928a44a29124a48929369b6db4a492d,0x49249245249145248a45249249125229125245249249225249245248a44949125224a48944a28928a29248948a2000000514492d36936d24e4925,0x249249245249244944a45249245229249145225145249229249149248a45100000000000000000000024a24945229229249144929b6db4d36dc92d]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t327 : (Cert 327 331) :=
  group_ok (x:=327) (ws:=[0x149249249229149149229149245149249245245245148949148a44a29245224949149128a29125228a4924924924892892924912936d26db6dc92d,0x1249249249249249249249249249249249249249249249249249249249249244925228a2492912512492922924924000000512492936da6d36e492d,0x1149249249229149149229149245149249245245245148949148a44a2924520000000000000000000012492494494000000924924db6db6d36e492d,0x4925144a2512494494922892924892c924949245125224a2922922492512480000000000000000000014522494894922492924924db6d26d371c925]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t331 : PLift (Cert 331 336) :=
  ⟨group_ok (x:=331) (ws:=[0x9245244a49248a45249224a45249248949229165248a49249149249225149128928944a29228924a28a49249249244a48a29248929b6db6db72c92d,0x49249249249249249249249249249349249249249249249249249249249249249148948a25229149125249225249224a2492924922db69369371c92d,0x49249248a49248a49249229249249248a49249149249249249149249225249125124924925244944a29149245248a24928929248969b6db6db71c92d,0x249249249249248a49249244a45249248949229249249249249249249249248944928924a2492892512524924524894d12524924894dc6d369372492d,0x249249248a49248a45249245245249248949249245248a49249149249225249124944929125124948925149229249200000029148a8db69369b52592d]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t336 : PLift (Cert 336 340) :=
  ⟨group_ok (x:=336) (ws:=[0x1249245244a49248a4924924924524924924924924924924924924d249249148000000000000000000001149129249225125149248949349349b52492d,0x1149249249249248a49249249249248a49249249148a49249249249249249248924928925228929224a49249249249200000024928a6db69b69b51c925,0x924924924924924924924924924924924d249249249249249249249249249240000000000000000000000945228924945128928928a49b6d34da52492d,0x4944a48949245245149249149228a49249249249245244a29228a29149249244a29144929128a48944949249249249244944949228949b6d349352492d]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t340 : (Cert 340 344) :=
  group_ok (x:=340) (ws:=[0x49249249249249249249249249249249249249249249249249249249249249244a24925224a2494514892524924914900000002492516db69b4db72492d,0x44a48a48949245249149249249229249a49249249245249229248a49349249240000000000000000000005124924924a25249225224a69b69349a72c8ed,0x145244a49124948929124a45245249124945224a24925144929145128a24a45124a44929128925145248929144949248945244945124969b6d36db71c76d,0x149244a49124949129224a49249249129145229245125244a29249148a24a45228944a24925249128924a29144945248944a4514924494db6db69b72372d]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t344 : PLift (Cert 344 349) :=
  ⟨group_ok (x:=344) (ws:=[0x1149244a49224948929128a49249249128945224a24929144929145128a28a4514512522492892892892492924924924900000004492924db6d36db52476d,0x1249249249249249249249249249249249249249249249249249249249249249200000000000000000000024a4892514522924524912496db4db49b6e396d,0x4949124a25128a45124a45129244a48928944945224944928a45225125225128949129228949248a49249249249249249128a28949248a49b6db69b6e492d,0x9249249249249249249249249249249249249249249249249249249249249249224a48924a28948a24945149249249245148949248925269b6936da72496d,0x48a49145249248a49149249249248a49228a49249249249269249249249249149125125248924925229124a49249149245224944948924b4db6d26da4e476d]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t349 : PLift (Cert 349 353) :=
  ⟨group_ok (x:=349) (ws:=[0x28a49224a25228a45224a45229249249129149249244948948a49249225229128948a4894522512512912524524914524400000022922536db6db69a52496c,0x224949124a49148a45124a45249245248a28a44949228944a48a49229125229148000000000000000000000049224a49324944924a2924526db6da6db72492d,0x244a45248949229249249145248a49249249168a49348a49248949128a48a48a48a28944a44944a24944925249249249248924a24a49a48a69b69b8da72496d,0x1249249249249249249249249249249249249249249349249249249249249249248a24944944948944a24a24a49249249244a45225249244a49b69b49b6e476d]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t353 : (Cert 353 357) :=
  group_ok (x:=353) (ws:=[0x1245245249149229249249145249249249249249249348a49248949149248a48a48928a44924948948924a45249248a49248000000124924b6db6db69b72496d,0x9248a45248949249249249145248a49249249149249348a49248a49149249248a40000000000000000000000124a49245144949228a29229269b4db49a6ec96e,0x9248a29249249249249229149229248a49145229229229225248a29225249149145124a28a28a45129248925245249249249229225229248a6db49b4da72476e,0x49248a29249249249a49249249229248a49145229229249225248a29225249149148928a48944928948a45128a49249249245229129228a24a69b69b4db72392e]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t357 : PLift (Cert 357 361) :=
  ⟨group_ok (x:=357) (ws:=[0x49249249249249249249229249249368a49245249229249245248a2924924914924914894492492514492924524524924924522492922d224b69b6db69a72476e,0x249248a29249249249a49349149249248a49145229229249225249249225249149144944945128945245228925245249249240000000924948a69b4db6da72396e,0x249249249249249249249229149249248a49149249249229225249229249249149200000000000000000000000924924924925124a2492892526db6db6db72496e,0x1248a48a29129125128945248945224945248925145125249225245225229228924928928948a25225125124929165224a49224a28929244a44b6da4936da92476e]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t361 : PLift (Cert 361 365) :=
  ⟨group_ok (x:=361) (ws:=[0x1248a48a29149129228a45249145244949248a25149129249249245229229229124944a28a25229245129245129144a29249224a44945244a24a6db6db49b924966,0x9248a48a49249249249145249149248a45249129149245249245249245229229244a25129248a49125129124a29145225249220000000a2894926db4db4da92396e,0x5249248a29229249228945248a45225245248929149125249249245225229229124800000000000000000000004924924944929244a49249129269b4db6d28e396e,0x45245144949225144a49249124945245249128a44a45245144a25149224949129245229249248949249249149149249249249224948925248a25a6db6db6da8e4966]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t365 : (Cert 365 369) :=
  group_ok (x:=365) (ws:=[0x49249249249249249249249249249249269249249249249249249249249249249249128924924945149145148924949144948900000008945149b6da69b49b92496d,0x249245248949249144a49249245245249249228a44a45249144a25249228949129244000000000000000000000008948a25129129249249245125b6da49a69392496e,0x244a29249249149229125229229245248a49228a49249229248a48a48a49229129248a49249249244a25228a25149248a4524914522522924912536db6da4da924766,0x1244a29249249149229129229229245248a49249249249249248a48a49249229149248945149225248a29244928a29249249349100000004929145a6db69b6d3923965]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t369 : PLift (Cert 369 373) :=
  ⟨group_ok (x:=369) (ws:=[0x1245249249249149249229249229249249249228a49249249249249249249249129248000000000000000000000024924a24928a45249248929125b6da49b69a91c72e,0x4944948925148944a49145128a28925128928a28a45244945248a24a4892912892892524914524924522924494494924924924920000000892492926db6da4d28e496e,0x9249249249249249249249249249249249249249249249249249249249249249249240000000000000000000000024a2492492492514494924912536db6936db8e4965,0x45125149149148948a49225144a44a25224924948a48945224a49145149124a28a29245144945144a28928945249128a48948949124948948945149b6db6db4938e496e]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t373 : PLift (Cert 373 377) :=
  ⟨group_ok (x:=373) (ws:=[0x45229149249248948a49225249249225245148949248a45248a49245149144a49229248924944a24924948a48944924b48948949148928929249125269371a6d392496e,0x149125149149149148a49249145244a25224964949248949225249145249145228a49224925145128a4892492492494924924924900000000c924929a69b6db49b92496d,0x249249249249249249249249249249249249249249249249249249249249249249249200000000000000000000000124925124944928a2914ca44929369b4da6da91c92e,0x1248a45229229929149148a48924a24a44a49244945248a44949125145224a28a24944948a48948929124929245128a49249249249124a2514ca4912536da6db4da92492e]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t377 : (Cert 377 381) :=
  group_ok (x:=377) (ws:=[0x1249249249249249249249249249249249249249249249249249249249249249249249248948a28945148944924a2492492914524880000004ca4892524925234d391c96e,0x9248a45249229129249269248924a25248a49244a45248a45149125149244a28a48948800000000000000000000000224928a2492514492494d248125a4d34da6db92396e,0x9229225148a44a49249249148949245245245245249249229228924a49149249249249225128949128945248924924a44929248a29000000044a29225b4d36e36db924976,0x49229225148a44a49249249148949245245245245249249229228924a4914924924924900000000000000000000000022924c929124944944a45228a2d34db6e24d392396e]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t381 : PLift (Cert 381 385) :=
  ⟨group_ok (x:=381) (ws:=[0x49249249149249249149229248a49249229229249249249249249245249249249249249224924a25245128a25124a2524924d249248a2492514922914d36d34db4db92492e,0x249249249249249249249249249249249249249249249249249249249249249249249248924928944929124929144a2524924d24914924522894924892936d26da6db91c92e,0x249249249249a49249149229248a49249229229249249249249249249249249249249249224925245228a48a29244a4924924d249248000000044944a2db6d26da6d392496e,0x1249249249249249249249249249249249249249249249249249249249249249249249248000000000000000000000000a49129124a2892514514924892d26d26db4da92476e]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t385 : PLift (Cert 385 389) :=
  ⟨group_ok (x:=385) (ws:=[0x124924924d249249249249249249249249249249249249249249249249249249249249248948928944a24924929144945249249249248000000124a2894db6da71a6db92472e,0x924924924d24926924924924924924926d249249249249249249249249249249249249240000000000000000000000001124928925128a49125244a2922db6d36e36db92476e,0x9245129249229149249249249245249228a44a25229149248a49245248a25224a49249244929148948944944945128a49349249249249229125249248a2db6db6e36d371c96e,0x49249249249249249249249249349249249249249249249249269249249249249249249244928944a48928929124949249225229249224925124a4924892db6db6e26d391cb2e]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem t389 : (Cert 389 393) :=
  group_ok (x:=389) (ws:=[0x49249249249229149249249249245249229244a45249149248a49245248a45225249249244924a25228a28a45149224929245229249225128924a4922922db6d36e26db91bbae,0x249245249249249149249249249249249229244a45249149248a49245248a45228a4924922914514512914494512524492922522924922492922524924892db6d36d36d3924966,0x249249229249229149249249249245249248a44a29229149268a49245249245244a49249224925145149128944a64928929249249249248924949249224929b6d36d34d4924b66,0x1249249249249249249249249249249249249249249249249249249249249249249249249225224925224944a44a4894914922522924922000000012512892db6db6da6dc71bb6e]) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t393 : PLift (Cert 393 396) :=
  ⟨group_ok (x:=393) (ws:=[0x1249245129249229149249249249249249228a45229249149248a49245248a25229249249200000000000000000000000024a24944924929229149249128a4db69a6db6d4924b6e,0x5149128965245124a44945144a48a44925248a44924a25124925125244949124944944a28944945244a2892914492912914924924924924912512494924494db6db6d26dc724b66,0x9249249249249249249249249249249249249249249249249249249249249249249249249244924949148925144a24a28949245245225125224a2524924516db69369a6d472496e]) (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private def t396 : PLift (Cert 396 400) :=
  ⟨group_ok (x:=396) (ws:=[0x45149149249245124a49249248a49348949249248a29249229129249249249149144a48a49124925224924944924a2922894924924924924514492514924496db4da69269c91bb6e,0x49249249249249249249249249249249249249249249249249249249249249249249249249249248a49144a2914914894524524924524520000000092514496db6db6db6dc924b6e,0x225149248a49245124a48a45144a48a44949249248a24a49128a29149249149129145248a28000000000000000000000000044924a24a45129149128b4524496db6da6d36dc924b6e,0x129249228a29249145249245249249225228a48a25249149245224a49249149245245249228a48924928a29224924924a2924924924924922512522924914514db6db6db69c924b6e]) (by decide +kernel)⟩

private theorem all_rows : Cert 14 400 :=
  (combined (combined (combined (combined (combined (combined t14 t56.down) (combined t78.down t95)) (combined (combined t110.down t122.down) (combined t134 t145.down))) (combined (combined (combined t155.down t164) (combined t173.down t181.down)) (combined (combined t189 t197.down) (combined t204.down t211)))) (combined (combined (combined (combined t218.down t225.down) (combined t231 t238.down)) (combined (combined t244.down t250) (combined t256.down t261.down))) (combined (combined (combined t267 t272.down) (combined t278.down t283)) (combined (combined t288.down t293.down) (combined t298 t303.down))))) (combined (combined (combined (combined (combined t308.down t313) (combined t318.down t322.down)) (combined (combined t327 t331.down) (combined t336.down t340))) (combined (combined (combined t344.down t349.down) (combined t353 t357.down)) (combined (combined t361.down t365) (combined t369.down t373.down)))) (combined (combined (combined t377 t381.down) (combined t385.down t389)) (combined t393.down t396.down))))

end RowF

theorem OMA.solution : OMA.R_arxiv_2604_14639_R3_H4_R1.H1 :=
  RowF.finish_all RowF.all_rows
