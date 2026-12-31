import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Fourth-order lifts for six cubics and three quartics

The selected line is ±(dY−t), with d = 1 or 2 and t affine in X.
Use the absolute value of the entire residual at (d,t) for R.
On lines 43 and 44 this includes a repeated grid factor and the
additional factor 5X±8. The residual is nonzero over the integers
by the lower bound on X and finite tests modulo 11, 13 or 17.

Two homogeneous Newton steps lift the relation modulo R⁴. Polynomial
identities certify the derivative and the other 47 forms are units
modulo p. The two products then reduce to the neighbors of the selected
index. For indices 42 and 45–47 these sets are empty. Otherwise an
explicit polynomial square identity handles each neighbor product.
-/

namespace OMA.SevenHigh

def f (d t : ℤ) := t*(t^2-d^2)*(t^2-4*d^2)*(t^2-9*d^2)

def df (d t : ℤ) := 7*t^6-70*d^2*t^4+147*d^4*t^2-36*d^6

private lemma coprod {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) : ¬ (p : ℤ) ∣ a*b := by
  rw [Int.natCast_dvd, Int.natAbs_mul, (Fact.out : p.Prime).dvd_mul]
  exact fun h => h.elim (fun h' => ha (Int.natCast_dvd.mpr h'))
    (fun h' => hb (Int.natCast_dvd.mpr h'))

-- The linear term of this homogeneous Newton step cancels the old residual.
private lemma newtonResidual (d t T E P : ℤ)
    (he : E = f d t - d^7*T) (hp : P = df d t) :
    ∃ g : ℤ, f (P*d) (P*t-E) - (P*d)^7*T = E^2*g := by
  let X := P*d
  let Y := P*t
  let g := 21*Y^5 - 35*Y^4*E + 35*Y^3*E^2 - 21*Y^2*E^3 + 7*Y*E^4 - E^5
      - 14*X^2*(10*Y^3 - 10*Y^2*E + 5*Y*E^2 - E^3) + 49*X^4*(3*Y-E)
  refine ⟨g, ?_⟩
  calc
    _ = P^7*(f d t - d^7*T) - E*P^6*df d t + E^2*g := by
      unfold f df
      dsimp only [g, X, Y]
      ring
    _ = _ := by rw [← he, ← hp]; ring

private lemma newtonSimple {p : ℕ} [Fact p.Prime] (d t E P : ℤ)
    (hp : P = df d t) (hz : (p : ℤ) ∣ E) (hs : ¬ (p : ℤ) ∣ P) :
    ¬ (p : ℤ) ∣ df (P*d) (P*t-E) := by
  have hm : P*t-E ≡ P*t [ZMOD (p : ℤ)] := by
    simpa only [sub_zero] using
      (Int.ModEq.refl (P*t)).sub (Int.modEq_zero_iff_dvd.mpr hz)
  have hm' : df (P*d) (P*t-E) ≡ df (P*d) (P*t) [ZMOD (p : ℤ)] :=
    ((((hm.pow 6).mul_left 7).sub ((hm.pow 4).mul_left (70*(P*d)^2))).add
      ((hm.pow 2).mul_left (147*(P*d)^4))).sub_right (36*(P*d)^6)
  have hsc : df (P*d) (P*t) = P^7 := by
    calc
      _ = P^6 * df d t := by unfold df; ring
      _ = _ := by rw [← hp]; ring
  rw [hm'.dvd_iff, hsc, Int.natCast_dvd, Int.natAbs_pow]
  exact fun h => hs (Int.natCast_dvd.mpr ((Fact.out : p.Prime).dvd_of_dvd_pow h))

lemma liftRow {p : ℕ} [Fact p.Prime] (d t T : ℤ) (hd : ¬ (p:ℤ) ∣ d)
    (h0 : f d t - d^7*T ≠ 0) (hz : (p:ℤ) ∣ f d t - d^7*T)
    (hdf : ¬ (p:ℤ) ∣ df d t) :
    ∃ (R : ℕ) (u C w : ℤ), 0 < R ∧ p ∣ R ∧ ¬ (p:ℤ) ∣ u ∧ ¬ (p:ℤ) ∣ w ∧
      C = u*t + (R:ℤ)*w ∧ ¬ (p:ℤ) ∣ df (u*d) C ∧
      (R:ℤ)^4 ∣ f (u*d) C - (u*d)^7*T := by
  let E := f d t - d^7*T
  let P := df d t
  let X := P*d
  let Y := P*t-E
  let E' := f X Y - X^7*T
  let Q := df X Y
  obtain ⟨g, hg⟩ := newtonResidual d t T E P rfl rfl
  change E' = E^2*g at hg
  have hq : ¬ (p:ℤ) ∣ Q := newtonSimple d t E P rfl hz hdf
  have hz' : (p:ℤ) ∣ E' := by
    rw [hg, sq]
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hz)
  obtain ⟨g', hg'⟩ := newtonResidual X Y T E' Q rfl rfl
  have hq' := newtonSimple X Y E' Q rfl hz' hq
  have hs : ¬ (p:ℤ) ∣ E.sign := by
    have h : E.sign.natAbs = 1 := by
      rcases lt_or_gt_of_ne (show E ≠ 0 from h0) with h|h
      · rw [Int.sign_eq_neg_one_of_neg h]; rfl
      · rw [Int.sign_eq_one_of_pos h]; rfl
    rw [Int.natCast_dvd, h]
    exact (Fact.out : p.Prime).not_dvd_one
  have hw : ¬ (p:ℤ) ∣ E*g + Q := by
    rw [Int.dvd_add_right (Int.dvd_mul_of_dvd_left hz)]
    exact hq
  refine ⟨E.natAbs, Q*P, Q*Y-E', -(E.sign*(E*g+Q)), Int.natAbs_pos.mpr h0,
    Int.natCast_dvd.mp hz, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => coprod (coprod hq hdf) hd (Int.dvd_mul_of_dvd_left h)
  · rw [Int.dvd_neg]
    exact coprod hs hw
  · rw [hg, mul_neg, ← mul_assoc (E.natAbs : ℤ), mul_comm (E.natAbs : ℤ),
      Int.sign_mul_natAbs]
    dsimp only [Y]
    ring
  · rw [mul_assoc Q P d]
    exact hq'
  · rw [mul_assoc Q P d, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Int.natAbs_sq]
    change (E^2)^2 ∣ f (Q*X) (Q*Y-E') - (Q*X)^7*T
    rw [hg', hg, mul_pow]
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_right _ _)

end OMA.SevenHigh

namespace OMA.SevenHigh

open Finset

def orderAt (k i : ℕ) := if i = k then 1 else 0

def adj (k t : ℕ) : List ℕ :=
  (List.range 48).filter (fun j => t.testBit (max k j * (max k j + 1) / 2 + min k j))

private lemma maskFiltered (n : ℕ) (b : ℕ → Bool) (U : ℕ → ℤ) :
    (∏ j ∈ range n, if b j then U j else (1 : ℤ)) =
      (((List.range n).filter b).map U).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, List.range_succ, List.filter_append, List.map_append,
      List.prod_append]
    cases h : b n <;> simp [h]

lemma maskProd (k t : ℕ) (hk : k < 48) (hd : t.testBit (k*(k+1)/2+k) = false)
    (U : ℕ → ℤ) :
    (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
      (-1)^(orderAt k i*orderAt k j)*U i^(orderAt k j)*U j^(orderAt k i) else (1:ℤ)) =
        ((adj k t).map U).prod := by
  let b := fun j : ℕ => t.testBit (max k j * (max k j + 1) / 2 + min k j)
  let row := fun i : ℕ => ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
    (-1)^(orderAt k i*orderAt k j)*U i^(orderAt k j)*U j^(orderAt k i) else (1:ℤ)
  have hrow (i : ℕ) (h : i ≠ k) (j : ℕ) (h' : j ≠ k) :
      (if t.testBit (i*(i+1)/2+j) then
        (-1)^(orderAt k i*orderAt k j)*U i^(orderAt k j)*U j^(orderAt k i) else (1:ℤ))
        = 1 := by simp [orderAt, h, h']
  suffices he : ∀ n : ℕ, k + 1 ≤ n →
      (∏ i ∈ range n, row i) = ∏ j ∈ range n, if b j then U j else 1 by
    exact (he 48 hk).trans (maskFiltered 48 b U)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [prod_range_succ]
    have hlt : (∏ i ∈ range k, row i) = 1 := by
      refine prod_eq_one fun i hi => prod_eq_one fun j hj => ?_
      simp only [mem_range] at hi hj
      exact hrow i (by omega) j (by omega)
    rw [hlt, one_mul]
    refine prod_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
    by_cases h : j = k
    · subst j
      simp [b, hd]
    · simp [b, orderAt, h, max_eq_left hjk, min_eq_right hjk]
  | succ n hn ih =>
    rw [prod_range_succ, ih, prod_range_succ]
    congr 1
    unfold row
    rw [prod_eq_single_of_mem k (mem_range.mpr (show k < n + 1 by omega))
      (fun j _ hj => hrow n (by omega) j hj)]
    simp [b, orderAt, show n ≠ k by omega, max_eq_right (show k ≤ n by omega),
      min_eq_left (show k ≤ n by omega)]

private lemma scaleNeighbors {p : ℕ} [Fact p.Prime]
    (U : ℕ → ℤ) (g : ℕ → ZMod p) (s : ZMod p) (l : List ℕ)
    (hv : ∀ j ∈ l, g j = s * (U j : ZMod p) ∧ (U j : ZMod p) ≠ 0) :
    (l.map g).prod = s^l.length * ((l.map U).prod : ZMod p) ∧
      ((l.map U).prod : ZMod p) ≠ 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨a, b⟩ := hv j List.mem_cons_self
    obtain ⟨c, d⟩ := ih (fun i h => hv i (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.prod_cons, Int.cast_mul, List.length_cons]
    refine ⟨?_, mul_ne_zero b d⟩
    rw [a, c, pow_succ]
    ac_rfl

private lemma liftMaskSquare {p : ℕ} [Fact p.Prime] (A : ℤ) (ha : (A : ZMod p) ≠ 0)
    (s : ZMod p) (hs : s ≠ 0) (n : ℕ)
    (hsq : ∃ w : ZMod p, s^(n%2) * (s^n * (A : ZMod p)) = w^2) :
    ∃ z : ℤ, z.gcd p = 1 ∧ A % p = z^2 % p := by
  obtain ⟨w, hw⟩ := hsq
  let r := w / s^((n+1)/2)
  have hr : r^2 = (A : ZMod p) := by
    unfold r
    rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hs)), ← hw, ← pow_mul,
      show (n+1)/2*2 = n%2 + n by omega, pow_add]
    ac_rfl
  have rn : r ≠ 0 := by
    intro h
    exact ha (by rw [← hr, h, sq, zero_mul])
  have hn : ¬ p ∣ r.val := by
    intro h
    exact rn ((ZMod.natCast_zmod_val r).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have cop : Nat.Coprime p r.val := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn
  refine ⟨(r.val : ℤ), ?_, ?_⟩
  · rw [Int.gcd_natCast_natCast]
    exact cop.symm.gcd_eq_one
  · apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
    rw [Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, hr]

lemma maskLift {p : ℕ} [Fact p.Prime] (k t : ℕ) (hk : k < 48)
    (hd : t.testBit (k*(k+1)/2+k) = false)
    (U : ℕ → ℤ) (hu : ∀ i < 48, ¬ (p:ℤ) ∣ U i)
    (s : ZMod p) (hs : s ≠ 0) (g : ℕ → ZMod p)
    (hg : ∀ i < 48, i ≠ k → g i = s * (U i : ZMod p))
    (hsq : ∃ w : ZMod p, s^((adj k t).length % 2) * ((adj k t).map g).prod = w^2) :
    ∃ z : ℤ, z.gcd p = 1 ∧
      (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
        (-1)^(orderAt k i*orderAt k j)*U i^(orderAt k j)*U j^(orderAt k i) else (1:ℤ)) % p =
      z^2 % p := by
  have hv (i : ℕ) (hi : i ∈ adj k t) : g i = s * (U i : ZMod p) ∧ (U i : ZMod p) ≠ 0 := by
    obtain ⟨hr, hb⟩ := List.mem_filter.mp hi
    have hl := List.mem_range.mp hr
    have ne : i ≠ k := by
      intro h
      subst i
      simp only [max_self, min_self, hd, Bool.false_eq_true] at hb
    exact ⟨hg i hl ne, fun h => hu i hl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)⟩
  obtain ⟨e, ne⟩ := scaleNeighbors U g s (adj k t) hv
  rw [maskProd k t hk hd U]
  rw [e] at hsq
  exact liftMaskSquare _ ne s hs _ hsq

end OMA.SevenHigh

open Finset
namespace OMA.SevenHigh

private def bad : ℕ := 0x4da5864d9622542103c3cacc70e747c0900d3405063b2b958fc47b376e8c76287e06985771ee27a18d9a9083c3e1d63c3d4d854d848002b8d1c2b896e6d99cab935fd2934d9b14c6e043f51
private def maskA : ℕ := 0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800
private def maskB : ℕ := 0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400
private def vals (X Y : ℕ) : List ℕ :=
  [2, 3, 5, 7, X, Y, X-1,
    X+1, Y-1, Y+1, Y-X, X+Y, X-2, X+2,
    Y-2, Y+2, Y-X-1, Y-X+1, X+Y-1, X+Y+1, X-3,
    X+3, Y-3, Y-X-2, Y-X+2, X+Y-2, X+Y+2, 2*X+Y,
    4*X-Y, 2*X+Y-1, 2*X+Y+1, 2*Y-X-1, 2*Y-X+1, 2*X-Y+1, 2*X-Y-1,
    X+Y-3, X+Y+3, Y-X-3, 2*X+Y-3, 2*X+Y+3, 2*Y-X-3, 2*Y-X+3,
    2*X-Y+3, 4*X-Y+9, 4*X-Y-9, 2*Y-X, 2*X-Y+2, 2*X-Y-2]

private def grid {K : Type} [Field K] (s x y : K) : List K :=
  [2*s, 3*s, 5*s, 7*s, x,
    y, x - s, x + s, y - s, y + s,
    y - x, x + y, x - 2*s, x + 2*s, y - 2*s,
    y + 2*s, y - x - s, y + s - x, x + y - s, x + y + s,
    x - 3*s, x + 3*s, y - 3*s, y - x - 2*s, y + 2*s - x,
    x + y - 2*s, x + y + 2*s, 2*x + y, 4*x - y, 2*x + y - s,
    2*x + y + s, 2*y - x - s, 2*y + s - x, 2*x + s - y, 2*x - y - s,
    x + y - 3*s, x + y + 3*s, y - x - 3*s, 2*x + y - 3*s, 2*x + y + 3*s,
    2*y - x - 3*s, 2*y + 3*s - x, 2*x + 3*s - y, 4*x + 9*s - y, 4*x - y - 9*s,
    2*y - x, 2*x + 2*s - y, 2*x - y - 2*s]

private def testAt {K : Type} [Field K] (s x t : K) (j : ℕ) : K :=
  (grid s (s*x) t).getD j s

private def sqTest {K : Type} [Field K] (s : K) (g : ℕ → K) (l : List ℕ) : Prop :=
  ∃ w : K, s^(l.length % 2) * (l.map g).prod = w^2

private def regular {K : Type} [Field K] (x s t : K) (k : ℕ) : Prop :=
  t*(t^2-s^2)*(t^2-4*s^2)*(t^2-9*s^2) = s^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) ∧
  7*t^6-70*s^2*t^4+147*s^4*t^2-36*s^6 ≠ 0 ∧
  (∀ i < 48, i ≠ k → testAt s x t i ≠ 0) ∧
  sqTest s (testAt s x t) (adj k maskA) ∧
  sqTest s (testAt s x t) (adj k maskB)

private def safe (K : Type) [Field K] := (2 * 3 * 5 * 7 * (bad : K)) ≠ 0

private lemma scalar {K : Type} [Field K] (h : safe K) (a b : ℕ)
    (hd : (2*3*5*7*bad)^b % a = 0) : (a : K) ≠ 0 := by
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hd
  have q := congrArg (fun z : ℕ => (z : K)) hu
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at q
  intro hz
  rw [hz, zero_mul] at q
  exact pow_ne_zero b h q

private lemma divideSquare {K : Type} [Field K] (a b c : K) (ha : a ≠ 0)
    (h : c^2 = a^2*b) : ∃ w : K, b = w^2 := by
  refine ⟨c/a, ?_⟩
  rw [div_pow, h, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]

private lemma runRange {P : ℕ → Prop} (h : ∀ i ∈ List.range 48, P i) :
    ∀ i < 48, P i := fun i hi => h i (List.mem_range.mpr hi)

private lemma indices : List.range 48 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] := by decide

private def Signatures : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (k t : ℕ), k < 48 → t.testBit (k*(k+1)/2+k) = false →
    ∀ (U : ℕ → ℤ), (∀ i < 48, ¬ (p:ℤ) ∣ U i) → ∀ s : ZMod p, s ≠ 0 →
    ∀ g : ℕ → ZMod p, (∀ i < 48, i ≠ k → g i = s * (U i : ZMod p)) →
    sqTest s g (adj k t) →
    ∃ z : ℤ, z.gcd p = 1 ∧
      (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j)
        then (-1)^(orderAt k i*orderAt k j)*U i^(orderAt k j)*U j^(orderAt k i)
        else (1:ℤ)) % p = z^2 % p

private def Witness (X Y p : ℕ) : Prop :=
  ∃ (R:ℕ) (s C:ℤ) (I:ℕ→ℕ) (U:ℕ→ℤ),
    let Z:=s*(Y:ℤ)
    let T:=s^7*(4*((X*(X^2-1)*(X^2-4)*(X^2-9):ℕ):ℤ))
    0<R∧p∣R∧¬ (p:ℤ)∣s∧(p:ℤ)∣Z-C∧¬ (p:ℤ)∣(7*C^6-70*s^2*C^4+147*s^4*C^2-36*s^6)∧
    (R:ℤ)^4∣C*(C^2-s^2)*(C^2-4*s^2)*(C^2-9*s^2)-T∧
    (∀ i<48, I i<4∧¬ (p:ℤ)∣U i∧
      ∃ A b:ℤ, s*((vals X Y).getD i 1:ℤ)=(R:ℤ)^(I i)*A+(Z-C)*b∧A≡s*U i [ZMOD (p:ℤ)])∧
    ∀ t∈([maskA,maskB]:List ℕ), ∃ z:ℤ, z.gcd p=1∧
    (∏ i∈range 48, ∏ j∈range (i+1), if t.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=
      z^2%p

private def input (X : ℕ) : ℤ := 4 * ((X*(X^2-1)*(X^2-4)*(X^2-9) : ℕ) : ℤ)

private lemma input_eq {X : ℕ} (lo : 11 ≤ X) :
    input X = 4 * ((X:ℤ)*((X:ℤ)^2-1)*((X:ℤ)^2-4)*((X:ℤ)^2-9)) := by
  have h : 9 ≤ X^2 := by nlinarith
  simp (disch := omega) only [input, Nat.cast_mul, Nat.cast_sub, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat]

private lemma getMapped {K : Type} (g : ℕ → K) (l : List ℕ) (i : ℕ) :
    (l.map g).getD i (g 1) = g (l.getD i 1) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma scaled {K : Type} [Field K] {X Y : ℕ} (gap : X+7 ≤ Y)
    (le : Y+4 ≤ 2*X) (s : K) (i : ℕ) :
    testAt s (X:K) (s*(Y:K)) i = s*(((vals X Y).getD i 1 : ℕ) : K) := by
  have ht : (vals X Y).map (fun a : ℕ => s * (a : K)) = grid s (s*(X:K)) (s*(Y:K)) := by
    simp (disch := omega) only [vals, grid, List.map_cons, List.map_nil, Nat.cast_add,
      Nat.cast_sub, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, mul_add, mul_sub, mul_one]
    simp only [List.cons.injEq]
    repeat' first | constructor | ring
  have q := getMapped (fun a : ℕ => s * (a : K)) (vals X Y) i
  rw [ht, Nat.cast_one, mul_one] at q
  exact q

private lemma unitCast {p : ℕ} {v : ℤ} (h : ¬ (p:ℤ) ∣ v) : (v : ZMod p) ≠ 0 :=
  fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp e)

private lemma notDvd {p : ℕ} {v : ℤ} (h : (v : ZMod p) ≠ 0) : ¬ (p:ℤ) ∣ v :=
  fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mpr e)

private lemma smallUnits {p : ℕ} [Fact p.Prime] (hp : 7 < p) (hb : ¬ p ∣ bad) :
    safe (ZMod p) := by
  have nz (k : ℕ) (hk : 0 < k) (hk' : k ≤ 7) : (k : ZMod p) ≠ 0 := by
    intro e
    exact (hk'.trans_lt hp).not_ge (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp e))
  have nb : (bad : ZMod p) ≠ 0 := fun e => hb ((ZMod.natCast_eq_zero_iff bad p).mp e)
  unfold safe
  simpa only [Nat.cast_ofNat] using mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (nz 2 (by decide) (by decide)) (nz 3 (by decide) (by decide)))
    (nz 5 (by decide) (by decide))) (nz 7 (by decide) (by decide))) nb

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private lemma assemble {X Y p : ℕ} [Fact p.Prime] (signs : Signatures)
    (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X)
    (k : ℕ) (hk : k < 48)
    (ha : maskA.testBit (k*(k+1)/2+k) = false)
    (hb : maskB.testBit (k*(k+1)/2+k) = false)
    (d t e : ℤ) (hd : (d : ZMod p) ≠ 0) (he : (e : ZMod p) ≠ 0)
    (line : ((vals X Y).getD k 1 : ℤ) = e * (d*(Y:ℤ)-t))
    (ht : (t : ZMod p) = (d : ZMod p)*(Y : ZMod p))
    (h0 : f d t - d^7 * input X ≠ 0)
    (reg : regular (X : ZMod p) (d : ZMod p) (t : ZMod p) k) : Witness X Y p := by
  obtain ⟨curve, simple, nz, left, right⟩ := reg
  have hz : (p:ℤ) ∣ f d t - d^7 * input X := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [input_eq (by omega)]
    simp only [f, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_one, Int.cast_natCast]
    exact sub_eq_zero.mpr curve
  have hdf : ¬ (p:ℤ) ∣ df d t := by
    apply notDvd
    simpa only [df, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat] using simple
  obtain ⟨R,u,C,w,pos,pr,hu,hw,hC,hder,hpow⟩ :=
    liftRow d t (input X) (notDvd hd) h0 hz hdf
  let s := u*d
  let A := e*d*w
  have hs : (s : ZMod p) ≠ 0 := by
    rw [show s = u*d by rfl, Int.cast_mul]
    exact mul_ne_zero (unitCast hu) hd
  have hA : (A : ZMod p) ≠ 0 := by
    simp only [A, Int.cast_mul]
    exact mul_ne_zero (mul_ne_zero he hd) (unitCast hw)
  let v : ℤ := ((A : ZMod p) / (s : ZMod p)).val
  have hv : (v : ZMod p) = (A : ZMod p) / (s : ZMod p) := by
    simp only [v, Int.cast_natCast, ZMod.natCast_zmod_val]
  let U := fun i => if i = k then v else ((vals X Y).getD i 1 : ℤ)
  let g := testAt (d : ZMod p) (X : ZMod p) (t : ZMod p)
  have hg (i : ℕ) (_ : i < 48) (hi : i ≠ k) : g i = (d : ZMod p)*(U i : ZMod p) := by
    simp only [g, U, if_neg hi, Int.cast_natCast, ht, scaled gap le]
  have units (i : ℕ) (hi : i < 48) : ¬ (p:ℤ) ∣ U i := by
    apply notDvd
    by_cases h : i = k
    · simp only [U, if_pos h, hv]
      exact div_ne_zero hA hs
    · intro z
      have z' := hg i hi h
      rw [z, mul_zero] at z'
      exact nz i hi h z'
  refine ⟨R,s,C,orderAt k,U,pos,pr,notDvd hs,?_,hder,hpow,?_,?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr pr
    simp only [s, hC, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, ht, z]
    ring
  · intro i hi
    refine ⟨?_, units i hi, ?_⟩
    · unfold orderAt
      split <;> decide
    by_cases h : i = k
    · subst i
      refine ⟨A,e*d,?_,?_⟩
      · simp only [orderAt, if_pos, pow_one, line, s, hC, A]
        ring
      · apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
        rw [Int.cast_mul s (U k), show U k = v by simp [U], hv, mul_div_cancel₀ _ hs]
    · refine ⟨s*((vals X Y).getD i 1 : ℤ),0,?_,?_⟩
      · simp only [orderAt, if_neg h, pow_zero, one_mul, mul_zero, add_zero]
      · simp only [U, if_neg h, Int.ModEq.refl]
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact signs k maskA hk ha U units d hd g hg left
    · exact signs k maskB hk hb U units d hd g hg right

-- Cubic intersection on form 39.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row39 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 11*x^3 + 46*x^2 + 65*x + 18 = 0) : regular x 1 (-2*x - 3) 39 := by
  have curve : (-2*x - 3)*((-2*x - 3)^2-1^2)*((-2*x - 3)^2-4*1^2)*((-2*x - 3)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-12*x^4 - 72*x^3 - 132*x^2 - 72*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((-2*x - 3))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (793800 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 793800 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-1628*x^2 - 6313*x - 7352) * hz + (-62160*x^3 - 74340*x^2 + 98070*x + 44100) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((-2*x - 3) - 1)*((-2*x - 3) + 1)*((-2*x - 3) - (1*x))*((1*x) + (-2*x - 3))*((1*x) - 2*1)*((1*x) + 2*1)*((-2*x - 3) - 2*1)*((-2*x - 3) + 2*1) ≠ 0 := by
    have nc : (1064448000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 1064448000 12 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-2555223*x^2 - 10882664*x - 14556693) * hz + (11150064*x^7 + 112361088*x^6 + 395679372*x^5 + 382060956*x^4 - 1013478348*x^3 - 3057670572*x^2 - 2973295056*x - 1105399440) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((-2*x - 3) - (1*x) - 1)*((-2*x - 3) + 1 - (1*x))*((1*x) + (-2*x - 3) - 1)*((1*x) + (-2*x - 3) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((-2*x - 3) - 3*1)*((-2*x - 3) - (1*x) - 2*1) ≠ 0 := by
    have nc : (423783360000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 423783360000 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-92481631*x^2 - 386519408*x - 272765221) * hz + (454000734*x^7 + 5749586352*x^6 + 23263981152*x^5 + 8187956884*x^4 - 185960346558*x^3 - 513296008228*x^2 - 540452273376*x - 238311092160) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((-2*x - 3) + 2*1 - (1*x))*((1*x) + (-2*x - 3) - 2*1)*((1*x) + (-2*x - 3) + 2*1)*(2*(1*x) + (-2*x - 3))*(4*(1*x) - (-2*x - 3))*(2*(1*x) + (-2*x - 3) - 1)*(2*(1*x) + (-2*x - 3) + 1)*(2*(-2*x - 3) - (1*x) - 1) ≠ 0 := by
    have nc : (6547685760 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 6547685760 7 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (77359612*x^2 + 295452391*x + 350338782) * hz + (15190614720*x^4 + 119561111568*x^3 + 256475645784*x^2 + 202061979216*x + 49411189800) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(-2*x - 3) + 1 - (1*x))*(2*(1*x) + 1 - (-2*x - 3))*(2*(1*x) - (-2*x - 3) - 1)*((1*x) + (-2*x - 3) - 3*1)*((1*x) + (-2*x - 3) + 3*1)*((-2*x - 3) - (1*x) - 3*1)*(2*(1*x) + (-2*x - 3) - 3*1)*(2*(-2*x - 3) - (1*x) - 3*1) ≠ 0 := by
    have nc : (499293849600 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 499293849600 11 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-77503217*x^2 - 298279816*x - 352927427) * hz + (50729378400*x^6 + 607068015120*x^5 + 2477602270800*x^4 + 4601900872080*x^3 + 4035770378640*x^2 + 1424479508640*x + 27738547200) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n33⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(-2*x - 3) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (-2*x - 3))*(4*(1*x) + 9*1 - (-2*x - 3))*(4*(1*x) - (-2*x - 3) - 9*1)*(2*(-2*x - 3) - (1*x))*(2*(1*x) + 2*1 - (-2*x - 3))*(2*(1*x) - (-2*x - 3) - 2*1)*(7*(-2*x - 3)^6-70*1^2*(-2*x - 3)^4+147*1^4*(-2*x - 3)^2-36*1^6) ≠ 0 := by
    have nc : (152240109440870836623974400 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 152240109440870836623974400 13 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-88992926882503288931*x^2 - 340109530998233294512*x - 403247773133162336657) * hz + (208767698147056442746060800*x^12 + 3014593233552673002814832640*x^11 + 18733032568946573589780827136*x^10 + 64944223561970478717139459584*x^9 + 134481186115256204350243229952*x^8 + 158205510291176944544373264000*x^7 + 64820223426823679709403651584*x^6 - 92139891549212499796049586048*x^5 - 169377568531235000808684617088*x^4 - 124894509679943145256018541184*x^3 - 48252504865576378331532744576*x^2 - 9123301687634569178432634240*x - 618673152918867908378745600) * q
  obtain ⟨u40,n48⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n47⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n46⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n45⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n44⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n43⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n42⟩ := mul_ne_zero_iff.mp u40
  have n41 := u40
  refine ⟨curve, n48, ?_, ?_, ?_⟩
  · apply runRange
    rw [indices]
    simp only [List.forall_mem_cons]
    exact ⟨fun _ => n0, fun _ => n1, fun _ => n2, fun _ => n3, fun _ => n4,
    fun _ => n5, fun _ => n6, fun _ => n7, fun _ => n8, fun _ => n9,
    fun _ => n10, fun _ => n11, fun _ => n12, fun _ => n13, fun _ => n14,
    fun _ => n15, fun _ => n16, fun _ => n17, fun _ => n18, fun _ => n19,
    fun _ => n20, fun _ => n21, fun _ => n22, fun _ => n23, fun _ => n24,
    fun _ => n25, fun _ => n26, fun _ => n27, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun ne => (ne rfl).elim,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 39 maskA = [0,2,3,5,6,7,8,11,12,15,24] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^1 * (((2:K)*1) * (((5:K)*1) * (((7:K)*1) * (((-2*x - 3)) * (((1*x) - 1) * (((1*x) + 1) * (((-2*x - 3) - 1) * (((1*x) + (-2*x - 3)) * (((1*x) - 2*1) * (((-2*x - 3) + 2*1) * (((-2*x - 3) + 2*1 - (1*x)) * (1)))))))))))) = w^2
    have nc : (121 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 121 2 (by decide +kernel)
    refine divideSquare 121 _ (24220*x^2 + 59500*x + 19320) nc ?_
    linear_combination (2236080*x^5 + 2574880*x^4 - 16340940*x^3 - 105840*x^2 + 62636980*x + 24836280) * q
  · unfold sqTest
    rw [show adj 39 maskB = [5,6,9,11,12,16] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((-2*x - 3)) * (((1*x) - 1) * (((-2*x - 3) + 1) * (((1*x) + (-2*x - 3)) * (((1*x) - 2*1) * (((-2*x - 3) - (1*x) - 1) * (1))))))) = w^2
    have nc : (11 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 11 1 (by decide +kernel)
    refine divideSquare 11 _ (-46*x^2 - 142*x + 48) nc ?_
    linear_combination (-132*x^3 + 46*x^2 + 1066*x - 840) * q

-- Cubic intersection on form 40.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row40 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 73*x^3 - 3*x^2 - 313*x - 45 = 0) : regular x 2 (x + 3) 40 := by
  have curve : (x + 3)*((x + 3)^2-2^2)*((x + 3)^2-4*2^2)*((x + 3)^2-9*2^2) =
      (2:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-7*x^4 + 70*x^2 - 63) * q
  have u0 : ((2:K)*2)*((3:K)*2)*((5:K)*2)*((7:K)*2)*((2*x))*((x + 3))*((2*x) - 2)*((2*x) + 2) ≠ 0 := by
    have nc : (10683187200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 10683187200 15 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-241192*x^2 + 63567*x + 996907) * hz + (88811520*x^3 + 246677760*x^2 - 135179520*x - 237404160) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((x + 3) - 2)*((x + 3) + 2)*((x + 3) - (2*x))*((2*x) + (x + 3))*((2*x) - 2*2)*((2*x) + 2*2)*((x + 3) - 2*2)*((x + 3) + 2*2) ≠ 0 := by
    have nc : (630639820800 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 630639820800 20 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (285661337*x^2 - 586828616*x + 59799375) * hz + (46958028*x^7 + 375045084*x^6 - 597192264*x^5 - 5904072360*x^4 + 5884939692*x^3 + 13393145916*x^2 - 8071857456*x - 7316688240) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((x + 3) - (2*x) - 2)*((x + 3) + 2 - (2*x))*((2*x) + (x + 3) - 2)*((2*x) + (x + 3) + 2)*((2*x) - 3*2)*((2*x) + 3*2)*((x + 3) - 3*2)*((x + 3) - (2*x) - 2*2) ≠ 0 := by
    have nc : (105472563609600 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 105472563609600 20 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (19383181555*x^2 - 4391797278*x - 72783363121) * hz + (9558829260*x^7 - 59125964796*x^6 - 84179636452*x^5 + 804710997620*x^4 + 33444679780*x^3 - 2677196028404*x^2 - 416604096588*x + 2023167040380) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((x + 3) + 2*2 - (2*x))*((2*x) + (x + 3) - 2*2)*((2*x) + (x + 3) + 2*2)*(2*(2*x) + (x + 3))*(4*(2*x) - (x + 3))*(2*(2*x) + (x + 3) - 2)*(2*(2*x) + (x + 3) + 2)*(2*(x + 3) - (2*x) - 2) ≠ 0 := by
    have nc : (10547032800960184320 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 10547032800960184320 21 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-861880194959001*x^2 + 162080929514152*x + 3668283915542881) * hz + (-371907207413815500*x^6 + 1404147040291344600*x^5 + 7783127833542931740*x^4 + 4755529054667428240*x^3 - 3137094916313165460*x^2 - 1455877706889422440*x + 484605140758400580) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(x + 3) + 2 - (2*x))*(2*(2*x) + 2 - (x + 3))*(2*(2*x) - (x + 3) - 2)*((2*x) + (x + 3) - 3*2)*((2*x) + (x + 3) + 3*2)*((x + 3) - (2*x) - 3*2)*(2*(2*x) + (x + 3) - 3*2)*(2*(2*x) + (x + 3) + 3*2) ≠ 0 := by
    have nc : (2403072758985523200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 2403072758985523200 22 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (5115959670871*x^2 - 4217634482196*x - 15609854690611) * hz + (1135322557097400*x^6 + 3879043631038080*x^5 - 6823378862016552*x^4 - 20159014820749056*x^3 + 21189780125890344*x^2 + 15490304081170560*x - 23056059347797176) * q
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n33⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(x + 3) + 3*2 - (2*x))*(2*(2*x) + 3*2 - (x + 3))*(4*(2*x) + 9*2 - (x + 3))*(4*(2*x) - (x + 3) - 9*2)*(2*(x + 3) - (2*x))*(2*(2*x) + 2*2 - (x + 3))*(2*(2*x) - (x + 3) - 2*2)*(7*(x + 3)^6-70*2^2*(x + 3)^4+147*2^4*(x + 3)^2-36*2^6) ≠ 0 := by
    have nc : (4713417810255902067287654400 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 4713417810255902067287654400 27 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-11281919423396503799*x^2 + 17851338755708235612*x + 12408876037111399115) * hz + (103050597481717829604696*x^10 + 1504709456110827808120272*x^9 + 3242722909435164739792152*x^8 - 30516839121864105383865408*x^7 - 89446026949793423332628688*x^6 + 208256794783475086937822688*x^5 + 560030145583453001471920752*x^4 - 382866485182588502412254784*x^3 - 1072828838700946551835126152*x^2 - 355539950498148002873698608*x + 64286227092438218469684600) * q
  obtain ⟨u40,n48⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n47⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n46⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n45⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n44⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n43⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n42⟩ := mul_ne_zero_iff.mp u40
  have n41 := u40
  refine ⟨curve, n48, ?_, ?_, ?_⟩
  · apply runRange
    rw [indices]
    simp only [List.forall_mem_cons]
    exact ⟨fun _ => n0, fun _ => n1, fun _ => n2, fun _ => n3, fun _ => n4,
    fun _ => n5, fun _ => n6, fun _ => n7, fun _ => n8, fun _ => n9,
    fun _ => n10, fun _ => n11, fun _ => n12, fun _ => n13, fun _ => n14,
    fun _ => n15, fun _ => n16, fun _ => n17, fun _ => n18, fun _ => n19,
    fun _ => n20, fun _ => n21, fun _ => n22, fun _ => n23, fun _ => n24,
    fun _ => n25, fun _ => n26, fun _ => n27, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun ne => (ne rfl).elim, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 40 maskA = [2,6,13,15,19,29,34] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (2 : K)^1 * (((5:K)*2) * (((2*x) - 2) * (((2*x) + 2*2) * (((x + 3) + 2*2) * (((2*x) + (x + 3) + 2) * ((2*(2*x) + (x + 3) - 2) * ((2*(2*x) - (x + 3) - 2) * (1)))))))) = w^2
    have nc : (73 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 73 1 (by decide +kernel)
    refine divideSquare 73 _ (7480*x^2 + 14400*x - 4600) nc ?_
    linear_combination (-262800*x^3 - 2165760*x^2 - 1453840*x + 2845600) * q
  · unfold sqTest
    rw [show adj 40 maskB = [0,4,10,12,13,15,18,29,43] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (2 : K)^1 * (((2:K)*2) * (((2*x)) * (((x + 3) - (2*x)) * (((2*x) - 2*2) * (((2*x) + 2*2) * (((x + 3) + 2*2) * (((2*x) + (x + 3) - 2) * ((2*(2*x) + (x + 3) - 2) * ((4*(2*x) + 9*2 - (x + 3)) * (1)))))))))) = w^2
    have nc : (5329 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5329 2 (by decide +kernel)
    refine divideSquare 5329 _ (-620160*x^2 - 1818240*x - 472320) nc ?_
    linear_combination (2614194240*x^5 + 17560291328*x^4 - 22278137664*x^3 - 127719268352*x^2 - 54576178944*x - 4957470720) * q

-- Cubic intersection on form 41.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row41 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 73*x^3 + 3*x^2 - 313*x + 45 = 0) : regular x 2 (x - 3) 41 := by
  have curve : (x - 3)*((x - 3)^2-2^2)*((x - 3)^2-4*2^2)*((x - 3)^2-9*2^2) =
      (2:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-7*x^4 + 70*x^2 - 63) * q
  have u0 : ((2:K)*2)*((3:K)*2)*((5:K)*2)*((7:K)*2)*((2*x))*((x - 3))*((2*x) - 2)*((2*x) + 2) ≠ 0 := by
    have nc : (10683187200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 10683187200 15 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-241192*x^2 - 63567*x + 996907) * hz + (88811520*x^3 - 246677760*x^2 - 135179520*x + 237404160) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((x - 3) - 2)*((x - 3) + 2)*((x - 3) - (2*x))*((2*x) + (x - 3))*((2*x) - 2*2)*((2*x) + 2*2)*((x - 3) - 2*2)*((x - 3) + 2*2) ≠ 0 := by
    have nc : (630639820800 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 630639820800 20 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (285661337*x^2 + 586828616*x + 59799375) * hz + (46958028*x^7 - 375045084*x^6 - 597192264*x^5 + 5904072360*x^4 + 5884939692*x^3 - 13393145916*x^2 - 8071857456*x + 7316688240) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((x - 3) - (2*x) - 2)*((x - 3) + 2 - (2*x))*((2*x) + (x - 3) - 2)*((2*x) + (x - 3) + 2)*((2*x) - 3*2)*((2*x) + 3*2)*((x - 3) - 3*2)*((x - 3) - (2*x) - 2*2) ≠ 0 := by
    have nc : (821420325391564800 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 821420325391564800 22 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (5064522033023*x^2 - 1453911841932*x - 23648754949163) * hz + (2497572509436*x^7 + 4175507432052*x^6 - 218460489375332*x^5 - 594807032854796*x^4 + 3077522274093908*x^3 + 6291474217697852*x^2 - 11556516799806444*x - 11543646227243940) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((x - 3) + 2*2 - (2*x))*((2*x) + (x - 3) - 2*2)*((2*x) + (x - 3) + 2*2)*(2*(2*x) + (x - 3))*(4*(2*x) - (x - 3))*(2*(2*x) + (x - 3) - 2)*(2*(2*x) + (x - 3) + 2)*(2*(x - 3) - (2*x) - 2) ≠ 0 := by
    have nc : (357526535625768960 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 357526535625768960 22 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (121716411771945*x^2 + 22314683884768*x - 519255807492473) * hz + (-105042930707295000*x^6 + 444246623416098000*x^5 - 512505761913069000*x^4 + 38400231555996640*x^3 + 190527279240434520*x^2 - 36354267870654640*x - 21133291094561400) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(x - 3) + 2 - (2*x))*(2*(2*x) + 2 - (x - 3))*(2*(2*x) - (x - 3) - 2)*((2*x) + (x - 3) - 3*2)*((2*x) + (x - 3) + 3*2)*((x - 3) - (2*x) - 3*2)*(2*(2*x) + (x - 3) - 3*2)*(2*(2*x) + (x - 3) + 3*2) ≠ 0 := by
    have nc : (13634825871635251200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 13634825871635251200 21 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-13521512774689*x^2 - 7551965636364*x + 54143469803749) * hz + (1500332239383300*x^6 + 12478891808784240*x^5 - 21044283549668604*x^4 - 109438774830002016*x^3 - 10416840621718932*x^2 + 164769718234642416*x + 145113772533051276) * q
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n33⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(x - 3) - (2*x) - 3*2)*(2*(2*x) + 3*2 - (x - 3))*(4*(2*x) + 9*2 - (x - 3))*(4*(2*x) - (x - 3) - 9*2)*(2*(x - 3) - (2*x))*(2*(2*x) + 2*2 - (x - 3))*(2*(2*x) - (x - 3) - 2*2)*(7*(x - 3)^6-70*2^2*(x - 3)^4+147*2^4*(x - 3)^2-36*2^6) ≠ 0 := by
    have nc : (3535063357691926550465740800 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 3535063357691926550465740800 25 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (346033558290292657*x^2 + 3555453988366054374*x + 1434669829293517205) * hz + (-3160717923280833169128*x^10 + 6034034950435264997952*x^9 + 390675678574897653783048*x^8 - 889491316080794120644608*x^7 - 11026754442592527521755152*x^6 + 12442247412538742839716480*x^5 + 116072579268289152863181072*x^4 - 4352967919076533606467072*x^3 - 344046365964574502068070280*x^2 - 137410355039279653382530752*x + 19929433432075409531497320) * q
  obtain ⟨u40,n48⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n47⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n46⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n45⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n44⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n43⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n42⟩ := mul_ne_zero_iff.mp u40
  have n40 := u40
  refine ⟨curve, n48, ?_, ?_, ?_⟩
  · apply runRange
    rw [indices]
    simp only [List.forall_mem_cons]
    exact ⟨fun _ => n0, fun _ => n1, fun _ => n2, fun _ => n3, fun _ => n4,
    fun _ => n5, fun _ => n6, fun _ => n7, fun _ => n8, fun _ => n9,
    fun _ => n10, fun _ => n11, fun _ => n12, fun _ => n13, fun _ => n14,
    fun _ => n15, fun _ => n16, fun _ => n17, fun _ => n18, fun _ => n19,
    fun _ => n20, fun _ => n21, fun _ => n22, fun _ => n23, fun _ => n24,
    fun _ => n25, fun _ => n26, fun _ => n27, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun ne => (ne rfl).elim, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 41 maskA = [2,7,12,14,18,30,33] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (2 : K)^1 * (((5:K)*2) * (((2*x) + 2) * (((2*x) - 2*2) * (((x - 3) - 2*2) * (((2*x) + (x - 3) - 2) * ((2*(2*x) + (x - 3) + 2) * ((2*(2*x) + 2 - (x - 3)) * (1)))))))) = w^2
    have nc : (73 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 73 1 (by decide +kernel)
    refine divideSquare 73 _ (7480*x^2 - 14400*x - 4600) nc ?_
    linear_combination (-262800*x^3 + 2165760*x^2 - 1453840*x - 2845600) * q
  · unfold sqTest
    rw [show adj 41 maskB = [0,4,10,12,13,14,19,30,44] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (2 : K)^1 * (((2:K)*2) * (((2*x)) * (((x - 3) - (2*x)) * (((2*x) - 2*2) * (((2*x) + 2*2) * (((x - 3) - 2*2) * (((2*x) + (x - 3) + 2) * ((2*(2*x) + (x - 3) + 2) * ((4*(2*x) - (x - 3) - 9*2) * (1)))))))))) = w^2
    have nc : (5329 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5329 2 (by decide +kernel)
    refine divideSquare 5329 _ (-620160*x^2 + 1818240*x - 472320) nc ?_
    linear_combination (2614194240*x^5 - 17560291328*x^4 - 22278137664*x^3 + 127719268352*x^2 - 54576178944*x + 4957470720) * q

-- Cubic intersection on form 42.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row42 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 31*x^3 + 150*x^2 + 173*x + 66 = 0) : regular x 1 (2*x + 3) 42 := by
  have curve : (2*x + 3)*((2*x + 3)^2-1^2)*((2*x + 3)^2-4*1^2)*((2*x + 3)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (4*x^4 + 24*x^3 + 44*x^2 + 24*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((2*x + 3))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (43659000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 43659000 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-193874*x^2 - 736569*x - 278656) * hz + (2626680*x^3 + 1209600*x^2 - 4393830*x + 661500) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((2*x + 3) - 1)*((2*x + 3) + 1)*((2*x + 3) - (1*x))*((1*x) + (2*x + 3))*((1*x) - 2*1)*((1*x) + 2*1)*((2*x + 3) - 2*1)*((2*x + 3) + 2*1) ≠ 0 := by
    have nc : (4311014400 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 4311014400 10 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-92562869*x^2 - 380580688*x - 229538463) * hz + (143323152*x^7 + 1329018624*x^6 + 4069846836*x^5 + 2178881028*x^4 - 13186939284*x^3 - 28736211636*x^2 - 21556587408*x - 4942793520) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((2*x + 3) - (1*x) - 1)*((2*x + 3) + 1 - (1*x))*((1*x) + (2*x + 3) - 1)*((1*x) + (2*x + 3) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((2*x + 3) - 3*1)*((2*x + 3) - (1*x) - 2*1) ≠ 0 := by
    have nc : (6147187200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 6147187200 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (12095177*x^2 - 1068048*x - 144802757) * hz + (-7023006*x^7 - 28604610*x^6 + 127582954*x^5 + 598629490*x^4 - 273283324*x^3 - 3075225760*x^2 - 2771603904*x + 93139200) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((2*x + 3) + 2*1 - (1*x))*((1*x) + (2*x + 3) - 2*1)*((1*x) + (2*x + 3) + 2*1)*(2*(1*x) + (2*x + 3))*(4*(1*x) - (2*x + 3))*(2*(1*x) + (2*x + 3) - 1)*(2*(1*x) + (2*x + 3) + 1)*(2*(2*x + 3) - (1*x) - 1) ≠ 0 := by
    have nc : (427247256522240 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 427247256522240 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (690411759573*x^2 + 2816673055051*x + 1650565474426) * hz + (-76969775518848*x^7 - 666377937224928*x^6 - 1563068484356544*x^5 - 281102088227256*x^4 + 3198834571352608*x^3 + 3903100406322960*x^2 + 1592770684779680*x + 231550553429640) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(2*x + 3) + 1 - (1*x))*(2*(1*x) + 1 - (2*x + 3))*(2*(1*x) - (2*x + 3) - 1)*((1*x) + (2*x + 3) - 3*1)*((1*x) + (2*x + 3) + 3*1)*((2*x + 3) - (1*x) - 3*1)*(2*(1*x) + (2*x + 3) - 3*1)*(2*(1*x) + (2*x + 3) + 3*1) ≠ 0 := by
    have nc : (239951061504000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 239951061504000 12 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-25263495911*x^2 - 132772606416*x - 159834335509) * hz + (2816472318336*x^5 + 17603334115776*x^4 + 34719426278208*x^3 + 16716684096000*x^2 - 9529736832000*x + 3635622144000) * q
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n33⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(2*x + 3) - (1*x) - 3*1)*(2*(2*x + 3) + 3*1 - (1*x))*(4*(1*x) + 9*1 - (2*x + 3))*(4*(1*x) - (2*x + 3) - 9*1)*(2*(2*x + 3) - (1*x))*(2*(1*x) + 2*1 - (2*x + 3))*(2*(1*x) - (2*x + 3) - 2*1)*(7*(2*x + 3)^6-70*1^2*(2*x + 3)^4+147*1^4*(2*x + 3)^2-36*1^6) ≠ 0 := by
    have nc : (10682220321477061632000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 10682220321477061632000 13 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (4072323806354915*x^2 + 15254637456317256*x + 4522692262881793) * hz + (-31779889523657452800*x^10 - 346630237667233067520*x^9 - 665923129750188072000*x^8 + 7635453120651508488000*x^7 + 55698203476210322865600*x^6 + 172620523852454343254400*x^5 + 297628989799516627299840*x^4 + 293702084260729528631040*x^3 + 154525103725140086365440*x^2 + 35692248830101784055360*x + 3039270871466495491200) * q
  obtain ⟨u40,n48⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n47⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n46⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n45⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n44⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n43⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n41⟩ := mul_ne_zero_iff.mp u40
  have n40 := u40
  refine ⟨curve, n48, ?_, ?_, ?_⟩
  · apply runRange
    rw [indices]
    simp only [List.forall_mem_cons]
    exact ⟨fun _ => n0, fun _ => n1, fun _ => n2, fun _ => n3, fun _ => n4,
    fun _ => n5, fun _ => n6, fun _ => n7, fun _ => n8, fun _ => n9,
    fun _ => n10, fun _ => n11, fun _ => n12, fun _ => n13, fun _ => n14,
    fun _ => n15, fun _ => n16, fun _ => n17, fun _ => n18, fun _ => n19,
    fun _ => n20, fun _ => n21, fun _ => n22, fun _ => n23, fun _ => n24,
    fun _ => n25, fun _ => n26, fun _ => n27, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun ne => (ne rfl).elim, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 42 maskA = [] by decide +kernel]
    exact ⟨1, by simp⟩
  · unfold sqTest
    rw [show adj 42 maskB = [] by decide +kernel]
    exact ⟨1, by simp⟩

-- Cubic intersection on form 43.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row43 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 39*x^3 + 240*x^2 + 491*x + 330 = 0) : regular x 1 (4*x + 9) 43 := by
  have curve : (4*x + 9)*((4*x + 9)^2-1^2)*((4*x + 9)^2-4*1^2)*((4*x + 9)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (420*x^4 + 4032*x^3 + 14196*x^2 + 21672*x + 12096) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((4*x + 9))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (141372000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 141372000 5 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-237939*x^2 - 994017*x - 1080850) * hz + (5124840*x^3 + 1403010*x^2 - 6827730*x + 428400) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((4*x + 9) - 1)*((4*x + 9) + 1)*((4*x + 9) - (1*x))*((1*x) + (4*x + 9))*((1*x) - 2*1)*((1*x) + 2*1)*((4*x + 9) - 2*1)*((4*x + 9) + 2*1) ≠ 0 := by
    have nc : (27996503040 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 27996503040 10 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (44595525*x^2 + 32676666*x - 205633459) * hz + (-4390944000*x^7 - 36791228160*x^6 - 70303501008*x^5 + 173652267096*x^4 + 686849387184*x^3 + 204073626312*x^2 - 1339768626528*x - 1243586322144) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((4*x + 9) - (1*x) - 1)*((4*x + 9) + 1 - (1*x))*((1*x) + (4*x + 9) - 1)*((1*x) + (4*x + 9) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((4*x + 9) - 3*1)*((4*x + 9) - (1*x) - 2*1) ≠ 0 := by
    have nc : (607277088000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 607277088000 8 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (33338035887*x^2 + 151422496122*x + 177052445515) * hz + (-2308017869100*x^7 - 27284282373510*x^6 - 106115285921970*x^5 - 44634575001550*x^4 + 815681623845150*x^3 + 2467519647657460*x^2 + 2936751403293120*x + 1297957222627200) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((4*x + 9) + 2*1 - (1*x))*((1*x) + (4*x + 9) - 2*1)*((1*x) + (4*x + 9) + 2*1)*(2*(1*x) + (4*x + 9))*(4*(1*x) - (4*x + 9))*(2*(1*x) + (4*x + 9) - 1)*(2*(1*x) + (4*x + 9) + 1)*(2*(4*x + 9) - (1*x) - 1) ≠ 0 := by
    have nc : (325831406630400 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 325831406630400 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (1667053649859*x^2 + 7661064511821*x + 9045565637890) * hz + (43625511667848600*x^6 + 551294003112745860*x^5 + 2817512343173298528*x^4 + 7475040417490148232*x^3 + 10882000243394939448*x^2 + 8258556669977085012*x + 2557580398087469040) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(4*x + 9) + 1 - (1*x))*(2*(1*x) + 1 - (4*x + 9))*(2*(1*x) - (4*x + 9) - 1)*((1*x) + (4*x + 9) - 3*1)*((1*x) + (4*x + 9) + 3*1)*((4*x + 9) - (1*x) - 3*1)*(2*(1*x) + (4*x + 9) - 3*1)*(2*(1*x) + (4*x + 9) + 3*1) ≠ 0 := by
    have nc : (47316634776576000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 47316634776576000 13 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (393068140959*x^2 + 1967080826670*x + 4092572874071) * hz + (-761947473243600*x^7 - 14602621668640560*x^6 - 118556947491622128*x^5 - 531194221366450128*x^4 - 1412863097781817728*x^3 - 2194096311535461696*x^2 - 1795080959848986624*x - 586186882155703296) * q
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n33⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(4*x + 9) - (1*x) - 3*1)*(2*(4*x + 9) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (4*x + 9))*(4*(1*x) - (4*x + 9) - 9*1)*(2*(4*x + 9) - (1*x))*(2*(1*x) + 2*1 - (4*x + 9))*(2*(1*x) - (4*x + 9) - 2*1)*(7*(4*x + 9)^6-70*1^2*(4*x + 9)^4+147*1^4*(4*x + 9)^2-36*1^6) ≠ 0 := by
    have nc : (1945594733080420670499820800000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 1945594733080420670499820800000 11 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (311005002144539866864389*x^2 + 1192489468857767740091079*x + 1144090446931496719544170) * hz + (-11293209044567884587760121217024*x^11 - 348900860774949741876203258609664*x^10 - 4836329344692193327404847384080384*x^9 - 39746326830163202777555057246576640*x^8 - 215358548777267148776084065812661248*x^7 - 808323117036492034040253382332080640*x^6 - 2145710135643260739976090376437881600*x^5 - 4030090884152654516987355958908544128*x^4 - 5250640282365425117193297048455255232*x^3 - 4520935669162586709555871524537211008*x^2 - 2316066791554078583872986459272428992*x - 534993564931364749914093824718560640) * q
  obtain ⟨u40,n48⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n47⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n46⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n45⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n44⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n42⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n41⟩ := mul_ne_zero_iff.mp u40
  have n40 := u40
  refine ⟨curve, n48, ?_, ?_, ?_⟩
  · apply runRange
    rw [indices]
    simp only [List.forall_mem_cons]
    exact ⟨fun _ => n0, fun _ => n1, fun _ => n2, fun _ => n3, fun _ => n4,
    fun _ => n5, fun _ => n6, fun _ => n7, fun _ => n8, fun _ => n9,
    fun _ => n10, fun _ => n11, fun _ => n12, fun _ => n13, fun _ => n14,
    fun _ => n15, fun _ => n16, fun _ => n17, fun _ => n18, fun _ => n19,
    fun _ => n20, fun _ => n21, fun _ => n22, fun _ => n23, fun _ => n24,
    fun _ => n25, fun _ => n26, fun _ => n27, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun ne => (ne rfl).elim, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 43 maskA = [0,2,4,7,17,20,23,24,25,30] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((2:K)*1) * (((5:K)*1) * (((1*x)) * (((1*x) + 1) * (((4*x + 9) + 1 - (1*x)) * (((1*x) - 3*1) * (((4*x + 9) - (1*x) - 2*1) * (((4*x + 9) + 2*1 - (1*x)) * (((1*x) + (4*x + 9) - 2*1) * ((2*(1*x) + (4*x + 9) + 1) * (1))))))))))) = w^2
    have nc : (169 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 169 2 (by decide +kernel)
    refine divideSquare 169 _ (100520*x^2 + 359760*x + 323400) nc ?_
    linear_combination (-5931900*x^5 - 25187760*x^4 + 41575560*x^3 + 220334160*x^2 + 373522100*x + 316932000) * q
  · unfold sqTest
    rw [show adj 43 maskB = [2,4,10,12,15,16,17,20,25,26,40] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^1 * (((5:K)*1) * (((1*x)) * (((4*x + 9) - (1*x)) * (((1*x) - 2*1) * (((4*x + 9) + 2*1) * (((4*x + 9) - (1*x) - 1) * (((4*x + 9) + 1 - (1*x)) * (((1*x) - 3*1) * (((1*x) + (4*x + 9) - 2*1) * (((1*x) + (4*x + 9) + 2*1) * ((2*(4*x + 9) - (1*x) - 3*1) * (1)))))))))))) = w^2
    have nc : (6591 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 6591 3 (by decide +kernel)
    refine divideSquare 6591 _ (6328080*x^2 + 25550360*x + 29040000) nc ?_
    linear_combination (-105261565500*x^7 - 667254220425*x^6 + 331740419985*x^5 + 8723717486055*x^4 + 9619875745935*x^3 - 24591497572770*x^2 - 35431209919600*x + 2555520000000) * q

-- Cubic intersection on form 44.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row44 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 39*x^3 - 240*x^2 + 491*x - 330 = 0) : regular x 1 (4*x - 9) 44 := by
  have curve : (4*x - 9)*((4*x - 9)^2-1^2)*((4*x - 9)^2-4*1^2)*((4*x - 9)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (420*x^4 - 4032*x^3 + 14196*x^2 - 21672*x + 12096) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((4*x - 9))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (141372000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 141372000 5 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-237939*x^2 + 994017*x - 1080850) * hz + (5124840*x^3 - 1403010*x^2 - 6827730*x - 428400) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((4*x - 9) - 1)*((4*x - 9) + 1)*((4*x - 9) - (1*x))*((1*x) + (4*x - 9))*((1*x) - 2*1)*((1*x) + 2*1)*((4*x - 9) - 2*1)*((4*x - 9) + 2*1) ≠ 0 := by
    have nc : (27996503040 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 27996503040 10 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (44595525*x^2 - 32676666*x - 205633459) * hz + (-4390944000*x^7 + 36791228160*x^6 - 70303501008*x^5 - 173652267096*x^4 + 686849387184*x^3 - 204073626312*x^2 - 1339768626528*x + 1243586322144) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((4*x - 9) - (1*x) - 1)*((4*x - 9) + 1 - (1*x))*((1*x) + (4*x - 9) - 1)*((1*x) + (4*x - 9) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((4*x - 9) - 3*1)*((4*x - 9) - (1*x) - 2*1) ≠ 0 := by
    have nc : (12388452595200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 12388452595200 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-16038885291*x^2 + 64848900576*x - 69169872793) * hz + (1110384366300*x^7 - 15718657067280*x^6 + 77801854224720*x^5 - 100315137351080*x^4 - 461545081501260*x^3 + 1998995736227480*x^2 - 2957456896145280*x + 1593636328385280) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((4*x - 9) + 2*1 - (1*x))*((1*x) + (4*x - 9) - 2*1)*((1*x) + (4*x - 9) + 2*1)*(2*(1*x) + (4*x - 9))*(4*(1*x) - (4*x - 9))*(2*(1*x) + (4*x - 9) - 1)*(2*(1*x) + (4*x - 9) + 1)*(2*(4*x - 9) - (1*x) - 1) ≠ 0 := by
    have nc : (56766012019200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 56766012019200 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (594932179803*x^2 - 2734052958903*x + 3228787487710) * hz + (-15568917505306200*x^6 + 180433536050827620*x^5 - 858788566961069376*x^4 + 2148089477727475944*x^3 - 2977808592476883096*x^2 + 2169548765330942484*x - 649296420646748400) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(4*x - 9) + 1 - (1*x))*(2*(1*x) + 1 - (4*x - 9))*(2*(1*x) - (4*x - 9) - 1)*((1*x) + (4*x - 9) - 3*1)*((1*x) + (4*x - 9) + 3*1)*((4*x - 9) - (1*x) - 3*1)*(2*(1*x) + (4*x - 9) - 3*1)*(2*(1*x) + (4*x - 9) + 3*1) ≠ 0 := by
    have nc : (21059342295552000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 21059342295552000 12 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-470121126891*x^2 + 1440621532686*x - 892671702043) * hz + (911311722896400*x^7 - 17259412673208240*x^6 + 132454022460729552*x^5 - 529173520109451216*x^4 + 1177395231036418848*x^3 - 1448453418779143296*x^2 + 912519473177203200*x - 228920170392834048) * q
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n33⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(4*x - 9) - (1*x) - 3*1)*(2*(4*x - 9) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (4*x - 9))*(4*(1*x) + 9*1 - (4*x - 9))*(2*(4*x - 9) - (1*x))*(2*(1*x) + 2*1 - (4*x - 9))*(2*(1*x) - (4*x - 9) - 2*1)*(7*(4*x - 9)^6-70*1^2*(4*x - 9)^4+147*1^4*(4*x - 9)^2-36*1^6) ≠ 0 := by
    have nc : (5188252621547788454666188800000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5188252621547788454666188800000 14 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-155253289956957331776663*x^2 + 588225225577961862272118*x - 574809415560802620271015) * hz + (-5637555171945367574873594462208*x^11 + 190827012218460026134978717581312*x^10 - 2878486812013835898223554735083520*x^9 + 25572070593105065965905505180581888*x^8 - 148847509479144014395034415755922432*x^7 + 596756263565228435336598841803271680*x^6 - 1683408164375057244415362089179741440*x^5 + 3344799422558048157756597884931190656*x^4 - 4591865100700545038649623799296039232*x^3 + 4152025697669530305191986902752795904*x^2 - 2227467272088314317533911564131839168*x + 537578709108208490919405502131269760) * q
  obtain ⟨u40,n48⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n47⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n46⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n45⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n43⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n42⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n41⟩ := mul_ne_zero_iff.mp u40
  have n40 := u40
  refine ⟨curve, n48, ?_, ?_, ?_⟩
  · apply runRange
    rw [indices]
    simp only [List.forall_mem_cons]
    exact ⟨fun _ => n0, fun _ => n1, fun _ => n2, fun _ => n3, fun _ => n4,
    fun _ => n5, fun _ => n6, fun _ => n7, fun _ => n8, fun _ => n9,
    fun _ => n10, fun _ => n11, fun _ => n12, fun _ => n13, fun _ => n14,
    fun _ => n15, fun _ => n16, fun _ => n17, fun _ => n18, fun _ => n19,
    fun _ => n20, fun _ => n21, fun _ => n22, fun _ => n23, fun _ => n24,
    fun _ => n25, fun _ => n26, fun _ => n27, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun ne => (ne rfl).elim,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 44 maskA = [0,2,4,6,16,21,23,24,26,29] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((2:K)*1) * (((5:K)*1) * (((1*x)) * (((1*x) - 1) * (((4*x - 9) - (1*x) - 1) * (((1*x) + 3*1) * (((4*x - 9) - (1*x) - 2*1) * (((4*x - 9) + 2*1 - (1*x)) * (((1*x) + (4*x - 9) + 2*1) * ((2*(1*x) + (4*x - 9) - 1) * (1))))))))))) = w^2
    have nc : (169 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 169 2 (by decide +kernel)
    refine divideSquare 169 _ (100520*x^2 - 359760*x + 323400) nc ?_
    linear_combination (-5931900*x^5 + 25187760*x^4 + 41575560*x^3 - 220334160*x^2 + 373522100*x - 316932000) * q
  · unfold sqTest
    rw [show adj 44 maskB = [2,4,10,13,14,16,17,21,25,26,41] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^1 * (((5:K)*1) * (((1*x)) * (((4*x - 9) - (1*x)) * (((1*x) + 2*1) * (((4*x - 9) - 2*1) * (((4*x - 9) - (1*x) - 1) * (((4*x - 9) + 1 - (1*x)) * (((1*x) + 3*1) * (((1*x) + (4*x - 9) - 2*1) * (((1*x) + (4*x - 9) + 2*1) * ((2*(4*x - 9) + 3*1 - (1*x)) * (1)))))))))))) = w^2
    have nc : (6591 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 6591 3 (by decide +kernel)
    refine divideSquare 6591 _ (6328080*x^2 - 25550360*x + 29040000) nc ?_
    linear_combination (-105261565500*x^7 + 667254220425*x^6 + 331740419985*x^5 - 8723717486055*x^4 + 9619875745935*x^3 + 24591497572770*x^2 - 35431209919600*x - 2555520000000) * q

-- Quartic intersection on form 45.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row45 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 73*x^4 - 724*x^2 + 576 = 0) : regular x 2 (x) 45 := by
  have curve : (x)*((x)^2-2^2)*((x)^2-4*2^2)*((x)^2-9*2^2) =
      (2:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-7*x^3 + 28*x) * q
  have u0 : ((2:K)*2)*((3:K)*2)*((5:K)*2)*((7:K)*2)*((2*x))*((x))*((2*x) - 2)*((2*x) + 2) ≠ 0 := by
    have nc : (387072000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 387072000 14 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (15841*x^2 - 143092) * hz + (-5832960*x^2 + 672000) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((x) - 2)*((x) + 2)*((x) - (2*x))*((2*x) + (x))*((2*x) - 2*2)*((2*x) + 2*2)*((x) - 2*2)*((x) + 2*2) ≠ 0 := by
    have nc : (1911029760 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 1911029760 19 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-138773*x^2 + 1354716) * hz + (-22812*x^6 + 543936*x^4 - 3054912*x^2 + 3317760) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((x) - (2*x) - 2)*((x) + 2 - (2*x))*((2*x) + (x) - 2)*((2*x) + (x) + 2)*((2*x) - 3*2)*((2*x) + 3*2)*((x) - 3*2)*((x) - (2*x) - 2*2) ≠ 0 := by
    have nc : (12995002368000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 12995002368000 23 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-223325177*x^3 + 1607403498*x^2 + 69899024*x + 42275424) * hz + (-110132964*x^7 + 1012958064*x^6 + 1480676516*x^5 - 22645039216*x^4 - 4601110496*x^3 + 65658887296*x^2 + 1762127424*x + 23575378176) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((x) + 2*2 - (2*x))*((2*x) + (x) - 2*2)*((2*x) + (x) + 2*2)*(2*(2*x) + (x))*(4*(2*x) - (x))*(2*(2*x) + (x) - 2)*(2*(2*x) + (x) + 2)*(2*(x) - (2*x) - 2) ≠ 0 := by
    have nc : (47193469747200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 47193469747200 25 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-43165557*x^3 - 172662228*x^2 + 389716724*x + 1558866896) * hz + (9313116750*x^6 - 158773630680*x^4 + 151483445120*x^2 + 81933107200) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(x) + 2 - (2*x))*(2*(2*x) + 2 - (x))*(2*(2*x) - (x) - 2)*((2*x) + (x) - 3*2)*((2*x) + (x) + 3*2)*((x) - (2*x) - 3*2)*(2*(2*x) + (x) - 3*2)*(2*(2*x) + (x) + 3*2) ≠ 0 := by
    have nc : (10666297943654400 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 10666297943654400 26 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-12038449637*x^3 + 72230697822*x^2 + 109189908944*x - 655139453664) * hz + (-667886589450*x^6 + 27407883962808*x^4 - 123578320059360*x^2 + 89272939370112) * q
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n33⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(x) - (2*x) - 3*2)*(2*(x) + 3*2 - (2*x))*(2*(2*x) + 3*2 - (x))*(4*(2*x) + 9*2 - (x))*(4*(2*x) - (x) - 9*2)*(2*(2*x) + 2*2 - (x))*(2*(2*x) - (x) - 2*2)*(7*(x)^6-70*2^2*(x)^4+147*2^4*(x)^2-36*2^6) ≠ 0 := by
    have nc : (23295490994995200000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 23295490994995200000 24 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (7449775852*x^3 - 14899551704*x^2 - 71800987999*x + 143601975998) * hz + (34023636574704*x^10 - 1772979219260172*x^8 + 29163084148145808*x^6 - 200446910915791680*x^4 + 585570032091065088*x^2 - 602746243292418048) * q
  obtain ⟨u40,n48⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n47⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n46⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n44⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n43⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n42⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n41⟩ := mul_ne_zero_iff.mp u40
  have n40 := u40
  refine ⟨curve, n48, ?_, ?_, ?_⟩
  · apply runRange
    rw [indices]
    simp only [List.forall_mem_cons]
    exact ⟨fun _ => n0, fun _ => n1, fun _ => n2, fun _ => n3, fun _ => n4,
    fun _ => n5, fun _ => n6, fun _ => n7, fun _ => n8, fun _ => n9,
    fun _ => n10, fun _ => n11, fun _ => n12, fun _ => n13, fun _ => n14,
    fun _ => n15, fun _ => n16, fun _ => n17, fun _ => n18, fun _ => n19,
    fun _ => n20, fun _ => n21, fun _ => n22, fun _ => n23, fun _ => n24,
    fun _ => n25, fun _ => n26, fun _ => n27, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun ne => (ne rfl).elim, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 45 maskA = [] by decide +kernel]
    exact ⟨1, by simp⟩
  · unfold sqTest
    rw [show adj 45 maskB = [] by decide +kernel]
    exact ⟨1, by simp⟩

-- Quartic intersection on form 46.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row46 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 31*x^4 + 131*x^3 + 119*x^2 - 59*x - 12 = 0) : regular x 1 (2*x + 2) 46 := by
  have curve : (2*x + 2)*((2*x + 2)^2-1^2)*((2*x + 2)^2-4*1^2)*((2*x + 2)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (4*x^3 + 12*x^2 + 8*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((2*x + 2))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (64033200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 64033200 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-468379*x^3 - 1951813*x^2 - 1684819*x + 940407) * hz + (6345780*x^3 + 5973660*x^2 - 6678420*x - 5336100) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((2*x + 2) - 1)*((2*x + 2) + 1)*((2*x + 2) - (1*x))*((1*x) + (2*x + 2))*((1*x) - 2*1)*((1*x) + 2*1)*((2*x + 2) - 2*1)*((2*x + 2) + 2*1) ≠ 0 := by
    have nc : (2794176000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 2794176000 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-52122563*x^3 - 192328987*x^2 - 127596127*x + 101427355) * hz + (80705904*x^7 + 494791552*x^6 + 811200084*x^5 - 795107464*x^4 - 4016613760*x^3 - 4666195776*x^2 - 2100839360*x - 232848000) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((2*x + 2) - (1*x) - 1)*((2*x + 2) + 1 - (1*x))*((1*x) + (2*x + 2) - 1)*((1*x) + (2*x + 2) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((2*x + 2) - 3*1)*((2*x + 2) - (1*x) - 2*1) ≠ 0 := by
    have nc : (57485805300 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 57485805300 6 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (4149437234*x^3 + 17292931003*x^2 + 15161194621*x - 7701089293) * hz + (-2409350652*x^7 - 11504802000*x^6 + 7758867735*x^5 + 101233597086*x^4 + 128481470943*x^3 + 21334532931*x^2 - 28429140834*x - 4790483775) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((2*x + 2) + 2*1 - (1*x))*((1*x) + (2*x + 2) - 2*1)*((1*x) + (2*x + 2) + 2*1)*(2*(1*x) + (2*x + 2))*(4*(1*x) - (2*x + 2))*(2*(1*x) + (2*x + 2) - 1)*(2*(1*x) + (2*x + 2) + 1)*(2*(2*x + 2) - (1*x) - 1) ≠ 0 := by
    have nc : (82371514934016000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 82371514934016000 11 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-670066356842255*x^3 - 2725237035353927*x^2 - 2141004409546523*x + 1610458087722567) * hz + (74701591266026880*x^7 + 498606381339365952*x^6 + 893695800261240648*x^5 + 227124457129246500*x^4 - 770668771015477080*x^3 - 718046396274551652*x^2 - 198156524485473648*x - 6864292911168000) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(2*x + 2) + 1 - (1*x))*(2*(1*x) + 1 - (2*x + 2))*(2*(1*x) - (2*x + 2) - 1)*((1*x) + (2*x + 2) - 3*1)*((1*x) + (2*x + 2) + 3*1)*((2*x + 2) - (1*x) - 3*1)*(2*(1*x) + (2*x + 2) - 3*1)*(2*(1*x) + (2*x + 2) + 3*1) ≠ 0 := by
    have nc : (40112851184281260 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 40112851184281260 3 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-40760149382725*x^3 - 205404558414258*x^2 - 303019306060247*x - 96730943475072) * hz + (1704037212903600*x^5 + 6498415923049728*x^4 + 5031030260656233*x^3 - 5627695724800185*x^2 - 7094878479647265*x - 319895615094105) * q
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n33⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(2*x + 2) - (1*x) - 3*1)*(2*(2*x + 2) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (2*x + 2))*(4*(1*x) + 9*1 - (2*x + 2))*(4*(1*x) - (2*x + 2) - 9*1)*(2*(2*x + 2) - (1*x))*(2*(1*x) - (2*x + 2) - 2*1)*(7*(2*x + 2)^6-70*1^2*(2*x + 2)^4+147*1^4*(2*x + 2)^2-36*1^6) ≠ 0 := by
    have nc : (126766758106421501630610182400 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 126766758106421501630610182400 8 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (598903718255887242412173*x^3 + 2412896763766472816477077*x^2 + 1883311598298295834530713*x - 1421600545521425002283373) * hz + (3739013871495851398305881088*x^10 + 29175710033462022471338569728*x^9 + 545493457025175033306167040*x^8 - 697828689746340402456725890560*x^7 - 3077149032144185246581630162880*x^6 - 6250968706122452724990227815424*x^5 - 6660680817643014289214253846320*x^4 - 3327632886790534914360201908960*x^3 - 181020981631933301871602040368*x^2 + 441110959129913903189684995936*x + 112034934536899233727700572320) * q
  obtain ⟨u40,n48⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n47⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n45⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n44⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n43⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n42⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n41⟩ := mul_ne_zero_iff.mp u40
  have n40 := u40
  refine ⟨curve, n48, ?_, ?_, ?_⟩
  · apply runRange
    rw [indices]
    simp only [List.forall_mem_cons]
    exact ⟨fun _ => n0, fun _ => n1, fun _ => n2, fun _ => n3, fun _ => n4,
    fun _ => n5, fun _ => n6, fun _ => n7, fun _ => n8, fun _ => n9,
    fun _ => n10, fun _ => n11, fun _ => n12, fun _ => n13, fun _ => n14,
    fun _ => n15, fun _ => n16, fun _ => n17, fun _ => n18, fun _ => n19,
    fun _ => n20, fun _ => n21, fun _ => n22, fun _ => n23, fun _ => n24,
    fun _ => n25, fun _ => n26, fun _ => n27, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun ne => (ne rfl).elim, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 46 maskA = [] by decide +kernel]
    exact ⟨1, by simp⟩
  · unfold sqTest
    rw [show adj 46 maskB = [] by decide +kernel]
    exact ⟨1, by simp⟩

-- Quartic intersection on form 47.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row47 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 31*x^4 - 131*x^3 + 119*x^2 + 59*x - 12 = 0) : regular x 1 (2*x - 2) 47 := by
  have curve : (2*x - 2)*((2*x - 2)^2-1^2)*((2*x - 2)^2-4*1^2)*((2*x - 2)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (4*x^3 - 12*x^2 + 8*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((2*x - 2))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (64033200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 64033200 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (468379*x^3 - 1951813*x^2 + 1684819*x + 940407) * hz + (-6345780*x^3 + 5973660*x^2 + 6678420*x - 5336100) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((2*x - 2) - 1)*((2*x - 2) + 1)*((2*x - 2) - (1*x))*((1*x) + (2*x - 2))*((1*x) - 2*1)*((1*x) + 2*1)*((2*x - 2) - 2*1)*((2*x - 2) + 2*1) ≠ 0 := by
    have nc : (2794176000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 2794176000 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (52122563*x^3 - 192328987*x^2 + 127596127*x + 101427355) * hz + (-80705904*x^7 + 494791552*x^6 - 811200084*x^5 - 795107464*x^4 + 4016613760*x^3 - 4666195776*x^2 + 2100839360*x - 232848000) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((2*x - 2) - (1*x) - 1)*((2*x - 2) + 1 - (1*x))*((1*x) + (2*x - 2) - 1)*((1*x) + (2*x - 2) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((2*x - 2) - 3*1)*((2*x - 2) - (1*x) - 2*1) ≠ 0 := by
    have nc : (32849031600 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 32849031600 6 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (46944571*x^3 - 28479823*x^2 - 117342725*x - 46005561) * hz + (-27258138*x^7 + 223903689*x^6 - 285183846*x^5 - 1827479835*x^4 + 5248762878*x^3 - 2065852449*x^2 - 4242511134*x + 3473331435) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((2*x - 2) + 2*1 - (1*x))*((1*x) + (2*x - 2) - 2*1)*((1*x) + (2*x - 2) + 2*1)*(2*(1*x) + (2*x - 2))*(4*(1*x) - (2*x - 2))*(2*(1*x) + (2*x - 2) - 1)*(2*(1*x) + (2*x - 2) + 1)*(2*(2*x - 2) - (1*x) - 1) ≠ 0 := by
    have nc : (8528363919936000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 8528363919936000 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-921480143440981*x^3 + 3745301264586173*x^2 - 2932426321821785*x - 2229447641247869) * hz + (102730173410710656*x^7 - 342978460279639488*x^6 + 243514995309212952*x^5 + 236785674262715652*x^4 - 340156002213251904*x^3 + 109539000556489140*x^2 - 3494260217196000*x - 710696993328000) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(2*x - 2) + 1 - (1*x))*(2*(1*x) + 1 - (2*x - 2))*(2*(1*x) - (2*x - 2) - 1)*((1*x) + (2*x - 2) - 3*1)*((1*x) + (2*x - 2) + 3*1)*((2*x - 2) - (1*x) - 3*1)*(2*(1*x) + (2*x - 2) - 3*1)*(2*(1*x) + (2*x - 2) + 3*1) ≠ 0 := by
    have nc : (8925059472062580 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 8925059472062580 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (22857054943*x^3 + 1465431106926*x^2 - 6022097508475*x + 6024571167552) * hz + (-955572361488*x^5 - 57339435501504*x^4 + 505062143905077*x^3 - 1173307090555935*x^2 + 1040719537380195*x - 178951409047215) * q
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n33⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(2*x - 2) - (1*x) - 3*1)*(2*(2*x - 2) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (2*x - 2))*(4*(1*x) + 9*1 - (2*x - 2))*(4*(1*x) - (2*x - 2) - 9*1)*(2*(2*x - 2) - (1*x))*(2*(1*x) + 2*1 - (2*x - 2))*(7*(2*x - 2)^6-70*1^2*(2*x - 2)^4+147*1^4*(2*x - 2)^2-36*1^6) ≠ 0 := by
    have nc : (633833790532107508153050912000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 633833790532107508153050912000 8 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-598903718255887242412173*x^3 + 2412896763766472816477077*x^2 - 1883311598298295834530713*x - 1421600545521425002283373) * hz + (18695069357479256991529405440*x^10 - 145878550167310112356692848640*x^9 + 2727467285125875166530835200*x^8 + 3489143448731702012283629452800*x^7 - 15385745160720926232908150814400*x^6 + 31254843530612263624951139077120*x^5 - 33303404088215071446071269231600*x^4 + 16638164433952674571801009544800*x^3 - 905104908159666509358010201840*x^2 - 2205554795649569515948424979680*x + 560174672684496168638502861600) * q
  obtain ⟨u40,n48⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n46⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n45⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n44⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n43⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n42⟩ := mul_ne_zero_iff.mp u40
  obtain ⟨u40,n41⟩ := mul_ne_zero_iff.mp u40
  have n40 := u40
  refine ⟨curve, n48, ?_, ?_, ?_⟩
  · apply runRange
    rw [indices]
    simp only [List.forall_mem_cons]
    exact ⟨fun _ => n0, fun _ => n1, fun _ => n2, fun _ => n3, fun _ => n4,
    fun _ => n5, fun _ => n6, fun _ => n7, fun _ => n8, fun _ => n9,
    fun _ => n10, fun _ => n11, fun _ => n12, fun _ => n13, fun _ => n14,
    fun _ => n15, fun _ => n16, fun _ => n17, fun _ => n18, fun _ => n19,
    fun _ => n20, fun _ => n21, fun _ => n22, fun _ => n23, fun _ => n24,
    fun _ => n25, fun _ => n26, fun _ => n27, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun ne => (ne rfl).elim, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 47 maskA = [] by decide +kernel]
    exact ⟨1, by simp⟩
  · unfold sqTest
    rw [show adj 47 maskB = [] by decide +kernel]
    exact ⟨1, by simp⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift39 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 11*(X:ZMod p)^3 + 46*(X:ZMod p)^2 + 65*(X:ZMod p) + 18 = 0) (h : (Y:ZMod p)+2*(X:ZMod p)+3 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 11*(X:ℤ)^3 + 46*(X:ℤ)^2 + 65*(X:ℤ) + 18 ≠ 0 := by
    have no : ∀ x : ZMod 17, 11*x^3 + 46*x^2 + 65*x + 18 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 17)
    have v := congrArg (fun z : ℤ => (z : ZMod 17)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 39 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (-2*(X:ℤ) - 3) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((2*X+Y+3 : ℕ) : ℤ) = _
    simp
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-12) * ((X:ℤ) + 3) * ((X:ℤ) + 2) * ((X:ℤ) + 1) * ((X:ℤ)) * (11*(X:ℤ)^3 + 46*(X:ℤ)^2 + 65*(X:ℤ) + 18) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row39 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift40 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 73*(X:ZMod p)^3 - 3*(X:ZMod p)^2 - 313*(X:ZMod p) - 45 = 0) (h : 2*(Y:ZMod p)-(X:ZMod p)-3 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 73*(X:ℤ)^3 - 3*(X:ℤ)^2 - 313*(X:ℤ) - 45 ≠ 0 := by
    have no : ∀ x : ZMod 13, 73*x^3 - 3*x^2 - 313*x - 45 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 13)
    have v := congrArg (fun z : ℤ => (z : ZMod 13)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 40 (by decide)
    (by decide +kernel) (by decide +kernel) 2 ((X:ℤ) + 3) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Int.cast_ofNat]; exact (by simpa only [Nat.cast_ofNat] using scalar ok 2 1 (by decide +kernel))
  · simp
  · change ((2*Y-X-3 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-7) * ((X:ℤ) + 3) * ((X:ℤ) + 1) * ((X:ℤ) - 1) * ((X:ℤ) - 3) * (73*(X:ℤ)^3 - 3*(X:ℤ)^2 - 313*(X:ℤ) - 45) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row40 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift41 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 73*(X:ZMod p)^3 + 3*(X:ZMod p)^2 - 313*(X:ZMod p) + 45 = 0) (h : 2*(Y:ZMod p)-(X:ZMod p)+3 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 73*(X:ℤ)^3 + 3*(X:ℤ)^2 - 313*(X:ℤ) + 45 ≠ 0 := by
    have no : ∀ x : ZMod 13, 73*x^3 + 3*x^2 - 313*x + 45 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 13)
    have v := congrArg (fun z : ℤ => (z : ZMod 13)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 41 (by decide)
    (by decide +kernel) (by decide +kernel) 2 ((X:ℤ) - 3) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Int.cast_ofNat]; exact (by simpa only [Nat.cast_ofNat] using scalar ok 2 1 (by decide +kernel))
  · simp
  · change ((2*Y-X+3 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-7) * ((X:ℤ) + 3) * ((X:ℤ) + 1) * ((X:ℤ) - 1) * ((X:ℤ) - 3) * (73*(X:ℤ)^3 + 3*(X:ℤ)^2 - 313*(X:ℤ) + 45) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row41 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift42 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 31*(X:ZMod p)^3 + 150*(X:ZMod p)^2 + 173*(X:ZMod p) + 66 = 0) (h : (Y:ZMod p)-2*(X:ZMod p)-3 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 31*(X:ℤ)^3 + 150*(X:ℤ)^2 + 173*(X:ℤ) + 66 ≠ 0 := by
    have no : ∀ x : ZMod 13, 31*x^3 + 150*x^2 + 173*x + 66 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 13)
    have v := congrArg (fun z : ℤ => (z : ZMod 13)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 42 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (2*(X:ℤ) + 3) (-1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((2*X-Y+3 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (4) * ((X:ℤ) + 3) * ((X:ℤ) + 2) * ((X:ℤ) + 1) * ((X:ℤ)) * (31*(X:ℤ)^3 + 150*(X:ℤ)^2 + 173*(X:ℤ) + 66) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row42 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift43 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 39*(X:ZMod p)^3 + 240*(X:ZMod p)^2 + 491*(X:ZMod p) + 330 = 0) (h : (Y:ZMod p)-4*(X:ZMod p)-9 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 39*(X:ℤ)^3 + 240*(X:ℤ)^2 + 491*(X:ℤ) + 330 ≠ 0 := by
    have no : ∀ x : ZMod 13, 39*x^3 + 240*x^2 + 491*x + 330 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 13)
    have v := congrArg (fun z : ℤ => (z : ZMod 13)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 43 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (4*(X:ℤ) + 9) (-1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((4*X-Y+9 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (84) * ((X:ℤ) + 3) * ((X:ℤ) + 3) * ((X:ℤ) + 2) * (5*(X:ℤ) + 8) * (39*(X:ℤ)^3 + 240*(X:ℤ)^2 + 491*(X:ℤ) + 330) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row43 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift44 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 39*(X:ZMod p)^3 - 240*(X:ZMod p)^2 + 491*(X:ZMod p) - 330 = 0) (h : (Y:ZMod p)-4*(X:ZMod p)+9 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 39*(X:ℤ)^3 - 240*(X:ℤ)^2 + 491*(X:ℤ) - 330 ≠ 0 := by
    have no : ∀ x : ZMod 13, 39*x^3 - 240*x^2 + 491*x - 330 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 13)
    have v := congrArg (fun z : ℤ => (z : ZMod 13)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 44 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (4*(X:ℤ) - 9) (-1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((4*X-Y-9 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (84) * ((X:ℤ) - 2) * ((X:ℤ) - 3) * ((X:ℤ) - 3) * (5*(X:ℤ) - 8) * (39*(X:ℤ)^3 - 240*(X:ℤ)^2 + 491*(X:ℤ) - 330) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row44 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift45 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 73*(X:ZMod p)^4 - 724*(X:ZMod p)^2 + 576 = 0) (h : 2*(Y:ZMod p)-(X:ZMod p) = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 73*(X:ℤ)^4 - 724*(X:ℤ)^2 + 576 ≠ 0 := by
    have no : ∀ x : ZMod 11, 73*x^4 - 724*x^2 + 576 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 11)
    have v := congrArg (fun z : ℤ => (z : ZMod 11)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 45 (by decide)
    (by decide +kernel) (by decide +kernel) 2 ((X:ℤ)) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Int.cast_ofNat]; exact (by simpa only [Nat.cast_ofNat] using scalar ok 2 1 (by decide +kernel))
  · simp
  · change ((2*Y-X : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-7) * ((X:ℤ) + 2) * ((X:ℤ)) * ((X:ℤ) - 2) * (73*(X:ℤ)^4 - 724*(X:ℤ)^2 + 576) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row45 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift46 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 31*(X:ZMod p)^4 + 131*(X:ZMod p)^3 + 119*(X:ZMod p)^2 - 59*(X:ZMod p) - 12 = 0) (h : (Y:ZMod p)-2*(X:ZMod p)-2 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 31*(X:ℤ)^4 + 131*(X:ℤ)^3 + 119*(X:ℤ)^2 - 59*(X:ℤ) - 12 ≠ 0 := by
    have no : ∀ x : ZMod 13, 31*x^4 + 131*x^3 + 119*x^2 - 59*x - 12 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 13)
    have v := congrArg (fun z : ℤ => (z : ZMod 13)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 46 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (2*(X:ℤ) + 2) (-1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((2*X-Y+2 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (4) * ((X:ℤ) + 2) * ((X:ℤ) + 1) * ((X:ℤ)) * (31*(X:ℤ)^4 + 131*(X:ℤ)^3 + 119*(X:ℤ)^2 - 59*(X:ℤ) - 12) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row46 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift47 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 31*(X:ZMod p)^4 - 131*(X:ZMod p)^3 + 119*(X:ZMod p)^2 + 59*(X:ZMod p) - 12 = 0) (h : (Y:ZMod p)-2*(X:ZMod p)+2 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 31*(X:ℤ)^4 - 131*(X:ℤ)^3 + 119*(X:ℤ)^2 + 59*(X:ℤ) - 12 ≠ 0 := by
    have no : ∀ x : ZMod 13, 31*x^4 - 131*x^3 + 119*x^2 + 59*x - 12 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 13)
    have v := congrArg (fun z : ℤ => (z : ZMod 13)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 47 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (2*(X:ℤ) - 2) (-1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((2*X-Y-2 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (4) * ((X:ℤ)) * ((X:ℤ) - 1) * ((X:ℤ) - 2) * (31*(X:ℤ)^4 - 131*(X:ℤ)^3 + 119*(X:ℤ)^2 + 59*(X:ℤ) - 12) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row47 _ ok q

end OMA.SevenHigh

open OMA.SevenHigh

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro X Y gap le p hp large L x y hit exclude
  let _ : Fact p.Prime := ⟨hp⟩
  have ok : safe (ZMod p) := smallUnits large exclude
  change Witness X Y p
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hit
  rcases hit with ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ |
    ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩
  · exact lift39 gap le ok q.symm h.symm
  · exact lift40 gap le ok q.symm h.symm
  · exact lift41 gap le ok q.symm h.symm
  · exact lift42 gap le ok q.symm h.symm
  · exact lift43 gap le ok q.symm h.symm
  · exact lift44 gap le ok q.symm h.symm
  · exact lift45 gap le ok q.symm h.symm
  · exact lift46 gap le ok q.symm h.symm
  · exact lift47 gap le ok q.symm h.symm
