import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Fourth-order lifts at the grid and the twelve exceptional pairs

At the 49 grid points and the four other rational pairs (a/d,b/d), put
r = dX-a and s = dh. The product for the three disjoint edges of
weights 1,4,9 and one isolated vertex gives the coefficients of the
septic. Match Taylor coefficients through degree three in r. Clearing
denominators so that s is a square allows both signed products to be
checked on integral leading coefficients. The finite checks below also
certify that the leading terms are units at every allowed prime.

For the eight quadratic cases, take the absolute value of the full
residual on the distinguished line. Two homogeneous Newton steps lift
to its fourth power. Only one index vanishes, so the products reduce
to the neighbors of that index. Polynomial identities over the residue
field certify their square classes.
-/

namespace OMA.SevenLow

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

end OMA.SevenLow

namespace OMA.SevenLow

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

end OMA.SevenLow

open Finset
namespace OMA.SevenLow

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

private lemma extraNZ : (0 : ZMod 18713) ≠ 91 := by decide

private lemma extraPow : (91 : ZMod 18713)^(9356 : ℕ) ≠ 1 := by
  have a : (91 : ZMod 18713)^(36 : ℕ) = 18635 := by decide +kernel
  have b : (91 : ZMod 18713)^(584 : ℕ) = 11144 := by
    rw [show (584 : ℕ) = 36*16 + 8 by decide, pow_add, pow_mul, a]
    decide +kernel
  rw [show (9356 : ℕ) = 584*16 + 12 by decide, pow_add, pow_mul, b]
  decide +kernel

/-- The derivative on the line y = 4x has an extra prime in its resultant.
At that prime the first of the two quadratics has no point. -/
private lemma extraPrime {p : ℕ} [Fact p.Prime] (x : ZMod p)
    (q : 13*x^2 - 7 = 0) : (18713 : ZMod p) ≠ 0 := by
  intro h
  have dv : p ∣ 18713 := (ZMod.natCast_eq_zero_iff 18713 p).mp (by simpa using h)
  have pr : Nat.Prime 18713 := by norm_num
  have hpeq : p = 18713 := ((Nat.dvd_prime pr).mp dv).resolve_left (Fact.out : p.Prime).ne_one
  subst p
  have hsq : (13*x)^2 = 91 := by linear_combination 13 * q
  have nz : 13*x ≠ 0 := by
    intro hz
    rw [hz, sq, zero_mul] at hsq
    exact extraNZ hsq
  have hpow : (13*x)^(2*9356 : ℕ) = 1 := ZMod.pow_card_sub_one_eq_one nz
  rw [pow_mul, hsq] at hpow
  exact extraPow hpow


-- Quadratic 4 intersection on form 23.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma rowQ4 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 3*x^2 - 29*x + 4 = 0) : regular x 1 (x + 2) 23 := by
  have curve : (x + 2)*((x + 2)^2-1^2)*((x + 2)^2-4*1^2)*((x + 2)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-x^5 - 5*x^4 - 5*x^3 + 5*x^2 + 6*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((x + 2))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (6153840 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 6153840 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (10632*x - 101285) * hz + (-744240*x^3 - 1592850*x^2 + 518910*x + 1538460) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((x + 2) - 1)*((x + 2) + 1)*((x + 2) - (1*x))*((1*x) + (x + 2))*((1*x) - 2*1)*((1*x) + 2*1)*((x + 2) - 2*1)*((x + 2) + 2*1) ≠ 0 := by
    have nc : (5703602688 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5703602688 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (16141857*x - 153778687) * hz + (-21522476*x^6 - 196714636*x^5 - 522550884*x^4 + 34453084*x^3 + 2070747440*x^2 + 2956402896*x + 1425900672) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((x + 2) - (1*x) - 1)*((x + 2) + 1 - (1*x))*((1*x) + (x + 2) - 1)*((1*x) + (x + 2) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((x + 2) - 3*1)*((x + 2) + 2*1 - (1*x)) ≠ 0 := by
    have nc : (378559104 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 378559104 7 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-103641*x + 987460) * hz + (1658256*x^4 + 1888704*x^3 - 16750020*x^2 - 18659688*x + 14655516) * q
  obtain ⟨u16,n24⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((1*x) + (x + 2) - 2*1)*((1*x) + (x + 2) + 2*1)*(2*(1*x) + (x + 2))*(4*(1*x) - (x + 2))*(2*(1*x) + (x + 2) - 1)*(2*(1*x) + (x + 2) + 1)*(2*(x + 2) - (1*x) - 1)*(2*(x + 2) + 1 - (1*x)) ≠ 0 := by
    have nc : (5914847232 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5914847232 11 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (1755255*x - 16721804) * hz + (-189567540*x^7 - 2174963508*x^6 - 8687500308*x^5 - 14415399996*x^4 - 7795866264*x^3 + 3303830064*x^2 + 4700811168*x + 1478711808) * q
  obtain ⟨u24,n32⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  have n25 := u24
  have u32 : (2*(1*x) + 1 - (x + 2))*(2*(1*x) - (x + 2) - 1)*((1*x) + (x + 2) - 3*1)*((1*x) + (x + 2) + 3*1)*((x + 2) - (1*x) - 3*1)*(2*(1*x) + (x + 2) - 3*1)*(2*(1*x) + (x + 2) + 3*1)*(2*(x + 2) - (1*x) - 3*1) ≠ 0 := by
    have nc : (147621906432 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 147621906432 11 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (469170561*x - 4469652164) * hz + (5630046732*x^6 + 2664641352*x^5 - 56709556151*x^4 - 39997539644*x^3 + 96675271814*x^2 + 31927550708*x - 46900501467) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  have n33 := u32
  have u40 : (2*(x + 2) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (x + 2))*(4*(1*x) + 9*1 - (x + 2))*(4*(1*x) - (x + 2) - 9*1)*(2*(x + 2) - (1*x))*(2*(1*x) + 2*1 - (x + 2))*(2*(1*x) - (x + 2) - 2*1)*(7*(x + 2)^6-70*1^2*(x + 2)^4+147*1^4*(x + 2)^2-36*1^6) ≠ 0 := by
    have nc : (2565708447841267728384 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 2565708447841267728384 14 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (1206316346765325*x - 11492225133299431) * hz + (-25332643282071825*x^12 - 476421498526080324*x^11 - 2644978847609058380*x^10 + 2410776940795522516*x^9 + 74674640226037718146*x^8 + 226071466797374207100*x^7 - 146098291385465036484*x^6 - 2093376839665136883972*x^5 - 4318722506135836043833*x^4 - 3137298977191307336104*x^3 + 497067116540807840216*x^2 + 1677078075225068969376*x + 641427111960316932096) * q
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
    fun _ => n20, fun _ => n21, fun _ => n22, fun ne => (ne rfl).elim, fun _ => n24,
    fun _ => n25, fun _ => n26, fun _ => n27, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 23 maskA = [0,1,4,12,18,19,20,38,43,44] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((2:K)*1) * (((3:K)*1) * (((1*x)) * (((1*x) - 2*1) * (((1*x) + (x + 2) - 1) * (((1*x) + (x + 2) + 1) * (((1*x) - 3*1) * ((2*(1*x) + (x + 2) - 3*1) * ((4*(1*x) + 9*1 - (x + 2)) * ((4*(1*x) - (x + 2) - 9*1) * (1))))))))))) = w^2
    have nc : (1 : K) ≠ 0 := one_ne_zero
    refine divideSquare 1 _ (15596*x - 2212) nc ?_
    linear_combination (-216*x^6 - 1080*x^5 - 8778*x^4 - 92238*x^3 - 881778*x^2 - 8382794*x + 1223236) * q
  · unfold sqTest
    rw [show adj 23 maskB = [4,7,12,15,20,29] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((1*x)) * (((1*x) + 1) * (((1*x) - 2*1) * (((x + 2) + 2*1) * (((1*x) - 3*1) * ((2*(1*x) + (x + 2) - 1) * (1))))))) = w^2
    have nc : (3 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 3 1 (by decide +kernel)
    refine divideSquare 3 _ (448*x - 56) nc ?_
    linear_combination (-9*x^4 - 90*x^3 - 723*x^2 - 6914*x + 784) * q

-- Quadratic 5 intersection on form 24.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma rowQ5 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 3*x^2 + 29*x + 4 = 0) : regular x 1 (x - 2) 24 := by
  have curve : (x - 2)*((x - 2)^2-1^2)*((x - 2)^2-4*1^2)*((x - 2)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-x^5 + 5*x^4 - 5*x^3 - 5*x^2 + 6*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((x - 2))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (6153840 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 6153840 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-10632*x - 101285) * hz + (744240*x^3 - 1592850*x^2 - 518910*x + 1538460) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((x - 2) - 1)*((x - 2) + 1)*((x - 2) - (1*x))*((1*x) + (x - 2))*((1*x) - 2*1)*((1*x) + 2*1)*((x - 2) - 2*1)*((x - 2) + 2*1) ≠ 0 := by
    have nc : (5703602688 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5703602688 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-16141857*x - 153778687) * hz + (-21522476*x^6 + 196714636*x^5 - 522550884*x^4 - 34453084*x^3 + 2070747440*x^2 - 2956402896*x + 1425900672) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((x - 2) - (1*x) - 1)*((x - 2) + 1 - (1*x))*((1*x) + (x - 2) - 1)*((1*x) + (x - 2) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((x - 2) - 3*1)*((x - 2) - (1*x) - 2*1) ≠ 0 := by
    have nc : (6056945664 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 6056945664 11 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-277599*x - 2643644) * hz + (-4441584*x^4 + 31728096*x^3 - 12467460*x^2 - 258971232*x + 443560596) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((1*x) + (x - 2) - 2*1)*((1*x) + (x - 2) + 2*1)*(2*(1*x) + (x - 2))*(4*(1*x) - (x - 2))*(2*(1*x) + (x - 2) - 1)*(2*(1*x) + (x - 2) + 1)*(2*(x - 2) - (1*x) - 1)*(2*(x - 2) + 1 - (1*x)) ≠ 0 := by
    have nc : (5914847232 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5914847232 11 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-1755255*x - 16721804) * hz + (189567540*x^7 - 2174963508*x^6 + 8687500308*x^5 - 14415399996*x^4 + 7795866264*x^3 + 3303830064*x^2 - 4700811168*x + 1478711808) * q
  obtain ⟨u24,n32⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  have n25 := u24
  have u32 : (2*(1*x) + 1 - (x - 2))*(2*(1*x) - (x - 2) - 1)*((1*x) + (x - 2) - 3*1)*((1*x) + (x - 2) + 3*1)*((x - 2) - (1*x) - 3*1)*(2*(1*x) + (x - 2) - 3*1)*(2*(1*x) + (x - 2) + 3*1)*(2*(x - 2) - (1*x) - 3*1) ≠ 0 := by
    have nc : (7258077066240 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 7258077066240 10 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (736587471*x + 7017258620) * hz + (44195248260*x^6 - 286088454960*x^5 - 584835246565*x^4 + 2845314922810*x^3 + 1406123968240*x^2 - 4154386606810*x - 2790556702815) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  have n33 := u32
  have u40 : (2*(x - 2) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (x - 2))*(4*(1*x) + 9*1 - (x - 2))*(4*(1*x) - (x - 2) - 9*1)*(2*(x - 2) - (1*x))*(2*(1*x) + 2*1 - (x - 2))*(2*(1*x) - (x - 2) - 2*1)*(7*(x - 2)^6-70*1^2*(x - 2)^4+147*1^4*(x - 2)^2-36*1^6) ≠ 0 := by
    have nc : (478352422478880423936 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 478352422478880423936 14 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-330413230210479*x - 3147750787999453) * hz + (6938677834420059*x^12 - 47228971414205784*x^11 - 258601643210772064*x^10 + 2472440097840775216*x^9 + 155090454488728934*x^8 - 39260699946562167696*x^7 + 74799658493177333952*x^6 + 150299762376215607120*x^5 - 631899900737783919737*x^4 + 631938694344592503560*x^3 - 9197271353146543784*x^2 - 285309420120671853984*x + 119588105619720105984) * q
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
    fun _ => n20, fun _ => n21, fun _ => n22, fun _ => n23, fun ne => (ne rfl).elim,
    fun _ => n25, fun _ => n26, fun _ => n27, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 24 maskA = [0,1,4,13,18,19,21,39,43,44] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((2:K)*1) * (((3:K)*1) * (((1*x)) * (((1*x) + 2*1) * (((1*x) + (x - 2) - 1) * (((1*x) + (x - 2) + 1) * (((1*x) + 3*1) * ((2*(1*x) + (x - 2) + 3*1) * ((4*(1*x) + 9*1 - (x - 2)) * ((4*(1*x) - (x - 2) - 9*1) * (1))))))))))) = w^2
    have nc : (1 : K) ≠ 0 := one_ne_zero
    refine divideSquare 1 _ (-15596*x - 2212) nc ?_
    linear_combination (-216*x^6 + 1080*x^5 - 8778*x^4 + 92238*x^3 - 881778*x^2 + 8382794*x + 1223236) * q
  · unfold sqTest
    rw [show adj 24 maskB = [4,6,13,14,21,30] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((1*x)) * (((1*x) - 1) * (((1*x) + 2*1) * (((x - 2) - 2*1) * (((1*x) + 3*1) * ((2*(1*x) + (x - 2) + 1) * (1))))))) = w^2
    have nc : (3 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 3 1 (by decide +kernel)
    refine divideSquare 3 _ (-448*x - 56) nc ?_
    linear_combination (-9*x^4 + 90*x^3 - 723*x^2 + 6914*x + 784) * q

-- Quadratic 6 intersection on form 25.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma rowQ6 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 5*x^2 + 11*x + 44 = 0) : regular x 1 (-x + 2) 25 := by
  have curve : (-x + 2)*((-x + 2)^2-1^2)*((-x + 2)^2-4*1^2)*((-x + 2)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-x^5 + 5*x^4 - 5*x^3 - 5*x^2 + 6*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((-x + 2))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (226472400 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 226472400 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (3140*x + 6523) * hz + (131880*x^3 - 279930*x^2 - 1224510*x + 5147100) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((-x + 2) - 1)*((-x + 2) + 1)*((-x + 2) - (1*x))*((1*x) + (-x + 2))*((1*x) - 2*1)*((1*x) + 2*1)*((-x + 2) - 2*1)*((-x + 2) + 2*1) ≠ 0 := by
    have nc : (23267059200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 23267059200 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (74455*x + 510081) * hz + (59564*x^6 - 259052*x^5 - 2256860*x^4 + 16928060*x^3 - 21059184*x^2 - 134425008*x + 528796800) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((-x + 2) - (1*x) - 1)*((-x + 2) + 1 - (1*x))*((1*x) + (-x + 2) - 1)*((1*x) + (-x + 2) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((-x + 2) - 3*1)*((-x + 2) - (1*x) - 2*1) ≠ 0 := by
    have nc : (142611741888 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 142611741888 6 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (1157965*x + 3030588) * hz + (-5558232*x^5 + 3239520*x^4 + 113304198*x^3 - 182864844*x^2 - 799135914*x + 3241175952) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((-x + 2) + 2*1 - (1*x))*((1*x) + (-x + 2) + 2*1)*(2*(1*x) + (-x + 2))*(4*(1*x) - (-x + 2))*(2*(1*x) + (-x + 2) - 1)*(2*(1*x) + (-x + 2) + 1)*(2*(-x + 2) - (1*x) - 1)*(2*(-x + 2) + 1 - (1*x)) ≠ 0 := by
    have nc : (11118131297280 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 11118131297280 10 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (766715*x - 5371412) * hz + (55203480*x^6 - 456666072*x^5 - 423560808*x^4 + 8876964792*x^3 - 13022566128*x^2 - 62060405856*x + 252333218880) * q
  obtain ⟨u24,n32⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(1*x) + 1 - (-x + 2))*(2*(1*x) - (-x + 2) - 1)*((1*x) + (-x + 2) - 3*1)*((1*x) + (-x + 2) + 3*1)*((-x + 2) - (1*x) - 3*1)*(2*(1*x) + (-x + 2) - 3*1)*(2*(1*x) + (-x + 2) + 3*1)*(2*(-x + 2) - (1*x) - 3*1) ≠ 0 := by
    have nc : (20484845136000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 20484845136000 7 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-17651985*x - 16979252) * hz + (-953207190*x^5 - 1520577495*x^4 + 18402960330*x^3 - 23804654700*x^2 - 116246155620*x + 465535720275) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  have n33 := u32
  have u40 : (2*(-x + 2) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (-x + 2))*(4*(1*x) + 9*1 - (-x + 2))*(4*(1*x) - (-x + 2) - 9*1)*(2*(-x + 2) - (1*x))*(2*(1*x) + 2*1 - (-x + 2))*(2*(1*x) - (-x + 2) - 2*1)*(7*(-x + 2)^6-70*1^2*(-x + 2)^4+147*1^4*(-x + 2)^2-36*1^6) ≠ 0 := by
    have nc : (26947446108862126344634368 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 26947446108862126344634368 18 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (2817168847105*x - 15485158474564) * hz + (-23960021044628025*x^12 + 602915020037184645*x^11 - 6353126204043594213*x^10 + 35103236169187419597*x^9 - 94495004695586549775*x^8 - 9698194651799925537*x^7 + 896163619022141047041*x^6 - 2178312505245982726089*x^5 - 2770975488537388838292*x^4 + 25237982953311286276632*x^3 - 31316232737253681440832*x^2 - 153111581887680410375808*x + 612441957019593780559872) * q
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
    fun ne => (ne rfl).elim, fun _ => n26, fun _ => n27, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 25 maskA = [0,1,15,21,43] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^1 * (((2:K)*1) * (((3:K)*1) * (((-x + 2) + 2*1) * (((1*x) + 3*1) * ((4*(1*x) + 9*1 - (-x + 2)) * (1)))))) = w^2
    have nc : (1 : K) ≠ 0 := one_ne_zero
    refine divideSquare 1 _ (12*x + 36) nc ?_
    linear_combination (6*x + 18) * q
  · unfold sqTest
    rw [show adj 25 maskB = [0,2,4,6,13,43,44] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^1 * (((2:K)*1) * (((5:K)*1) * (((1*x)) * (((1*x) - 1) * (((1*x) + 2*1) * ((4*(1*x) + 9*1 - (-x + 2)) * ((4*(1*x) - (-x + 2) - 9*1) * (1)))))))) = w^2
    have nc : (1 : K) ≠ 0 := one_ne_zero
    refine divideSquare 1 _ (108*x + 132) nc ?_
    linear_combination (-50*x^3 + 100*x^2 + 514*x + 396) * q

-- Quadratic 7 intersection on form 26.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma rowQ7 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 5*x^2 - 11*x + 44 = 0) : regular x 1 (-x - 2) 26 := by
  have curve : (-x - 2)*((-x - 2)^2-1^2)*((-x - 2)^2-4*1^2)*((-x - 2)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-x^5 - 5*x^4 - 5*x^3 + 5*x^2 + 6*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((-x - 2))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (226472400 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 226472400 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-3140*x + 6523) * hz + (-131880*x^3 - 279930*x^2 + 1224510*x + 5147100) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((-x - 2) - 1)*((-x - 2) + 1)*((-x - 2) - (1*x))*((1*x) + (-x - 2))*((1*x) - 2*1)*((1*x) + 2*1)*((-x - 2) - 2*1)*((-x - 2) + 2*1) ≠ 0 := by
    have nc : (23267059200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 23267059200 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-74455*x + 510081) * hz + (59564*x^6 + 259052*x^5 - 2256860*x^4 - 16928060*x^3 - 21059184*x^2 + 134425008*x + 528796800) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((-x - 2) - (1*x) - 1)*((-x - 2) + 1 - (1*x))*((1*x) + (-x - 2) - 1)*((1*x) + (-x - 2) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((-x - 2) - 3*1)*((-x - 2) - (1*x) - 2*1) ≠ 0 := by
    have nc : (469458748416 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 469458748416 10 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (622785*x + 2402188) * hz + (-2989368*x^5 - 45011424*x^4 - 223575762*x^3 - 110714292*x^2 + 3010182234*x + 10757961204) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((-x - 2) + 2*1 - (1*x))*((1*x) + (-x - 2) - 2*1)*(2*(1*x) + (-x - 2))*(4*(1*x) - (-x - 2))*(2*(1*x) + (-x - 2) - 1)*(2*(1*x) + (-x - 2) + 1)*(2*(-x - 2) - (1*x) - 1)*(2*(-x - 2) + 1 - (1*x)) ≠ 0 := by
    have nc : (2844173122560 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 2844173122560 10 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (116155*x - 2453396) * hz + (-8363160*x^6 + 182777496*x^5 - 3422856*x^4 - 2540671224*x^3 - 3503738976*x^2 + 16079781600*x + 64640298240) * q
  obtain ⟨u24,n32⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(1*x) + 1 - (-x - 2))*(2*(1*x) - (-x - 2) - 1)*((1*x) + (-x - 2) - 3*1)*((1*x) + (-x - 2) + 3*1)*((-x - 2) - (1*x) - 3*1)*(2*(1*x) + (-x - 2) - 3*1)*(2*(1*x) + (-x - 2) + 3*1)*(2*(-x - 2) - (1*x) - 3*1) ≠ 0 := by
    have nc : (106390815552000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 106390815552000 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (19412485*x - 118582852) * hz + (1048274190*x^5 - 1826010045*x^4 - 44995127340*x^3 - 49064851830*x^2 + 644923357950*x + 2425047625875) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  have n33 := u32
  have u40 : (2*(-x - 2) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (-x - 2))*(4*(1*x) + 9*1 - (-x - 2))*(4*(1*x) - (-x - 2) - 9*1)*(2*(-x - 2) - (1*x))*(2*(1*x) + 2*1 - (-x - 2))*(2*(1*x) - (-x - 2) - 2*1)*(7*(-x - 2)^6-70*1^2*(-x - 2)^4+147*1^4*(-x - 2)^2-36*1^6) ≠ 0 := by
    have nc : (2040943889078658252767232 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 2040943889078658252767232 15 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (273990645955*x + 1090708338619) * hz + (-2330290443847275*x^12 - 55105519815617670*x^11 - 551524266025264098*x^10 - 2926527175087412022*x^9 - 7663635282067091544*x^8 + 523250195217888894*x^7 + 68828161224914565690*x^6 + 166751962857434421438*x^5 - 208962572695131255405*x^4 - 1911905738525650287072*x^3 - 2372399470513334074152*x^2 + 11596217125337564584032*x + 46385088388151323926528) * q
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
    fun _ => n25, fun ne => (ne rfl).elim, fun _ => n27, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 26 maskA = [0,1,7,9,14,20,44] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^1 * (((2:K)*1) * (((3:K)*1) * (((1*x) + 1) * (((-x - 2) + 1) * (((-x - 2) - 2*1) * (((1*x) - 3*1) * ((4*(1*x) - (-x - 2) - 9*1) * (1)))))))) = w^2
    have nc : (5 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5 1 (by decide +kernel)
    refine divideSquare 5 _ (-12*x + 708) nc ?_
    linear_combination (-150*x^3 - 570*x^2 + 2046*x + 11106) * q
  · unfold sqTest
    rw [show adj 26 maskB = [0,2,4,9,12,43,44] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^1 * (((2:K)*1) * (((5:K)*1) * (((1*x)) * (((-x - 2) + 1) * (((1*x) - 2*1) * ((4*(1*x) + 9*1 - (-x - 2)) * ((4*(1*x) - (-x - 2) - 9*1) * (1)))))))) = w^2
    have nc : (1 : K) ≠ 0 := one_ne_zero
    refine divideSquare 1 _ (-108*x + 132) nc ?_
    linear_combination (50*x^3 + 100*x^2 - 514*x + 396) * q

-- Quadratic 8 intersection on form 27.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma rowQ8 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 11*x^2 - 9 = 0) : regular x 1 (-2*x) 27 := by
  have curve : (-2*x)*((-2*x)^2-1^2)*((-2*x)^2-4*1^2)*((-2*x)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-12*x^5 + 36*x^3 - 24*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((-2*x))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (7560 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 7560 3 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (121) * hz + (4620*x^2 - 840) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((-2*x) - 1)*((-2*x) + 1)*((-2*x) - (1*x))*((1*x) + (-2*x))*((1*x) - 2*1)*((1*x) + 2*1)*((-2*x) - 2*1)*((-2*x) + 2*1) ≠ 0 := by
    have nc : (189000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 189000 3 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (14641) * hz + (-63888*x^6 + 283140*x^4 - 103752*x^2 - 21000) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((-2*x) - (1*x) - 1)*((-2*x) + 1 - (1*x))*((1*x) + (-2*x) - 1)*((1*x) + (-2*x) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((-2*x) - 3*1)*((-2*x) - (1*x) - 2*1) ≠ 0 := by
    have nc : (29370600 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 29370600 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (2093663*x - 1756920) * hz + (-10277982*x^7 - 13644081*x^6 + 103921818*x^5 + 135418360*x^4 - 103921818*x^3 - 114367099*x^2 + 10277982*x + 7278120) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((-2*x) + 2*1 - (1*x))*((1*x) + (-2*x) - 2*1)*((1*x) + (-2*x) + 2*1)*(4*(1*x) - (-2*x))*(2*(1*x) + (-2*x) - 1)*(2*(1*x) + (-2*x) + 1)*(2*(-2*x) - (1*x) - 1)*(2*(-2*x) + 1 - (1*x)) ≠ 0 := by
    have nc : (14965020 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 14965020 3 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-29282*x - 35937) * hz + (1197900*x^5 + 671550*x^4 - 4839516*x^3 - 2163612*x^2 + 191664*x - 1662780) * q
  obtain ⟨u24,n32⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(1*x) + 1 - (-2*x))*(2*(1*x) - (-2*x) - 1)*((1*x) + (-2*x) - 3*1)*((1*x) + (-2*x) + 3*1)*((-2*x) - (1*x) - 3*1)*(2*(1*x) + (-2*x) - 3*1)*(2*(1*x) + (-2*x) + 3*1)*(2*(-2*x) - (1*x) - 3*1) ≠ 0 := by
    have nc : (40721940 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 40721940 7 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (58564*x - 51909) * hz + (11499840*x^5 + 8206704*x^4 - 104217300*x^3 - 73774503*x^2 + 6468660*x - 320031) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  have n33 := u32
  have u40 : (2*(-2*x) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (-2*x))*(4*(1*x) + 9*1 - (-2*x))*(4*(1*x) - (-2*x) - 9*1)*(2*(-2*x) - (1*x))*(2*(1*x) + 2*1 - (-2*x))*(2*(1*x) - (-2*x) - 2*1)*(7*(-2*x)^6-70*1^2*(-2*x)^4+147*1^4*(-2*x)^2-36*1^6) ≠ 0 := by
    have nc : (42282233280000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 42282233280000 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (58461513*x - 19487171) * hz + (-137144331878400*x^12 + 25143127511040*x^11 + 642084826521600*x^10 - 125715637555200*x^9 - 931816395417600*x^8 + 204287911027200*x^7 + 448638197990400*x^6 - 119878840097280*x^5 - 88677080078400*x^4 + 23613774330960*x^3 - 1953725637600*x^2 - 1136491812720*x - 4698025920000) * q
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
    fun _ => n25, fun _ => n26, fun ne => (ne rfl).elim, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 27 maskA = [] by decide +kernel]
    exact ⟨1, by simp⟩
  · unfold sqTest
    rw [show adj 27 maskB = [] by decide +kernel]
    exact ⟨1, by simp⟩

-- Quadratic 9 intersection on form 27.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma rowQ9 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : x^2 - 2 = 0) : regular x 1 (-2*x) 27 := by
  have curve : (-2*x)*((-2*x)^2-1^2)*((-2*x)^2-4*1^2)*((-2*x)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-132*x^5 + 240*x^3 - 108*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((-2*x))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (840 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 840 3 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-1) * hz + (-420*x^2 - 420) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((-2*x) - 1)*((-2*x) + 1)*((-2*x) - (1*x))*((1*x) + (-2*x))*((1*x) - 2*1)*((1*x) + 2*1)*((-2*x) - 2*1)*((-2*x) + 2*1) ≠ 0 := by
    have nc : (336 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 336 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-1) * hz + (48*x^6 - 156*x^4 - 60*x^2 - 168) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((-2*x) - (1*x) - 1)*((-2*x) + 1 - (1*x))*((1*x) + (-2*x) - 1)*((1*x) + (-2*x) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((-2*x) - 3*1)*((-2*x) - (1*x) - 2*1) ≠ 0 := by
    have nc : (1666 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 1666 1 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-13*x + 18) * hz + (702*x^7 + 549*x^6 - 7098*x^5 - 5425*x^4 + 7098*x^3 + 4529*x^2 - 702*x - 1319) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((-2*x) + 2*1 - (1*x))*((1*x) + (-2*x) - 2*1)*((1*x) + (-2*x) + 2*1)*(4*(1*x) - (-2*x))*(2*(1*x) + (-2*x) - 1)*(2*(1*x) + (-2*x) + 1)*(2*(-2*x) - (1*x) - 1)*(2*(-2*x) + 1 - (1*x)) ≠ 0 := by
    have nc : (8232 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 8232 3 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-x - 3) * hz + (450*x^5 + 1050*x^4 - 1818*x^3 - 2142*x^2 + 72*x - 4116) * q
  obtain ⟨u24,n32⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(1*x) + 1 - (-2*x))*(2*(1*x) - (-2*x) - 1)*((1*x) + (-2*x) - 3*1)*((1*x) + (-2*x) + 3*1)*((-2*x) - (1*x) - 3*1)*(2*(1*x) + (-2*x) - 3*1)*(2*(1*x) + (-2*x) + 3*1)*(2*(-2*x) - (1*x) - 3*1) ≠ 0 := by
    have nc : (240219 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 240219 3 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-8*x + 13) * hz + (-17280*x^5 + 432*x^4 + 156600*x^3 + 13797*x^2 - 9720*x - 124848) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  have n33 := u32
  have u40 : (2*(-2*x) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (-2*x))*(4*(1*x) + 9*1 - (-2*x))*(4*(1*x) - (-2*x) - 9*1)*(2*(-2*x) - (1*x))*(2*(1*x) + 2*1 - (-2*x))*(2*(1*x) - (-2*x) - 2*1)*(7*(-2*x)^6-70*1^2*(-2*x)^4+147*1^4*(-2*x)^2-36*1^6) ≠ 0 := by
    have nc : (579831840 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 579831840 5 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-31*x + 6) * hz + (799948800*x^12 - 34836480*x^11 - 2783047680*x^10 + 174182400*x^9 + 2849495040*x^8 - 283046400*x^7 - 1228561920*x^6 + 166095360*x^5 + 121216320*x^4 - 32717520*x^3 - 153618480*x^2 + 1574640*x - 289915920) * q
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
    fun _ => n25, fun _ => n26, fun ne => (ne rfl).elim, fun _ => n28, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 27 maskA = [] by decide +kernel]
    exact ⟨1, by simp⟩
  · unfold sqTest
    rw [show adj 27 maskB = [] by decide +kernel]
    exact ⟨1, by simp⟩

-- Quadratic 10 intersection on form 28.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma rowQ10 {K : Type} [Field K] (x : K) (ok : safe K) (extra : (18713 : K) ≠ 0)
    (q : 13*x^2 - 7 = 0) : regular x 1 (4*x) 28 := by
  have curve : (4*x)*((4*x)^2-1^2)*((4*x)^2-4*1^2)*((4*x)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (1260*x^5 - 420*x^3) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((4*x))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (35280 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 35280 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-169) * hz + (10920*x^2 - 5040) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((4*x) - 1)*((4*x) + 1)*((4*x) - (1*x))*((1*x) + (4*x))*((1*x) - 2*1)*((1*x) + 2*1)*((4*x) - 2*1)*((4*x) + 2*1) ≠ 0 := by
    have nc : (28066500 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 28066500 6 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-28561) * hz + (8436480*x^6 - 31839600*x^4 - 6466980*x^2 - 4009500) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((4*x) - (1*x) - 1)*((4*x) + 1 - (1*x))*((1*x) + (4*x) - 1)*((1*x) + (4*x) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((4*x) - 3*1)*((4*x) - (1*x) - 2*1) ≠ 0 := by
    have nc : (49005000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 49005000 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (6311981*x + 4626882) * hz + (-1310949900*x^7 + 896211225*x^6 + 11996648196*x^5 - 8199237124*x^4 - 1788718308*x^3 + 1204818147*x^2 + 52437996*x - 42693804) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((4*x) + 2*1 - (1*x))*((1*x) + (4*x) - 2*1)*((1*x) + (4*x) + 2*1)*(2*(1*x) + (4*x))*(2*(1*x) + (4*x) - 1)*(2*(1*x) + (4*x) + 1)*(2*(4*x) - (1*x) - 1)*(2*(4*x) + 1 - (1*x)) ≠ 0 := by
    have nc : (4481866620 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 4481866620 3 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-742586*x + 599781) * hz + (45343443600*x^7 - 6394588200*x^6 - 9439867476*x^5 - 2111976438*x^4 + 375291540*x^3 - 1190143812*x^2 - 4112784*x - 640266660) * q
  obtain ⟨u24,n32⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(1*x) + 1 - (4*x))*(2*(1*x) - (4*x) - 1)*((1*x) + (4*x) - 3*1)*((1*x) + (4*x) + 3*1)*((4*x) - (1*x) - 3*1)*(2*(1*x) + (4*x) - 3*1)*(2*(1*x) + (4*x) + 3*1)*(2*(4*x) - (1*x) - 3*1) ≠ 0 := by
    have nc : (238893300 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 238893300 6 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-1856465*x - 1256684) * hz + (10796058000*x^7 - 8114839200*x^6 - 9284609880*x^5 + 5741276112*x^4 + 2618044065*x^3 - 1569949290*x^2 - 242911305*x + 96747048) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  have n33 := u32
  have u40 : (2*(4*x) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (4*x))*(4*(1*x) + 9*1 - (4*x))*(4*(1*x) - (4*x) - 9*1)*(2*(4*x) - (1*x))*(2*(1*x) + 2*1 - (4*x))*(2*(1*x) - (4*x) - 2*1)*(7*(4*x)^6-70*1^2*(4*x)^4+147*1^4*(4*x)^2-36*1^6) ≠ 0 := by
    have other : (114958751040 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 114958751040 6 (by decide +kernel)
    have nc : (2151223108211520 : K) ≠ 0 := by
      rw [show (2151223108211520 : K) = 18713*114958751040 by ring]
      exact mul_ne_zero extra other
    intro hz
    apply nc
    linear_combination (-91709371*x + 506814945) * hz + (6422430841602048*x^10 - 42373556868464640*x^9 + 26920627368800256*x^8 + 68857029911255040*x^7 - 36049042193673600*x^6 - 29959428879656640*x^5 + 4021616476069920*x^4 + 3529159242532560*x^3 - 649777721209344*x^2 - 53203405666320*x - 307317586887360) * q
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
    fun _ => n25, fun _ => n26, fun _ => n27, fun ne => (ne rfl).elim, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 28 maskA = [6,7,8,9,14,15,20,21] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((1*x) - 1) * (((1*x) + 1) * (((4*x) - 1) * (((4*x) + 1) * (((4*x) - 2*1) * (((4*x) + 2*1) * (((1*x) - 3*1) * (((1*x) + 3*1) * (1))))))))) = w^2
    have nc : (169 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 169 2 (by decide +kernel)
    refine divideSquare 169 _ (1980) nc ?_
    linear_combination (-562432*x^6 + 5497232*x^4 - 3868228*x^2 - 413172) * q
  · unfold sqTest
    rw [show adj 28 maskB = [8,9,12,13,18,19,20,21] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((4*x) - 1) * (((4*x) + 1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((1*x) + (4*x) - 1) * (((1*x) + (4*x) + 1) * (((1*x) - 3*1) * (((1*x) + 3*1) * (1))))))))) = w^2
    have nc : (169 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 169 2 (by decide +kernel)
    refine divideSquare 169 _ (8910) nc ?_
    linear_combination (-878800*x^6 + 11041277*x^4 - 26864695*x^2 - 11194272) * q

-- Quadratic 11 intersection on form 28.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma rowQ11 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 3*x^2 - 1 = 0) : regular x 1 (4*x) 28 := by
  have curve : (4*x)*((4*x)^2-1^2)*((4*x)^2-4*1^2)*((4*x)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (5460*x^5 - 2940*x^3) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((4*x))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (560 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 560 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-3) * hz + (840*x^2 - 560) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((4*x) - 1)*((4*x) + 1)*((4*x) - (1*x))*((1*x) + (4*x))*((1*x) - 2*1)*((1*x) + 2*1)*((4*x) - 2*1)*((4*x) + 2*1) ≠ 0 := by
    have nc : (2860 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 2860 2 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-27) * hz + (34560*x^6 - 137520*x^4 - 2100*x^2 - 2860) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((4*x) - (1*x) - 1)*((4*x) + 1 - (1*x))*((1*x) + (4*x) - 1)*((1*x) + (4*x) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((4*x) - 3*1)*((4*x) - (1*x) - 2*1) ≠ 0 := by
    have nc : (12584 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 12584 3 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-459*x - 270) * hz + (413100*x^7 - 342225*x^6 - 3780324*x^5 + 3139164*x^4 + 563652*x^3 - 532419*x^2 - 16524*x + 1996) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((4*x) + 2*1 - (1*x))*((1*x) + (4*x) - 2*1)*((1*x) + (4*x) + 2*1)*(2*(1*x) + (4*x))*(2*(1*x) + (4*x) - 1)*(2*(1*x) + (4*x) + 1)*(2*(4*x) - (1*x) - 1)*(2*(4*x) + 1 - (1*x)) ≠ 0 := by
    have nc : (13156 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 13156 2 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (18*x - 9) * hz + (-4762800*x^7 - 793800*x^6 + 991548*x^5 - 99342*x^4 - 39420*x^3 - 39684*x^2 + 432*x - 13156) * q
  obtain ⟨u24,n32⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(1*x) + 1 - (4*x))*(2*(1*x) - (4*x) - 1)*((1*x) + (4*x) - 3*1)*((1*x) + (4*x) + 3*1)*((4*x) - (1*x) - 3*1)*(2*(1*x) + (4*x) - 3*1)*(2*(1*x) + (4*x) + 3*1)*(2*(4*x) - (1*x) - 3*1) ≠ 0 := by
    have nc : (44 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 44 2 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (45*x + 24) * hz + (-1134000*x^7 + 1015200*x^6 + 975240*x^5 - 793872*x^4 - 274995*x^3 + 204474*x^2 + 25515*x - 17540) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  have n33 := u32
  have u40 : (2*(4*x) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (4*x))*(4*(1*x) + 9*1 - (4*x))*(4*(1*x) - (4*x) - 9*1)*(2*(4*x) - (1*x))*(2*(1*x) + 2*1 - (4*x))*(2*(1*x) - (4*x) - 2*1)*(7*(4*x)^6-70*1^2*(4*x)^4+147*1^4*(4*x)^2-36*1^6) ≠ 0 := by
    have nc : (138619712 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 138619712 6 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (117*x - 135) * hz + (-35505340416*x^10 + 79009136640*x^9 + 24791961600*x^8 - 128389847040*x^7 + 17397894528*x^6 + 55861928640*x^5 - 6140088864*x^4 - 6580420560*x^3 - 336497280*x^2 + 99202320*x - 138619712) * q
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
    fun _ => n25, fun _ => n26, fun _ => n27, fun ne => (ne rfl).elim, fun _ => n29,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 28 maskA = [6,7,8,9,14,15,20,21] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((1*x) - 1) * (((1*x) + 1) * (((4*x) - 1) * (((4*x) + 1) * (((4*x) - 2*1) * (((4*x) + 2*1) * (((1*x) - 3*1) * (((1*x) + 3*1) * (1))))))))) = w^2
    have nc : (9 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 9 2 (by decide +kernel)
    refine divideSquare 9 _ (52) nc ?_
    linear_combination (-6912*x^6 + 68976*x^4 - 60924*x^2 + 212) * q
  · unfold sqTest
    rw [show adj 28 maskB = [8,9,12,13,18,19,20,21] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((4*x) - 1) * (((4*x) + 1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((1*x) + (4*x) - 1) * (((1*x) + (4*x) + 1) * (((1*x) - 3*1) * (((1*x) + 3*1) * (1))))))))) = w^2
    have nc : (9 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 9 2 (by decide +kernel)
    refine divideSquare 9 _ (286) nc ?_
    linear_combination (-10800*x^6 + 137907*x^4 - 357249*x^2 - 78880) * q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma liftQ4 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 3*(X:ZMod p)^2 - 29*(X:ZMod p) + 4 = 0) (h : (Y:ZMod p)-(X:ZMod p)-2 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 3*(X:ℤ)^2 - 29*(X:ℤ) + 4 ≠ 0 := by
    have no : ∀ x : ZMod 17, 3*x^2 - 29*x + 4 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 17)
    have v := congrArg (fun z : ℤ => (z : ZMod 17)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 23 (by decide)
    (by decide +kernel) (by decide +kernel) 1 ((X:ℤ) + 2) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((Y-X-2 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-1) * ((X:ℤ) + 3) * ((X:ℤ) + 2) * ((X:ℤ) + 1) * ((X:ℤ)) * ((X:ℤ) - 1) * (3*(X:ℤ)^2 - 29*(X:ℤ) + 4) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact rowQ4 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma liftQ5 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 3*(X:ZMod p)^2 + 29*(X:ZMod p) + 4 = 0) (h : (Y:ZMod p)-(X:ZMod p)+2 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 3*(X:ℤ)^2 + 29*(X:ℤ) + 4 ≠ 0 := by
    have no : ∀ x : ZMod 17, 3*x^2 + 29*x + 4 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 17)
    have v := congrArg (fun z : ℤ => (z : ZMod 17)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 24 (by decide)
    (by decide +kernel) (by decide +kernel) 1 ((X:ℤ) - 2) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((Y-X+2 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-1) * ((X:ℤ) + 1) * ((X:ℤ)) * ((X:ℤ) - 1) * ((X:ℤ) - 2) * ((X:ℤ) - 3) * (3*(X:ℤ)^2 + 29*(X:ℤ) + 4) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact rowQ5 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma liftQ6 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 5*(X:ZMod p)^2 + 11*(X:ZMod p) + 44 = 0) (h : (Y:ZMod p)+(X:ZMod p)-2 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 5*(X:ℤ)^2 + 11*(X:ℤ) + 44 ≠ 0 := by
    have no : ∀ x : ZMod 13, 5*x^2 + 11*x + 44 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 13)
    have v := congrArg (fun z : ℤ => (z : ZMod 13)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 25 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (-(X:ℤ) + 2) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((X+Y-2 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-1) * ((X:ℤ) + 1) * ((X:ℤ)) * ((X:ℤ) - 1) * ((X:ℤ) - 2) * ((X:ℤ) - 3) * (5*(X:ℤ)^2 + 11*(X:ℤ) + 44) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact rowQ6 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma liftQ7 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 5*(X:ZMod p)^2 - 11*(X:ZMod p) + 44 = 0) (h : (Y:ZMod p)+(X:ZMod p)+2 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 5*(X:ℤ)^2 - 11*(X:ℤ) + 44 ≠ 0 := by
    have no : ∀ x : ZMod 13, 5*x^2 - 11*x + 44 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 13)
    have v := congrArg (fun z : ℤ => (z : ZMod 13)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 26 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (-(X:ℤ) - 2) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((X+Y+2 : ℕ) : ℤ) = _
    simp
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-1) * ((X:ℤ) + 3) * ((X:ℤ) + 2) * ((X:ℤ) + 1) * ((X:ℤ)) * ((X:ℤ) - 1) * (5*(X:ℤ)^2 - 11*(X:ℤ) + 44) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact rowQ7 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma liftQ8 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 11*(X:ZMod p)^2 - 9 = 0) (h : (Y:ZMod p)+2*(X:ZMod p) = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 11*(X:ℤ)^2 - 9 ≠ 0 := by
    have no : ∀ x : ZMod 11, 11*x^2 - 9 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 11)
    have v := congrArg (fun z : ℤ => (z : ZMod 11)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 27 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (-2*(X:ℤ)) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((2*X+Y : ℕ) : ℤ) = _
    simp
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-12) * ((X:ℤ) + 1) * ((X:ℤ)) * ((X:ℤ) - 1) * ((X:ℤ)^2 - 2) * (11*(X:ℤ)^2 - 9) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by nlinarith)) nz
  · push_cast
    exact rowQ8 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma liftQ9 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : (X:ZMod p)^2 - 2 = 0) (h : (Y:ZMod p)+2*(X:ZMod p) = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : (X:ℤ)^2 - 2 ≠ 0 := by
    have no : ∀ x : ZMod 11, x^2 - 2 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 11)
    have v := congrArg (fun z : ℤ => (z : ZMod 11)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 27 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (-2*(X:ℤ)) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((2*X+Y : ℕ) : ℤ) = _
    simp
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-12) * ((X:ℤ) + 1) * ((X:ℤ)) * ((X:ℤ) - 1) * (11*(X:ℤ)^2 - 9) * ((X:ℤ)^2 - 2) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by nlinarith)) nz
  · push_cast
    exact rowQ9 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma liftQ10 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 13*(X:ZMod p)^2 - 7 = 0) (h : (Y:ZMod p)-4*(X:ZMod p) = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 13*(X:ℤ)^2 - 7 ≠ 0 := by
    have no : ∀ x : ZMod 13, 13*x^2 - 7 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 13)
    have v := congrArg (fun z : ℤ => (z : ZMod 13)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 28 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (4*(X:ℤ)) (-1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((4*X-Y : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (420) * ((X:ℤ)) * ((X:ℤ)) * ((X:ℤ)) * (3*(X:ℤ)^2 - 1) * (13*(X:ℤ)^2 - 7) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by nlinarith)) nz
  · push_cast
    exact rowQ10 _ ok (extraPrime _ q) q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma liftQ11 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 3*(X:ZMod p)^2 - 1 = 0) (h : (Y:ZMod p)-4*(X:ZMod p) = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 3*(X:ℤ)^2 - 1 ≠ 0 := by
    have no : ∀ x : ZMod 17, 3*x^2 - 1 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 17)
    have v := congrArg (fun z : ℤ => (z : ZMod 17)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 28 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (4*(X:ℤ)) (-1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((4*X-Y : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (420) * ((X:ℤ)) * ((X:ℤ)) * ((X:ℤ)) * (13*(X:ℤ)^2 - 7) * (3*(X:ℤ)^2 - 1) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by nlinarith)) nz
  · push_cast
    exact rowQ11 _ ok q


def jet (c0 c1 c2 c3 r : ℤ) := c0+c1*r+c2*r^2+c3*r^3

private def jetD1 (s t : ℤ) := 7*t^6-70*s^2*t^4+147*s^4*t^2-36*s^6
private def jetD2 (s t : ℤ) := 21*t^5-140*s^2*t^3+147*s^4*t
private def jetD3 (s t : ℤ) := 35*t^4-140*s^2*t^2+49*s^4

def jetsOK (a d h c0 c1 c2 c3 : ℤ) : Bool :=
  decide (f (d*h) c0 = 4*h^7*f d a ∧
    c1*jetD1 (d*h) c0 = 4*h^7*jetD1 d a ∧
    c2*jetD1 (d*h) c0+c1^2*jetD2 (d*h) c0 = 4*h^7*jetD2 d a ∧
    c3*jetD1 (d*h) c0+2*c1*c2*jetD2 (d*h) c0+c1^3*jetD3 (d*h) c0 =
      4*h^7*jetD3 d a)

-- Keep the increment v independent until the fourth-order remainder is removed.
private lemma jetTaylor (s t v r : ℤ) :
    ∃ q : ℤ, f s (t+r*v) = f s t + v*jetD1 s t*r + v^2*jetD2 s t*r^2 +
      v^3*jetD3 s t*r^3 + r^4*q := by
  refine ⟨v^4*(35*t^3-70*s^2*t+(21*t^2-14*s^2)*(r*v)+7*t*(r*v)^2+(r*v)^3), ?_⟩
  unfold f jetD1 jetD2 jetD3
  ring

private lemma jetCompose (s c0 c1 c2 c3 r : ℤ) :
    ∃ q : ℤ, f s (jet c0 c1 c2 c3 r) =
      jet (f s c0) (c1*jetD1 s c0)
        (c2*jetD1 s c0+c1^2*jetD2 s c0)
        (c3*jetD1 s c0+2*c1*c2*jetD2 s c0+c1^3*jetD3 s c0) r + r^4*q := by
  let v := c1+c2*r+c3*r^2
  obtain ⟨q,hq⟩ := jetTaylor s c0 v r
  refine ⟨q + jetD2 s c0*(2*c1*c3+c2^2+2*c2*c3*r+c3^2*r^2) +
    jetD3 s c0*(c2+c3*r)*(v^2+v*c1+c1^2), ?_⟩
  rw [show jet c0 c1 c2 c3 r = c0+r*v by unfold jet v; ring, hq]
  unfold jet v
  ring

lemma jetsLift (a d h c0 c1 c2 c3 X r : ℤ) (hr : d*X=a+r)
    (ok : jetsOK a d h c0 c1 c2 c3 = true) :
    r^4 ∣ f (d*h) (jet c0 c1 c2 c3 r) -
      (d*h)^7 * (4*(X*(X^2-1)*(X^2-4)*(X^2-9))) := by
  unfold jetsOK at ok
  obtain ⟨h0,h1,h2,h3⟩ := of_decide_eq_true ok
  obtain ⟨u,hu⟩ := jetCompose (d*h) c0 c1 c2 c3 r
  obtain ⟨v,hv⟩ := jetTaylor d a 1 r
  simp only [mul_one, one_pow, one_mul] at hv
  have hs : (d*h)^7 * (4*(X*(X^2-1)*(X^2-4)*(X^2-9))) = 4*h^7*f d (a+r) := by
    rw [← hr]
    unfold f
    ring
  rw [hu, h0, h1, h2, h3, hs, hv]
  refine ⟨u-4*h^7*v, ?_⟩
  unfold jet
  ring

def maskZ (t : ℕ) (I : ℕ → ℕ) (A : ℕ → ℤ) : ℤ :=
  Nat.rec (motive := fun _ => ℤ) 1 (fun i r =>
    r * Nat.rec (motive := fun _ => ℤ) 1 (fun j q =>
      if t.testBit (i*(i+1)/2+j) then
        q * ((-1)^(I i*I j)*A i^(I j)*A j^(I i))
      else q) (i+1)) 48

private lemma maskFold (n : ℕ) (f : ℕ → ℤ) :
    Nat.rec (motive := fun _ => ℤ) 1 (fun i r => r * f i) n =
      ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ← ih]

private lemma maskFoldIf (n : ℕ) (b : ℕ → Bool) (f : ℕ → ℤ) :
    Nat.rec (motive := fun _ => ℤ) 1 (fun j q => if b j then q * f j else q) n =
      ∏ j ∈ range n, if b j then f j else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← ih]
    cases h : b n <;> simp [h]

private lemma maskZ_eq (t : ℕ) (I : ℕ → ℕ) (A : ℕ → ℤ) :
    maskZ t I A =
      (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
        (-1)^(I i*I j)*A i^(I j)*A j^(I i) else (1:ℤ)) := by
  unfold maskZ
  rw [maskFold]
  refine prod_congr rfl fun i _ => ?_
  exact maskFoldIf (i+1) (fun j => t.testBit (i*(i+1)/2+j))
    (fun j => (-1)^(I i*I j)*A i^(I j)*A j^(I i))

private def SqScale (p : ℕ) (a b : ℤ) : Prop :=
  (b : ZMod p) ≠ 0 ∧ ∃ q : ZMod p, q ≠ 0 ∧ (a : ZMod p) = q^2 * (b : ZMod p)

private lemma SqScale.self {p : ℕ} [Fact p.Prime] {a : ℤ}
    (h : (a : ZMod p) ≠ 0) : SqScale p a a :=
  ⟨h, 1, one_ne_zero, by simp⟩

private lemma SqScale.mul {p : ℕ} [Fact p.Prime] {a b c d : ℤ}
    (h : SqScale p a b) (k : SqScale p c d) : SqScale p (a*c) (b*d) := by
  obtain ⟨hb, q, hq, eq⟩ := h
  obtain ⟨hd, r, hr, er⟩ := k
  refine ⟨?_, q*r, mul_ne_zero hq hr, ?_⟩
  · rw [Int.cast_mul]
    exact mul_ne_zero hb hd
  · rw [Int.cast_mul, Int.cast_mul, eq, er, mul_pow]
    ac_rfl

private lemma SqScale.pow {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (h : SqScale p a b) (n : ℕ) : SqScale p (a^n) (b^n) := by
  obtain ⟨hb, q, hq, eq⟩ := h
  refine ⟨?_, q^n, pow_ne_zero _ hq, ?_⟩
  · rw [Int.cast_pow]
    exact pow_ne_zero _ hb
  · rw [Int.cast_pow, Int.cast_pow, eq, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 n]

private lemma SqScale.prod {p : ℕ} [Fact p.Prime] (n : ℕ) (f g : ℕ → ℤ)
    (h : ∀ i < n, SqScale p (f i) (g i)) :
    SqScale p (∏ i ∈ range n, f i) (∏ i ∈ range n, g i) := by
  induction n with
  | zero =>
    rw [range_zero, prod_empty, prod_empty]
    exact SqScale.self (by simp)
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ]
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).mul (h n (Nat.lt_succ_self n))

lemma maskMany {p : ℕ} [Fact p.Prime] (t : ℕ) (I : ℕ → ℕ) (A U : ℕ → ℤ)
    (v w : ℤ) (hv : ¬ (p:ℤ) ∣ v) (hu : ∀ i < 48, ¬ (p:ℤ) ∣ U i)
    (ha : ∀ i < 48, A i ≡ v^2 * U i [ZMOD (p:ℤ)]) (hw : maskZ t I A = w^2) :
    ∃ z : ℤ, z.gcd p = 1 ∧
      (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.testBit (i*(i+1)/2+j) then
        (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)) % p = z^2 % p := by
  have hscale (i : ℕ) (hi : i < 48) : SqScale p (A i) (U i) := by
    refine ⟨fun h => hu i hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h),
      (v : ZMod p), fun h => hv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h), ?_⟩
    have e := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (ha i hi)
    rw [Int.cast_mul, Int.cast_pow] at e
    exact e
  have hs : SqScale p (maskZ t I A) (maskZ t I U) := by
    rw [maskZ_eq, maskZ_eq]
    refine SqScale.prod _ _ _ fun i hi => SqScale.prod _ _ _ fun j hj => ?_
    split
    · have hn : SqScale p (-1) (-1) := SqScale.self (by simp)
      exact ((hn.pow _).mul ((hscale i hi).pow _)).mul
        ((hscale j (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hj) hi)).pow _)
    · exact SqScale.self (by simp)
  obtain ⟨hne, q, hq, e⟩ := hs
  rw [hw, Int.cast_pow] at e
  let r := (w : ZMod p) / q
  have hr : r^2 = (maskZ t I U : ZMod p) := by
    unfold r
    rw [div_pow, div_eq_iff (pow_ne_zero _ hq), e, mul_comm]
  have rn : r ≠ 0 := by
    intro h
    exact hne (by rw [← hr, h, sq, zero_mul])
  have hn : ¬ p ∣ r.val := by
    intro h
    exact rn ((ZMod.natCast_zmod_val r).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have cop : Nat.Coprime p r.val := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn
  refine ⟨(r.val : ℤ), ?_, ?_⟩
  · rw [Int.gcd_natCast_natCast]
    exact cop.symm.gcd_eq_one
  · rw [← maskZ_eq]
    apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
    rw [Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val, hr]

private def lines : List (ℤ × ℤ × ℤ) :=
  [(0,0,2), (0,0,3), (0,0,5), (0,0,7), (1,0,0), (0,1,0),
   (1,0,-1), (1,0,1), (0,1,-1), (0,1,1), (-1,1,0), (1,1,0),
   (1,0,-2), (1,0,2), (0,1,-2), (0,1,2), (-1,1,-1), (-1,1,1),
   (1,1,-1), (1,1,1), (1,0,-3), (1,0,3), (0,1,-3), (-1,1,-2),
   (-1,1,2), (1,1,-2), (1,1,2), (2,1,0), (4,-1,0), (2,1,-1),
   (2,1,1), (-1,2,-1), (-1,2,1), (2,-1,1), (2,-1,-1), (1,1,-3),
   (1,1,3), (-1,1,-3), (2,1,-3), (2,1,3), (-1,2,-3), (-1,2,3),
   (2,-1,3), (4,-1,9), (4,-1,-9), (-1,2,0), (2,-1,2), (2,-1,-2)]

private def scaleLcm : ℕ := 0x16c4d902ee34d6c1971f426b5a7b1281e79ac03e954a1f45a0db22861cae4b555f8e860a538f5a4e9b6389ef02152890f5a8ec1f7a73354c44838fd5a368ca124e0d0c2589de39142bab6159b421856ef37d03e69359a4aadadfe9e2105f6d6cf5c1781bbe0c8c6b8dd8b9a294755253e10aef3148f82b72a80af72c0092668544ffe6b69d8d8b14cffbaf82010f381145bcc4f8b9b9b8b8b8a0a995df542cbc91c7d88e0fd830c25bf5bb1fb8d5046623e41cae13b99c482981aa8885c93d0b082a6fc39776fc38b84b2a8ae3efa0b75c7d6c2b532d45330e4f2b1cb04296463c76ea7c71265c58585f7b0000000

private structure Pt where
  a : ℤ
  b : ℤ
  d : ℤ
  h : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  v : ℤ
  w : ℤ
  z : ℤ

private def coeff (g : Pt) (i : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let l := lines.getD i (0,0,1)
  (g.h*(l.1*g.a + l.2.2*g.d) + l.2.1*(g.h*g.b), g.h*l.1+l.2.1*g.c1, l.2.1*g.c2, l.2.1*g.c3)

private def ord4 (q : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  if q.1 = 0 then if q.2.1 = 0 then if q.2.2.1 = 0 then 3 else 2 else 1 else 0

private def top4 (q : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  if q.1 = 0 then if q.2.1 = 0 then if q.2.2.1 = 0 then q.2.2.2 else q.2.2.1 else q.2.1 else q.1

private def ind (g : Pt) (i : ℕ) := ord4 (coeff g i)
private def lead (g : Pt) (i : ℕ) := top4 (coeff g i)

private def good (z : ℤ) := scaleLcm % z.natAbs = 0

private def valid (g : Pt) : Prop :=
  0 < g.d ∧ g.a < g.d*11 ∧ g.d*g.h = g.v^2 ∧
  jetsOK g.a g.d g.h (g.h*g.b) g.c1 g.c2 g.c3 = true ∧
  good g.v ∧ good (df (g.d*g.h) (g.h*g.b)) ∧
  (List.range 48).all (fun i => scaleLcm % (lead g i).natAbs == 0) = true ∧
  maskZ maskA (ind g) (lead g) = g.w^2 ∧ maskZ maskB (ind g) (lead g) = g.z^2


private lemma lcm_nonzero {p : ℕ} [Fact p.Prime] (ok : safe (ZMod p)) :
    (scaleLcm : ZMod p) ≠ 0 :=
  scalar ok scaleLcm 61 (by decide +kernel)

private lemma good_ne {p : ℕ} [Fact p.Prime] (ok : safe (ZMod p)) {z : ℤ}
    (hz : good z) : (z : ZMod p) ≠ 0 := by
  intro e
  have h : (p:ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  have h' : p ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
  exact lcm_nonzero ok ((ZMod.natCast_eq_zero_iff _ _).mpr
    (dvd_trans h' (Nat.dvd_of_mod_eq_zero hz)))



set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private lemma line_value {X Y : ℕ} (gap : X + 7 ≤ Y) (le : Y + 4 ≤ 2*X) (i : ℕ) :
    let l := lines.getD i (0,0,1)
    ((vals X Y).getD i 1 : ℤ) = l.1*X + l.2.1*Y + l.2.2 := by
  let g := fun l : ℤ × ℤ × ℤ => l.1*X + l.2.1*Y + l.2.2
  have ht : (vals X Y).map (fun a : ℕ => (a : ℤ)) = lines.map g := by
    simp (disch := omega) only [vals, lines, g, List.map_cons, List.map_nil,
      Nat.cast_add, Nat.cast_sub, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    simp only [List.cons.injEq]
    repeat' first | constructor | ring
  change ((vals X Y).getD i 1 : ℤ) = g (lines.getD i (0,0,1))
  rw [← getMapped (fun a : ℕ => (a : ℤ)) (vals X Y) i, ht]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases lines[i]? <;> simp [g]

private lemma split_four {p : ℕ} (a b c d r : ℤ) (hr : (r : ZMod p) = 0) :
    let q := (a,b,c,d)
    ord4 q < 4 ∧ ∃ A : ℤ, jet a b c d r = r^(ord4 q)*A ∧
      A ≡ top4 q [ZMOD (p:ℤ)] := by
  dsimp only [ord4, top4]
  by_cases ha : a = 0
  · subst a
    simp only [if_true]
    by_cases hb : b = 0
    · subst b
      simp only [if_true]
      by_cases hc : c = 0
      · subst c
        simp only [if_true]
        exact ⟨by decide, d, by unfold jet; ring, Int.ModEq.refl _⟩
      · simp only [if_neg hc]
        refine ⟨by decide, c+d*r, by unfold jet; ring, ?_⟩
        apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
        simp [hr]
    · simp only [if_neg hb]
      refine ⟨by decide, b+c*r+d*r^2, by unfold jet; ring, ?_⟩
      apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
      simp [hr]
  · simp only [if_neg ha]
    refine ⟨by decide, jet a b c d r, by ring, ?_⟩
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simp [jet, hr]

private lemma expand_form {X Y p : ℕ} (gap : X+7 ≤ Y) (le : Y+4 ≤ 2*X)
    (g : Pt) (r : ℤ) (hx : g.d*X = g.a+r) (hr : (r : ZMod p) = 0) (i : ℕ) :
    let C := jet (g.h*g.b) g.c1 g.c2 g.c3 r
    ind g i < 4 ∧ ∃ A b : ℤ, g.d*g.h*((vals X Y).getD i 1:ℤ) =
      r^(ind g i)*A + (g.d*g.h*Y-C)*b ∧ A ≡ lead g i [ZMOD (p:ℤ)] := by
  let q := coeff g i
  let l := lines.getD i (0,0,1)
  obtain ⟨hi, A, hA, ha⟩ := split_four q.1 q.2.1 q.2.2.1 q.2.2.2 r hr
  refine ⟨hi, A, l.2.1, ?_, ha⟩
  change jet q.1 q.2.1 q.2.2.1 q.2.2.2 r = r^(ind g i)*A at hA
  rw [← hA, line_value gap le]
  have eq : g.a = g.d*X-r := by omega
  dsimp only [q, coeff, l, jet]
  rw [eq]
  ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private lemma rational {X Y p : ℕ} [Fact p.Prime] (gap : X+7 ≤ Y)
    (le : Y+4 ≤ 2*X) (ok : safe (ZMod p)) (g : Pt) (hc : valid g)
    (hx : (g.d : ZMod p)*X = (g.a : ZMod p))
    (hy : (g.d : ZMod p)*Y = (g.b : ZMod p)) : Witness X Y p := by
  obtain ⟨hd, hb, hs, hj, hv, hf, hU, hw, hz⟩ := hc
  have lo : 11 ≤ X := by omega
  let r := g.d*X - g.a
  have rp : 0 < r := by
    have hl : (11 : ℤ) ≤ X := by exact_mod_cast lo
    exact sub_pos.mpr (hb.trans_le (mul_le_mul_of_nonneg_left hl hd.le))
  have rx : g.d*X = g.a + r := by unfold r; ring
  have hr : (r : ZMod p) = 0 := by simp only [r, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, hx, sub_self]
  have nr : (r.toNat : ℤ) = r := Int.toNat_of_nonneg rp.le
  have pr : p ∣ r.toNat := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Int.cast_natCast] using (show ((r.toNat : ℤ) : ZMod p) = 0 by rw [nr, hr])
  let s := g.d * g.h
  let C := jet (g.h*g.b) g.c1 g.c2 g.c3 r
  have nv := good_ne ok hv
  have ns : (s : ZMod p) ≠ 0 := by rw [show s = g.v^2 from hs, Int.cast_pow]; exact pow_ne_zero _ nv
  have c : (C : ZMod p) = ((g.h*g.b : ℤ) : ZMod p) := by simp [C, jet, hr]
  have zc : (p:ℤ) ∣ s*Y-C := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, c, Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_mul, ← hy]
    ring
  have dd : ¬ (p:ℤ) ∣ df s C := by
    apply notDvd
    have eq : ((df s C : ℤ) : ZMod p) = ((df s (g.h*g.b) : ℤ) : ZMod p) := by
      simp only [df, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, c, Int.cast_ofNat]
    rw [eq]
    exact good_ne ok hf
  have du : r^4 ∣ f s C - s^7 * input X := by
    rw [input_eq lo]
    exact jetsLift g.a g.d g.h (g.h*g.b) g.c1 g.c2 g.c3 X r rx hj
  let U := fun i : ℕ => (((lead g i : ZMod p) / (s : ZMod p)).val : ℤ)
  have castU (i : ℕ) : (U i : ZMod p) = (lead g i : ZMod p) / (s : ZMod p) := by
    simp only [U, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hu (i : ℕ) (hi : i < 48) : ¬ (p:ℤ) ∣ U i := by
    apply notDvd
    rw [castU]
    apply div_ne_zero _ ns
    exact good_ne ok (show good (lead g i) from
      eq_of_beq (List.all_eq_true.mp hU i (List.mem_range.mpr hi)))
  have ha (i : ℕ) : lead g i ≡ s*U i [ZMOD (p:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    rw [Int.cast_mul, castU, mul_div_cancel₀ _ ns]
  refine ⟨r.toNat, s, C, ind g, U, by omega, pr, notDvd ns, zc, dd, ?_, ?_, ?_⟩
  · rw [nr]
    exact du
  · intro i hi
    obtain ⟨lt, A, b, eq, mod⟩ := expand_form gap le g r rx hr i
    refine ⟨lt, hu i hi, A, b, ?_, mod.trans (ha i)⟩
    rw [nr]
    exact eq
  · intro t ht
    have hh (i : ℕ) (_ : i < 48) : lead g i ≡ g.v^2*U i [ZMOD (p:ℤ)] := by
      rw [← hs]
      exact ha i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact maskMany maskA (ind g) (lead g) U g.v g.w (notDvd nv) hu hh hw
    · exact maskMany maskB (ind g) (lead g) U g.v g.z (notDvd nv) hu hh hz


private def pt0 : Pt :=
  ⟨(-3), (-3), 1, 225, 900, 6615, 99204, 15, 0x32b08900d351f0755a414727421646fd3bc955e225340945744bbd4dc00000, 0x13f605f8b7556f97b80e99563ed56b75ec5f040ad9b87b02b04230e659f160ba3c36072000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt0_valid : valid pt0 := by
  unfold valid good
  decide +kernel

private def pt1 : Pt :=
  ⟨(-3), (-2), 1, 225, (-5400), 179550, (-12342540), 15, 0xe7b2508655d9b854bc7372961dcbdfe6dcc0035e5a667b8788f000, 0x8962ba51a43b45b6149864221e8224d489e0fbbc00⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt1_valid : valid pt1 := by
  unfold valid good
  decide +kernel

private def pt2 : Pt :=
  ⟨(-3), (-1), 1, 9, 540, 17577, 3499608, 3, 0x2696dc33784bd7c7169e1a4c00, 0x6301835e9ad8000a00⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt2_valid : valid pt2 := by
  unfold valid good
  decide +kernel

private def pt3 : Pt :=
  ⟨(-3), 0, 1, 9, (-720), 1764, (-6273624), 3, 0xdd02ed26c83e025cf5e6969c00, 0xb6ac36f3a5819eb0199ca10e000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt3_valid : valid pt3 := by
  unfold valid good
  decide +kernel

private def pt4 : Pt :=
  ⟨(-3), 1, 1, 9, 540, (-20223), 3684828, 3, 0x35b0524fe59a69576c3b800, 0x11f4b3f7df39bedd3e00⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt4_valid : valid pt4 := by
  unfold valid good
  decide +kernel

private def pt5 : Pt :=
  ⟨(-3), 2, 1, 225, (-5400), (-153090), (-10712604), 15, 0xdc5356fd4e6cb2561deb971892efc83a927aca258de6800, 0x23b905868414555c9a0c2df80ff8833199c0⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt5_valid : valid pt5 := by
  unfold valid good
  decide +kernel

private def pt6 : Pt :=
  ⟨(-3), 3, 1, 225, 900, (-11025), 185640, 15, 0x406f1762c6cd8fa1050db9636ce185bcd956975511616e8000, 0xe0a764bc74af9342616c6576a0dc0af12be00⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt6_valid : valid pt6 := by
  unfold valid good
  decide +kernel

private def pt7 : Pt :=
  ⟨(-2), (-3), 1, 72900, (-48600), 141750, (-394485), 270, 0x923e39af1ff0c7171a2d5ac7d4ddfe83dde264146b126ce43c927e9ff509b9740000000000, 0x4066e1c89feee9e5f0bc1987e3bba6c525f033d1e79461c00000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt7_valid : valid pt7 := by
  unfold valid good
  decide +kernel

private def pt8 : Pt :=
  ⟨(-2), (-2), 1, 900, 3600, 13860, 164346, 30, 0x6ce144a337bde4186bce4fd4fac1023d547ce0dc758c8cd103b8000000000000, 0x7358d3a24e18e49943b58a0523781901ab518bae69235a8077008b80000000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt8_valid : valid pt8 := by
  unfold valid good
  decide +kernel

private def pt9 : Pt :=
  ⟨(-2), (-1), 1, 36, (-360), 2562, (-71743), 6, 0x2869dc5edcef8b674e9c44800000000000000, 0x40f346bd07a58dc17532006000000000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt9_valid : valid pt9 := by
  unfold valid good
  decide +kernel

private def pt10 : Pt :=
  ⟨(-2), 0, 1, 729, 9720, (-12474), 2348031, 27, 0x8df4ad4a58073ca51ecb30da3687f35fdb247164b4078fa84e38abba22039ec300, 0x107298440350de80808a154a8bf1dffc5de0525a41bb2de5e690566000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt10_valid : valid pt10 := by
  unfold valid good
  decide +kernel

private def pt11 : Pt :=
  ⟨(-2), 1, 1, 36, (-360), (-1638), (-60963), 6, 0x3c132e1543840f738a85dd01a8e10913600000000000000000000, 0x4926ceb16992fc0ffd019cee9f38000000000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt11_valid : valid pt11 := by
  unfold valid good
  decide +kernel

private def pt12 : Pt :=
  ⟨(-2), 2, 1, 900, 3600, (-23100), 259210, 30, 0x3bcf3e54287eaf6bea38349a5e3e45daf08919051a1254da50aaf30000000000000, 0x3a37e3eb21ca796a6d0c816eac2d9d2490a43fd14180000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt12_valid : valid pt12 := by
  unfold valid good
  decide +kernel

private def pt13 : Pt :=
  ⟨(-2), 3, 1, 72900, (-48600), (-17010), 12999, 270, 0x3ce1f470be395ed67ba51c4ef75c02193b10be6d0ea5d470da38fdcbe8ba59c4628b3b88970c3aaab0000000000000, 0x378b86df9a9d1354d3fef9ed13c2ac667a41b7e78a73faf72fef488edc686cf49380000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt13_valid : valid pt13 := by
  unfold valid good
  decide +kernel

private def pt14 : Pt :=
  ⟨(-1), (-3), 1, 11390625, 3037500, 212625, (-3753120), 3375, 0x2b19902e1c48d16c93e9c5e2e6b60b354517ea38846bc8add2676410f4505dc6eb12240dd6dbbfcb402363ac26c904548ac7b274ad8000, 0x4d791dffd7ccbb8579540292471944e3a45e26040⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt14_valid : valid pt14 := by
  unfold valid good
  decide +kernel

private def pt15 : Pt :=
  ⟨(-1), (-2), 1, 140625, (-225000), 593250, (-2408980), 375, 0x15e2055b60fd03a2c00788b9a7b66ec23a0550ec7e91cd85e9b1ba501e1a165bf428f4a48ff090b48b7a4bfa5547914d10fd9518bce8d643ce50e4cc4b4cc000, 0x4c08d0197a5a34c711274f574bfccfd7b7725b01814ccfcb3b17e2e6df09051045c8363414f40ed2379951c729cd4cfdf644bcea27000800⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt15_valid : valid pt15 := by
  unfold valid good
  decide +kernel

private def pt16 : Pt :=
  ⟨(-1), (-1), 1, 9, 36, 63, 924, 3, 0x6794e48edb5ba2e60e0fb3a13682fa331f5d0180000, 0x9e88a8604017ce4a337c0bc5c000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt16_valid : valid pt16 := by
  unfold valid good
  decide +kernel

private def pt17 : Pt :=
  ⟨(-1), 0, 1, 729, (-3888), 2268, (-145992), 27, 0x70ee4f71a4d8109f30dcbaccbdbe5cadc02fec7a0cc3dde24bd7c131743495614d9ecbdb96c000, 0x4c7d9b81eb2ec81b46925aed3cc4929a8f266447071b0c000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt17_valid : valid pt17 := by
  unfold valid good
  decide +kernel

private def pt18 : Pt :=
  ⟨(-1), 1, 1, 9, 36, (-105), 1120, 3, 0x462687d3e1c427e397bec8370058b4488c6fc000000, 0xc09e5befd2fe343dfe8dc180e8000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt18_valid : valid pt18 := by
  unfold valid good
  decide +kernel

private def pt19 : Pt :=
  ⟨(-1), 2, 1, 140625, (-225000), (-330750), (-1330980), 375, 0xf5a17ff666d8f423d04e1edfcb91ea426f9e9a6b54dfc3080bcea894a0cb9004ff000a1a8b92b19c620e52b970b2d98000, 0x4999897cc1879739ca2f7fc2b74e5028352bd4a5248d527a16e3ea40⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt19_valid : valid pt19 := by
  unfold valid good
  decide +kernel

private def pt20 : Pt :=
  ⟨(-1), 3, 1, 11390625, 3037500, (-3756375), 877380, 3375, 0x4706c079fcdc801ece40defb4bf33fb8693cc91be3391f55731c2207709df08a2ea2852a4e7362b1125251e1526a8402d233d736076b50000, 0xfa16390da1f69f260f30cb5d73f9d44d614fda407515df512c4e9defc84fbdb0ba6def3606375600⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt20_valid : valid pt20 := by
  unfold valid good
  decide +kernel

private def pt21 : Pt :=
  ⟨0, (-3), 1, 2250000, (-450000), 220500, 437010, 1500, 0xd3fc56b8d0a732bbf112a089f615c4c79b6990b6167d09a4b96af8bb6d73e743fa7a65f4f37f34a32def6edad100000000000000000000000, 0x33b9b8bdbaebd55c121497231b956506c7ed5e14feea64c83f6bea1c149872df19426ffe89732c200000000000000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt21_valid : valid pt21 := by
  unfold valid good
  decide +kernel

private def pt22 : Pt :=
  ⟨0, (-2), 1, 562500, 675000, 1039500, 2679810, 750, 0x240ecc7e7b4238c6cc88ec64f26e54cb6505d9b0bbff3762b37b40c44707f320ff9784c8c3b4185a3b917afc7e216fb8eb2575fc66271127b736c778f000000000000000, 0x1b116f5830080d0d63923f9fe39ce170bed40d761430bba69e10e54f0671164477847cc7ed13360c8e321bf42b29bc4e95cd88f68f00000000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt22_valid : valid pt22 := by
  unfold valid good
  decide +kernel

private def pt23 : Pt :=
  ⟨0, (-1), 1, 144, (-432), 756, (-6594), 12, 0xcfda7602053bb88f62ccfbe5565c2922cf84000000000000000000000000000000000000000, 0x1e18be5d78f7b829afc6263c24400000000000000000000000000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt23_valid : valid pt23 := by
  unfold valid good
  decide +kernel

private def pt24 : Pt :=
  ⟨0, 0, 1, 9, 36, 0, 735, 3, 0x524819b47b692b196082cae2123f57923634720fd400, 0x23b450a3cd52aa042797d71f5b1e3a923034edd6694000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt24_valid : valid pt24 := by
  unfold valid good
  decide +kernel

private def pt25 : Pt :=
  ⟨0, 1, 1, 144, (-432), (-756), (-6594), 12, 0x377d7a711a15a98d8788695f81c62a9b631665600000000000000000000000000000000000000000, 0x7862f975e3dee0a6bf1898f09100000000000000000000000000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt25_valid : valid pt25 := by
  unfold valid good
  decide +kernel

private def pt26 : Pt :=
  ⟨0, 2, 1, 562500, 675000, (-1039500), 2679810, 750, 0x866ee98d44b834315ef74c6e3b051e2fd8628c0cda2fe30ed00c3726213178f2cfed84054a1eeb7fedd8a35dd80fe9f6d2cda230e72b15448b6f800000000000000, 0x2f07e467f0a427dfff01bc4956090adea908a5d49a0589bbd934865b5400164f244c074493f5c8be414d71076d6d8a6178000000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt26_valid : valid pt26 := by
  unfold valid good
  decide +kernel

private def pt27 : Pt :=
  ⟨0, 3, 1, 2250000, (-450000), (-220500), 437010, 1500, 0x3d00ca17adc27320547924c62dc3ec27dc4dff02f65f45e50e59af73fb2fea28f8f9f922601d9054f1f0bab9640e3a490710000000000000000000000000, 0x113de83f3e4e9c740606dd0bb3dc770242a474b1aa4e21981523f8b406dd7b9fb3162554d87bb9600000000000000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt27_valid : valid pt27 := by
  unfold valid good
  decide +kernel

private def pt28 : Pt :=
  ⟨1, (-3), 1, 11390625, 3037500, 3756375, 877380, 3375, 0x2be4982a62d773dd098deecc63eb8ebcc268e4780fe768f11a66beb781045a8a24d9c7332903265955468741b2a27b1c8e4eb15b0f8dbd2c4000, 0x6adbfd22349183e3fbfa3f6171690683cbe7fbe230b36756d3e7ef142115bfc76193009078cd8f4ad7ced019463b3400⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt28_valid : valid pt28 := by
  unfold valid good
  decide +kernel

private def pt29 : Pt :=
  ⟨1, (-2), 1, 140625, (-225000), 330750, (-1330980), 375, 0x1015b5493e50c55b0645f132411128c4829690bd47f61eede548a5c314bb223dcda5e9309057cb8e65caf93be1e1c05e415cb8000, 0x1cbc8314128304c15f60c5be2bc4c65919bcc27d712ce2a8233bf3d6b61bce0a2a7a3e381378dfa00⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt29_valid : valid pt29 := by
  unfold valid good
  decide +kernel

private def pt30 : Pt :=
  ⟨1, (-1), 1, 9, 36, 105, 1120, 3, 0x3e5b23670191ea916a70b1f8004ed9240b0e00000, 0x269135247add09f1d1b1de189173d0000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt30_valid : valid pt30 := by
  unfold valid good
  decide +kernel

private def pt31 : Pt :=
  ⟨1, 0, 1, 729, (-3888), (-2268), (-145992), 27, 0xabb51cad4c75e7a65e4be59b0221dcc3cbd031c9cad18d3975c55931a295dd4e4f240929059dd804000, 0x117703c7d50dc2b3799a482c4e8e212006675acd4b8fdb1ddaaa216000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt31_valid : valid pt31 := by
  unfold valid good
  decide +kernel

private def pt32 : Pt :=
  ⟨1, 1, 1, 9, 36, (-63), 924, 3, 0x1d7f197c47dd9849b6344573ced2b2a5f53b2f53c00000, 0xa94b2ecdc8716bea7cba97124be8000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt32_valid : valid pt32 := by
  unfold valid good
  decide +kernel

private def pt33 : Pt :=
  ⟨1, 2, 1, 140625, (-225000), (-593250), (-2408980), 375, 0x9642066882e74f86f42fbb814ae75a650605a0b8e0d5860711b6ac1f3fb180a745737854359b049cb3f7aed2d6b17a63fc3a3653eca383bd7618d40806caf01c000, 0x37b0746aa91d11a7cd104a9c7027aa3a7edc41a79a33c23159c7feb0185b1b356b1c23b32558c0daf7b8cb655f1ddde401df585d7f9085dc00⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt33_valid : valid pt33 := by
  unfold valid good
  decide +kernel

private def pt34 : Pt :=
  ⟨1, 3, 1, 11390625, 3037500, (-212625), (-3753120), 3375, 0x47214571239d46920bc6d50c8c9c29bd268797525ecbd088a454807c03dc280934d84c7ca2197aa898b26ad6006145f0d30e911602e9b86f1df22fa85a04d10000, 0x6c8248eed7a9033a2d5b82557f711b0ce489b98ffb834251b4b35999087932e25e00⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt34_valid : valid pt34 := by
  unfold valid good
  decide +kernel

private def pt35 : Pt :=
  ⟨2, (-3), 1, 72900, (-48600), 17010, 12999, 270, 0xdd6ab9fba93fb1d4e2439214e42b529b0c13dcc8a552a64e5cc03d920d78d3e923590b82f1800000000000, 0x118e129b5f023c785c48fffa04fb27f2e079e7f33680f122823113c57ca70232c0000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt35_valid : valid pt35 := by
  unfold valid good
  decide +kernel

private def pt36 : Pt :=
  ⟨2, (-2), 1, 900, 3600, 23100, 259210, 30, 0x99cbc4d8682130cc5a4762b184a021578f1764e88c2f2355f400ba0000000000000, 0xa8a5607963c3d20ca0d1a29d0bffe72e4885e784879d0da000000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt36_valid : valid pt36 := by
  unfold valid good
  decide +kernel

private def pt37 : Pt :=
  ⟨2, (-1), 1, 36, (-360), 1638, (-60963), 6, 0x3cc1db6c1a4fb49ac78376f7b0fde30000000000000000000, 0x1075881b1e2778b6cc205ce8e3d30000000000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt37_valid : valid pt37 := by
  unfold valid good
  decide +kernel

private def pt38 : Pt :=
  ⟨2, 0, 1, 729, 9720, 12474, 2348031, 27, 0x10d30b0e8000db929f255b1f8d19981a87f52617501f3ca410db1a0aaeb2ae500, 0x1bc160f2c5987778d8e903edcc2829f9de6a8af84eebdd73f51391c2000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt38_valid : valid pt38 := by
  unfold valid good
  decide +kernel

private def pt39 : Pt :=
  ⟨2, 1, 1, 36, (-360), (-2562), (-71743), 6, 0x28758af8905b68a59a78fdabcd00000000000000000, 0x2013002ac7ba0d1d2a125f000000000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt39_valid : valid pt39 := by
  unfold valid good
  decide +kernel

private def pt40 : Pt :=
  ⟨2, 2, 1, 900, 3600, (-13860), 164346, 30, 0x20a9fafdc3ec2ad420577e597e6d1a459958a9dbbcdd5d71e784000000000000, 0x2ea9afb3aa2ccf782e33d9122252b7d1243584f0c4a9f3350198000000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt40_valid : valid pt40 := by
  unfold valid good
  decide +kernel

private def pt41 : Pt :=
  ⟨2, 3, 1, 72900, (-48600), (-141750), (-394485), 270, 0x304131143f8bf6e2f8fe677f4ba3fcc4128a2caa933331165cca64d1ec38e1238862f3000000000000, 0x4b8e6170e719e74fc178922304e01427ee8deeb009248cd87cc2000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt41_valid : valid pt41 := by
  unfold valid good
  decide +kernel

private def pt42 : Pt :=
  ⟨3, (-3), 1, 225, 900, 11025, 185640, 15, 0x26e2bd15b87aace426808a39c744ee839e2c99734e8da00181540000, 0x27f03f6b75748bf50ba17e20779e95db3b00⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt42_valid : valid pt42 := by
  unfold valid good
  decide +kernel

private def pt43 : Pt :=
  ⟨3, (-2), 1, 225, (-5400), 153090, (-10712604), 15, 0x39c6a943fc1c2b815574c22cabef5b083b4d23f1fc004cd909512b4000, 0x44fcc75a33210e8b8964c6645ec3b248314628600⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt43_valid : valid pt43 := by
  unfold valid good
  decide +kernel

private def pt44 : Pt :=
  ⟨3, (-1), 1, 9, 540, 20223, 3684828, 3, 0xabcdd432debaeab15a5800, 0x3975731930b8c92a600⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt44_valid : valid pt44 := by
  unfold valid good
  decide +kernel

private def pt45 : Pt :=
  ⟨3, 0, 1, 9, (-720), (-1764), (-6273624), 3, 0x790089bfa2bb60d8461c19a8eef92000, 0xd8804120c427d884dbfc014000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt45_valid : valid pt45 := by
  unfold valid good
  decide +kernel

private def pt46 : Pt :=
  ⟨3, 1, 1, 9, 540, (-17577), 3499608, 3, 0x74078becab22e1cb242064f9058f85100000, 0x3de0f21b20c70006400⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt46_valid : valid pt46 := by
  unfold valid good
  decide +kernel

private def pt47 : Pt :=
  ⟨3, 2, 1, 225, (-5400), (-179550), (-12342540), 15, 0x6543583b4f07f47d91b100c6aa46ecaa1651fc52cd2a0166f8bca7b11cc7c8000, 0xde50510528cdbf0f05bdef12b9d9c029536b00⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt47_valid : valid pt47 := by
  unfold valid good
  decide +kernel

private def pt48 : Pt :=
  ⟨3, 3, 1, 225, 900, (-6615), 99204, 15, 0x2bcf6a2a4e9a810991281e533d004e87e8958b279df032dab5111980c567cf075d2bc8000000, 0x15ee0a0f7f6a9cd96ef609f60087f84f4def6330ebb1ed24b424b83912506f849aa65b53e8000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt48_valid : valid pt48 := by
  unfold valid good
  decide +kernel

private def pt49 : Pt :=
  ⟨16, 19, 3, 0x3c43267e50ed195f8db972016d46f993261c74f22f1fca1b0, 0x4be32fcc5da4cbaed8dac9220246e91038ee34704ed7dca70, (-85894379125740399357601140328908724437490758488859249300), 0x598530136d30066a6ce0d1629ab3f81d8cf612f428825a, 0x35c86642ff22a879fa2addc24, 0x22879330ac1965467cca1a5e7ea65175220ac48503d0a5b5dc1bfef93d143e4efb3f74c714bb887f05c7398b149ae99f96ce8d1f80b060f82cb5e5b777fa5b503092d17a642bca7f03e889261244657b3dfc80447a0000, 0x2493bf466a0c8cacf8e9f754082757eb923a8ec28ededff4684a61f4279dd41ca54b9550e45f64887f6adf6a6e0b0b2a4ed184f834c2e3b3b0c13354240f0ec49dc8df24173bb989dec180a2cb4d4d52b5f2dbd81a21ae40da992915c063833cb3852d15d1067836f0e580b1e7000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt49_valid : valid pt49 := by
  unfold valid good
  decide +kernel

private def pt50 : Pt :=
  ⟨(-16), (-19), 3, 0x3c43267e50ed195f8db972016d46f993261c74f22f1fca1b0, 0x4be32fcc5da4cbaed8dac9220246e91038ee34704ed7dca70, 0x380c7771f61139eedb734f4baecd04a3e1bacca7d2a8a94, 0x598530136d30066a6ce0d1629ab3f81d8cf612f428825a, 0x35c86642ff22a879fa2addc24, 0x741192f1faac545a81c5f5674465443028e3f3ce79ebd61e977fb9719cf91b06e2d7fb645d27bd5a29a9bf5a3ac45170f76649cbab80ecdd68b9f0e84fed91a5128ebd7d58fb0d3050c9fa8ad9d7a29eb0b1cc7deacfaba1be5ea6457f375479280000, 0x2493bf466a0c8cacf8e9f754082757eb923a8ec28ededff4684a61f4279dd41ca54b9550e45f64887f6adf6a6e0b0b2a4ed184f834c2e3b3b0c13354240f0ec49dc8df24173bb989dec180a2cb4d4d52b5f2dbd81a21ae40da992915c063833cb3852d15d1067836f0e580b1e7000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt50_valid : valid pt50 := by
  unfold valid good
  decide +kernel

private def pt51 : Pt :=
  ⟨(-8), 13, 5, 0x291c1f69352cc98db9ba3fc50, 0x21255a91481a1e4e5b4a88d0, (-243704488780071040209248722500), 0x1702711fcd5e2772ddb3b04e, 0x395913ced1794, 0xe5bccc1fe7bc301cdd5198dcfb163ca2665c31eb18057e864681c664b70bff5d3603bd1434a49b57f6e003868ff3e1900a09474a89eb514d6144fa36a47d366667e8348ef32b0acb69aa239e165655448a9cca9805e92e8ba763c1bbcef0ad060ff087d55e5e2f31c2b258cf52f62aa5fdc3d6fb719ab36d1d3725c77d781c00000000000, 0x359d040184046c8bab3ba51480c715213bfdcd97ce162c0e75f9013dfc5f93b00ee5746d32b9cfb921550b2e81bc7e82acbdee800c45859918be51c3180014ba3fcfc2f8b61f01d8e7c75fcf82f61af0bd52ee79778db0373e06624a9ede8eba4dae4f6671d65ee39fc76acc2f20000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt51_valid : valid pt51 := by
  unfold valid good
  decide +kernel

private def pt52 : Pt :=
  ⟨8, (-13), 5, 0x291c1f69352cc98db9ba3fc50, 0x21255a91481a1e4e5b4a88d0, 0x31373a0d8fdb9968f02ba1e44, 0x1702711fcd5e2772ddb3b04e, 0x395913ced1794, 0xe5bccc1fe7bc301cdd5198dcfb163ca2665c31eb18057e864681c664b70bff5d3603bd1434a49b57f6e003868ff3e1900a09474a89eb514d6144fa36a47d366667e8348ef32b0acb69aa239e165655448a9cca9805e92e8ba763c1bbcef0ad060ff087d55e5e2f31c2b258cf52f62aa5fdc3d6fb719ab36d1d3725c77d781c00000000000, 0x359d040184046c8bab3ba51480c715213bfdcd97ce162c0e75f9013dfc5f93b00ee5746d32b9cfb921550b2e81bc7e82acbdee800c45859918be51c3180014ba3fcfc2f8b61f01d8e7c75fcf82f61af0bd52ee79778db0373e06624a9ede8eba4dae4f6671d65ee39fc76acc2f20000000000⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private lemma pt52_valid : valid pt52 := by
  unfold valid good
  decide +kernel

private lemma splitGrid {p : ℕ} [Fact p.Prime] (z : ZMod p)
    (h : z*(z^2-1)*(z^2-4)*(z^2-9) = 0) :
    z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
  have hh : (z-(-3))*((z-(-2))*((z-(-1))*(z*((z-1)*((z-2)*(z-3)))))) = 0 := by
    rw [← h]
    ring
  simpa only [mul_eq_zero, sub_eq_zero] using hh


end OMA.SevenLow

open OMA.SevenLow

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro X Y gap le p hp large L x y hit exclude
  let _ : Fact p.Prime := ⟨hp⟩
  have ok : safe (ZMod p) := smallUnits large exclude
  change Witness X Y p
  rcases hit with ⟨hX,hY⟩ | hit
  · have ux := splitGrid x hX
    have uy := splitGrid y hY
    rcases ux with hx | hx | hx | hx | hx | hx | hx
    · rcases uy with hy | hy | hy | hy | hy | hy | hy
      · apply rational gap le ok pt0 pt0_valid
        · norm_num [pt0]
          exact hx
        · norm_num [pt0]
          exact hy
      · apply rational gap le ok pt1 pt1_valid
        · norm_num [pt1]
          exact hx
        · norm_num [pt1]
          exact hy
      · apply rational gap le ok pt2 pt2_valid
        · norm_num [pt2]
          exact hx
        · norm_num [pt2]
          exact hy
      · apply rational gap le ok pt3 pt3_valid
        · norm_num [pt3]
          exact hx
        · norm_num [pt3]
          exact hy
      · apply rational gap le ok pt4 pt4_valid
        · norm_num [pt4]
          exact hx
        · norm_num [pt4]
          exact hy
      · apply rational gap le ok pt5 pt5_valid
        · norm_num [pt5]
          exact hx
        · norm_num [pt5]
          exact hy
      · apply rational gap le ok pt6 pt6_valid
        · norm_num [pt6]
          exact hx
        · norm_num [pt6]
          exact hy
    · rcases uy with hy | hy | hy | hy | hy | hy | hy
      · apply rational gap le ok pt7 pt7_valid
        · norm_num [pt7]
          exact hx
        · norm_num [pt7]
          exact hy
      · apply rational gap le ok pt8 pt8_valid
        · norm_num [pt8]
          exact hx
        · norm_num [pt8]
          exact hy
      · apply rational gap le ok pt9 pt9_valid
        · norm_num [pt9]
          exact hx
        · norm_num [pt9]
          exact hy
      · apply rational gap le ok pt10 pt10_valid
        · norm_num [pt10]
          exact hx
        · norm_num [pt10]
          exact hy
      · apply rational gap le ok pt11 pt11_valid
        · norm_num [pt11]
          exact hx
        · norm_num [pt11]
          exact hy
      · apply rational gap le ok pt12 pt12_valid
        · norm_num [pt12]
          exact hx
        · norm_num [pt12]
          exact hy
      · apply rational gap le ok pt13 pt13_valid
        · norm_num [pt13]
          exact hx
        · norm_num [pt13]
          exact hy
    · rcases uy with hy | hy | hy | hy | hy | hy | hy
      · apply rational gap le ok pt14 pt14_valid
        · norm_num [pt14]
          exact hx
        · norm_num [pt14]
          exact hy
      · apply rational gap le ok pt15 pt15_valid
        · norm_num [pt15]
          exact hx
        · norm_num [pt15]
          exact hy
      · apply rational gap le ok pt16 pt16_valid
        · norm_num [pt16]
          exact hx
        · norm_num [pt16]
          exact hy
      · apply rational gap le ok pt17 pt17_valid
        · norm_num [pt17]
          exact hx
        · norm_num [pt17]
          exact hy
      · apply rational gap le ok pt18 pt18_valid
        · norm_num [pt18]
          exact hx
        · norm_num [pt18]
          exact hy
      · apply rational gap le ok pt19 pt19_valid
        · norm_num [pt19]
          exact hx
        · norm_num [pt19]
          exact hy
      · apply rational gap le ok pt20 pt20_valid
        · norm_num [pt20]
          exact hx
        · norm_num [pt20]
          exact hy
    · rcases uy with hy | hy | hy | hy | hy | hy | hy
      · apply rational gap le ok pt21 pt21_valid
        · norm_num [pt21]
          exact hx
        · norm_num [pt21]
          exact hy
      · apply rational gap le ok pt22 pt22_valid
        · norm_num [pt22]
          exact hx
        · norm_num [pt22]
          exact hy
      · apply rational gap le ok pt23 pt23_valid
        · norm_num [pt23]
          exact hx
        · norm_num [pt23]
          exact hy
      · apply rational gap le ok pt24 pt24_valid
        · norm_num [pt24]
          exact hx
        · norm_num [pt24]
          exact hy
      · apply rational gap le ok pt25 pt25_valid
        · norm_num [pt25]
          exact hx
        · norm_num [pt25]
          exact hy
      · apply rational gap le ok pt26 pt26_valid
        · norm_num [pt26]
          exact hx
        · norm_num [pt26]
          exact hy
      · apply rational gap le ok pt27 pt27_valid
        · norm_num [pt27]
          exact hx
        · norm_num [pt27]
          exact hy
    · rcases uy with hy | hy | hy | hy | hy | hy | hy
      · apply rational gap le ok pt28 pt28_valid
        · norm_num [pt28]
          exact hx
        · norm_num [pt28]
          exact hy
      · apply rational gap le ok pt29 pt29_valid
        · norm_num [pt29]
          exact hx
        · norm_num [pt29]
          exact hy
      · apply rational gap le ok pt30 pt30_valid
        · norm_num [pt30]
          exact hx
        · norm_num [pt30]
          exact hy
      · apply rational gap le ok pt31 pt31_valid
        · norm_num [pt31]
          exact hx
        · norm_num [pt31]
          exact hy
      · apply rational gap le ok pt32 pt32_valid
        · norm_num [pt32]
          exact hx
        · norm_num [pt32]
          exact hy
      · apply rational gap le ok pt33 pt33_valid
        · norm_num [pt33]
          exact hx
        · norm_num [pt33]
          exact hy
      · apply rational gap le ok pt34 pt34_valid
        · norm_num [pt34]
          exact hx
        · norm_num [pt34]
          exact hy
    · rcases uy with hy | hy | hy | hy | hy | hy | hy
      · apply rational gap le ok pt35 pt35_valid
        · norm_num [pt35]
          exact hx
        · norm_num [pt35]
          exact hy
      · apply rational gap le ok pt36 pt36_valid
        · norm_num [pt36]
          exact hx
        · norm_num [pt36]
          exact hy
      · apply rational gap le ok pt37 pt37_valid
        · norm_num [pt37]
          exact hx
        · norm_num [pt37]
          exact hy
      · apply rational gap le ok pt38 pt38_valid
        · norm_num [pt38]
          exact hx
        · norm_num [pt38]
          exact hy
      · apply rational gap le ok pt39 pt39_valid
        · norm_num [pt39]
          exact hx
        · norm_num [pt39]
          exact hy
      · apply rational gap le ok pt40 pt40_valid
        · norm_num [pt40]
          exact hx
        · norm_num [pt40]
          exact hy
      · apply rational gap le ok pt41 pt41_valid
        · norm_num [pt41]
          exact hx
        · norm_num [pt41]
          exact hy
    · rcases uy with hy | hy | hy | hy | hy | hy | hy
      · apply rational gap le ok pt42 pt42_valid
        · norm_num [pt42]
          exact hx
        · norm_num [pt42]
          exact hy
      · apply rational gap le ok pt43 pt43_valid
        · norm_num [pt43]
          exact hx
        · norm_num [pt43]
          exact hy
      · apply rational gap le ok pt44 pt44_valid
        · norm_num [pt44]
          exact hx
        · norm_num [pt44]
          exact hy
      · apply rational gap le ok pt45 pt45_valid
        · norm_num [pt45]
          exact hx
        · norm_num [pt45]
          exact hy
      · apply rational gap le ok pt46 pt46_valid
        · norm_num [pt46]
          exact hx
        · norm_num [pt46]
          exact hy
      · apply rational gap le ok pt47 pt47_valid
        · norm_num [pt47]
          exact hx
        · norm_num [pt47]
          exact hy
      · apply rational gap le ok pt48 pt48_valid
        · norm_num [pt48]
          exact hx
        · norm_num [pt48]
          exact hy
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hit
    rcases hit with ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ |
      ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ |
      ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩
    · apply rational gap le ok pt49 pt49_valid
      · norm_num [pt49]
        linear_combination -q
      · norm_num [pt49]
        linear_combination -h
    · apply rational gap le ok pt50 pt50_valid
      · norm_num [pt50]
        linear_combination -q
      · norm_num [pt50]
        linear_combination -h
    · apply rational gap le ok pt51 pt51_valid
      · norm_num [pt51]
        linear_combination -q
      · norm_num [pt51]
        linear_combination -h
    · apply rational gap le ok pt52 pt52_valid
      · norm_num [pt52]
        linear_combination -q
      · norm_num [pt52]
        linear_combination -h
    · exact liftQ4 gap le ok q.symm h.symm
    · exact liftQ5 gap le ok q.symm h.symm
    · exact liftQ6 gap le ok q.symm h.symm
    · exact liftQ7 gap le ok q.symm h.symm
    · exact liftQ8 gap le ok q.symm h.symm
    · exact liftQ9 gap le ok q.symm h.symm
    · exact liftQ10 gap le ok q.symm h.symm
    · exact liftQ11 gap le ok q.symm h.symm
