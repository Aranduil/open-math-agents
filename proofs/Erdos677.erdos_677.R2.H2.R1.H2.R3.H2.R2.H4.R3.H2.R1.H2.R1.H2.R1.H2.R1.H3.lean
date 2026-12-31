import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Integral fourth-order lifts at the ten cubic intersections

For each cubic the line has the form ±(dY−t), with d = 1 or 2 and t
affine in X. Take R to be the absolute value of the residual at (d,t).
The four linear factors are nonzero for X ≥ 11 and the cubic has no
integer root. Two homogeneous Newton steps therefore suffice.

Integer polynomial identities certify that the derivative and the other
47 forms are units at the given prime. Only the selected line has order
one. Each of the two products reduces to its neighbors in the triangular
bit table. A polynomial square identity modulo the cubic handles that
product, including an extra factor d for an odd number of neighbors.
-/

namespace OMA.SevenCubic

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

end OMA.SevenCubic

namespace OMA.SevenCubic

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

end OMA.SevenCubic

open Finset
namespace OMA.SevenCubic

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

-- Cubic intersection on form 29.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row29 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 33*x^3 - 46*x^2 - 17*x - 6 = 0) : regular x 1 (-2*x + 1) 29 := by
  have curve : (-2*x + 1)*((-2*x + 1)^2-1^2)*((-2*x + 1)^2-4*1^2)*((-2*x + 1)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-4*x^4 + 8*x^3 + 4*x^2 - 8*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((-2*x + 1))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (22491000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 22491000 3 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-414051*x^2 + 627124*x + 157086) * hz + (-5269740*x^3 + 3270750*x^2 + 5122740*x - 3748500) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((-2*x + 1) - 1)*((-2*x + 1) + 1)*((-2*x + 1) - (1*x))*((1*x) + (-2*x + 1))*((1*x) - 2*1)*((1*x) + 2*1)*((-2*x + 1) - 2*1)*((-2*x + 1) + 2*1) ≠ 0 := by
    have nc : (1600300800 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 1600300800 8 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-93088281*x^2 + 121502360*x + 26334789) * hz + (135401136*x^7 - 439326848*x^6 - 93396548*x^5 + 1699839420*x^4 - 1926348196*x^3 + 301075748*x^2 + 545019288*x - 266716800) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((-2*x + 1) - (1*x) - 1)*((-2*x + 1) + 1 - (1*x))*((1*x) + (-2*x + 1) - 1)*((1*x) + (-2*x + 1) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((-2*x + 1) - 3*1)*((-2*x + 1) - (1*x) - 2*1) ≠ 0 := by
    have nc : (3886444800 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 3886444800 8 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (258085641*x^2 - 375411404*x - 129885121) * hz + (-422321958*x^7 + 588714300*x^6 + 4595148996*x^5 - 5783944704*x^4 - 7351952286*x^3 + 4441957956*x^2 + 1835265600*x - 647740800) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((-2*x + 1) + 2*1 - (1*x))*((1*x) + (-2*x + 1) - 2*1)*((1*x) + (-2*x + 1) + 2*1)*(2*(1*x) + (-2*x + 1))*(4*(1*x) - (-2*x + 1))*(2*(1*x) + (-2*x + 1) + 1)*(2*(-2*x + 1) - (1*x) - 1)*(2*(-2*x + 1) + 1 - (1*x)) ≠ 0 := by
    have nc : (45008442218880 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 45008442218880 7 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-167263583091*x^2 + 274632445849*x + 37967946866) * hz + (-4561734084300*x^5 + 19226073485490*x^4 - 14047684928256*x^3 - 13022439651924*x^2 + 18315246187596*x - 7159695514686) * q
  obtain ⟨u24,n32⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(1*x) + 1 - (-2*x + 1))*(2*(1*x) - (-2*x + 1) - 1)*((1*x) + (-2*x + 1) - 3*1)*((1*x) + (-2*x + 1) + 3*1)*((-2*x + 1) - (1*x) - 3*1)*(2*(1*x) + (-2*x + 1) - 3*1)*(2*(1*x) + (-2*x + 1) + 3*1)*(2*(-2*x + 1) - (1*x) - 3*1) ≠ 0 := by
    have nc : (57620312064000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 57620312064000 15 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (111851557257*x^2 - 223146518468*x + 48622784223) * hz + (6507726967680*x^5 - 14540980560704*x^4 - 51668603902528*x^3 + 18710730360704*x^2 + 18911303300608*x - 9603385344000) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  have n33 := u32
  have u40 : (2*(-2*x + 1) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (-2*x + 1))*(4*(1*x) + 9*1 - (-2*x + 1))*(4*(1*x) - (-2*x + 1) - 9*1)*(2*(-2*x + 1) - (1*x))*(2*(1*x) + 2*1 - (-2*x + 1))*(2*(1*x) - (-2*x + 1) - 2*1)*(7*(-2*x + 1)^6-70*1^2*(-2*x + 1)^4+147*1^4*(-2*x + 1)^2-36*1^6) ≠ 0 := by
    have nc : (4514477676538349495808000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 4514477676538349495808000 12 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (5329857655832685195*x^2 - 8922041813473350476*x - 1169234937447440667) * hz + (-4167754873855493179392000*x^12 + 20894487626884620082790400*x^11 - 24539184219437135258608640*x^10 - 35026371718268908060894720*x^9 + 91607254195813858469873920*x^8 - 26611694373070663232046720*x^7 - 68169011622404732548769280*x^6 + 49916924449398376034363520*x^5 + 9979788618198843451195520*x^4 - 17681032762156395187141760*x^3 + 2506414120801308348375680*x^2 + 1962089968102406898506880*x - 797311567687706637580800) * q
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
    fun _ => n25, fun _ => n26, fun _ => n27, fun _ => n28, fun ne => (ne rfl).elim,
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 29 maskA = [1,2,5,6,8,10,12,15,20,31,40,44] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((3:K)*1) * (((5:K)*1) * (((-2*x + 1)) * (((1*x) - 1) * (((-2*x + 1) - 1) * (((-2*x + 1) - (1*x)) * (((1*x) - 2*1) * (((-2*x + 1) + 2*1) * (((1*x) - 3*1) * ((2*(-2*x + 1) - (1*x) - 1) * ((2*(-2*x + 1) - (1*x) - 3*1) * ((4*(1*x) - (-2*x + 1) - 9*1) * (1))))))))))))) = w^2
    have nc : (3993 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 3993 3 (by decide +kernel)
    refine divideSquare 3993 _ (946400*x^2 - 1174040*x - 644280) nc ?_
    linear_combination (-26090262000*x^7 + 224534376000*x^6 - 750992020020*x^5 + 1256829753960*x^4 - 1120483787280*x^3 + 506036114840*x^2 - 41769291500*x - 69182786400) * q
  · unfold sqTest
    rw [show adj 29 maskB = [0,1,6,12,13,14,15,17,23,40] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((2:K)*1) * (((3:K)*1) * (((1*x) - 1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((-2*x + 1) - 2*1) * (((-2*x + 1) + 2*1) * (((-2*x + 1) + 1 - (1*x)) * (((-2*x + 1) - (1*x) - 2*1) * ((2*(-2*x + 1) - (1*x) - 3*1) * (1))))))))))) = w^2
    have nc : (121 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 121 2 (by decide +kernel)
    refine divideSquare 121 _ (1974*x^2 - 1470*x + 1764) nc ?_
    linear_combination (479160*x^5 - 354288*x^4 - 2054514*x^3 + 1728522*x^2 + 928236*x - 870000) * q

-- Cubic intersection on form 30.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row30 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 33*x^3 + 46*x^2 - 17*x + 6 = 0) : regular x 1 (-2*x - 1) 30 := by
  have curve : (-2*x - 1)*((-2*x - 1)^2-1^2)*((-2*x - 1)^2-4*1^2)*((-2*x - 1)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-4*x^4 - 8*x^3 + 4*x^2 + 8*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((-2*x - 1))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (22491000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 22491000 3 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-414051*x^2 - 627124*x + 157086) * hz + (-5269740*x^3 - 3270750*x^2 + 5122740*x + 3748500) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((-2*x - 1) - 1)*((-2*x - 1) + 1)*((-2*x - 1) - (1*x))*((1*x) + (-2*x - 1))*((1*x) - 2*1)*((1*x) + 2*1)*((-2*x - 1) - 2*1)*((-2*x - 1) + 2*1) ≠ 0 := by
    have nc : (1600300800 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 1600300800 8 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-93088281*x^2 - 121502360*x + 26334789) * hz + (135401136*x^7 + 439326848*x^6 - 93396548*x^5 - 1699839420*x^4 - 1926348196*x^3 - 301075748*x^2 + 545019288*x + 266716800) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((-2*x - 1) - (1*x) - 1)*((-2*x - 1) + 1 - (1*x))*((1*x) + (-2*x - 1) - 1)*((1*x) + (-2*x - 1) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((-2*x - 1) - 3*1)*((-2*x - 1) - (1*x) - 2*1) ≠ 0 := by
    have nc : (5486745600 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5486745600 11 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-18792147*x^2 + 36446740*x + 12163483) * hz + (30750786*x^7 + 71749602*x^6 - 370286010*x^5 - 985704570*x^4 + 554198184*x^3 + 2957533128*x^2 + 2590963200*x + 914457600) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((-2*x - 1) + 2*1 - (1*x))*((1*x) + (-2*x - 1) - 2*1)*((1*x) + (-2*x - 1) + 2*1)*(2*(1*x) + (-2*x - 1))*(4*(1*x) - (-2*x - 1))*(2*(1*x) + (-2*x - 1) - 1)*(2*(-2*x - 1) - (1*x) - 1)*(2*(-2*x - 1) + 1 - (1*x)) ≠ 0 := by
    have nc : (75014070364800 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 75014070364800 7 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (514998848991*x^2 + 541642247609*x - 622806000226) * hz + (14045423154300*x^5 + 32179873632090*x^4 - 41020103026864*x^3 - 29674597466452*x^2 + 14938624740404*x + 10633927060122) * q
  obtain ⟨u24,n32⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(1*x) + 1 - (-2*x - 1))*(2*(1*x) - (-2*x - 1) - 1)*((1*x) + (-2*x - 1) - 3*1)*((1*x) + (-2*x - 1) + 3*1)*((-2*x - 1) - (1*x) - 3*1)*(2*(1*x) + (-2*x - 1) - 3*1)*(2*(1*x) + (-2*x - 1) + 3*1)*(2*(-2*x - 1) - (1*x) - 3*1) ≠ 0 := by
    have nc : (22836038400000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 22836038400000 11 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-5987566563*x^2 - 10928102212*x + 1275222243) * hz + (-348367509120*x^5 - 1833989955520*x^4 - 679972509760*x^3 + 6241283441920*x^2 + 8607305505280*x + 3806006400000) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  have n33 := u32
  have u40 : (2*(-2*x - 1) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (-2*x - 1))*(4*(1*x) + 9*1 - (-2*x - 1))*(4*(1*x) - (-2*x - 1) - 9*1)*(2*(-2*x - 1) - (1*x))*(2*(1*x) + 2*1 - (-2*x - 1))*(2*(1*x) - (-2*x - 1) - 2*1)*(7*(-2*x - 1)^6-70*1^2*(-2*x - 1)^4+147*1^4*(-2*x - 1)^2-36*1^6) ≠ 0 := by
    have nc : (88483762460151650117836800 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 88483762460151650117836800 13 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-138635378977892774307*x^2 - 197997634872626777350*x + 88356301865444724033) * hz + (108407825074203862498099200*x^12 + 549365732114334646975242240*x^11 + 675317659778375850242642944*x^10 - 839302355460711180884314112*x^9 - 2383180711047874047800306432*x^8 - 859372388230910912749101312*x^7 + 1589557368146177070580562688*x^6 + 1298806889347176089040264192*x^5 - 141057498534166942066504192*x^4 - 387827462933403457279530496*x^3 - 61124457684654923590256128*x^2 + 39896335145027756016968448*x + 16104446540011839314119680) * q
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
    fun ne => (ne rfl).elim, fun _ => n31, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 30 maskA = [1,2,4,8,10,12,13,15,20,32,41,43] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((3:K)*1) * (((5:K)*1) * (((1*x)) * (((-2*x - 1) - 1) * (((-2*x - 1) - (1*x)) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((-2*x - 1) + 2*1) * (((1*x) - 3*1) * ((2*(-2*x - 1) + 1 - (1*x)) * ((2*(-2*x - 1) + 3*1 - (1*x)) * ((4*(1*x) + 9*1 - (-2*x - 1)) * (1))))))))))))) = w^2
    have nc : (3993 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 3993 3 (by decide +kernel)
    refine divideSquare 3993 _ (1000720*x^2 + 866320*x - 139440) nc ?_
    linear_combination (13045131000*x^7 - 24706687500*x^6 - 95611107240*x^5 + 93796659000*x^4 + 190856317080*x^3 + 14442024340*x^2 - 21518465000*x + 3240585600) * q
  · unfold sqTest
    rw [show adj 30 maskB = [0,1,7,12,13,14,15,16,24,41] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((2:K)*1) * (((3:K)*1) * (((1*x) + 1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((-2*x - 1) - 2*1) * (((-2*x - 1) + 2*1) * (((-2*x - 1) - (1*x) - 1) * (((-2*x - 1) + 2*1 - (1*x)) * ((2*(-2*x - 1) + 3*1 - (1*x)) * (1))))))))))) = w^2
    have nc : (121 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 121 2 (by decide +kernel)
    refine divideSquare 121 _ (1974*x^2 + 1470*x + 1764) nc ?_
    linear_combination (479160*x^5 + 354288*x^4 - 2054514*x^3 - 1728522*x^2 + 928236*x + 870000) * q

-- Cubic intersection on form 31.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row31 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 73*x^3 - x^2 - 289*x + 25 = 0) : regular x 2 (x + 1) 31 := by
  have curve : (x + 1)*((x + 1)^2-2^2)*((x + 1)^2-4*2^2)*((x + 1)^2-9*2^2) =
      (2:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-7*x^4 + 70*x^2 - 63) * q
  have u0 : ((2:K)*2)*((3:K)*2)*((5:K)*2)*((7:K)*2)*((2*x))*((x + 1))*((2*x) - 2)*((2*x) + 2) ≠ 0 := by
    have nc : (1548288000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 1548288000 16 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (158045*x^2 + 10172*x - 618481) * hz + (-58195200*x^3 - 62737920*x^2 + 50937600*x + 61931520) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((x + 1) - 2)*((x + 1) + 2)*((x + 1) - (2*x))*((2*x) + (x + 1))*((2*x) - 2*2)*((2*x) + 2*2)*((x + 1) - 2*2)*((x + 1) + 2*2) ≠ 0 := by
    have nc : (263208960000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 263208960000 17 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-236874926*x^2 - 162426521*x - 326962025) * hz + (-38938344*x^7 - 157028132*x^6 + 518652968*x^5 + 1389780096*x^4 - 1157852032*x^3 + 87334708*x^2 - 3124681344*x + 1111852080) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((x + 1) - (2*x) - 2)*((x + 1) + 2 - (2*x))*((2*x) + (x + 1) - 2)*((2*x) + (x + 1) + 2)*((2*x) - 3*2)*((2*x) + 3*2)*((x + 1) - 3*2)*((x + 1) - (2*x) - 2*2) ≠ 0 := by
    have nc : (3488003024486400 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 3488003024486400 22 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (196207390237*x^2 + 93666931600*x - 846752411165) * hz + (96759808884*x^7 - 275015307972*x^6 - 2708009128716*x^5 + 4644008819484*x^4 + 24905395447740*x^3 - 16737311719404*x^2 - 74284358022180*x - 25088547751020) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((x + 1) + 2*2 - (2*x))*((2*x) + (x + 1) - 2*2)*((2*x) + (x + 1) + 2*2)*(2*(2*x) + (x + 1))*(4*(2*x) - (x + 1))*(2*(2*x) + (x + 1) - 2)*(2*(2*x) + (x + 1) + 2)*(2*(x + 1) + 2 - (2*x)) ≠ 0 := by
    have nc : (182310897136435200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 182310897136435200 23 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (148914721421611*x^2 + 10855287129208*x - 588552054865883) * hz + (64257722257270500*x^6 - 243510797517142200*x^5 - 477724642319992020*x^4 + 380975470028039088*x^3 + 323473904780047548*x^2 - 34525755061094136*x - 13895438089714380) * q
  obtain ⟨u24,n32⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(2*x) + 2 - (x + 1))*(2*(2*x) - (x + 1) - 2)*((2*x) + (x + 1) - 3*2)*((2*x) + (x + 1) + 3*2)*((x + 1) - (2*x) - 3*2)*(2*(2*x) + (x + 1) - 3*2)*(2*(2*x) + (x + 1) + 3*2)*(2*(x + 1) - (2*x) - 3*2) ≠ 0 := by
    have nc : (2115219750912000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 2115219750912000 21 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (6192190617*x^2 + 3568699400*x - 26133836497) * hz + (-687078684900*x^6 - 4115615909760*x^5 + 779158451340*x^4 + 21717084810240*x^3 - 2950419063660*x^2 - 33535209874560*x + 7775310735300) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  have n33 := u32
  have u40 : (2*(x + 1) + 3*2 - (2*x))*(2*(2*x) + 3*2 - (x + 1))*(4*(2*x) + 9*2 - (x + 1))*(4*(2*x) - (x + 1) - 9*2)*(2*(x + 1) - (2*x))*(2*(2*x) + 2*2 - (x + 1))*(2*(2*x) - (x + 1) - 2*2)*(7*(x + 1)^6-70*2^2*(x + 1)^4+147*2^4*(x + 1)^2-36*2^6) ≠ 0 := by
    have nc : (1799320722959499264000000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 1799320722959499264000000 30 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-41309945332309609*x^2 + 57072878864429408*x + 40645684560955937) * hz + (83851266569319296208*x^10 + 448303010127220932768*x^9 - 3068763173566003575984*x^8 - 14144981140466806546560*x^7 + 34451309819096089490592*x^6 + 131098330960622702437824*x^5 - 132849214802228073560544*x^4 - 459317033856689818578048*x^3 + 86311376288217085421712*x^2 + 533108005686315866416800*x + 213761234940818661190800) * q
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
    fun _ => n30, fun ne => (ne rfl).elim, fun _ => n32, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 31 maskA = [0,1,2,4,5,10,14,15,29] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (2 : K)^1 * (((2:K)*2) * (((3:K)*2) * (((5:K)*2) * (((2*x)) * (((x + 1)) * (((x + 1) - (2*x)) * (((x + 1) - 2*2) * (((x + 1) + 2*2) * ((2*(2*x) + (x + 1) - 2) * (1)))))))))) = w^2
    have nc : (73 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 73 1 (by decide +kernel)
    refine divideSquare 73 _ (13920*x^2 - 6720*x + 2400) nc ?_
    linear_combination (350400*x^3 + 635520*x^2 - 1696320*x + 230400) * q
  · unfold sqTest
    rw [show adj 31 maskB = [] by decide +kernel]
    exact ⟨1, by simp⟩

-- Cubic intersection on form 32.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row32 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 73*x^3 + x^2 - 289*x - 25 = 0) : regular x 2 (x - 1) 32 := by
  have curve : (x - 1)*((x - 1)^2-2^2)*((x - 1)^2-4*2^2)*((x - 1)^2-9*2^2) =
      (2:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-7*x^4 + 70*x^2 - 63) * q
  have u0 : ((2:K)*2)*((3:K)*2)*((5:K)*2)*((7:K)*2)*((2*x))*((x - 1))*((2*x) - 2)*((2*x) + 2) ≠ 0 := by
    have nc : (1548288000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 1548288000 16 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (158045*x^2 - 10172*x - 618481) * hz + (-58195200*x^3 + 62737920*x^2 + 50937600*x - 61931520) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((x - 1) - 2)*((x - 1) + 2)*((x - 1) - (2*x))*((2*x) + (x - 1))*((2*x) - 2*2)*((2*x) + 2*2)*((x - 1) - 2*2)*((x - 1) + 2*2) ≠ 0 := by
    have nc : (263208960000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 263208960000 17 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-236874926*x^2 + 162426521*x - 326962025) * hz + (-38938344*x^7 + 157028132*x^6 + 518652968*x^5 - 1389780096*x^4 - 1157852032*x^3 - 87334708*x^2 - 3124681344*x - 1111852080) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((x - 1) - (2*x) - 2)*((x - 1) + 2 - (2*x))*((2*x) + (x - 1) - 2)*((2*x) + (x - 1) + 2)*((2*x) - 3*2)*((2*x) + 3*2)*((x - 1) - 3*2)*((x - 1) - (2*x) - 2*2) ≠ 0 := by
    have nc : (2308237295616000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 2308237295616000 20 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (61810370054*x^2 - 19774212299*x - 243478781425) * hz + (30481826328*x^7 - 30490443156*x^6 - 1557212063616*x^5 - 422759519532*x^4 + 16828199161464*x^3 + 4265430938964*x^2 - 46843788728592*x + 18112483429740) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((x - 1) + 2*2 - (2*x))*((2*x) + (x - 1) - 2*2)*((2*x) + (x - 1) + 2*2)*(2*(2*x) + (x - 1))*(4*(2*x) - (x - 1))*(2*(2*x) + (x - 1) - 2)*(2*(2*x) + (x - 1) + 2)*(2*(x - 1) - (2*x) - 2) ≠ 0 := by
    have nc : (206619016754626560 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 206619016754626560 23 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-268691349784611*x^2 + 19480758484352*x + 1061770924709099) * hz + (115942157783770500*x^6 - 488117703932353800*x^5 + 260607019156733580*x^4 + 594867385324607952*x^3 - 328706420567010276*x^2 - 45313574427492552*x + 14669491303531476) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(2*x) + 2 - (x - 1))*(2*(2*x) - (x - 1) - 2)*((2*x) + (x - 1) - 3*2)*((2*x) + (x - 1) + 3*2)*((x - 1) - (2*x) - 3*2)*(2*(2*x) + (x - 1) - 3*2)*(2*(2*x) + (x - 1) + 3*2)*(2*(x - 1) - (2*x) - 3*2) ≠ 0 := by
    have nc : (2026380521373696000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 2026380521373696000 22 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (2550265985989*x^2 - 1236592261724*x - 9211384415345) * hz + (-565949437986600*x^6 - 3453091714301760*x^5 + 6680202500215800*x^4 + 21421586623263360*x^3 - 7918997940518520*x^2 - 35554409350566720*x - 5227104347827800) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  have n33 := u32
  have u40 : (2*(x - 1) + 3*2 - (2*x))*(2*(2*x) + 3*2 - (x - 1))*(4*(2*x) + 9*2 - (x - 1))*(4*(2*x) - (x - 1) - 9*2)*(2*(x - 1) - (2*x))*(2*(2*x) + 2*2 - (x - 1))*(2*(2*x) - (x - 1) - 2*2)*(7*(x - 1)^6-70*2^2*(x - 1)^4+147*2^4*(x - 1)^2-36*2^6) ≠ 0 := by
    have nc : (36950336275061145600000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 36950336275061145600000 25 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (551247986214503*x^2 - 771752614691489*x - 1522339226336554) * hz + (559463846611782168*x^10 - 2309463515063924856*x^9 - 25459093372327615056*x^8 + 73927436921980821984*x^7 + 401841474012928997712*x^6 - 697883529374203885776*x^5 - 2696107083701967048960*x^4 + 2307885107864025910752*x^3 + 7357431308924898168024*x^2 - 1678462195077154340472*x - 5195383161009150305520) * q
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
    fun _ => n30, fun _ => n31, fun ne => (ne rfl).elim, fun _ => n33, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 32 maskA = [0,1,2,4,5,10,14,15,30] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (2 : K)^1 * (((2:K)*2) * (((3:K)*2) * (((5:K)*2) * (((2*x)) * (((x - 1)) * (((x - 1) - (2*x)) * (((x - 1) - 2*2) * (((x - 1) + 2*2) * ((2*(2*x) + (x - 1) + 2) * (1)))))))))) = w^2
    have nc : (73 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 73 1 (by decide +kernel)
    refine divideSquare 73 _ (13920*x^2 + 6720*x + 2400) nc ?_
    linear_combination (350400*x^3 - 635520*x^2 - 1696320*x - 230400) * q
  · unfold sqTest
    rw [show adj 32 maskB = [] by decide +kernel]
    exact ⟨1, by simp⟩

-- Cubic intersection on form 33.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row33 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 31*x^3 + 50*x^2 + x - 30 = 0) : regular x 1 (2*x + 1) 33 := by
  have curve : (2*x + 1)*((2*x + 1)^2-1^2)*((2*x + 1)^2-4*1^2)*((2*x + 1)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (4*x^4 + 8*x^3 - 4*x^2 - 8*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((2*x + 1))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (5733000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5733000 3 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-14601*x^2 - 16792*x - 14650) * hz + (197820*x^3 + 7350*x^2 + 96180*x - 191100) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((2*x + 1) - 1)*((2*x + 1) + 1)*((2*x + 1) - (1*x))*((1*x) + (2*x + 1))*((1*x) - 2*1)*((1*x) + 2*1)*((2*x + 1) - 2*1)*((2*x + 1) + 2*1) ≠ 0 := by
    have nc : (8890560000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 8890560000 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-111818209*x^2 + 9828028*x - 54499615) * hz + (173137872*x^7 + 282654016*x^6 - 557670876*x^5 - 914614900*x^4 - 506984252*x^3 - 801162156*x^2 - 97077784*x - 296352000) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((2*x + 1) - (1*x) - 1)*((2*x + 1) + 1 - (1*x))*((1*x) + (2*x + 1) - 1)*((1*x) + (2*x + 1) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((2*x + 1) - 3*1)*((2*x + 1) - (1*x) - 2*1) ≠ 0 := by
    have nc : (1313618342400 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 1313618342400 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-16183155215*x^2 - 32429221852*x - 19135098161) * hz + (9396670770*x^7 + 9938397336*x^6 - 105428891448*x^5 - 96111780876*x^4 + 187969092006*x^3 + 64745257428*x^2 - 1459575936*x - 43787278080) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((2*x + 1) + 2*1 - (1*x))*((1*x) + (2*x + 1) - 2*1)*((1*x) + (2*x + 1) + 2*1)*(2*(1*x) + (2*x + 1))*(4*(1*x) - (2*x + 1))*(2*(1*x) + (2*x + 1) - 1)*(2*(1*x) + (2*x + 1) + 1)*(2*(2*x + 1) - (1*x) - 1) ≠ 0 := by
    have nc : (62339760000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 62339760000 7 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (22380357*x^2 + 59960654*x + 51228080) * hz + (-2495048832*x^7 - 13264331040*x^6 - 21725487072*x^5 - 13584531480*x^4 - 2226925248*x^3 - 2661905640*x^2 + 53680992*x - 2077992000) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(2*x + 1) + 1 - (1*x))*(2*(1*x) - (2*x + 1) - 1)*((1*x) + (2*x + 1) - 3*1)*((1*x) + (2*x + 1) + 3*1)*((2*x + 1) - (1*x) - 3*1)*(2*(1*x) + (2*x + 1) - 3*1)*(2*(1*x) + (2*x + 1) + 3*1)*(2*(2*x + 1) - (1*x) - 3*1) ≠ 0 := by
    have nc : (32247936000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 32247936000 10 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-561217087*x^2 - 1277956844*x - 844724505) * hz + (-46924989984*x^6 - 23347382544*x^5 + 187084536048*x^4 + 152874905136*x^3 - 92374698000*x^2 - 58505330400*x + 20550016128) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(2*x + 1) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (2*x + 1))*(4*(1*x) + 9*1 - (2*x + 1))*(4*(1*x) - (2*x + 1) - 9*1)*(2*(2*x + 1) - (1*x))*(2*(1*x) + 2*1 - (2*x + 1))*(2*(1*x) - (2*x + 1) - 2*1)*(7*(2*x + 1)^6-70*1^2*(2*x + 1)^4+147*1^4*(2*x + 1)^2-36*1^6) ≠ 0 := by
    have nc : (1019809497405229517952000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 1019809497405229517952000 10 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (573719851767883346*x^2 + 886251689432543855*x - 1238521065830902209) * hz + (1790894277931436633088*x^9 + 7638480244792243865088*x^8 - 32860495725223842735360*x^7 - 207530018094155033751936*x^6 - 258342688607307419563392*x^5 + 146421449198722546012416*x^4 + 346882642429506082645632*x^3 + 37533719354863031302656*x^2 - 37288527420483987372672*x - 43505491699088979563520) * q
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
    fun _ => n30, fun _ => n31, fun _ => n32, fun ne => (ne rfl).elim, fun _ => n34,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 33 maskA = [1,3,4,5,7,11,14,20,35,41] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((3:K)*1) * (((7:K)*1) * (((1*x)) * (((2*x + 1)) * (((1*x) + 1) * (((1*x) + (2*x + 1)) * (((2*x + 1) - 2*1) * (((1*x) - 3*1) * (((1*x) + (2*x + 1) - 3*1) * ((2*(2*x + 1) + 3*1 - (1*x)) * (1))))))))))) = w^2
    have nc : (961 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 961 2 (by decide +kernel)
    refine divideSquare 961 _ (46620*x^2 + 70980*x - 59220) nc ?_
    linear_combination (-67565988*x^5 + 154021392*x^4 + 206074701*x^3 - 223808676*x^2 + 256938423*x - 116900280) * q
  · unfold sqTest
    rw [show adj 33 maskB = [] by decide +kernel]
    exact ⟨1, by simp⟩

-- Cubic intersection on form 34.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row34 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 31*x^3 - 50*x^2 + x + 30 = 0) : regular x 1 (2*x - 1) 34 := by
  have curve : (2*x - 1)*((2*x - 1)^2-1^2)*((2*x - 1)^2-4*1^2)*((2*x - 1)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (4*x^4 - 8*x^3 - 4*x^2 + 8*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((2*x - 1))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (5733000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5733000 3 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-14601*x^2 + 16792*x - 14650) * hz + (197820*x^3 - 7350*x^2 + 96180*x + 191100) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((2*x - 1) - 1)*((2*x - 1) + 1)*((2*x - 1) - (1*x))*((1*x) + (2*x - 1))*((1*x) - 2*1)*((1*x) + 2*1)*((2*x - 1) - 2*1)*((2*x - 1) + 2*1) ≠ 0 := by
    have nc : (8890560000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 8890560000 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-111818209*x^2 - 9828028*x - 54499615) * hz + (173137872*x^7 - 282654016*x^6 - 557670876*x^5 + 914614900*x^4 - 506984252*x^3 + 801162156*x^2 - 97077784*x + 296352000) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((2*x - 1) - (1*x) - 1)*((2*x - 1) + 1 - (1*x))*((1*x) + (2*x - 1) - 1)*((1*x) + (2*x - 1) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((2*x - 1) - 3*1)*((2*x - 1) - (1*x) - 2*1) ≠ 0 := by
    have nc : (13058454528000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 13058454528000 13 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-27522597847*x^2 + 40252508036*x + 31574775935) * hz + (15980863266*x^7 - 120116789814*x^6 + 153045978582*x^5 + 843584800542*x^4 - 2669483884104*x^3 + 2089983662856*x^2 - 14509393920*x + 435281817600) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((2*x - 1) + 2*1 - (1*x))*((1*x) + (2*x - 1) - 2*1)*((1*x) + (2*x - 1) + 2*1)*(2*(1*x) + (2*x - 1))*(4*(1*x) - (2*x - 1))*(2*(1*x) + (2*x - 1) - 1)*(2*(1*x) + (2*x - 1) + 1)*(2*(2*x - 1) - (1*x) - 1) ≠ 0 := by
    have nc : (138928608000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 138928608000 8 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-370958493*x^2 + 904482691*x - 622808370) * hz + (41355888768*x^7 - 72041749920*x^6 - 14252557248*x^5 + 69350298120*x^4 - 21319162488*x^3 + 2513338200*x^2 + 1340374968*x + 4630953600) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(2*x - 1) + 1 - (1*x))*(2*(1*x) + 1 - (2*x - 1))*((1*x) + (2*x - 1) - 3*1)*((1*x) + (2*x - 1) + 3*1)*((2*x - 1) - (1*x) - 3*1)*(2*(1*x) + (2*x - 1) - 3*1)*(2*(1*x) + (2*x - 1) + 3*1)*(2*(2*x - 1) - (1*x) - 3*1) ≠ 0 := by
    have nc : (1724571072000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 1724571072000 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (2290384067*x^2 - 4870318886*x + 2653570695) * hz + (-191505661344*x^6 + 1470798642384*x^5 - 3538692124560*x^4 + 2900375125680*x^3 + 119399076784*x^2 - 900584537984*x + 283923735040) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n33⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(2*x - 1) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (2*x - 1))*(4*(1*x) + 9*1 - (2*x - 1))*(4*(1*x) - (2*x - 1) - 9*1)*(2*(2*x - 1) - (1*x))*(2*(1*x) + 2*1 - (2*x - 1))*(2*(1*x) - (2*x - 1) - 2*1)*(7*(2*x - 1)^6-70*1^2*(2*x - 1)^4+147*1^4*(2*x - 1)^2-36*1^6) ≠ 0 := by
    have nc : (258074240159690735155200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 258074240159690735155200 11 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-227824004280134051*x^2 + 327358581178165400*x - 88624616127961191) * hz + (-1422327306205162054656*x^9 + 3068418716305786174464*x^8 + 29976418985434297888512*x^7 - 94242672802581492951552*x^6 + 59346441022881044901120*x^5 + 29996720856892630982400*x^4 - 32921412167129192774400*x^3 + 18255096900783598389504*x^2 + 968463324662673116928*x + 8330219851244594393088) * q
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
    fun _ => n30, fun _ => n31, fun _ => n32, fun _ => n33, fun ne => (ne rfl).elim,
    fun _ => n35, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 34 maskA = [1,3,4,6,11,13,14,20,36,40] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((3:K)*1) * (((7:K)*1) * (((1*x)) * (((1*x) - 1) * (((1*x) + (2*x - 1)) * (((1*x) + 2*1) * (((2*x - 1) - 2*1) * (((1*x) - 3*1) * (((1*x) + (2*x - 1) + 3*1) * ((2*(2*x - 1) - (1*x) - 3*1) * (1))))))))))) = w^2
    have nc : (961 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 961 2 (by decide +kernel)
    refine divideSquare 961 _ (67410*x^2 - 48090*x - 36540) nc ?_
    linear_combination (-33782994*x^5 + 108795771*x^4 + 112754502*x^3 - 439589661*x^2 + 232027362*x + 44505720) * q
  · unfold sqTest
    rw [show adj 34 maskB = [] by decide +kernel]
    exact ⟨1, by simp⟩

-- Cubic intersection on form 35.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row35 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 5*x^3 + 9*x^2 + 118*x - 96 = 0) : regular x 1 (-x + 3) 35 := by
  have curve : (-x + 3)*((-x + 3)^2-1^2)*((-x + 3)^2-4*1^2)*((-x + 3)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-x^4 + 6*x^3 - 11*x^2 + 6*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((-x + 3))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (167227200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 167227200 6 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-38755*x^2 - 98729*x - 988894) * hz + (-1627710*x^3 + 3666390*x^2 + 4348470*x - 1741950) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((-x + 3) - 1)*((-x + 3) + 1)*((-x + 3) - (1*x))*((1*x) + (-x + 3))*((1*x) - 2*1)*((1*x) + 2*1)*((-x + 3) - 2*1)*((-x + 3) + 2*1) ≠ 0 := by
    have nc : (5761082880 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5761082880 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-3132895*x^2 - 7995671*x - 79949760) * hz + (-3759474*x^6 + 47925147*x^5 - 200798382*x^4 + 215483817*x^3 + 579727032*x^2 - 1617783180*x + 1139235120) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((-x + 3) - (1*x) - 1)*((-x + 3) + 1 - (1*x))*((1*x) + (-x + 3) - 1)*((1*x) + (-x + 3) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((-x + 3) - 3*1)*((-x + 3) - (1*x) - 2*1) ≠ 0 := by
    have nc : (8347981824 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 8347981824 11 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-9413760*x^2 - 24026293*x - 240238346) * hz + (120496128*x^5 - 331092928*x^4 - 911797152*x^3 + 2989556608*x^2 - 1548316128*x - 86958144) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((-x + 3) + 2*1 - (1*x))*((1*x) + (-x + 3) - 2*1)*((1*x) + (-x + 3) + 2*1)*(2*(1*x) + (-x + 3))*(4*(1*x) - (-x + 3))*(2*(1*x) + (-x + 3) - 1)*(2*(1*x) + (-x + 3) + 1)*(2*(-x + 3) - (1*x) - 1) ≠ 0 := by
    have nc : (20808769091040 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 20808769091040 5 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (414689630*x^2 + 1059011409*x + 10579308148) * hz + (-12440688900*x^5 - 62042685260*x^4 + 80713114535*x^3 + 589506805850*x^2 - 14447951045*x - 1208568150240) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(-x + 3) + 1 - (1*x))*(2*(1*x) + 1 - (-x + 3))*(2*(1*x) - (-x + 3) - 1)*((1*x) + (-x + 3) + 3*1)*((-x + 3) - (1*x) - 3*1)*(2*(1*x) + (-x + 3) - 3*1)*(2*(1*x) + (-x + 3) + 3*1)*(2*(-x + 3) - (1*x) - 3*1) ≠ 0 := by
    have nc : (153451907481600 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 153451907481600 15 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (75674218955*x^2 + 193146660639*x + 1931223363154) * hz + (14711068164852*x^6 + 20875166908056*x^5 - 309572942865228*x^4 + 527711518227024*x^3 - 245899029562704*x^2 - 1964770516800*x - 1598457369600) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n33⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(-x + 3) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (-x + 3))*(4*(1*x) + 9*1 - (-x + 3))*(4*(1*x) - (-x + 3) - 9*1)*(2*(-x + 3) - (1*x))*(2*(1*x) + 2*1 - (-x + 3))*(2*(1*x) - (-x + 3) - 2*1)*(7*(-x + 3)^6-70*1^2*(-x + 3)^4+147*1^4*(-x + 3)^2-36*1^6) ≠ 0 := by
    have nc : (10093383439551229328341030674432 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 10093383439551229328341030674432 15 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-128643816878633921278735*x^2 - 328343276616863358244083*x - 3283021187851740888565514) * hz + (1094115662552781500475641175*x^12 - 27842678983851459151452026985*x^11 + 301461867770329400535688559706*x^10 - 1804799559135362996326485783474*x^9 + 6447099888058655858664796977519*x^8 - 13504326076157248265824800808353*x^7 + 13531386769970302751470922186424*x^6 + 3746550142325117421800070537420*x^5 - 26008314653260499597333356747608*x^4 + 27253384893600992587607429187792*x^3 - 11064289204353256245668407589856*x^2 + 1306759608422791887754883772864*x - 105139410828658638836885736192) * q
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
    fun ne => (ne rfl).elim, fun _ => n36, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 35 maskA = [0,2,6,9,12,13,15,21,33] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^1 * (((2:K)*1) * (((5:K)*1) * (((1*x) - 1) * (((-x + 3) + 1) * (((1*x) - 2*1) * (((1*x) + 2*1) * (((-x + 3) + 2*1) * (((1*x) + 3*1) * ((2*(1*x) + 1 - (-x + 3)) * (1)))))))))) = w^2
    have nc : (5 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5 1 (by decide +kernel)
    refine divideSquare 5 _ (-516*x^2 + 108*x + 264) nc ?_
    linear_combination (-150*x^4 + 1420*x^3 + 1034*x^2 + 248*x - 1976) * q
  · unfold sqTest
    rw [show adj 35 maskB = [0,2,4,9,10,13,21] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^1 * (((2:K)*1) * (((5:K)*1) * (((1*x)) * (((-x + 3) + 1) * (((-x + 3) - (1*x)) * (((1*x) + 2*1) * (((1*x) + 3*1) * (1)))))))) = w^2
    have nc : (1 : K) ≠ 0 := one_ne_zero
    refine divideSquare 1 _ (8*x^2 - 44*x + 48) nc ?_
    linear_combination (-4*x^2 + 22*x - 24) * q

-- Cubic intersection on form 36.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row36 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 5*x^3 - 9*x^2 + 118*x + 96 = 0) : regular x 1 (-x - 3) 36 := by
  have curve : (-x - 3)*((-x - 3)^2-1^2)*((-x - 3)^2-4*1^2)*((-x - 3)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-x^4 - 6*x^3 - 11*x^2 - 6*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((-x - 3))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (167227200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 167227200 6 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-38755*x^2 + 98729*x - 988894) * hz + (-1627710*x^3 - 3666390*x^2 + 4348470*x + 1741950) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((-x - 3) - 1)*((-x - 3) + 1)*((-x - 3) - (1*x))*((1*x) + (-x - 3))*((1*x) - 2*1)*((1*x) + 2*1)*((-x - 3) - 2*1)*((-x - 3) + 2*1) ≠ 0 := by
    have nc : (5761082880 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5761082880 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-3132895*x^2 + 7995671*x - 79949760) * hz + (3759474*x^6 + 47925147*x^5 + 200798382*x^4 + 215483817*x^3 - 579727032*x^2 - 1617783180*x - 1139235120) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((-x - 3) - (1*x) - 1)*((-x - 3) + 1 - (1*x))*((1*x) + (-x - 3) - 1)*((1*x) + (-x - 3) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((-x - 3) - 3*1)*((-x - 3) - (1*x) - 2*1) ≠ 0 := by
    have nc : (489320165376 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 489320165376 12 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-11427275*x^2 + 29163675*x - 291491824) * hz + (146269120*x^5 + 1572084256*x^4 + 3716018336*x^3 - 8888678368*x^2 - 44958098016*x - 47371443264) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((-x - 3) + 2*1 - (1*x))*((1*x) + (-x - 3) - 2*1)*((1*x) + (-x - 3) + 2*1)*(2*(1*x) + (-x - 3))*(4*(1*x) - (-x - 3))*(2*(1*x) + (-x - 3) - 1)*(2*(1*x) + (-x - 3) + 1)*(2*(-x - 3) - (1*x) - 1) ≠ 0 := by
    have nc : (29241547171200 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 29241547171200 7 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-2333170115*x^2 + 5954465442*x - 59550018352) * hz + (69995103450*x^5 - 442282186255*x^4 + 190580525680*x^3 + 2666837871355*x^2 - 3004853537470*x - 1258588532040) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(-x - 3) + 1 - (1*x))*(2*(1*x) + 1 - (-x - 3))*(2*(1*x) - (-x - 3) - 1)*((1*x) + (-x - 3) - 3*1)*((-x - 3) - (1*x) - 3*1)*(2*(1*x) + (-x - 3) - 3*1)*(2*(1*x) + (-x - 3) + 3*1)*(2*(-x - 3) - (1*x) - 3*1) ≠ 0 := by
    have nc : (104641367805112320 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 104641367805112320 12 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-3290887561775*x^2 + 8399413832025*x - 83984484572524) * hz + (639748542009060*x^6 + 1864445980703868*x^5 - 15974631328255308*x^4 - 84915439800137964*x^3 - 135722283611837544*x^2 - 69367241683540800*x + 1090014247969920) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n33⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(-x - 3) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (-x - 3))*(4*(1*x) + 9*1 - (-x - 3))*(4*(1*x) - (-x - 3) - 9*1)*(2*(-x - 3) - (1*x))*(2*(1*x) + 2*1 - (-x - 3))*(2*(1*x) - (-x - 3) - 2*1)*(7*(-x - 3)^6-70*1^2*(-x - 3)^4+147*1^4*(-x - 3)^2-36*1^6) ≠ 0 := by
    have nc : (7098019296449528360296083456 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 7098019296449528360296083456 13 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-495098851217147634355*x^2 + 1263662581361324040969*x - 12635041840152165878072) * hz + (4210815729601840630189275*x^12 + 107155390174373476676858355*x^11 + 1168628381200135862549692758*x^10 + 7135001093210629936806202302*x^9 + 26565597325422376192512123723*x^8 + 60604858310788582803741083355*x^7 + 75805312702900742529870492108*x^6 + 18341395236488382414474811140*x^5 - 94222810421632797830600316840*x^4 - 151343494756860992070326975568*x^3 - 103407246632717380148922243360*x^2 - 32344496399802833532727639488*x - 3610440499583688982959377664) * q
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
    fun _ => n35, fun ne => (ne rfl).elim, fun _ => n37, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 36 maskA = [0,2,7,8,9,12,14,20,34] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^1 * (((2:K)*1) * (((5:K)*1) * (((1*x) + 1) * (((-x - 3) - 1) * (((-x - 3) + 1) * (((1*x) - 2*1) * (((-x - 3) - 2*1) * (((1*x) - 3*1) * ((2*(1*x) - (-x - 3) - 1) * (1)))))))))) = w^2
    have nc : (5 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5 1 (by decide +kernel)
    refine divideSquare 5 _ (-516*x^2 - 108*x + 264) nc ?_
    linear_combination (150*x^4 + 1420*x^3 - 1034*x^2 + 248*x + 1976) * q
  · unfold sqTest
    rw [show adj 36 maskB = [0,1,2,4,8,10,11,12,20] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^1 * (((2:K)*1) * (((3:K)*1) * (((5:K)*1) * (((1*x)) * (((-x - 3) - 1) * (((-x - 3) - (1*x)) * (((1*x) + (-x - 3)) * (((1*x) - 2*1) * (((1*x) - 3*1) * (1)))))))))) = w^2
    have nc : (1 : K) ≠ 0 := one_ne_zero
    refine divideSquare 1 _ (24*x^2 + 132*x + 144) nc ?_
    linear_combination (36*x^2 + 198*x + 216) * q

-- Cubic intersection on form 37.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row37 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : x^3 - 13*x^2 - 10*x - 48 = 0) : regular x 1 (x + 3) 37 := by
  have curve : (x + 3)*((x + 3)^2-1^2)*((x + 3)^2-4*1^2)*((x + 3)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-3*x^4 - 18*x^3 - 33*x^2 - 18*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((x + 3))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (371498400 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 371498400 6 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-1076*x^2 + 10007*x + 70082) * hz + (225960*x^3 + 1513890*x^2 + 692580*x - 7739550) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((x + 3) - 1)*((x + 3) + 1)*((x + 3) - (1*x))*((1*x) + (x + 3))*((1*x) - 2*1)*((1*x) + 2*1)*((x + 3) - 2*1)*((x + 3) + 2*1) ≠ 0 := by
    have nc : (310774464000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 310774464000 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (1374521*x^2 - 19991717*x + 11171128) * hz + (-8247126*x^6 - 98598537*x^5 - 331518870*x^4 + 156320145*x^3 + 2372142456*x^2 + 1141485012*x - 6809601840) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((x + 3) - (1*x) - 1)*((x + 3) + 1 - (1*x))*((1*x) + (x + 3) - 1)*((1*x) + (x + 3) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((x + 3) - 3*1)*((x + 3) - (1*x) - 2*1) ≠ 0 := by
    have nc : (1494484992 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 1494484992 11 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (13921*x^2 - 208804*x + 201596) * hz + (-445472*x^4 - 445824*x^3 + 6461984*x^2 + 4067328*x - 31135104) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((x + 3) + 2*1 - (1*x))*((1*x) + (x + 3) - 2*1)*((1*x) + (x + 3) + 2*1)*(2*(1*x) + (x + 3))*(4*(1*x) - (x + 3))*(2*(1*x) + (x + 3) - 1)*(2*(1*x) + (x + 3) + 1)*(2*(x + 3) - (1*x) - 1) ≠ 0 := by
    have nc : (540822050496000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 540822050496000 9 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (23781876*x^2 - 273976327*x - 810885032) * hz + (-38526639120*x^6 - 442271050020*x^5 - 1620943166160*x^4 - 1324943440605*x^3 + 3711328243380*x^2 + 3104411868225*x - 11115085108500) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(x + 3) + 1 - (1*x))*(2*(1*x) + 1 - (x + 3))*(2*(1*x) - (x + 3) - 1)*((1*x) + (x + 3) - 3*1)*((1*x) + (x + 3) + 3*1)*(2*(1*x) + (x + 3) - 3*1)*(2*(1*x) + (x + 3) + 3*1)*(2*(x + 3) - (1*x) - 3*1) ≠ 0 := by
    have nc : (4656603248123904 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 4656603248123904 13 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-632509279*x^2 + 8300823907*x + 7407682294) * hz + (22770334044*x^7 + 202117688316*x^6 - 214761890124*x^5 - 4614041540124*x^4 - 3849319978272*x^3 + 27663829975152*x^2 + 20210951597760*x - 97012567669248) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n38⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n33⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(x + 3) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (x + 3))*(4*(1*x) + 9*1 - (x + 3))*(4*(1*x) - (x + 3) - 9*1)*(2*(x + 3) - (1*x))*(2*(1*x) + 2*1 - (x + 3))*(2*(1*x) - (x + 3) - 2*1)*(7*(x + 3)^6-70*1^2*(x + 3)^4+147*1^4*(x + 3)^2-36*1^6) ≠ 0 := by
    have nc : (318866805297410755927449600 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 318866805297410755927449600 13 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-3985245668879*x^2 + 28994714263225433*x - 404059622148679372) * hz + (251070477139377*x^12 - 1817126320451905953*x^11 - 43782342557751601020*x^10 - 305306647208587020150*x^9 + 424326741390099049005*x^8 + 13641622172241885428607*x^7 + 42294545124808112731926*x^6 - 98733366516411213073128*x^5 - 708436287158481150452568*x^4 - 638781636492135426882816*x^3 + 1975965775090464708793440*x^2 + 1501794294921900199699200*x - 6643058443696057415155200) * q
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
    fun _ => n35, fun _ => n36, fun ne => (ne rfl).elim, fun _ => n38, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 37 maskA = [] by decide +kernel]
    exact ⟨1, by simp⟩
  · unfold sqTest
    rw [show adj 37 maskB = [] by decide +kernel]
    exact ⟨1, by simp⟩

-- Cubic intersection on form 38.
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 10000 in
private lemma row38 {K : Type} [Field K] (x : K) (ok : safe K)
    (q : 11*x^3 - 46*x^2 + 65*x - 18 = 0) : regular x 1 (-2*x + 3) 38 := by
  have curve : (-2*x + 3)*((-2*x + 3)^2-1^2)*((-2*x + 3)^2-4*1^2)*((-2*x + 3)^2-9*1^2) =
      (1:K)^7*(4*(x*(x^2-1)*(x^2-4)*(x^2-9))) := by
    linear_combination (-12*x^4 + 72*x^3 - 132*x^2 + 72*x) * q
  have u0 : ((2:K)*1)*((3:K)*1)*((5:K)*1)*((7:K)*1)*((1*x))*((-2*x + 3))*((1*x) - 1)*((1*x) + 1) ≠ 0 := by
    have nc : (793800 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 793800 4 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-1628*x^2 + 6313*x - 7352) * hz + (-62160*x^3 + 74340*x^2 + 98070*x - 44100) * q
  obtain ⟨u0,n7⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n6⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n5⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n4⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n3⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n2⟩ := mul_ne_zero_iff.mp u0
  obtain ⟨u0,n1⟩ := mul_ne_zero_iff.mp u0
  have n0 := u0
  have u8 : ((-2*x + 3) - 1)*((-2*x + 3) + 1)*((-2*x + 3) - (1*x))*((1*x) + (-2*x + 3))*((1*x) - 2*1)*((1*x) + 2*1)*((-2*x + 3) - 2*1)*((-2*x + 3) + 2*1) ≠ 0 := by
    have nc : (1064448000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 1064448000 12 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-2555223*x^2 + 10882664*x - 14556693) * hz + (11150064*x^7 - 112361088*x^6 + 395679372*x^5 - 382060956*x^4 - 1013478348*x^3 + 3057670572*x^2 - 2973295056*x + 1105399440) * q
  obtain ⟨u8,n15⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n14⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n13⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n12⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n11⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n10⟩ := mul_ne_zero_iff.mp u8
  obtain ⟨u8,n9⟩ := mul_ne_zero_iff.mp u8
  have n8 := u8
  have u16 : ((-2*x + 3) - (1*x) - 1)*((-2*x + 3) + 1 - (1*x))*((1*x) + (-2*x + 3) - 1)*((1*x) + (-2*x + 3) + 1)*((1*x) - 3*1)*((1*x) + 3*1)*((-2*x + 3) - 3*1)*((-2*x + 3) - (1*x) - 2*1) ≠ 0 := by
    have nc : (5588352000 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 5588352000 10 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-198315073*x^2 + 757910264*x - 899538643) * hz + (973546722*x^7 - 7762344354*x^6 + 11378361426*x^5 + 49556509714*x^4 - 174739412388*x^3 + 182780639648*x^2 - 58691593152*x - 310464000) * q
  obtain ⟨u16,n23⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n22⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n21⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n20⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n19⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n18⟩ := mul_ne_zero_iff.mp u16
  obtain ⟨u16,n17⟩ := mul_ne_zero_iff.mp u16
  have n16 := u16
  have u24 : ((-2*x + 3) + 2*1 - (1*x))*((1*x) + (-2*x + 3) - 2*1)*((1*x) + (-2*x + 3) + 2*1)*(2*(1*x) + (-2*x + 3))*(4*(1*x) - (-2*x + 3))*(2*(1*x) + (-2*x + 3) - 1)*(2*(1*x) + (-2*x + 3) + 1)*(2*(-2*x + 3) - (1*x) - 1) ≠ 0 := by
    have nc : (2091398400 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 2091398400 8 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-898557*x^2 + 3425171*x - 3947682) * hz + (176443920*x^4 - 1552125240*x^3 + 4171146120*x^2 - 4478833800*x + 1857652200) * q
  obtain ⟨u24,n31⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n30⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n29⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n28⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n27⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n26⟩ := mul_ne_zero_iff.mp u24
  obtain ⟨u24,n25⟩ := mul_ne_zero_iff.mp u24
  have n24 := u24
  have u32 : (2*(-2*x + 3) + 1 - (1*x))*(2*(1*x) + 1 - (-2*x + 3))*(2*(1*x) - (-2*x + 3) - 1)*((1*x) + (-2*x + 3) - 3*1)*((1*x) + (-2*x + 3) + 3*1)*((-2*x + 3) - (1*x) - 3*1)*(2*(1*x) + (-2*x + 3) + 3*1)*(2*(-2*x + 3) - (1*x) - 3*1) ≠ 0 := by
    have nc : (22083817916160 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 22083817916160 8 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (57907300066*x^2 - 221207074073*x + 262154013991) * hz + (37902960043200*x^6 - 346364917804800*x^5 + 835151384358288*x^4 - 770579786393856*x^3 + 251387952299568*x^2 - 4430395569600*x - 1226878773120) * q
  obtain ⟨u32,n40⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n39⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n37⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n36⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n35⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n34⟩ := mul_ne_zero_iff.mp u32
  obtain ⟨u32,n33⟩ := mul_ne_zero_iff.mp u32
  have n32 := u32
  have u40 : (2*(-2*x + 3) + 3*1 - (1*x))*(2*(1*x) + 3*1 - (-2*x + 3))*(4*(1*x) + 9*1 - (-2*x + 3))*(4*(1*x) - (-2*x + 3) - 9*1)*(2*(-2*x + 3) - (1*x))*(2*(1*x) + 2*1 - (-2*x + 3))*(2*(1*x) - (-2*x + 3) - 2*1)*(7*(-2*x + 3)^6-70*1^2*(-2*x + 3)^4+147*1^4*(-2*x + 3)^2-36*1^6) ≠ 0 := by
    have nc : (756483248038580720576593920 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 756483248038580720576593920 15 (by decide +kernel)
    intro hz
    apply nc
    linear_combination (-231545476951671239489*x^2 + 884144098141961664376*x - 1047667515281112671219) * hz + (543180429422044181887795200*x^12 - 7678740033012337000104960000*x^11 + 46218544003663492255429727232*x^10 - 152578516395869700862509794304*x^9 + 291503395708950920114507860224*x^8 - 290890883440917650781050517504*x^7 + 35157890827196473755329392896*x^6 + 272197795569975160472223988992*x^5 - 331453060669624946642547685632*x^4 + 175880395452286545213550604544*x^3 - 41896374326849684627408666880*x^2 + 3106901424954731658616742400*x - 42026847113254484476477440) * q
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
    fun _ => n35, fun _ => n36, fun _ => n37, fun ne => (ne rfl).elim, fun _ => n39,
    fun _ => n40, fun _ => n41, fun _ => n42, fun _ => n43, fun _ => n44,
    fun _ => n45, fun _ => n46, fun _ => n47, fun _ h => nomatch h⟩
  · unfold sqTest
    rw [show adj 38 maskA = [0,2,3,5,6,7,9,11,13,14,23] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^1 * (((2:K)*1) * (((5:K)*1) * (((7:K)*1) * (((-2*x + 3)) * (((1*x) - 1) * (((1*x) + 1) * (((-2*x + 3) + 1) * (((1*x) + (-2*x + 3)) * (((1*x) + 2*1) * (((-2*x + 3) - 2*1) * (((-2*x + 3) - (1*x) - 2*1) * (1)))))))))))) = w^2
    have nc : (121 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 121 2 (by decide +kernel)
    refine divideSquare 121 _ (24220*x^2 - 59500*x + 19320) nc ?_
    linear_combination (2236080*x^5 - 2574880*x^4 - 16340940*x^3 + 105840*x^2 + 62636980*x - 24836280) * q
  · unfold sqTest
    rw [show adj 38 maskB = [5,7,8,11,13,17] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    change ∃ w : K, (1 : K)^0 * (((-2*x + 3)) * (((1*x) + 1) * (((-2*x + 3) - 1) * (((1*x) + (-2*x + 3)) * (((1*x) + 2*1) * (((-2*x + 3) + 1 - (1*x)) * (1))))))) = w^2
    have nc : (11 : K) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using scalar ok 11 1 (by decide +kernel)
    refine divideSquare 11 _ (-46*x^2 + 142*x + 48) nc ?_
    linear_combination (-132*x^3 - 46*x^2 + 1066*x + 840) * q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift29 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 33*(X:ZMod p)^3 - 46*(X:ZMod p)^2 - 17*(X:ZMod p) - 6 = 0) (h : (Y:ZMod p)+2*(X:ZMod p)-1 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 33*(X:ℤ)^3 - 46*(X:ℤ)^2 - 17*(X:ℤ) - 6 ≠ 0 := by
    have no : ∀ x : ZMod 11, 33*x^3 - 46*x^2 - 17*x - 6 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 11)
    have v := congrArg (fun z : ℤ => (z : ZMod 11)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 29 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (-2*(X:ℤ) + 1) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((2*X+Y-1 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-4) * ((X:ℤ) + 1) * ((X:ℤ)) * ((X:ℤ) - 1) * ((X:ℤ) - 2) * (33*(X:ℤ)^3 - 46*(X:ℤ)^2 - 17*(X:ℤ) - 6) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row29 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift30 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 33*(X:ZMod p)^3 + 46*(X:ZMod p)^2 - 17*(X:ZMod p) + 6 = 0) (h : (Y:ZMod p)+2*(X:ZMod p)+1 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 33*(X:ℤ)^3 + 46*(X:ℤ)^2 - 17*(X:ℤ) + 6 ≠ 0 := by
    have no : ∀ x : ZMod 11, 33*x^3 + 46*x^2 - 17*x + 6 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 11)
    have v := congrArg (fun z : ℤ => (z : ZMod 11)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 30 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (-2*(X:ℤ) - 1) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((2*X+Y+1 : ℕ) : ℤ) = _
    simp
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-4) * ((X:ℤ) + 2) * ((X:ℤ) + 1) * ((X:ℤ)) * ((X:ℤ) - 1) * (33*(X:ℤ)^3 + 46*(X:ℤ)^2 - 17*(X:ℤ) + 6) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row30 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift31 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 73*(X:ZMod p)^3 - (X:ZMod p)^2 - 289*(X:ZMod p) + 25 = 0) (h : 2*(Y:ZMod p)-(X:ZMod p)-1 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 73*(X:ℤ)^3 - (X:ℤ)^2 - 289*(X:ℤ) + 25 ≠ 0 := by
    have no : ∀ x : ZMod 11, 73*x^3 - x^2 - 289*x + 25 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 11)
    have v := congrArg (fun z : ℤ => (z : ZMod 11)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 31 (by decide)
    (by decide +kernel) (by decide +kernel) 2 ((X:ℤ) + 1) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Int.cast_ofNat]; exact (by simpa only [Nat.cast_ofNat] using scalar ok 2 1 (by decide +kernel))
  · simp
  · change ((2*Y-X-1 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-7) * ((X:ℤ) + 3) * ((X:ℤ) + 1) * ((X:ℤ) - 1) * ((X:ℤ) - 3) * (73*(X:ℤ)^3 - (X:ℤ)^2 - 289*(X:ℤ) + 25) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row31 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift32 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 73*(X:ZMod p)^3 + (X:ZMod p)^2 - 289*(X:ZMod p) - 25 = 0) (h : 2*(Y:ZMod p)-(X:ZMod p)+1 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 73*(X:ℤ)^3 + (X:ℤ)^2 - 289*(X:ℤ) - 25 ≠ 0 := by
    have no : ∀ x : ZMod 11, 73*x^3 + x^2 - 289*x - 25 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 11)
    have v := congrArg (fun z : ℤ => (z : ZMod 11)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 32 (by decide)
    (by decide +kernel) (by decide +kernel) 2 ((X:ℤ) - 1) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Int.cast_ofNat]; exact (by simpa only [Nat.cast_ofNat] using scalar ok 2 1 (by decide +kernel))
  · simp
  · change ((2*Y-X+1 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-7) * ((X:ℤ) + 3) * ((X:ℤ) + 1) * ((X:ℤ) - 1) * ((X:ℤ) - 3) * (73*(X:ℤ)^3 + (X:ℤ)^2 - 289*(X:ℤ) - 25) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row32 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift33 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 31*(X:ZMod p)^3 + 50*(X:ZMod p)^2 + (X:ZMod p) - 30 = 0) (h : (Y:ZMod p)-2*(X:ZMod p)-1 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 31*(X:ℤ)^3 + 50*(X:ℤ)^2 + (X:ℤ) - 30 ≠ 0 := by
    have no : ∀ x : ZMod 11, 31*x^3 + 50*x^2 + x - 30 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 11)
    have v := congrArg (fun z : ℤ => (z : ZMod 11)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 33 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (2*(X:ℤ) + 1) (-1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((2*X-Y+1 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (4) * ((X:ℤ) + 2) * ((X:ℤ) + 1) * ((X:ℤ)) * ((X:ℤ) - 1) * (31*(X:ℤ)^3 + 50*(X:ℤ)^2 + (X:ℤ) - 30) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row33 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift34 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 31*(X:ZMod p)^3 - 50*(X:ZMod p)^2 + (X:ZMod p) + 30 = 0) (h : (Y:ZMod p)-2*(X:ZMod p)+1 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 31*(X:ℤ)^3 - 50*(X:ℤ)^2 + (X:ℤ) + 30 ≠ 0 := by
    have no : ∀ x : ZMod 11, 31*x^3 - 50*x^2 + x + 30 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 11)
    have v := congrArg (fun z : ℤ => (z : ZMod 11)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 34 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (2*(X:ℤ) - 1) (-1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((2*X-Y-1 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (4) * ((X:ℤ) + 1) * ((X:ℤ)) * ((X:ℤ) - 1) * ((X:ℤ) - 2) * (31*(X:ℤ)^3 - 50*(X:ℤ)^2 + (X:ℤ) + 30) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row34 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift35 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 5*(X:ZMod p)^3 + 9*(X:ZMod p)^2 + 118*(X:ZMod p) - 96 = 0) (h : (Y:ZMod p)+(X:ZMod p)-3 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 5*(X:ℤ)^3 + 9*(X:ℤ)^2 + 118*(X:ℤ) - 96 ≠ 0 := by
    have no : ∀ x : ZMod 11, 5*x^3 + 9*x^2 + 118*x - 96 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 11)
    have v := congrArg (fun z : ℤ => (z : ZMod 11)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 35 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (-(X:ℤ) + 3) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((X+Y-3 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-1) * ((X:ℤ)) * ((X:ℤ) - 1) * ((X:ℤ) - 2) * ((X:ℤ) - 3) * (5*(X:ℤ)^3 + 9*(X:ℤ)^2 + 118*(X:ℤ) - 96) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row35 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift36 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 5*(X:ZMod p)^3 - 9*(X:ZMod p)^2 + 118*(X:ZMod p) + 96 = 0) (h : (Y:ZMod p)+(X:ZMod p)+3 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 5*(X:ℤ)^3 - 9*(X:ℤ)^2 + 118*(X:ℤ) + 96 ≠ 0 := by
    have no : ∀ x : ZMod 11, 5*x^3 - 9*x^2 + 118*x + 96 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 11)
    have v := congrArg (fun z : ℤ => (z : ZMod 11)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 36 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (-(X:ℤ) - 3) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((X+Y+3 : ℕ) : ℤ) = _
    simp
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-1) * ((X:ℤ) + 3) * ((X:ℤ) + 2) * ((X:ℤ) + 1) * ((X:ℤ)) * (5*(X:ℤ)^3 - 9*(X:ℤ)^2 + 118*(X:ℤ) + 96) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row36 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift37 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : (X:ZMod p)^3 - 13*(X:ZMod p)^2 - 10*(X:ZMod p) - 48 = 0) (h : (Y:ZMod p)-(X:ZMod p)-3 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : (X:ℤ)^3 - 13*(X:ℤ)^2 - 10*(X:ℤ) - 48 ≠ 0 := by
    have no : ∀ x : ZMod 17, x^3 - 13*x^2 - 10*x - 48 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 17)
    have v := congrArg (fun z : ℤ => (z : ZMod 17)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 37 (by decide)
    (by decide +kernel) (by decide +kernel) 1 ((X:ℤ) + 3) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((Y-X-3 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-3) * ((X:ℤ) + 3) * ((X:ℤ) + 2) * ((X:ℤ) + 1) * ((X:ℤ)) * ((X:ℤ)^3 - 13*(X:ℤ)^2 - 10*(X:ℤ) - 48) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row37 _ ok q

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private lemma lift38 {X Y p : ℕ} [Fact p.Prime] (gap : X + 7 ≤ Y) (le : Y+4 ≤ 2*X)
    (ok : safe (ZMod p)) (q : 11*(X:ZMod p)^3 - 46*(X:ZMod p)^2 + 65*(X:ZMod p) - 18 = 0) (h : (Y:ZMod p)+2*(X:ZMod p)-3 = 0) : Witness X Y p := by
  have lo : 11 ≤ X := by omega
  have nz : 11*(X:ℤ)^3 - 46*(X:ℤ)^2 + 65*(X:ℤ) - 18 ≠ 0 := by
    have no : ∀ x : ZMod 17, 11*x^3 - 46*x^2 + 65*x - 18 ≠ 0 := by decide +kernel
    intro hz
    apply no (X : ZMod 17)
    have v := congrArg (fun z : ℤ => (z : ZMod 17)) hz
    simpa using v
  refine assemble (fun k m hk hm U hu s hs g hg ht =>
    maskLift k m hk hm U hu s hs g hg ht) gap le 38 (by decide)
    (by decide +kernel) (by decide +kernel) 1 (-2*(X:ℤ) + 3) (1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · change ((2*X+Y-3 : ℕ) : ℤ) = _
    simp (disch := omega) [Nat.cast_sub]
    ring
  · push_cast
    linear_combination -h
  · rw [input_eq lo]
    calc
      _ = (-12) * ((X:ℤ)) * ((X:ℤ) - 1) * ((X:ℤ) - 2) * ((X:ℤ) - 3) * (11*(X:ℤ)^3 - 46*(X:ℤ)^2 + 65*(X:ℤ) - 18) := by unfold f; ring
      _ ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)) (by omega)) nz
  · push_cast
    exact row38 _ ok q

end OMA.SevenCubic

open OMA.SevenCubic

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro X Y gap le p hp large L x y hit exclude
  let _ : Fact p.Prime := ⟨hp⟩
  have ok : safe (ZMod p) := smallUnits large exclude
  change Witness X Y p
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hit
  rcases hit with ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ |
    ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩
  · exact lift29 gap le ok q.symm h.symm
  · exact lift30 gap le ok q.symm h.symm
  · exact lift31 gap le ok q.symm h.symm
  · exact lift32 gap le ok q.symm h.symm
  · exact lift33 gap le ok q.symm h.symm
  · exact lift34 gap le ok q.symm h.symm
  · exact lift35 gap le ok q.symm h.symm
  · exact lift36 gap le ok q.symm h.symm
  · exact lift37 gap le ok q.symm h.symm
  · exact lift38 gap le ok q.symm h.symm
